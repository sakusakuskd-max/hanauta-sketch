'use strict';
// 鼻歌スケッチ：鼻歌 → 音程検出(YIN) → 音符化・クオンタイズ → キー判定・コード付け → 伴奏つき再生 / MIDI・WAV・リンク共有

// ===== 定数・小物 =====
const SPB = 16;                         // 1小節 = 16分音符 16個（4/4 のみ）
const NN = ['C', 'C#', 'D', 'Eb', 'E', 'F', 'F#', 'G', 'Ab', 'A', 'Bb', 'B'];
const SCALES = { major: [0, 2, 4, 5, 7, 9, 11], minor: [0, 2, 3, 5, 7, 8, 10] };
const LOW = 36, HIGH = 96;              // ピアノロールの音域 C2〜C7
const $ = id => document.getElementById(id);
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const pcOf = m => ((m % 12) + 12) % 12;
const median = a => {
  if (!a.length) return NaN;
  const s = Float64Array.from(a).sort(), h = s.length >> 1;
  return s.length % 2 ? s[h] : (s[h - 1] + s[h]) / 2;
};
const noteName = m => NN[pcOf(m)] + (Math.floor(m / 12) - 1);
const keyName = k => NN[k.tonic] + (k.mode === 'minor' ? 'm' : '');
const hz = m => 440 * Math.pow(2, (m - 69) / 12);

function defaultSong() {
  return {
    title: '', bpm: 100, key: { tonic: 0, mode: 'major' }, bars: 8, chordRate: 1,
    notes: [], chords: Array(8).fill(''),
    style: { lead: 'piano', chord: 'block', bass: 'root', drums: '8beat' },
  };
}
let song = defaultSong();
let rec = null;          // 直近の録音 { samples, sr, buffer, metro, bpm, metroOffset, track, disp, gridOffset }
let sel = null;          // 選択中の音符
let cursorStep = 0;      // 再生開始位置

// ===== コード =====
const QUAL = {
  '': [0, 4, 7], 'm': [0, 3, 7], '7': [0, 4, 7, 10], 'M7': [0, 4, 7, 11], 'maj7': [0, 4, 7, 11],
  'm7': [0, 3, 7, 10], 'mM7': [0, 3, 7, 11], 'dim': [0, 3, 6], 'dim7': [0, 3, 6, 9], 'm7-5': [0, 3, 6, 10], 'm7b5': [0, 3, 6, 10],
  'sus4': [0, 5, 7], 'sus2': [0, 2, 7], '7sus4': [0, 5, 7, 10], 'aug': [0, 4, 8], 'add9': [0, 4, 7, 14],
  '6': [0, 4, 7, 9], 'm6': [0, 3, 7, 9], '9': [0, 4, 7, 10, 14], 'M9': [0, 4, 7, 11, 14], 'm9': [0, 3, 7, 10, 14],
};
const PCN = { C: 0, D: 2, E: 4, F: 5, G: 7, A: 9, B: 11 };
function parseRoot(s) {
  const m = /^([A-G])([#b♯♭]?)/.exec(s);
  if (!m) return null;
  let pc = PCN[m[1]];
  if (m[2] === '#' || m[2] === '♯') pc++;
  if (m[2] === 'b' || m[2] === '♭') pc--;
  return { pc: pcOf(pc), len: m[0].length };
}
function parseChord(name) {
  if (!name) return null;
  const [main, slash] = name.trim().split('/');
  const r = parseRoot(main);
  if (!r) return null;
  const q = main.slice(r.len), iv = QUAL[q];
  if (!iv) return null;
  let bass = r.pc;
  if (slash) { const b = parseRoot(slash); if (!b) return null; bass = b.pc; }
  return { root: r.pc, iv, bass, q, slash: !!slash };
}
function transposeChord(name, d) {
  const c = parseChord(name);
  if (!c) return name;
  return NN[pcOf(c.root + d)] + c.q + (c.slash ? '/' + NN[pcOf(c.bass + d)] : '');
}
function diatonic(key) {
  const sc = SCALES[key.mode];
  const q = key.mode === 'major' ? ['', 'm', 'm', '', '', 'm', 'dim'] : ['m', 'dim', '', 'm', 'm', '', ''];
  const list = sc.map((iv, i) => ({ name: NN[pcOf(key.tonic + iv)] + q[i], deg: i }));
  if (key.mode === 'minor') list.push({ name: NN[pcOf(key.tonic + 7)], deg: 4, harmonic: true }); // 和声的短音階の V
  return list;
}
function scalePcs(key) {
  const s = SCALES[key.mode].map(i => pcOf(i + key.tonic));
  if (key.mode === 'minor') s.push(pcOf(key.tonic + 11)); // 導音も許す
  return s;
}

// メロディから各区間のコードを推定（ダイアトニックの中から一番合うもの）
function estimateChords() {
  const segLen = SPB / song.chordRate, n = song.bars * song.chordRate;
  const prior = song.key.mode === 'major' ? [1, 0.5, 0.3, 0.9, 0.9, 0.7, 0] : [1, 0, 0.6, 0.8, 0.4, 0.8, 0.7];
  const cands = diatonic(song.key).filter(c => !c.name.endsWith('dim')).map(c => ({
    ...c, ch: parseChord(c.name), pr: c.harmonic ? 0.9 : prior[c.deg],
  }));
  const lastNote = song.notes.reduce((a, x) => Math.max(a, x.s + x.l), 0);
  const lastSeg = Math.max(0, Math.ceil(lastNote / segLen) - 1);
  const out = [];
  let prev = null;
  for (let i = 0; i < n; i++) {
    const a = i * segLen, b = a + segLen, hist = new Array(12).fill(0);
    let total = 0;
    for (const nt of song.notes) {
      const ov = Math.min(b, nt.s + nt.l) - Math.max(a, nt.s);
      if (ov <= 0) continue;
      const w = ov * (nt.s >= a && nt.s % 4 === 0 ? 1.4 : 1); // 拍頭の音を重視
      hist[pcOf(nt.p)] += w; total += w;
    }
    if (total === 0) { out.push(i > lastSeg ? '' : (prev || cands[0].name)); continue; }
    let best = null, bs = -Infinity;
    for (const c of cands) {
      const tones = c.ch.iv.map(iv => pcOf(c.ch.root + iv));
      let s = 0;
      for (let pc = 0; pc < 12; pc++) {
        if (!hist[pc]) continue;
        s += hist[pc] * (pc === c.ch.root ? 1.2 : tones.includes(pc) ? 1 : -0.6);
      }
      s += c.pr * 0.35 * total;
      if ((i === 0 || i === lastSeg) && c.deg === 0 && !c.harmonic) s += 0.4 * total;
      if (c.name === prev) s += 0.05 * total;
      if (s > bs) { bs = s; best = c; }
    }
    out.push(best.name); prev = best.name;
  }
  return out;
}

// ===== 音程検出 =====
function downsample(x, sr, fs) {
  const ratio = sr / fs, n = Math.floor(x.length / ratio), out = new Float32Array(n);
  const w = Math.max(1, Math.round(ratio)), cs = new Float64Array(x.length + 1);
  for (let i = 0; i < x.length; i++) cs[i + 1] = cs[i] + x[i];
  for (let i = 0; i < n; i++) {
    const a = clamp(Math.floor(i * ratio) - (w >> 1), 0, x.length - 1), b = Math.min(x.length, a + w);
    out[i] = (cs[b] - cs[a]) / (b - a);
  }
  return out;
}
// YIN（de Cheveigné & Kawahara 2002）
function yin(x, st, W, tauMin, tauMax, d, fs) {
  for (let tau = 1; tau <= tauMax; tau++) {
    let s = 0;
    for (let i = st, e = st + W; i < e; i++) { const v = x[i] - x[i + tau]; s += v * v; }
    d[tau] = s;
  }
  let run = 0;
  d[0] = 1;
  for (let tau = 1; tau <= tauMax; tau++) { run += d[tau]; d[tau] = run > 0 ? d[tau] * tau / run : 1; }
  let tau = -1;
  for (let t = tauMin; t <= tauMax; t++) {
    if (d[t] < 0.15) { while (t + 1 <= tauMax && d[t + 1] < d[t]) t++; tau = t; break; }
  }
  if (tau < 0) {
    let m = 1, mt = -1;
    for (let t = tauMin; t <= tauMax; t++) if (d[t] < m) { m = d[t]; mt = t; }
    if (m < 0.3) tau = mt; else return null;
  }
  let bt = tau;
  if (tau > 1 && tau < tauMax) {
    const a = d[tau - 1], b = d[tau], c = d[tau + 1], den = a + c - 2 * b;
    if (den > 0) bt = tau + (a - c) / (2 * den);
  }
  return fs / bt;
}
const FS = 16000, HOP = 160, WIN = 512, TAU_MIN = Math.floor(FS / 1100), TAU_MAX = Math.ceil(FS / 65);
function analyze(samples, sr) {
  const x = downsample(samples, sr, FS);
  const n = Math.max(0, Math.floor((x.length - WIN - TAU_MAX) / HOP));
  const midi = new Float32Array(n).fill(NaN), rms = new Float32Array(n), d = new Float32Array(TAU_MAX + 2);
  let peak = 0;
  for (let i = 0; i < n; i++) {
    let e = 0;
    for (let j = i * HOP, k = j + WIN; j < k; j++) e += x[j] * x[j];
    rms[i] = Math.sqrt(e / WIN);
    if (rms[i] > peak) peak = rms[i];
  }
  for (let i = 0; i < n; i++) {
    if (rms[i] < peak * 0.02) continue;          // 無音は計算しない
    const f = yin(x, i * HOP, WIN, TAU_MIN, TAU_MAX, d, FS);
    if (f) midi[i] = 69 + 12 * Math.log2(f / 440);
  }
  return { midi, rms, hop: HOP / FS, off: (WIN + TAU_MAX) / 2 / FS };
}

// 音程の列 → 音のかたまり
function segment(mf, rms, hop, minDur) {
  const out = [];
  let cur = null, gap = 0, devRun = 0, devStart = -1, peak = 0, dipped = false;
  const close = endF => {
    if (cur && (endF - cur.start) * hop >= minDur && cur.vals.length) out.push({ t0: cur.start * hop, t1: endF * hop, p: median(cur.vals) });
    cur = null;
  };
  const open = (i, vals) => { cur = { start: i, vals }; peak = rms[i]; dipped = false; devRun = 0; };
  for (let i = 0; i < mf.length; i++) {
    const m = mf[i];
    if (isNaN(m)) { gap++; if (cur && gap >= 3) close(i - gap + 1); continue; }
    gap = 0;
    if (!cur) { open(i, [m]); continue; }
    const ref = median(cur.vals.slice(-12));
    if (Math.abs(m - ref) > 0.7) {             // 音程が変わった（数フレーム続いたら確定）
      if (devRun === 0) devStart = i;
      if (++devRun >= 4) {
        close(devStart);
        open(devStart, Array.from(mf.slice(devStart, i + 1)).filter(v => !isNaN(v)));
      }
      continue;
    }
    devRun = 0;
    if (rms[i] < peak * 0.45) dipped = true;   // 同じ高さの言い直し（音量がいったん下がって戻る）
    else if (dipped && rms[i] > peak * 0.7) { close(i); open(i, [m]); continue; }
    if (rms[i] > peak) peak = rms[i];
    cur.vals.push(m);
  }
  close(mf.length);
  return out;
}

const KK_MAJ = [6.35, 2.23, 3.48, 2.33, 4.38, 4.09, 2.52, 5.19, 2.39, 3.66, 2.29, 2.88];
const KK_MIN = [6.33, 2.68, 3.52, 5.38, 2.60, 3.53, 2.54, 4.75, 3.98, 2.69, 3.34, 3.17];
function detectKey(segs) {
  const h = new Array(12).fill(0);
  for (const s of segs) h[pcOf(Math.round(s.p))] += s.t1 - s.t0;
  const corr = (prof, t) => {
    const mx = h.reduce((a, b) => a + b) / 12, my = prof.reduce((a, b) => a + b) / 12;
    let sxy = 0, sxx = 0, syy = 0;
    for (let i = 0; i < 12; i++) { const a = h[(i + t) % 12] - mx, b = prof[i] - my; sxy += a * b; sxx += a * a; syy += b * b; }
    return sxy / Math.sqrt(sxx * syy || 1);
  };
  let best = { tonic: 0, mode: 'major' }, bs = -Infinity;
  for (let t = 0; t < 12; t++) {
    const a = corr(KK_MAJ, t), b = corr(KK_MIN, t) - 0.02; // 迷ったらメジャー
    if (a > bs) { bs = a; best = { tonic: t, mode: 'major' }; }
    if (b > bs) { bs = b; best = { tonic: t, mode: 'minor' }; }
  }
  return best;
}

function phaseOf(onsets, period) {
  let c = 0, s = 0;
  for (const o of onsets) { const a = 2 * Math.PI * o / period; c += Math.cos(a); s += Math.sin(a); }
  return { R: Math.hypot(c, s) / onsets.length, phi: ((Math.atan2(s, c) / (2 * Math.PI)) * period + period) % period };
}
function estimateBpm(onsets) {
  if (onsets.length < 4) return 100;
  let best = 100, bs = -1;
  for (let bpm = 70; bpm <= 160; bpm++) {
    const { R } = phaseOf(onsets, 60 / bpm / 2);
    const prior = Math.exp(-Math.pow(Math.log2(bpm / 105), 2) / (2 * 0.3 * 0.3));
    const sc = R * (0.55 + 0.45 * prior);
    if (sc > bs) { bs = sc; best = bpm; }
  }
  return best;
}
function gridOffsetFor(onsets, bpm) {
  const step8 = 60 / bpm / 2, { phi } = phaseOf(onsets, step8);
  return phi + Math.round((onsets[0] - phi) / step8) * step8; // 最初の音がだいたい 1小節目の頭
}
function quantize(segs, off, bpm, q, metro) {
  const sps = bpm / 60 * 4;
  let ns = segs.map(s => {
    const a = Math.round((s.t0 - off) * sps / q) * q;
    let b = Math.round((s.t1 - off) * sps / q) * q;
    if (b <= a) b = a + q;
    return { s: a, l: b - a, p: s.q, raw: s.t1 - s.t0 };
  });
  if (metro) ns = ns.filter(n => n.s >= 0);
  else {
    const mn = Math.min(...ns.map(n => n.s));
    if (mn < 0) { const sh = Math.ceil(-mn / 4) * 4; ns.forEach(n => (n.s += sh)); }
  }
  ns.sort((a, b) => a.s - b.s || b.raw - a.raw);
  const out = [];
  for (const n of ns) {
    const prev = out[out.length - 1];
    if (prev && prev.s === n.s) continue;
    if (prev && prev.s + prev.l > n.s) prev.l = n.s - prev.s;
    out.push(n);
  }
  return out.map(({ s, l, p }) => ({ s, l, p }));
}

function readOpts() {
  return {
    sens: +$('sens').value, minDur: +$('minDur').value, q: +$('quant').value, rate: +$('rate').value,
    snap: $('snap').checked, autoKey: $('autoKey').checked, autoBpm: $('autoBpm').checked,
  };
}

function transcribe() {
  const tr = rec.track, opt = readOpts(), n = tr.midi.length;
  if (!n) { msg('録音が短すぎます'); return false; }
  const sorted = Float32Array.from(tr.rms).sort();
  const pct = q => sorted[Math.min(n - 1, Math.floor(q * n))];
  const gate = Math.max(pct(0.1) * 2.5, pct(0.98) * opt.sens, 0.002);
  const v = new Float32Array(n).fill(NaN);
  for (let i = 0; i < n; i++) if (tr.rms[i] > gate && !isNaN(tr.midi[i])) v[i] = tr.midi[i];
  const mf = new Float32Array(n).fill(NaN);
  for (let i = 0; i < n; i++) {
    if (isNaN(v[i])) continue;
    const w = [];
    for (let j = i - 2; j <= i + 2; j++) if (j >= 0 && j < n && !isNaN(v[j])) w.push(v[j]);
    mf[i] = median(w);
  }
  // 全体のピッチのずれ（A=440 からどれだけ外れて歌っているか）を補正
  let cs = 0, sn = 0;
  for (let i = 0; i < n; i++) if (!isNaN(mf[i])) { const a = 2 * Math.PI * (mf[i] - Math.round(mf[i])); cs += Math.cos(a); sn += Math.sin(a); }
  const tune = cs || sn ? Math.atan2(sn, cs) / (2 * Math.PI) : 0;
  for (let i = 0; i < n; i++) mf[i] -= tune;

  const segs = segment(mf, tr.rms, tr.hop, opt.minDur).map(s => ({ ...s, t0: s.t0 + tr.off, t1: s.t1 + tr.off }));
  if (!segs.length) { msg('音程を拾えませんでした。もう少し大きめの声か「敏感」で試してください'); return false; }

  pushUndo();
  const key = opt.autoKey ? detectKey(segs) : song.key;
  const sc = scalePcs(key);
  for (const s of segs) {
    let p = Math.round(s.p);
    if (opt.snap && !sc.includes(pcOf(p))) {
      const alt = s.p >= p ? p + 1 : p - 1;
      if (sc.includes(pcOf(alt))) p = alt;
    }
    s.q = p;
  }
  const onsets = segs.map(s => s.t0);
  let bpm, off;
  if (rec.metro) { bpm = rec.recBpm; off = rec.metroOffset; }
  else { bpm = opt.autoBpm ? estimateBpm(onsets) : song.bpm; off = gridOffsetFor(onsets, bpm); }
  rec.disp = mf; rec.bpm = bpm; rec.gridOffset = off;

  song.bpm = bpm; song.key = key; song.chordRate = opt.rate;
  song.notes = quantize(segs, off, bpm, opt.q, rec.metro);
  const end = song.notes.reduce((a, x) => Math.max(a, x.s + x.l), 0);
  song.bars = Math.max(4, Math.ceil(end / SPB));
  song.chords = estimateChords();
  sel = null;
  if (song.notes.length) {
    const mid = median(song.notes.map(x => x.p));
    view.sy = (HIGH - mid) * view.row - (H - HH) / 2;
    view.sx = 0;
  }
  cursorStep = 0;
  syncUI(); save(); clampView(); draw();
  msg(`${song.notes.length} 音に変換しました（BPM ${bpm} ／ キー ${keyName(key)}）。おかしいところはドラッグで直せます`);
  return true;
}

async function loadRecording(samples, sr, metro, recBpm, metroOffset) {
  const c = ensureAudio();
  const buffer = c.createBuffer(1, samples.length, sr);
  buffer.copyToChannel(samples, 0);
  rec = { samples, sr, buffer, metro, recBpm, metroOffset };
  msg('解析中…');
  await new Promise(r => setTimeout(r, 30));
  const t = performance.now();
  rec.track = analyze(samples, sr);
  console.log(`analyze ${(samples.length / sr).toFixed(1)}s audio in ${(performance.now() - t).toFixed(0)}ms`);
  if (transcribe()) $('overlay').checked = true;
}

// ===== 録音 =====
const WORKLET = `
class RecProc extends AudioWorkletProcessor {
  constructor() { super(); this.buf = new Float32Array(2048); this.n = 0; this.t = 0; }
  process(inputs) {
    const ch = inputs[0] && inputs[0][0];
    if (ch) {
      if (this.n === 0) this.t = currentTime;
      this.buf.set(ch, this.n); this.n += ch.length;
      if (this.n >= 2048) { this.port.postMessage({ t: this.t, data: this.buf.slice(0, this.n) }); this.n = 0; }
    }
    return true;
  }
}
registerProcessor('rec-proc', RecProc);`;
let workletReady = false, recState = null, liveTrail = [];

async function startRec() {
  const c = ensureAudio();
  stop();
  let stream;
  try {
    stream = await navigator.mediaDevices.getUserMedia({ audio: { echoCancellation: false, noiseSuppression: false, autoGainControl: false } });
  } catch (err) { msg('マイクが使えません：' + err.message); return; }
  if (!workletReady) {
    await c.audioWorklet.addModule(URL.createObjectURL(new Blob([WORKLET], { type: 'application/javascript' })));
    workletReady = true;
  }
  const src = c.createMediaStreamSource(stream), node = new AudioWorkletNode(c, 'rec-proc'), sink = c.createGain();
  sink.gain.value = 0;
  src.connect(node); node.connect(sink).connect(c.destination);
  const metro = $('metro').checked, beat = 60 / song.bpm;
  const r = recState = { stream, src, node, chunks: [], firstT: null, metro, bpm: song.bpm, ring: new Float32Array(4096), d: new Float32Array(TAU_MAX + 2) };
  if (metro) {
    const t0 = c.currentTime + 0.3;
    r.gridZero = t0 + 4 * beat; r.nextClick = t0; r.clickN = 0;
    r.clickTimer = setInterval(() => {
      while (r.nextClick < c.currentTime + 0.2) { click(c, r.nextClick, r.clickN % 4 === 0); r.nextClick += beat; r.clickN++; }
    }, 25);
  }
  node.port.onmessage = e => {
    const { t, data } = e.data;
    if (r.firstT === null) r.firstT = t;
    r.chunks.push(data);
    livePitch(r, t, data);
  };
  liveTrail = [];
  view.sx = 0;
  $('rec').classList.add('on'); $('rec').textContent = '■ 録音停止';
  recAnim();
}
function livePitch(r, t, data) {
  r.ring.copyWithin(0, data.length); r.ring.set(data, r.ring.length - data.length);
  const x = downsample(r.ring, ctx.sampleRate, FS), st = x.length - WIN - TAU_MAX;
  if (st < 0) return;
  let e = 0;
  for (let i = st; i < st + WIN; i++) e += x[i] * x[i];
  const level = Math.sqrt(e / WIN);
  r.level = level;
  const f = level > 0.01 ? yin(x, st, WIN, TAU_MIN, TAU_MAX, r.d, FS) : null;
  const sps = song.bpm / 60 * 4;
  const step = ((r.metro ? t - r.gridZero : t - r.firstT)) * sps;
  r.cur = f ? 69 + 12 * Math.log2(f / 440) : null;
  liveTrail.push({ step, m: r.cur });
}
function recAnim() {
  const r = recState;
  if (!r) return;
  const now = ctx.currentTime;
  if (r.metro && now < r.gridZero) msg(`カウント ${Math.min(4, Math.floor((now - (r.gridZero - 4 * 60 / r.bpm)) / (60 / r.bpm)) + 1)} / 4 … 次の小節頭から歌ってください`);
  else {
    const sec = r.metro ? now - r.gridZero : (r.firstT === null ? 0 : now - r.firstT);
    msg(`● 録音中 ${Math.floor(sec / 60)}:${String(Math.floor(sec % 60)).padStart(2, '0')}　${r.cur ? noteName(Math.round(r.cur)) : ''}　（もう一度押すと止めて変換）`);
  }
  const last = liveTrail[liveTrail.length - 1];
  if (last && xOf(last.step) > W - 80) view.sx += (W - KW) * 0.6;
  draw();
  requestAnimationFrame(recAnim);
}
async function stopRec() {
  const r = recState;
  recState = null;
  clearInterval(r.clickTimer);
  r.node.port.onmessage = null;
  r.src.disconnect(); r.node.disconnect();
  r.stream.getTracks().forEach(t => t.stop());
  $('rec').classList.remove('on'); $('rec').textContent = '● 録音';
  const len = r.chunks.reduce((a, b) => a + b.length, 0), sr = ctx.sampleRate;
  if (len < sr * 0.5) { msg('録音が短すぎます'); liveTrail = []; draw(); return; }
  const samples = new Float32Array(len);
  let o = 0;
  for (const ch of r.chunks) { samples.set(ch, o); o += ch.length; }
  // 聞こえるまでの遅れ＋マイクの遅れ のぶんだけ後ろにずらす
  const lat = (ctx.outputLatency || 0) + (ctx.baseLatency || 0) + 0.015;
  liveTrail = [];
  await loadRecording(samples, sr, r.metro, r.bpm, r.metro ? r.gridZero - r.firstT + lat : null);
}

async function importFile(file) {
  const c = ensureAudio();
  msg('読み込み中…');
  try {
    const bytes = await file.arrayBuffer();
    let buf;
    try { buf = await c.decodeAudioData(bytes.slice(0)); }
    catch (err) {
      // ボイスメモの「ロスレス」(ALAC) は Chrome / Edge / Firefox では読めない
      const head = new TextDecoder('latin1').decode(new Uint8Array(bytes, 0, Math.min(bytes.byteLength, 1 << 20)));
      if (head.includes('alac')) {
        msg('この m4a はロスレス（ALAC）形式なので、このブラウザでは読めません。Safari で開くか、iPhone の 設定 → ボイスメモ → 音質 を「圧縮」にして録り直してください');
        return;
      }
      throw err;
    }
    const mono = new Float32Array(buf.length);
    for (let ch = 0; ch < buf.numberOfChannels; ch++) {
      const d = buf.getChannelData(ch);
      for (let i = 0; i < d.length; i++) mono[i] += d[i] / buf.numberOfChannels;
    }
    if (!song.title) song.title = file.name.replace(/\.[^.]+$/, '');
    await loadRecording(mono, buf.sampleRate, false);
  } catch (err) { msg('この音声ファイルは読めませんでした：' + err.message); }
}

// ===== 音源 =====
let ctx = null, master = null;
function makeBus(c) {
  const g = c.createGain(), comp = c.createDynamicsCompressor();
  g.gain.value = 0.7;
  g.connect(comp).connect(c.destination);
  return g;
}
function ensureAudio() {
  if (!ctx) { ctx = new (window.AudioContext || window.webkitAudioContext)(); master = makeBus(ctx); }
  if (ctx.state === 'suspended') ctx.resume();
  return ctx;
}
const noiseCache = new WeakMap();
function noise(c) {
  let b = noiseCache.get(c);
  if (!b) {
    b = c.createBuffer(1, c.sampleRate, c.sampleRate);
    const d = b.getChannelData(0);
    for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
    noiseCache.set(c, b);
  }
  return b;
}
function tone(c, out, t, dur, midi, vel, kind) {
  const f = hz(midi), g = c.createGain(), srcs = [];
  g.connect(out);
  const osc = (type, fr, gain = 1, det = 0, dest = g) => {
    const o = c.createOscillator();
    o.type = type; o.frequency.value = fr; o.detune.value = det;
    srcs.push(o);
    if (gain === 1) o.connect(dest);
    else { const gg = c.createGain(); gg.gain.value = gain; o.connect(gg).connect(dest); }
    return o;
  };
  const lowpass = fr => { const lp = c.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = fr; lp.connect(g); return lp; };
  let a = 0.01, peak = 0.3, sus = 0.7, dec = 0.2, rel = 0.12;
  switch (kind) {
    case 'piano': osc('triangle', f); osc('sine', f * 2, 0.3); a = 0.004; peak = 0.34; sus = 0; dec = 1.4; rel = 0.15; break;
    case 'synth': { const lp = lowpass(Math.min(9000, f * 6)); osc('sawtooth', f, 0.6, -6, lp); osc('square', f, 0.3, 6, lp); peak = 0.2; sus = 0.8; rel = 0.1; break; }
    case 'strings': { const lp = lowpass(1800 + f); osc('sawtooth', f, 0.5, -8, lp); osc('sawtooth', f, 0.5, 8, lp); a = 0.14; peak = 0.17; sus = 0.9; rel = 0.35; break; }
    case 'flute': {
      const o = osc('sine', f); osc('triangle', f * 2, 0.06);
      const lfo = c.createOscillator(), lg = c.createGain();
      lfo.frequency.value = 5.2; lg.gain.value = f * 0.006; lfo.connect(lg).connect(o.frequency); srcs.push(lfo);
      a = 0.05; peak = 0.3; sus = 0.85; rel = 0.12; break;
    }
    case 'keys': osc('sine', f); osc('triangle', f, 0.3); osc('sine', f * 4, 0.05); a = 0.004; peak = 0.16; sus = 0; dec = 1.0; rel = 0.2; break;
    case 'pad': { const lp = lowpass(1400 + f * 0.5); osc('sawtooth', f, 0.5, -10, lp); osc('sawtooth', f, 0.5, 10, lp); a = 0.3; peak = 0.08; sus = 0.9; rel = 0.5; break; }
    case 'bass': { const lp = lowpass(700); osc('triangle', f, 1, 0, lp); osc('sawtooth', f, 0.35, 0, lp); a = 0.005; peak = 0.42; sus = 0.6; dec = 0.3; rel = 0.08; break; }
  }
  peak *= vel;
  const p = g.gain;
  p.setValueAtTime(0, t);
  p.linearRampToValueAtTime(peak, t + a);
  p.setTargetAtTime(peak * sus, t + a, dec / 3);
  p.setTargetAtTime(0, t + Math.max(dur, a), rel / 3);
  const end = t + Math.max(dur, a) + rel * 3 + 0.05;
  srcs.forEach(o => { o.start(t); o.stop(end); });
}
function drum(c, out, t, kind, vel) {
  const g = c.createGain();
  g.connect(out);
  const env = (peak, len) => { g.gain.setValueAtTime(peak * vel, t); g.gain.exponentialRampToValueAtTime(0.0001, t + len); };
  if (kind === 'kick') {
    const o = c.createOscillator();
    o.frequency.setValueAtTime(140, t); o.frequency.exponentialRampToValueAtTime(42, t + 0.14);
    env(0.9, 0.32); o.connect(g); o.start(t); o.stop(t + 0.35);
  } else {
    const n = c.createBufferSource(), f = c.createBiquadFilter();
    n.buffer = noise(c);
    if (kind === 'hat') { f.type = 'highpass'; f.frequency.value = 7500; env(0.18, 0.05); }
    else {
      f.type = 'bandpass'; f.frequency.value = 1800; f.Q.value = 0.7; env(0.45, 0.17);
      const o = c.createOscillator(), og = c.createGain();
      o.type = 'triangle'; o.frequency.value = 190;
      og.gain.setValueAtTime(0.25 * vel, t); og.gain.exponentialRampToValueAtTime(0.0001, t + 0.09);
      o.connect(og).connect(out); o.start(t); o.stop(t + 0.1);
    }
    n.connect(f).connect(g); n.start(t, Math.random() * 0.5); n.stop(t + 0.3);
  }
}
function click(c, t, accent) {
  const o = c.createOscillator(), g = c.createGain();
  o.frequency.value = accent ? 1600 : 1100;
  g.gain.setValueAtTime(0.35, t); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.04);
  o.connect(g).connect(master); o.start(t); o.stop(t + 0.05);
}

// ===== 伴奏づけ（再生・MIDI・WAV で共通） =====
const DRUM_PAT = {
  '8beat': { kick: [0, 8, 10], snare: [4, 12], hat: [0, 2, 4, 6, 8, 10, 12, 14] },
  four: { kick: [0, 4, 8, 12], snare: [4, 12], hat: [2, 6, 10, 14] },
  slow: { kick: [0, 10], snare: [8], hat: [0, 4, 8, 12] },
};
function voicing(ch) {
  return ch.iv.map(iv => { let m = 48 + pcOf(ch.root + iv); while (m < 55) m += 12; return m; }).sort((a, b) => a - b);
}
function arrange(s) {
  const ev = [], st = s.style, segLen = SPB / s.chordRate;
  for (const n of s.notes) ev.push({ s: n.s, l: n.l, p: n.p, v: 0.9, part: 'lead' });
  for (let i = 0; i < s.bars * s.chordRate; i++) {
    const ch = parseChord(s.chords[i]);
    if (!ch) continue;
    const a = i * segLen, vo = voicing(ch);
    if (st.chord === 'pad') vo.forEach(p => ev.push({ s: a, l: segLen, p, v: 1, part: 'pad' }));
    else if (st.chord === 'block') for (let k = 0; k < segLen; k += 4) vo.forEach(p => ev.push({ s: a + k, l: 3, p, v: k % 8 ? 0.8 : 1, part: 'keys' }));
    else if (st.chord === 'arp') {
      const seq = [...vo, vo[0] + 12], order = [0, 1, 2, 3, 2, 1];
      for (let k = 0; k < segLen; k += 2) ev.push({ s: a + k, l: 2, p: seq[order[(k / 2) % order.length] % seq.length], v: 1, part: 'keys' });
    }
    if (st.bass !== 'off') {
      const b = 36 + ch.bass, stepB = st.bass === '8th' ? 2 : 4;
      for (let k = 0; k < segLen; k += stepB) ev.push({ s: a + k, l: stepB - 1, p: b, v: k % 4 ? 0.75 : 1, part: 'bass' });
    }
  }
  const pat = DRUM_PAT[st.drums];
  if (pat) for (let b = 0; b < s.bars; b++) for (const kind in pat) for (const k of pat[kind]) ev.push({ s: b * SPB + k, l: 1, p: kind, v: 1, part: 'drum' });
  ev.sort((x, y) => x.s - y.s);
  return ev;
}
function playEvent(c, out, when, ev, sps) {
  if (ev.part === 'drum') drum(c, out, when, ev.p, ev.v);
  else tone(c, out, when, ev.l / sps * 0.95, ev.p, ev.v, ev.part === 'lead' ? song.style.lead : ev.part);
}

// ===== 再生 =====
let player = null;
function play() {
  if (player) return;
  const c = ensureAudio(), sps = song.bpm / 60 * 4, total = song.bars * SPB;
  let start = cursorStep >= total ? 0 : cursorStep;
  const bus = c.createGain();
  bus.connect(master);
  const events = arrange(song);
  let idx = events.findIndex(e => e.s >= start);
  player = { events, sps, total, bus, base: c.currentTime + 0.08 - start / sps, idx: idx < 0 ? events.length : idx, srcs: [] };
  scheduleOverlay(start);
  player.timer = setInterval(tick, 25);
  tick();
  $('play').textContent = '■ 停止'; $('play').classList.add('on');
  requestAnimationFrame(anim);
}
function tick() {
  const p = player;
  if (!p) return;
  const horizon = ctx.currentTime + 0.2;
  for (;;) {
    if (p.idx >= p.events.length) {
      const endT = p.base + p.total / p.sps;
      if ($('loop').checked) {
        if (endT < horizon) {             // 次の周回（編集を反映）
          p.base = endT; p.events = arrange(song); p.total = song.bars * SPB; p.idx = 0;
          scheduleOverlay(0);
          continue;
        }
      } else if (ctx.currentTime > endT + 0.2) { stop(); cursorStep = 0; draw(); }
      return;
    }
    const ev = p.events[p.idx], when = p.base + ev.s / p.sps;
    if (when > horizon) return;
    if (ev.s < p.total) playEvent(ctx, p.bus, Math.max(when, ctx.currentTime), ev, p.sps);
    p.idx++;
  }
}
function scheduleOverlay(startStep) {
  const p = player;
  if (!$('overlay').checked || !rec || !rec.buffer || rec.bpm !== song.bpm) return;
  const src = ctx.createBufferSource(), g = ctx.createGain();
  src.buffer = rec.buffer; g.gain.value = 0.9;
  src.connect(g).connect(p.bus);
  let when = p.base + startStep / p.sps, off = rec.gridOffset + startStep / p.sps;
  if (off < 0) { when -= off; off = 0; }
  if (off >= rec.buffer.duration) return;
  const lateBy = Math.max(0, ctx.currentTime - when);
  src.start(when + lateBy, off + lateBy, Math.max(0.01, (p.total - startStep) / p.sps - lateBy));
  p.srcs.push(src);
}
function stop() {
  const p = player;
  if (!p) return;
  player = null;
  clearInterval(p.timer);
  p.bus.gain.setTargetAtTime(0, ctx.currentTime, 0.02);
  p.srcs.forEach(s => { try { s.stop(ctx.currentTime + 0.1); } catch { } });
  setTimeout(() => p.bus.disconnect(), 300);
  $('play').textContent = '▶ 再生'; $('play').classList.remove('on');
  draw();
}
const playStep = () => (player ? (ctx.currentTime - player.base) * player.sps : null);
function anim() {
  if (!player) return;
  const s = playStep();
  if (s !== null && s >= 0) {
    const x = xOf(s);
    if (x > W - 40 || x < KW) { view.sx = Math.max(0, s * view.px - 40); clampView(); }
  }
  draw();
  requestAnimationFrame(anim);
}
function previewNote(m) {
  const c = ensureAudio();
  tone(c, master, c.currentTime + 0.01, 0.25, m, 0.8, song.style.lead);
}
function previewChord(name) {
  const ch = parseChord(name);
  if (!ch) return;
  const c = ensureAudio();
  voicing(ch).forEach(p => tone(c, master, c.currentTime + 0.01, 0.6, p, 1, 'keys'));
  tone(c, master, c.currentTime + 0.01, 0.6, 36 + ch.bass, 1, 'bass');
}

// ===== ピアノロール =====
const cv = $('roll'), g2 = cv.getContext('2d');
const KW = 52, RULER = 20, CHORD = 28, HH = RULER + CHORD;
const view = { sx: 0, sy: 0, px: 16, row: 14 };
let W = 0, H = 0, DPR = 1;
const xOf = step => KW + step * view.px - view.sx;
const yOf = m => HH + (HIGH - m) * view.row - view.sy;
const stepAt = x => (x - KW + view.sx) / view.px;
const midiAt = y => HIGH - Math.floor((y - HH + view.sy) / view.row);
const gridQ = () => +$('quant').value;

function resize() {
  const r = cv.parentElement.getBoundingClientRect();
  DPR = window.devicePixelRatio || 1; W = r.width; H = r.height;
  cv.width = Math.round(W * DPR); cv.height = Math.round(H * DPR);
  clampView(); draw();
}
function clampView() {
  view.sy = clamp(view.sy, 0, Math.max(0, (HIGH - LOW + 1) * view.row - (H - HH)));
  view.sx = clamp(view.sx, 0, Math.max(0, (song.bars + 8) * SPB * view.px - (W - KW)));
}
function rr(c, x, y, w, h, r) { c.beginPath(); c.roundRect ? c.roundRect(x, y, w, h, r) : c.rect(x, y, w, h); }

function draw() {
  const c = g2;
  c.setTransform(DPR, 0, 0, DPR, 0, 0);
  c.fillStyle = '#15151c'; c.fillRect(0, 0, W, H);
  const sc = scalePcs(song.key), total = song.bars * SPB, segLen = SPB / song.chordRate;

  // --- 本体 ---
  c.save(); c.beginPath(); c.rect(KW, HH, W - KW, H - HH); c.clip();
  for (let m = HIGH; m >= LOW; m--) {
    const y = yOf(m);
    if (y > H || y + view.row < HH) continue;
    const pc = pcOf(m);
    c.fillStyle = pc === song.key.tonic ? '#262634' : sc.includes(pc) ? '#1e1e28' : '#17171d';
    c.fillRect(KW, y, W - KW, view.row);
    c.fillStyle = pc === 0 ? '#2e2e3c' : '#121217';
    c.fillRect(KW, y + view.row - 1, W - KW, 1);
  }
  const s0 = Math.max(0, Math.floor(stepAt(KW))), s1 = Math.ceil(stepAt(W));
  for (let s = s0; s <= s1; s++) {
    if (s % 4 && view.px < 9) continue;
    const x = Math.round(xOf(s)) + 0.5;
    c.strokeStyle = s % SPB === 0 ? '#4a4a5c' : s % 4 === 0 ? '#2c2c38' : '#1f1f28';
    c.beginPath(); c.moveTo(x, HH); c.lineTo(x, H); c.stroke();
  }
  const xe = xOf(total);
  if (xe < W) { c.fillStyle = 'rgba(0,0,0,0.4)'; c.fillRect(Math.max(KW, xe), HH, W, H); }

  // 音符
  c.font = '10px sans-serif';
  for (const n of song.notes) {
    const x = xOf(n.s), y = yOf(n.p), w = n.l * view.px;
    if (x > W || x + w < KW || y > H || y + view.row < HH) continue;
    c.fillStyle = n === sel ? '#ffd166' : '#5cc8f0';
    rr(c, x + 1, y + 1, Math.max(2, w - 2), view.row - 2, 3); c.fill();
    if (w > 28) { c.fillStyle = '#0c2430'; c.fillText(noteName(n.p), x + 4, y + view.row - 4); }
  }
  // 鼻歌の音程の線
  const sps = song.bpm / 60 * 4;
  c.lineWidth = 1.5; c.strokeStyle = 'rgba(255, 150, 90, 0.8)';
  if (rec && rec.disp && rec.bpm === song.bpm) {
    const d = rec.disp, tr = rec.track;
    const i0 = Math.max(0, Math.floor(((stepAt(KW) / sps) + rec.gridOffset - tr.off) / tr.hop));
    const i1 = Math.min(d.length, Math.ceil(((stepAt(W) / sps) + rec.gridOffset - tr.off) / tr.hop));
    c.beginPath();
    let pen = false;
    for (let i = i0; i < i1; i++) {
      if (isNaN(d[i])) { pen = false; continue; }
      const x = xOf((i * tr.hop + tr.off - rec.gridOffset) * sps), y = yOf(d[i]) + view.row / 2;
      pen ? c.lineTo(x, y) : c.moveTo(x, y); pen = true;
    }
    c.stroke();
  }
  if (liveTrail.length) {
    c.strokeStyle = 'rgba(255, 90, 110, 0.9)';
    c.beginPath();
    let pen = false;
    for (const pt of liveTrail) {
      if (pt.m === null) { pen = false; continue; }
      const x = xOf(pt.step), y = yOf(pt.m) + view.row / 2;
      pen ? c.lineTo(x, y) : c.moveTo(x, y); pen = true;
    }
    c.stroke();
  }
  c.lineWidth = 1;

  if (!song.notes.length && !recState) {
    c.fillStyle = '#6a6a80'; c.font = '16px sans-serif'; c.textAlign = 'center';
    c.fillText('「● 録音」を押して鼻歌を歌うか、音声ファイルを読み込んでください', KW + (W - KW) / 2, HH + (H - HH) / 2 - 10);
    c.font = '13px sans-serif';
    c.fillText('（ここをクリックして手で音を置くこともできます）', KW + (W - KW) / 2, HH + (H - HH) / 2 + 14);
    c.textAlign = 'left';
  }
  c.restore();

  // --- 上の段：小節番号・コード ---
  c.fillStyle = '#1c1c26'; c.fillRect(0, 0, W, HH);
  c.save(); c.beginPath(); c.rect(KW, 0, W - KW, HH); c.clip();
  c.font = '11px sans-serif';
  for (let b = Math.max(0, Math.floor(s0 / SPB)); b * SPB <= s1; b++) {
    const x = xOf(b * SPB);
    c.fillStyle = b < song.bars ? '#9a9ab0' : '#4a4a58';
    c.fillText(String(b + 1), x + 4, 14);
    c.fillStyle = '#3a3a4a'; c.fillRect(Math.round(x), 0, 1, HH);
  }
  c.font = '600 13px sans-serif';
  for (let i = 0; i < song.bars * song.chordRate; i++) {
    const x = xOf(i * segLen), w = segLen * view.px;
    if (x > W || x + w < KW) continue;
    c.fillStyle = '#262634'; rr(c, x + 2, RULER + 2, w - 4, CHORD - 6, 4); c.fill();
    c.fillStyle = song.chords[i] ? '#f0e6ff' : '#55556a';
    c.fillText(song.chords[i] || '—', x + 8, RULER + 18);
  }
  // 再生開始位置
  const cx = xOf(cursorStep);
  c.fillStyle = '#7ee081';
  c.beginPath(); c.moveTo(cx - 6, 0); c.lineTo(cx + 6, 0); c.lineTo(cx, 9); c.fill();
  c.restore();

  // 再生位置
  const ps = playStep();
  if (ps !== null && ps >= 0) {
    const x = xOf(ps % (player.total || 1));
    if (x >= KW) { c.fillStyle = '#ff5c6c'; c.fillRect(x, 0, 2, H); }
  }

  // --- 左の鍵盤 ---
  c.save(); c.beginPath(); c.rect(0, HH, KW, H - HH); c.clip();
  c.font = '10px sans-serif';
  for (let m = HIGH; m >= LOW; m--) {
    const y = yOf(m);
    if (y > H || y + view.row < HH) continue;
    const black = [1, 3, 6, 8, 10].includes(pcOf(m));
    c.fillStyle = black ? '#2a2a32' : '#d8d8e0';
    c.fillRect(0, y, KW - 1, view.row - 1);
    if (pcOf(m) === 0) { c.fillStyle = '#333'; c.fillText(noteName(m), 4, y + view.row - 3); }
  }
  c.restore();
  c.fillStyle = '#1c1c26'; c.fillRect(0, 0, KW, HH);
  c.fillStyle = '#ffd166'; c.font = '600 13px sans-serif';
  c.fillText(keyName(song.key), 8, RULER + 18);
}

// ===== 編集（マウス・タッチ） =====
let drag = null;
function noteAt(step, m) {
  for (let i = song.notes.length - 1; i >= 0; i--) {
    const n = song.notes[i];
    if (n.p === m && step >= n.s && step < n.s + n.l) return n;
  }
  return null;
}
const posOf = e => { const r = cv.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; };

cv.addEventListener('pointerdown', e => {
  if (e.button === 2) return;
  ensureAudio();
  hideChordMenu();
  const { x, y } = posOf(e);
  if (y < HH && x >= KW) {
    const step = stepAt(x);
    if (y < RULER) {
      cursorStep = Math.max(0, Math.floor(step / 4) * 4);
      if (player) { stop(); play(); }
    } else {
      const i = Math.floor(step / (SPB / song.chordRate));
      if (i >= 0 && i < song.bars * song.chordRate) openChordMenu(i, x);
    }
    draw();
    return;
  }
  if (x < KW) { if (y >= HH) previewNote(midiAt(y)); return; }
  if (y < HH) return;
  cv.setPointerCapture(e.pointerId);
  const step = stepAt(x), m = midiAt(y), q = gridQ(), hit = noteAt(step, m), snap = snapshot();
  if (hit) {
    sel = hit;
    const edge = xOf(hit.s + hit.l) - x < Math.min(8, hit.l * view.px / 3);
    drag = { mode: edge ? 'resize' : 'move', note: hit, step0: step, m0: m, os: hit.s, op: hit.p, snap, changed: false };
    if (!edge) previewNote(hit.p);
  } else if (e.pointerType === 'touch') {
    drag = { mode: 'pan', cx: e.clientX, cy: e.clientY, sx: view.sx, sy: view.sy, step, m, snap, moved: false };
  } else {
    const n = { s: Math.max(0, Math.floor(step / q) * q), l: q, p: clamp(m, LOW, HIGH) };
    song.notes.push(n); sel = n; previewNote(n.p);
    drag = { mode: 'resize', note: n, os: n.s, snap, changed: true };
  }
  draw();
});
cv.addEventListener('pointermove', e => {
  const { x, y } = posOf(e);
  if (!drag) {
    let cur = 'crosshair';
    if (y >= HH && x >= KW) {
      const n = noteAt(stepAt(x), midiAt(y));
      if (n) cur = xOf(n.s + n.l) - x < Math.min(8, n.l * view.px / 3) ? 'ew-resize' : 'grab';
    } else cur = 'pointer';
    cv.style.cursor = cur;
    return;
  }
  const step = stepAt(x), m = midiAt(y), q = gridQ(), n = drag.note;
  if (drag.mode === 'pan') {
    const dx = e.clientX - drag.cx, dy = e.clientY - drag.cy;
    if (Math.abs(dx) + Math.abs(dy) > 6) drag.moved = true;
    view.sx = drag.sx - dx; view.sy = drag.sy - dy; clampView();
  } else if (drag.mode === 'move') {
    const ns = Math.max(0, drag.os + Math.round((step - drag.step0) / q) * q), np = clamp(drag.op + m - drag.m0, LOW, HIGH);
    if (ns !== n.s || np !== n.p) {
      if (np !== n.p) previewNote(np);
      n.s = ns; n.p = np; drag.changed = true;
    }
  } else {
    const l = Math.max(q, Math.round(step / q) * q - drag.os);
    if (l !== n.l) { n.l = l; drag.changed = true; }
  }
  draw();
});
cv.addEventListener('pointerup', () => {
  if (!drag) return;
  if (drag.mode === 'pan' && !drag.moved) {        // タッチで軽くタップ → 音を置く
    const q = gridQ(), n = { s: Math.max(0, Math.floor(drag.step / q) * q), l: q, p: clamp(drag.m, LOW, HIGH) };
    song.notes.push(n); sel = n; previewNote(n.p); drag.changed = true;
  }
  if (drag.changed) { pushUndo(drag.snap); afterEdit(); }
  drag = null;
  draw();
});
cv.addEventListener('contextmenu', e => {
  e.preventDefault();
  const { x, y } = posOf(e), n = noteAt(stepAt(x), midiAt(y));
  if (n) deleteNote(n);
});
cv.addEventListener('dblclick', e => {
  const { x, y } = posOf(e), n = noteAt(stepAt(x), midiAt(y));
  if (n) deleteNote(n);
});
cv.addEventListener('wheel', e => {
  e.preventDefault();
  if (e.ctrlKey || e.metaKey) {
    const { x } = posOf(e), st = stepAt(x);
    view.px = clamp(view.px * Math.exp(-e.deltaY * 0.01), 4, 60);
    view.sx = st * view.px - (x - KW);
  } else {
    let dx = e.deltaX, dy = e.deltaY;
    if (e.shiftKey && !dx) { dx = dy; dy = 0; }
    view.sx += dx; view.sy += dy;
  }
  clampView(); draw();
}, { passive: false });

function deleteNote(n) {
  pushUndo();
  song.notes = song.notes.filter(x => x !== n);
  if (sel === n) sel = null;
  afterEdit(); draw();
}
function afterEdit() {
  song.notes.sort((a, b) => a.s - b.s || a.p - b.p);
  const end = song.notes.reduce((a, x) => Math.max(a, x.s + x.l), 0);
  if (end > song.bars * SPB) { song.bars = Math.ceil(end / SPB); fitChords(); syncUI(); }
  save();
}
function fitChords(s = song) {
  const n = s.bars * s.chordRate;
  while (s.chords.length < n) s.chords.push('');
  s.chords.length = n;
}

// コード選択メニュー
const chordMenu = $('chordMenu');
let chordIdx = -1;
function openChordMenu(i, x) {
  chordIdx = i;
  const box = chordMenu.querySelector('.opts');
  box.innerHTML = '';
  const add = (label, name) => {
    const b = document.createElement('button');
    b.textContent = label;
    b.onclick = () => setChord(name);
    box.appendChild(b);
  };
  diatonic(song.key).forEach(c => add(c.name, c.name));
  add('なし', '');
  const inp = chordMenu.querySelector('input');
  inp.value = song.chords[i] || '';
  chordMenu.style.left = Math.min(x, W - 240) + 'px';
  chordMenu.style.top = HH + 'px';
  chordMenu.style.display = 'block';
  inp.focus(); inp.select();
}
function hideChordMenu() { chordMenu.style.display = 'none'; chordIdx = -1; }
function setChord(name) {
  if (chordIdx < 0) return;
  pushUndo();
  song.chords[chordIdx] = name;
  previewChord(name);
  hideChordMenu(); save(); draw();
}
chordMenu.querySelector('input').addEventListener('keydown', e => {
  e.stopPropagation();
  if (e.key === 'Escape') hideChordMenu();
  if (e.key !== 'Enter') return;
  const v = e.target.value.trim();
  if (v && !parseChord(v)) { toast('読めないコード名です（例：C, Am7, Fmaj7, G/B, Dsus4）'); return; }
  setChord(v);
});

// ===== 元に戻す =====
const undoStack = [], redoStack = [];
const snapshot = () => JSON.stringify({ notes: song.notes, chords: song.chords, key: song.key, bars: song.bars, bpm: song.bpm, chordRate: song.chordRate });
function pushUndo(s = snapshot()) { undoStack.push(s); if (undoStack.length > 200) undoStack.shift(); redoStack.length = 0; }
function restore(s) { Object.assign(song, JSON.parse(s)); sel = null; syncUI(); save(); draw(); }
function undo() { if (undoStack.length) { redoStack.push(snapshot()); restore(undoStack.pop()); } }
function redo() { if (redoStack.length) { undoStack.push(snapshot()); restore(redoStack.pop()); } }

// ===== 保存・共有 =====
const save = () => localStorage.setItem('hanauta-song', JSON.stringify(song));
function normalize(o) {
  const s = defaultSong();
  if (!o || typeof o !== 'object') return s;
  s.title = String(o.title || '');
  s.bpm = clamp(+o.bpm || 100, 40, 240);
  if (o.key && o.key.tonic >= 0 && o.key.tonic < 12) s.key = { tonic: o.key.tonic | 0, mode: o.key.mode === 'minor' ? 'minor' : 'major' };
  s.chordRate = o.chordRate === 2 ? 2 : 1;
  s.notes = (o.notes || []).filter(n => n && n.l > 0).map(n => ({ s: Math.max(0, n.s | 0), l: Math.max(1, n.l | 0), p: clamp(n.p | 0, LOW, HIGH) }));
  s.bars = clamp(+o.bars || 8, 1, 256);
  s.chords = (o.chords || []).map(c => (parseChord(c) ? c : ''));
  if (o.style) for (const k in s.style) if (o.style[k]) s.style[k] = o.style[k];
  fitChords(s);
  return s;
}
const b64u = bytes => { let s = ''; for (let i = 0; i < bytes.length; i += 0x8000) s += String.fromCharCode(...bytes.subarray(i, i + 0x8000)); return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, ''); };
const unb64u = str => Uint8Array.from(atob(str.replace(/-/g, '+').replace(/_/g, '/')), ch => ch.charCodeAt(0));
async function pipe(bytes, stream) { return new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(stream)).arrayBuffer()); }
async function packSong() {
  const o = { t: song.title, b: song.bpm, k: [song.key.tonic, song.key.mode === 'minor' ? 1 : 0], r: song.chordRate, bars: song.bars,
    n: song.notes.flatMap(n => [n.s, n.l, n.p]), c: song.chords, st: song.style };
  const raw = new TextEncoder().encode(JSON.stringify(o));
  if (window.CompressionStream) return '1' + b64u(await pipe(raw, new CompressionStream('deflate-raw')));
  return '0' + b64u(raw);
}
async function unpackSong(str) {
  let bytes = unb64u(str.slice(1));
  if (str[0] === '1') bytes = await pipe(bytes, new DecompressionStream('deflate-raw'));
  const o = JSON.parse(new TextDecoder().decode(bytes)), notes = [];
  for (let i = 0; i + 2 < (o.n || []).length; i += 3) notes.push({ s: o.n[i], l: o.n[i + 1], p: o.n[i + 2] });
  return normalize({ title: o.t, bpm: o.b, key: { tonic: o.k[0], mode: o.k[1] ? 'minor' : 'major' }, chordRate: o.r, bars: o.bars, notes, chords: o.c, style: o.st });
}

function download(blob, name) {
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob); a.download = name;
  document.body.appendChild(a); a.click(); a.remove();
  setTimeout(() => URL.revokeObjectURL(a.href), 5000);
}
const fileBase = () => (song.title || '鼻歌スケッチ').replace(/[\\/:*?"<>|]/g, '_');

function midiBytes() {
  const TPS = 120; // 16分 = 120 tick（4分 = 480）
  const vlq = n => { const b = [n & 0x7f]; while ((n >>= 7)) b.unshift((n & 0x7f) | 0x80); return b; };
  const track = evs => {   // evs: [tick, bytes[]]
    evs.sort((a, b) => a[0] - b[0] || a[2] - b[2]);
    const out = [];
    let last = 0;
    for (const [t, bytes] of evs) { out.push(...vlq(t - last), ...bytes); last = t; }
    out.push(0, 0xff, 0x2f, 0);
    return [0x4d, 0x54, 0x72, 0x6b, (out.length >>> 24) & 255, (out.length >>> 16) & 255, (out.length >>> 8) & 255, out.length & 255, ...out];
  };
  const text = s => { const b = [...new TextEncoder().encode(s)]; return [...vlq(b.length), ...b]; };
  const us = Math.round(60000000 / song.bpm);
  const tracks = [track([
    [0, [0xff, 0x03, ...text(song.title || 'hanauta')], 0],
    [0, [0xff, 0x51, 0x03, (us >> 16) & 255, (us >> 8) & 255, us & 255], 0],
    [0, [0xff, 0x58, 0x04, 4, 2, 24, 8], 0],
  ])];
  const ev = arrange(song);
  const LEAD_PROG = { piano: 0, synth: 81, strings: 48, flute: 73 };
  const parts = [
    { name: 'Melody', ch: 0, prog: LEAD_PROG[song.style.lead], f: e => e.part === 'lead' },
    { name: 'Chords', ch: 1, prog: song.style.chord === 'pad' ? 89 : 4, f: e => e.part === 'keys' || e.part === 'pad' },
    { name: 'Bass', ch: 2, prog: 33, f: e => e.part === 'bass' },
    { name: 'Drums', ch: 9, prog: null, f: e => e.part === 'drum' },
  ];
  const DRUM_NOTE = { kick: 36, snare: 38, hat: 42 };
  for (const pt of parts) {
    const list = ev.filter(pt.f);
    if (!list.length) continue;
    const evs = [[0, [0xff, 0x03, ...text(pt.name)], 0]];
    if (pt.prog !== null) evs.push([0, [0xc0 | pt.ch, pt.prog], 1]);
    for (const e of list) {
      const p = pt.ch === 9 ? DRUM_NOTE[e.p] : e.p, v = clamp(Math.round(e.v * 100), 1, 127);
      evs.push([e.s * TPS, [0x90 | pt.ch, p, v], 3]);
      evs.push([(e.s + e.l) * TPS - (pt.ch === 9 ? 0 : 1), [0x80 | pt.ch, p, 0], 2]);
    }
    tracks.push(track(evs));
  }
  const head = [0x4d, 0x54, 0x68, 0x64, 0, 0, 0, 6, 0, 1, 0, tracks.length, (TPS * 4) >> 8, (TPS * 4) & 255];
  return new Uint8Array([...head, ...tracks.flat()]);
}
async function renderWav() {
  const sps = song.bpm / 60 * 4, sr = 44100, len = song.bars * SPB / sps + 2;
  const oc = new OfflineAudioContext(2, Math.ceil(len * sr), sr), bus = makeBus(oc);
  for (const ev of arrange(song)) playEvent(oc, bus, 0.05 + ev.s / sps, ev, sps);
  const buf = await oc.startRendering(), n = buf.length, ch = [buf.getChannelData(0), buf.getChannelData(1)];
  const dv = new DataView(new ArrayBuffer(44 + n * 4));
  const str = (o, s) => [...s].forEach((c, i) => dv.setUint8(o + i, c.charCodeAt(0)));
  str(0, 'RIFF'); dv.setUint32(4, 36 + n * 4, true); str(8, 'WAVE'); str(12, 'fmt ');
  dv.setUint32(16, 16, true); dv.setUint16(20, 1, true); dv.setUint16(22, 2, true); dv.setUint32(24, sr, true);
  dv.setUint32(28, sr * 4, true); dv.setUint16(32, 4, true); dv.setUint16(34, 16, true); str(36, 'data'); dv.setUint32(40, n * 4, true);
  for (let i = 0, o = 44; i < n; i++) for (let k = 0; k < 2; k++, o += 2) dv.setInt16(o, clamp(ch[k][i], -1, 1) * 0x7fff, true);
  return new Blob([dv], { type: 'audio/wav' });
}

// ===== 画面とボタン =====
function msg(s) { $('msg').textContent = s; }
function toast(s) { const t = $('toast'); t.textContent = s; t.classList.add('show'); clearTimeout(toast.t); toast.t = setTimeout(() => t.classList.remove('show'), 2500); }

const keySel = $('key');
for (const mode of ['major', 'minor']) for (let t = 0; t < 12; t++) {
  const o = document.createElement('option');
  o.value = `${t}:${mode}`; o.textContent = keyName({ tonic: t, mode }) + (mode === 'major' ? '（メジャー）' : '（マイナー）');
  keySel.appendChild(o);
}
function syncUI() {
  $('title').value = song.title;
  $('bpm').value = song.bpm;
  keySel.value = `${song.key.tonic}:${song.key.mode}`;
  $('bars').value = song.bars;
  $('rate').value = song.chordRate;
  $('lead').value = song.style.lead; $('chordStyle').value = song.style.chord;
  $('bass').value = song.style.bass; $('drums').value = song.style.drums;
  $('retrans').disabled = !rec;
}
const restart = () => { if (player) { stop(); play(); } };

$('rec').onclick = () => (recState ? stopRec() : startRec());
$('fileBtn').onclick = () => $('file').click();
// ファイルをドラッグ＆ドロップでも読み込めるように
window.addEventListener('dragover', e => { if (e.dataTransfer.types.includes('Files')) e.preventDefault(); });
window.addEventListener('drop', e => {
  const f = e.dataTransfer.files[0];
  if (!f) return;
  e.preventDefault();
  importFile(f);
});
$('file').onchange = e => { const f = e.target.files[0]; if (f) importFile(f); e.target.value = ''; };
$('play').onclick = () => (player ? stop() : play());
$('title').oninput = e => { song.title = e.target.value; save(); };
$('bpm').onchange = e => { pushUndo(); song.bpm = clamp(+e.target.value || 100, 40, 240); syncUI(); save(); restart(); draw(); };
keySel.onchange = () => { pushUndo(); const [t, m] = keySel.value.split(':'); song.key = { tonic: +t, mode: m }; save(); draw(); };
$('bars').onchange = e => {
  pushUndo();
  const need = Math.ceil(song.notes.reduce((a, x) => Math.max(a, x.s + x.l), 0) / SPB);
  song.bars = clamp(Math.max(need, +e.target.value || 1), 1, 256);
  fitChords(); syncUI(); save(); clampView(); draw();
};
$('rate').onchange = () => { pushUndo(); song.chordRate = +$('rate').value; song.chords = estimateChords(); save(); draw(); };
for (const [id, k] of [['lead', 'lead'], ['chordStyle', 'chord'], ['bass', 'bass'], ['drums', 'drums']]) {
  $(id).onchange = e => { song.style[k] = e.target.value; save(); if (k === 'lead') previewNote(72); };
}
function transpose(d) {
  pushUndo();
  song.notes.forEach(n => (n.p = clamp(n.p + d, LOW, HIGH)));
  song.chords = song.chords.map(c => transposeChord(c, d));
  song.key = { ...song.key, tonic: pcOf(song.key.tonic + d) };
  if (rec && rec.disp) rec.disp = rec.disp.map(v => v + d);
  syncUI(); save(); draw(); restart();
  msg(`キー ${keyName(song.key)} に移調しました`);
}
$('tup').onclick = () => transpose(1);
$('tdown').onclick = () => transpose(-1);
$('autoChord').onclick = () => { pushUndo(); song.chords = estimateChords(); save(); draw(); msg('メロディからコードを付け直しました'); };
$('undo').onclick = undo;
$('redo').onclick = redo;
$('retrans').onclick = () => { if (rec) { transcribe(); $('settings').open = false; } };
$('share').onclick = async () => {
  const url = location.origin + location.pathname + '#s=' + await packSong();
  try { await navigator.clipboard.writeText(url); toast('リンクをコピーしました'); }
  catch { prompt('このリンクをコピーしてください', url); }
  if (/^(localhost|127\.|\[::1\])/.test(location.hostname)) msg('※ いまは手元のサーバーなので、このリンクは他の人のパソコンでは開けません（公開すれば開けます）');
};
$('midi').onclick = () => download(new Blob([midiBytes()], { type: 'audio/midi' }), fileBase() + '.mid');
$('wav').onclick = async () => { msg('WAV を書き出し中…'); download(await renderWav(), fileBase() + '.wav'); msg('WAV を書き出しました'); };
$('newSong').onclick = () => {
  if (!confirm('いまの曲を消して新しく始めますか？（↶ で戻せます）')) return;
  pushUndo(); stop();
  const keepStyle = song.style;
  song = defaultSong(); song.style = keepStyle;
  rec = null; sel = null; cursorStep = 0;
  syncUI(); save(); draw();
};

window.addEventListener('keydown', e => {
  if (/INPUT|SELECT|TEXTAREA/.test(e.target.tagName) && e.target.type !== 'checkbox') return;
  const mod = e.metaKey || e.ctrlKey;
  if (e.code === 'Space') { e.preventDefault(); player ? stop() : play(); }
  else if (mod && e.key.toLowerCase() === 'z') { e.preventDefault(); e.shiftKey ? redo() : undo(); }
  else if (e.key.toLowerCase() === 'r' && !mod) { recState ? stopRec() : startRec(); }
  else if (e.key === 'Escape') { hideChordMenu(); sel = null; draw(); }
  else if (sel && (e.key === 'Delete' || e.key === 'Backspace')) { e.preventDefault(); deleteNote(sel); }
  else if (sel && e.key.startsWith('Arrow')) {
    e.preventDefault();
    pushUndo();
    const q = gridQ();
    if (e.key === 'ArrowUp') sel.p = clamp(sel.p + (e.shiftKey ? 12 : 1), LOW, HIGH);
    if (e.key === 'ArrowDown') sel.p = clamp(sel.p - (e.shiftKey ? 12 : 1), LOW, HIGH);
    if (e.key === 'ArrowLeft') sel.s = Math.max(0, sel.s - q);
    if (e.key === 'ArrowRight') sel.s += q;
    if (e.key === 'ArrowUp' || e.key === 'ArrowDown') previewNote(sel.p);
    afterEdit(); draw();
  }
});
document.addEventListener('pointerdown', e => { if (!chordMenu.contains(e.target) && e.target !== cv) hideChordMenu(); });
window.addEventListener('resize', resize);

// ===== 起動 =====
(async () => {
  const h = location.hash;
  if (h.startsWith('#s=')) {
    try { song = await unpackSong(h.slice(3)); msg(`共有された「${song.title || '無題'}」を開きました。▶ 再生で聴けます`); }
    catch { msg('リンクが壊れているようです'); }
    history.replaceState(null, '', location.pathname);
  } else {
    try { const s = localStorage.getItem('hanauta-song'); if (s) song = normalize(JSON.parse(s)); } catch { }
  }
  syncUI();
  resize();
  const mid = song.notes.length ? median(song.notes.map(n => n.p)) : 66;
  view.sy = (HIGH - mid) * view.row - (H - HH) / 2;
  clampView(); draw();
})();

// テスト用（合成した音声を流し込む）
window.hanauta = { loadRecording, get song() { return song; }, get rec() { return rec; }, midiBytes, renderWav, packSong, unpackSong };
