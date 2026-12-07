'use strict';
// 鼻歌スケッチ：鼻歌 → 音程検出(YIN) → 音符化・クオンタイズ → キー判定・コード付け → ジャンル別の伴奏つき再生 / MIDI・WAV・リンク共有
// トラックごとに鼻歌（口ドラム）を重ね録りできる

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
function rngOf(seed) {                  // mulberry32
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ===== 楽器 =====
const INSTS = {
  piano: { label: 'ピアノ', prog: 0 }, epiano: { label: 'エレピ', prog: 4 }, organ: { label: 'オルガン', prog: 16 },
  pluck: { label: 'アコギ', prog: 24 }, dist: { label: 'エレキギター', prog: 29 }, synth: { label: 'シンセリード', prog: 81 },
  square: { label: 'ピコピコ', prog: 80 }, strings: { label: 'ストリングス', prog: 48 }, brass: { label: 'ブラス', prog: 61 },
  flute: { label: 'フルート', prog: 73 }, bell: { label: '鉄琴', prog: 9 }, koto: { label: '琴', prog: 107 },
  pad: { label: 'パッド', prog: 89 }, stab: { label: 'シンセ和音', prog: 81 },
  bass: { label: 'ベース', prog: 33, role: 'bass' }, synthbass: { label: 'シンセベース', prog: 38, role: 'bass' },
  chipbass: { label: 'ピコピコベース', prog: 38, role: 'bass' },
  drums: { label: 'ドラム（口で）', prog: null, role: 'drums' },
};
const roleOf = inst => (INSTS[inst] && INSTS[inst].role) || 'melody';
const ROLE_JP = { melody: 'メロディ', bass: 'ベース', drums: 'ドラム' };
const TRACK_COLORS = ['#5cc8f0', '#f0a35c', '#9be07e', '#e07ec8', '#c8b0ff', '#ffd166', '#7ee0d8', '#ff8a8a'];

// ドラム（GM のノート番号で持つ）
const DRUM_KIT = { 36: 'kick', 37: 'rim', 38: 'snare', 39: 'clap', 42: 'hat', 45: 'tom', 46: 'ohat', 49: 'crash', 51: 'ride' };
const DRUM_NOTE = Object.fromEntries(Object.entries(DRUM_KIT).map(([k, v]) => [v, +k]));
const DRUM_ROWS = Object.keys(DRUM_KIT).map(Number);
const DRUM_JP = { kick: 'キック', rim: 'リム', snare: 'スネア', clap: 'クラップ', hat: 'ハイハット', tom: 'タム', ohat: 'オープンHH', crash: 'クラッシュ', ride: 'ライド' };
const snapDrum = m => DRUM_ROWS.reduce((a, b) => (Math.abs(b - m) < Math.abs(a - m) ? b : a));

// ===== 伴奏パターン（1区間 = 16分 16個ぶん。2拍ごとのときは前半だけ使う） =====
const hits = list => (vo, a, len, add) => { for (const [k, l, v] of list) if (k < len) vo.forEach(p => add(a + k, Math.min(l, len - k), p, v)); };
const COMP = {
  block: { label: '4分刻み', f: hits([[0, 3, 1], [4, 3, 0.8], [8, 3, 0.9], [12, 3, 0.8]]) },
  eighth: { label: '8分刻み', f: hits([0, 2, 4, 6, 8, 10, 12, 14].map(k => [k, 1.6, k % 4 ? 0.7 : 1])) },
  sync: { label: 'シンコペーション', f: hits([[0, 3, 1], [3, 3, 0.8], [6, 4, 0.85], [10, 2, 0.8], [12, 4, 0.85]]) },
  offbeat: { label: '裏打ち', f: hits([[2, 1.5, 0.9], [6, 1.5, 0.9], [10, 1.5, 0.9], [14, 1.5, 0.9]]) },
  strum: {
    label: 'ストローク', f: (vo, a, len, add) => {
      for (const [k, l, v, dir] of [[0, 4, 1, 1], [4, 2, 0.7, 1], [6, 2, 0.75, -1], [10, 2, 0.8, -1], [12, 2, 0.7, 1], [14, 2, 0.75, -1]]) {
        if (k >= len) continue;
        (dir > 0 ? vo : [...vo].reverse()).forEach((p, i) => add(a + k + i * 0.08, Math.min(l, len - k), p, v * (1 - i * 0.06)));
      }
    },
  },
  arp: {
    label: 'アルペジオ', f: (vo, a, len, add) => {
      const seq = [...vo, vo[0] + 12], order = [0, 1, 2, 3, 2, 1];
      for (let k = 0; k < len; k += 2) add(a + k, 2, seq[order[(k / 2) % order.length] % seq.length], k % 4 ? 0.8 : 0.95);
    },
  },
  arp16: {
    label: '速いアルペジオ', f: (vo, a, len, add) => {
      const up = [...vo, ...vo.map(p => p + 12)], seq = [...up, ...up.slice(1, -1).reverse()];
      for (let k = 0; k < len; k++) add(a + k, 1, seq[k % seq.length], k % 4 ? 0.7 : 0.9);
    },
  },
  broken: {
    label: '分散和音', f: (vo, a, len, add, ch) => {
      const r = 48 + pcOf(ch.root), th = ch.iv[1], fi = ch.iv[2] || 7;
      const seq = [r - 12, r - 12 + fi, r, r + th, r + fi, r + th, r, r - 12 + fi];
      for (let k = 0; k < len; k += 2) add(a + k, 2.5, seq[(k / 2) % seq.length], k % 8 ? 0.7 : 0.9);
    },
  },
  charleston: { label: 'ジャズ風', f: hits([[0, 3, 0.9], [6, 3, 0.8], [8, 3, 0.85], [14, 2, 0.75]]) },
  bossa: { label: 'ボサノバ', f: hits([[0, 2, 0.9], [3, 2, 0.8], [6, 3, 0.85], [10, 2, 0.8], [13, 3, 0.85]]) },
  bounce: { label: 'ズンチャッ', f: hits([[4, 3, 0.85], [12, 3, 0.85]]) },
  pad: { label: '白玉（伸ばす）', f: (vo, a, len, add) => vo.forEach(p => add(a, len, p, 0.9)) },
  off: { label: 'なし', f: () => { } },
};
const BASS = {
  root: { label: '4分', f: (b, ch, nx, len, add) => { for (let k = 0; k < len; k += 4) add(k, 3, b, k % 8 ? 0.8 : 1); } },
  '8th': { label: '8分', f: (b, ch, nx, len, add) => { for (let k = 0; k < len; k += 2) add(k, 1.6, b, k % 4 ? 0.75 : 1); } },
  sync: { label: 'シンコペーション', f: (b, ch, nx, len, add) => { for (const [k, l, v, d] of [[0, 3, 1, 0], [3, 2, 0.8, 0], [6, 2, 0.85, 12], [10, 2, 0.8, 0], [12, 3, 0.9, 0]]) if (k < len) add(k, l, b + d, v); } },
  octave: { label: 'オクターブ', f: (b, ch, nx, len, add) => { for (let k = 0; k < len; k += 2) add(k, 1.6, b + (k % 4 ? 12 : 0), k % 4 ? 0.8 : 1); } },
  rootfifth: { label: 'ルートと5度', f: (b, ch, nx, len, add) => { add(0, Math.min(6, len), b, 1); if (len > 8) add(8, 6, b + (ch.iv[2] || 7), 0.85); } },
  walking: {
    label: 'ウォーキング', f: (b, ch, nx, len, add) => {
      let nb = 36 + nx.bass;
      if (nb - b > 6) nb -= 12;
      const seq = len > 8 ? [b, b + ch.iv[1], b + (ch.iv[2] || 7), nb - 1] : [b, nb - 1];
      seq.forEach((p, i) => add(i * 4, 3.4, p, i ? 0.8 : 1));
    },
  },
  bossa: { label: 'ボサノバ', f: (b, ch, nx, len, add) => { const f5 = b + 7; for (const [k, l, v, p] of [[0, 5, 1, b], [6, 2, 0.75, f5], [8, 5, 0.9, f5], [14, 2, 0.75, b]]) if (k < len) add(k, l, p, v); } },
  whole: { label: '伸ばす', f: (b, ch, nx, len, add) => add(0, len, b, 0.9) },
  off: { label: 'なし', f: () => { } },
};
const EIGHTHS = [0, 2, 4, 6, 8, 10, 12, 14];
const DRUMS = {
  '8beat': { label: '8ビート', kick: [0, 8, 10], snare: [4, 12], hat: EIGHTHS },
  pop: { label: 'ポップ', kick: [0, 3, 8, 10], snare: [4, 12], hat: EIGHTHS, v: { hat: 0.8 } },
  rock: { label: 'ロック', kick: [0, 7, 8], snare: [4, 12], hat: EIGHTHS, v: { hat: 0.95 } },
  four: { label: '4つ打ち', kick: [0, 4, 8, 12], snare: [4, 12], hat: [2, 6, 10, 14] },
  disco: { label: 'ディスコ', kick: [0, 4, 8, 12], clap: [4, 12], ohat: [2, 6, 10, 14], hat: [0, 4, 8, 12], v: { hat: 0.6 } },
  hiphop: { label: 'ヒップホップ', kick: [0, 7, 10], snare: [4, 12], hat: EIGHTHS, v: { hat: 0.6, kick: 0.9 } },
  slow: { label: 'ゆったり', kick: [0, 10], snare: [8], hat: [0, 4, 8, 12] },
  halftime: { label: 'ハーフタイム', kick: [0, 3, 11], snare: [8], hat: EIGHTHS, v: { hat: 0.55 } },
  bossa: { label: 'ボサノバ', kick: [0, 6, 8, 14], rim: [0, 3, 6, 10, 13], hat: EIGHTHS, v: { hat: 0.45, kick: 0.7, rim: 0.7 } },
  jazz: { label: 'ジャズ', ride: [0, 4, 6, 8, 12, 14], hat: [4, 12], kick: [0], v: { kick: 0.5, hat: 0.6 } },
  epic: { label: '壮大（タム）', kick: [0, 8], tom: [0, 3, 6, 8, 11, 14], snare: [12], v: { tom: 0.9 } },
  cozy: { label: 'かるい', kick: [0, 8], rim: [4, 12], hat: EIGHTHS, v: { hat: 0.45, kick: 0.7, rim: 0.8 } },
  taiko: { label: '和太鼓', tom: [0, 6, 8], kick: [0, 8], rim: [12, 14], v: { rim: 0.6 } },
  off: { label: 'なし' },
};

// ===== ジャンル =====
// comp/bass/drums/flavor は候補。先頭が基本形で、「別のアレンジ」で候補から選び直す
const GENRES = {
  pop: { label: 'ポップ', comp: ['sync', 'block', 'arp', 'strum'], bass: ['sync', '8th', 'root'], drums: ['pop', '8beat'], flavor: ['add9', 'triad', 'seventh'], inst: { comp: 'epiano', bass: 'bass', lead: 'piano' }, fill: 0.5, extras: 'pop', trans: true },
  rock: { label: 'ロック', comp: ['eighth', 'block', 'strum'], bass: ['8th', 'root'], drums: ['rock', '8beat'], flavor: ['power'], inst: { comp: 'dist', bass: 'bass', lead: 'dist' }, fill: 0.7, extras: 'rock' },
  ballad: { label: 'バラード', comp: ['broken', 'arp', 'pad'], bass: ['rootfifth', 'whole'], drums: ['halftime', 'slow', 'off'], flavor: ['add9', 'seventh', 'triad'], inst: { comp: 'piano', bass: 'bass', lead: 'piano' }, layer: 'strings', fill: 0.4, extras: 'ballad', trans: true },
  lofi: { label: 'Lo-fi・チル', comp: ['charleston', 'block', 'pad'], bass: ['rootfifth', 'sync'], drums: ['hiphop'], flavor: ['seventh'], inst: { comp: 'epiano', bass: 'bass', lead: 'epiano' }, swing: 0.45, fill: 0.2, extras: 'jazz' },
  edm: { label: 'EDM', comp: ['offbeat', 'arp16', 'pad'], bass: ['octave', '8th'], drums: ['four', 'disco'], flavor: ['triad', 'add9'], inst: { comp: 'stab', bass: 'synthbass', lead: 'synth' }, layer: 'pad', fill: 0.7 },
  jazz: { label: 'ジャズ', comp: ['charleston', 'block'], bass: ['walking'], drums: ['jazz'], flavor: ['seventh'], inst: { comp: 'epiano', bass: 'bass', lead: 'brass' }, swing: 0.6, fill: 0.3, extras: 'jazz' },
  bossa: { label: 'ボサノバ', comp: ['bossa', 'strum'], bass: ['bossa', 'rootfifth'], drums: ['bossa'], flavor: ['seventh'], inst: { comp: 'pluck', bass: 'bass', lead: 'flute' }, fill: 0.2, extras: 'jazz' },
  chip: { label: 'ゲーム（ピコピコ）', comp: ['arp16', 'offbeat', 'arp'], bass: ['8th', 'octave'], drums: ['8beat', 'four'], flavor: ['triad'], inst: { comp: 'square', bass: 'chipbass', lead: 'square' }, up: 12, fill: 0.6 },
  epic: { label: '壮大（オーケストラ風）', comp: ['pad', 'eighth'], bass: ['whole', 'root'], drums: ['epic', 'halftime'], flavor: ['triad', 'power'], inst: { comp: 'strings', bass: 'bass', lead: 'brass' }, fill: 0.8, extras: 'epic' },
  cozy: { label: 'ほのぼの', comp: ['bounce', 'arp', 'strum'], bass: ['rootfifth', 'root'], drums: ['cozy', 'off'], flavor: ['triad', 'add9'], inst: { comp: 'pluck', bass: 'bass', lead: 'bell' }, fill: 0.3, trans: true },
  wa: { label: '和風', comp: ['arp', 'pad', 'broken'], bass: ['whole', 'rootfifth'], drums: ['taiko', 'off'], flavor: ['power'], inst: { comp: 'koto', bass: 'bass', lead: 'flute' }, fill: 0.5 },
};
// ジャンルごとに足すダイアトニック外のコード [主音からの半音数, 種類, なりやすさ]
const EXTRAS = {
  pop: { major: [[4, '7', 0.25], [10, '', 0.2]], minor: [] },
  rock: { major: [[10, '', 0.45], [8, '', 0.35]], minor: [] },
  ballad: { major: [[5, 'm', 0.3], [4, '7', 0.2]], minor: [] },
  jazz: { major: [[2, '7', 0.3], [9, '7', 0.25]], minor: [[2, 'm7b5', 0.35]] },
  epic: { major: [[8, '', 0.35], [10, '', 0.35]], minor: [] },
};
// 好まれるつながり（メジャーの度数）：王道進行など
const TRANS = [[3, 4], [4, 2], [2, 5], [5, 3], [5, 1], [1, 4], [4, 0], [0, 5]];

function newTrack(inst, auto = true) {
  return { id: Math.random().toString(36).slice(2, 9), inst, notes: [], vol: 1, mute: false, solo: false, auto };
}
function genreStyle(g) {
  const G = GENRES[g];
  return { genre: g, comp: G.comp[0], bass: G.bass[0], drums: G.drums[0], flavor: G.flavor[0] };
}
function defaultSong() {
  return {
    title: '', bpm: 100, key: { tonic: 0, mode: 'major' }, bars: 8, chordRate: 1,
    chords: Array(8).fill(''), seed: 0,
    style: genreStyle('pop'),
    tracks: [newTrack('piano')], cur: 0,
  };
}
let song = defaultSong();
const recs = {};         // トラックごとの直近の録音 { samples, sr, buffer, metro, bpm, metroOffset, track, disp, gridOffset }
let sel = null;          // 選択中の音符
let cursorStep = 0;      // 再生開始位置
const T = () => song.tracks[song.cur];
const curRec = () => recs[T().id];
const anySolo = (s = song) => s.tracks.some(t => t.solo);
const audible = (t, s = song) => (anySolo(s) ? t.solo : !t.mute);
const songEnd = (s = song) => s.tracks.reduce((a, t) => t.notes.reduce((b, n) => Math.max(b, n.s + n.l), a), 0);

// ===== コード =====
const QUAL = {
  '': [0, 4, 7], 'm': [0, 3, 7], '7': [0, 4, 7, 10], 'M7': [0, 4, 7, 11], 'maj7': [0, 4, 7, 11],
  'm7': [0, 3, 7, 10], 'mM7': [0, 3, 7, 11], 'dim': [0, 3, 6], 'dim7': [0, 3, 6, 9], 'm7-5': [0, 3, 6, 10], 'm7b5': [0, 3, 6, 10],
  'sus4': [0, 5, 7], 'sus2': [0, 2, 7], '7sus4': [0, 5, 7, 10], 'aug': [0, 4, 8], 'add9': [0, 4, 7, 14], 'madd9': [0, 3, 7, 14],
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
  const list = sc.map((iv, i) => ({ name: NN[pcOf(key.tonic + iv)] + q[i], root: pcOf(key.tonic + iv), q: q[i], deg: i }));
  if (key.mode === 'minor') list.push({ name: NN[pcOf(key.tonic + 7)], root: pcOf(key.tonic + 7), q: '', deg: 4, harmonic: true }); // 和声的短音階の V
  return list;
}
// ダイアトニックの 7th
function seventhOf(c, key) {
  if (c.q === 'dim') return NN[c.root] + 'm7b5';
  const sc = SCALES[key.mode], sev = c.harmonic ? 10 : pcOf(sc[(c.deg + 6) % 7] - sc[c.deg]);
  if (c.q === '') return NN[c.root] + (sev === 11 ? 'maj7' : '7');
  return NN[c.root] + (sev === 10 ? 'm7' : 'm');
}
// ジャンルの響き（7th・add9 など）をコード名に反映
function flavorName(c, key, flavor) {
  if (c.extra) return c.name;
  if (flavor === 'seventh') return seventhOf(c, key);
  if (flavor === 'add9' && !c.harmonic) {
    const sc = SCALES[key.mode];
    if (pcOf(sc[(c.deg + 1) % 7] - sc[c.deg]) === 2 && [0, 3, 5].includes(c.deg)) return NN[c.root] + (c.q === 'm' ? 'madd9' : 'add9');
  }
  return c.name;
}
function scalePcs(key) {
  const s = SCALES[key.mode].map(i => pcOf(i + key.tonic));
  if (key.mode === 'minor') s.push(pcOf(key.tonic + 11)); // 導音も許す
  return s;
}
// コードを決めるときに見る音（メロディのトラック。なければベース）
function harmonyNotes(s = song) {
  const mel = s.tracks.filter(t => roleOf(t.inst) === 'melody' && audible(t, s)).flatMap(t => t.notes);
  return mel.length ? mel : s.tracks.filter(t => roleOf(t.inst) === 'bass').flatMap(t => t.notes);
}

// メロディから各区間のコードを推定。rng を渡すと、合う候補の中からばらつかせて選ぶ（別のアレンジ用）
function estimateChords(rng = null) {
  const segLen = SPB / song.chordRate, n = song.bars * song.chordRate, key = song.key;
  const G = GENRES[song.style.genre] || GENRES.pop;
  const prior = key.mode === 'major' ? [1, 0.5, 0.3, 0.9, 0.9, 0.7, 0] : [1, 0, 0.6, 0.8, 0.4, 0.8, 0.7];
  const cands = diatonic(key).filter(c => c.q !== 'dim').map(c => ({ ...c, ch: parseChord(c.name), pr: c.harmonic ? 0.9 : prior[c.deg] }));
  for (const [iv, q, pr] of ((EXTRAS[G.extras] || {})[key.mode] || [])) {
    const name = NN[pcOf(key.tonic + iv)] + q;
    cands.push({ name, ch: parseChord(name), pr, extra: true, deg: -1 });
  }
  const notes = harmonyNotes();
  const lastNote = notes.reduce((a, x) => Math.max(a, x.s + x.l), 0);
  const lastSeg = Math.max(0, Math.ceil(lastNote / segLen) - 1);
  const out = [];
  let prev = null;
  for (let i = 0; i < n; i++) {
    const a = i * segLen, b = a + segLen, hist = new Array(12).fill(0);
    let total = 0;
    for (const nt of notes) {
      const ov = Math.min(b, nt.s + nt.l) - Math.max(a, nt.s);
      if (ov <= 0) continue;
      const w = ov * (nt.s >= a && nt.s % 4 === 0 ? 1.4 : 1); // 拍頭の音を重視
      hist[pcOf(nt.p)] += w; total += w;
    }
    if (total === 0) { out.push(i > lastSeg ? '' : prev ? out[out.length - 1] : flavorName(cands[0], key, song.style.flavor)); continue; }
    const scored = cands.map(c => {
      const tones = c.ch.iv.map(iv => pcOf(c.ch.root + iv));
      let s = 0;
      for (let pc = 0; pc < 12; pc++) {
        if (!hist[pc]) continue;
        s += hist[pc] * (pc === c.ch.root ? 1.2 : tones.includes(pc) ? 1 : -0.6);
      }
      s += c.pr * 0.35 * total;
      if ((i === 0 || i === lastSeg) && c.deg === 0 && !c.harmonic) s += 0.4 * total;
      if (prev && c.name === prev.name) s += 0.05 * total;
      if (G.trans && key.mode === 'major' && prev && TRANS.some(([x, y]) => x === prev.deg && y === c.deg)) s += 0.15 * total;
      return { c, s };
    });
    const best = scored.reduce((x, y) => (y.s > x.s ? y : x));
    let pick = best;
    if (rng) {                       // 一番いいものに近い候補ほど選ばれやすい
      const T0 = 0.18 * total, pool = scored.filter(x => x.s >= best.s - 0.6 * total);
      const w = pool.map(x => Math.exp((x.s - best.s) / T0)), sum = w.reduce((p, q) => p + q);
      let r = rng() * sum;
      pick = pool[pool.length - 1];
      for (let k = 0; k < pool.length; k++) if ((r -= w[k]) <= 0) { pick = pool[k]; break; }
    }
    out.push(flavorName(pick.c, key, song.style.flavor)); prev = pick.c;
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

// ===== 口ドラム（ボイスパーカッション）の解析 =====
// 音の立ち上がりを拾い、こもった低い音＝キック、シャッ・ツッと高い音＝ハイハット、そのあいだ＝スネア に分ける
function analyzeDrums(x, sr, sens) {
  const hop = Math.round(sr / 200), win = Math.round(sr * 0.01), n = Math.max(0, Math.floor((x.length - win) / hop));
  const e = new Float32Array(n);
  let peak = 0;
  for (let i = 0; i < n; i++) {
    let s = 0;
    for (let j = i * hop, k = j + win; j < k; j++) s += x[j] * x[j];
    e[i] = Math.sqrt(s / win);
    if (e[i] > peak) peak = e[i];
  }
  if (!peak) return [];
  const sorted = Float32Array.from(e).sort(), floor = sorted[Math.floor(n * 0.1)] || 0;
  const gate = Math.max(floor * 4, peak * sens, 0.002);
  const a = Math.exp(-2 * Math.PI * 250 / sr), a2 = Math.exp(-2 * Math.PI * 2000 / sr), out = [];
  let last = -1e9;
  for (let i = 1; i < n; i++) {
    if (e[i] < gate || i - last < 12) continue;          // 60ms 以内の連打は 1つ
    let mn = Infinity;
    for (let j = Math.max(0, i - 8); j < i; j++) mn = Math.min(mn, e[j]);
    if (e[i] < mn * 2.2 + gate * 0.3) continue;          // 立ち上がりでない
    last = i;
    let pk = e[i];
    for (let j = i; j < Math.min(n, i + 8); j++) pk = Math.max(pk, e[j]);
    // 立ち上がりから 50ms の音色
    const s0 = i * hop, s1 = Math.min(x.length, s0 + Math.round(sr * 0.05));
    let amp = 0;
    for (let j = s0; j < s1; j++) amp = Math.max(amp, Math.abs(x[j]));
    const th = amp * 0.1;                                // 小さな雑音の揺れは数えない（ヒステリシス）
    let zc = 0, tot = 0, low = 0, mid = 0, lp = 0, lp2 = 0, sg = 0;
    for (let j = s0; j < s1; j++) {
      const v = x[j], ns = v > th ? 1 : v < -th ? -1 : sg;
      if (ns !== sg && sg !== 0) zc++;
      sg = ns;
      lp = a * lp + (1 - a) * v; lp2 = a2 * lp2 + (1 - a2) * v;
      tot += v * v; low += lp * lp; mid += lp2 * lp2;
    }
    const zcr = zc / ((s1 - s0) / sr), lowR = tot ? low / tot : 0, midR = tot ? mid / tot : 0;
    // 低くこもっている（揺れが遅い・250Hz 以下が大半）→ キック、2kHz 以下がほとんどない（ツッ）→ ハイハット、それ以外（カッ）→ スネア
    const kind = zcr < 600 || lowR > 0.6 ? 'kick' : midR < 0.2 ? 'hat' : 'snare';
    out.push({ t: s0 / sr, kind, v: pk / peak, zcr, lowR, midR });
  }
  return out;
}

function transcribe(ti = song.cur) {
  const t = song.tracks[ti], r = recs[t.id];
  if (!r) return false;
  const role = roleOf(t.inst), opt = readOpts();
  const others = song.tracks.some((u, j) => j !== ti && u.notes.length);
  if (role === 'drums') return transcribeDrums(ti, t, r, opt, others);
  if (!r.track) r.track = analyze(r.samples, r.sr);
  const tr = r.track, n = tr.midi.length;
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
  const key = opt.autoKey && !others ? detectKey(segs) : song.key;
  const sc = scalePcs(key);
  for (const s of segs) {
    let p = Math.round(s.p);
    if (opt.snap && !sc.includes(pcOf(p))) {
      const alt = s.p >= p ? p + 1 : p - 1;
      if (sc.includes(pcOf(alt))) p = alt;
    }
    s.q = p;
  }
  const { bpm, off } = gridFor(r, segs.map(s => s.t0), opt, others);
  let notes = quantize(segs, off, bpm, opt.q, r.metro);
  // ベースは低い音域へ（鼻歌はふつう 1〜2オクターブ上で歌うので）
  let shift = 0;
  if (role === 'bass' && notes.length) shift = -12 * Math.round((median(notes.map(x => x.p)) - 45) / 12);
  notes.forEach(x => (x.p = clamp(x.p + shift, LOW, HIGH)));
  r.disp = shift ? mf.map(x => x + shift) : mf;

  song.bpm = bpm; song.key = key;
  if (!others) song.chordRate = opt.rate;
  t.notes = notes;
  const end = songEnd();
  song.bars = Math.max(others ? song.bars : 4, Math.ceil(end / SPB));
  fitChords();
  const otherMelody = song.tracks.some((u, j) => j !== ti && roleOf(u.inst) === 'melody' && u.notes.length);
  if (!others || (role === 'melody' && !otherMelody)) song.chords = estimateChords();
  sel = null;
  centerView();
  cursorStep = 0;
  syncUI(); save(); clampView(); draw();
  msg(`トラック${ti + 1}（${INSTS[t.inst].label}）：${notes.length} 音に変換しました（BPM ${bpm} ／ キー ${keyName(key)}）。▶ 再生で伴奏つきで聴けます（違う音はドラッグで直せます）`);
  return true;
}
// テンポとグリッドの位置。メトロノームあり／重ね録りなら録音時の値、なければ推定
function gridFor(r, onsets, opt, others) {
  let bpm, off;
  if (r.metro) { bpm = r.recBpm; off = r.metroOffset; }
  else { bpm = opt.autoBpm && !others ? estimateBpm(onsets) : song.bpm; off = gridOffsetFor(onsets, bpm); }
  r.bpm = bpm; r.gridOffset = off;
  return { bpm, off };
}
function transcribeDrums(ti, t, r, opt, others) {
  const hitsAll = analyzeDrums(r.samples, r.sr, opt.sens);
  if (hitsAll.length < 2) { msg('音を拾えませんでした。「ドゥ（キック）」「カッ（スネア）」「ツ（ハイハット）」をはっきり、少し大きめに'); return false; }
  pushUndo();
  const { bpm, off } = gridFor(r, hitsAll.map(h => h.t), opt, others);
  const sps = bpm / 60 * 4, q = Math.min(opt.q, 2);
  let ns = hitsAll.map(h => ({ s: Math.round((h.t - off) * sps / q) * q, l: 1, p: DRUM_NOTE[h.kind] }));
  if (r.metro) ns = ns.filter(x => x.s >= 0);
  else {
    const mn = Math.min(...ns.map(x => x.s));
    if (mn < 0) { const sh = Math.ceil(-mn / 4) * 4; ns.forEach(x => (x.s += sh)); }
  }
  const seen = new Set();
  t.notes = ns.filter(x => { const k = x.s + ':' + x.p; if (seen.has(k)) return false; seen.add(k); return true; }).sort((a, b) => a.s - b.s);
  r.disp = null;
  song.bpm = bpm;
  song.bars = Math.max(others ? song.bars : 4, Math.ceil(songEnd() / SPB));
  fitChords();
  sel = null; centerView(); cursorStep = 0;
  syncUI(); save(); clampView(); draw();
  const cnt = k => t.notes.filter(x => x.p === DRUM_NOTE[k]).length;
  msg(`トラック${ti + 1}（ドラム）：キック ${cnt('kick')}・スネア ${cnt('snare')}・ハイハット ${cnt('hat')} に変換しました（BPM ${bpm}）。違う音はドラッグで上下に動かせます`);
  return true;
}

async function loadRecording(samples, sr, metro, recBpm, metroOffset) {
  const c = ensureAudio();
  const buffer = c.createBuffer(1, samples.length, sr);
  buffer.copyToChannel(samples, 0);
  const r = recs[T().id] = { samples, sr, buffer, metro, recBpm, metroOffset };
  msg('解析中…');
  await new Promise(res => setTimeout(res, 30));
  if (roleOf(T().inst) !== 'drums') {
    const t0 = performance.now();
    r.track = analyze(samples, sr);
    console.log(`analyze ${(samples.length / sr).toFixed(1)}s audio in ${(performance.now() - t0).toFixed(0)}ms`);
  }
  return transcribe();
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
    const base = { echoCancellation: false, noiseSuppression: false, autoGainControl: false };
    const dev = await pickMic();
    try { stream = await navigator.mediaDevices.getUserMedia({ audio: dev ? { ...base, deviceId: { exact: dev } } : base }); }
    catch (e) { if (!dev || e.name === 'NotAllowedError') throw e; stream = await navigator.mediaDevices.getUserMedia({ audio: base }); }
    // 許可を出したあとでないとマイクの名前が取れないので、ここで選び直す（BlackHole などが選ばれていたら付け替える）
    if (!dev && isVirtualMic(stream.getAudioTracks()[0].label)) {
      const real = await pickMic();
      if (real) { stream.getTracks().forEach(t => t.stop()); stream = await navigator.mediaDevices.getUserMedia({ audio: { ...base, deviceId: { exact: real } } }); }
    }
  } catch (err) { micError(err); return; }
  if (!workletReady) {
    await c.audioWorklet.addModule(URL.createObjectURL(new Blob([WORKLET], { type: 'application/javascript' })));
    workletReady = true;
  }
  const src = c.createMediaStreamSource(stream), node = new AudioWorkletNode(c, 'rec-proc'), sink = c.createGain();
  sink.gain.value = 0;
  src.connect(node); node.connect(sink).connect(c.destination);
  // ほかのトラックがあるときは重ね録り：テンポを固定して、ほかのトラックを鳴らしながら録る
  const overdub = song.tracks.some((u, j) => j !== song.cur && u.notes.length);
  const metroOn = $('metro').checked, grid = metroOn || overdub, beat = 60 / song.bpm;
  const r = recState = {
    stream, src, node, chunks: [], firstT: null, peak: 0, micLabel: stream.getAudioTracks()[0].label, metro: grid, overdub, bpm: song.bpm, drums: roleOf(T().inst) === 'drums',
    ring: new Float32Array(4096), d: new Float32Array(TAU_MAX + 2),
  };
  if (grid) {
    const t0 = c.currentTime + 0.3;
    r.gridZero = t0 + 4 * beat; r.nextClick = t0; r.clickN = 0;
    r.clickTimer = setInterval(() => {
      while (r.nextClick < c.currentTime + 0.2 && (metroOn || r.clickN < 4)) { click(c, r.nextClick, r.clickN % 4 === 0); r.nextClick += beat; r.clickN++; }
    }, 25);
    if (overdub) play({ start: 0, at: r.gridZero, exclude: song.cur, once: true });
  }
  node.port.onmessage = e => {
    const { t, data } = e.data;
    if (r.firstT === null) r.firstT = t;
    r.chunks.push(data);
    livePitch(r, t, data);
  };
  liveTrail = [];
  view.sx = 0;
  $('rec').classList.add('on'); $('rec').textContent = '■ 止める';
  renderTracks();
  recAnim();
}
// マイクが使えないとき：理由と直し方を目立つところに出す
function micError(err) {
  const n = err && err.name;
  const why = n === 'NotFoundError' || n === 'OverconstrainedError' ? 'マイクが見つかりません。マイクがつながっているか確認してください。'
    : n === 'NotAllowedError' || n === 'SecurityError' ? 'マイクの使用が許可されていません。'
    : !navigator.mediaDevices ? 'このページではマイクが使えません（https で開いてください）。'
    : 'マイクを開けませんでした（' + (err && err.message) + '）。';
  $('guide').innerHTML = `<b style="color:#ff8a8a">🎤 録音できません：</b>${why}<br>
    ・アドレスバー左の 🔒／マイクのマークから「マイク：許可」にして、ページを再読み込み<br>
    ・Mac の「システム設定 → プライバシーとセキュリティ → マイク」で、使っているブラウザ（Chrome / Safari）をオン<br>
    ・アプリの中のブラウザや SNS アプリの中ではマイクが使えないことがあります。Chrome か Safari で直接開いてください<br>
    ・マイクが使えないときは、スマホのボイスメモで録って「⚙ 詳細 → 音声ファイルから読み込む」でも変換できます`;
  $('guide').style.background = '#3a1f24';
  msg('マイクが使えません');
}
// ===== マイクの選択 =====
// BlackHole・Teams・Zoom などの仮想デバイスは無音のことが多いので、自動のときは避ける
const isVirtualMic = l => /blackhole|teams|zoom|loopback|soundflower|virtual|aggregate|集約|obs|krisp|camo|rogue|ishowu/i.test(l || '');
async function micList() {
  try { return (await navigator.mediaDevices.enumerateDevices()).filter(d => d.kind === 'audioinput' && d.deviceId !== 'communications'); }
  catch { return []; }
}
async function pickMic() {
  const list = await micList(), saved = localStorage.getItem('hanauta-mic');
  if (saved && list.some(d => d.deviceId === saved)) return saved;
  if (!list.some(d => d.label)) return null;   // まだ許可されていない
  const real = list.filter(d => !isVirtualMic(d.label));
  const pick = real.find(d => d.deviceId === 'default') || real.find(d => /built-in|内蔵|macbook/i.test(d.label)) || real[0];
  return pick ? pick.deviceId : null;
}
async function fillMics() {
  const sel = $('mic'), list = await micList(), saved = localStorage.getItem('hanauta-mic') || '';
  sel.innerHTML = '<option value="">自動（本物のマイクを選ぶ）</option>' + list.filter(d => d.label).map(d =>
    `<option value="${d.deviceId}">${d.label.replace(/</g, '&lt;')}${isVirtualMic(d.label) ? '（仮想・たぶん無音）' : ''}</option>`).join('');
  sel.value = list.some(d => d.deviceId === saved) ? saved : '';
}
function silentWarning(r) {
  $('guide').innerHTML = `<b style="color:#ff8a8a">🎤 マイクから音が来ていません。</b>いま使っているマイク：<b>${(r.micLabel || '不明').replace(/</g, '&lt;')}</b><br>
    ・「■ 止める」を押してから、「⚙ 詳細 → マイク」で MacBook のマイクなど本物のマイクを選んで録り直してください<br>
    ・Mac の「システム設定 → プライバシーとセキュリティ → マイク」で Chrome がオンになっているかも確認してください`;
  $('guide').style.background = '#3a1f24';
}
function livePitch(r, t, data) {
  for (let i = 0; i < data.length; i += 8) { const a = Math.abs(data[i]); if (a > r.peak) r.peak = a; }
  r.ring.copyWithin(0, data.length); r.ring.set(data, r.ring.length - data.length);
  const x = downsample(r.ring, ctx.sampleRate, FS), st = x.length - WIN - TAU_MAX;
  if (st < 0) return;
  let e = 0;
  for (let i = st; i < st + WIN; i++) e += x[i] * x[i];
  const level = Math.sqrt(e / WIN);
  r.level = level;
  const f = level > 0.01 && !r.drums ? yin(x, st, WIN, TAU_MIN, TAU_MAX, r.d, FS) : null;
  const sps = song.bpm / 60 * 4;
  const step = ((r.metro ? t - r.gridZero : t - r.firstT)) * sps;
  r.cur = f ? 69 + 12 * Math.log2(f / 440) : null;
  liveTrail.push({ step, m: r.cur });
}
function recAnim() {
  const r = recState;
  if (!r) return;
  if (!r.silentWarned && r.firstT !== null && ctx.currentTime - r.firstT > 2.5 && r.peak < 1e-4) { r.silentWarned = true; silentWarning(r); }
  const now = ctx.currentTime, who = `トラック${song.cur + 1}（${INSTS[T().inst].label}）`;
  if (r.metro && now < r.gridZero) msg(`カウント ${Math.min(4, Math.floor((now - (r.gridZero - 4 * 60 / r.bpm)) / (60 / r.bpm)) + 1)} / 4 … 次の小節頭から${r.drums ? '口でドラムを' : '歌って'}ください → ${who}${r.overdub ? '　※ほかのトラックが鳴ります。ヘッドホン推奨' : ''}`);
  else {
    const sec = r.metro ? now - r.gridZero : (r.firstT === null ? 0 : now - r.firstT);
    msg(`● 録音中 ${who} ${Math.floor(sec / 60)}:${String(Math.floor(sec % 60)).padStart(2, '0')}　${r.cur ? noteName(Math.round(r.cur)) : ''}　（もう一度押すと止めて変換）`);
  }
  const last = liveTrail[liveTrail.length - 1];
  if (!player && last && xOf(last.step) > W - 80) view.sx += (W - KW) * 0.6;
  draw();
  requestAnimationFrame(recAnim);
}
async function stopRec() {
  const r = recState;
  recState = null;
  clearInterval(r.clickTimer);
  if (player && player.once) stop();
  r.node.port.onmessage = null;
  r.src.disconnect(); r.node.disconnect();
  r.stream.getTracks().forEach(t => t.stop());
  $('rec').classList.remove('on');
  renderTracks();
  if (r.silentWarned) { silentWarning(r); msg('マイクから音が来ていなかったので、変換しませんでした'); liveTrail = []; draw(); return; }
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
const noiseCache = new WeakMap(), distCache = new WeakMap();
function noise(c) {
  let b = noiseCache.get(c);
  if (!b) {
    b = c.createBuffer(1, c.sampleRate * 2, c.sampleRate);
    const d = b.getChannelData(0);
    for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
    noiseCache.set(c, b);
  }
  return b;
}
function distCurve(c) {
  let cv = distCache.get(c);
  if (!cv) {
    cv = new Float32Array(1024);
    for (let i = 0; i < cv.length; i++) cv[i] = Math.tanh(6 * (i / 511.5 - 1));
    distCache.set(c, cv);
  }
  return cv;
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
  const filt = (fr, q = 0.7) => { const lp = c.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = fr; lp.Q.value = q; lp.connect(g); return lp; };
  let a = 0.01, peak = 0.3, sus = 0.7, dec = 0.2, rel = 0.12;
  switch (kind) {
    case 'synth': { const lp = filt(Math.min(9000, f * 6)); osc('sawtooth', f, 0.6, -6, lp); osc('square', f, 0.3, 6, lp); peak = 0.2; sus = 0.8; rel = 0.1; break; }
    case 'strings': { const lp = filt(1800 + f); osc('sawtooth', f, 0.5, -8, lp); osc('sawtooth', f, 0.5, 8, lp); a = 0.14; peak = 0.17; sus = 0.9; rel = 0.35; break; }
    case 'flute': {
      const o = osc('sine', f); osc('triangle', f * 2, 0.06);
      const lfo = c.createOscillator(), lg = c.createGain();
      lfo.frequency.value = 5.2; lg.gain.value = f * 0.006; lfo.connect(lg).connect(o.frequency); srcs.push(lfo);
      a = 0.05; peak = 0.3; sus = 0.85; rel = 0.12; break;
    }
    case 'keys': case 'epiano': osc('sine', f); osc('triangle', f, 0.3); osc('sine', f * 4, 0.05); a = 0.004; peak = 0.16; sus = 0; dec = 1.0; rel = 0.2; break;
    case 'organ': osc('sine', f); osc('sine', f * 2, 0.5); osc('sine', f * 3, 0.3); osc('sine', f * 4, 0.15); a = 0.01; peak = 0.11; sus = 1; rel = 0.08; break;
    case 'pad': { const lp = filt(1400 + f * 0.5); osc('sawtooth', f, 0.5, -10, lp); osc('sawtooth', f, 0.5, 10, lp); a = 0.3; peak = 0.08; sus = 0.9; rel = 0.5; break; }
    case 'pluck': {
      const lp = filt(Math.min(12000, f * 10));
      lp.frequency.setValueAtTime(Math.min(12000, f * 10), t); lp.frequency.exponentialRampToValueAtTime(Math.max(200, f * 1.5), t + 0.6);
      osc('sawtooth', f, 0.4, 0, lp); osc('triangle', f, 0.8, 0, lp); a = 0.002; peak = 0.28; sus = 0; dec = 1.2; rel = 0.15; break;
    }
    case 'dist': {
      const lp = filt(3200), ws = c.createWaveShaper(), pre = c.createGain();
      ws.curve = distCurve(c); ws.connect(lp); pre.connect(ws);
      osc('sawtooth', f, 0.5, -7, pre); osc('sawtooth', f, 0.5, 7, pre); osc('square', f / 2, 0.3, 0, pre);
      a = 0.005; peak = 0.1; sus = 0.85; rel = 0.08; break;
    }
    case 'stab': { const lp = filt(2600); [-12, 0, 12].forEach(d => osc('sawtooth', f, 0.35, d, lp)); a = 0.004; peak = 0.15; sus = 0.25; dec = 0.25; rel = 0.08; break; }
    case 'brass': {
      const lp = filt(f * 1.2);
      lp.frequency.setValueAtTime(f * 1.2, t); lp.frequency.linearRampToValueAtTime(Math.min(8000, f * 6), t + 0.08);
      osc('sawtooth', f, 0.6, -4, lp); osc('sawtooth', f, 0.6, 4, lp); a = 0.05; peak = 0.17; sus = 0.8; rel = 0.12; break;
    }
    case 'bell': osc('sine', f); osc('sine', f * 2.76, 0.35); osc('sine', f * 5.4, 0.15); a = 0.002; peak = 0.24; sus = 0; dec = 1.3; rel = 0.3; break;
    case 'square': osc('square', f, 0.6); a = 0.004; peak = 0.12; sus = 0.75; rel = 0.05; break;
    case 'koto': {
      const o = osc('triangle', f); osc('sine', f * 2, 0.4); osc('sine', f * 3, 0.15);
      o.frequency.setValueAtTime(f * 1.02, t); o.frequency.exponentialRampToValueAtTime(f, t + 0.05);
      a = 0.002; peak = 0.3; sus = 0; dec = 1.1; rel = 0.2; break;
    }
    case 'bass': { const lp = filt(700); osc('triangle', f, 1, 0, lp); osc('sawtooth', f, 0.35, 0, lp); a = 0.005; peak = 0.42; sus = 0.6; dec = 0.3; rel = 0.08; break; }
    case 'synthbass': {
      const lp = filt(f * 8, 6);
      lp.frequency.setValueAtTime(f * 8, t); lp.frequency.exponentialRampToValueAtTime(f * 2, t + 0.2);
      osc('sawtooth', f, 0.7, 0, lp); osc('square', f / 2, 0.4, 0, lp); a = 0.004; peak = 0.28; sus = 0.7; dec = 0.25; rel = 0.06; break;
    }
    case 'chipbass': osc('triangle', f); a = 0.004; peak = 0.45; sus = 0.8; rel = 0.04; break;
    default: osc('triangle', f); osc('sine', f * 2, 0.3); a = 0.004; peak = 0.34; sus = 0; dec = 1.4; rel = 0.15; // piano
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
  const nz = (type, fr, q, len) => {
    const n = c.createBufferSource(), f = c.createBiquadFilter();
    n.buffer = noise(c); f.type = type; f.frequency.value = fr; f.Q.value = q;
    n.connect(f).connect(g); n.start(t, Math.random() * 0.5); n.stop(t + len);
  };
  const ton = (type, f0, f1, len, peak) => {
    const o = c.createOscillator(), og = c.createGain();
    o.type = type; o.frequency.setValueAtTime(f0, t); o.frequency.exponentialRampToValueAtTime(f1, t + len * 0.6);
    og.gain.setValueAtTime(peak * vel, t); og.gain.exponentialRampToValueAtTime(0.0001, t + len);
    o.connect(og).connect(out); o.start(t); o.stop(t + len + 0.02);
  };
  switch (kind) {
    case 'kick': ton('sine', 140, 42, 0.32, 0.9); break;
    case 'snare': env(0.45, 0.17); nz('bandpass', 1800, 0.7, 0.3); ton('triangle', 190, 180, 0.09, 0.25); break;
    case 'hat': env(0.18, 0.05); nz('highpass', 7500, 0.7, 0.1); break;
    case 'ohat': env(0.15, 0.32); nz('highpass', 7000, 0.7, 0.4); break;
    case 'ride': env(0.1, 0.45); nz('bandpass', 7000, 1.5, 0.5); ton('sine', 3200, 3150, 0.3, 0.03); break;
    case 'crash': env(0.2, 1.3); nz('highpass', 4000, 0.5, 1.4); break;
    case 'clap': {
      [0, 0.012, 0.024].forEach(d => g.gain.setValueAtTime(0.4 * vel, t + d));
      g.gain.setValueAtTime(0.4 * vel, t + 0.03); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.2);
      nz('bandpass', 1300, 1, 0.25); break;
    }
    case 'rim': env(0.3, 0.04); nz('bandpass', 2500, 2, 0.06); ton('triangle', 820, 800, 0.04, 0.25); break;
    case 'tom': ton('sine', 190, 85, 0.4, 0.75); env(0.08, 0.1); nz('lowpass', 900, 0.7, 0.12); break;
  }
}
const drumKind = p => DRUM_KIT[snapDrum(p)];
function click(c, t, accent) {
  const o = c.createOscillator(), g = c.createGain();
  o.frequency.value = accent ? 1600 : 1100;
  g.gain.setValueAtTime(0.35, t); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.04);
  o.connect(g).connect(master); o.start(t); o.stop(t + 0.05);
}

// ===== 伴奏づけ（再生・MIDI・WAV で共通） =====
function voicing(ch, G, flavor) {
  if (flavor === 'power') { let r = 40 + pcOf(ch.root); if (r > 47) r -= 12; return [r, r + 7, r + 12].map(p => p + 12); }
  return ch.iv.map(iv => { let m = 48 + pcOf(ch.root + iv); while (m < 55) m += 12; return m + (G.up || 0); }).sort((a, b) => a - b);
}
// opt.exclude：重ね録り中のトラック（そのトラックと、同じ役割の自動伴奏は鳴らさない）
function arrange(s, opt = {}) {
  const ev = [], st = s.style, G = GENRES[st.genre] || GENRES.pop, segLen = SPB / s.chordRate;
  const solo = anySolo(s), exRole = opt.exclude != null && s.tracks[opt.exclude] ? roleOf(s.tracks[opt.exclude].inst) : null;
  const has = { bass: false, drums: false };
  s.tracks.forEach((t, i) => {
    if (i === opt.exclude || !audible(t, s)) return;
    const role = roleOf(t.inst);
    if (t.notes.length) has[role] = true;
    for (const n of t.notes) ev.push({ s: n.s, l: n.l, p: n.p, v: 0.9 * t.vol, inst: t.inst, part: 't' + i });
  });
  if (!solo) {
    const nChords = s.bars * s.chordRate;
    for (let i = 0; i < nChords; i++) {
      const ch = parseChord(s.chords[i]);
      if (!ch) continue;
      const a = i * segLen, vo = voicing(ch, G, st.flavor);
      (COMP[st.comp] || COMP.off).f(vo, a, segLen, (t, l, p, v) => ev.push({ s: t, l, p, v: v * 0.8, inst: G.inst.comp, part: 'comp' }), ch);
      if (G.layer) voicing(ch, G, 'triad').forEach(p => ev.push({ s: a, l: segLen, p, v: 0.55, inst: G.layer, part: 'layer' }));
      if (!has.bass && exRole !== 'bass') {
        let nx = null;
        for (let j = i + 1; j < nChords && !nx; j++) nx = parseChord(s.chords[j]);
        (BASS[st.bass] || BASS.off).f(36 + ch.bass, ch, nx || ch, segLen, (k, l, p, v) => ev.push({ s: a + k, l, p, v, inst: G.inst.bass, part: 'bass' }));
      }
    }
    const pat = DRUMS[st.drums];
    if (pat && st.drums !== 'off' && !has.drums && exRole !== 'drums') {
      for (let b = 0; b < s.bars; b++) {
        const fill = b % 4 === 3 && b < s.bars - 1 && rngOf(s.seed * 31 + b)() < (G.fill || 0);
        const crash = b > 0 && b % 4 === 0 && rngOf(s.seed * 31 + b - 1)() < (G.fill || 0);
        for (const kind in DRUM_NOTE) for (const k of pat[kind] || []) {
          if (fill && k >= 12) continue;
          ev.push({ s: b * SPB + k, l: 1, p: DRUM_NOTE[kind], v: (pat.v && pat.v[kind]) || 1, inst: 'drums', part: 'drum' });
        }
        if (fill) {
          const toms = rngOf(s.seed * 17 + b)() < 0.5;
          [12, 13, 14, 15].forEach((k, j) => ev.push({ s: b * SPB + k, l: 1, p: DRUM_NOTE[toms && j < 3 ? 'tom' : 'snare'], v: 0.55 + j * 0.15, inst: 'drums', part: 'drum' }));
        }
        if (crash) ev.push({ s: b * SPB, l: 1, p: DRUM_NOTE.crash, v: 0.8, inst: 'drums', part: 'drum' });
      }
    }
  }
  if (G.swing) for (const e of ev) if (Math.abs((e.s % 4) - 2) < 0.01) e.s += G.swing;   // ハネ（裏の8分を遅らせる）
  ev.sort((x, y) => x.s - y.s);
  return ev;
}
function playEvent(c, out, when, ev, sps) {
  if (ev.inst === 'drums') drum(c, out, when, drumKind(ev.p), ev.v);
  else tone(c, out, when, ev.l / sps * 0.95, ev.p, ev.v, ev.inst);
}

// ===== 再生 =====
let player = null;
function play(o = {}) {
  if (player) return;
  const c = ensureAudio(), sps = song.bpm / 60 * 4, total = song.bars * SPB;
  let start = o.start != null ? o.start : cursorStep >= total ? 0 : cursorStep;
  const bus = c.createGain();
  bus.connect(master);
  const events = arrange(song, { exclude: o.exclude });
  let idx = events.findIndex(e => e.s >= start);
  player = { events, sps, total, bus, base: (o.at || c.currentTime + 0.08) - start / sps, idx: idx < 0 ? events.length : idx, srcs: [], once: !!o.once, exclude: o.exclude };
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
      if ($('loop').checked && !p.once) {
        if (endT < horizon) {             // 次の周回（編集を反映）
          p.base = endT; p.events = arrange(song, { exclude: p.exclude }); p.total = song.bars * SPB; p.idx = 0;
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
// 録音した鼻歌そのものも重ねて鳴らす
function scheduleOverlay(startStep) {
  const p = player;
  if (!$('overlay').checked) return;
  song.tracks.forEach((t, i) => {
    const r = recs[t.id];
    if (i === p.exclude || !audible(t) || !r || !r.buffer || r.bpm !== song.bpm || r.gridOffset == null) return;
    const src = ctx.createBufferSource(), g = ctx.createGain();
    src.buffer = r.buffer; g.gain.value = 0.9 * t.vol;
    src.connect(g).connect(p.bus);
    let when = p.base + startStep / p.sps, off = r.gridOffset + startStep / p.sps;
    if (off < 0) { when -= off; off = 0; }
    if (off >= r.buffer.duration) return;
    const lateBy = Math.max(0, ctx.currentTime - when);
    src.start(when + lateBy, off + lateBy, Math.max(0.01, (p.total - startStep) / p.sps - lateBy));
    p.srcs.push(src);
  });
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
    const x = xOf(s % player.total);
    if (x > W - 40 || x < KW) { view.sx = Math.max(0, (s % player.total) * view.px - 40); clampView(); }
  }
  draw();
  requestAnimationFrame(anim);
}
function previewNote(m, inst = T().inst) {
  const c = ensureAudio();
  if (inst === 'drums') drum(c, master, c.currentTime + 0.01, drumKind(m), 0.9);
  else tone(c, master, c.currentTime + 0.01, 0.25, m, 0.8, inst);
}
function previewChord(name) {
  const ch = parseChord(name);
  if (!ch) return;
  const c = ensureAudio(), G = GENRES[song.style.genre] || GENRES.pop;
  voicing(ch, G, song.style.flavor).forEach(p => tone(c, master, c.currentTime + 0.01, 0.6, p, 0.9, G.inst.comp));
  tone(c, master, c.currentTime + 0.01, 0.6, 36 + ch.bass, 1, G.inst.bass);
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
const isDrumTrack = () => roleOf(T().inst) === 'drums';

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
function centerView() {
  const t = T(), role = roleOf(t.inst);
  const mid = t.notes.length ? median(t.notes.map(n => n.p)) : role === 'drums' ? 43 : role === 'bass' ? 45 : 68;
  view.sy = (HIGH - mid) * view.row - (H - HH) / 2;
  clampView();
}
function rr(c, x, y, w, h, r) { c.beginPath(); c.roundRect ? c.roundRect(x, y, w, h, r) : c.rect(x, y, w, h); }

function draw() {
  const c = g2;
  c.setTransform(DPR, 0, 0, DPR, 0, 0);
  c.fillStyle = '#15151c'; c.fillRect(0, 0, W, H);
  const sc = scalePcs(song.key), total = song.bars * SPB, segLen = SPB / song.chordRate, drumMode = isDrumTrack();

  // --- 本体 ---
  c.save(); c.beginPath(); c.rect(KW, HH, W - KW, H - HH); c.clip();
  for (let m = HIGH; m >= LOW; m--) {
    const y = yOf(m);
    if (y > H || y + view.row < HH) continue;
    const pc = pcOf(m);
    if (drumMode) c.fillStyle = DRUM_KIT[m] ? '#22222e' : '#141418';
    else c.fillStyle = pc === song.key.tonic ? '#262634' : sc.includes(pc) ? '#1e1e28' : '#17171d';
    c.fillRect(KW, y, W - KW, view.row);
    c.fillStyle = pc === 0 && !drumMode ? '#2e2e3c' : '#121217';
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

  // 音符（ほかのトラックは薄く、選んでいるトラックははっきり）
  c.font = '10px sans-serif';
  const drawNotes = (t, i, mine) => {
    const col = TRACK_COLORS[i % TRACK_COLORS.length];
    c.globalAlpha = mine ? 1 : audible(t) ? 0.3 : 0.12;
    for (const n of t.notes) {
      const x = xOf(n.s), y = yOf(n.p), w = n.l * view.px;
      if (x > W || x + w < KW || y > H || y + view.row < HH) continue;
      c.fillStyle = mine && n === sel ? '#ffffff' : col;
      rr(c, x + 1, y + 1, Math.max(2, w - 2), view.row - 2, 3); c.fill();
      if (mine && w > 28 && t.inst !== 'drums') { c.fillStyle = '#0c1820'; c.fillText(noteName(n.p), x + 4, y + view.row - 4); }
    }
    c.globalAlpha = 1;
  };
  // ドラムとほかの楽器は音の高さの軸が違うので、選んでいるほうだけ重ねる
  song.tracks.forEach((t, i) => { if (i !== song.cur && (roleOf(t.inst) === 'drums') === drumMode) drawNotes(t, i, false); });
  drawNotes(T(), song.cur, true);

  // 鼻歌の音程の線
  const sps = song.bpm / 60 * 4, rec = curRec();
  c.lineWidth = 1.5; c.strokeStyle = 'rgba(255, 150, 90, 0.8)';
  if (rec && rec.disp && rec.track && rec.bpm === song.bpm) {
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

  if (!recState) {
    const cxm = KW + (W - KW) / 2, cym = HH + (H - HH) / 2;
    c.textAlign = 'center';
    if (!songEnd()) {
      c.fillStyle = '#6a6a80'; c.font = '16px sans-serif';
      c.fillText('上の「● 録音」を押して、鼻歌を歌ってください', cxm, cym - 10);
      c.font = '13px sans-serif';
      c.fillText('（ここをクリックして手で音を置くこともできます）', cxm, cym + 14);
    } else if (!T().notes.length) {
      c.fillStyle = '#8a8aa0'; c.font = '14px sans-serif';
      const what = isDrumTrack() ? '口でドラム（ドゥ・カッ・ツ）' : roleOf(T().inst) === 'bass' ? 'ベースライン' : '重ねたいメロディ';
      c.fillText(`この${ROLE_JP[roleOf(T().inst)]}パートは空です。カードの「● 録る」で${what}を重ね録りできます`, cxm, HH + 30);
    }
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

  // --- 左の鍵盤（ドラムのときは楽器名） ---
  c.save(); c.beginPath(); c.rect(0, HH, KW, H - HH); c.clip();
  c.font = '10px sans-serif';
  for (let m = HIGH; m >= LOW; m--) {
    const y = yOf(m);
    if (y > H || y + view.row < HH) continue;
    if (drumMode) {
      c.fillStyle = DRUM_KIT[m] ? '#d8d8e0' : '#2a2a32';
      c.fillRect(0, y, KW - 1, view.row - 1);
      if (DRUM_KIT[m]) { c.fillStyle = '#222'; c.fillText(DRUM_JP[DRUM_KIT[m]], 3, y + view.row - 3); }
      continue;
    }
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
const pitchFor = m => (isDrumTrack() ? snapDrum(m) : clamp(m, LOW, HIGH));
function noteAt(step, m) {
  const ns = T().notes;
  for (let i = ns.length - 1; i >= 0; i--) {
    const n = ns[i];
    if (n.p === m && step >= n.s && step < n.s + Math.max(n.l, isDrumTrack() ? 1 : 0)) return n;
  }
  return null;
}
const posOf = e => { const r = cv.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; };
function placeNote(step, m) {
  const q = isDrumTrack() ? Math.min(gridQ(), 2) : gridQ();
  const n = { s: Math.max(0, Math.floor(step / q) * q), l: isDrumTrack() ? 1 : q, p: pitchFor(m) };
  T().notes.push(n); sel = n; previewNote(n.p);
  return n;
}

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
  if (x < KW) { if (y >= HH) previewNote(pitchFor(midiAt(y))); return; }
  if (y < HH) return;
  cv.setPointerCapture(e.pointerId);
  const step = stepAt(x), m = midiAt(y), hit = noteAt(step, m), snap = snapshot();
  if (hit) {
    sel = hit;
    const edge = !isDrumTrack() && xOf(hit.s + hit.l) - x < Math.min(8, hit.l * view.px / 3);
    drag = { mode: edge ? 'resize' : 'move', note: hit, step0: step, m0: m, os: hit.s, op: hit.p, snap, changed: false };
    if (!edge) previewNote(hit.p);
  } else if (e.pointerType === 'touch') {
    drag = { mode: 'pan', cx: e.clientX, cy: e.clientY, sx: view.sx, sy: view.sy, step, m, snap, moved: false };
  } else {
    const n = placeNote(step, m);
    drag = { mode: isDrumTrack() ? 'none' : 'resize', note: n, os: n.s, snap, changed: true };
  }
  draw();
});
cv.addEventListener('pointermove', e => {
  const { x, y } = posOf(e);
  if (!drag) {
    let cur = 'crosshair';
    if (y >= HH && x >= KW) {
      const n = noteAt(stepAt(x), midiAt(y));
      if (n) cur = !isDrumTrack() && xOf(n.s + n.l) - x < Math.min(8, n.l * view.px / 3) ? 'ew-resize' : 'grab';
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
    const mq = isDrumTrack() ? Math.min(q, 2) : q;
    const ns = Math.max(0, drag.os + Math.round((step - drag.step0) / mq) * mq), np = pitchFor(drag.op + m - drag.m0);
    if (ns !== n.s || np !== n.p) {
      if (np !== n.p) previewNote(np);
      n.s = ns; n.p = np; drag.changed = true;
    }
  } else if (drag.mode === 'resize') {
    const l = Math.max(q, Math.round(step / q) * q - drag.os);
    if (l !== n.l) { n.l = l; drag.changed = true; }
  }
  draw();
});
cv.addEventListener('pointerup', () => {
  if (!drag) return;
  if (drag.mode === 'pan' && !drag.moved) { placeNote(drag.step, drag.m); drag.changed = true; }  // タッチで軽くタップ → 音を置く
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
  T().notes = T().notes.filter(x => x !== n);
  if (sel === n) sel = null;
  afterEdit(); draw();
}
function afterEdit() {
  T().notes.sort((a, b) => a.s - b.s || a.p - b.p);
  const end = songEnd();
  if (end > song.bars * SPB) { song.bars = Math.ceil(end / SPB); fitChords(); syncUI(); }
  renderTracks();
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
  const add = name => {
    const b = document.createElement('button');
    b.textContent = name || 'なし';
    b.onclick = () => setChord(name);
    box.appendChild(b);
  };
  const dia = diatonic(song.key);
  dia.forEach(c => add(c.name));
  dia.forEach(c => { const s = seventhOf(c, song.key); if (s !== c.name) add(s); });
  add('');
  const inp = chordMenu.querySelector('input');
  inp.value = song.chords[i] || '';
  chordMenu.style.left = Math.min(x, W - 260) + 'px';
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
const snapshot = () => JSON.stringify({ tracks: song.tracks, cur: song.cur, chords: song.chords, key: song.key, bars: song.bars, bpm: song.bpm, chordRate: song.chordRate, style: song.style, seed: song.seed });
function pushUndo(s = snapshot()) { undoStack.push(s); if (undoStack.length > 200) undoStack.shift(); redoStack.length = 0; }
function restore(s) { Object.assign(song, JSON.parse(s)); song.cur = clamp(song.cur, 0, song.tracks.length - 1); sel = null; syncUI(); save(); draw(); }
function undo() { if (undoStack.length) { redoStack.push(snapshot()); restore(undoStack.pop()); } }
function redo() { if (redoStack.length) { undoStack.push(snapshot()); restore(redoStack.pop()); } }

// ===== 保存・共有 =====
// 曲はこのブラウザの中に何曲でも残す（hanauta-projects）。PC のファイルにも保存できる
let projId = null, fileHandle = null, dirty = false;
const newId = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
function loadProjects() { try { return JSON.parse(localStorage.getItem('hanauta-projects')) || {}; } catch { return {}; } }
function storeProjects(ps) { try { localStorage.setItem('hanauta-projects', JSON.stringify(ps)); return true; } catch { return false; } }
function save(markDirty = true) {
  if (!projId) projId = newId();
  const ps = loadProjects();
  ps[projId] = { title: song.title, updated: Date.now(), file: fileHandle ? fileHandle.name : (ps[projId] && ps[projId].file) || null, song };
  if (!storeProjects(ps)) toast('ブラウザの保存領域がいっぱいです。古い曲を消すか、PC に保存してください');
  localStorage.setItem('hanauta-current', projId);
  if (markDirty && !dirty) { dirty = true; showSaveState(); }
}
function showSaveState() {
  const b = $('saveFile');
  if (!b) return;
  b.textContent = dirty && fileHandle ? '💾 保存 ●' : '💾 PCに保存';
  b.title = fileHandle ? `「${fileHandle.name}」に上書き保存（⌘S）` + (dirty ? '　※まだ保存していない変更があります' : '') : 'PC にファイルとして保存（⌘S）';
  document.title = (dirty && fileHandle ? '● ' : '') + (song.title || '無題') + ' - 鼻歌スケッチ';
}
// 曲を切り替える（一覧から開く・ファイルを開く・新しい曲）
function switchSong(s, id, handle) {
  if (recState) stopRec();
  stop();
  song = s; projId = id || newId(); fileHandle = handle || null; dirty = false;
  for (const k in recs) delete recs[k];
  undoStack.length = 0; redoStack.length = 0;
  sel = null; cursorStep = 0;
  save(false); syncUI(); centerView(); draw(); showSaveState(); renderProjects();
}
// ----- PC のファイル（.hanauta） -----
const FILE_TYPES = [{ description: '鼻歌スケッチの曲', accept: { 'application/x-hanauta': ['.hanauta'] } }];
const songFile = () => new Blob([JSON.stringify({ app: 'hanauta-sketch', version: 2, id: projId, song }, null, 1)], { type: 'application/json' });
async function saveToFile(saveAs) {
  try {
    if (window.showSaveFilePicker) {
      if (!fileHandle || saveAs) fileHandle = await showSaveFilePicker({ suggestedName: fileBase() + '.hanauta', types: FILE_TYPES });
      const w = await fileHandle.createWritable();
      await w.write(songFile()); await w.close();
      dirty = false; save(false); showSaveState(); renderProjects();
      toast(`「${fileHandle.name}」に保存しました`);
    } else {
      download(songFile(), fileBase() + '.hanauta');     // Safari など：ダウンロードフォルダに保存
      dirty = false; showSaveState();
      toast('ダウンロードフォルダに保存しました');
    }
  } catch (e) { if (e.name !== 'AbortError') toast('保存できませんでした：' + e.message); }
}
async function readSongFile(file, handle) {
  try {
    const o = JSON.parse(await file.text());
    if (!o || (!o.song && !o.tracks && !o.notes)) throw new Error('鼻歌スケッチのファイルではないようです');
    const s = normalize(o.song || o);
    if (!s.title) s.title = file.name.replace(/\.[^.]+$/, '');
    // 同じファイルを開き直したら、一覧の同じ曲を更新する
    switchSong(s, o.id && typeof o.id === 'string' ? o.id : null, handle);
    msg(`「${file.name}」を開きました。▶ 再生で聴けます`);
  } catch (e) { toast('開けませんでした：' + e.message); }
}
async function openFromFile() {
  if (window.showOpenFilePicker) {
    try { const [h] = await showOpenFilePicker({ types: FILE_TYPES, excludeAcceptAllOption: false }); await readSongFile(await h.getFile(), h); }
    catch (e) { if (e.name !== 'AbortError') toast('開けませんでした：' + e.message); }
  } else $('songFile').click();
}
const isSongFile = f => /\.(hanauta|json)$/i.test(f.name);
// ----- このブラウザに残っている曲の一覧 -----
function renderProjects() {
  const box = $('projList');
  if (!box) return;
  const ps = loadProjects(), ids = Object.keys(ps).sort((a, b) => ps[b].updated - ps[a].updated);
  const fmt = t => { const d = new Date(t); return `${d.getMonth() + 1}/${d.getDate()} ${d.getHours()}:${String(d.getMinutes()).padStart(2, '0')}`; };
  const esc = x => String(x).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  box.innerHTML = ids.length ? '' : '<div class="hint">まだありません</div>';
  for (const id of ids) {
    const p = ps[id], n = (p.song.tracks || []).reduce((a, t) => a + (t.notes || []).length, 0);
    const row = document.createElement('div');
    row.className = 'proj' + (id === projId ? ' cur' : '');
    row.innerHTML = `<button class="open"><b>${esc(p.title || '無題')}</b><small>${fmt(p.updated)}・${n}音${p.file ? '・💾' + esc(p.file) : ''}</small></button>` +
      (id === projId ? '<span class="tag">開いている曲</span>' : '<button class="x" title="この曲をブラウザから消す">×</button>');
    row.querySelector('.open').onclick = () => {
      $('openMenu').open = false;
      if (id === projId) return;
      switchSong(normalize(p.song), id);
      msg(`「${p.title || '無題'}」を開きました`);
    };
    const x = row.querySelector('.x');
    if (x) x.onclick = () => {
      if (!confirm(`「${p.title || '無題'}」をこのブラウザから消しますか？（元に戻せません。PC に保存したファイルは消えません）`)) return;
      const q = loadProjects(); delete q[id]; storeProjects(q); renderProjects();
    };
    box.appendChild(row);
  }
}
const cleanNotes = (ns, drums) => (ns || []).filter(n => n && n.l > 0).map(n => ({ s: Math.max(0, +n.s || 0), l: Math.max(drums ? 1 : 0.5, +n.l || 1), p: drums ? snapDrum(n.p | 0) : clamp(n.p | 0, LOW, HIGH) }));
function normalize(o) {
  const s = defaultSong();
  if (!o || typeof o !== 'object') return s;
  s.title = String(o.title || '');
  s.bpm = clamp(+o.bpm || 100, 40, 240);
  if (o.key && o.key.tonic >= 0 && o.key.tonic < 12) s.key = { tonic: o.key.tonic | 0, mode: o.key.mode === 'minor' ? 'minor' : 'major' };
  s.chordRate = o.chordRate === 2 ? 2 : 1;
  s.bars = clamp(+o.bars || 8, 1, 256);
  s.chords = (o.chords || []).map(c => (parseChord(c) ? c : ''));
  s.seed = (+o.seed || 0) | 0;
  const st = o.style || {};
  if (GENRES[st.genre]) s.style = genreStyle(st.genre);
  else if (o.notes) s.style.flavor = 'triad';     // 旧形式（ジャンルなし）のデータ
  const comp = st.comp || st.chord;
  if (COMP[comp]) s.style.comp = comp;
  if (BASS[st.bass]) s.style.bass = st.bass;
  if (DRUMS[st.drums]) s.style.drums = st.drums;
  if (['triad', 'seventh', 'add9', 'power'].includes(st.flavor)) s.style.flavor = st.flavor;
  let tracks = o.tracks;
  if (!Array.isArray(tracks)) tracks = [{ inst: INSTS[st.lead] ? st.lead : GENRES[s.style.genre].inst.lead, notes: o.notes || [], auto: !st.lead }];
  s.tracks = tracks.slice(0, 16).map(t => {
    const inst = INSTS[t.inst] ? t.inst : 'piano', tr = newTrack(inst, !!t.auto);
    tr.notes = cleanNotes(t.notes, inst === 'drums');
    tr.vol = clamp(t.vol == null ? 1 : +t.vol, 0, 1.5);
    tr.mute = !!t.mute; tr.solo = !!t.solo;
    if (typeof t.id === 'string') tr.id = t.id;
    return tr;
  });
  if (!s.tracks.length) s.tracks = [newTrack('piano')];
  s.cur = clamp(o.cur | 0, 0, s.tracks.length - 1);
  s.bars = Math.max(s.bars, Math.ceil(songEnd(s) / SPB));
  fitChords(s);
  return s;
}
const b64u = bytes => { let s = ''; for (let i = 0; i < bytes.length; i += 0x8000) s += String.fromCharCode(...bytes.subarray(i, i + 0x8000)); return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, ''); };
const unb64u = str => Uint8Array.from(atob(str.replace(/-/g, '+').replace(/_/g, '/')), ch => ch.charCodeAt(0));
async function pipe(bytes, stream) { return new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(stream)).arrayBuffer()); }
async function packSong() {
  const o = { t: song.title, b: song.bpm, k: [song.key.tonic, song.key.mode === 'minor' ? 1 : 0], r: song.chordRate, bars: song.bars,
    c: song.chords, st: song.style, sd: song.seed, cur: song.cur,
    tr: song.tracks.map(t => [t.inst, Math.round(t.vol * 100), (t.mute ? 1 : 0) | (t.solo ? 2 : 0) | (t.auto ? 4 : 0), t.notes.flatMap(n => [n.s, n.l, n.p])]) };
  const raw = new TextEncoder().encode(JSON.stringify(o));
  if (window.CompressionStream) return '1' + b64u(await pipe(raw, new CompressionStream('deflate-raw')));
  return '0' + b64u(raw);
}
async function unpackSong(str) {
  let bytes = unb64u(str.slice(1));
  if (str[0] === '1') bytes = await pipe(bytes, new DecompressionStream('deflate-raw'));
  const o = JSON.parse(new TextDecoder().decode(bytes));
  const flat = a => { const ns = []; for (let i = 0; i + 2 < (a || []).length; i += 3) ns.push({ s: a[i], l: a[i + 1], p: a[i + 2] }); return ns; };
  const base = { title: o.t, bpm: o.b, key: { tonic: o.k[0], mode: o.k[1] ? 'minor' : 'major' }, chordRate: o.r, bars: o.bars, chords: o.c, style: o.st, seed: o.sd, cur: o.cur };
  if (o.tr) base.tracks = o.tr.map(([inst, vol, fl, ns]) => ({ inst, vol: vol / 100, mute: !!(fl & 1), solo: !!(fl & 2), auto: !!(fl & 4), notes: flat(ns) }));
  else base.notes = flat(o.n);                         // 旧形式のリンク
  return normalize(base);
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
  const track = evs => {   // evs: [tick, bytes[], 順番]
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
  const ev = arrange(song), groups = new Map();
  for (const e of ev) { if (!groups.has(e.part)) groups.set(e.part, []); groups.get(e.part).push(e); }
  const NAMES = { comp: 'Chords (auto)', layer: 'Pad (auto)', bass: 'Bass (auto)', drum: 'Drums (auto)' };
  let nextCh = 0;
  for (const [part, list] of groups) {
    const inst = list[0].inst, isDrum = inst === 'drums';
    const ch = isDrum ? 9 : nextCh++ === 9 ? nextCh++ : nextCh - 1;
    if (ch > 15) continue;
    const name = NAMES[part] || `${+part.slice(1) + 1} ${INSTS[inst].label}`;
    const evs = [[0, [0xff, 0x03, ...text(name)], 0]];
    if (!isDrum) evs.push([0, [0xc0 | ch, INSTS[inst].prog], 1]);
    for (const e of list) {
      const p = clamp(Math.round(e.p), 0, 127), v = clamp(Math.round(e.v * 100), 1, 127);
      const on = Math.round(e.s * TPS), off = Math.max(on + 1, Math.round((e.s + e.l) * TPS) - (isDrum ? 0 : 1));
      evs.push([on, [0x90 | ch, p, v], 3]);
      evs.push([off, [0x80 | ch, p, 0], 2]);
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
const fillSelect = (el, table, labelOf = v => v.label) => { el.innerHTML = ''; for (const k in table) { const o = document.createElement('option'); o.value = k; o.textContent = labelOf(table[k]); el.appendChild(o); } };

const keySel = $('key');
for (const mode of ['major', 'minor']) for (let t = 0; t < 12; t++) {
  const o = document.createElement('option');
  o.value = `${t}:${mode}`; o.textContent = keyName({ tonic: t, mode }) + (mode === 'major' ? '（メジャー）' : '（マイナー）');
  keySel.appendChild(o);
}
fillSelect($('genre'), GENRES);
fillSelect($('comp'), COMP);
fillSelect($('bassPat'), BASS);
fillSelect($('drumPat'), DRUMS);

function syncUI() {
  $('title').value = song.title;
  $('bpm').value = song.bpm;
  keySel.value = `${song.key.tonic}:${song.key.mode}`;
  $('bars').value = song.bars;
  $('rate').value = song.chordRate;
  $('genre').value = song.style.genre; $('comp').value = song.style.comp;
  $('bassPat').value = song.style.bass; $('drumPat').value = song.style.drums;
  $('retrans').disabled = !curRec();
  renderTracks();
}

// ----- トラック -----
const instOptions = (() => {
  const groups = { melody: 'メロディ系', bass: 'ベース', drums: 'ドラム' };
  return Object.entries(groups).map(([role, label]) =>
    `<optgroup label="${label}">${Object.entries(INSTS).filter(([, v]) => (v.role || 'melody') === role).map(([k, v]) => `<option value="${k}">${v.label}</option>`).join('')}</optgroup>`).join('');
})();
const ROLE_ICON = { melody: '🎵', bass: '🎸', drums: '🥁' };
const REC_WORD = { melody: '🎤 歌って録る', bass: '🎤 鼻歌で録る', drums: '👄 口で録る' };
function renderTracks() {
  const box = $('tracks');
  box.innerHTML = '<span class="lbl">パート</span>';
  const busy = !!recState;
  song.tracks.forEach((t, i) => {
    const role = roleOf(t.inst), recHere = busy && song.cur === i;
    const d = document.createElement('div');
    d.className = 'trk' + (i === song.cur ? ' cur' : '') + (audible(t) ? '' : ' muted');
    d.style.setProperty('--c', TRACK_COLORS[i % TRACK_COLORS.length]);
    d.title = 'クリックで選ぶ（譜面で編集できます）';
    d.innerHTML = `<div class="head">${ROLE_ICON[role]} ${ROLE_JP[role]}<small>${t.notes.length ? t.notes.length + '音' : role === 'melody' ? '空' : '空・自動中'}</small>
        ${song.tracks.length > 1 ? '<button class="x" title="このパートを消す">×</button>' : ''}</div>
      <div class="ctl"><button class="rb${recHere ? ' on' : ''}"${busy && !recHere ? ' disabled' : ''}>${recHere ? '■ 止める' : t.notes.length ? '● 録り直す' : '● ' + REC_WORD[role].slice(2)}</button>
        <select title="音色">${instOptions}</select></div>
      <div class="ctl"><button class="m${t.mute ? ' on' : ''}" title="ミュート（鳴らさない）">M</button><button class="s${t.solo ? ' on' : ''}" title="ソロ（これだけ鳴らす）">S</button>
        <input type="range" min="0" max="1.5" step="0.05" value="${t.vol}" title="音量"></div>`;
    const q = c => d.querySelector(c);
    const [rB, inst, mB, sB, vol, xB] = [q('.rb'), q('select'), q('.m'), q('.s'), q('input'), q('.x')];
    inst.value = t.inst;
    d.onclick = e => { if (!e.target.closest('button, select, input') && song.cur !== i) selectTrack(i); };
    rB.onclick = () => {
      if (recHere) return stopRec();
      if (t.notes.length && !confirm(`${ROLE_JP[role]}を録り直しますか？（いまの ${t.notes.length} 音は置き換わります。↶ で戻せます）`)) return;
      selectTrack(i); startRec();
    };
    inst.onchange = () => {
      pushUndo();
      const was = roleOf(t.inst);
      t.inst = inst.value; t.auto = false;
      const now = roleOf(t.inst);
      if (now === 'drums' && was !== 'drums') t.notes.forEach(n => { n.p = snapDrum(n.p); n.l = 1; });
      if (now === 'bass' && was === 'melody' && t.notes.length) { const sh = -12 * Math.round((median(t.notes.map(n => n.p)) - 45) / 12); t.notes.forEach(n => (n.p = clamp(n.p + sh, LOW, HIGH))); }
      selectTrack(i); previewNote(now === 'drums' ? 38 : now === 'bass' ? 40 : 72);
      save(); restart();
    };
    mB.onclick = () => { t.mute = !t.mute; save(); renderTracks(); draw(); restart(); };
    sB.onclick = () => { t.solo = !t.solo; save(); renderTracks(); draw(); restart(); };
    vol.oninput = () => { t.vol = +vol.value; save(); };
    vol.onchange = restart;
    if (xB) xB.onclick = () => {
      if (t.notes.length && !confirm(`${ROLE_JP[role]}（${t.notes.length}音）を消しますか？（↶ で戻せます）`)) return;
      pushUndo();
      song.tracks.splice(i, 1);
      song.cur = clamp(song.cur > i ? song.cur - 1 : song.cur, 0, song.tracks.length - 1);
      sel = null; syncUI(); save(); draw(); restart();
    };
    box.appendChild(d);
  });
  // 自分で録っていないパート＝自動伴奏
  const st = song.style, roles = new Set(song.tracks.map(t => roleOf(t.inst)));
  const autos = [{ icon: '🎹', name: 'コード伴奏', note: COMP[st.comp] ? COMP[st.comp].label : '', tip: 'コードはメロディから自動で付きます。譜面の上の段のコード名をクリックすると変えられます' }];
  if (!roles.has('bass')) autos.push({ role: 'bass', icon: '🎸', name: 'ベース', note: BASS[st.bass] ? BASS[st.bass].label : '' });
  if (!roles.has('drums')) autos.push({ role: 'drums', icon: '🥁', name: 'ドラム', note: DRUMS[st.drums] ? DRUMS[st.drums].label : '' });
  for (const a of autos) {
    const d = document.createElement('div');
    d.className = 'trk auto';
    d.title = a.tip || `いまはジャンルに合わせて自動で鳴っています。自分で${a.role === 'drums' ? '口ドラム' : '鼻歌'}を録ると、そちらに置き換わります`;
    d.innerHTML = `<div class="head">${a.icon} ${a.name}<span class="tag">自動</span></div><div class="ctl"><small style="color:#8a8aa0">${a.note}</small></div>` +
      (a.role ? `<div class="ctl"><button class="rb"${busy ? ' disabled' : ''}>● ${REC_WORD[a.role].slice(2)}</button></div>` : '');
    const rb = d.querySelector('.rb');
    if (rb) rb.onclick = () => { addTrack(a.role, true); startRec(); };
    box.appendChild(d);
  }
  const add = document.createElement('div');
  add.className = 'addtrk';
  add.innerHTML = '＋ パートを足す<div><button data-r="melody" title="ハモりや別のメロディ">🎵</button><button data-r="bass">🎸</button><button data-r="drums">🥁</button></div>';
  add.querySelectorAll('button').forEach(b => { b.disabled = busy; b.onclick = () => addTrack(b.dataset.r); });
  box.appendChild(add);
  renderGuide();
  // 上の録音ボタン：選んでいるパートに録る
  if (!busy) {
    const role = roleOf(T().inst);
    $('rec').textContent = T().notes.length ? `● ${ROLE_JP[role]}を録り直す` : `● 録音（${ROLE_JP[role]}）`;
  }
}
// いまやること
function renderGuide() {
  const g = $('guide');
  g.style.background = '';
  const has = song.tracks.some(t => t.notes.length), layered = song.tracks.filter(t => t.notes.length).length > 1;
  if (recState) {
    g.innerHTML = recState.overdub
      ? '🎧 ほかのパートが鳴ります。<b>カウント4つのあと</b>、合わせて' + (recState.drums ? '口で「ドゥ（キック）・カッ（スネア）・ツ（ハイハット）」' : '歌って') + 'ください。終わったら <b>■ 止める</b>'
      : '<b>カウント4つのあと</b>に' + (recState.drums ? '口でドラムを' : '鼻歌を歌って') + 'ください。終わったら <b>■ 止める</b>';
    return;
  }
  const step = (n, text, state) => `<span class="step ${state}">${n} ${text}</span>`;
  g.innerHTML =
    step('①', '<b>● 録音</b> を押して鼻歌を歌う', has ? 'done' : 'now') +
    step('②', '<b>▶ 再生</b>（伴奏が自動で付きます）。ジャンルや <b>🎲</b> で雰囲気を変える', has && !layered ? 'now' : has ? 'done' : '') +
    step('③', '音を重ねる：下の「自動」パートの <b>● 鼻歌で録る／口で録る</b>（🎧ヘッドホン推奨）', has ? 'now' : '');
}
function selectTrack(i) {
  song.cur = i; sel = null;
  centerView(); syncUI(); save(); draw();
}
function addTrack(role, quiet) {
  if (song.tracks.length >= 16) { toast('トラックは 16 本までです'); return; }
  pushUndo();
  const G = GENRES[song.style.genre];
  song.tracks.push(newTrack(role === 'drums' ? 'drums' : role === 'bass' ? G.inst.bass : G.inst.lead));
  selectTrack(song.tracks.length - 1);
  if (!quiet) msg(`トラック${song.tracks.length}（${ROLE_JP[role]}）を足しました。カードの「● 録る」で、ほかのパートを聞きながら重ね録りできます（ヘッドホン推奨）` +
    (role === 'drums' ? '。口で「ドゥ」＝キック、「カッ」＝スネア、「ツ」＝ハイハット' : ''));
}

// ----- ジャンルと別のアレンジ -----
function applyGenre(g) {
  pushUndo();
  const G = GENRES[g];
  song.style = genreStyle(g);
  for (const t of song.tracks) if (t.auto && roleOf(t.inst) !== 'drums') t.inst = roleOf(t.inst) === 'bass' ? G.inst.bass : G.inst.lead;
  if (harmonyNotes().length) song.chords = estimateChords();
  syncUI(); save(); draw(); restart();
  msg(`ジャンルを「${G.label}」にしました。「🎲 別のアレンジ」で同じジャンルの別案が聞けます`);
}
function newArrangement() {
  pushUndo();
  const G = GENRES[song.style.genre], before = JSON.stringify(song.style);
  let rng;
  for (let tries = 0; tries < 6; tries++) {
    song.seed = (Math.random() * 1e9) | 0;
    rng = rngOf(song.seed);
    const pick = a => a[Math.floor(rng() * a.length)];
    song.style = { genre: song.style.genre, comp: pick(G.comp), bass: pick(G.bass), drums: pick(G.drums), flavor: pick(G.flavor) };
    if (JSON.stringify(song.style) !== before) break;
  }
  if (harmonyNotes().length) song.chords = estimateChords(rng);
  syncUI(); save(); draw(); restart();
  const st = song.style;
  msg(`別のアレンジ：伴奏「${COMP[st.comp].label}」・ベース「${BASS[st.bass].label}」・ドラム「${DRUMS[st.drums].label}」・コード ${song.chords.filter(Boolean).slice(0, 4).join(' → ')} …（↶ で前の案に戻せます）`);
}

const restart = () => { if (player && !player.once) { stop(); play(); } };

$('rec').onclick = () => (recState ? stopRec() : startRec());
$('fileBtn').onclick = () => $('file').click();
// ファイルをドラッグ＆ドロップでも読み込めるように
window.addEventListener('dragover', e => { if (e.dataTransfer.types.includes('Files')) e.preventDefault(); });
window.addEventListener('drop', e => {
  const f = e.dataTransfer.files[0];
  if (!f) return;
  e.preventDefault();
  if (isSongFile(f)) readSongFile(f); else importFile(f);
});
$('file').onchange = e => { const f = e.target.files[0]; if (f) importFile(f); e.target.value = ''; };
$('play').onclick = () => (player ? stop() : play());
$('title').oninput = e => { song.title = e.target.value; save(); showSaveState(); };
$('bpm').onchange = e => { pushUndo(); song.bpm = clamp(+e.target.value || 100, 40, 240); syncUI(); save(); restart(); draw(); };
keySel.onchange = () => { pushUndo(); const [t, m] = keySel.value.split(':'); song.key = { tonic: +t, mode: m }; save(); draw(); };
$('bars').onchange = e => {
  pushUndo();
  const need = Math.ceil(songEnd() / SPB);
  song.bars = clamp(Math.max(need, +e.target.value || 1), 1, 256);
  fitChords(); syncUI(); save(); clampView(); draw();
};
$('rate').onchange = () => { pushUndo(); song.chordRate = +$('rate').value; song.chords = estimateChords(); save(); draw(); };
$('genre').onchange = e => applyGenre(e.target.value);
$('variation').onclick = newArrangement;
for (const [id, k] of [['comp', 'comp'], ['bassPat', 'bass'], ['drumPat', 'drums']]) {
  $(id).onchange = e => { pushUndo(); song.style[k] = e.target.value; save(); restart(); };
}
function transpose(d) {
  pushUndo();
  for (const t of song.tracks) if (roleOf(t.inst) !== 'drums') t.notes.forEach(n => (n.p = clamp(n.p + d, LOW, HIGH)));
  song.chords = song.chords.map(c => transposeChord(c, d));
  song.key = { ...song.key, tonic: pcOf(song.key.tonic + d) };
  for (const id in recs) if (recs[id].disp) recs[id].disp = recs[id].disp.map(v => v + d);
  syncUI(); save(); draw(); restart();
  msg(`キー ${keyName(song.key)} に移調しました`);
}
$('tup').onclick = () => transpose(1);
$('tdown').onclick = () => transpose(-1);
$('autoChord').onclick = () => { pushUndo(); song.chords = estimateChords(); save(); draw(); msg('メロディからコードを付け直しました'); };
$('undo').onclick = undo;
$('redo').onclick = redo;
$('retrans').onclick = () => { if (curRec()) { transcribe(); $('settings').open = false; } };
$('share').onclick = async () => {
  const url = location.origin + location.pathname + '#s=' + await packSong();
  try { await navigator.clipboard.writeText(url); toast('リンクをコピーしました'); }
  catch { prompt('このリンクをコピーしてください', url); }
  if (/^(localhost|127\.|\[::1\])/.test(location.hostname)) msg('※ いまは手元のサーバーなので、このリンクは他の人のパソコンでは開けません（公開すれば開けます）');
};
$('midi').onclick = () => download(new Blob([midiBytes()], { type: 'audio/midi' }), fileBase() + '.mid');
$('wav').onclick = async () => { msg('WAV を書き出し中…'); download(await renderWav(), fileBase() + '.wav'); msg('WAV を書き出しました'); };
$('mic').onchange = e => { if (e.target.value) localStorage.setItem('hanauta-mic', e.target.value); else localStorage.removeItem('hanauta-mic'); toast('マイクを切り替えました'); };
$('settings').addEventListener('toggle', () => { if ($('settings').open) fillMics(); });
if (navigator.mediaDevices && navigator.mediaDevices.addEventListener) navigator.mediaDevices.addEventListener('devicechange', fillMics);
$('newSong').onclick = () => {
  const keepStyle = song.style, s2 = defaultSong();
  s2.style = keepStyle; s2.tracks = [newTrack(GENRES[keepStyle.genre].inst.lead)];
  switchSong(s2);
  msg('新しい曲を始めました。前の曲は「📂 開く」の一覧に残っています');
};
$('openFile').onclick = () => { $('openMenu').open = false; openFromFile(); };
$('songFile').onchange = e => { const f = e.target.files[0]; if (f) readSongFile(f); e.target.value = ''; };
$('saveFile').onclick = () => saveToFile(false);
$('saveAs').onclick = () => { $('openMenu').open = false; saveToFile(true); };
$('openMenu').addEventListener('toggle', () => { if ($('openMenu').open) renderProjects(); });
// 閉じるときに PC へ保存していない変更があれば確認（ブラウザの中には自動で残っている）
window.addEventListener('beforeunload', e => { if (dirty && fileHandle) { e.preventDefault(); e.returnValue = ''; } });
// アプリとして入れたとき：.hanauta をダブルクリックで開く
if ('launchQueue' in window) launchQueue.setConsumer(async p => { if (p.files && p.files.length) { const h = p.files[0]; await readSongFile(await h.getFile(), h); } });
// 「アプリにする」ボタン（Chrome がインストールできると言ってきたときだけ出す）
let installEv = null;
window.addEventListener('beforeinstallprompt', e => { e.preventDefault(); installEv = e; $('install').hidden = false; });
window.addEventListener('appinstalled', () => { $('install').hidden = true; toast('アプリとして入れました。Dock や Launchpad から開けます'); });
$('install').onclick = async () => { if (!installEv) return; installEv.prompt(); await installEv.userChoice; installEv = null; $('install').hidden = true; };
if ('serviceWorker' in navigator && location.protocol === 'https:') navigator.serviceWorker.register('sw.js').catch(() => { });

window.addEventListener('keydown', e => {
  const mod = e.metaKey || e.ctrlKey;
  if (mod && e.key.toLowerCase() === 's') { e.preventDefault(); saveToFile(e.shiftKey); return; }
  if (mod && e.key.toLowerCase() === 'o') { e.preventDefault(); openFromFile(); return; }
  if (/INPUT|SELECT|TEXTAREA/.test(e.target.tagName) && e.target.type !== 'checkbox' && e.target.type !== 'range') return;
  if (e.code === 'Space') { e.preventDefault(); player ? stop() : play(); }
  else if (mod && e.key.toLowerCase() === 'z') { e.preventDefault(); e.shiftKey ? redo() : undo(); }
  else if (e.key.toLowerCase() === 'r' && !mod) { recState ? stopRec() : startRec(); }
  else if (e.key === 'Escape') { hideChordMenu(); sel = null; draw(); }
  else if (sel && (e.key === 'Delete' || e.key === 'Backspace')) { e.preventDefault(); deleteNote(sel); }
  else if (sel && e.key.startsWith('Arrow')) {
    e.preventDefault();
    pushUndo();
    const q = gridQ();
    if (isDrumTrack() && (e.key === 'ArrowUp' || e.key === 'ArrowDown')) {
      const i = DRUM_ROWS.indexOf(snapDrum(sel.p));
      sel.p = DRUM_ROWS[clamp(i + (e.key === 'ArrowUp' ? 1 : -1), 0, DRUM_ROWS.length - 1)];
    } else {
      if (e.key === 'ArrowUp') sel.p = clamp(sel.p + (e.shiftKey ? 12 : 1), LOW, HIGH);
      if (e.key === 'ArrowDown') sel.p = clamp(sel.p - (e.shiftKey ? 12 : 1), LOW, HIGH);
    }
    if (e.key === 'ArrowLeft') sel.s = Math.max(0, sel.s - q);
    if (e.key === 'ArrowRight') sel.s += q;
    if (e.key === 'ArrowUp' || e.key === 'ArrowDown') previewNote(sel.p);
    afterEdit(); draw();
  }
});
document.addEventListener('pointerdown', e => { if (!chordMenu.contains(e.target) && e.target !== cv) hideChordMenu(); });
window.addEventListener('resize', resize);
// メニューは外をクリックしたら閉じる。共有メニューはボタンを押したら閉じる
document.addEventListener('click', e => { for (const d of document.querySelectorAll('details.menu')) if (d.open && !d.contains(e.target)) d.open = false; });
for (const id of ['share', 'midi', 'wav']) $(id).addEventListener('click', () => ($('shareMenu').open = false));
$('fileBtn').addEventListener('click', () => ($('settings').open = false));

// ===== 起動 =====
(async () => {
  const h = location.hash;
  if (h.startsWith('#s=')) {
    try { song = await unpackSong(h.slice(3)); msg(`共有された「${song.title || '無題'}」を開きました。▶ 再生で聴けます`); }
    catch { msg('リンクが壊れているようです'); }
    history.replaceState(null, '', location.pathname);
    projId = newId(); save(false);
  } else {
    let ps = loadProjects();
    // 前の版（1曲だけ保存）からの引っ越し
    const old = localStorage.getItem('hanauta-song');
    if (old && !Object.keys(ps).length) { try { const id = newId(), s0 = normalize(JSON.parse(old)); ps[id] = { title: s0.title, updated: Date.now(), song: s0 }; storeProjects(ps); localStorage.setItem('hanauta-current', id); } catch { } }
    if (old) localStorage.removeItem('hanauta-song');
    ps = loadProjects();
    const cur = localStorage.getItem('hanauta-current');
    if (cur && ps[cur]) { projId = cur; song = normalize(ps[cur].song); }
  }
  showSaveState();
  syncUI();
  resize();
  centerView(); draw();
})();

// テスト用（合成した音声を流し込む）
window.hanauta = {
  loadRecording, get song() { return song; }, recs, midiBytes, renderWav, packSong, unpackSong, normalize, arrange,
  addTrack, selectTrack, applyGenre, newArrangement, analyzeDrums, setSong: s => { song = normalize(s); syncUI(); draw(); },
};
