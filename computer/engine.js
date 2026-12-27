// ===================================================================
// THE ENGINE. It runs the fast processor's gates quickly in a browser. It changes nothing about what they do.
//
//   Side by side.     Most gates come in sixteens: the same gate in every column of a word. If f : A -> B is a gate, then f^16 : A^16 -> B^16 is
//                     one operation on 16-bit numbers. So look for sixteen gates of a kind, and do them together.
//   Holding still.    A program's instructions hardly ever change, so currying says: put them in first, and keep the gates that are left. This is
//                     done for a whole run of ticks at once. If a program ever does write over its own instructions, the runs built from them are thrown away.
// ===================================================================
const ENGINE = (() => {
  const FULL = 0xffff;
  // ---- formulas on numbers. Building one simplifies it, and building the same one twice gives the same one.
  // Each knows which of its bits could ever be 1 ("may"), so useless masking disappears.
  const CODE = { and: 1, or: 2, xor: 3, spread: 4 };
  const Formulas = () => {
    const seen = new Map(), consts = new Map(); let n = 0;
    const node = (op, may, a, b, c, k) => ({ op, may, a, b, c, k, id: n++ });
    const once = (op, may, a, b, c, k) => { const key = c || k !== undefined ? op + ',' + a.id + ',' + (b ? b.id : '') + ',' + (c ? c.id : '') + ',' + k : (CODE[op] * 1048576 + a.id) * 1048576 + (b ? b.id : 0); let r = seen.get(key); if (!r) seen.set(key, r = node(op, may, a, b, c, k)); return r; };
    const num = k => { let r = consts.get(k); if (!r) consts.set(k, r = node('num', k, null, null, null, k)); return r; }, is = x => x.op === 'num', input = (k, may) => node('input', may, null, null, null, k);
    const and = (a, b) => { if (is(a)) [a, b] = [b, a]; if (is(b)) { if (is(a)) return num(a.k & b.k); if (!(a.may & b.k)) return num(0); if ((a.may & ~b.k) === 0) return a; if (a.op === 'and' && is(a.b)) return and(a.a, num(a.b.k & b.k)); } else if (a.id > b.id) [a, b] = [b, a]; return a === b ? a : a.may & b.may ? once('and', a.may & b.may, a, b) : num(0); };
    const or = (a, b) => { if (is(a)) [a, b] = [b, a]; if (is(b)) { if (is(a)) return num(a.k | b.k); if (!b.k) return a; if ((a.may & ~b.k) === 0) return b; } else if (a.id > b.id) [a, b] = [b, a]; return a === b ? a : once('or', a.may | b.may, a, b); };
    const xor = (a, b) => { if (is(a)) [a, b] = [b, a]; if (is(b)) { if (is(a)) return num(a.k ^ b.k); if (!b.k) return a; if (a.op === 'xor' && is(a.b)) return xor(a.a, num(a.b.k ^ b.k)); } else if (a.id > b.id) [a, b] = [b, a]; return a === b ? num(0) : once('xor', a.may | b.may, a, b); };
    const move = (a, s) => s === 0 ? a : is(a) ? num(s > 0 ? a.k << s & FULL : a.k >> -s) : (may => may ? once('move', may, a, null, null, s) : num(0))(s > 0 ? a.may << s & FULL : a.may >> -s);   // left if s > 0
    const bit = (a, i) => !(a.may >> i & 1) ? num(0) : is(a) ? num(a.k >> i & 1) : a.may === 1 ? a : a.op === 'spread' ? a.a : a.op === 'move' ? bit(a.a, i - a.k) : a.op === 'and' && is(a.b) ? bit(a.a, i) : a.op === 'xor' && is(a.b) ? xor(bit(a.a, i), num(a.b.k >> i & 1)) : once('bit', 1, a, null, null, i);
    const spread = (c, mask = FULL) => and(is(c) ? num(c.k ? FULL : 0) : once('spread', FULL, c), num(mask));
    const test = (a, mask, want) => { a = and(a, num(mask)); return is(a) ? num(+(a.k === want)) : want & ~a.may ? num(0) : a.may === 1 ? want ? a : xor(a, num(1)) : once('test', 1, a, null, null, want); };   // are these bits exactly so?
    const choose = (c, a, b) => is(c) ? c.k ? a : b : a === b ? a : is(a) && is(b) && a.k === 1 && b.k === 0 ? c : is(a) && is(b) && a.k === 0 && b.k === 1 ? xor(c, num(1)) : (a.may | b.may) === 1 && is(b) && !b.k ? and(c, a) : (a.may | b.may) === 1 && is(a) && a.k ? or(c, b) : once('choose', a.may | b.may, c, a, b);
    const mix = (c, a, b) => is(c) ? or(and(a, c), and(b, num(c.k ^ FULL))) : a === b ? a : is(b) && !b.k ? and(c, a) : is(a) && a.k === FULL ? or(c, b) : xor(b, and(c, xor(a, b)));                                                                   // a choice in each column
    return { num, input, and, or, xor, move, bit, spread, test, choose, mix, is, node };
  };
  const WRITE = { and: (a, b) => `${a}&${b}`, or: (a, b) => `${a}|${b}`, xor: (a, b) => `${a}^${b}`, move: (a, b, c, k) => k > 0 ? `${a}<<${k}&65535` : `${a}>>${-k}`, bit: (a, b, c, k) => `${a}>>${k}&1`, spread: a => `-${a}&65535`, test: (a, b, c, k) => k ? `+(${a}===${k})` : `+!${a}`, choose: (a, b, c) => `${a}?${b}:${c}` };

  // ---- from wires to formulas: find sixteen gates of a kind
  const FIELD = [['phase', 1], ['user', 1], ['pc', 16], ['ir', 16], ...[...Array(8)].map((_, i) => ['r' + i, 16]), ...HW.CSRS.map(n => [n, 16]), ...FAST.HELD.map(([n, t]) => [n === 'place' || n === 'half' ? n : n, t === HW.BIT ? 1 : 16])], AT = Object.fromEntries(FIELD.map(([n], i) => [n, i])), N = FIELD.length;
  // ins and outs say how the circuit's wires are grouped into words: [name, how many bits]
  const translate = (make, ins, outs) => {
    const owner = new Map(), places = new Map(), vecs = [],   // the first word a bit was in, and every word it is in
      marks = {}, gateOf = new Map();
    const word = ws => { if (!ws.some(w => w > 1 && !owner.has(w))) return; const v = { ws, n: vecs.length }; vecs.push(v); ws.forEach((w, i) => { if (w > 1) { if (!owner.has(w)) owner.set(w, [v, i]); if (!places.has(w)) places.set(w, []); places.get(w).push([v, i]); } }); };
    const words = (v, ty) => { if (v === undefined || v === HW.U) return; if (ty === HW.W) word(HW.flat(v)); else if (ty.k === 'prod') { words(v[0], ty.a); words(v[1], ty.b); } else if (ty.k === 'sum' && typeof v === 'object') { words(v.l, ty.a); words(v.r, ty.b); } };
    const circuit = make(K => { const within = K.within; K.word = (v, ty) => { words(v, ty); return v; }; K.within = (name, f) => name[0] === '.' && name !== '.merge' ? x => { const r = f(x); marks[name.slice(1)] = r; return r; } : within(name, f); return K; });
    circuit.gates.forEach(g => gateOf.set(g[2], g)); const live = new Set([0, 1, ...circuit.ins, ...gateOf.keys()]); vecs.forEach(v => { v.ws = v.ws.map(w => live.has(w) ? w : undefined); });   // some bits turned out not to matter
    // the inputs are words too, and they come first
    const inputs = new Map(), inWords = []; { let p = 0; for (const [, l] of ins) { const ws = circuit.ins.slice(p, p + l); inWords.push(ws); ws.forEach((w, i) => { inputs.set(w, [inWords.length - 1, i]); owner.delete(w); }); p += l; } }
  // A word can't be done all at once if one of its bits needs another. Such a bit is taken out, to be worked out alone, and we start again.
  class Knot { constructor(w) { this.w = w; } }
  const attempt = () => {
  const T = Formulas(), IN = inWords.map((ws, k) => T.input(k, ws.length === 1 ? 1 : FULL)), INV = inWords.map((ws, k) => ({ ws, n: k - 1000 })), home = w => inputs.has(w) ? [INV[inputs.get(w)[0]], inputs.get(w)[1]] : owner.get(w), busy = new Set(), lies = w => inputs.has(w) ? [home(w), ...places.get(w) || []] : owner.has(w) ? places.get(w) : []; let limit = Infinity;
  const vecNode = new Map(INV.map((v, k) => [v, IN[k]])), valueOf = (v, w) => { if (!vecNode.has(v)) { if (busy.has(v)) throw new Knot(w); busy.add(v); const was = limit; limit = v.n; vecNode.set(v, build(v.ws, v)); limit = was; } return vecNode.get(v); };
  const oneNode = new Map(), scalar = w => { if (w < 2) return T.num(w); if (!oneNode.has(w)) { const h = home(w); oneNode.set(w, h ? T.bit(valueOf(h[0], w), h[1]) : gate1(w)); } return oneNode.get(w); };
  const gate1 = w => { const [k, i] = gateOf.get(w);
    if (k === 'MUX') return T.choose(scalar(i[0]), scalar(i[1]), scalar(i[2])); if (k === 'XOR') return T.xor(scalar(i[0]), scalar(i[1]));
    const leaves = [], go = x => { const g = gateOf.get(x); if (g && g[0] === k && !home(x)) g[1].forEach(go); else leaves.push(x); }; i.forEach(go);                         // a tree of ANDs is one question about a word
    const groups = new Map(), rest = []; for (const x of leaves) { const g = gateOf.get(x), flip = !!(!home(x) && g && g[0] === 'XOR' && g[1][0] === 1), y = flip ? g[1][1] : x, h = y > 1 && home(y); if (h) { if (!groups.has(h[0])) groups.set(h[0], []); groups.get(h[0]).push([h[1], flip, x]); } else rest.push(scalar(x)); }
    for (const [v, xs] of groups) { let mask = 0, want = 0; xs.forEach(([l, flip]) => { mask |= 1 << l; if (flip === (k === 'OR')) want |= 1 << l; }); rest.push(xs.length < 2 ? scalar(xs[0][2]) : k === 'AND' ? T.test(valueOf(v, xs[0][2]), mask, want) : T.xor(T.test(valueOf(v, xs[0][2]), mask, want), T.num(1))); }
    return rest.reduce(k === 'AND' ? T.and : T.or); };
  // a word whose bits are lying about in other words: shift them into place. "undefined" is a bit nobody will look at.
  const gather = ws => { let ones = 0, spare = 0, left = []; ws.forEach((w, i) => { if (w === undefined) spare |= 1 << i; else if (w === 1) ones |= 1 << i; else if (w) left.push([w, i]); });
    let r = T.num(ones), whole = !ones; while (left.length) { // take the word that supplies the most bits, then the next
      const count = new Map(); for (const [w, i] of left) for (const [v, l] of lies(w)) if (v.n < limit && (vecNode.has(v) || !busy.has(v))) { const key = v.n * 64 + i - l; count.set(key, count.get(key) || { v, s: i - l, bits: [] }); count.get(key).bits.push([w, i]); }
      const best = [...count.values()].reduce((p, q) => !p || q.bits.length > p.bits.length || q.bits.length === p.bits.length && q.v.n > p.v.n ? q : p, null), took = best ? best.bits : left.filter(x => x[0] === left[0][0]), mask = took.reduce((m, x) => m | 1 << x[1], 0);
      left = left.filter(x => !(mask >> x[1] & 1)); r = T.or(r, best ? T.and(T.move(valueOf(best.v, took[0][0]), best.s), T.num(mask | (whole && !left.length ? spare : 0))) : T.spread(scalar(took[0][0]), mask)); whole = false; } return r; };
  const packed = new Map(), pack = ws => { const key = ws.join(); if (!packed.has(key)) packed.set(key, ws.every(w => w === undefined || w < 2 || home(w)) ? gather(ws) : build(ws, null)); return packed.get(key); };
  const build = (ws, self) => {
    const mine = w => w > 1 && gateOf.has(w) && (self ? (home(w) || [])[0] === self : !home(w)), lanes = ws.map(w => w === undefined ? null : mine(w) ? gateOf.get(w) : null);
    if (!lanes.some(Boolean)) return gather(ws); if (new Set(ws.filter(w => w !== undefined)).size === 1) return T.spread(gate1(ws.find(w => w !== undefined)));
    const kinds = {}; lanes.forEach(g => { if (g) kinds[g[0]] = (kinds[g[0]] || 0) + 1; });
    const rank = w => { const h = w > 1 && home(w); return w < 2 ? -1e6 : h ? h[0].n : 1e6 + w; }, order = is => [...is].sort((a, b) => rank(a) - rank(b));
    if (kinds.XOR && kinds.XOR >= (kinds.MUX || 0) + (kinds.AND || 0) + (kinds.OR || 0)) { // columns that aren't this kind of gate are left alone: w xor 0
      const others = ws.map((w, i) => lanes[i] && lanes[i][0] !== 'XOR' ? w : 0), mask = others.reduce((m, w, i) => w ? m | 1 << i : m, 0), a = [], b = []; ws.forEach((w, i) => { const g = lanes[i]; if (g && g[0] === 'XOR') { const o = order(g[1]); a[i] = o[1]; b[i] = o[0]; } else { a[i] = mask >> i & 1 ? 0 : w; b[i] = 0; } });
      const r = T.xor(pack(a), pack(b)); return mask ? T.or(r, split(others)) : r; }
    if (kinds.XOR) { const x = ws.map((w, i) => lanes[i] && lanes[i][0] === 'XOR' ? w : 0), y = ws.map((w, i) => x[i] ? 0 : w); return T.or(split(x), split(y)); }
    // AND, OR and MUX are all choices. Is one wire doing the choosing in every column?
    const live = lanes.map((g, i) => g && i).filter(i => i !== null), common = live.length > 1 && lanes[live[0]][1].find(w => w > 1 && live.every(i => lanes[i][0] === 'MUX' ? lanes[i][1][0] === w : lanes[i][1].includes(w)));
    const three = lanes.map(g => { if (!g) return null; const [k, i] = g; if (k === 'MUX') return i; const [x, y] = common ? [common, i[0] === common ? i[1] : i[0]] : order(i); return k === 'AND' ? [x, y, 0] : [x, 1, y]; });
    if (!common && !kinds.MUX && Object.keys(kinds).length === 1) { const k = lanes[live[0]][0], a = [], b = []; ws.forEach((w, i) => { if (three[i]) { [a[i], b[i]] = order(lanes[i][1]); } else { a[i] = k === 'AND' ? 1 : 0; b[i] = w; } }); return (k === 'AND' ? T.and : T.or)(pack(a), pack(b)); }
    const from = j => { const n = new Map(); live.forEach(i => { if (three[i][j] > 1) for (const [v, l] of lies(three[i][j])) { const key = v.n + ',' + (i - l); if (v.n < limit) n.set(key, (n.get(key) || 0) + 1); } }); return [...n].sort((a, b) => b[1] - a[1]).map(x => x[0])[0]; }, wantA = from(1), wantB = from(2), c = [], a = [], b = [];
    ws.forEach((w, i) => { if (three[i]) [c[i], a[i], b[i]] = three[i]; else if (w === undefined) c[i] = a[i] = b[i] = undefined; else { const keys = w > 1 ? lies(w).map(([v, l]) => v.n + ',' + (i - l)) : []; if (common) { a[i] = b[i] = w; } else if (keys.includes(wantA) && !keys.includes(wantB)) { c[i] = 1; a[i] = w; b[i] = undefined; } else { c[i] = 0; a[i] = undefined; b[i] = w; } } });
    return common ? T.choose(scalar(common), pack(a), pack(b)) : T.mix(pack(c), pack(a), pack(b)); };
  const split = ws => { const own = ws.filter(w => w > 1), h = own.length && home(own[0]); return h && own.every(w => (home(w) || [])[0] === h[0]) && own.some(w => gateOf.has(w)) ? build(ws, h[0]) : pack(ws); };

  const out = {}; { let p = 0; for (const [n, l] of outs) { const ws = circuit.outs.slice(p, p + l); out[n] = l === 1 ? scalar(ws[0]) : pack(ws); p += l; } } for (const n in marks) { const ws = HW.flat(marks[n]); out['.' + n] = ws.length === 1 ? scalar(ws[0]) : pack(ws); }
  return { T, IN, out }; };
  let knots = 0; const { T, IN, out } = (() => { for (;;) try { return attempt(); } catch (e) { if (!(e instanceof Knot) || !owner.delete(e.w)) throw e; knots++; } })();
    return { T, IN, out, circuit, inWords, knots, ins, outs };
  };
  const engine = translate(change => HW.build(FAST.computer, change), [...FIELD, ['m', 16], ['next', 16]], [...FIELD, ['some', 1], ['addr', 16], ['writes', 1], ['data', 16], ['look', 16]]);
  const { T, IN, out } = engine, isNum = x => x.op === 'num', DEVICES = 0xff00, [M_IN, NEXT_IN] = [N, N + 1];

  // ---- putting values in: the same formulas again, with some of the inputs known. A choice that is already made is only followed one way.
  const put = (B, state, m, next, known, count) => { const memo = new Map(known); const e = x => { let r = memo.get(x); if (r !== undefined) return r; const { op, a, b, c, k } = x;
      if (op === 'num') r = B.num(k); else if (op === 'input') r = k < N ? state[k] : k === M_IN ? m : k === NEXT_IN ? next : count;
      else if (op === 'choose') { const s = e(a); r = isNum(s) ? e(s.k ? b : c) : B.choose(s, e(b), e(c)); }
      else if (op === 'and') { const p = e(isNum(b) ? a : b); r = isNum(p) && !p.k ? p : B.and(p, e(isNum(b) ? b : a)); }
      else if (op === 'or') r = B.or(e(a), e(b)); else if (op === 'xor') r = B.xor(e(a), e(b)); else if (op === 'move') r = B.move(e(a), k); else if (op === 'bit') r = B.bit(e(a), k); else if (op === 'spread') r = B.spread(e(a)); else r = B.test(e(a), FULL, k);
      memo.set(x, r); return r; }; return e; };
  // ---- writing it down as a program
  const Writer = () => { const lines = [], used = new Set(), scopes = [new Set()], has = x => scopes.some(s => s.has(x));
    const name = x => isNum(x) ? String(x.k) : x.op === 'input' ? (used.add(x.k), 's' + x.k) : x.op === 'load' ? x.k : (has(x) || (() => { const [a, b, c] = [x.a, x.b, x.c].map(y => y && name(y)); lines.push(`const v${x.id}=${WRITE[x.op](a, b, c, x.k)};`); scopes.at(-1).add(x); })(), 'v' + x.id);
    const inside = f => { scopes.push(new Set()); f(); scopes.pop(); };
    return { lines, name, inside, add: s => lines.push(s), text: () => [...used].map(k => `const s${k}=S[${k}];`).join('') + '\n' + lines.join('\n') }; };
  const save = (w, state, first) => state.forEach((x, k) => { if (x !== first[k]) { const v = w.name(x); w.add(`S[${k}]=${v};`); } });
  const start = (B, S, fixed) => FIELD.map(([, l], k) => fixed.includes(k) ? B.num(S[k]) : B.input(k, l === 1 ? 1 : FULL)), at = n => AT[n], NEXT = FIELD.map(([n]) => n);

  // One tick, whatever the instruction is.
  const anyTick = S => { const B = Formulas(), w = Writer(), first = start(B, S, [at('phase'), at('user'), at('half')]), m = { op: 'load', may: FULL, k: 'm', id: -1 }, next = { op: 'load', may: FULL, k: 'n', id: -2 }, e = put(B, first, m, next), some = w.name(e(out.some));
    const [addr, writes, data, look] = ['addr', 'writes', 'data', 'look'].map(n => w.name(e(out[n]))); w.add(`let m=0;if(${some}){if(${writes})bus.write(${addr},${data});else m=bus.read(${addr});}const n=M[${look}];`); save(w, NEXT.map(n => e(out[n])), first); return new Function('S', 'M', 'bus', w.text()); };

  // A run of ticks, from here on, for as long as the way is known. If something unusual is about to happen (memory refused, a device, writing over a program),
  // it stops there, with the state as it was, and anyTick takes over. "special" marks the addresses where a write is unusual.
  const minus = translate(change => HW.synth(HW.terms.lam(HW.Prod(HW.W, HW.W), p => HW.kit.add(HW.terms.fst(p), HW.terms.snd(p))), change), [['a', 16], ['b', 16]], [['sum', 16]]).out.sum;
  const LONGEST = 8, HELD_SORTS = ['twice', 'memory', 'stops', 'guarded', 'setting', 'giving'], COUNT = N + 2, TICK = ['phase', 'look', 'some', 'writes', 'addr', 'data'];
  // First hold still what is the same every time this instruction is done: the instruction, and whether a program or the kernel is running. Then, for the state it
  // leaves behind, the instruction after it as well. Each of these is worked out once and kept.
  const kept = new Map(), ask = (key, make) => { let r = kept.get(key); if (!r) { if (kept.size > 20000) kept.clear(); kept.set(key, r = make()); } return r; };
  const withKnown = (S, phase, half, user, next, more) => { const B = Formulas(), names = ['phase', 'user', 'half', ...(phase ? ['ir', 'minus', ...HELD_SORTS] : [])].map(at), known = new Map([[out['.late'], B.num(0)], [out['.countdown'], B.input(COUNT, FULL)], ...more(B)]);
    return put(B, FIELD.map(([, l], k) => names.includes(k) ? S[k] : B.input(k, l === 1 ? 1 : FULL)), B.input(M_IN, FULL), next === undefined ? B.input(NEXT_IN, FULL) : B.num(next), known); };
  const kindOf = (state, phase, half, user) => { const ir = phase ? state[at('ir')].k : -1, key = `${user}${half}${ir}`, S = state;
    const sorts = ask(key, () => { const free = withKnown(S, phase, half, user, undefined, () => []); return { jumps: free(out['.jumps']), allowed: free(out['.allowed']) }; });
    return { ...sorts, way: j => ask(key + 'j' + j, () => { const e = withKnown(S, phase, half, user, undefined, B => [[out['.allowed'], B.num(1)], [out['.jumps'], B.num(j)]]); return Object.fromEntries(TICK.map(n => [n, e(out[n])])); }),
      after: (j, next) => ask(key + 'j' + j + 'n' + next, () => { const e = withKnown(S, phase, half, user, next, B => [[out['.allowed'], B.num(1)], [out['.jumps'], B.num(j)]]); return NEXT.map(n => e(out[n])); }) }; };
  const run = (S, M, isHead) => {
    const B = Formulas(), w = Writer(), user = S[at('user')], waiting = !S[at('phase')], first = start(B, S, ['phase', 'user', 'pc', 'place', 'half', ...(waiting ? [] : ['ir', 'minus', ...HELD_SORTS]), ...(user ? ['base', 'limit'] : [])].map(at)), been = new Set();
    let state = first, i = 0, counted = 0; const code = new Set(waiting ? [] : [S[at('place')]]), safe = user && S[at('base')] + S[at('limit')] <= DEVICES, stopHere = () => { w.inside(() => { if (i) save(w, state, first); w.add(`return ${i};}`); }); };
    for (; i < LONGEST; i++) {
      const now = n => state[at(n)], checks = [];
      if (!isNum(now('phase')) || !isNum(now('user')) || !isNum(now('place'))) break; const here = now('place').k * 4 + now('half').k * 2 + now('phase').k; if (been.has(here) || i && isHead(now('place').k, now('phase').k)) break; been.add(here);
      const kind = kindOf(state, now('phase').k, now('half').k, user), e = put(B, state, null, null);        // if a program is running, the run isn't begun unless there is time for all of it
      if (user && now('phase').k && now('memory').k) { const ok = e(kind.allowed); if (isNum(ok)) { if (!ok.k) break; } else checks.push('!' + w.name(ok)); }
      const jumps = e(kind.jumps), ways = (isNum(jumps) ? [jumps.k] : [1, 0]).map(j => { const x = kind.way(j); return { j, x, goes: e(x.phase), look: e(x.look), some: e(x.some), writes: e(x.writes) }; });
      if (ways.some(x => !isNum(x.goes) || x.goes.k && !isNum(x.look) || !isNum(x.some))) break;
      const { some, writes } = ways[0], addr = some.k ? w.name(e(ways[0].x.addr)) : '', word = x => (code.add(x.look.k), M[x.look.k]);
      if (some.k && writes.k) checks.push(`special[${addr}]`); else if (some.k && !safe) checks.push(`${addr}>=${DEVICES}`);
      if (checks.length) { w.add(`if(${checks.join('||')}){`); stopHere(); }
      let m = B.num(0); if (some.k) { if (writes.k) { const d = w.name(e(ways[0].x.data)); w.add(`M[${addr}]=${d};`); } else { w.add(`const m${i}=M[${addr}];`); m = B.node('load', FULL, null, null, null, 'm' + i); } }
      const after = x => { const e = put(B, state, m, null, null, count); return kind.after(x.j, x.goes.k ? word(x) : 0).map(e); }, count = user ? put(B, [first[at('timer')], B.num(FULL - counted)], null, null)(minus) : null;                // taking away 1, k times, is taking away k
      if (now('phase').k && !(now('twice').k && !now('half').k)) counted++;
      if (ways.length === 2) { const [yes, no] = ways; w.add(`if(${w.name(jumps)}){`); w.inside(() => { save(w, after(yes), first); w.add(`return ${i + 1};}`); }); state = after(no); if (!no.goes.k) { i++; break; } }
      else { state = after(ways[0]); if (!ways[0].goes.k) { i++; break; } }
    }
    if (i) save(w, state, first); w.add(`return ${i};`);
    return i ? { fn: new Function('S', 'M', 'special', w.text()), code, ticks: i, phase: S[0], user, ir: S[at('ir')], base: S[at('base')], limit: S[at('limit')], pc: S[at('pc')], at: 2 * S[at('place')] + S[0] } : null;
  };

  // ---- a processor. "bus" answers for the devices, and says when to stop.
  const REST = 20000;                                                                            // making a run takes about a millisecond, so there are this many ticks between one and the next
  const USUAL = 500;                                                                             // how often a place is passed before it is worth making a run for it
  const processor = (M, bus, HOT = USUAL, rest = REST) => {
    const S = new Int32Array(N), ticks = [], runs = Array(131072), heat = new Uint16Array(131072), misses = new Uint8Array(131072), special = new Uint8Array(65536).fill(1, DEVICES), builtFrom = new Map(), stats = { runs: 0, held: 0, single: 0 }; let spare = 0; const isHead = (p, phase) => !!runs[2 * p + phase];
    const P = at('place'), H = at('half'), IR = at('ir'), PC = at('pc'), BASE = at('base'), LIMIT = at('limit'), TIMER = at('timer');
    const drop = r => { if (runs[r.at] === r) runs[r.at] = undefined; heat[r.at] = ++misses[r.at] > 6 ? HOT + 1 : 0; };
    const careful = { read: bus.read, write: (a, v) => { if (a < DEVICES && special[a]) { for (const r of builtFrom.get(a) || []) drop(r); builtFrom.delete(a); special[a] = 0; } bus.write(a, v); } };
    const single = () => { const k = S[0] | S[1] << 1 | S[H] << 2; (ticks[k] || (ticks[k] = anyTick(S)))(S, M, careful); stats.single++; };
    // run until the count is used up or the bus says stop. Gives back how many ticks it did.
    const go = n => { let done = 0; while (done < n && !bus.stopped()) { const p = 2 * S[P] + S[0], r = runs[p];
        if (r && !S[H] && n - done >= r.ticks) { if (r.user === S[1] && r.pc === S[PC] && (!r.phase || r.ir === S[IR]) && (!r.user || r.base === S[BASE] && r.limit === S[LIMIT] && S[TIMER] > r.ticks)) { const k = r.fn(S, M, special); if (k) { done += k; spare += k; stats.held += k; continue; } }
          else if (r.phase && r.ir !== S[IR] || r.user !== S[1]) drop(r); }
        else if (!r && !S[H] && heat[p] < HOT && (heat[p] + 1 < HOT || spare >= rest) && ++heat[p] === HOT) { spare = 0; const made = run(S, M, isHead); if (made) { runs[p] = made; for (const a of made.code) { special[a] = 1; if (!builtFrom.has(a)) builtFrom.set(a, []); builtFrom.get(a).push(made); } stats.runs++; continue; } }
        const was = S[1]; single(); done++; spare++; if (was && !S[1]) bus.entered(); } return done; };
    const load = r => { FIELD.forEach(([n], k) => { S[k] = n[0] === 'r' && n.length === 2 ? r.regs[+n[1]] : r[n] || 0; }); S[P] = r.pc + (r.user ? r.base : 0) & FULL; };   // only between instructions
    const state = () => { const r = { regs: [] }; FIELD.forEach(([n], k) => { if (n[0] === 'r' && n.length === 2) r.regs.push(S[k]); else r[n] = S[k]; }); return r; };
    return { S, go, load, state, stats };
  };
  return { ...engine, FIELD, AT, N, Formulas, WRITE, translate, processor, run, anyTick };
})();
