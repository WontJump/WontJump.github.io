// ===================================================================
// SYSTEM. The operating system, written with the same kit as the hardware.
//
//   1. Two new objects, a word and a memory, and the machine's own
//      instructions as arrows between them.
//   2. The kernel. Memory plus the program that stopped go in, and
//      memory plus the program to run next come out. The sixteen system
//      calls are a coproduct, and the kernel is the one arrow out of it.
//   3. Two meanings: a function to run, and machine code.
// ===================================================================
const OS = (() => {
  const { lam, app, pair, fst, snd, inl, inr, match, star, let_, object, arrow, again: iterate, called, need, Prod, Sum, Fun, BIT, ONE } = HW.terms, U = HW.U;

  // =================================================== 1. THE KIT
  const WORD = object('Word'), MEM = object('Memory'), W2 = Prod(WORD, WORD), Maybe = t => Sum(ONE, t);
  const nums = new Map(), num = n => { n &= 0xffff; if (!nums.has(n)) nums.set(n, arrow(['word', n], star, ONE, WORD)); return nums.get(n); }, op = o => (a, b) => arrow(['op', o], pair(a, b), W2, WORD);
  const [add, sub, band, mul, shr] = ['add', 'sub', 'and', 'mul', 'shr'].map(op), plus = (a, n) => add(a, num(n));
  const isZero = a => arrow(['isZero'], a, WORD, BIT), below = (a, b) => arrow(['below'], pair(a, b), W2, BIT), equal = (a, b) => isZero(sub(a, b));
  const hold = a => arrow(['hold'], a, WORD, WORD);                                     // changes nothing: only says "keep this in a register"

  // An action is an arrow that is also given the memory, and hands it on. There is only ever one memory, so it must be used in order.
  const get = a => m => arrow(['get'], pair(m, a), Prod(MEM, WORD), Prod(MEM, WORD)), put = (a, w) => m => pair(arrow(['put'], pair(m, pair(a, w)), Prod(MEM, W2), MEM), star);
  const give = x => m => pair(m, x), then = (p, f) => m => let_(p(m), r => f(snd(r))(fst(r)));
  const steps = body => m => { const it = body(), go = x => { const { done, value } = it.next(x); return done ? value : then(value, go); }; return go()(m); };   // "yield" does an action, then carries on
  const when = (s, no, yes) => m => match(s, x => no(x)(m), y => yes(y)(m));             // look at cases
  const repeat = (x, f) => m => iterate(pair(m, x), s => let_(f(snd(s))(fst(s)), r => match(snd(r), a => inl(pair(fst(r), a), Prod(MEM, f.gives)), b => inr(pair(fst(r), b), s.ty))));
  const looping = (gives, f) => Object.assign(f, { gives });

  // ================================================ 2. THE KERNEL
  // ---- where things are. A program that is not running is a row of words: where it was, its seven registers, and so on.
  const ROW = { pc: 0, arg: 1, base: 8, limit: 9, alive: 10, input: 11, output: 12, next: 13, console: 14 };
  const STUCK = 9, SCREENED = 10, SPARE = 11, SPARES = 8, DEV = 0xff00, QUANTUM = 800;     // the spare words are for the compiler
  // The screen lives where a fourth program would: pixels, depth per column, scaling steps, background, pictures.
  const SCREEN = { W: 64, H: 48, PIXELS: 0xb800, DEPTH: 0xc400, STEP: 0xc440, BACK: 0xc540, BACK_END: 0xc570, PICTURES: 0xc600 };
  const of = (p, field) => plus(p, ROW[field]);

  // ---- a call ends in one of four ways, so its result is a coproduct
  const LEFT = Sum(WORD, Maybe(WORD)), RIGHT = Sum(ONE, Maybe(WORD)), RESULT = Sum(LEFT, RIGHT);
  const answer = w => give(inl(inl(w, Maybe(WORD)), RIGHT)), pause = w => give(inl(inr(w ? inr(w, ONE) : inl(star, WORD), WORD), RIGHT));
  const wait = give(inr(inl(star, Maybe(WORD)), LEFT)), end = why => give(inr(inr(why ? inr(why, ONE) : inl(star, WORD), ONE), LEFT)), UNIT = num(1);

  // ---- the calls. Each is an arrow of its own: what it does to memory, and how it ends.
  const call = (name, does) => ({ name, does: (p, cause) => does(p, cause) }), fault = call('fault', (p, cause) => end(cause));
  const arg = p => get(of(p, 'arg')), pipe = (p, side, f) => then(get(of(p, side)), q => when(isZero(q), () => f(q), () => end(num(24))));
  const exit = call('exit', () => end());
  const putc = call('putc', p => steps(function* () { yield put(yield get(of(p, 'console')), shr(yield arg(p), num(1))); return answer(UNIT); }));
  const yields = call('yield', () => pause(UNIT));
  // A pipe is a queue of up to eight words: how many were read, how many were written, then the words.
  const send = call('send', p => pipe(p, 'output', q => steps(function* () { const w = yield get(plus(q, 1)), r = yield get(q);
    return when(equal(sub(w, r), num(8)), () => steps(function* () { yield put(plus(add(band(w, num(7)), q), 2), yield arg(p)); yield put(plus(q, 1), plus(w, 1)); return answer(UNIT); }), () => wait); })));
  const recv = call('recv', p => pipe(p, 'input', q => steps(function* () { const w = yield get(plus(q, 1)), r = yield get(q);
    return when(equal(w, r), () => steps(function* () { const x = yield get(plus(add(band(r, num(7)), q), 2)); yield put(q, plus(r, 1)); return answer(x); }), () => wait); })));
  const device = d => steps(function* () { const x = yield get(num(DEV + d)); return answer(plus(add(x, x), 1)); }), getc = call('getc', () => device(2));   // a number n is kept as 2n + 1
  // A fair coin. Each program has its own, beside its own console, so what one program sees can't depend on when another one runs.
  const coin = call('coin', p => then(get(of(p, 'console')), c => then(get(plus(c, 16)), x => answer(plus(add(x, x), 1)))));

  // ---- the calls that draw, for a machine that was started with a screen
  const draws = (name, does) => call(name, (p, cause) => then(get(num(SCREENED)), s => when(isZero(s), () => does(p), () => end(cause))));
  const three = (p, f) => steps(function* () { // the argument (a, (b, c)): follow two pointers, staying inside the program's own memory
    const base = yield get(of(p, 'base')), last = plus(yield get(of(p, 'limit')), -1), a = yield arg(p), bad = () => end(num(2));
    return when(below(a, last), bad, () => steps(function* () { const b = yield get(plus(add(a, base), 1)), x = yield get(add(a, base));
      return when(below(b, last), bad, () => steps(function* () { const y = yield get(add(b, base)), z = yield get(plus(add(b, base), 1)); return f(shr(x, num(1)), shr(y, num(1)), shr(z, num(1))); })); })); });
  const NEXT3 = Prod(WORD, W2), row3 = (a, b, c) => pair(a, pair(b, c)), un3 = (s, f) => f(fst(s), fst(snd(s)), snd(snd(s)));
  const round = (a, b, left) => steps(function* () { a = yield keep(a); b = yield keep(b); left = yield keep(left); return give(match(isZero(left), () => inl(row3(a, b, left), WORD), () => inr(b, NEXT3))); });
  const pixels = (n, dst, loop) => when(isZero(n), () => loop, () => give(dst));           // nothing to draw: stay where you are
  const copy = (src, dst, n) => pixels(n, dst, repeat(row3(src, dst, n), looping(WORD, s => un3(s, (src, dst, n) => steps(function* () { yield put(dst, yield get(src)); return round(plus(src, 1), plus(dst, 1), plus(n, -1)); })))));
  // stretch a column of a picture down the screen, a pixel at a time. "paint" says what to do with each.
  const stretch = (h, picture, dst, paint) => steps(function* () {
    const step = yield get(plus(h, SCREEN.STEP)), tex = yield keep(plus(mul(picture, num(16)), SCREEN.PICTURES)), eight = yield keep(hold(num(8))), tall = below(h, num(SCREEN.H));
    const from = yield give(match(tall, () => pair(mul(shr(sub(h, num(SCREEN.H)), num(1)), step), num(SCREEN.H)), () => pair(num(0), h))), start = fst(from), rows = snd(from);
    return pixels(rows, dst, repeat(row3(start, dst, rows), looping(WORD, s => un3(s, (at, dst, n) => steps(function* () { yield paint(dst, yield get(add(shr(at, eight), tex))); return round(add(at, step), plus(dst, 1), plus(n, -1)); }))))); });
  const keep = x => m => let_(x, v => pair(m, v)), known = q => match(below(q, num(736)), () => num(0), () => q);
  const above = h => match(below(h, num(SCREEN.H)), () => num(0), () => shr(sub(num(SCREEN.H), h), num(1))), top = x => plus(mul(x, num(SCREEN.H)), SCREEN.PIXELS);
  const column = draws('column', p => three(p, (x, h, q) => steps(function* () { // background, wall, background
    x = yield keep(band(x, num(63))); h = yield keep(band(h, num(255))); yield put(plus(x, SCREEN.DEPTH), h);
    const first = yield keep(top(x)), wall = yield copy(num(SCREEN.BACK), first, yield give(above(h))), under = yield stretch(h, yield give(known(q)), wall, put), left = yield keep(sub(plus(first, SCREEN.H), under));
    yield copy(sub(num(SCREEN.BACK_END), left), under, left); return answer(UNIT); })));
  const sprite = draws('sprite', p => three(p, (x, h, q) => steps(function* () { // only where it is nearer than what is there
    h = yield keep(band(h, num(255))); const over = yield keep(band(x, num(64))), deep = yield keep(plus(band(x, num(63)), SCREEN.DEPTH));
    const seen = yield when(isZero(over), () => give(HW.terms.lit(1)), () => then(get(deep), d => when(below(d, h), () => give(HW.terms.lit(0)), () => then(put(deep, h), () => give(HW.terms.lit(1))))));
    yield when(seen, () => give(star), () => then(stretch(h, known(q), add(top(band(x, num(63))), above(h)), (dst, c) => when(isZero(c), () => put(dst, c), () => give(star))), () => give(star)));
    return answer(UNIT); })));
  const keys = draws('keys', () => device(4)), flip = draws('flip', () => then(put(num(DEV + 5), UNIT), () => answer(UNIT)));
  const status = draws('status', p => three(p, (a, b, c) => steps(function* () { yield put(num(DEV + 6), a); yield put(num(DEV + 7), b); yield put(num(DEV + 8), c); return answer(UNIT); })));

  // One dot. On top of its own colour it makes that brighter, so a crowd of dots shows how thick it is. (A colour is a number below 64, plus 64 for each step darker.)
  const dot = draws('dot', p => three(p, (x, y, c) => steps(function* () {
    x = yield keep(x); y = yield keep(y); c = yield keep(c);
    return when(below(x, num(64)), () => answer(UNIT), () => when(below(y, num(SCREEN.H)), () => answer(UNIT), () => steps(function* () {
      const at = yield keep(add(top(x), y)), old = yield get(at);
      const now = yield when(equal(band(old, num(63)), band(c, num(63))), () => give(c), () => when(below(old, num(64)), () => give(sub(old, num(64))), () => give(old)));
      yield put(at, now); return answer(UNIT); }))); })));
  // A program that can't go on says why.
  const fail = call('fail', p => then(arg(p), w => end(w)));

  // The sixteen calls. The last four bits of the reason say which one, just as the first four bits of an instruction do.
  const CALLS = [exit, putc, yields, send, recv, getc, fail, dot, keys, column, sprite, flip, status, fault, fault, coin];

  // ---- after a call: one arrow for each way it can end
  const calm = put(num(STUCK), num(0)), halt = why => put(num(DEV + 1), num(why));
  // Whose turn is it? Go round the ring until somebody is still alive.
  const turn = p => repeat(p, looping(WORD, q => steps(function* () { const r = yield get(of(q, 'next')), alive = yield get(of(r, 'alive'));
    return when(isZero(alive), () => give(inr(r, WORD)), () => when(equal(r, p), () => give(inl(r, WORD)), () => then(halt(1), () => give(inr(r, WORD))))); })));
  const settle = (p, result) => when(result, a => when(a,
      w => steps(function* () { yield put(of(p, 'arg'), w); yield calm; return give(p); }),                                        // an answer: carry on
      m => steps(function* () { yield when(m, () => give(star), w => put(of(p, 'arg'), w)); yield calm; return turn(p); })),       // a pause: somebody else's turn
    b => when(b,
      () => steps(function* () { const pc = yield get(of(p, 'pc')); yield put(of(p, 'pc'), plus(pc, -1)); const n = plus(yield get(num(STUCK)), 1); yield put(num(STUCK), n);   // waiting: ask again later
        return when(equal(n, num(16)), () => turn(p), () => then(halt(2), () => give(p))); }),
      why => steps(function* () { yield when(why, () => give(star), w => then(get(of(p, 'console')), c => put(plus(c, 8), w))); yield put(of(p, 'alive'), num(0)); yield put(num(DEV + 3), p); yield calm; return turn(p); })));

  // ---- the kernel is those, one after another:   Memory × (Program × Reason) -> Memory × Program
  const FROM = Prod(MEM, W2), named = (name, f) => m => called(name, f(m)), bit = (w, i) => match(isZero(band(w, num(1 << i))), () => HW.terms.lit(1), () => HW.terms.lit(0));
  const choose = (calls, i, cause, f) => calls.length === 1 ? f(calls[0]) : when(bit(cause, i), () => choose(calls.slice(0, calls.length / 2), i - 1, cause, f), () => choose(calls.slice(calls.length / 2), i - 1, cause, f));
  const kernelOf = calls => lam(FROM, x => { const p = fst(snd(x)), cause = snd(snd(x)), run = c => named(c.name, c.does(p, cause));
    return then(when(isZero(cause), () => when(bit(cause, 4), () => run(fault), () => choose(calls, 3, cause, run)), () => named('timer', pause())), r => named('after', settle(p, r)))(fst(x)); });
  const kernel = kernelOf(CALLS);

  // =============================================== 3. THE MEANINGS
  const DO = { add: (a, b) => a + b & 0xffff, sub: (a, b) => a - b & 0xffff, and: (a, b) => a & b, mul: (a, b) => Math.imul(a, b) & 0xffff, shr: (a, b) => a >>> (b & 15), ltu: (a, b) => +(a < b) };
  // ---- meaning 1: a function. The memory is really changed, so check that nobody looks at an old one.
  const run = (term, bus) => { let latest = {}; const use = m => { if (m !== latest) throw Error('an old memory was used'); return latest = {}; };
    const K = { ...HW.Soft, word: n => () => n, op: o => ([a, b]) => DO[o](a, b), isZero: () => a => +(a === 0), below: () => ([a, b]) => +(a < b), hold: () => a => a,
      get: () => ([m, a]) => { const n = use(m); return [n, bus.read(a)]; }, put: () => ([m, [a, w]]) => { const n = use(m); bus.write(a, w); return n; },
      again: f => ([c, a]) => { for (;;) { const s = HW.either(f([c, a])); if (s.t === 1) return s.r; a = s.l; } } };
    const f = HW.functor(K, HW.compile(term))(U); return (p, cause) => f([latest, [p, cause]])[1]; };

  // ---- meaning 2: machine code. A word is a register, a memory is the order things happen in, and a choice is a branch.
  // Here an arrow A -> B takes an A and says what to do next with the B ("k").
  const REGS = 7;
  class Tag { constructor(t, v) { this.t = t; this.v = v; } }                              // which case it is, already known
  class Test { constructor(w, yes) { this.w = w; this.yes = yes; } }                       // which case it is, known when it runs: is w zero?
  const build = term => {
    const blocks = []; let ids = 0, cur, here = 'entry'; const lines = {};
    const value = def => ({ id: ids++, def }), block = (from, params = []) => { const b = { n: blocks.length, from, params, code: [], seen: new Map(), end: null, mem: {}, part: here }; blocks.push(b); return b; };
    const emit = (o, a, b, effect) => { const key = o + (a.id ?? '#' + a) + ',' + (b === undefined ? '' : b.id ?? '#' + b); if (!effect) for (let c = cur; c; c = c.from) if (c.seen.has(key)) return c.seen.get(key);   // worked out once already
      const v = value(o); cur.code.push({ o, a, b, v, part: here }); if (!effect) cur.seen.set(key, v); return v; };
    const use = m => { if (m !== cur.mem) throw Error('an old memory was used'); return cur.mem = {}; };
    // Two ways to the same place share one copy of what happens next, provided the same cases are known.
    const like = v => v === U ? '*' : typeof v === 'number' || v.id !== undefined ? 'w' : Array.isArray(v) ? `(${like(v[0])},${like(v[1])})` : v instanceof Tag ? v.t + like(v.v) : v instanceof Test ? 't' + +v.yes : typeof v === 'function' ? 'f' : 'm';
    const words = v => v === U || typeof v === 'function' ? [] : typeof v === 'number' || v.id !== undefined ? [v] : Array.isArray(v) ? [...words(v[0]), ...words(v[1])] : v instanceof Tag ? words(v.v) : v instanceof Test ? [v.w] : [];
    const again = (v, w, m) => v === U || typeof v === 'function' ? v : typeof v === 'number' || v.id !== undefined ? w.shift() : Array.isArray(v) ? [again(v[0], w, m), again(v[1], w, m)] : v instanceof Tag ? new Tag(v.t, again(v.v, w, m)) : v instanceof Test ? new Test(w.shift(), v.yes) : m;
    const join = k => { const made = new Map(), from = cur, mem = cur.mem; return v => { const key = like(v), quiet = !key.includes('m'); if (quiet && cur.mem !== mem) throw Error('a memory was thrown away'); args = words(v); let b = made.get(key), first = !b; if (first) { b = block(from, args.map(() => value('param'))); made.set(key, b); if (quiet) b.mem = mem; } cur.end = { o: 'jump', to: b, args }; if (first) { cur = b; k(again(v, b.params.slice(), b.mem)); } }; };
    const fork = (s, no, yes) => { const at = cur, a = block(at), b = block(at); a.mem = b.mem = at.mem; at.end = s.yes ? { o: 'test', w: s.w, zero: a, other: b } : { o: 'test', w: s.w, zero: b, other: a }; const was = here; cur = a; no(); here = was; cur = b; yes(); here = was; };
    const cases = (s, no, yes) => { if (s instanceof Tag) return s.t ? yes(s.v) : no(s.v); if (typeof s.w === 'number') return (s.w !== 0) === s.yes ? yes(U) : no(U); fork(s, () => no(U), () => yes(U)); };
    const K = {
      id: () => (x, k) => k(x), comp: (g, f) => (x, k) => f(x, y => g(y, k)), bang: () => (x, k) => k(U), fork: (f, g) => (x, k) => f(x, a => g(x, b => k([a, b]))), exl: () => (p, k) => k(p[0]), exr: () => (p, k) => k(p[1]),
      curry: f => (a, k) => k((b, k2) => f([a, b], k2)), apply: () => (p, k) => p[0](p[1], k), inl: () => (x, k) => k(new Tag(0, x)), inr: () => (x, k) => k(new Tag(1, x)),
      cases: (f, g) => ([c, s], k) => { const j = s instanceof Tag || typeof s.w === 'number' ? k : join(k); cases(s, x => f([c, x], j), y => g([c, y], j)); },
      again: f => ([c, a], k) => { const out = join(k), round = join(x => f([c, x], s => cases(s, round, out))); round(a); },
      word: n => (x, k) => k(n), op: o => ([a, b], k) => k(typeof a === 'number' && typeof b === 'number' ? DO[o](a, b) : emit(o, a, b)), hold: () => (a, k) => k(typeof a === 'number' ? emit('hold', a) : a),
      isZero: () => (a, k) => k(new Test(a, false)), below: () => ([a, b], k) => k(new Test(typeof a === 'number' && typeof b === 'number' ? DO.ltu(a, b) : emit('ltu', a, b), true)),
      get: () => ([m, a], k) => { const n = use(m); k([n, emit('get', a, 0, true)]); }, put: () => ([m, [a, w]], k) => { const n = use(m); emit('put', a, w, true); k(n); },
      within: (name, f) => (x, k) => { const was = here; here = name; f(x, y => { const inner = here; here = was; k(y); here = inner; }); here = was; },
    };
    const start = cur = block(null, [value('param'), value('param')]);
    HW.functor(K, HW.compile(term))(U, f => f([start.mem, [start.params[0], start.params[1]]], ([, p]) => { cur.end = { o: 'done', p }; }));
    return { blocks, start };
  };

  // ---- tidying: only registers are left to choose. Seven of them, and a few spare words for whatever doesn't fit.
  const small = (n, bits) => { const s = n << 16 >> 16; return s >= -(1 << bits - 1) && s < 1 << bits - 1; }, signed = n => n << 16 >> 16;
  const finish = ({ blocks, start }, assemble) => {
    // a word that is the same whichever way you came is not a choice
    for (let more = true; more;) { more = false; const live = new Set(), visit = b => { if (live.has(b)) return; live.add(b); const e = b.end; if (e.o === 'jump') visit(e.to); if (e.o === 'test') { visit(e.zero); visit(e.other); } }; visit(start); blocks = blocks.filter(b => live.has(b));
      const into = new Map(); blocks.forEach(b => b.end.o === 'jump' && into.set(b.end.to, [...(into.get(b.end.to) || []), b.end])); const to = new Map();
      for (const b of blocks) if (into.has(b)) b.params.forEach((p, i) => { const all = new Set(into.get(b).map(e => e.args[i]).filter(a => a !== p)); if (all.size === 1 && !to.size) { to.set(p, [...all][0]); into.get(b).forEach(e => e.args.splice(i, 1)); b.params.splice(i, 1); more = true; } });
      const f = v => to.has(v) ? to.get(v) : v; if (to.size) for (const b of blocks) { b.code.forEach(c => { c.a = f(c.a); c.b = f(c.b); }); if (b.end.args) b.end.args = b.end.args.map(f); if (b.end.w !== undefined) b.end.w = f(b.end.w); if (b.end.p) b.end.p = f(b.end.p); } }
    // a test that leads to the same place either way is not a test
    { const on = b => { while (b.end.o === 'jump' && !b.code.length && !b.end.args.length) b = b.end.to; return b; }; for (let more = true; more;) { more = false; for (const b of blocks) { const e = b.end; if (e.o !== 'test') continue; const z = on(e.zero), o = on(e.other), known = typeof e.w === 'number'; if (known || z === o && !z.params.length) { b.end = { o: 'jump', to: known ? e.w ? e.other : e.zero : z, args: [] }; more = true; } } }
      const live = new Set(), visit = b => { if (live.has(b)) return; live.add(b); if (b.end.o === 'jump') visit(b.end.to); if (b.end.o === 'test') { visit(b.end.zero); visit(b.end.other); } }; visit(start); blocks = blocks.filter(b => live.has(b)); }
    // choose instructions
    const made = new Map(), held = new Set(); let ids = 1e6; const fresh = def => ({ id: ids++, def });
    for (const b of blocks) { const out = [], consts = new Map(), con = (n, part) => { if (n === 0) return 0; if (!consts.has(n)) { const v = fresh('li'); out.push({ o: 'li', n, v, use: [], part }); consts.set(n, v); } return consts.get(n); };
      for (const { o, a, b: c, v, part } of b.code) { const num = x => typeof x === 'number', reg = x => num(x) ? con(x, part) : x;
        const addi = (x, n) => { const w = made.get(x); if (w && w.o === 'addi' && small(w.n + n, 6)) { x = w.use[0]; n += w.n; } const i = { o: 'addi', n, v, use: [x], part }; made.set(v, i); out.push(i); };
        if (o === 'hold') { out.push({ o: 'li', n: a, v, use: [], part }); held.add(v); }
        else if (o === 'add' && num(c) && small(c, 6)) addi(reg(a), signed(c)); else if (o === 'add' && num(a) && small(a, 6)) addi(reg(c), signed(a)); else if (o === 'sub' && num(c) && small(-c, 6)) addi(reg(a), signed(-c));
        else if (o === 'get' || o === 'put') { let at = a, n = 0; if (num(a)) { if (a < 32) { at = 0; n = a; } else at = con(a, part); } else { const w = made.get(a); if (w) { at = w.use[0]; n = w.n; } } out.push(o === 'get' ? { o: 'ld', n, v, use: [at], part, keep: true } : { o: 'st', n, use: [reg(c), at], part, keep: true }); }
        else out.push({ o, v, use: [reg(a), reg(c)], part }); }
      b.code = out; }
    // forget whatever nobody uses
    const isReg = x => typeof x === 'object' && x !== null, ends = b => b.end.o === 'jump' ? b.end.args.filter(isReg) : b.end.o === 'test' ? [b.end.w] : [b.end.p], next = b => b.end.o === 'jump' ? [b.end.to] : b.end.o === 'test' ? [b.end.zero, b.end.other] : [];
    const clean = () => { for (let more = true; more;) { more = false; const used = new Set(); blocks.forEach(b => { b.code.forEach(c => c.use.forEach(u => used.add(u))); ends(b).forEach(u => used.add(u)); });
      blocks.forEach(b => { const n = b.code.length; b.code = b.code.filter(c => c.keep || used.has(c.v)); if (b.code.length < n) more = true; b.params.slice().forEach(p => { if (used.has(p) || b === start) return; const i = b.params.indexOf(p); b.params.splice(i, 1); blocks.forEach(q => q.end.to === b && q.end.args.splice(i, 1)); more = true; }); }); } };
    clean();
    // how deep in loops is each block?
    const order = [], seen = new Map(), loops = new Map(blocks.map(b => [b, 0])); { const walk = b => { seen.set(b, 1); for (const n of next(b)) if (!seen.has(n)) walk(n); else if (seen.get(n) === 1) { const body = new Set([n]), up = x => { if (body.has(x)) return; body.add(x); blocks.filter(q => next(q).includes(x)).forEach(up); }; up(b); body.forEach(x => loops.set(x, loops.get(x) + 1)); } seen.set(b, 2); order.unshift(b); }; walk(start); }
    let slots = 0; const never7 = new Set(), noSpill = held;
    const live = () => { const into = new Map(blocks.map(b => [b, new Set()])); for (let more = true; more;) { more = false; for (const b of order.slice().reverse()) { const l = new Set(next(b).flatMap(n => [...into.get(n)])); ends(b).forEach(u => l.add(u)); for (const c of b.code.slice().reverse()) { l.delete(c.v); c.use.forEach(u => isReg(u) && l.add(u)); } b.params.forEach(p => l.delete(p)); if (l.size !== into.get(b).size) { into.set(b, l); more = true; } } } return into; };
    // Put a word away in a spare place, and fetch it back once in each block that needs it. A constant is simply made again.
    const spill = v => { const home = blocks.flatMap(b => b.code).find(c => c.v === v), again = home && home.o === 'li', n = again ? home.n : { spare: slots++ };
      const fetch = (out, part) => { const t = fresh(); noSpill.add(t); out.push(again ? { o: 'li', n, v: t, use: [], part } : { o: 'ld', n, v: t, use: [0], part, keep: true }); return t; }, store = (out, part) => again || out.push({ o: 'st', n, use: [v, 0], part, keep: true });
      for (const b of blocks) { const out = []; let t = null, just = false; if (b.params.includes(v)) { store(out, b.part); just = !again; }
        for (const c of b.code) { if (c.v === v && again) continue; if (c.use.includes(v) && !just) { t = t || fetch(out, c.part); c.use = c.use.map(u => u === v ? t : u); } just = false; out.push(c); if (c.v === v) { store(out, c.part); just = true; } }
        const e = b.end, swap = u => u !== v || just ? u : t = t || fetch(out, b.part); if (e.args) e.args = e.args.map(swap); if (e.w) e.w = swap(e.w); if (e.p) e.p = swap(e.p); b.code = out; } noSpill.add(v); };
    // words that are put away at different times can share a spare word
    const spares = () => { const touch = c => typeof c.n === 'object' ? c.n : null, into = new Map(blocks.map(b => [b, new Set()])), clash = new Map(), at = new Map(), scan = b => { const l = new Set(next(b).flatMap(n => [...into.get(n)])); for (const c of b.code.slice().reverse()) { const s = touch(c); if (!s) continue; if (c.o === 'st') { l.delete(s); if (!clash.has(s)) clash.set(s, new Set()); l.forEach(x => { clash.get(s).add(x); if (!clash.has(x)) clash.set(x, new Set()); clash.get(x).add(s); }); } else l.add(s); } return l; };
      for (let more = true; more;) { more = false; for (const b of order.slice().reverse()) { const l = scan(b); if (l.size !== into.get(b).size) { into.set(b, l); more = true; } } } [...clash.keys()].forEach(s => { let n = SPARE; while ([...clash.get(s)].some(x => at.get(x) === n)) n++; if (n >= SPARE + SPARES) throw Error('no spare words left'); at.set(s, n); }); return at; };
    const afters = new Map(), after = b => { if (!afters.has(b)) { const s = new Set(), go = x => { if (!s.has(x)) { s.add(x); next(x).forEach(go); } }; go(b); afters.set(b, s); } return afters.get(b); };   // everything that can still happen
    // give out registers, block by block. If there are too many words at once, the least used one is put away.
    const colour = () => { const into = live(), reg = new Map([[0, 0]]), cost = new Map(), note = (u, b) => { if (isReg(u)) { if (!cost.has(u)) cost.set(u, []); cost.get(u).push(b); } }, wish = new Map(), hint = (a, b) => isReg(a) && isReg(b) && [[a, b], [b, a]].forEach(([x, y]) => wish.set(x, [...(wish.get(x) || []), y]));
      blocks.forEach(b => { b.params.forEach(p => note(p, b)); b.code.forEach(c => { note(c.v, b); c.use.forEach(u => note(u, b)); if (c.o === 'addi' || c.o === 'add') hint(c.v, c.use[0]); }); ends(b).forEach(u => note(u, b)); if (b.end.o === 'jump') b.end.args.forEach((a, i) => hint(a, b.end.to.params[i])); });
      for (const b of order) { const now = new Set(into.get(b)), then = []; { const l = new Set(next(b).flatMap(n => [...into.get(n)])); ends(b).forEach(u => l.add(u)); for (let i = b.code.length - 1; i >= 0; i--) { then[i] = new Set(l); const c = b.code[i]; l.delete(c.v); c.use.forEach(u => isReg(u) && l.add(u)); } }
        const pick = (v, others, rest) => { const taken = new Set([...others].filter(u => u !== v).map(u => reg.get(u))), free = []; for (let r = 1; r <= REGS; r++) if (!taken.has(r) && !(r === 7 && never7.has(v))) free.push(r); if (!free.length) { const soon = new Set(rest.flatMap(c => c.use)), ahead = after(b), dear = u => cost.get(u).reduce((n, q) => n + (ahead.has(q) ? 100 ** loops.get(q) : 0), 0) + (soon.has(u) ? 50 : 0), c = [...others, v].filter(u => !noSpill.has(u)).sort((x, y) => dear(x) - dear(y)); if (!c.length) throw Error('too many words at once'); return c[0]; }
          const w = (wish.get(v) || []).map(u => reg.get(u)).find(r => free.includes(r)); reg.set(v, v === start.params[0] && free.includes(1) ? 1 : w || (free.includes(7) && free.length > 1 && 0) || free[free.length - 1]); return null; };
        const ps = new Set([...now, ...b.params]); for (const p of b.params) { const s = pick(p, new Set([...ps].filter(u => reg.has(u) || into.get(b).has(u))), b.code) ; if (s) return { s }; }
        for (let i = 0; i < b.code.length; i++) { const c = b.code[i]; if (!c.v) continue; const s = pick(c.v, then[i], b.code.slice(i + 1)); if (s) return { s }; } }
      return { reg, into }; };
    for (;;) {
      let c; while ((c = colour()).s) spill(c.s);
      const ways = b => blocks.filter(q => next(q).includes(b)).length, home = blocks.filter(b => b.end.o === 'done').sort((a, b) => ways(b) - ways(a))[0];
      const { reg, into } = c, put = spares(), N = n => typeof n === 'object' ? put.get(n) : n, out = [], where = [], placed = new Set(), name = b => 'k' + b.n, R = u => 'r' + (isReg(u) ? reg.get(u) : 0), say = (s, part, b) => { out.push(s + '\t; ' + part); where.push(b); };
      const moves = (args, params) => { const todo = args.map((a, i) => [isReg(a) ? reg.get(a) : null, reg.get(params[i]), a]).filter(([a, p]) => a !== p), res = []; let regs = todo.filter(m => m[0] !== null);
        while (regs.length) { const i = regs.findIndex(m => !regs.some(n => n !== m && n[0] === m[1])); if (i >= 0) { const [a, p] = regs.splice(i, 1)[0]; res.push(`addi r${p} r${a} 0`); } else { const [a, p] = regs.shift(); ['', '', ''].forEach((_, j) => res.push(j === 1 ? `xor r${a} r${a} r${p}` : `xor r${p} r${p} r${a}`)); regs.forEach(m => { m[0] = m[0] === p ? a : m[0] === a ? p : m[0]; }); regs = regs.filter(m => m[0] !== m[1]); } }
        todo.filter(m => m[0] === null).forEach(([, p, n]) => res.push(`${small(n, 9) ? 'li' : 'la'} r${p} ${small(n, 9) ? signed(n) : n}`)); return res; };
      const through = b => { while (b.end.o === 'jump' && !b.code.length && !moves(b.end.args, b.end.to.params).length) b = b.end.to; return b; };
      const queue = [start]; while (queue.length) { let b = queue.shift(); if (placed.has(b)) continue;
        for (;;) { placed.add(b); out.push(name(b) + ':'); where.push(b); const P = b.code.length ? b.code[b.code.length - 1].part : b.part;
          if (b === start) { if (reg.get(b.params[0]) !== 1) say(`addi ${R(b.params[0])} r1 0`, 'entry', b); say(`csr ${R(b.params[1])} CAUSE`, 'entry', b); }
          for (const i of b.code) say(i.o === 'li' ? `${small(i.n, 9) ? 'li' : 'la'} ${R(i.v)} ${small(i.n, 9) ? signed(i.n) : i.n}` : i.o === 'addi' ? `addi ${R(i.v)} ${R(i.use[0])} ${i.n}` : i.o === 'ld' ? `ld ${R(i.v)} ${R(i.use[0])} ${N(i.n)}` : i.o === 'st' ? `st ${R(i.use[0])} ${R(i.use[1])} ${N(i.n)}` : `${i.o} ${R(i.v)} ${R(i.use[0])} ${R(i.use[1])}`, i.part, b);
          const e = b.end; if (e.o === 'done') { if (reg.get(e.p) !== 1) say(`addi r1 ${R(e.p)} 0`, P, b); if (b === home) LEAVE.forEach(l => { out.push(l); where.push(b); }); else say('jal r0 resume', P, b); break; }
          if (e.o === 'jump') { moves(e.args, e.to.params).forEach(s => say(s, P, b)); const t = through(e.to); if (placed.has(t)) { say(`jal r0 ${name(t)}`, P, b); break; } b = t; continue; }
          const z = through(e.zero), o = through(e.other); if (placed.has(z)) { say(`bz ${R(e.w)} ${name(z)}`, P, b); if (placed.has(o)) { say(`jal r0 ${name(o)}`, P, b); break; } b = o; } else if (placed.has(o) || z.end.o === 'jump' && !loops.get(o)) { say(`bnz ${R(e.w)} ${name(o)}`, P, b); queue.unshift(o); b = z; } else { say(`bz ${R(e.w)} ${name(z)}`, P, b); queue.unshift(z); b = o; } } }
      // A jump further than 255 words borrows register 7, so nothing may be kept there across one.
      const far = assemble(out), byName = new Map(blocks.map(b => [name(b), b])); let clash = false;
      far.text.forEach(t => { const m = /^(?:jal|bz|bnz) (r\d) (k\d+)$/.exec(t.src); if (!m || t.n === 1) return; const to = byName.get(m[2]); [...into.get(to), ...to.params].forEach(v => { if (reg.get(v) === 7) { never7.add(v); clash = true; } }); });
      if (!clash) return { lines: out, blocks: placed.size, slots: new Set(put.values()).size };
    }
  };

  // ---- the two ends. A program's registers are saved in its row, and put back afterwards.
  const each = f => [2, 3, 4, 5, 6, 7].map(f), ENTER = ['csw r1 r1 SCRATCH', ...each(i => `st r${i} r1 ${i}`), 'csr r2 SCRATCH', 'st r2 r1 1', 'csr r2 EPC', 'st r2 r1 0'].map(s => s + '\t; save');
  const LEAVE = ['resume:', 'ld r2 r1 0', 'csw r0 r2 EPC', 'ld r2 r1 8', 'csw r0 r2 BASE', 'ld r2 r1 9', 'csw r0 r2 LIMIT', 'la r2 QUANTUM', 'csw r0 r2 TIMER', 'csw r0 r1 SCRATCH', ...each(i => `ld r${i} r1 ${i}`), 'ld r1 r1 1', 'rti'].map(s => s + '\t; restore');
  // Address 0 is where the machine starts, and address 8 is where it goes when a program stops.
  const sourceOf = (term, assemble) => { const made = finish(build(term), l => { const r = assemble([...HEAD, ...ENTER, ...l, ...TAIL], { QUANTUM }); if (r.labels.get('stuck') !== STUCK || r.labels.get('screen') !== SCREENED) throw Error('the first words have moved'); return r; }); return Object.assign([...HEAD, ...ENTER, ...made.lines, ...TAIL], made); };
  const HEAD = ['jal r0 boot', ...Array(7).fill('word 0'), 'jal r0 trap', 'stuck: word 0', 'screen: word 0', ...Array(SPARES).fill('word 0'), 'boot: la r1 procs', 'jal r0 resume', 'trap:'], TAIL = ['procs:'];
  return { WORD, MEM, CALLS, call, answer, pause, wait, end, arg, get, put, give, then, steps, when, plus, num, kernelOf, kernel, run, sourceOf, build, ROW, SCREEN, DEV, QUANTUM, STUCK, SCREENED };
})();
