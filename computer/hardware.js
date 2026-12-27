// ===================================================================
// HARDWARE. There is no list of gates here, and no drawing of a circuit.
//
//   1. The kit: the free bicartesian closed category on nothing, with a
//      guarded loop. A bit is 1 + 1. AND, OR, XOR and "if" are defined.
//   2. The meanings: to say what every arrow means, say what a choice
//      between two bits means, and what a delay is.
//   3. The processor: a chain of lenses. Its instruction set is a
//      coproduct, and what it does is the one arrow out of it.
//   4. The computer: the processor, given a memory, inside the loop.
// ===================================================================
const HW = (() => {
  const need = (ok, msg) => { if (!ok) throw new TypeError('hardware type error: ' + msg); };

  // =================================================== 1. THE KIT
  // ---- objects: 1, A × B, A + B and B^A (equal types are the same object)
  const tys = new Map(), ONE = { k: 'one', id: 0 }; let tid = 1;
  const mkTy = (k, a, b) => { const key = k + a.id + ',' + b.id; if (!tys.has(key)) tys.set(key, { k, a, b, id: tid++ }); return tys.get(key); };
  const Prod = (a, b) => mkTy('prod', a, b), Fun = (a, b) => mkTy('fun', a, b), Sum = (a, b) => mkTy('sum', a, b);
  const BIT = Sum(ONE, ONE), Maybe = t => Sum(ONE, t);                                  // a bit is one of two things
  const Pow = (t, n) => n === 0 ? t : Prod(Pow(t, n - 1), Pow(t, n - 1));               // t^(2^n)
  const Tuple = (...ts) => ts.reduceRight((r, t) => Prod(t, r)), W = Pow(BIT, 4), REGS = Pow(W, 3);

  // ---- terms: the notation the hardware is written in. Ill-typed hardware cannot be built.
  let uid = 0;
  const parts = new Map(), called = (name, t) => (parts.set(t, name), t); // names for parts of the design, only used to draw it
  const variable = ty => ({ k: 'var', n: uid++, ty });
  const star = { k: 'star', ty: ONE };
  const lam = (ty, f) => { const v = variable(ty), body = f(v); return { k: 'lam', v, body, ty: Fun(ty, body.ty) }; };
  const app = (f, x) => { need(f.ty.k === 'fun' && f.ty.a === x.ty, 'application'); return { k: 'app', f, x, ty: f.ty.b }; };
  const pair = (a, b) => ({ k: 'pair', a, b, ty: Prod(a.ty, b.ty) }), tuple = (...xs) => xs.reduceRight((r, x) => pair(x, r));
  const fst = p => { need(p.ty.k === 'prod', 'fst'); return p.k === 'pair' ? p.a : { k: 'fst', p, ty: p.ty.a }; };
  const snd = p => { need(p.ty.k === 'prod', 'snd'); return p.k === 'pair' ? p.b : { k: 'snd', p, ty: p.ty.b }; };
  const inl = (x, other) => ({ k: 'inl', x, ty: Sum(x.ty, other) }), inr = (x, other) => ({ k: 'inr', x, ty: Sum(other, x.ty) });
  const match = (s, f, g) => { need(s.ty.k === 'sum', 'match'); const u = variable(s.ty.a), v = variable(s.ty.b), l = f(u), r = g(v); need(l.ty === r.ty, 'the two cases differ'); return { k: 'match', s, u, l, v, r, ty: l.ty }; };
  // More can be added to the kit: new objects, and new arrows between them. The operating system does this. Feedback the other way round: go again, or stop.
  const object = name => ({ k: 'base', name, id: tid++ }), arrow = (m, x, from, to) => { need(x.ty === from, m[1] || m[0]); return { k: 'arrow', m, x, ty: to }; };
  const again = (x, f) => { const v = variable(x.ty), body = f(v); need(body.ty.k === 'sum' && body.ty.a === x.ty, 'again'); return { k: 'again', v, body, x, ty: body.ty.b }; };
  const def = t => ({ k: 'def', t, ty: t.ty });                                          // a closed term, compiled once and shared
  const loop = (start, step) => { const { a, b } = step.ty; need(a.k === 'prod' && b.k === 'prod' && a.a === start.ty && b.a === start.ty, 'loop'); return { k: 'loop', start, step, ty: Fun(a.b, b.b) }; };
  const let_ = (v, f) => v.k === 'var' || v.k === 'star' ? f(v) : app(lam(v.ty, f), v);
  const lets = (vs, f, got = []) => got.length === vs.length ? f(...got) : let_(vs[got.length], x => lets(vs, f, [...got, x]));

  // ---- logic is not in the kit. It is what you get from 1 + 1 by looking at cases.
  const ZERO = def(inl(star, ONE)), UNIT = def(inr(star, ONE)), lit = b => b & 1 ? UNIT : ZERO;
  const once2 = f => def(lam(Prod(BIT, BIT), p => match(fst(p), () => f(0, snd(p)), () => f(1, snd(p)))));
  const NOT = def(lam(BIT, b => match(b, () => lit(1), () => lit(0)))), not = b => app(NOT, b);
  const AND = once2((a, b) => a ? b : lit(0)), OR = once2((a, b) => a ? lit(1) : b), XOR = once2((a, b) => a ? not(b) : b);
  const on = f => (a, b) => app(f, pair(a, b)), and = on(AND), or = on(OR), xor = on(XOR);
  const choosers = new Map(), chooser = t => { if (!choosers.has(t)) choosers.set(t, def(lam(Prod(BIT, Prod(t, t)), p => match(fst(p), () => snd(snd(p)), () => fst(snd(p)))))); return choosers.get(t); };
  const iff = (c, t, e) => { need(c.ty === BIT && t.ty === e.ty, 'if'); return app(chooser(t.ty), pair(c, pair(t, e))); };
  // Folding with an associative operation: the brackets can go anywhere, so put them in a balanced tree. n steps in a row become log n.
  const tree = (f, xs) => xs.length === 1 ? xs[0] : tree(f, [...Array(xs.length + 1 >> 1)].map((_, i) => 2 * i + 1 < xs.length ? f(xs[2 * i], xs[2 * i + 1]) : xs[2 * i]));
  const all = xs => tree(and, xs), any = xs => tree(or, xs);

  // ---- terms -> arrows. No variables are left: a name becomes a path of projections.
  const COMP = (g, f) => ['comp', g, f], partOf = new WeakMap(), wordly = new WeakMap(), EMPTY = {}, ID = ['id'], L = ['exl'], R = ['exr'], BANG = ['bang'], AP = ['apply'];
  const holdsWords = ty => ty === W || (ty.k === 'prod' || ty.k === 'sum') && (ty.has ?? (ty.has = holdsWords(ty.a) || holdsWords(ty.b)));   // an engine may want to know where the words are
  const compile = (t, ctx = null) => { // memoised per context, so shared terms give shared arrows
    const memo = ctx || EMPTY, seen = memo.seen || (memo.seen = new Map());
    if (!seen.has(t)) { const m = compile1(t, ctx); seen.set(t, m); if (t.k !== 'var' && holdsWords(t.ty)) wordly.set(m, t.ty); if (parts.has(t)) partOf.set(m, parts.get(t)); } return seen.get(t);
  };
  const compile1 = (t, ctx) => {
    const r = u => compile(u, ctx), under = (v, u) => compile(u, { n: v.n, up: ctx });
    switch (t.k) {
      case 'var': { let m = R, c = ctx; while (c.n !== t.n) { m = COMP(m, L); c = c.up; } return m; }
      case 'star': return BANG;
      case 'def': return COMP(compile(t.t), BANG);
      case 'lam': return ['curry', under(t.v, t.body)];
      case 'app': return COMP(AP, ['fork', r(t.f), r(t.x)]);
      case 'pair': return ['fork', r(t.a), r(t.b)];
      case 'fst': return COMP(L, r(t.p));
      case 'snd': return COMP(R, r(t.p));
      case 'inl': return COMP(['inl'], r(t.x));
      case 'inr': return COMP(['inr'], r(t.x));
      case 'match': return COMP(['cases', under(t.u, t.l), under(t.v, t.r)], ['fork', ID, r(t.s)]);
      case 'arrow': return COMP(t.m, r(t.x));
      case 'again': return COMP(['again', under(t.v, t.body)], ['fork', ID, r(t.x)]);
      case 'loop': return ['loop', COMP(compile(t.start), BANG), r(t.step)];
    }
  };
  const count = m => { const seen = new Set(), n = {}, go = m => { if (seen.has(m)) return; seen.add(m); n[m[0]] = (n[m[0]] || 0) + 1; for (const x of m) if (Array.isArray(x)) go(x); }; go(m); return n; };
  const size = m => Object.values(count(m)).reduce((a, b) => a + b, 0);

  // =============================================== 2. THE MEANINGS
  // The functor out of the free category. Nothing here depends on the hardware: it only says that each part of the kit
  // goes to the same part of the target.
  const functor = (K, m, memo = new Map()) => {
    if (!memo.has(m)) { const F = x => Array.isArray(x) ? functor(K, x, memo) : x, f = K[m[0]](...m.slice(1).map(F)); memo.set(m, K.within && partOf.has(m) ? K.within(partOf.get(m), f) : K.word && wordly.has(m) ? x => K.word(f(x), wordly.get(m)) : f); } return memo.get(m);
  };
  // A target is made from bits that have 0, 1, a choice, and a delay. Everything else is built from those, once, here:
  // pairs are pairs, B^A is functions, and A + B is a tag with room for either side. "undefined" is the side that was
  // never put in: the tag says nobody will look at it, so a choice may ignore it.
  const U = Object.freeze({ unit: true });
  class Either { constructor(t, l, r) { this.t = t; this.l = l; this.r = r; } }
  const either = v => v instanceof Either ? v : new Either(v, U, U), sum = (t, l, r) => (l === U || l === undefined) && (r === U || r === undefined) ? t : new Either(t, l, r);
  const shape = (v, f) => v === U ? U : Array.isArray(v) ? v.map(x => shape(x, f)) : f(v);
  const Meaning = B => {
    const mux = (c, a, b) => {
      if (c === 0) return b; if (c === 1 || a === b) return a;
      if (a === undefined || a === U) return b === undefined ? a : b; if (b === undefined || b === U) return a;
      if (typeof a === 'function') return x => mux(c, a(x), b(x));
      if (Array.isArray(a)) return [mux(c, a[0], b[0]), mux(c, a[1], b[1])];
      if (a instanceof Either || b instanceof Either) { a = either(a); b = either(b); return sum(mux(c, a.t, b.t), mux(c, a.l, b.l), mux(c, a.r, b.r)); }
      return B.choose(c, a, b);
    };
    const once = f => { let a = once, r; return x => x === a ? r : (r = f(x), a = x, r); };   // a pure map: same wires in, same wires out
    return {
      mux, id: () => x => x, comp: (g, f) => once(x => g(f(x))), bang: () => () => U,
      fork: (f, g) => once(x => [f(x), g(x)]), exl: () => p => p[0], exr: () => p => p[1],
      curry: f => a => b => f([a, b]), apply: () => p => p[0](p[1]),
      inl: () => x => sum(0, x, undefined), inr: () => x => sum(1, undefined, x),
      cases: (f, g) => once(([c, v]) => { const s = either(v), l = () => f([c, s.l]), r = () => g([c, s.r]); return s.t === 0 ? l() : s.t === 1 ? r() : mux(s.t, r(), l()); }),
      // Feedback, with a delay in it: the state now is what the step gave one tick ago.
      loop: (start, step) => c => once(x => { const set = [], s = shape(start(c), b => { const d = B.delay(b); set.push(d.set); return d.now; }), [s1, y] = step(c)([s, x]); let i = 0; shape(s1, b => set[i++](b)); return y; }),
    };
  };

  // ---- meaning 1: plain bits. Every choice is already decided, so nothing is left to do but look.
  const Soft = Meaning({ choose: (c, a, b) => c ? a : b, delay: () => { throw Error('one tick has no before'); } });

  // ---- meaning 2: bits that change over time. A delay moves a sequence along by one.
  class Flow { constructor(at) { const seen = []; this.at = t => { for (let i = seen.length; i <= t; i++) seen.push(at(i)); return seen[t]; }; } }
  const now = (b, t) => typeof b === 'number' ? b : b.at(t);
  const Time = Meaning({ choose: (c, a, b) => new Flow(t => now(c, t) ? now(a, t) : now(b, t)), delay: b => { let next; return { now: new Flow(t => t ? now(next, t - 1) : b), set: v => { next = v; } }; } });

  // ---- meaning 3: wires. A choice is a multiplexer, and a delay is a register. Wires 0 and 1 are the constants.
  const Gates = () => {
    const gates = [], seen = new Map(), of = new Map(), part = new Map(), regs = [], opposite = new Map([[0, 1], [1, 0]]); let n = 2, here = 'other';
    const wire = () => n++;
    const gate = (k, ...i) => {
      const key = k + i; if (seen.has(key)) return seen.get(key);                        // copying is natural: build once, copy the output
      const w = wire(), g = [k, i, w]; gates.push(g); of.set(w, g); part.set(w, here); seen.set(key, w); return w;
    };
    // Some choices have names. These are the laws of 1 + 1, used left to right.
    const AND = (a, b) => { if (a > b) [a, b] = [b, a]; return a === 0 ? 0 : a === 1 || a === b ? b : gate('AND', a, b); };
    const OR = (a, b) => { if (a > b) [a, b] = [b, a]; return a === 0 || a === b ? b : a === 1 ? 1 : gate('OR', a, b); };
    const NOT = a => { if (!opposite.has(a)) { const b = gate('XOR', 1, a); opposite.set(a, b); opposite.set(b, a); } return opposite.get(a); };
    const XOR = (a, b) => { if (a > b) [a, b] = [b, a]; return a === 0 ? b : a === b ? 0 : a === 1 ? NOT(b) : gate('XOR', a, b); };
    const choose = (c, a, b) => {
      if (a === b) return a; if (a === 1 && b === 0) return c; if (a === 0 && b === 1) return NOT(c);
      if (b === 0 || b === c) return AND(c, a); if (a === 1 || a === c) return OR(c, b);
      if (opposite.get(b) === a) return XOR(c, b);
      const f = of.get(a), g = of.get(b);                                                // choosing twice for one thing is choosing once
      if (f && f[0] === 'MUX' && f[1][2] === b) return choose(AND(c, f[1][0]), f[1][1], b);
      if (g && g[0] === 'MUX' && g[1][2] === a) return choose(AND(NOT(c), g[1][0]), g[1][1], a);
      return gate('MUX', c, a, b);
    };
    const within = (name, f) => name[0] === '.' ? f : x => { const was = here; here = name; const r = f(x); here = was; return r; };
    const delay = b => { const q = wire(), r = { q, d: q, start: b }; regs.push(r); return { now: q, set: w => { r.d = w; } }; };
    return { ...Meaning({ choose, delay }), gates, wire, regs, part, within, simplify: { AND, OR, XOR, MUX: choose } };
  };
  const wiresOf = (t, v) => t === ONE ? [] : t === BIT ? [v === undefined || v === U ? 0 : v] : t.k === 'prod' ? [...wiresOf(t.a, v && v[0]), ...wiresOf(t.b, v && v[1])]
    : (v => [v.t, ...wiresOf(t.a, v.l), ...wiresOf(t.b, v.r)])(v === undefined ? new Either(0) : either(v));
  const flat = b => b === U ? [] : Array.isArray(b) ? b.flatMap(flat) : b instanceof Either ? [b.t, ...flat(b.l), ...flat(b.r)] : [b];
  const bundle = (t, f) => t === ONE ? U : t === BIT ? f() : t.k === 'prod' ? [bundle(t.a, f), bundle(t.b, f)] : new Either(f(), bundle(t.a, f), bundle(t.b, f));
  const alive = (gates, outs) => { const live = new Set(outs), kept = []; for (const g of gates.slice().reverse()) if (live.has(g[2])) { kept.push(g); g[1].forEach(w => live.add(w)); } return kept.reverse(); };
  // an arrow A -> B becomes a circuit
  const synth = (term, change = K => K) => {        // change: try a different choice of parts
    const m = compile(term), K = change(Gates()), ins = bundle(term.ty.a, K.wire), outs = wiresOf(term.ty.b, functor(K, m)(U)(ins));
    return { ins: flat(ins), outs, gates: alive(K.gates, outs), regs: K.regs, combinators: size(m), morphism: m, part: K.part };
  };

  // ---------------------------------------------------- words and arithmetic
  // W is a power of BIT, so its elements are functions "index -> bit"
  const bits = w => w.ty === BIT ? [w] : [...bits(fst(w)), ...bits(snd(w))];
  const mk = bs => bs.length === 1 ? bs[0] : pair(mk(bs.slice(0, bs.length / 2)), mk(bs.slice(bs.length / 2)));
  const word = n => mk([...Array(16)].map((_, i) => lit(n >> i))), sext = bs => mk([...Array(16)].map((_, i) => bs[Math.min(i, bs.length - 1)]));
  const zip = (f, a, b) => mk(bits(a).map((x, i) => f(x, bits(b)[i]))), each = (f, a) => mk(bits(a).map(f));
  const zipPairs = (a, b) => a.ty === BIT ? pair(a, b) : pair(zipPairs(fst(a), fst(b)), zipPairs(snd(a), snd(b)));

  // the obvious adder: a higher-order arrow that doubles a carry chain. Each carry waits for the one before it.
  const cascade = (x, y) => def(lam(Fun(Prod(BIT, x), Prod(BIT, y)), f => lam(Prod(BIT, Prod(x, x)), p =>
    let_(app(f, pair(fst(p), fst(snd(p)))), lo =>
    let_(app(f, pair(fst(lo), snd(snd(p)))), hi =>
    pair(fst(hi), pair(snd(lo), snd(hi))))))));
  const B2 = Prod(BIT, BIT);
  const fullAdder = lam(Prod(BIT, B2), p => let_(xor(fst(snd(p)), snd(snd(p))), h =>
    pair(or(and(fst(snd(p)), snd(snd(p))), and(h, fst(p))), xor(h, fst(p)))));
  const adders = [fullAdder];                                         // 1, 2, 4, 8 and 16 bits
  for (let n = 0; n < 4; n++) adders.push(app(cascade(Pow(B2, n), Pow(BIT, n)), adders[n]));
  const ripple = def(adders[4]);

  // the fast adder. A pair of bits (a, b) is an arrow on the carry, 1 + 1 -> 1 + 1: a carry goes in, and a carry comes out.
  // An arrow out of 1 + 1 is a pair of values (the carry if 0 comes in, the carry if 1 comes in), so it can be written down before the carry is known.
  // Arrows compose, and composing is associative. So combine neighbours, then neighbours of neighbours: 16 steps become 4.
  const MAP = Prod(BIT, BIT), carries = (a, b) => pair(and(a, b), or(a, b)), at = (m, c) => iff(c, snd(m), fst(m)), after = def(lam(Prod(MAP, MAP), p => pair(at(fst(p), fst(snd(p))), at(fst(p), snd(snd(p))))));
  // Sixteen of these at once are two words: what each gives for 0, and what each gives for 1.   (A × B)^16 = A^16 × B^16
  const scan = (none, some, k, gap = 1) => { const beside = w => mk(bits(w).map((x, i) => i < gap ? x : iff(bits(w)[i - gap], bits(some)[i], bits(none)[i]))); return gap > 8 ? k(none, some) : lets([beside(none), beside(some)], (n, s) => scan(n, s, k, gap * 2)); };
  const adder = def(lam(Prod(BIT, Prod(W, W)), p => { const a = fst(snd(p)), b = snd(snd(p)); return lets([zip(xor, a, b), zip(and, a, b), zip(or, a, b)], (h, n, s) => scan(n, s, (n, s) =>
    let_(zip((x, y) => iff(fst(p), x, y), s, n), c => pair(bits(c)[15], zip(xor, h, mk([fst(p), ...bits(c).slice(0, 15)])))))); }));
  const addc = (a, b, c) => app(adder, pair(c, pair(a, b)));      // (carry, sum)
  const add = (a, b) => snd(addc(a, b, lit(0)));
  const below = (a, b) => not(fst(addc(a, each(not, b), lit(1))));    // a < b
  // the multiplier. Finishing a carry is slow, so don't: let a pair of words (s, c) stand for s + c. Two pairs can be added three gates deep, whatever the
  // length of the word, because a + b + c = (a xor b xor c) + 2 × (at least two of them). The arrow W × W -> W that finishes the sum is needed once, at the end.
  const twice = w => mk([lit(0), ...bits(w).slice(0, 15)]), PAIR = Prod(W, W), pick = (c, a, b) => mk(bits(c).map((x, i) => iff(x, bits(a)[i], bits(b)[i])));   // pick: a choice in each column
  const merge = def(called('.merge', lam(Prod(PAIR, PAIR), p => { const [a, b, c, d] = [fst(fst(p)), snd(fst(p)), fst(snd(p)), snd(snd(p))];
    return lets([zip(xor, a, b), zip(xor, c, d)], (h, g) => lets([zip(xor, h, g), pick(h, c, a)], (t, one) => let_(twice(one), k => let_(pick(t, k, d), two => pair(zip(xor, t, k), twice(two)))))); })));
  const product = def(called('multiplier', lam(Prod(W, W), p => { // a, shifted, for every bit of b: sixteen words, folded in a tree
    const as = bits(fst(p)), bs = bits(snd(p)), rows = bs.map((b, i) => mk([...Array(16)].map((_, j) => j < i ? lit(0) : and(as[j - i], b))));
    return tree((x, y) => app(merge, pair(x, y)), [...Array(8)].map((_, i) => pair(rows[2 * i], rows[2 * i + 1]))); })));
  const mul = lam(Prod(W, W), p => let_(app(product, p), x => add(fst(x), snd(x))));
  const shr = (a, b) => [0, 1, 2, 3].reduce((k, i) => v => k(let_(iff(bits(b)[i],
    mk([...Array(16)].map((_, j) => j + (1 << i) < 16 ? bits(v)[j + (1 << i)] : lit(0))), v), x => x)), v => v)(a);
  const isZero = w => not(any(bits(w)));
  // A^(2^n) is "n bits -> A". Reading is evaluation.
  const select = (idx, t) => idx.length === 0 ? t : iff(idx[idx.length - 1], select(idx.slice(0, -1), snd(t)), select(idx.slice(0, -1), fst(t)));

  // ============================================== 3. THE PROCESSOR
  // ---- lenses. A lens (S, T) <=> (A, B) asks a question A about S, and turns an answer B into a T.
  //        get : S -> A          put : S × B -> T
  // They compose: what one asks, the next one looks at; what the next one answers, the first one hears.
  const lens = (name, S, B, get, put) => { const g = lam(S, s => called(name, get(s))), p = lam(Prod(S, B), x => called(name, put(fst(x), snd(x)))); return { S, T: p.ty.b, A: g.ty.b, B, get: def(g), put: def(p) }; };
  const then = (l, m) => { need(l.A === m.S && l.B === m.T, 'these lenses do not meet'); return { S: l.S, T: l.T, A: m.A, B: m.B,
    get: def(lam(l.S, s => app(m.get, app(l.get, s)))),
    put: def(lam(Prod(l.S, m.B), x => app(l.put, pair(fst(x), app(m.put, pair(app(l.get, fst(x)), snd(x))))))) }; };
  const chain = (...ls) => ls.reduce(then);
  // Kinds: a coproduct, written as a list of cases. "by" says which bits of the state tell the cases apart, so 2^n cases need n bits.
  // A case may itself be split into kinds.
  const kinds = (by, arms) => ({ by, arms }), half = (k, i) => k.by.length === 1 ? k.arms[i] : kinds(k.by.slice(1), k.arms.slice(i * k.arms.length / 2, (i + 1) * k.arms.length / 2));
  const leaves = k => k.arms ? k.arms.flatMap(leaves) : [k], kindTy = k => k.arms ? Sum(kindTy(half(k, 0)), kindTy(half(k, 1))) : k.S;
  // Out of a coproduct: one arrow for each case gives exactly one arrow from the whole.
  const cases = (k, s, f) => k.arms ? match(s, x => cases(half(k, 0), x, f), y => cases(half(k, 1), y, f)) : f(k, s);
  // The same for lenses that ask the same sort of question: whichever case it is, that lens does the work.
  const copair = (name, k) => { const ls = leaves(k), { A, B, T } = ls[0]; ls.forEach(l => need(l.A === A && l.B === B && l.T === T, 'the cases must fit the same place'));
    return lens(name, kindTy(k), B, s => cases(k, s, (l, x) => app(l.get, x)), (s, b) => cases(k, s, (l, x) => app(l.put, pair(x, b)))); };
  // Into a coproduct: 2^n × A is the same object as A + … + A, so sorting by n bits is only a change of name. It costs no gates at all.
  const sorted = (k, bit, x) => k.arms ? match(bit(k.by[0]), () => inl(sorted(half(k, 0), bit, x), kindTy(half(k, 1))), () => inr(sorted(half(k, 1), bit, x), kindTy(half(k, 0)))) : x;

  // ---- the state: a product, addressed by name
  const FIELDS = [['phase', BIT], ['user', BIT], ['pc', W], ['ir', W], ['regs', REGS], ['epc', W],
    ['cause', W], ['base', W], ['limit', W], ['timer', W], ['scratch', W]];
  const STATE = Tuple(...FIELDS.map(f => f[1]));
  const fields = s => { const o = {}; FIELDS.forEach(([n], i) => { o[n] = i === FIELDS.length - 1 ? s : fst(s); s = i === FIELDS.length - 1 ? s : snd(s); }); return o; };
  const record = o => tuple(...FIELDS.map(([n]) => o[n]));
  const CSRS = ['epc', 'cause', 'base', 'limit', 'timer', 'scratch'], VECTOR = 8;

  // ---- what the parts say to each other
  const IDX = Tuple(BIT, BIT, BIT), index = bs => tuple(...bs), unindex = i => [fst(i), fst(snd(i)), snd(snd(i))];
  const DEED = Maybe(W), read = inl(star, W), write = d => inr(d, ONE);                  // what to do at an address: read it, or write this
  const REQUEST = Maybe(Prod(W, DEED)), REPLY = Maybe(W);                                // nothing, or an address and a deed; refused, or a word
  const some = x => inr(x, ONE), none = t => inl(star, t), option = (m, no, yes) => match(m, no, yes);
  const RULES = Tuple(BIT, W, W);                                                        // user mode? where memory starts, where it ends
  const SUM = Tuple(W, W, BIT, Maybe(DEED));                                             // add (or subtract) these, and maybe use the memory there
  const HEARD = Prod(Prod(BIT, W), REPLY);                                               // (carry, sum), and what memory said
  // A tick ends in one of three ways, so its result is a coproduct: an instruction arrived, one was finished, or it has to stop.
  const DONE = Tuple(W, Maybe(Prod(IDX, W)), Maybe(Prod(IDX, W)), BIT), STOP = Prod(W, W), RESULT = Sum(W, Sum(DONE, STOP));
  const arrived = w => inl(w, Sum(DONE, STOP)), done = d => inr(inl(d, STOP), W), stop = (cause, at) => inr(inr(pair(cause, at), DONE), W);

  // ---- part 1: the store. It shows the state, and turns the result of a tick into the next state.
  const keepOr = (old, change) => option(change, () => old, w => w);
  const update = (idx, t, v, en) => idx.length === 0 ? iff(en, v, t) : (i =>
    pair(update(idx.slice(0, -1), fst(t), v, and(en, not(i))), update(idx.slice(0, -1), snd(t), v, and(en, i))))(idx[idx.length - 1]);
  const store = lens('store', STATE, RESULT, s => s, (s, result) => { const f = fields(s);
    return match(result, w => record({ ...f, phase: lit(1), ir: w }), x => match(x,
      d => { const [pc, reg, sys, enter] = [fst(d), fst(snd(d)), fst(snd(snd(d))), snd(snd(snd(d)))], csrs = {};
        CSRS.forEach((n, i) => csrs[n] = option(sys, () => f[n], c => iff(all(unindex(fst(c)).map((b, j) => i >> j & 1 ? b : not(b))), snd(c), f[n])));
        return record({ ...f, ...csrs, phase: lit(0), user: or(f.user, enter), pc,
          regs: option(reg, () => f.regs, r => update(unindex(fst(r)), f.regs, snd(r), any(unindex(fst(r))))),       // register 0 never changes
          timer: iff(f.user, add(f.timer, word(0xffff)), csrs.timer) }); },
      t => record({ ...f, phase: lit(0), user: lit(0), pc: word(VECTOR), cause: fst(t), epc: snd(t) }))); });

  // ---- part 3: the instructions. Each one is a small lens: what it asks the adder and memory for, and what it does with the answer.
  const VIEW = Tuple(STATE, W, W, W), TODO = Prod(IDX, Prod(Tuple(IDX, IDX, IDX), VIEW)); // the last three bits, the three register numbers, and what they hold
  const look = x => { const [fn, [d, a, b]] = [unindex(fst(x)), (r => [unindex(fst(r)), unindex(fst(snd(r))), unindex(snd(snd(r)))])(fst(snd(x)))], v = snd(snd(x)), s = fst(v);
    return { ...fields(s), fn, d, A: fst(snd(v)), B: fst(snd(snd(v))), D: snd(snd(snd(v))), imm6: sext([...fn, ...b]), imm9: sext([...fn, ...b, ...a]), low8: [...fn, ...b, a[0], a[1]] }; };
  const nothing = { memory: none(DEED) }, inc = v => called('next address', add(v.pc, word(1))), target = v => called('next address', add(inc(v), v.imm9));
  const ends = o => done(tuple(o.pc, o.reg || none(Prod(IDX, W)), o.sys || none(Prod(IDX, W)), o.enter || lit(0)));
  const sets = (v, w, more = {}) => ends({ pc: inc(v), reg: some(pair(index(v.d), w)), ...more });
  const instruction = (name, asks, does) => ({ ...lens(name, TODO, HEARD,
    x => { const v = look(x), q = { x: v.A, y: v.imm6, minus: lit(0), ...nothing, ...asks(v) }; return pair(tuple(v.user, v.base, v.limit), tuple(q.x, q.y, q.minus, q.memory)); },   // the adder is always on
    (x, h) => { const v = look(x); return does(v, { carry: fst(fst(h)), sum: snd(fst(h)), reply: snd(h) }); }), name });
  const jumpIf = (v, c) => ends({ pc: iff(c, target(v), inc(v)) }), kernelOnly = (v, r) => match(v.user, () => r, () => stop(word(1), v.pc));
  const empty = v => called('next address', isZero(v.D)), regs2 = v => ({ y: v.B }), system = v => called('system registers', select(v.fn, mk([...CSRS.map(n => v[n]), word(0), word(0)]))), plain = () => ({});
  const refusedIs = (v, h, f) => option(h.reply, () => stop(word(2), v.pc), f);

  const illegal = instruction('illegal', plain, v => stop(word(1), v.pc));

  // The instruction set. The top four bits of an instruction say which of 16 kinds it is, and the first kind splits again on the last three.
  const instructions = times => kinds([15, 14, 13, 12], [
    kinds([2, 1, 0], [
      instruction('add', regs2, (v, h) => sets(v, h.sum)),
      instruction('sub', v => ({ y: v.B, minus: lit(1) }), (v, h) => sets(v, h.sum)),
      instruction('and', regs2, v => sets(v, zip(and, v.A, v.B))),
      instruction('or', regs2, v => sets(v, zip(or, v.A, v.B))),
      instruction('xor', regs2, v => sets(v, zip(xor, v.A, v.B))),
      instruction('ltu', v => ({ y: v.B, minus: lit(1) }), (v, h) => sets(v, mk([not(h.carry), ...Array(15).fill(lit(0))]))),
      instruction('mul', regs2, v => sets(v, times(v.A, v.B))),
      instruction('shr', regs2, v => sets(v, shr(v.A, v.B)))]),
    instruction('addi', plain, (v, h) => sets(v, h.sum)),
    instruction('li', plain, v => sets(v, v.imm9)),
    instruction('hi', plain, v => sets(v, mk([...bits(v.D).slice(0, 8), ...v.low8]))),
    instruction('ld', () => ({ memory: some(read) }), (v, h) => refusedIs(v, h, w => sets(v, w))),
    instruction('st', v => ({ memory: some(write(v.D)) }), (v, h) => refusedIs(v, h, () => ends({ pc: inc(v) }))),
    instruction('bz', plain, v => jumpIf(v, empty(v))),
    instruction('bnz', plain, v => jumpIf(v, not(empty(v)))),
    instruction('jal', plain, v => sets(v, inc(v), { pc: target(v) })),
    instruction('jalr', plain, (v, h) => sets(v, inc(v), { pc: h.sum })),
    instruction('sys', plain, v => stop(mk([...bits(v.imm9).slice(0, 4), lit(1), ...Array(11).fill(lit(0))]), inc(v))),
    instruction('csr', plain, v => kernelOnly(v, sets(v, system(v)))),
    instruction('csw', plain, v => kernelOnly(v, sets(v, system(v), { sys: some(pair(index(v.fn), v.A)) }))),
    instruction('rti', plain, v => kernelOnly(v, ends({ pc: v.epc, enter: lit(1) }))),
    illegal, illegal]);
  const fetch = instruction('fetch', v => ({ x: v.pc, y: word(0), memory: match(v.user, () => some(read), () => iff(isZero(v.timer), none(DEED), some(read))) }),
    (v, h) => match(and(v.user, isZero(v.timer)), () => option(h.reply, () => stop(word(3), v.pc), arrived), () => stop(word(0), v.pc)));

  // A tick either fetches an instruction or does one, so fetching is one more case.
  const jobs = is => kinds(['phase'], [fetch, is]);

  // ---- part 2: sorting. Read the registers the instruction names, and say which kind of job this is.
  const sorting = k => lens('sorting', STATE, RESULT, s => { const f = fields(s), ir = bits(f.ir), at = i => ir.slice(i, i + 3), reg = i => called('registers', select(at(i), f.regs));
    return lets([reg(6), reg(3), reg(9)], (A, B, D) => sorted(k, b => b === 'phase' ? f.phase : ir[b], pair(index(at(0)), pair(tuple(index(at(9)), index(at(6)), index(at(3))), tuple(s, A, B, D))))); }, (s, result) => result);

  // ---- part 4: the adder. On the way out it turns a sum into an address. On the way back it passes the sum along with the reply.
  const summing = lens('adder', Prod(RULES, SUM), REPLY,
    q => { const [x, y, minus, memory] = [fst(snd(q)), fst(snd(snd(q))), fst(snd(snd(snd(q)))), snd(snd(snd(snd(q))))]; return pair(fst(q), option(memory, () => none(Prod(W, DEED)), deed => some(pair(snd(addc(x, each(b => xor(b, minus), y), minus)), deed)))); },
    (q, reply) => { const [x, y, minus] = [fst(snd(q)), fst(snd(snd(q))), fst(snd(snd(snd(q))))]; return pair(addc(x, each(b => xor(b, minus), y), minus), reply); });

  // ---- part 5: the guard. A program's addresses are moved to where its memory really is, or refused.
  const guard = lens('guard', Prod(RULES, REQUEST), W,
    q => { const [user, base, limit] = [fst(fst(q)), fst(snd(fst(q))), snd(snd(fst(q)))]; return option(snd(q), () => none(Prod(W, DEED)), r =>
      match(user, () => some(r), () => iff(below(fst(r), limit), some(pair(add(fst(r), base), snd(r))), none(Prod(W, DEED))))); },
    (q, w) => { const [user, limit] = [fst(fst(q)), snd(snd(fst(q)))]; return option(snd(q), () => some(w), r => match(user, () => some(w), () => iff(below(fst(r), limit), some(w), none(W)))); });

  // ---- the processor is those five, one after another:  (STATE, STATE) <=> (REQUEST, W)
  const partsOf = is => [store, sorting(jobs(is)), copair('choosing', jobs(is)), summing, guard], processorOf = is => chain(...partsOf(is));
  const usual = instructions((a, b) => app(def(mul), pair(a, b))), processor = processorOf(usual);

  // =============================================== 4. THE COMPUTER
  // A memory is an arrow from requests to words. Given one, a lens can run by itself: ask, listen, step, and go round again.
  // The question is asked before the answer exists, because "get" is never shown the answer.
  const zero = t => t === BIT ? lit(0) : t.k === 'prod' ? pair(zero(t.a), zero(t.b)) : star;
  const running = l => lam(Fun(l.A, l.B), memory => loop(zero(l.S), lam(Prod(l.S, ONE), x => let_(fst(x), s => let_(app(l.get, s), ask => let_(app(memory, ask), reply => pair(app(l.put, pair(s, reply)), star)))))));
  const computer = running(processor);

  // ---- memory. A machine that answers questions: its states are kept by the loop, and nothing else is needed.
  //        A memory with addresses A + B is a memory for A beside a memory for B:   W^(A + B) = W^A × W^B
  // Sixteen-bit addresses are 1 + 1 + … + 1, so memory is one cell, doubled sixteen times.
  const PLACE = n => n === 0 ? ONE : Prod(BIT, PLACE(n - 1)), QUERY = n => Maybe(Prod(PLACE(n), DEED));   // the first bit says which half: 2 × A = A + A
  const cell = def(loop(zero(W), lam(Prod(W, QUERY(0)), x => pair(option(snd(x), () => fst(x), q => option(snd(q), () => fst(x), w => w)), fst(x)))));
  const besides = new Map(), beside = (n, a, b) => { // a answers when the first bit is 0, and b when it is 1. The other one hears nothing, and keeps still.
    if (!besides.has(n)) { const Q = QUERY(n), M = Fun(Q, W), half = (q, side) => option(q, () => none(Prod(PLACE(n), DEED)), r => { const yes = some(pair(snd(fst(r)), snd(r))), no = none(Prod(PLACE(n), DEED)); return match(fst(fst(r)), () => side ? no : yes, () => side ? yes : no); });
      besides.set(n, def(lam(M, a => lam(M, b => lam(QUERY(n + 1), q => lets([app(a, half(q, 0)), app(b, half(q, 1))], (x, y) => option(q, () => x, r => match(fst(fst(r)), () => x, () => y)))))))); }
    return app(app(besides.get(n), a), b); };
  const rams = [cell], ram = n => rams[n] || (rams[n] = def(beside(n - 1, ram(n - 1), ram(n - 1))));
  const blank = n => def(lam(QUERY(n), () => word(0)));                                  // nothing there
  // The last 256 addresses are not memory. They are the outside world: keys, console and screen. "size" cells are fitted, from address 0.
  const WORLD = Fun(QUERY(8), W), fitted = (world, size, n = 16, at = 0) => n === 8 && at === 0xff00 ? world : at + 2 ** n <= Math.min(size, 0xff00) ? ram(n) : at >= size && at + 2 ** n <= 0xff00 ? blank(n) : beside(n - 1, fitted(world, size, n - 1, at), fitted(world, size, n - 1, at + 2 ** (n - 1)));
  const addressed = m => lam(REQUEST, q => app(m, option(q, () => none(Prod(PLACE(16), DEED)), r => some(pair(tuple(...bits(fst(r)).reverse(), star), snd(r))))));   // a word is an address
  const memory = (world, size = 0xff00) => let_(fitted(world, size), addressed);
  // The whole computer. All it still needs is a world to be in.
  const everything = (size = 0xff00) => lam(WORLD, world => app(computer, memory(world, size)));

  // Building it: the state becomes registers, and the memory becomes a socket, with the request going out and the reply coming in.
  const NS = 258;
  const build = (term, change = K => K, before = f => f) => {
    const m = compile(term), K = change(Gates()), sockets = [], F = before(functor(K, m)(U));
    F(ask => { const out = wiresOf(term.ty.a.a, ask), after = K.gates.length, back = bundle(term.ty.a.b, K.wire); sockets.push({ out, after, back: flat(back) }); return back; })(U);
    need(sockets.length === 1, 'one memory, asked once'); const [{ out, back }] = sockets, outs = [...K.regs.map(r => r.d), ...out];
    return { ins: [...K.regs.map(r => r.q), ...back], outs, gates: alive(K.gates, outs), combinators: size(m), morphism: m, part: K.part };
  };
  // An arrow with loops inside it, as a machine of gates and registers that can be ticked.
  const machine = term => {
    const m = compile(term), K = Gates(), ins = bundle(term.ty.a, K.wire), outs = wiresOf(term.ty.b, functor(K, m)(U)(ins)), nexts = K.regs.map(r => r.d), gates = alive(K.gates, [...outs, ...nexts]), v = new Uint8Array(K.wire()), next = new Uint8Array(nexts.length);
    const code = { AND: 0, OR: 1, XOR: 2, MUX: 3 }, G = Int32Array.from(gates.flatMap(([k, i, o]) => [code[k], i[0], i[1], i[2] || 0, o])), inw = flat(ins);
    v[1] = 1; K.regs.forEach(r => { v[r.q] = r.start; });
    const tick = (x = []) => { inw.forEach((w, i) => { v[w] = x[i] || 0; }); for (let i = 0; i < G.length; i += 5) { const a = v[G[i + 1]], b = v[G[i + 2]]; v[G[i + 4]] = G[i] === 0 ? a & b : G[i] === 1 ? a | b : G[i] === 2 ? a ^ b : a ? b : v[G[i + 3]]; } const y = outs.map(w => v[w]); nexts.forEach((w, i) => { next[i] = v[w]; }); K.regs.forEach((r, i) => { v[r.q] = next[i]; }); return y; };
    const get = at => { let n = 0; for (let i = 0; i < 16; i++) n |= v[K.regs[at + i].q] << i; return n; }, set = (at, n) => { for (let i = 0; i < 16; i++) v[K.regs[at + i].q] = n >> i & 1; };
    return { gates, regs: K.regs, tick, get, set, bits: (from, n) => K.regs.slice(from, from + n).map(r => v[r.q]), combinators: size(m) };
  };
  // The whole computer as gates, for a memory small enough to build. "set" puts a disk in, as the starting value of the loops.
  const whole = words => { const c = machine(lam(ONE, x => app(app(everything(words), blank(8)), x))); return { ...c, get: a => c.get(NS + 16 * a), set: (a, n) => c.set(NS + 16 * a, n), state: () => unpack(c.bits(0, NS)) }; };

  // Linear view: every wire is used exactly once, so fan-out must be paid for in COPY nodes.
  const copies = c => { const u = new Map(); for (const w of [...c.gates.flatMap(g => g[1]), ...c.outs]) u.set(w, (u.get(w) || 0) + 1);
    return [...u].reduce((n, [w, k]) => n + (w > 1 ? k - 1 : 0), 0); };
  const depth = c => { const d = new Map(); let top = 0; for (const [, i, o] of c.gates) { const v = 1 + Math.max(...i.map(w => d.get(w) || 0)); d.set(o, v); top = Math.max(top, v); } return top; };

  // Running it. The gates come out in an order that already works: everything the request needs was built before the reply was plugged in.
  const EXPR = { AND: i => `w${i[0]}&w${i[1]}`, OR: i => `w${i[0]}|w${i[1]}`, XOR: i => `w${i[0]}^w${i[1]}`, MUX: i => `w${i[0]}?w${i[1]}:w${i[2]}` };
  const OUT = { some: NS, addr: NS + 1, isWrite: NS + 17, data: NS + 18 };
  const netlistFn = c => {
    const stIn = c.ins.slice(0, NS), memIn = c.ins.slice(NS), reply = Math.min(...memIn), line = g => `const w${g[2]}=${EXPR[g[0]](g[1])};`, num = ws => ws.map((w, i) => `w${w}<<${i}`).join('|'), at = (p, n) => c.outs.slice(p, p + n);
    return new Function('S', 'mem', `const w0=0,w1=1;${stIn.map((w, i) => `const w${w}=S[${i}];`).join('')}
${c.gates.filter(g => g[2] < reply).map(line).join('\n')}
let m=0;if(w${c.outs[OUT.some]}){const addr=${num(at(OUT.addr, 16))};if(w${c.outs[OUT.isWrite]})mem.write(addr,${num(at(OUT.data, 16))});else m=mem.read(addr);}
${memIn.map((w, i) => `const w${w}=m>>${i}&1;`).join('')}
${c.gates.filter(g => g[2] > reply).map(line).join('\n')}
${c.outs.slice(0, NS).map((w, i) => `S[${i}]=w${w};`).join('')}`);
  };
  const OFF = {}; { let p = 0; for (const [n, t] of FIELDS) { OFF[n] = p; p += t === BIT ? 1 : t === W ? 16 : 128; } }
  // Currying the processor. The step S x Instruction -> S is the same thing as Instruction -> (S -> S).
  // So hold the instruction still, push that constant through the circuit, and keep the gates that remain.
  // Each distinct instruction gets its own small circuit the first time it is met.
  const curried = c => {
    const top = Math.max(...c.gates.map(g => g[2]), ...c.ins) + 1, irAt = 18, cache = new Map(), stats = { variants: 0, kept: 0 };
    const specialise = (user, phase, ir) => {
      const at = new Int32Array(top), kept = []; at[1] = 1;
      c.ins.forEach(w => at[w] = w); at[c.ins[0]] = phase; at[c.ins[1]] = user;
      if (phase) for (let i = 0; i < 16; i++) at[c.ins[irAt + i]] = ir >> i & 1;
      for (const [k, i, o] of c.gates) {
        let a = at[i[0]], b = at[i[1]], r = -1, g = null;
        if (k === 'MUX') { const s = a, x = b, y = at[i[2]];
          if (s === 0) r = y; else if (s === 1 || x === y) r = x; else if (x === 1 && y === 0) r = s; else if (y === 0) g = ['AND', [s, x], o]; else if (x === 1) g = ['OR', [s, y], o]; else g = ['MUX', [s, x, y], o];
        } else { if (a > b) { const t = a; a = b; b = t; }
          if (k === 'AND') r = a === 0 ? 0 : a === 1 || a === b ? b : -1; else if (k === 'OR') r = a === 0 || a === b ? b : a === 1 ? 1 : -1; else r = a === 0 ? b : a === b ? 0 : -1;
          if (r < 0) g = [k, [a, b], o]; }
        if (g) { kept.push(g); at[o] = o; } else at[o] = r;
      }
      const outs = c.outs.map(w => at[w]), set = []; // registers whose next value is their present value need no wire at all
      for (let i = 0; i < NS; i++) { const was = at[c.ins[i]]; if (outs[i] !== was || i < 2) set.push([i, outs[i]]); }
      const has = outs[OUT.some], wr = outs[OUT.isWrite], req = has === 0 ? [] : [has, ...outs.slice(OUT.addr, OUT.addr + 16), wr, ...(wr === 0 ? [] : outs.slice(OUT.data))];
      const live = new Set([...req, ...set.map(x => x[1])]), first = new Set(req), keep = [];
      for (const g of kept.reverse()) { if (first.has(g[2])) g[1].forEach(w => first.add(w)); if (live.has(g[2])) { g[1].forEach(w => live.add(w)); keep.push(g); } }
      keep.reverse(); stats.variants++; stats.kept += keep.length; stats.last = keep.map(g => g[2]);
      const line = g => `const w${g[2]}=${EXPR[g[0]](g[1])};`, num = ws => ws.map((w, i) => w === 0 ? '' : w === 1 ? String(1 << i) : `w${w}<<${i}`).filter(Boolean).join('|') || '0';
      const src = ['const w0=0,w1=1;', ...c.ins.slice(0, NS).map((w, i) => w > 1 && (live.has(w) || first.has(w)) ? `const w${w}=S[${i}];` : ''), ...keep.filter(g => first.has(g[2])).map(line), 'let m=0;'];
      if (req.length) { const get = 'm=mem.read(addr);', put = wr === 0 ? '' : `mem.write(addr,${num(outs.slice(OUT.data))});`; src.push(`${has === 1 ? '' : `if(w${has})`}{const addr=${num(outs.slice(OUT.addr, OUT.addr + 16))};${wr === 0 ? get : wr === 1 ? put : `if(w${wr})${put}else ${get}`}}`); }
      src.push(...c.ins.slice(NS).map((w, i) => live.has(w) ? `const w${w}=m>>${i}&1;` : ''), ...keep.filter(g => !first.has(g[2])).map(line), ...set.map(([i, w]) => `S[${i}]=w${w};`), 'return m;');
      return new Function('S', 'mem', src.join('\n'));
    };
    const fetch = [specialise(0, 0, 0), specialise(1, 0, 0)], exec = [Array(65536), Array(65536)];
    const step = (S, mem) => {
      const u = S[1]; if (S[0] === 0) return fetch[u](S, mem);
      let ir = 0; for (let i = 0; i < 16; i++) ir |= S[irAt + i] << i;
      return (exec[u][ir] || (exec[u][ir] = specialise(u, 1, ir)))(S, mem);
    };
    step.stats = stats;
    return step;
  };
  const peek = (S, p) => { let v = 0; for (let i = 0; i < 16; i++) v |= S[p + i] << i; return v; };
  const poke = (S, p, v) => { for (let i = 0; i < 16; i++) S[p + i] = v >> i & 1; };
  const pack = r => { const S = new Uint8Array(NS); S[0] = r.phase; S[1] = r.user; for (const n of ['pc', 'ir', ...CSRS]) poke(S, OFF[n], r[n]); r.regs.forEach((v, i) => poke(S, OFF.regs + 16 * i, v)); return S; };
  const unpack = S => { const r = { phase: S[0], user: S[1], regs: [...Array(8)].map((_, i) => peek(S, OFF.regs + 16 * i)) }; for (const n of ['pc', 'ir', ...CSRS]) r[n] = peek(S, OFF[n]); return r; };
  const reset = () => ({ phase: 0, user: 0, pc: 0, ir: 0, regs: Array(8).fill(0), epc: 0, cause: 0, base: 0, limit: 0, timer: 0, scratch: 0 });

  // ---- the specification: what one clock cycle should do, in ordinary code
  const spec = (r, mem) => {
    const M = 0xffff, trap = (cause, epc) => { r.phase = 0; r.user = 0; r.pc = VECTOR; r.cause = cause; r.epc = epc; };
    if (!r.phase) {
      if (r.user && r.timer === 0) return trap(0, r.pc);
      if (r.user && r.pc >= r.limit) return trap(3, r.pc);
      r.ir = mem.read(r.pc + (r.user ? r.base : 0) & M); r.phase = 1; return;
    }
    const ir = r.ir, o = ir >> 12, d = ir >> 9 & 7, a = r.regs[ir >> 6 & 7], b = r.regs[ir >> 3 & 7], D = r.regs[d], fn = ir & 7;
    const i6 = (ir & 63) << 26 >> 26, i9 = (ir & 511) << 23 >> 23, ea = a + i6 & M, pc1 = r.pc + 1 & M;
    if (o >= 14 || r.user && o >= 11 && o <= 13) return trap(1, r.pc);
    if (o === 10) return trap(16 + (ir & 15), pc1);
    if ((o === 4 || o === 5) && r.user && ea >= r.limit) return trap(2, r.pc);
    let res, npc = pc1; const tgt = pc1 + i9 & M, pa = ea + (r.user ? r.base : 0) & M;
    if (r.user) r.timer = r.timer - 1 & M;
    if (o === 0) res = [a + b, a - b, a & b, a | b, a ^ b, a < b ? 1 : 0, Math.imul(a, b), a >> (b & 15)][fn] & M;
    else if (o === 1) res = ea; else if (o === 2) res = i9 & M; else if (o === 3) res = D & 255 | (ir & 255) << 8;
    else if (o === 4) res = mem.read(pa); else if (o === 5) mem.write(pa, D);
    else if (o === 6) { if (!D) npc = tgt; } else if (o === 7) { if (D) npc = tgt; }
    else if (o === 8) { res = pc1; npc = tgt; } else if (o === 9) { res = pc1; npc = ea; }
    else if (o === 11 || o === 12) { res = fn < 6 ? r[CSRS[fn]] : 0; if (o === 12 && fn < 6) r[CSRS[fn]] = a; }
    else if (o === 13) { npc = r.epc; r.user = 1; }
    if (res !== undefined && d) r.regs[d] = res;
    r.pc = npc; r.phase = 0;
  };

  const verilog = (c, name) => {
    const w = i => i === 0 ? "1'b0" : i === 1 ? "1'b1" : 'w' + i;
    const e = { AND: i => `${w(i[0])} & ${w(i[1])}`, OR: i => `${w(i[0])} | ${w(i[1])}`, XOR: i => `${w(i[0])} ^ ${w(i[1])}`, MUX: i => `${w(i[0])} ? ${w(i[1])} : ${w(i[2])}` };
    return `module ${name}(input [${c.ins.length - 1}:0] i, output [${c.outs.length - 1}:0] o);\n` +
      c.ins.map((x, i) => `  wire ${w(x)} = i[${i}];\n`).join('') + c.gates.map(g => `  wire ${w(g[2])} = ${e[g[0]](g[1])};\n`).join('') +
      c.outs.map((x, i) => `  assign o[${i}] = ${w(x)};\n`).join('') + 'endmodule\n';
  };
  // the notation above, for the other files that are written in it
  const kit = { def, lets, all, any, tree, word, sext, bits, mk, zip, each, addc, add, isZero, select, shr, product, twice, pick, fields, record, update, index, kinds, cases, sorted, half, leaves, zero, some, none, option, read, write, Maybe, Tuple, PAIR, DEED, REQUEST, IDX, STATE, FIELDS, CSRS, VECTOR, NS, alive, EXPR };
  return { kit, terms: { lam, app, pair, fst, snd, inl, inr, match, star, loop, object, arrow, again, called, need, lit, iff, let_, and, or, xor, not, Prod, Sum, Fun, BIT, ONE, W, adders }, lenses: { lens, then, chain, copair, kinds, half, leaves, sorting, jobs, partsOf, instruction, illegal, sets, bits, mk, STATE },
    processorOf, usual, instructions, processor, computer, running, cell, beside, ram, addressed, memory, everything, machine, whole, QUERY, PLACE, WORLD, build, count, mul, adder, product, merge, after, synth, compile, functor, Soft, Time, Flow, Gates, U, either, OUT, copies, depth, netlistFn, curried, pack, unpack, reset, spec, verilog, flat, bundle, wiresOf, STATE, REQUEST, W, BIT, Prod, NS, OFF, CSRS };
})();
