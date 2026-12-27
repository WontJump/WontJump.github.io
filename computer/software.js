// ===================================================================
// SOFTWARE: assembler, kernel, functional language, compiler, runtime
// ===================================================================
const SW = (() => {
  class LangError extends Error {}
  const fail = (msg, pos) => { const e = new LangError(msg); e.pos = pos; throw e; };

  // ---------------------------------------------------------- ASSEMBLER
  // Code fragments with open labels; joining them glues equal labels together.
  const ALU = { add: 0, sub: 1, and: 2, or: 3, xor: 4, ltu: 5, mul: 6, shr: 7 };
  const CSR = { EPC: 0, CAUSE: 1, BASE: 2, LIMIT: 3, TIMER: 4, SCRATCH: 5 };
  const reg = r => { const m = /^r([0-7])$/.exec(r); if (!m) throw Error('bad register ' + r); return +m[1]; };
  function assemble(lines, consts = {}) {
    const items = [];
    for (const raw of lines) {
      let l = raw.split(';')[0].trim(), m;
      while ((m = /^([\w.$']+):\s*/.exec(l))) { items.push({ label: m[1] }); l = l.slice(m[0].length); }
      if (l) { const [o, ...a] = l.split(/\s+/); items.push({ o, a, long: false }); }
    }
    const len = it => it.label ? 0 : it.o === 'la' ? 2 : it.long ? (it.o === 'jal' ? 3 : 4) : 1;
    let at;
    const val = x => { if (x in consts) return consts[x]; if (at.has(x)) return at.get(x); const n = Number(x); if (Number.isNaN(n)) throw Error('unknown symbol ' + x); return n; };
    for (let again = true; again;) { // repeat until every branch reaches its target
      again = false; at = new Map(); let pc = 0;
      for (const it of items) { if (it.label) { if (at.has(it.label)) throw Error('duplicate label ' + it.label); at.set(it.label, pc); } else if (it.o === 'align') { it.pad = pc & 1; pc += it.pad; } else { it.pc = pc; pc += len(it); } }
      for (const it of items) if (!it.long && (it.o === 'jal' || it.o === 'bz' || it.o === 'bnz')) {
        const d = val(it.a[1]) - it.pc - 1; if (d < -256 || d > 255) { it.long = true; again = true; }
      }
    }
    const out = [], text = [];
    const e9 = (op, r, i) => { if (i < -256 || i > 255) throw Error('range ' + i); return op << 12 | r << 9 | i & 511; };
    const e6 = (op, d, a, i) => { if (i < -32 || i > 31) throw Error('range ' + i); return op << 12 | d << 9 | a << 6 | i & 63; };
    const byName = new Map(); for (const [k, v] of at) byName.set(v, [...(byName.get(v) || []), k]);
    for (const it of items) {
      if (it.label) continue;
      const { o, a } = it, start = out.length;
      if (o === 'align') { if (it.pad) out.push(0); continue; }
      if (o in ALU) out.push(reg(a[0]) << 9 | reg(a[1]) << 6 | reg(a[2]) << 3 | ALU[o]);
      else if (o === 'addi') out.push(e6(1, reg(a[0]), reg(a[1]), val(a[2])));
      else if (o === 'li') out.push(e9(2, reg(a[0]), val(a[1])));
      else if (o === 'hi') out.push(3 << 12 | reg(a[0]) << 9 | val(a[1]) & 255);
      else if (o === 'la') { const v = val(a[1]) & 0xffff; out.push(2 << 12 | reg(a[0]) << 9 | v & 255, 3 << 12 | reg(a[0]) << 9 | v >> 8); }
      else if (o === 'ld') out.push(e6(4, reg(a[0]), reg(a[1]), val(a[2])));
      else if (o === 'st') out.push(e6(5, reg(a[0]), reg(a[1]), val(a[2])));
      else if (o === 'jalr') out.push(e6(9, reg(a[0]), reg(a[1]), val(a[2])));
      else if (o === 'bz' || o === 'bnz' || o === 'jal') {
        const t = val(a[1]), op = { bz: 6, bnz: 7, jal: 8 }[o], r = reg(a[0]);
        if (it.long) { if (o !== 'jal') out.push(e9(op ^ 1, r, 3)); // skip over the far jump
          out.push(2 << 12 | 7 << 9 | t & 255, 3 << 12 | 7 << 9 | t >> 8, 9 << 12 | (o === 'jal' ? r : 0) << 9 | 7 << 6); }
        else out.push(e9(op, r, t - it.pc - 1));
      }
      else if (o === 'sys') out.push(10 << 12 | val(a[0]));
      else if (o === 'csr') out.push(11 << 12 | reg(a[0]) << 9 | CSR[a[1]]);
      else if (o === 'csw') out.push(12 << 12 | reg(a[0]) << 9 | reg(a[1]) << 6 | CSR[a[2]]);
      else if (o === 'rti') out.push(13 << 12);
      else if (o === 'word') out.push(val(a[0]) & 0xffff);
      else throw Error('unknown instruction ' + o);
      text.push({ pc: start, label: (byName.get(start) || []).join(' '), src: [o, ...a].join(' '), n: out.length - start });
    }
    return { code: out, labels: at, text };
  }

  // ------------------------------------------------------------- KERNEL
  // The operating system is an arrow, written in system.js. Here it becomes machine code.
  const { DEV, QUANTUM, SCREEN } = OS, KERNEL = OS.sourceOf(OS.kernel, assemble);

  // ------------------------------------------------------------ RUNTIME
  // r1 value, r2 data stack (down), r3 return stack (up), r4 next free cell, r5 end of heap, r6 r7 scratch.
  // Everything on the heap is a pair of words. Odd words are integers, even words are addresses.
  const V = { TOP: 1, GV: 2, GE: 3, HALF: 4, FROM: 5, TO: 6, L: 7, R7: 8, RSP: 9, GCS: 10, TAPE: 11, TRY: 12, PLAY: 13 };
  const RUNTIME = `
    jal r0 start
    word STACK_TOP
    word globals
    word globals_end
    word HALF
    word HEAP_A
    word HEAP_B
    word 0
    word 0
    word 0
    word 0
rt_known: st r7 r3 0             ; call the code at r6, which needs no closure
    addi r3 r3 1
    li r7 120
    add r7 r3 r7
    ltu r7 r7 r2
    bz r7 overflow
    jalr r0 r6 0
rt_call: st r7 r3 0              ; apply the stacked closure to r1
    addi r3 r3 1
rt_tail: li r6 120
    add r6 r3 r6
    ltu r6 r6 r2
    bz r6 overflow
    ltu r6 r4 r5
    bnz r6 call1
    jal r6 gc
call1: ld r6 r2 0
    addi r2 r2 1
    ld r7 r6 1
    st r7 r4 0
    st r1 r4 1
    addi r1 r4 0
    addi r4 r4 2
    ld r6 r6 0
    li r7 1
    shr r6 r6 r7
    jalr r0 r6 0
overflow: li r1 23
    sys 6
gc: st r6 r0 ${V.L}              ; copy everything reachable, abandon the rest
    st r7 r0 ${V.R7}
    st r3 r0 ${V.RSP}
    addi r2 r2 -1
    st r1 r2 0
    ld r4 r0 ${V.TO}
    addi r1 r2 0
gc1: ld r5 r0 ${V.TOP}
    xor r6 r1 r5
    bz r6 gc2
    jal r7 fwd
    addi r1 r1 1
    jal r0 gc1
gc2: ld r1 r0 ${V.GV}
gc3: ld r5 r0 ${V.GE}
    xor r6 r1 r5
    bz r6 gc4
    jal r7 fwd
    addi r1 r1 1
    jal r0 gc3
gc4: ld r1 r0 ${V.TO}
gc5: xor r6 r1 r4
    bz r6 gc6
    jal r7 fwd
    addi r1 r1 1
    jal r0 gc5
gc6: ld r6 r0 ${V.GCS}
    addi r6 r6 1
    st r6 r0 ${V.GCS}
    ld r5 r0 ${V.FROM}
    ld r6 r0 ${V.TO}
    st r6 r0 ${V.FROM}
    st r5 r0 ${V.TO}
    ld r5 r0 ${V.HALF}
    add r5 r6 r5
    ltu r6 r4 r5
    bz r6 nomem
    ld r1 r2 0
    addi r2 r2 1
    ld r3 r0 ${V.RSP}
    ld r7 r0 ${V.R7}
    ld r6 r0 ${V.L}
    jalr r0 r6 0
nomem: li r1 22
    sys 6
fwd: ld r5 r1 0                  ; r1 = address of a word that may point into the old heap
    li r6 1
    and r6 r5 r6
    bnz r6 fwd9
    ld r6 r0 ${V.FROM}
    sub r6 r5 r6
    ld r3 r0 ${V.HALF}
    ltu r6 r6 r3
    bz r6 fwd9
    ld r3 r5 0
    li r6 1
    and r6 r3 r6
    bnz r6 fwd1
    ld r6 r0 ${V.TO}
    sub r6 r3 r6
    ld r5 r0 ${V.HALF}
    ltu r6 r6 r5
    ld r5 r1 0
    bz r6 fwd1
    st r3 r1 0
    jalr r0 r7 0
fwd1: st r3 r4 0
    ld r3 r5 1
    st r3 r4 1
    st r4 r5 0
    st r4 r1 0
    addi r4 r4 2
fwd9: jalr r0 r7 0`.split('\n');
  // Chance. Only added to programs that use it.
  //   coin     the next toss: from the tape if one is being replayed, and otherwise from the operating system
  //   observe  carries on if it is true, and otherwise leaves the nearest attempt
  //   attempt  runs a function, and says Nothing if an observation inside it failed
  //   replay   runs a function with tosses from a list. Nothing means the list ran out, Just r is what attempt says
  // Leaving means going back to the stacks as they were, which is why their heights are kept.
  const LUCK = `
rt_coin: ld r6 r0 ${V.TAPE}
    li r1 1
    and r1 r6 r1
    bnz r1 toss
    ld r1 r6 0
    addi r1 r1 -1
    bz r1 ranout
    ld r6 r6 1
    ld r1 r6 1
    st r1 r0 ${V.TAPE}
    ld r1 r6 0
    jalr r0 r7 0
toss: sys 15
    jalr r0 r7 0
rt_observe: li r6 2
    and r6 r1 r6
    bz r6 refuse
    li r1 1
    jalr r0 r7 0
refuse: ld r3 r0 ${V.TRY}
    bnz r3 refuse1
    li r1 30
    sys 6
refuse1: addi r3 r3 -3
    ld r2 r3 2
    ld r6 r3 1
    st r6 r0 ${V.TRY}
    la r1 nothing
    ld r7 r3 0
    jalr r0 r7 0
rt_attempt: st r7 r3 0
    ld r6 r0 ${V.TRY}
    st r6 r3 1
    st r2 r3 2
    addi r3 r3 3
    st r3 r0 ${V.TRY}
    addi r2 r2 -1
    st r1 r2 0
    li r1 1
    li r7 rt_call
    jalr r7 r7 0
    addi r3 r3 -3
    ld r6 r3 1
    st r6 r0 ${V.TRY}
    jal r7 just
    ld r7 r3 0
    jalr r0 r7 0
just: ltu r6 r4 r5
    bnz r6 just1
    jal r6 gc
just1: li r6 3
    st r6 r4 0
    st r1 r4 1
    addi r1 r4 0
    addi r4 r4 2
    jalr r0 r7 0
rt_replay: st r7 r3 0
    ld r6 r0 ${V.PLAY}
    st r6 r3 1
    ld r6 r0 ${V.TRY}
    st r6 r3 2
    addi r2 r2 -1
    ld r6 r0 ${V.TAPE}
    st r6 r2 0
    st r2 r3 3
    addi r3 r3 4
    st r3 r0 ${V.PLAY}
    ld r6 r1 0
    st r6 r0 ${V.TAPE}
    ld r1 r1 1
    jal r7 rt_attempt
    jal r7 just
replayed: ld r3 r0 ${V.PLAY}
    addi r3 r3 -4
    ld r2 r3 3
    ld r6 r2 0
    st r6 r0 ${V.TAPE}
    addi r2 r2 1
    ld r6 r3 1
    st r6 r0 ${V.PLAY}
    ld r6 r3 2
    st r6 r0 ${V.TRY}
    ld r7 r3 0
    jalr r0 r7 0
ranout: la r1 nothing
    jal r0 replayed
    align
nothing: word 1
    word 1`.split('\n').slice(1);
  // Three more words at the front, and the tape is one more place the collector has to look.
  const withLuck = () => [...RUNTIME.flatMap(l => l === 'rt_known: st r7 r3 0             ; call the code at r6, which needs no closure' ? ['    word 1', '    word 0', '    word 0', l] : l === 'gc2: ld r1 r0 ' + V.GV ? [`gc2: li r1 ${V.TAPE}`, '    jal r7 fwd', '    ld r1 r0 ' + V.GV] : [l]), ...LUCK];

  // ------------------------------------------------------------- PARSER
  const KEY = new Set(['type', 'def', 'let', 'in', 'fun', 'if', 'then', 'else', 'match', 'with', 'true', 'false']);
  function lex(src) {
    const re = /\s+|--[^\n]*|('(?:\\n|\\'|\\\\|[^'\\])')|("(?:\\n|\\"|\\\\|[^"\\\n])*")|(\d+)|([a-z_][\w']*)|([A-Z][\w']*)|(->|==|!=|<=|>=|&&|\|\||>>>|>>|\|>|::|#\[|[-+*\/%<>=|(),;\[\]!])/y;
    const out = []; let m;
    const un = s => s.slice(1, -1).replace(/\\(.)/g, (_, c) => c === 'n' ? '\n' : c);
    while (re.lastIndex < src.length) {
      const pos = re.lastIndex; m = re.exec(src);
      if (!m) fail(`I can't read the character “${src[pos]}”`, pos);
      const [, ch, str, num, id, con, sym] = m;
      if (ch) out.push({ t: 'int', v: un(ch).charCodeAt(0), pos }); else if (str) out.push({ t: 'str', v: un(str), pos });
      else if (num) { if (+num > 16383) fail('integers go up to 16383', pos); out.push({ t: 'int', v: +num, pos }); }
      else if (id) out.push({ t: KEY.has(id) ? id : 'id', v: id, pos }); else if (con) out.push({ t: 'con', v: con, pos }); else if (sym) out.push({ t: sym, v: sym, pos });
    }
    out.push({ t: 'end', v: 'the end', pos: src.length }); return out;
  }
  const LEVELS = [['|>'], ['>>'], ['||'], ['&&'], ['==', '!=', '<', '>', '<=', '>='], ['::'], ['>>>'], ['+', '-'], ['*', '/', '%'], ['!']];
  function parse(src) {
    const ts = lex(src); let i = 0;
    const at = t => ts[i].t === t, next = () => ts[i++], eat = t => at(t) && next();
    const want = t => at(t) ? next() : fail(`expected “${t === 'id' ? 'a name' : t}” but found “${ts[i].v}”`, ts[i].pos);
    const N = (k, pos, o) => ({ k, pos, ...o });
    const tuple = xs => xs.reduceRight((b, a) => N('pair', a.pos, { a, b }));
    const pat = () => {
      const t = ts[i];
      if (eat('(')) { if (eat(')')) return { k: 'punit' }; const ps = [pat()]; while (eat(',')) ps.push(pat()); want(')'); return ps.reduceRight((b, a) => ({ k: 'ppair', a, b })); }
      if (at('id')) return next().v === '_' ? { k: 'pany' } : { k: 'pvar', n: t.v };
      fail('expected a pattern: a name, _ or a tuple', t.pos);
    };
    const isPat = () => at('id') || at('(');
    const atom = () => {
      const t = next();
      switch (t.t) {
        case 'int': return N('int', t.pos, { v: t.v });
        case 'true': case 'false': return N('bool', t.pos, { v: t.t === 'true' ? 1 : 0 });
        case 'str': return [...t.v].reduceRight((r, c) => N('app', t.pos, { f: N('con', t.pos, { n: 'Cons' }), x: N('pair', t.pos, { a: N('int', t.pos, { v: c.charCodeAt(0) }), b: r }) }), N('con', t.pos, { n: 'Nil' }));
        case 'id': return N('var', t.pos, { n: t.v });
        case 'con': return N('con', t.pos, { n: t.v });
        case '(': { if (eat(')')) return N('unit', t.pos); const xs = [expr()]; while (eat(',')) xs.push(expr()); want(')'); return tuple(xs); }
        case '#[': { const xs = []; if (!at(']')) do { const neg = eat('-'), v = next(); if (v.t === 'int') xs.push(neg ? -v.v : v.v); else if (v.t === 'str' && !neg) xs.push(...[...v.v].map(c => c.charCodeAt(0))); else fail('an array holds numbers and strings', v.pos); } while (eat(',')); want(']'); return N('array', t.pos, { v: xs }); }
        case '[': { const xs = []; if (!at(']')) do xs.push(noseq()); while (eat(',')); want(']'); return xs.reduceRight((r, x) => N('app', t.pos, { f: N('con', t.pos, { n: 'Cons' }), x: N('pair', t.pos, { a: x, b: r }) }), N('con', t.pos, { n: 'Nil' })); }
      }
      fail(`didn't expect “${t.v}” here`, t.pos);
    };
    const isAtom = () => ['int', 'str', 'id', 'con', '(', '[', '#[', 'true', 'false'].includes(ts[i].t);
    const appl = () => {
      const p = ts[i].pos;
      if (eat('-')) { const x = appl(); return N('op', p, { o: '-', a: N('int', p, { v: 0 }), b: x }); }
      let f = atom(); while (isAtom()) { const x = atom(); f = N('app', x.pos, { f, x }); } return f;
    };
    const bin = l => {
      if (l === LEVELS.length) return ['fun', 'if', 'let', 'match'].includes(ts[i].t) ? noseq() : appl();
      let a = bin(l + 1);
      while (LEVELS[l].includes(ts[i].t)) {
        const o = next(), b = o.t === '::' ? bin(l) : bin(l + 1), p = o.pos;
        a = o.t === '|>' ? N('app', p, { f: b, x: a }) : o.t === '::' ? N('app', p, { f: N('con', p, { n: 'Cons' }), x: N('pair', p, { a, b }) })
          : o.t === '>>' ? N('app', p, { f: N('app', p, { f: N('var', p, { n: 'compose', sys: true }), x: a }), x: b })
          : o.t === '&&' ? N('if', p, { c: a, t: b, e: N('bool', p, { v: 0 }) }) : o.t === '||' ? N('if', p, { c: a, t: N('bool', p, { v: 1 }), e: b })
          : N('op', p, { o: o.t, a, b, fn: { '/': 'div', '%': 'mod' }[o.t] });
      }
      return a;
    };
    const fun = (ps, body, pos) => ps.reduceRight((e, p) => N('fun', pos, { p, e }), body);
    const noseq = () => {
      const p = ts[i].pos;
      if (eat('fun')) { const ps = [pat()]; while (isPat()) ps.push(pat()); want('->'); return fun(ps, expr(), p); }
      if (eat('if')) { const c = expr(); want('then'); const t = noseq(); want('else'); return N('if', p, { c, t, e: noseq() }); }
      if (eat('let')) {
        const q = pat(), ps = []; while (isPat()) ps.push(pat()); want('='); const v = expr(); want('in'); const e = expr();
        if (!ps.length) return N('let', p, { p: q, v, e });
        if (q.k !== 'pvar') fail('a function needs a name', p);
        return N('let', p, { p: q, v: N('rec', p, { n: q.n, p: ps[0], e: fun(ps.slice(1), v, p) }), e });
      }
      if (eat('match')) {
        const s = expr(), arms = []; want('with'); eat('|');
        do { const t = ts[i]; if (eat('con')) { const q = isPat() ? pat() : null; want('->'); arms.push({ con: t.v, p: q, pos: t.pos, e: expr() }); } else { const q = pat(); want('->'); arms.push({ p: q, pos: t.pos, e: expr() }); } } while (eat('|'));
        return N('match', p, { s, arms });
      }
      return bin(0);
    };
    const expr = () => { const p = ts[i].pos, a = noseq(); return eat(';') ? N('let', p, { p: { k: 'pany' }, v: a, e: expr(), seq: true }) : a; };
    // types
    const tatom = () => { const t = next(); if (t.t === 'id') return { k: 'tv', n: t.v }; if (t.t === 'con') return { k: 'tc', n: t.v, a: [], pos: t.pos }; if (t.t === '(') { const x = tyexp(); want(')'); return x; } fail('expected a type', t.pos); };
    const tapp = () => { const h = tatom(); if (h.k === 'tc') while (at('id') || at('con') || at('(')) h.a.push(tatom()); return h; };
    const tyexp = () => { let a = tapp(); if (eat(',')) return { k: 'tc', n: '*', a: [a, tyexp()] }; if (eat('->')) return { k: 'tc', n: '->', a: [a, tyexp()] }; return a; };
    const types = [], defs = [];
    while (!at('end')) {
      const p = ts[i].pos;
      if (eat('type')) { const n = want('con').v, vs = []; while (at('id')) vs.push(next().v); want('='); const cs = []; do { const c = want('con'); cs.push({ n: c.v, t: at('(') || at('con') || at('id') ? tapp() : null, pos: c.pos }); } while (eat('|')); types.push({ n, vs, cs, pos: p }); }
      else if (eat('def')) { const t = want('id'), ps = []; while (isPat()) ps.push(pat()); want('='); const e = expr(); defs.push({ n: t.v, pos: t.pos, e: ps.length ? fun(ps, e, p) : e }); }
      else fail(`expected “def” or “type” but found “${ts[i].v}”`, p);
    }
    return { types, defs };
  }

  // ---------------------------------------------------------- TYPE INFERENCE
  const PRIMS = { dot: ['Triple', 'Unit', 7], putc: ['Int', 'Unit', 1], yield: ['Unit', 'Unit', 2], send: ['Int', 'Unit', 3], recv: ['Unit', 'Int', 4], getc: ['Unit', 'Int', 5],
    keys: ['Unit', 'Int', 8], column: ['Triple', 'Unit', 9], sprite: ['Triple', 'Unit', 10], flip: ['Unit', 'Unit', 11], status: ['Triple', 'Unit', 12],
    coin: ['Unit', 'Bool', 'rt_coin'], observe: ['Bool', 'Unit', 'rt_observe'], attempt: [0, 0, 'rt_attempt'], replay: [0, 0, 'rt_replay'] };
  const kids = e => Object.values(e).flatMap(x => Array.isArray(x) ? x.map(a => a.e).filter(Boolean) : x && typeof x === 'object' && x.k && !/^p(var|any|unit|pair)$/.test(x.k) ? [x] : []);
  const walk = (e, f) => { f(e); kids(e).forEach(x => walk(x, f)); };
  // Every top-level name an expression really uses. A local name that happens to match one doesn't count.
  const mentions = (e, f, own = []) => {
    const names = p => !p ? [] : p.k === 'pvar' ? [p.n] : p.k === 'ppair' ? [...names(p.a), ...names(p.b)] : [], go = (x, p, n) => mentions(x, f, p || n ? [...own, ...names(p), ...(n ? [n] : [])] : own);
    if (e.k === 'var') { if (!e.prim && !own.includes(e.n)) f(e.n); return; }
    if (e.fn) f(e.fn);
    if (e.k === 'fun' || e.k === 'rec') return go(e.e, e.p, e.n);
    if (e.k === 'let') { go(e.v); return go(e.e, e.p); }
    if (e.k === 'match') { go(e.s); return e.arms.forEach(a => go(a.e, a.p)); }
    kids(e).forEach(x => go(x));
  };
  // Neighbouring functions may call each other. Order them so that each group comes after what it uses.
  function groups(defs) {
    const out = [], run = [];
    const flush = () => {
      const by = new Map(run.map(d => [d.n, d])), num = new Map(), low = new Map(), st = []; let n = 0;
      const visit = d => { num.set(d, n); low.set(d, n++); st.push(d);
        mentions(d.e, name => { const t = by.get(name); if (!t) return; if (!num.has(t)) { visit(t); low.set(d, Math.min(low.get(d), low.get(t))); } else if (st.includes(t)) low.set(d, Math.min(low.get(d), num.get(t))); });
        if (low.get(d) === num.get(d)) out.push(st.splice(st.indexOf(d))); };
      run.forEach(d => { if (!num.has(d)) visit(d); }); run.length = 0;
    };
    for (const d of defs) if (d.e.k === 'fun') run.push(d); else { flush(); out.push([d]); }
    flush(); return out;
  }
  function infer(prog) {
    let n = 0, level = 0; const con = (n, ...a) => ({ k: 'tc', n, a }), INT = con('Int'), BOOL = con('Bool'), UNIT = con('Unit');
    const fresh = () => ({ k: 'uv', id: n++, level, ref: null }), arr = (a, b) => con('->', a, b), prod = (a, b) => con('*', a, b);
    const find = t => { while (t.k === 'uv' && t.ref) t = t.ref; return t; };
    const occurs = (v, t) => { t = find(t); if (t === v) return true; if (t.k === 'uv') { t.level = Math.min(t.level, v.level); return false; } return t.a.some(x => occurs(v, x)); };
    const names = new Map();
    const show = (t, p = 0) => { t = find(t); if (t.k === 'uv') { if (!names.has(t)) names.set(t, 'abcdefghijklmnopqrstuvwxyz'[names.size % 26]); return names.get(t); }
      if (t.n === '->') { const s = show(t.a[0], 2) + ' → ' + show(t.a[1], 1); return p > 1 ? `(${s})` : s; } if (t.n === '*') return `(${show(t.a[0], 2)}, ${show(t.a[1], 0).replace(/^\((.*, .*)\)$/, '$1')})`;
      const s = [t.n, ...t.a.map(x => show(x, 3))].join(' '); return p > 2 && t.a.length ? `(${s})` : s; };
    const unify = (a, b, pos) => { const go = (x, y) => { x = find(x); y = find(y); if (x === y) return true; if (x.k === 'uv') { if (occurs(x, y)) return false; x.ref = y; return true; } if (y.k === 'uv') return go(y, x); return x.n === y.n && x.a.length === y.a.length && x.a.every((t, i) => go(t, y.a[i])); };
      if (!go(a, b)) { names.clear(); fail(`these types don't fit: ${show(a)} and ${show(b)}`, pos); } };
    const cons = new Map(), tcs = new Map([['Int', 0], ['Bool', 0], ['Unit', 0], ['Array', 0], ['*', 2], ['->', 2]]);
    for (const t of prog.types) { if (tcs.has(t.n)) fail(`type ${t.n} is defined twice`, t.pos); tcs.set(t.n, t.vs.length); }
    for (const t of prog.types) t.cs.forEach((c, tag) => { if (cons.has(c.n)) fail(`constructor ${c.n} is defined twice`, c.pos); cons.set(c.n, { t, c, tag }); });
    const build = (t, m, pos) => { if (t.k === 'tv') return m.get(t.n) || fail(`unknown type variable ${t.n}`, pos); if (tcs.get(t.n) !== t.a.length) fail(tcs.has(t.n) ? `${t.n} needs ${tcs.get(t.n)} type argument(s)` : `unknown type ${t.n}`, t.pos ?? pos); return con(t.n, ...t.a.map(x => build(x, m, pos))); };
    const useCon = (name, pos) => { const d = cons.get(name) || fail(`unknown constructor ${name}`, pos), m = new Map(d.t.vs.map(v => [v, fresh()])); return { ...d, res: con(d.t.n, ...m.values()), arg: d.c.t && build(d.c.t, m, d.c.pos) }; };
    const inst = s => { const m = new Map(); const go = t => { t = find(t); if (t.k === 'uv') { if (t.level !== Infinity) return t; if (!m.has(t)) m.set(t, fresh()); return m.get(t); } return t.a.length ? con(t.n, ...t.a.map(go)) : t; }; return go(s); };
    const gen = t => { t = find(t); if (t.k === 'uv') { if (t.level > level) t.level = Infinity; } else t.a.forEach(gen); };
    const bind = (p, env) => { if (p.k === 'pvar') { const t = fresh(); return [t, { n: p.n, t, up: env }]; } if (p.k === 'pany') return [fresh(), env]; if (p.k === 'punit') return [UNIT, env]; const [a, e1] = bind(p.a, env), [b, e2] = bind(p.b, e1); return [prod(a, b), e2]; };
    const look = (env, x) => { while (env && env.n !== x) env = env.up; return env; };
    const isValue = e => ['fun', 'rec', 'con', 'int', 'bool', 'unit', 'var', 'array'].includes(e.k) || e.k === 'pair' && isValue(e.a) && isValue(e.b) || e.k === 'app' && e.f.k === 'con' && isValue(e.x);
    const go = (e, env) => {
      switch (e.k) {
        case 'int': return INT; case 'bool': return BOOL; case 'unit': return UNIT; case 'array': return con('Array');
        case 'var': { const b = !e.prim && look(env, e.n); if (b) return inst(b.t);
          if (e.n === 'attempt' || e.n === 'replay') { const a = fresh(), f = arr(UNIT, a), r = con('Maybe', a); return e.n === 'attempt' ? arr(f, r) : arr(prod(con('List', BOOL), f), con('Maybe', r)); }
          if (PRIMS[e.n]) return arr(PRIMS[e.n][0] === 'Triple' ? prod(INT, prod(INT, INT)) : con(PRIMS[e.n][0]), con(PRIMS[e.n][1])); return fail(`I don't know the name “${e.n}”`, e.pos); }
        case 'con': { const c = useCon(e.n, e.pos); e.tag = c.tag; e.nullary = !c.arg; return c.arg ? arr(c.arg, c.res) : c.res; }
        case 'pair': return prod(go(e.a, env), go(e.b, env));
        case 'fun': { const [a, env2] = bind(e.p, env); return arr(a, go(e.e, env2)); }
        case 'rec': { const f = fresh(), [a, env2] = bind(e.p, { n: e.n, t: f, up: env }); unify(f, arr(a, go(e.e, env2)), e.pos); return f; }
        case 'app': { const f = go(e.f, env), x = go(e.x, env), r = fresh(); const ft = find(f); if (ft.k === 'tc' && ft.n !== '->') fail(`this is ${show(ft)}, not a function`, e.pos); if (ft.k === 'tc') { unify(ft.a[0], x, e.x.pos); return ft.a[1]; } unify(f, arr(x, r), e.pos); return r; }
        case 'op': unify(e.o === '!' ? con('Array') : INT, go(e.a, env), e.a.pos); unify(INT, go(e.b, env), e.b.pos); return ['==', '!=', '<', '>', '<=', '>='].includes(e.o) ? BOOL : INT;
        case 'if': { unify(BOOL, go(e.c, env), e.c.pos); const t = go(e.t, env); unify(t, go(e.e, env), e.e.pos); return t; }
        case 'let': { level++; const v = go(e.v, env); level--; const [t, env2] = bind(e.p, env); unify(t, v, e.v.pos); if (isValue(e.v)) gen(t); return go(e.e, env2); }
        case 'match': {
          const s = go(e.s, env), r = fresh(), seen = new Set(); let def = false; e.n = 0;
          for (const a of e.arms) {
            if (def) fail('this case can never be reached', a.pos);
            let env2 = env;
            if (a.con) { const c = useCon(a.con, a.pos); unify(s, c.res, a.pos); if (seen.has(a.con)) fail(`${a.con} is matched twice`, a.pos); seen.add(a.con); a.tag = c.tag; e.n = c.t.cs.length; if (a.p) { if (!c.arg) fail(`${a.con} carries no value`, a.pos); const [t, x] = bind(a.p, env); unify(t, c.arg, a.pos); env2 = x; } }
            else { def = true; const [t, x] = bind(a.p, env); unify(t, s, a.pos); env2 = x; }
            unify(r, go(a.e, env2), a.e.pos);
          }
          if (!def) { const st = find(s), t = prog.types.find(t => t.n === st.n), miss = t.cs.filter(c => !seen.has(c.n)); if (miss.length) fail(`this match forgets ${miss.map(c => c.n).join(', ')}`, e.pos); }
          return r;
        }
      }
    };
    let env = null; const sigs = new Map();
    for (const group of groups(prog.defs)) {
      level++; const ts = group.map(fresh); let inner = env;
      if (group[0].e.k === 'fun') group.forEach((d, i) => { inner = { n: d.n, t: ts[i], up: inner }; });
      group.forEach((d, i) => unify(ts[i], go(d.e, inner), d.pos));
      level--; group.forEach((d, i) => { if (isValue(d.e)) gen(ts[i]); env = { n: d.n, t: ts[i], up: env }; names.clear(); sigs.set(d, [d.n, show(ts[i])]); });
    }
    return prog.defs.map(d => sigs.get(d));
  }

  // ------------------------------------------------- TERMS -> COMBINATORS
  // A context is a chain of patterns; a variable is a path of projections.
  const comp = (g, f) => g[0] === 'id' ? f : f[0] === 'id' ? g : ['comp', g, f];
  function toCombinators(prog) {
    const globals = new Map(), used = [], uses = new Set();
    prog.defs.forEach((d, i) => globals.set(d.n, i));
    const path = (p, n) => p.k === 'pvar' ? (p.n === n ? ['id'] : null) : p.k !== 'ppair' ? null : (b => b ? comp(b, ['exr']) : (a => a && comp(a, ['exl']))(path(p.a, n)))(path(p.b, n));
    const has = p => p.k === 'pvar' || p.k === 'ppair' && (has(p.a) || has(p.b));
    // Context entries: a layer of the run-time environment; an alias, whose value is an arrow already at hand;
    // the bottom layer of a top-level function, which is just its argument; or a wall that hides the caller's names.
    const find = (ctx, n) => {
      let m = ['id'];
      for (let c = ctx; c && !c.wall; c = c.up) {
        const q = c.p && path(c.p, n);
        if (q) return comp(simplify(q, c.alias || (c.bottom ? ['id'] : ['exr'])), m);
        if (!c.alias) m = comp(['exl'], m);
      }
      return null;
    };
    const simplify = (q, m) => { // π₁ ∘ ⟨f, g⟩ = f
      if (m[0] === 'fork') { if (q[0] === 'exl') return m[1]; if (q[0] === 'exr') return m[2]; if (q[0] === 'comp') return simplify(q[1], simplify(q[2], m)); }
      return comp(q, m); };
    const isPath = m => ['id', 'exl', 'exr'].includes(m[0]) || m[0] === 'comp' && isPath(m[1]) && isPath(m[2]);
    const atHand = m => isPath(m) || ['int', 'inject0', 'array'].includes(m[0]) || m[0] === 'point';
    const under = m => isPath(m) || m[0] !== 'id' && !atHand(m) ? comp(m, ['exl']) : m; // the same arrow, one layer further in
    // Bind a pattern to an arrow, building only what is not already at hand.
    const bind = (p, m, ctx, k) => {
      if (atHand(m)) return has(p) ? k({ p, alias: m, up: ctx }) : k(ctx);
      if (m[0] === 'fork' && p.k !== 'pvar') { const [a, b] = p.k === 'ppair' ? [p.a, p.b] : [p, p];
        const grows = !atHand(m[1]) && (has(a) || m[1][0] === 'fork') && layers(a, m[1]);
        return bind(a, m[1], ctx, c1 => { let e = m[2]; for (let i = 0; i < grows; i++) e = under(e); return bind(b, e, c1, k); }); }
      if (!has(p)) return ['after', m, k(ctx)];
      return ['comp', k({ p, up: ctx }), ['fork', ['id'], m]];
    };
    const layers = (p, m) => atHand(m) ? 0 : m[0] === 'fork' && p.k !== 'pvar' ? layers(p.k === 'ppair' ? p.a : p, m[1]) + layers(p.k === 'ppair' ? p.b : p, m[2]) : has(p) ? 1 : 0;
    // Small functions that do not call themselves are unfolded where they are used.
    const params = e => { const ps = []; while (e.k === 'fun') { ps.push(e.p); e = e.e; } return [ps, e]; };
    const refs = prog.defs.map(d => { const x = new Set(); let size = 0; walk(d.e, e => { size++; const t = e.prim ? undefined : globals.get(e.k === 'var' ? e.n : e.fn); if (t !== undefined) x.add(t); }); return { x, size }; });
    const loops = i => { const seen = new Set(), go = j => { for (const t of refs[j].x) { if (t === i) return true; if (!seen.has(t)) { seen.add(t); if (go(t)) return true; } } return false; }; return go(i); };
    const inline = prog.defs.map((d, i) => d.e.k === 'fun' && refs[i].size <= 24 && !loops(i));
    const go = (e, ctx) => {
      const lambda = (p, body, up) => has(p) ? go(body, { p, up }) : comp(go(body, up), ['exl']); // unused argument: discard it
      switch (e.k) {
        case 'int': case 'bool': return ['int', e.v]; case 'unit': return ['int', 0]; case 'array': return ['array', e.v];
        case 'var': {
          const m = !e.prim && find(ctx, e.n); if (m) return m;
          const i = e.prim ? undefined : globals.get(e.n);
          if (i !== undefined) { uses.add(i); return ['point', i, e.n]; }
          return ['curry', comp(['perform', PRIMS[e.n][2], e.n], ['exr'])];
        }
        case 'con': return e.nullary ? ['inject0', e.tag, e.n] : ['curry', comp(['inject', e.tag, e.n], ['exr'])];
        case 'pair': return ['fork', go(e.a, ctx), go(e.b, ctx)];
        case 'fun': return ['curry', lambda(e.p, e.e, ctx)];
        case 'rec': return ['rec', lambda(e.p, e.e, { p: { k: 'pvar', n: e.n }, up: ctx })];
        case 'app': {
          if (e.f.k === 'con') return comp(['inject', e.f.tag, e.f.n], go(e.x, ctx));
          if (e.f.k === 'fun') return bind(e.f.p, go(e.x, ctx), ctx, c => go(e.f.e, c)); // eval ∘ ⟨Λf, x⟩ = f ∘ ⟨id, x⟩
          const args = []; let h = e; while (h.k === 'app') { args.unshift(h.x); h = h.f; }
          if (h.k === 'var' && (h.prim || !find(ctx, h.n))) {
            const i = h.prim ? undefined : globals.get(h.n);
            if (i === undefined) { if (args.length === 1) return comp(['perform', PRIMS[h.n][2], h.n], go(e.x, ctx)); }
            else if (prog.defs[i].e.k === 'fun') {
              const [ps, body] = params(prog.defs[i].e);
              if (args.length === ps.length) {
                const ms = args.map(a => go(a, ctx));
                if (inline[i]) return bind(ps.reduceRight((b, a) => ({ k: 'ppair', a, b })), ms.reduceRight((b, a) => ['fork', a, b]), ctx, c => {
                  // the unfolded body sees its own parameters and the top level, never the caller's names
                  const own = []; let t = c; while (t !== ctx) { own.push(t); t = t.up; }
                  return go(body, own.reduceRight((up, x) => ({ ...x, up }), { wall: true, up: ctx })); });
                uses.add(i); return ['call', i, ps.length, h.n, ms.reduce((a, b) => ['fork', a, b])];
              }
            }
          }
          return ['comp', ['apply'], ['fork', go(e.f, ctx), go(e.x, ctx)]];
        }
        case 'op': if (e.fn) return go({ k: 'app', f: { k: 'app', f: { k: 'var', n: e.fn, sys: true }, x: e.a }, x: e.b }, ctx);
          return ['comp', ['prim', e.o], ['fork', go(e.a, ctx), go(e.b, ctx)]];
        case 'if': return ['choose', go(e.c, ctx), go(e.t, ctx), go(e.e, ctx)];
        case 'let': return bind(e.p, go(e.v, ctx), ctx, c => go(e.e, c));
        case 'match': return ['case', go(e.s, ctx), e.arms.map(a => a.con ? [a.tag, !!(a.p && has(a.p)), a.p && has(a.p) ? go(a.e, { p: a.p, up: ctx }) : go(a.e, ctx)]
          : [-1, has(a.p), has(a.p) ? go(a.e, { p: a.p, up: ctx }) : go(a.e, ctx)])];
      }
    };
    const top = i => { const d = prog.defs[i]; if (d.e.k !== 'fun') return { m: go(d.e, null), n: 0 }; const [ps, body] = params(d.e);
      return { ps, n: ps.length, m: go(body, ps.reduce((up, p) => ({ p, up, bottom: !up }), null)) }; };
    const out = new Map(), main = globals.get('main'); if (main === undefined) fail('the program needs “def main = …”', 0);
    uses.add(main); // dead code elimination: keep only what main can reach
    for (let more = true; more;) { more = false; for (const i of [...uses]) if (!out.has(i)) { out.set(i, top(i)); more = true; } }
    return [...out].sort((a, b) => a[0] - b[0]).map(([i, t]) => ({ id: i, name: prog.defs[i].n, fun: prog.defs[i].e.k === 'fun', ...t }));
  }
  const showM = (m, d = 0) => {
    const s = x => showM(x, d + 1);
    switch (m[0]) {
      case 'id': return 'id'; case 'exl': return 'π₁'; case 'exr': return 'π₂'; case 'apply': return 'eval';
      case 'comp': { if (m[1][0] === 'apply' || m[1][0] === 'prim') return `${s(m[1])} ∘ ${s(m[2])}`; return `${s(m[1])} ∘ ${s(m[2])}`; }
      case 'fork': return `⟨${s(m[1])}, ${s(m[2])}⟩`; case 'curry': return `Λ(${s(m[1])})`; case 'rec': return `fix(${s(m[1])})`;
      case 'call': return `${m[3]} ∘ ${s(m[4])}`; case 'int': return `⌜${m[1]}⌝`; case 'array': return `#[${m[1].length}]`; case 'point': return m[2]; case 'prim': return `(${m[1]})`; case 'perform': return m[2];
      case 'inject': case 'inject0': return `in·${m[2]}`; case 'choose': return `[${s(m[2])}, ${s(m[3])}] ∘ ${s(m[1])}?`;
      case 'after': return `(${s(m[2])} ⋗ ${s(m[1])})`; case 'case': return `[${m[2].map(a => s(a[2])).join(', ')}] ∘ out ∘ ${s(m[1])}`;
    }
  };
  const countM = m => m[0] === 'array' ? 1 : 1 + m.slice(1).reduce((n, x) => n + (Array.isArray(x) ? typeof x[0] === 'string' ? countM(x) : x.reduce((k, a) => k + countM(a[2]), 0) : 0), 0);

  // ------------------------------------------- COMBINATORS -> MACHINE CODE
  // Every arrow is compiled against a description of its input: which parts sit in which stack slots.
  // A product is fixed only up to isomorphism, so ⟨f, g⟩ normally costs nothing: it is a note that the
  // parts are here and there. A real pair is built only when something must hold it as one value.
  //   { s: slot, p: path }   a stack slot, then pointers to follow
  //   { c: arrow }           a constant
  //   { pair: [a, b] }       two parts, kept separately
  function codegen(defs) {
    let out = [], later = [], arrays = [], n = 0, depth = 0, touched = null;
    const byId = new Map(defs.map(d => [d.id, d])), points = new Set(), nullary = new Set();
    const L = () => '.' + n++, E = s => out.push('    ' + s), at = l => out.push(l + ':');
    const num = (r, v) => { const t = (v * 2 + 1) & 0xffff, s = t << 16 >> 16; if (s >= -256 && s < 256) E(`li ${r} ${s}`); else E(`la ${r} ${t}`); };
    const move = k => { while (k) { const d = Math.max(-32, Math.min(31, k)); E(`addi r2 r2 ${d}`); k -= d; } };
    const drop = d0 => { move(depth - d0); depth = d0; };
    const push = (r = 'r1') => { E('addi r2 r2 -1'); E(`st ${r} r2 0`); return { s: depth++, p: [] }; };
    const rt = f => { E(`li r7 ${f}`); E('jalr r7 r7 0'); };
    const COMPARE = ['==', '!=', '<', '>', '<=', '>='];
    // descriptions
    const proj = (d, i) => d.pair ? d.pair[i] : { ...d, p: [...(d.p || []), i] };
    const desc = (m, d) => {
      switch (m[0]) {
        case 'id': return d; case 'exl': return proj(d, 0); case 'exr': return proj(d, 1);
        case 'int': case 'point': case 'array': case 'inject0': return { c: m };
        case 'comp': { const f = desc(m[2], d); return f && desc(m[1], f); }
        case 'fork': { const a = desc(m[1], d), b = a && desc(m[2], d); return b && { pair: [a, b] }; }
      }
      return null;
    };
    const load = (r, d) => {
      if (d.c && d.p) { load(r, { c: d.c }); d.p.forEach(i => E(`ld ${r} ${r} ${i}`)); return; }
      if (d.c) { const m = d.c;
        if (m[0] === 'int') return num(r, m[1]);
        if (m[0] === 'code') return E(`la ${r} ${m[1]}$`);
        if (m[0] === 'array') { E(`la ${r} a${arrays.length}`); arrays.push(m[1]); return; }
        if (m[0] === 'inject0') { nullary.add(m[1]); return E(`la ${r} nil${m[1]}`); }
        points.add(m[1]); E(`la ${r} g${m[1]}`); if (!byId.get(m[1]).fun) E(`ld ${r} ${r} 0`); return; }
      if (d.leaf !== undefined && touched) touched.add(d.leaf);
      const o = depth - 1 - d.s; if (o < 32) E(`ld ${r} r2 ${o}`); else { E(`li ${r} ${o}`); E(`add ${r} ${r} r2`); E(`ld ${r} ${r} 0`); }
      d.p.forEach(i => E(`ld ${r} ${r} ${i}`));
    };
    const room = () => { const ok = L(); E('ltu r6 r4 r5'); E(`bnz r6 ${ok}`); E('jal r6 gc'); at(ok); }; // collect only when the heap is full
    const finish = () => { E('addi r1 r4 0'); E('addi r4 r4 2'); };
    const build = d => { // the value itself, in r1
      if (!d.pair) return load('r1', d);
      const [a, b] = d.pair;
      if (b.pair) { if (a.pair) { build(a); const s = push(), d0 = depth; build(b); room(); load('r6', s); E('st r6 r4 0'); E('st r1 r4 1'); finish(); return drop(d0 - 1); }
        build(b); room(); E('st r1 r4 1'); load('r6', a); E('st r6 r4 0'); return finish(); }
      if (a.pair) { build(a); room(); E('st r1 r4 0'); load('r6', b); E('st r6 r4 1'); return finish(); }
      room(); load('r6', a); E('st r6 r4 0'); load('r6', b); E('st r6 r4 1'); finish();
    };
    const evalTo = (m, d) => { // compute whatever is not already at hand, and say where the result is
      const q = desc(m, d); if (q) return q;
      if (m[0] === 'fork') { const a = evalTo(m[1], d); return { pair: [a, evalTo(m[2], d)] }; }
      if (m[0] === 'comp' && !['apply', 'prim'].includes(m[1][0])) { const x = evalTo(m[2], d), y = desc(m[1], x); if (y) return y; go(m[1], x); return push(); }
      if (m[0] === 'after') { go(m[1], d); return evalTo(m[2], d); }
      go(m, d); return push();
    };
    const two = (f, g, d) => { // f in r6, g in r1
      const a = desc(f, d), b = desc(g, d);
      if (b) { if (a) load('r6', a); else { go(f, d); E('addi r6 r1 0'); } return load('r1', b); }
      if (a) { go(g, d); return load('r6', a); }
      go(f, d); push(); go(g, d); E('ld r6 r2 0'); drop(depth - 1);
    };
    const ret = () => { drop(0); E('addi r3 r3 -1'); E('ld r7 r3 0'); E('jalr r0 r7 0'); };
    // A closure keeps only the slots its body uses. Compile the body once to see which those are.
    const closure = (m, d) => {
      const leaves = [], mark = d => d.pair ? { pair: d.pair.map(mark) } : d.c ? d : (leaves.push(d), { s: 0, p: [], leaf: leaves.length - 1 });
      const shape = mark(d), body = m[1], rec = m[0] === 'rec', l = L();
      const inside = env => { const arg = { s: 0, p: [1] }; return { pair: [rec ? { pair: [env, { self: l, pair: [{ c: ['code', l] }, { s: 0, p: [0] }] }] } : env, arg] }; };
      const keep = [out, later, arrays, n, depth, touched]; out = []; later = []; arrays = [...arrays]; depth = 1; touched = new Set();
      go(body, inside(shape), true); const used = [...touched]; [out, later, arrays, n, depth, touched] = keep;
      const place = (i, k) => k === 1 ? [] : i === k - 1 ? Array(i).fill(1) : [...Array(i).fill(1), 0];
      const refit = d => d.pair ? { pair: d.pair.map(refit) } : d.c ? d : used.includes(d.leaf) ? { s: 0, p: [0, ...place(used.indexOf(d.leaf), used.length)] } : { c: ['int', 0] };
      later.push([l, body, inside(refit(shape))]);
      const env = used.length ? used.map(i => leaves[i]).reduceRight((b, a) => b ? { pair: [a, b] } : a, null) : { c: ['int', 0] };
      return { pair: [{ c: ['code', l] }, env] };
    };
    const go = (m, d, tail = false) => { // the arrow m applied to the input described by d, result in r1
      const d0 = depth, done = () => { if (tail) ret(); else drop(d0); depth = d0; };
      const q = desc(m, d); if (q) { build(q); return done(); }
      switch (m[0]) {
        case 'fork': build(evalTo(m, d)); return done();
        case 'comp':
          if (m[1][0] === 'apply' && m[2][0] === 'fork') {
            const f = evalTo(m[2][1], d);
            if (f.self) { // calling itself: the code is known, only the pair (environment, argument) is needed
              const x = evalTo(m[2][2], d); build({ pair: [f.pair[1], x] });
              if (tail) { drop(0); E(`jal r0 ${f.self}`); depth = d0; } else { drop(d0); E(`la r6 ${f.self}`); rt('rt_known'); } return; }
            go(m[2][2], d); 
            if (f.pair) { push(); build(f); E('addi r6 r1 0'); E('ld r1 r2 0'); drop(depth - 1); } else load('r6', f);
            if (tail) { move(depth - 1); if (!depth) throw Error('frame'); E('st r6 r2 0'); depth = d0; E('li r7 rt_tail'); E('jalr r0 r7 0'); }
            else { drop(d0); E('addi r2 r2 -1'); E('st r6 r2 0'); rt('rt_call'); }
            return;
          }
          if (m[1][0] === 'prim' && m[2][0] === 'fork') {
            const [, f, g] = m[2], o = m[1][1], k = g[0] === 'int' ? o === '+' ? 2 * g[1] : o === '-' ? -2 * g[1] : 99 : 99;
            if (k >= -32 && k < 32) { go(f, d); E(`addi r1 r1 ${k}`); }
            else if (o === '*' && g[0] === 'int') { go(f, d); E('addi r1 r1 -1'); if (g[1] >= -256 && g[1] < 256) E(`li r6 ${g[1]}`); else E(`la r6 ${g[1] & 0xffff}`); E('mul r1 r1 r6'); E('addi r1 r1 1'); }
            else if (o === '>>>' && g[0] === 'int') { const k = g[1] & 15, c = 0x8000 >> k; go(f, d); E('li r7 0'); E('hi r7 128'); E('add r1 r1 r7'); E(`li r6 ${k}`); E('shr r1 r1 r6'); if (c < 256) E(`li r7 ${c}`); else { E('li r7 0'); E(`hi r7 ${c >> 8}`); } E('sub r1 r1 r7'); E('li r6 1'); E('or r1 r1 r6'); }
            else { two(f, g, d); prim(o); } return done(); }
          { const x = evalTo(m[2], d); go(m[1], x, tail); if (!tail) drop(d0); depth = d0; return; }
        case 'curry': case 'rec': build(closure(m, d)); return done();
        case 'inject': build({ pair: [{ c: ['int', m[1]] }, d] }); return done();
        case 'perform': build(d); E(typeof m[1] === 'number' ? `sys ${m[1]}` : `jal r7 ${m[1]}`); return done();
        case 'after': go(m[1], d); go(m[2], d, tail); return;
        case 'choose': { const no = L(), end = L(); test(m[1], d, no); go(m[2], d, tail); if (!tail) E(`jal r0 ${end}`); at(no); go(m[3], d, tail); if (!tail) at(end); return; }
        case 'call': { // arguments travel in stack slots, one for each name in the pattern
          const f = byId.get(m[1]), x = evalTo(m[4], d), parts = pieces(f, x);
          parts.forEach(p => { build(p); push(); });
          if (tail) { const k = parts.length, from = depth - k;
            if (from) for (let i = 0; i < k; i++) { load('r6', { s: from + i, p: [] }); const o = depth - 1 - i; if (o < 32) E(`st r6 r2 ${o}`); else { E(`li r7 ${o}`); E('add r7 r7 r2'); E('st r6 r7 0'); } }
            move(from); E(`jal r0 d${f.id}`); depth = d0; return; }
          E(`la r6 d${f.id}`); rt('rt_known'); depth -= parts.length; drop(d0); return; }
        case 'case': {
          go(m[1], d); const c = push(), end = L(), ls = m[2].map(L), dflt = m[2].findIndex(a => a[0] < 0);
          E('ld r6 r1 0'); let k = 0;
          m[2].forEach((a, i) => { if (a[0] < 0) return; if (i === m[2].length - 1) { E(`jal r0 ${ls[i]}`); return; } E(`addi r6 r6 ${-(2 * a[0] + 1) + k}`); k = 2 * a[0] + 1; E(`bz r6 ${ls[i]}`); });
          if (dflt >= 0) E(`jal r0 ${ls[dflt]}`);
          m[2].forEach((a, i) => { at(ls[i]); go(a[2], a[1] ? { pair: [d, a[0] >= 0 ? proj(c, 1) : c] } : d, tail); if (!tail) E(`jal r0 ${end}`); });
          if (!tail) { at(end); drop(d0); } depth = d0; return;
        }
      }
      throw Error('codegen ' + m[0]);
    };
    // Jump to `no` when the condition is false.
    const test = (m, d, no) => {
      if (m[0] === 'choose' && m[3][0] === 'int' && !m[3][1]) { test(m[1], d, no); return test(m[2], d, no); }
      if (m[0] === 'choose' && m[2][0] === 'int' && m[2][1]) { const other = L(), yes = L(); test(m[1], d, other); E(`jal r0 ${yes}`); at(other); test(m[3], d, no); return at(yes); }
      if (m[0] === 'comp' && m[1][0] === 'prim' && COMPARE.includes(m[1][1]) && m[2][0] === 'fork') {
        const o = m[1][1], [, f, g] = m[2], k = g[0] === 'int' ? g[1] : NaN;
        if ((o === '==' || o === '!=') && k >= 0 && k < 16) { go(f, d); E(`addi r1 r1 ${-2 * k - 1}`); E(`${o === '==' ? 'bnz' : 'bz'} r1 ${no}`); return; }
        if ((o === '<' || o === '>=') && k === 0) { go(f, d); E('li r6 15'); E('shr r1 r1 r6'); E(`${o === '<' ? 'bz' : 'bnz'} r1 ${no}`); return; } // the sign bit
        two(m[2][1], m[2][2], d); prim(m[1][1], true); E(`bz r1 ${no}`); return; }
      go(m, d); E('li r6 2'); E('and r6 r1 r6'); E(`bz r6 ${no}`);
    };
    // Split an argument the way the function's patterns do.
    const pieces = (f, x) => { const o = [], cut = (p, x) => { if (p.k === 'ppair') { cut(p.a, proj(x, 0)); cut(p.b, proj(x, 1)); } else if (p.k === 'pvar') o.push(x); };
      const args = []; for (let i = f.n - 1; i > 0; i--) { args.unshift(proj(x, 1)); x = proj(x, 0); } args.unshift(x); f.ps.forEach((p, i) => cut(p, args[i])); return o; };
    const entry = f => { let s = 0; const put = p => p.k === 'ppair' ? { pair: [put(p.a), put(p.b)] } : p.k === 'pvar' ? { s: s++, p: [] } : { c: ['int', 0] };
      const d = f.ps.map(put).reduce((a, b) => ({ pair: [a, b] })); return [d, s]; };
    const prim = (o, raw) => { // r6 = left, r1 = right, both 2n+1
      const bool = () => { if (raw) return; E('add r1 r1 r1'); E('addi r1 r1 1'); }, flip = () => { E('li r6 1'); E('xor r1 r1 r6'); };
      const less = (a, b) => { E('li r7 0'); E('hi r7 128'); E('add r1 r1 r7'); E('add r6 r6 r7'); E(`ltu r1 ${a} ${b}`); };
      switch (o) {
        case '+': E('add r1 r6 r1'); E('addi r1 r1 -1'); return; case '-': E('sub r1 r6 r1'); E('addi r1 r1 1'); return;
        case '*': E('addi r6 r6 -1'); E('li r7 1'); E('shr r1 r1 r7'); E('mul r1 r6 r1'); E('addi r1 r1 1'); return;
        case '!': { const ok = L(); E('ld r7 r6 0'); E('ltu r7 r1 r7'); E(`bnz r7 ${ok}`); E('li r1 29'); E('sys 6'); at(ok); E('li r7 1'); E('shr r1 r1 r7'); E('add r1 r1 r6'); E('ld r1 r1 1'); return; }
        case '>>>': E('li r7 1'); E('shr r1 r1 r7'); E('li r7 0'); E('hi r7 128'); E('add r6 r6 r7'); E('shr r6 r6 r1'); E('shr r7 r7 r1'); E('sub r1 r6 r7'); E('li r6 1'); E('or r1 r1 r6'); return;
        case '==': E('xor r6 r6 r1'); E('li r7 1'); E('ltu r1 r6 r7'); return bool(); case '!=': E('xor r6 r6 r1'); E('ltu r1 r0 r6'); return bool();
        case '<': less('r6', 'r1'); return bool(); case '>': less('r1', 'r6'); return bool();
        case '<=': less('r1', 'r6'); flip(); return bool(); case '>=': less('r6', 'r1'); flip(); return bool();
      }
    };
    const drain = () => { while (later.length) { const [l, b, d] = later.shift(); at(l); depth = 0; push(); go(b, d, true); } };
    const none = { c: ['int', 0] };
    at('start'); E('la r2 STACK_TOP'); E('la r3 STACK_LOW'); E('la r4 HEAP_A'); E('la r5 HEAP_B');
    for (const d of defs) if (!d.fun) { depth = 0; go(d.m, none); E(`la r6 g${d.id}`); E('st r1 r6 0'); }
    const main = defs.find(d => d.name === 'main'); if (main.fun) { depth = 0; pieces(main, { pair: [none, none], p: [] }).forEach(() => { num('r1', 0); push(); }); E(`la r6 d${main.id}`); rt('rt_known'); }
    E('sys 0'); depth = 0; drain();
    for (const f of defs) if (f.fun) { at('d' + f.id); const [d, k] = entry(f); depth = k; go(f.m, d, true); drain(); }
    const made = new Set(); // functions used as values also need an entry that takes a closure: Λ(…Λ(call)…)
    for (let more = true; more;) { more = false; for (const i of [...points]) { const f = byId.get(i); if (made.has(i) || !f.fun) continue; made.add(i); more = true;
      const nth = (j, k) => j === k - 1 ? ['exr'] : comp(nth(j, k - 1), ['exl']); // argument j of k, from the nested environment
      let m = ['call', f.id, f.n, f.name, [...Array(f.n)].map((_, j) => nth(j, f.n)).reduce((a, b) => ['fork', a, b])]; for (let k = 1; k < f.n; k++) m = ['curry', m];
      at('f' + i); depth = 0; push(); go(m, { s: 0, p: [] }, true); drain(); } }
    out.push('    align'); for (const i of made) { at('g' + i); E(`word f${i}$`); E('word 1'); }
    for (const t of nullary) { at('nil' + t); E(`word ${2 * t + 1}`); E('word 1'); }
    arrays.forEach((a, i) => { E('align'); at('a' + i); E(`word ${2 * a.length + 1}`); a.forEach(v => E(`word ${2 * v + 1 & 0xffff}`)); });
    at('globals'); for (const d of defs) if (!d.fun) { at('g' + d.id); E('word 1'); } at('globals_end');
    return out;
  }

  // ------------------------------------------------------------- PRELUDE
  const PRELUDE = `
type List a = Nil | Cons (a, List a)
type Maybe a = Nothing | Just a
def compose f g x = g (f x)
def id x = x
def not b = if b then false else true
def divmod a b = if a < b then (0, a) else
  let (q, r) = (if b > 8191 then (0, a) else divmod a (b + b)) in
  if r < b then (q + q, r) else (q + q + 1, r - b)
def div a b = let (q, _) = divmod a b in q
def mod a b = let (_, r) = divmod a b in r
def fold f z xs = match xs with Nil -> z | Cons (x, r) -> f x (fold f z r)
def map f xs = match xs with Nil -> [] | Cons (x, r) -> f x :: map f r
def filter p xs = match xs with Nil -> [] | Cons (x, r) -> if p x then x :: filter p r else filter p r
def append xs ys = match xs with Nil -> ys | Cons (x, r) -> x :: append r ys
def each f xs = match xs with Nil -> () | Cons (x, r) -> f x; each f r
def range a b = if a > b then [] else a :: range (a + 1) b
def sum xs = fold (fun a b -> a + b) 0 xs
def length xs = fold (fun _ n -> n + 1) 0 xs
def print s = each putc s
def digits n = (if n > 9 then digits (n / 10) else ()); putc ('0' + n % 10)
def show n = if n < 0 then (putc '-'; digits (0 - n)) else digits n
def line n = show n; putc '\\n'
def chance a b = if a >= b then true else if a <= 0 then false else digit a b
def digit r b = let r = r + r in
  if coin () then (if r > b then digit (r - b) b else false)
  else if r >= b then true else digit r b
def uniform a b = a + roll 1 0 (b - a + 1)
def roll v c n = if v < n then (let c = c + c in roll (v + v) (if coin () then c + 1 else c) n)
  else if c < n then c else roll (v - n) (c - n) n
def weighted xs = choose (uniform 1 (fold (fun (_, w) n -> w + n) 0 xs)) xs
def choose k xs = match xs with Nil -> choose k xs | Cons ((x, w), r) -> if k <= w then x else choose (k - w) r
def sample model = match attempt model with Nothing -> sample model | Just x -> x
def tally x w t = match t with Nil -> [(x, w)]
  | Cons ((y, v), r) -> if x == y then (y, v + w) :: r else if x < y then (x, w) :: t else (y, v) :: tally x w r
def estimate n model =
  let go k t = if k == 0 then t else go (k - 1) (tally (sample model) 1 t) in (go n [], 0)
def onto xs ys = match xs with Nil -> ys | Cons (x, r) -> onto r (x :: ys)
def exact n model = explore model [] (power n) ([], 0)
def power n = if n == 0 then 1 else 2 * power (n - 1)
def explore model tape w (t, open) = match replay (onto tape [], model) with
  | Nothing -> if w == 1 then (t, open + 1)
      else let h = w >>> 1 in explore model (true :: tape) h (explore model (false :: tape) h (t, open))
  | Just r -> (match r with Nothing -> (t, open) | Just x -> (tally x w t, open))
def scale a b c = if b == 0 then (0, 0) else
  let (q, r) = scale a (b >>> 1) c in
  let (q, r) = carry (q + q) (r + r) c in
  if b % 2 == 0 then (q, r) else carry q (r + a) c
def carry q r c = if r >= c then carry (q + 1) (r - c) c else (q, r)
def percent n = show (n / 10); putc '.'; putc ('0' + n % 10); putc '%'
def bar n = if n < 25 then () else (putc '#'; bar (n - 50))
def chart (t, open) = let all = open + fold (fun (_, w) n -> w + n) 0 t in
  each (fun (x, w) ->
    let (low, r) = scale w 1000 all in
    show x; print (if x >= 0 && x < 10 then "   " else "  ");
    (if open == 0 then percent (if r + r >= all then low + 1 else low)
     else let (high, s) = scale (w + open) 1000 all in
       (percent low; print " to "; percent (if s > 0 then high + 1 else high)));
    print "  "; bar low; putc '\\n') t
`;
  // Lookup tables, kept in read-only arrays. A full circle is 1024 steps, and one map cell is 128 units.
  const near = (f, n) => '#[' + [...Array(n)].map((_, i) => Math.round(f(i))).join(',') + ']', turn = i => i / 512 * Math.PI;
  const TABLES = `def cos = ${near(i => 128 * Math.cos(turn(i)), 1024)}
def stride = ${near(i => Math.min(3000, 128 / Math.abs(Math.cos(turn(i)) || 1e-9)), 1024)}
def fan = ${near(i => Math.atan((i - 31.5) / 55) / Math.PI * 512, 64)}
def height = ${near(i => Math.min(250, 7040 / (4 * i + 2)), 512)}
def inverse = ${near(i => Math.floor(4096 / Math.max(1, i)), 256)}
`;
  function compile(src, size, cap = 1e9) {
    const pre = parse(PRELUDE + (/\b(cos|stride|fan|height|inverse)\b/.test(src) ? TABLES : '')); let prog;
    prog = parse(src);
    const mine = new Set(), old = new Set(pre.defs.map(d => d.n)), hide = e => { if (e.k === 'var' && mine.has(e.n) && old.has(e.n)) e.n += '°'; else if (e.k === 'var' && mine.has(e.n) && PRIMS[e.n]) e.prim = true; if (e.fn && mine.has(e.fn)) e.fn += '°'; };
    for (const d of prog.defs) { if (mine.has(d.n)) fail(`${d.n} is defined twice`, d.pos); mine.add(d.n); }
    for (const d of pre.defs) { walk(d.e, hide); if (mine.has(d.n)) d.n += '°'; } // your names hide the library's, without changing the library
    for (const d of prog.defs) walk(d.e, e => { if (e.sys || e.fn) hide(e); });
    const all = { types: [...pre.types, ...prog.types], defs: [...pre.defs, ...prog.defs] }, sigs = infer(all).slice(pre.defs.length);
    const defs = toCombinators(all), body = codegen(defs);
    const lines = [...(body.some(l => l.startsWith('    jal r7 rt_')) ? withLuck() : RUNTIME), ...body];
    // "name$" is a code address stored as an integer, so the collector leaves it alone
    const refs = new Set(lines.flatMap(l => (l.match(/\S+\$/g) || [])));
    const tags = {}; refs.forEach(r => tags[r] = 0);
    const layout = { STACK_TOP: 0, STACK_LOW: 0, HALF: 0, HEAP_A: 0, HEAP_B: 0, globals: 0, globals_end: 0 };
    let a = assemble(lines, { ...tags, ...layout }); // every address has a fixed width, so the second pass keeps all positions
    refs.forEach(r => tags[r] = a.labels.get(r.slice(0, -1)) * 2 + 1 & 0xffff);
    const lo = a.code.length + 1 & ~1, stack = Math.min(3000, (size - lo) / 5 | 0), hs = lo + stack + 1 & ~1, half = Math.min(cap, size - hs >> 1) & ~1;
    if (half < 200) fail('the program is too big for its memory', 0);
    a = assemble(lines, { ...tags, STACK_LOW: lo, STACK_TOP: hs, HEAP_A: hs, HEAP_B: hs + half, HALF: half });
    return { all, defs, sigs, asm: a, lines, lo, hs, half };
  }

  // ------------------------------------------- MEANING: the reference semantics
  // A program denotes a function from its input stream to its output streams.
  function meaning(all, input = [], keys = [], fuel = 5e6, io = {}) {
    const wrap = n => n << 17 >> 17, out = [], sent = []; let ip = 0, kp = 0, tape = null;
    const top = new Map(), look = (env, n) => { while (env && env.n !== n) env = env.up; return env || top.get(n); };
    const bind = (p, v, env) => p.k === 'pvar' ? { n: p.n, v, up: env } : p.k === 'ppair' ? bind(p.b, v[1], bind(p.a, v[0], env)) : env;
    const prim = { putc: v => { out.push(v & 255); return 0; }, yield: () => 0, send: v => { sent.push(v); return 0; }, recv: () => { if (ip >= input.length) throw { blocked: true }; return input[ip++]; }, getc: () => kp < keys.length ? keys[kp++] : -1,
      keys: () => io.keys(), column: v => { io.draw('column', v); return 0; }, sprite: v => { io.draw('sprite', v); return 0; }, flip: () => { io.draw('flip'); return 0; }, dot: v => { io.draw('dot', v); return 0; }, status: v => { io.draw('status', v); return 0; },
      coin: () => { if (!tape) return io.toss(); if (!tape.tag) throw { ranout: true }; const [x, r] = tape.v; tape = r; return x; },
      observe: v => { if (!v) throw { refused: true }; return 0; }, attempt: f => attempt(f),
      replay: ([t, f]) => { const before = tape; tape = t; try { return { tag: 1, v: attempt(f) }; } catch (e) { if (e.ranout) return { tag: 0, v: 0 }; throw e; } finally { tape = before; } } };
    const attempt = f => { try { return { tag: 1, v: call(f, 0) }; } catch (e) { if (e.refused) return { tag: 0, v: 0 }; throw e; } };
    const call = (f, x) => f.prim ? f.prim(x) : 'con' in f ? { tag: f.con, v: x } : go(f.e, bind(f.p, x, f.self ? { n: f.self, v: f, up: f.env } : f.env));
    const go = (e, env) => {
      for (;;) {
        if (--fuel < 0) throw { fuel: true };
        switch (e.k) {
          case 'int': case 'bool': return e.v; case 'unit': return 0; case 'array': return e.v;
          case 'var': { const b = !e.prim && look(env, e.n); return b ? b.v : { prim: prim[e.n] }; }
          case 'con': return e.nullary ? { tag: e.tag, v: 0 } : { con: e.tag };
          case 'pair': { const a = go(e.a, env); return [a, go(e.b, env)]; }
          case 'fun': return { p: e.p, e: e.e, env }; case 'rec': return { p: e.p, e: e.e, env, self: e.n };
          case 'op': { if (e.fn) { e = { k: 'app', f: { k: 'app', f: { k: 'var', n: e.fn }, x: e.a }, x: e.b }; continue; }
            const a = go(e.a, env), b = go(e.b, env); switch (e.o) { case '!': if (b < 0 || b >= a.length) throw { index: true }; return a[b]; case '>>>': return a >> (b & 15); case '+': return wrap(a + b); case '-': return wrap(a - b); case '*': return wrap(Math.imul(a, b)); case '==': return +(a === b); case '!=': return +(a !== b); case '<': return +(a < b); case '>': return +(a > b); case '<=': return +(a <= b); case '>=': return +(a >= b); } }
          case 'if': e = go(e.c, env) ? e.t : e.e; continue;
          case 'let': { const v = go(e.v, env); env = bind(e.p, v, env); e = e.e; continue; }
          case 'app': { const f = go(e.f, env), x = go(e.x, env); if (f.prim) return f.prim(x); if ('con' in f) return { tag: f.con, v: x }; env = bind(f.p, x, f.self ? { n: f.self, v: f, up: f.env } : f.env); e = f.e; continue; }
          case 'match': { const s = go(e.s, env), a = e.arms.find(a => !a.con || a.tag === s.tag); if (a.p) env = bind(a.p, a.con ? s.v : s, env); e = a.e; continue; }
        }
      }
    };
    let end = 'done';
    try { for (const d of all.defs) if (d.e.k === 'fun') top.set(d.n, { v: { p: d.e.p, e: d.e.e, env: null } });
      for (const d of all.defs) if (d.e.k !== 'fun') top.set(d.n, { v: go(d.e, null) });
      const m = top.get('main').v; if (m && m.p) go(m.e, bind(m.p, 0, null)); }
    catch (e) { if (e.blocked) end = 'waiting for input'; else if (e.refused) end = 'refused'; else if (e.stop) end = 'stopped'; else if (e.fuel || e.index || e instanceof RangeError) end = 'unknown'; else throw e; }
    return { out: String.fromCharCode(...out), sent, end };
  }
  const split = src => { const parts = []; let from = 0; const re = /^[ \t]*\|[ \t]*$/gm; let m; while ((m = re.exec(src))) { parts.push([src.slice(from, m.index), from]); from = m.index + m[0].length; } parts.push([src.slice(from), from]); return parts; };

  // --------------------------------------------------------------- LOADER
  const FIRST = 0x400, REGION = 0x3c00, MAXP = 4;
  function build(src, opt = {}) { // opt.half shrinks the heap, opt.quantum sets the time slice: both must not change any result
    const parts = split(src); if (parts.length > MAXP) fail(`at most ${MAXP} processes`, parts[MAXP][1]);
    const progs = parts.map(([s, off]) => { try { return s.startsWith('%raw') ? { raw: true, asm: assemble(s.split('\n').slice(1)) } : compile(s, REGION, opt.half); } catch (e) { if (e instanceof LangError) e.pos = (e.pos || 0) + off; throw e; } });
    const graphics = progs.some(p => !p.raw && /"perform",(7|8|9|1\d),/.test(JSON.stringify(p.defs)));
    if (graphics && progs.length === MAXP) fail(`a program that draws needs the fourth process's memory`, parts[MAXP - 1][1]);
    const k = assemble(opt.kernel || KERNEL, { QUANTUM: opt.quantum || QUANTUM, ...SCREEN }), mem = new Uint16Array(65536); mem.set(k.code);
    const P = k.labels.get('procs'), pcb = i => P + 16 * i, pipe = i => P + 16 * progs.length + 10 * i;
    progs.forEach((p, i) => {
      mem.set(p.asm.code, FIRST + i * REGION);
      mem.set([0, 0, 0, 0, 0, 0, 0, 0, FIRST + i * REGION, REGION, 1, i ? pipe(i - 1) : 0, i < progs.length - 1 ? pipe(i) : 0, pcb((i + 1) % progs.length), DEV + 0x10 + i], pcb(i));
    });
    if (P + 16 * progs.length + 40 > FIRST) throw Error('kernel too big');
    if (graphics) { mem[k.labels.get('screen')] = 1; if (opt.pictures) opt.pictures(mem, SCREEN); for (let h = 1; h < 256; h++) mem[SCREEN.STEP + h] = Math.min(4095, 4096 / h); }
    return { progs, kernel: k, mem, pcb, n: progs.length, graphics };
  }
  return { assemble, build, compile, meaning, parse, infer, toCombinators, showM, countM, codegen, LangError, KERNEL, RUNTIME, LUCK, PRELUDE, DEV, FIRST, REGION, V, split, SCREEN };
})();
