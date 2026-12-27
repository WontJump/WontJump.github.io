// ===================================================================
// THE FAST PROCESSOR. It does what the simple one in hardware.js does, in about half the ticks, and each tick is much shorter.
// Nothing new goes into the kit. It comes from using laws that were already there:
//
//   1. Composing is associative.   A chain of steps can be bracketed as a tree. (The adder and the multiplier, in hardware.js.)
//   2. Ticks compose.              One tick here is "do an instruction" and then "fetch the next": two ticks of the simple one.
//   3. A delay can slide.          delay ; f  =  f ; delay.  So an instruction asks its question as it arrives, not when it's done.
//   4. Put, then get.              Reading a register just after writing it gives what was written. So don't go through the register.
//   5. A + B = B + A.              The instruction set is a sum, and a sum can be bracketed in any order: put the slowest case last.
// ===================================================================
const FAST = (() => {
  const { lam, app, pair, fst, snd, match, star, let_, iff, and, or, xor, not, lit, called, loop, need, inl, inr, Prod, Fun, BIT, ONE, W } = HW.terms;
  const { def, lets, all, any, word, sext, bits, mk, zip, each, addc, add, isZero, select, shr, product, twice, pick, fields, record, update, kinds, cases, sorted, leaves, zero, some, none, option, read, write, Maybe, Tuple, PAIR, DEED, REQUEST, STATE, FIELDS, CSRS, VECTOR, NS, alive, EXPR } = HW.kit;

  // ---- the state: the simple processor's, and beside it what the instruction has already asked for
  //   half  a multiplication is half done         x, y, minus   what the adder should add (or subtract)
  //   D     the third register                    place         where in memory the program counter really is
  //   and six bits saying which sorts of instruction it is, worked out as it arrived
  const SORTS = { twice: x => x.twice, memory: x => x.memory, stops: x => x.stop, guarded: x => x.kernel, setting: x => x.sets, giving: x => x.value };
  const HELD = [['half', BIT], ['x', W], ['y', W], ['minus', BIT], ['D', W], ['place', W], ...Object.keys(SORTS).map(n => [n, BIT])], HOLD = Tuple(...HELD.map(h => h[1])), ALL = Prod(STATE, HOLD);
  const held = h => { const o = {}; HELD.forEach(([n], i) => { const last = i === HELD.length - 1; o[n] = last ? h : fst(h); h = last ? h : snd(h); }); return o; };
  const holding = o => HELD.slice(0, -1).reduceRight((r, [n]) => pair(o[n], r), o[HELD.at(-1)[0]]);
  // Memory is asked two questions each tick: whatever the instruction needs, and then "what is at this address?", for the next instruction.
  // The second question is only a look, and looking changes nothing. So it can be asked before we know if the answer will be wanted.
  const ASK = Prod(REQUEST, W), TOLD = Prod(W, W);

  // ---- the instruction set: a sum of 23 cases, each of them one line.
  // value: what goes in the register. SUM, WORD and LESS name an answer that isn't here yet. next: where to go. stop: why not to.
  const bits3 = w => w.ty === W ? [w] : [...bits3(fst(w)), ...bits3(snd(w))];
  const SUM = 'the sum', WORD = 'the word from memory', LESS = 'was it less?', READY = { [SUM]: 8, [LESS]: 9, [WORD]: 11 }, JUMP = 'jump', EMPTY = 'jump if empty', FULL = 'jump if not empty', FAR = 'to the sum';
  const sum = {}, noY = { y: 'base' }, both = { y: 'B' }, less = { y: 'B', minus: 1 }, NAMES = ['add', 'sub', 'and', 'or', 'xor', 'ltu', 'mul', 'shr', 'addi', 'li', 'hi', 'ld', 'st', 'bz', 'bnz', 'jal', 'jalr', 'sys', 'csr', 'csw', 'rti', 'illegal', 'illegal'];
  // csw and illegal ignore y, so they ask for the same one as rti. Cases that agree are cheaper to tell apart.
  const ISA = {
    add:  { asks: both, value: true, names: SUM },                      sub:  { asks: less, value: true, names: SUM },
    and:  { asks: both, value: v => zip(and, v.x, v.y) },               or:   { asks: both, value: v => zip(or, v.x, v.y) },
    xor:  { asks: both, value: v => zip(xor, v.x, v.y) },               ltu:  { asks: less, value: true, names: LESS },
    mul:  { asks: both, value: true, names: SUM, twice: true },         shr:  { asks: both, ready: 4, value: v => shr(v.x, v.y) },
    addi: { asks: sum, value: true, names: SUM },                       li:   { asks: sum, value: v => v.imm9 },
    hi:   { asks: sum, value: v => mk([...bits(v.D).slice(0, 8), ...v.low8]) },
    ld:   { asks: sum, value: true, names: WORD, memory: 'read' },      st:   { asks: sum, memory: 'write' },
    bz:   { asks: sum, next: EMPTY },                                   bnz:  { asks: sum, next: FULL },
    jal:  { asks: sum, ready: 6, value: v => v.on, next: JUMP },        jalr: { asks: sum, ready: 6, value: v => v.on, next: FAR },
    sys:  { asks: sum, stop: v => mk([...v.fn4, lit(1), ...Array(11).fill(lit(0))]) },
    csr:  { asks: sum, ready: 3, value: v => v.system, kernel: true },  csw:  { asks: noY, ready: 3, value: v => v.system, kernel: true, sets: true },
    rti:  { asks: { x: 'epc', y: 'base' }, next: FAR, kernel: true },   illegal: { asks: noY, stop: () => word(1) },
  };
  // Sorting by the top bits is only a change of name, so it's free. An arrow out of the sum to 1 + 1 picks out some of the cases.
  const make = isa => { const ISAS = [...new Set(NAMES.map(n => isa[n]))];
    let n = 0; const name = () => ({ name: NAMES[n], n: n++, S: ONE }), TOP = [15, 14, 13, 12], SUMS = kinds([2, 1, 0], [...Array(8)].map(name)), OTHERS = kinds(TOP, [SUMS, ...[...Array(15)].map(name)]);
    // An arrow from the instruction set to 1 + 1 picks out some of its cases. Bracket the sum as (arithmetic) + (the other fifteen), and test both at once.
    const among = (ir, test) => { const yes = l => l.name && test(isa[l.name]) ? 1 : 0, ask = (k, f) => cases(k, sorted(k, b => ir[b], star), l => lit(f(l))), sums = leaves(SUMS).map(yes), arith = sums[0], first = () => all(TOP.map(b => not(ir[b])));
      return arith && sums.every(y => y) && OTHERS.arms.slice(1).every(l => !yes(l)) ? first() : sums.every(y => y === arith) ? ask(kinds(TOP, [{ S: ONE, all: arith }, ...OTHERS.arms.slice(1)]), l => l.all === undefined ? yes(l) : l.all)
        : or(and(first(), ask(SUMS, yes)), ask(kinds(TOP, [{ S: ONE, all: 0 }, ...OTHERS.arms.slice(1)]), l => l.all === undefined ? yes(l) : 0)); };
    // Out of the sum: one word for each group of cases gives one word. A sum can be bracketed any way at all, so do it like Huffman: the slowest answers join last.
    const gather = (ir, groups) => { while (groups.length > 1) { groups.sort((a, b) => a.ready - b.ready); const [a, b, ...more] = groups; groups = [...more, { cases: [...a.cases, ...b.cases], word: iff(among(ir, x => a.cases.includes(x)), a.word, b.word), ready: Math.max(a.ready, b.ready) + 1 }]; } return groups[0].word; };

    // ---- a + b + c in one go: first turn three words into two, which takes no carrying at all
    const three = (a, b, c, k) => let_(zip(xor, a, b), h => lets([zip(xor, h, c), pick(h, c, a)], k));             // a + b + c = s + 2t
    const sum3 = (a, b, c) => three(a, b, c, (s, t) => let_(twice(t), u => add(s, u)));
    // Is a + b + bit below the limit? "over" is what a + b + bit itself carried out.
    const inside = (a, b, bit, over, limit) => three(a, b, each(not, limit), (s, t) => let_(mk([bit, ...bits(t).slice(0, 15)]), u => xor(fst(addc(s, u, lit(1))), xor(bits(t)[15], not(over)))));

    // ---- one tick
    const S = (name, x) => called({ sort: 'sorting', choose: 'choosing', next: 'next address', sys: 'system registers', regs: 'registers' }[name] || name, x);
    return lam(ALL, now => { const f = fields(fst(now)), h = held(snd(now)), ir = bits(f.ir), d = ir.slice(9, 12), fn = ir.slice(0, 3), going = f.phase, resting = not(going);
      const is = test => S('sort', among(ir, test)), only = x => is(y => y === x);
      // which sort of instruction?
      return lets([and(h.twice, and(going, not(h.half))), and(going, h.memory), is(x => x.memory === 'write'), is(x => x.next === FAR), only(isa.rti), and(going, or(h.stops, and(h.guarded, f.user)))],
        (first, uses, writes, far, back, halts) =>
      // the adder, and the address of any data: x + y + base
      lets([S('adder', addc(h.x, each(b => xor(b, h.minus), h.y), h.minus)), S('guard', sum3(h.x, h.y, each(b => and(f.user, b), f.base)))], (total, address) =>
      // "Is it allowed?" is the slowest question here, so both answers are worked out, and it only has to choose.
      lets([called('.allowed', inside(h.x, h.y, lit(0), fst(total), f.limit)), and(uses, f.user)], (allowed, watched) => { const unless = x => iff(allowed, x, and(x, not(watched)));
      // where next? One further on, or a jump. Both are worked out while the test for a jump is made, and the choice comes last.
      return lets([sext(ir.slice(0, 9)), S('next', any(bits(h.D)))], (imm9, full) =>
      lets([called('.jumps', iff(full, and(going, is(x => x.next === FULL || x.next === JUMP)), and(going, is(x => x.next === EMPTY || x.next === JUMP)))), S('next', addc(f.pc, word(0), going)), S('next', addc(f.pc, imm9, lit(1)))], (jumps, on, to) =>
      let_(S('next', iff(jumps, snd(addc(h.place, imm9, lit(1))), snd(addc(h.place, word(0), going)))), place =>
      // May the next instruction be fetched? Not if the time is up, or it is outside the program's memory.
      lets([called('.late', iff(going, all(bits(f.timer).map((b, i) => i ? not(b) : b)), isZero(f.timer))), S('guard', inside(f.pc, word(0), going, fst(on), f.limit)), S('guard', inside(f.pc, imm9, lit(1), fst(to), f.limit))], (late, room, roomThere) =>
      lets([S('choose', and(going, not(or(halts, first)))), S('choose', iff(room, or(halts, and(and(resting, f.user), late)), or(halts, and(resting, f.user)))), S('choose', or(resting, and(going, not(or(or(halts, first), far)))))], (well, bad, ready) =>
      lets([S('choose', unless(well)), S('choose', iff(allowed, bad, or(bad, watched))), S('choose', unless(iff(iff(jumps, roomThere, room), or(first, and(ready, not(and(f.user, late)))), or(first, and(ready, not(f.user))))))], (done, trap, goes) =>
        pair(pair(iff(unless(uses), some(pair(address, iff(writes, write(h.D), read))), none(Prod(W, DEED))), place),
        // ---- and then the answers come back
        lam(TOLD, told => { const next = bits(snd(told)), sets = and(going, h.giving), system = S('sys', select(fn, mk([...CSRS.map(n => f[n]), word(0), word(0)])));
          const v = { x: h.x, y: h.y, D: h.D, imm9, on: snd(on), pc: f.pc, fn4: ir.slice(0, 4), low8: ir.slice(0, 8), system }, wait = { [SUM]: snd(total), [LESS]: mk([not(fst(total)), ...Array(15).fill(lit(0))]), [WORD]: fst(told) };
          return lets([S('choose', gather(ir, ISAS.filter(x => x.value).map(x => ({ cases: [x], word: wait[x.names] || x.value(v), ready: READY[x.names] || x.ready || 1 })))), and(sets, any(d))], (value, gives) => {
            // ---- the store
            const setting = n => and(and(well, h.setting), all(fn.map((b, j) => CSRS.indexOf(n) >> j & 1 ? b : not(b)))), csr = {}, sys = only(isa.sys);
            for (const n of CSRS) csr[n] = S('sys', iff(setting(n), h.x, f[n]));
            const cause = iff(resting, iff(late, word(0), word(3)), iff(uses, word(2), iff(sys, isa.sys.stop(v), word(1)))), at = iff(and(going, sys), snd(on), f.pc);
            const row = r => S('store', unless(and(and(gives, well), all(d.map((b, j) => r >> j & 1 ? b : not(b)))))), oldRow = r => bits3(f.regs)[r];
            const state = record({ phase: goes, user: S('store', iff(trap, lit(0), or(f.user, and(well, back)))), ir: S('store', iff(first, f.ir, snd(told))),
              pc: S('store', iff(trap, word(VECTOR), iff(first, f.pc, iff(and(going, far), iff(back, h.x, snd(total)), iff(jumps, snd(to), snd(on)))))),
              regs: S('store', mk([...Array(8).keys()].map(r => iff(row(r), value, oldRow(r))))),
              ...csr, epc: S('store', iff(trap, at, csr.epc)), cause: S('store', iff(trap, cause, csr.cause)), timer: S('store', iff(and(done, f.user), called('.countdown', add(f.timer, word(0xffff))), csr.timer)) });
            // ---- The next instruction is here, so ask its question now. Put, then get: if it wants the register being written, hand it the value itself.
            return let_(app(product, pair(h.x, h.y)), parts => { const asks = test => S('sort', among(next, x => test(x.asks))), old = i => S('regs', select(next.slice(i, i + 3), f.regs)), hit = i => S('sort', all([...d.map((b, j) => xor(not(b), next[i + j])), gives]));
              return lets([asks(a => a.x === 'epc'), asks(a => a.y === 'B'), asks(a => a.y === 'base')], (fromEpc, wantsB, wantsBase) =>
              pair(state, holding({ ...Object.fromEntries(Object.entries(SORTS).map(([n, test]) => [n, S('sort', iff(first, lit(n === 'giving' ? 1 : 0), among(next, test)))])), half: first, minus: S('sort', and(not(first), asks(a => a.minus))), D: S('sort', iff(hit(9), value, old(9))),
                x: S('sort', iff(and(and(hit(6), not(first)), not(fromEpc)), value, iff(first, fst(parts), iff(fromEpc, csr.epc, old(6))))),
                y: S('sort', iff(and(hit(3), and(wantsB, not(first))), value, iff(first, snd(parts), iff(wantsB, old(3), iff(wantsBase, csr.base, sext(next.slice(0, 6))))))),
                place: S('next', iff(trap, word(VECTOR), iff(first, h.place, iff(and(going, far), iff(back, snd(total), address), place)))) }))); });
          }); })))))))); }))); });
  };
  const processor = make(ISA);
  // Given a memory for two questions, the loop is closed as before: ask, listen, step, go round again.
  const running = tick => lam(Fun(ASK, TOLD), memory => loop(zero(ALL), lam(Prod(ALL, ONE), x => let_(app(tick, fst(x)), t => let_(app(memory, fst(t)), told => pair(app(snd(t), told), star))))));
  const computer = running(processor);

  // ---- memory for two questions. As before it is one cell, doubled sixteen times. A cell answers the first question with what it holds,
  // and the second with what it is about to hold. So if this tick writes where the next instruction is, the new instruction is the one that is found.
  const { QUERY, PLACE } = HW, ANSWERS = Prod(W, W), BOTH = n => Prod(QUERY(n), PLACE(n));
  const cell = def(loop(zero(W), lam(Prod(W, BOTH(0)), p => { const w = fst(p); return let_(option(fst(snd(p)), () => w, q => option(snd(q), () => w, d => d)), after => pair(after, pair(w, after))); })));
  const besides = new Map(), beside = (n, a, b) => { // the first bit of each address says which side answers
    if (!besides.has(n)) { const Q = QUERY(n), M = Fun(BOTH(n), ANSWERS), half = (q, side) => option(q, () => none(Prod(PLACE(n), DEED)), r => { const yes = some(pair(snd(fst(r)), snd(r))), no = none(Prod(PLACE(n), DEED)); return match(fst(fst(r)), () => side ? no : yes, () => side ? yes : no); });
      besides.set(n, def(lam(M, a => lam(M, b => lam(BOTH(n + 1), p => { const q = fst(p), look = snd(p); return lets([app(a, pair(half(q, 0), snd(look))), app(b, pair(half(q, 1), snd(look)))], (x, y) => pair(option(q, () => fst(x), r => match(fst(fst(r)), () => fst(x), () => fst(y))), iff(fst(look), snd(y), snd(x)))); }))))); }
    return app(app(besides.get(n), a), b); };
  const rams = [cell], ram = n => rams[n] || (rams[n] = def(beside(n - 1, ram(n - 1), ram(n - 1)))), blank = n => def(lam(BOTH(n), () => pair(word(0), word(0))));
  // the outside world only hears the first question: looking for an instruction there finds nothing
  const WORLD = Fun(QUERY(8), W), outside = world => lam(BOTH(8), p => pair(app(world, fst(p)), word(0)));
  const fitted = (world, size, n = 16, at = 0) => n === 8 && at === 0xff00 ? outside(world) : at + 2 ** n <= Math.min(size, 0xff00) ? ram(n) : at >= size && at + 2 ** n <= 0xff00 ? blank(n) : beside(n - 1, fitted(world, size, n - 1, at), fitted(world, size, n - 1, at + 2 ** (n - 1)));
  const place = w => [...bits(w).reverse(), star].reduceRight((r, x) => pair(x, r)), addressed = m => lam(ASK, p => app(m, pair(option(fst(p), () => none(Prod(PLACE(16), DEED)), r => some(pair(place(fst(r)), snd(r)))), place(snd(p)))));
  const memory = (world, size = 0xff00) => let_(fitted(world, size), addressed), everything = (size = 0xff00) => lam(WORLD, world => app(computer, memory(world, size)));
  // The whole computer as gates, for a memory small enough to build.
  const WIDTH = NS + HELD.reduce((n, h) => n + (h[1] === W ? 16 : 1), 0), OFF = {}; { let p = 0; for (const [n, ty] of [...FIELDS, ...HELD]) { OFF[n] = p; p += ty === BIT ? 1 : ty === W ? 16 : 128; } }
  const whole = words => { const quiet = def(lam(QUERY(8), () => word(0))), c = HW.machine(lam(ONE, x => app(app(everything(words), quiet), x))), num = (p, n) => c.bits(p, n).reduce((s, b, i) => s | b << i, 0);
    return { ...c, get: a => c.get(WIDTH + 16 * a), set: (a, n) => c.set(WIDTH + 16 * a, n), state: () => { const o = { regs: [...Array(8)].map((_, i) => num(OFF.regs + 16 * i, 16)) }; for (const [n, ty] of [...FIELDS, ...HELD]) if (n !== 'regs') o[n] = num(OFF[n], ty === BIT ? 1 : 16); return o; } }; };
  return { cell, beside, ram, addressed, memory, everything, whole, BOTH, WIDTH, OFF, ISA, NAMES, make, processor, running, computer, HELD, HOLD, ALL, ASK, TOLD };
})();
