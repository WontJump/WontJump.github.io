// ===================================================================
// MACHINE: the CPU lens wired to a memory lens, plus a few devices
// ===================================================================
const WHY = { 1: 'illegal instruction', 2: 'touched memory it does not own', 3: 'jumped outside its memory', 22: 'out of memory', 23: 'recursion too deep', 24: 'no pipe on that side', 29: 'index outside an array', 30: 'observed something false, with no attempt around it' };
// Tosses of a fair coin, a separate stream for each program. The same seed always gives the same tosses. (The generator is sfc32.)
function tosses(seed = crypto.getRandomValues(new Uint32Array(1))[0]) {
  const one = i => { let a = seed | 0, b = i + 1, c = 0x9e3779b9 | 0, d = 1, w = 0, left = 0;
    const next = () => { const t = (a + b | 0) + d | 0; d = d + 1 | 0; a = b ^ b >>> 9; b = c + (c << 3) | 0; c = (c << 21 | c >>> 11) + t | 0; return t; };
    for (let k = 0; k < 16; k++) next();
    return () => { if (!left) { w = next(); left = 32; } left--; const x = w & 1; w >>>= 1; return x; }; }, all = [0, 1, 2, 3].map(one);
  return i => all[i]();
}
function makeMachine(image, step, keys = [], toss = tosses()) { // step = null runs the specification, 'fast' the fast processor's gates, and anything else is one tick of the simple processor's gates
  const M = image.mem.slice(), D = 0xff00, m = { mem: M, out: Array(image.n).fill(''), why: Array(image.n).fill(''), done: Array(image.n).fill(false), halted: 0, cycles: 0, switches: 0, frames: 0, status: [0, 0, 0], keys: [...keys] };
  const bus = {
    read: a => a === D + 4 ? (m.onkeys ? m.onkeys() : 0) : a === D + 2 ? (m.keys.length ? m.keys.shift() : 0xffff) : a >= D + 0x20 && a < D + 0x24 ? toss(a - D - 0x20) : M[a],
    write: (a, v) => {
      if (a < D) { M[a] = v; return; }
      if (a === D + 1) m.halted = v; else if (a === D + 3) { for (let i = 0; i < image.n; i++) if (image.pcb(i) === v) m.done[i] = true; }
      else if (a === D + 5) { m.frames++; if (m.onflip) m.onflip(M); } else if (a >= D + 6 && a <= D + 8) m.status[a - D - 6] = v << 17 >> 17;
      else if (a >= D + 0x10 && a < D + 0x14) m.out[a - D - 0x10] += String.fromCharCode(v & 255);
      else if (a >= D + 0x18 && a < D + 0x1c) m.why[a - D - 0x18] = WHY[v] || 'fault ' + v;
    },
  };
  const S = HW.pack(HW.reset()), r = HW.reset(); m.S = S; m.r = r; let quick = null;
  const start = from => { quick = ENGINE.processor(M, { ...bus, stopped: () => m.halted || m.pause, entered: () => { m.switches++; } }); quick.load(from); };
  const tick = () => { step ? step(S, bus) : HW.spec(r, bus); m.cycles++; const now = step ? S[1] : r.user, was = m.user; m.user = now; if (was && !now) m.switches++; }; m.user = 0;
  if (step === 'fast') start(r);
  m.run = n => { if (quick) m.cycles += quick.go(n); else for (let i = 0; i < n && !m.halted && !m.pause; i++) tick(); return m; };
  m.state = () => quick ? quick.state() : step ? HW.unpack(S) : r;
  m.engine = next => { // every engine passes through the same notion of state, so a running program can move between them
    if (next === step || m.halted) return; const paused = m.pause; m.pause = false;
    if (quick) while (quick.state().half) m.cycles += quick.go(1);                                   // finish an instruction that is half done
    else while (!m.halted && m.state().phase) tick();                                              // the fast one looks at an instruction as it arrives, so it starts by fetching
    m.pause = m.pause || paused; const now = m.state(), at = Object.fromEntries(Object.keys(r).map(k => [k, k === 'regs' ? [...now.regs] : now[k]])); step = next; quick = null; m.user = at.user;
    if (step === 'fast') start(at); else if (step) S.set(HW.pack(at)); else Object.assign(r, at); };
  m.stats = () => quick && quick.stats;
  m.gcs = () => image.progs.reduce((n, p, i) => n + (p.raw ? 0 : M[SW.FIRST + i * SW.REGION + SW.V.GCS]), 0);
  return m;
}

// The game's artwork, drawn from text. Colour 0 is see-through. A pixel is colour + 64 × darkness.
const ART = (() => {
  const COLOURS = { k: [16, 14, 20], w: [244, 240, 228], g: [150, 150, 158], G: [108, 108, 118], d: [70, 70, 80], b: [150, 92, 62], B: [118, 68, 46], m: [58, 42, 38],
    s: [96, 128, 146], S: [66, 92, 110], t: [44, 62, 78], y: [250, 206, 84], Y: [196, 144, 44], v: [120, 66, 168], V: [168, 104, 214], p: [214, 164, 240], c: [104, 232, 224], C: [40, 150, 158],
    r: [220, 44, 40], R: [140, 22, 28], o: [248, 140, 44], O: [180, 74, 26], f: [98, 62, 50], e: [58, 38, 46] };
  const keys = Object.keys(COLOURS), id = ch => ch === '.' ? 0 : keys.indexOf(ch) + 1;
  const draw = f => [...Array(16)].map((_, y) => [...Array(16)].map((_, x) => f(x, y)).join(''));
  const noise = (x, y) => (x * 7 + y * 13 + x * y * 3) % 11;
  // a riveted base panel with a vent and a warning light
  const panel = (x, y) => x === 15 || y === 15 ? 'k' : x === 0 || y === 0 ? 'g' : (x === 2 || x === 13) && (y === 2 || y === 13) ? 'w' : x > 3 && x < 12 && y > 7 && y < 13 ? (y & 1 ? 'k' : 'd') : y === 4 && x > 4 && x < 8 ? 'r' : y === 4 && x > 8 && x < 11 ? 'o' : noise(x, y) < 2 ? 'd' : 'G';
  // hazard stripes over a circuit: a commuting square, lit in red
  const hazard = (x, y) => y < 4 ? (x + y >> 2) & 1 ? 'y' : 'k' : y === 4 || y === 15 ? 'k' : (x === 3 || x === 12) && y > 5 && y < 14 || (y === 6 || y === 13) && x > 2 && x < 13 ? ((x === 3 || x === 12) && (y === 6 || y === 13) ? 'o' : 'r') : noise(x, y) < 2 ? 'k' : 't';
  // scorched rock with fire showing through the cracks
  const crack = ['..o.......r.....', '..or......o.....', '...o.....oy.....', '...rr...oo......', '....yo.or.......', '.....oyo........', '.....ro.r.......', '....or..or......', '...oo....yo.....', '..ro......oor...', '.oy........royo.', 'oo..........r..o', 'r...........o...', '............yo..', '.............o..', '.............r..'];
  const rock = (x, y) => crack[y][x] !== '.' ? crack[y][x] : noise(x, y) < 4 ? 'k' : noise(x, y) < 8 ? 'm' : 'R';
  const door = (x, y) => { const r = Math.max(Math.abs(x - 7.5), Math.abs(y - 7.5)); return r > 7 ? ((x + y) >> 1) & 1 ? 'y' : 'k' : r > 6 ? 'd' : x === 7 || x === 8 ? 'w' : (y * 2 + x) % 5 === 0 ? 'c' : 'C'; };
  const P = {
    walls: [draw(panel), draw(hazard), draw(rock), draw(door)],
    foe: ['.w............w.', '.ww..........ww.', '..wvvvvvvvvvvw..', '.vVVVVVVVVVVVVv.', '.vVyyVVVVVVyyVv.', '.vVVyrVVVVryVVv.', '..vVVVVVVVVVVv..', '..vRkwkwwkwkRv..', '...vkkkrrkkkv...', '...vRwkwwkwRv...', '....vVVVVVVv....', '....vVVVVVVv....', '.....vVVVVv.....', '......vVVv......', '......vVVv......', '.......vv.......'],
    ball: ['................', '................', '................', '................', '......r..r......', '.....roorr......', '....royyoor.....', '....oywwyor.....', '...royywwyoo....', '....oywwyyr.....', '....rooyoor.....', '.....rrorr......', '......r..r......', '................', '................', '................'],
    burst: ['................', '...o.......r....', '.....r..o.......', '..v...oyo...v...', '.....oywyo.r....', '..r.oywwwyo.....', '....yww.wwy..o..', '.o..oww..wyo....', '....oyw.wwyr....', '..v..oywwyo...r.', '......oyyo......', '...r...or..v....', '.....o....r.....', '..o.....v....o..', '......r.........', '................'],
    shells: ['................', '................', '................', '................', '................', '................', '................', '................', '...rr.rr.rr.....', '...rr.rr.rr.....', '...yy.yy.yy.....', '..ddddddddddd...', '..dGGGGGGGGGd...', '..dGyyyyyyyGd...', '..dGGGGGGGGGd...', '..ddddddddddd...'],
    medkit: ['................', '................', '................', '................', '................', '................', '................', '................', '.....gggg.......', '..wwwwwwwwwww...', '..wwwwwrwwwww...', '..wwwwwrwwwww...', '..wwwrrrrrwww...', '..wwwwwrwwwww...', '..wwwwwrwwwww...', '..ggggggggggg...'],
    gun: ['................', '................', '................', '................', '................', '................', '................', '................', '......dkkd......', '......GkkG......', '......gGGd......', '......gGGd......', '.....bgGGdB.....', '....bbbBBBBB....', '....bbGGGdBB....', '...BbbGGGdBBm...'],
    fire: ['................', '................', '................', '................', '......y..y......', '....o.yyyy.o....', '.....yywwyy.....', '....oywwwwyo....', '.....yywwyy.....', '......owwo......', '......yGGo......', '......gGGd......', '.....bgGGdB.....', '....bbbBBBBB....', '....bbGGGdBB....', '...BbbGGGdBBm...'],
  };
  // An empty court: plain columns, and one with a dashed line
  P.court = draw((x, y) => x === 1 && y % 3 === 1 ? 'd' : 'k');
  // Title letters: slabs of hot metal, lit from above
  const slab = shape => draw((x, y) => { const on = (a, b) => a >= 0 && a < 16 && b >= 0 && b < 16 && shape[b >> 1][a >> 1] === '#'; if (!on(x, y)) return on(x - 1, y - 1) ? 'k' : '.'; return !on(x, y - 1) ? 'y' : !on(x, y + 1) ? 'R' : !on(x - 1, y) ? 'o' : !on(x + 1, y) ? 'O' : y < 6 ? 'o' : y < 11 ? 'O' : 'r'; });
  P.H = slab(['##...##.', '##...##.', '##...##.', '#######.', '#######.', '##...##.', '##...##.', '##...##.']);
  P.O = slab(['.#####..', '#######.', '##...##.', '##...##.', '##...##.', '##...##.', '#######.', '.#####..']);
  P.M = slab(['##...##.', '###.###.', '#######.', '#######.', '##.#.##.', '##...##.', '##...##.', '##...##.']);
  const LIGHT = [1, .74, .5, .3];
  const palette = [...Array(256)].map((_, i) => { const c = COLOURS[keys[(i & 63) - 1]] || [0, 0, 0], l = LIGHT[i >> 6]; return c.map(v => Math.round(v * l)); });
  const load = (mem, S) => {
    let n = 0; const put = (pic, dark = 0) => { for (let x = 0; x < 16; x++) for (let y = 0; y < 16; y++) { const c = id(pic[y][x]); mem[S.PICTURES + n * 256 + x * 16 + y] = c && c + 64 * dark; } n++; };
    for (const w of P.walls) for (let d = 0; d < 4; d++) put(w, d);          // 0 to 15
    for (let d = 0; d < 4; d++) put(P.foe, d);                                 // 16 to 19
    put(P.foe.map(r => r.replace(/[vVp]/g, 'w').replace(/k/g, 'r')));          // 20, just hit
    [P.shells, P.medkit, P.gun, P.fire, P.H, P.O, P.M].forEach(p => put(p));   // 21 to 27
    const dye = to => P.foe.map(r => r.replace(/[vVyR]/g, c => to['vVyR'.indexOf(c)]));
    for (let d = 0; d < 4; d++) put(dye('RrwO'), d);                           // 28 to 31, runners
    for (let d = 0; d < 4; d++) put(dye('CcrC'), d);                           // 32 to 35, the boss
    put(P.ball); put(P.burst); put(P.court);                                   // 36, 37 and 38
    for (let y = 0; y < S.H; y++) mem[S.BACK + y] = y < 24 ? id('e') + 64 * Math.min(3, y >> 3) : id('f') + 64 * Math.max(0, 3 - (y - 24 >> 2));
  };
  return { load, palette };
})();

const SAMPLES = [
['HOOM, the game', `-- HOOM: something came through the functor. Clear the base, then reach the airlock.
-- 128 units to a cell, 1024 steps to a turn. Edit the map and run again:
--   1 base wall   2 hazard wall   3 scorched rock   4 the airlock   . floor
def world = #[
  "1111111111111111",
  "1....2.....2...1",
  "1....2.....2...1",
  "1..........2...1",
  "1....2.........1",
  "1122222.2222.221",
  "3....3...3.....1",
  "3....3...3.....1",
  "3........3..2..1",
  "3.33.3...3.....1",
  "3....333.333.331",
  "3..3...........3",
  "3..3...33333...3",
  "3......3...3...3",
  "3333...........4",
  "3333333333333333"]

def wrap a = a - (a >>> 10) * 1024
def fmul (a, b) = let hi = a >>> 7 in hi * b + ((a - hi * 128) * b >>> 7)
def least a b = if a < b then a else b
def abs n = if n < 0 then 0 - n else n
def sign n = if n < 0 then -1 else 1
def bit k i = let s = k >>> i in s - (s >>> 1) * 2
def open (x, y) = world ! ((y >>> 7) * 16 + (x >>> 7)) == '.'

-- Follow a ray from cell to cell until it meets a wall.
def march (cell, tx, ty, ray) =
  let (sx, sy, dx, dy) = ray in
  if tx < ty then
    let c = cell + sx in
    if world ! c == '.' then march (c, tx + dx, ty, ray) else (c, tx, 0)
  else
    let c = cell + sy in
    if world ! c == '.' then march (c, tx, ty + dy, ray) else (c, ty, 1)

def shade depth = least 3 (depth >>> 8)

-- Draw one column of the view and return the height of its wall.
def cast (x, px, py, view) =
  let off = fan ! x in
  let a = wrap (view + off) in
  let b = wrap (a - 256) in
  let ca = cos ! a in
  let sa = cos ! b in
  let dx = stride ! a in
  let dy = stride ! b in
  let mx = px >>> 7 in
  let my = py >>> 7 in
  let fx = px - mx * 128 in
  let fy = py - my * 128 in
  let (c, t, side) = march (my * 16 + mx,
      fmul (dx, if ca < 0 then fx else 128 - fx),
      fmul (dy, if sa < 0 then fy else 128 - fy),
      if ca < 0 then -1 else 1, if sa < 0 then -16 else 16, dx, dy) in
  let depth = fmul (t, cos ! wrap off) in
  let h = height ! least 511 (depth >>> 2) in
  let hit = if side == 0 then py + fmul (t, sa) else px + fmul (t, ca) in
  let u = (hit - (hit >>> 7) * 128) >>> 3 in
  column (x, h, ((world ! c - '1') * 4 + shade (depth + side * 200)) * 16 + u);
  h
def scene (x, mid, p) =
  if x == 64 then mid
  else let h = cast (x, p) in scene (x + 1, if x == 32 then h else mid, p)

-- Flat pictures that face the player. (x + 64 draws over everything.)
def strip (x, last, u, du, h, pic) =
  if x >= last then ()
  else (sprite (x, h, pic + (u >>> 8)); strip (x + 1, last, u + du, du, h, pic))
def billboard (cx, h, pic) =
  let du = inverse ! h in
  let left = cx - (h >>> 1) in
  let skip = if left < 0 then 0 - left else 0 in
  strip (left + skip, least 64 (left + h), skip * du, du, h, pic * 16)
def see (x, y, px, py, view) =
  let dx = x - px in
  let dy = y - py in
  let ca = cos ! view in
  let sa = cos ! wrap (view - 256) in
  let depth = fmul (dx, ca) + fmul (dy, sa) in
  let side = fmul (dy, ca) - fmul (dx, sa) in
  if depth < 40 || abs side > depth then (0, 0, 0)
  else let h = height ! least 511 (depth >>> 2) in (32 + (side * h >>> 7), h, depth)

-- A thing is (kind, x, y, health, timer). The kinds:
--   0 a cocone, which throws fire   4 a runner, fast and weak   5 the colimit, the boss
--   1 shells   2 a medkit   3 a fireball (its velocity is packed into health)   6 a burst
-- This is the level's list of them, three numbers each: kind, column, row.
def spots = #[0,8,1, 4,9,3, 0,13,3, 2,14,1, 4,7,8, 1,1,6, 0,2,8,
              0,13,7, 4,10,9, 1,14,9, 4,5,13, 1,1,13, 2,9,13, 2,4,11, 5,13,13]
def strength k = if k == 5 then 14 else if k == 4 then 1 else 3
def hostile k = k == 0 || k == 4 || k == 5
def things i = if i == 45 then [] else
  (spots ! i, spots ! (i + 1) * 128 + 64, spots ! (i + 2) * 128 + 64, strength (spots ! i), 0) :: things (i + 3)
def portrait (k, t, dark) =
  if k == 0 then (if t > 0 && t < 6 then 20 else 16 + dark)
  else if k == 4 then 28 + dark
  else if k == 5 then (if t > 0 && t < 6 then 20 else 32 + dark)
  else if k == 3 then 36 else if k == 6 then 37 else 20 + k
def paint p (k, x, y, _, t) =
  let (cx, h, depth) = see (x, y, p) in
  if h == 0 then ()
  else billboard (cx, if k == 5 then least 250 (h * 3 >>> 1) else h, portrait (k, t, shade depth))
def foes xs = fold (fun (k, _) n -> if hostile k then n + 1 else n) 0 xs

def slide (x, y, d) = let n = x + d in
  if d == 0 then x else if open (n + sign d * 30, y) then n else x
def slideY (x, y, d) = let n = y + d in
  if d == 0 then y else if open (x, n + sign d * 30) then n else y
-- Nothing solid between two points?
def clear (x, y, dx, dy) =
  open (x + (dx >>> 2), y + (dy >>> 2)) && open (x + (dx >>> 1), y + (dy >>> 1))
  && open (x + (dx * 3 >>> 2), y + (dy * 3 >>> 2))
-- A velocity of about 16 units a tick towards the player, as one number.
def throw (dx, dy, far) =
  let i = inverse ! (far >>> 3) in
  ((dx >>> 3) * i >>> 8) * 64 + ((dy >>> 3) * i >>> 8) + 2080
-- One thing's turn: it moves, burns out, or throws fire.
def act (px, py, dt) (k, x, y, hp, t) rest =
  let dx = px - x in
  let dy = py - y in
  let far = abs dx + abs dy in
  let t = if t > dt then t - dt else 0 in
  if k == 1 || k == 2 then (k, x, y, hp, 0) :: rest
  else if k == 6 then (if t == 0 then rest else (k, x, y, hp, t) :: rest)
  else if k == 3 then
    let vx = hp >>> 6 in
    let nx = x + (vx - 32) * dt in
    let ny = y + (hp - vx * 64 - 32) * dt in
    if far < 70 || t == 0 || not (open (nx, ny)) then rest else (k, nx, ny, hp, t) :: rest
  else if far > 1100 || t > 0 && t < 6 then (k, x, y, hp, t) :: rest
  else
    let s = dt * (if k == 4 then 6 else if k == 5 then 2 else 3) in
    let still = far < 110 in
    let nx = if still || abs dx < 16 then x else slide (x, y, sign dx * s) in
    let ny = if still || abs dy < 16 then y else slideY (nx, y, sign dy * s) in
    if k != 4 && t == 0 && far > 180 && clear (x, y, dx, dy)
    then (k, nx, ny, hp, if k == 5 then 28 else 75) :: (3, x, y, throw (dx, dy, far), 60) :: rest
    else (k, nx, ny, hp, t) :: rest
def touching (px, py) d (k, x, y, _) =
  abs (px - x) + abs (py - y) < d

-- Aim: the nearest demon in the middle of the view that no wall hides.
def aimed p wall (k, x, y, _) =
  if not (hostile k) then 0 else
  let (cx, h, _) = see (x, y, p) in
  if h > wall && abs (cx - 32) < (h >>> 2) + 4 then h else 0
def shoot p wall xs =
  let best = fold (fun x m -> let h = aimed p wall x in if h > m then h else m) 0 xs in
  let harm = if best > 34 then 2 else 1 in
  if best == 0 then xs else
  map (fun (k, x, y, hp, t) ->
    if aimed p wall (k, x, y, hp, t) != best then (k, x, y, hp, t)
    else if hp <= harm then (6, x, y, 0, 12)
    else (k, x, y, hp - harm, 5)) xs

def play (px, py, view, health, ammo, cool, xs) =
  let k = keys () in
  let dt = k >>> 7 in
  let view = wrap (view + (bit k 3 - bit k 2) * dt * 13) in
  let ca = cos ! view in
  let sa = cos ! wrap (view - 256) in
  let f = (bit k 0 - bit k 1) * dt * 9 in
  let s = (bit k 5 - bit k 4) * dt * 7 in
  let px = slide (px, py, ca * f - sa * s >>> 7) in
  let py = slideY (px, py, sa * f + ca * s >>> 7) in
  let p = (px, py, view) in
  let wall = scene (0, 0, p) in
  each (paint p) xs;
  let fire = bit k 6 == 1 && cool == 0 && ammo > 0 in
  strip (86, 106, 0, 204, 48, if cool > 5 then 384 else 368);
  flip ();
  let xs = if fire then shoot p wall xs else xs in
  let burns = length (filter (fun x -> fst x == 3 && touching (px, py) 70 x) xs) in
  let xs = fold (act (px, py, dt)) [] xs in
  let bites = fold (fun x n -> if touching (px, py) 130 x && hostile (fst x) then n + 1 else n) 0 xs in
  let found n = length (filter (fun x -> fst x == n && touching (px, py) 90 x) xs) in
  let shells = found 1 in
  let medkits = found 2 in
  let xs = if shells + medkits == 0 then xs
           else filter (fun x -> fst x != 1 && fst x != 2 || not (touching (px, py) 90 x)) xs in
  let health = least 100 (health + medkits * 40) - (bites * dt + 2 >>> 2) - burns * 6 in
  let ammo = ammo + shells * 12 - (if fire then 1 else 0) in
  let left = foes xs in
  let door = world ! ((py + (sa >>> 1) >>> 7) * 16 + (px + (ca >>> 1) >>> 7)) == '4' in
  if health <= 0 then (status (0, ammo, left); rest 0)
  else if left == 0 && door then (status (health, ammo, -1); rest 0)
  else (status (health, ammo, left);
        play (px, py, view, health, ammo,
              if fire then 9 else if cool > dt then cool - dt else 0, xs))
def fst (a, _) = a

def rest t = let k = keys () in flip ();
  if t > 30 && bit k 6 == 1 then title 0 else rest (least 99 (t + (k >>> 7)))
def letter (x, pic) = strip (x + 64, x + 80, 0, 256, 34, pic * 16)
def title t =
  scene (0, 0, 1472, 1216, t);
  letter (1, 25); letter (17, 26); letter (33, 26); letter (49, 27);
  flip (); status (100, 20, -2);
  let k = keys () in
  if bit k 6 == 1 then play (192, 192, 0, 100, 20, 9, things 0)
  else title (wrap (t + (k >>> 7) * 3))
def main = title 0
`],
['Cloud Pong', `-- CLOUD PONG. You never see the ball, only a cloud of the places it could be.
-- Each dot is a guess. The ball and the guesses obey the same rules, and every
-- piece of evidence is an observe that some of the guesses fail.
-- 64 units to a pixel. A ball is (x, y, speed across, speed down).
def many = 64
def wobble = 3
def reach = 7 * 64
def abs n = if n < 0 then 0 - n else n
def most a b = if a > b then a else b
def least a b = if a < b then a else b
def clamp lo hi n = if n < lo then lo else if n > hi then hi else n
def bit k i = let s = k >>> i in s - (s >>> 1) * 2
def wiggle n = if coin () then n else 0 - n

-- The rules.
def serve way = (2048, 1536, way * uniform 38 50, uniform (-30) 30)
def fly d (x, y, vx, vy) =
  let vy = vy + wiggle (wobble * d) in
  let y = y + vy * d in
  if y < 64 then (x + vx * d, 128 - y, vx, 0 - vy)
  else if y > 3008 then (x + vx * d, 6016 - y, vx, 0 - vy)
  else (x + vx * d, y, vx, vy)
def bounce pad (x, y, vx, vy) =
  let v = clamp 38 70 (abs vx + uniform (-5) 8) in
  (if vx < 0 then 200 else 3832, y,
   if vx < 0 then v else 0 - v, (y - pad >>> 3) + uniform (-8) 8)
def inside (x, _) = x > 192 && x < 3840

-- Guesses get copied, so shake each one a little to keep them apart.
def shake (x, y, vx, vy) =
  let v = clamp 38 70 (abs vx + wiggle 1) in
  (clamp 193 3839 (x + wiggle 40), clamp 64 3008 (y + wiggle 40),
   if vx < 0 then 0 - v else v, vy + wiggle 4)

-- A ping reads the ball's place, wrong by up to 7 pixels each way.
def fit = #[64, 58, 44, 28, 15, 7, 3, 1]
def errors = map (fun e -> (e, fit ! abs e)) (range (-7) 7)
def ping (x, y, _) = ((x >>> 6) + weighted errors, (y >>> 6) + weighted errors)
def heard (a, b) (x, y, vx, vy) =
  let dx = abs ((x >>> 6) - a) in
  let dy = abs ((y >>> 6) - b) in
  observe (dx < 8 && dy < 8);
  observe (chance (fit ! dx) 64);
  observe (chance (fit ! dy) 64);
  shake (x, y, vx, vy)
-- Nothing has happened, so the ball is still in play.
def quiet d ball = let ball = fly d ball in observe (inside ball); ball
-- It came off a paddle, so that is where it was.
def met d line pad ball =
  let (x, y, vx, vy) = fly d ball in
  observe (abs (x - line) < 260 && abs (y - pad) <= reach);
  bounce pad (x, clamp 64 3008 (y + wiggle 40), vx, vy)

-- Learning: put every guess through the evidence, keep the ones that pass,
-- and copy those until there are enough again.
def pass f guesses n found = if n == 0 then (0, found) else match guesses with
  | Nil -> (n, found)
  | Cons (g, rest) -> (match attempt (fun _ -> f g) with
      | Nothing -> pass f rest n found
      | Just h -> pass f rest (n - 1) (h :: found))
def again times f cloud n found =
  let (n, found) = pass f cloud n found in
  if times == 1 || n == 0 then found else again (times - 1) f cloud n found
def top n xs all = if n == 0 then [] else match xs with
  | Nil -> top n all all
  | Cons (g, rest) -> g :: top (n - 1) rest all
def learn times f cloud = again times f cloud many []
def crowd found = top many found found
-- If hardly any fit, start again from the evidence alone.
def anew vx = if vx < 0 then 0 - uniform 38 60 else uniform 38 60
def new f n = if n == 0 then [] else f () :: new f (n - 1)

-- Where will a guess cross the line? (slow holds 4096 / n, from n = 38.)
def slow = #[108,105,102,100,98,95,93,91,89,87,85,84,82,80,79,77,76,74,73,72,71,
             69,68,67,66,65,64,63,62,61,60,59,59]
def mirror y = if y < 64 then mirror (128 - y)
  else if y > 3008 then mirror (6016 - y) else y
def lands line luck (x, y, vx, vy) =
  let t = (abs (line - x) >>> 5) * (slow ! (abs vx - 38)) >>> 7 in
  mirror (y + (vy + (luck * (15 + t) >>> 5)) * t)
-- The wobble still to come counts too, so each guess is given different luck.
def lucks = #[-15, 3, -7, 11, -2, 7, -11, 0, 15, -4, 9, -9, 2, -6, 5, 1]
def odds pad cloud =
  let go i n xs = match xs with Nil -> 25 * n >>> 4 | Cons (g, rest) ->
    go (if i == 15 then 0 else i + 1)
       (if abs (lands 192 (lucks ! i) g - pad) <= reach then n + 1 else n) rest
  in go 0 0 cloud
-- The computer knows only the cloud. It goes to the middle of it.
def robot d line pad vx cloud =
  let coming = if vx < 0 then line < 2048 else line > 2048 in
  let aim = if coming then fold (fun g n -> (lands line 0 g >>> 4) + n) 0 cloud >>> 2
            else 1536 in
  let gap = aim - pad in
  if abs gap < 60 then pad else clamp 384 2688 (pad + clamp (-52 * d) (52 * d) gap)

-- Drawing.
def court x = if x == 64 then ()
  else (column (x, 48, if x == 32 then 609 else 608); court (x + 1))
def puff (x, y, _) = let a = x >>> 6 in let b = y >>> 6 in
  dot (a, b, 194); dot (a + 1, b, 194); dot (a, b + 1, 194); dot (a + 1, b + 1, 194)
def paddle x y n colour = if n == 0 then ()
  else (dot (x, y, colour); dot (x + 1, y, colour); paddle x (y + 1) (n - 1) colour)
def cross (a, b) colour = dot (a, b, colour);
  dot (a - 1, b, colour); dot (a + 1, b, colour); dot (a, b - 1, colour); dot (a, b + 1, colour)
def draw me it cloud = court 0; each puff cloud;
  paddle 1 ((me >>> 6) - 6) 12 19; paddle 61 ((it >>> 6) - 6) 12 17

-- One frame. The score is (me, them), and them is -1 while two robots show the way.
def start (us, them) way =
  play (serve way, new (fun _ -> serve way) many, 1536, 1536, us, them, 34, (0, 0), 0)
def play (ball, cloud, me, it, us, them, wait, seen, old) =
  let k = keys () in
  let d = least 3 (k >>> 7) in
  let (_, _, way, _) = ball in
  let demo = them < 0 in
  if demo && bit k 6 == 1 then start (0, 0) (-1) else
  let me = if demo then robot d 192 me way cloud
           else clamp 384 2688 (me + (bit k 1 - bit k 0) * 85 * d) in
  let it = robot d 3840 it way cloud in
  let (x, y, vx, vy) = fly d ball in
  draw me it cloud;
  if x > 192 && x < 3840 then
    let ball = (x, y, vx, vy) in
    let cloud = match learn 1 (quiet d) cloud with Nil -> cloud | rest -> crowd rest in
    let shown = if demo then -2 else if vx < 0 then odds me cloud else 127 in
    if wait > d then
      ((if old > 0 then cross seen (12 + 64 * (3 - (old >>> 3))) else ());
      status (us, them, shown); flip ();
      play (ball, cloud, me, it, us, them, wait - d, seen, most 0 (old - d)))
    else
      let p = ping ball in
      let (a, b) = p in
      let found = learn 8 (heard p) cloud in
      let cloud = if length found >= 8 then crowd found
        else new (fun _ -> (clamp 200 3830 (a * 64 + uniform (-160) 220),
          clamp 64 3008 (b * 64 + uniform (-160) 220), anew vx, uniform (-40) 40)) many in
      cross p 12; status (us, them, if demo then -2 else shown + 768); flip ();
      play (ball, cloud, me, it, us, them, 34, p, 24)
  else
    let line = if vx < 0 then 192 else 3840 in
    let pad = if vx < 0 then me else it in
    if abs (y - pad) <= reach then
      let ball = bounce pad (x, y, vx, vy) in
      let cloud = match learn 4 (met d line pad) cloud with
        | Nil -> new (fun _ -> bounce pad (x, pad + uniform (-440) 440, anew vx, 0)) many
        | rest -> crowd rest in
      status (us, them, if demo then -2 else 127 + (if vx < 0 then 256 else 512)); flip ();
      play (ball, cloud, me, it, us, them, wait, seen, 0)
    else
      let us = if vx > 0 && not demo then us + 1 else us in
      let them = if vx < 0 && not demo then them + 1 else them in
      if reveal 30 (x, y, vx, vy) me it cloud
        (us, them, if demo then -2 else if vx < 0 then 1151 else 1407)
      then start (0, 0) (-1)
      else if us == 7 || them == 7 then finish (us, them, if us == 7 then -1 else -3)
      else start (us, them) (if vx < 0 then 1 else -1)
-- The point is over, so show where the ball really was. In the demo, the button
-- starts a game here too.
def reveal n (x, y, vx, vy) me it cloud (us, them, say) =
  if n <= 0 then false else
  let k = keys () in
  draw me it cloud;
  cross (clamp 1 62 (x >>> 6), y >>> 6) 21;
  status (us, them, say); flip ();
  if say < 0 && bit k 6 == 1 then true
  else reveal (n - (k >>> 7)) (x, y, vx, vy) me it cloud
    (us, them, if say > 127 then 127 else say)
def finish say = let k = keys () in
  status say; flip ();
  if bit k 6 == 1 then start (0, 0) (-1) else finish say
def main = start (0, -1) (-1)
`],
['Primes through a pipe', `-- Three processes, joined by pipes.
-- A pipe is composition: numbers, then primes, then report.
def main = each send (range 2 60); send 0
|
def divides d n = n % d == 0
def prime n =
  let try d = if d * d > n then true
              else if divides d n then false
              else try (d + 1)
  in try 2
def go u =
  let n = recv () in
  if n == 0 then send 0
  else ((if prime n then send n else ()); go ())
def main = go ()
|
def go count =
  let n = recv () in
  if n == 0 then (print "\\nprimes found: "; line count)
  else (show n; putc ' '; go (count + 1))
def main = go 0
`],
['Tree sort', `-- A tree is an initial algebra. insert and walk are maps out of it.
type Tree a = Leaf | Node (Tree a, a, Tree a)

def insert x t = match t with
  | Leaf -> Node (Leaf, x, Leaf)
  | Node (l, y, r) ->
      if x < y then Node (insert x l, y, r)
      else Node (l, y, insert x r)

def walk t = match t with
  | Leaf -> []
  | Node (l, x, r) -> append (walk l) (x :: walk r)

def main =
  [42, 7, 19, 3, 88, 1, 56, 23, 64, 12]
    |> fold insert Leaf
    |> walk
    |> each (fun n -> show n; putc ' ')
`],
['Calculator', `-- Reads the INPUT line, builds a syntax tree, folds it to a number.
type Expr = Num Int | Add (Expr, Expr) | Sub (Expr, Expr) | Mul (Expr, Expr)

def isDigit c = c >= '0' && c <= '9'
def number acc c =
  if isDigit c then number (acc * 10 + c - '0') (getc ()) else (acc, c)

-- each parser takes the next character and returns (tree, character after it)
def atom c =
  if c == '(' then
    let (e, _) = sum' (getc ()) in (e, getc ())
  else let (n, d) = number 0 c in (Num n, d)
def product c =
  let go e d = if d == '*' then
      let (f, d2) = atom (getc ()) in go (Mul (e, f)) d2
    else (e, d)
  in let (e, d) = atom c in go e d
def sum' c =
  let go e d =
    if d == '+' then let (f, d2) = product (getc ()) in go (Add (e, f)) d2
    else if d == '-' then let (f, d2) = product (getc ()) in go (Sub (e, f)) d2
    else (e, d)
  in let (e, d) = product c in go e d

def eval e = match e with
  | Num n -> n
  | Add (a, b) -> eval a + eval b
  | Sub (a, b) -> eval a - eval b
  | Mul (a, b) -> eval a * eval b

def main = let (e, _) = sum' (getc ()) in line (eval e)
`, '(2+3)*4-7'],
['Six queens', `-- Backtracking search. Every closure and list cell lives on the heap.
def safe q qs =
  let go d rest = match rest with
    | Nil -> true
    | Cons (p, r) -> p != q && p != q + d && p != q - d && go (d + 1) r
  in go 1 qs

def solve n k qs =
  if k == 0 then (each (fun q -> show q; putc ' ') qs; putc '\\n'; 1)
  else sum (map (fun q -> if safe q qs then solve n (k - 1) (q :: qs) else 0)
                (range 1 n))

def main = let n = solve 6 6 [] in print "solutions: "; line n
`],
['Functor laws, tested', `-- map is a functor: it preserves composition and identity.
def same xs ys = match xs with
  | Nil -> (match ys with Nil -> true | _ -> false)
  | Cons (x, r) -> (match ys with Nil -> false | Cons (y, s) -> x == y && same r s)

def double x = x + x
def square x = x * x
def report name ok = print name; print (if ok then "holds\\n" else "FAILS\\n")

def main =
  let xs = range 1 20 in
  report "map (f >> g) = map f >> map g   "
    (same (map (double >> square) xs) ((map double >> map square) xs));
  report "map id = id                     "
    (same (map id xs) xs);
  report "filter after map (naturality)   "
    (same (filter (fun x -> x > 9) (map double xs))
          (map double (filter (fun x -> double x > 9) xs)))
`],
['Monty Hall', `-- A prize is behind door 1, 2 or 3. You pick door 1.
-- A host opens door 3, and there's no prize behind it. Should you switch?

-- This host opened a door without knowing, and was lucky.
def lucky u =
  let prize = uniform 1 3 in
  let opened = uniform 2 3 in
  observe (opened == 3);
  observe (opened != prize);
  prize

-- This host knows, never shows the prize, and only tosses when there's a choice.
def knows u =
  let prize = uniform 1 3 in
  let opened = if prize == 2 then 3 else if prize == 3 then 2 else uniform 2 3 in
  observe (opened == 3);
  prize

def main =
  print "a host who guessed, and was lucky\\n"; chart (exact 12 lucky);
  print "\\na host who knows\\n"; chart (exact 12 knows);
  print "\\nthe same, from 1000 samples\\n"; chart (estimate 1000 knows)
`],
['A coin of unknown bias', `-- Somebody's coin lands heads k times in 10, and all we know is that k is 0 to 10.
-- They toss it 9 times and get 7 heads. What do we now believe about k?
def heads n k = if n == 0 then 0
  else (if chance k 10 then 1 else 0) + heads (n - 1) k

def believe u =
  let k = uniform 0 10 in
  observe (heads 9 k == 7);
  k

def main =
  print "heads in 10, after seeing 7 out of 9\\n";
  chart (estimate 400 believe)
`],
['Find the walker', `-- Somebody walks along a line from 0 to 9. Every step is one to the left or right.
-- We can't see them, only a sensor that is often wrong by one.
-- What we believe is a list of places and weights. Each reading gives a new one.
def step x = if coin () then x + 1 else x - 1
def sensor x = x + uniform (-1) 1

def update belief reading =
  let (next, _) = estimate 300 (fun _ ->
    let x = step (weighted belief) in
    observe (x >= 0 && x <= 9);
    observe (sensor x == reading);
    x) in next

def follow belief readings = match readings with
  | Nil -> ()
  | Cons (r, rest) ->
      let next = update belief r in
      print "\\nthe sensor says "; line r;
      chart (next, 0);
      follow next rest

def main = follow (map (fun x -> (x, 1)) (range 0 9)) [2, 4, 4, 5, 7]
`],
['Laws of chance, tested', `-- Which laws survive when arrows can toss coins? exact works out whole distributions.
def same (s, a) (t, b) =
  let go s t = match s with
    | Nil -> (match t with Nil -> a == b | _ -> false)
    | Cons ((x, v), r) -> (match t with Nil -> false
        | Cons ((y, w), q) -> x == y && v == w && go r q)
  in go s t
def test name f g = print name;
  print (if same (exact 10 f) (exact 10 g) then "same\\n" else "DIFFERENT\\n")
def die u = uniform 1 4
def pair (a, b) = a * 10 + b
def main =
  test "a then b, or b then a           "
    (fun _ -> let a = die () in let b = uniform 5 6 in pair (a, b))
    (fun _ -> let b = uniform 5 6 in let a = die () in pair (a, b));
  test "toss and ignore, or don't toss  "
    (fun _ -> let _ = die () in 1) (fun _ -> 1);
  test "observe and ignore, or don't    "
    (fun _ -> observe (die () == 1); 1) (fun _ -> 1);
  test "roll once and copy, or roll twice "
    (fun _ -> let a = die () in pair (a, a))
    (fun _ -> pair (die (), die ()))
`],
['Crash and survive', `-- Process 1 recurses forever and process 2 fills its memory.
-- The kernel ends both; process 3 never notices.
def dig n = 1 + dig (n + 1)
def main = line (dig 0)
|
def hoard xs = hoard (1 :: xs)
def main = hoard []
|
def main = each (fun n -> show n; putc ' ') (range 1 12); print "still here"
`],
['Break-in attempt', `%raw
; Raw machine code: try to write outside this process's memory.
    la r1 0x9000
    li r2 7
    st r2 r1 0      ; address 0x9000 belongs to someone else
    sys 0
|
def main = print "my memory is untouched"
`],
];
