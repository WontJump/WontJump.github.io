// The homepage's string diagram: it solves one of the puzzles after another, by the shortest route.
{
const PICK = ['Algebra homomorphisms', 'Sliding', 'Eckmann–Hilton', 'Adjunctions compose (5a)', 'All the way round', 'Mates', 'Mates compose', 'Adjoint squares compose', 'A monoid of functors', 'Associativity, four strings', 'Monad morphisms compose: multiplication', 'Kleisli identities', 'Composite monads: unit', 'Adjoints are unique', 'Three right adjoints'];
const cv = Home.canvas(), ctx = cv.getContext('2d'), strip = Home.strip(), queue = LV.map((l, i) => i).filter(i => PICK.includes(LV[i].name)).map(i => [Math.random(), i]).sort((a, b) => a[0] - b[0]).map(x => x[1]);
let path = [], n = 0, t = 0, wait = 0, now = null, reg = null, sides = [], dirty = true, w = 1, h = 1, d = 1;

function solve(P) { // breadth first, so the first answer is the shortest
  const st = withU(P.start), goal = key(P.goal), q = [[st, []]], seen = new Set([key(st)]);
  while (q.length) { const [s, p] = q.shift(); if (key(s) === goal) return [st, p]; for (const m of moves(s)) { if (m.blocked) continue; const k = key(m.S2); if (seen.has(k)) continue; seen.add(k); q.push([m.S2, [...p, m]]); } }
  return [st, []];
}
const board = s => { S = s; cur = layout(S); now = cur; reg = regions(cur); dirty = true; }, say = (a, b) => { strip.innerHTML = '<b></b> <span></span>'; strip.children[0].textContent = a; strip.children[1].textContent = b; };
function next() {
  const i = queue.shift(); queue.push(i); lv = LV[i]; li = i; prep(lv); const P = lv.P[0], [st, p] = solve(P); path = p; n = 0; board(st);
  sides = [cur, layout(withU(P.goal))].map(G => [G, regions(G)]); wait = 1.8; t = 0; say(lv.name, '');
}
const ease = x => x < .5 ? 2 * x * x : 1 - 2 * (1 - x) * (1 - x);
function tick(dt) {
  if (wait > 0) { if ((wait -= dt) > 0) return; if (n >= path.length) return next(); const m = path[n]; t = 0; if (!m.band) m.L2 = layout(m.S2); say(lv.name, m.rule); }
  const m = path[n]; t += dt / (m.band ? 1.25 : .7);
  if (t >= 1) { board(m.S2); n++; wait = n < path.length ? .45 : 3; if (n >= path.length) say(lv.name, 'Proved ∎'); return; }
  now = m.band ? scene(m, t) : swapScene(m, ease(t)); reg = regions(now); dirty = true;
}
function draw() {
  if (!dirty) return; dirty = false; ctx.setTransform(1, 0, 0, 1, 0, 0); ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, cv.width, cv.height);
  // The start on the left, the goal on the right, and the diagram on its way from one to the other in the middle.
  const put = (G, r, x, y, size, o) => { ctx.save(); const k = size * d / W; ctx.setTransform(k, 0, 0, k, x * d, y * d); ctx.beginPath(); ctx.rect(0, 0, W, W); ctx.clip(); drawG(ctx, G, r, o); ctx.restore(); };
  const big = Math.min(h + 14, w * .62), small = Math.min((w - big) / 2 - 4, big * .5), y = (h - small) / 2;
  FS = big < 330 ? 1.6 : 1.25; put(now, reg, (w - big) / 2, (h - big) / 2, big, {});
  sides.forEach(([G, r], j) => { const x = j ? w - small - 4 : 4; put(G, r, x, y, small, { small: true }); ctx.setTransform(d, 0, 0, d, 0, 0); ctx.fillStyle = '#707070'; ctx.font = '13px "Helvetica Neue",Helvetica,Arial,sans-serif'; ctx.textAlign = 'center'; ctx.textBaseline = 'alphabetic'; ctx.fillText(j ? 'goal' : 'start', x + small / 2, y - 1); });
}
next();
Home.run({ tick, draw, resize(a, b, c) { w = a; h = b - strip.offsetHeight; d = c; cv.width = Math.round(w * d); cv.height = Math.round(h * d); cv.style.height = h + 'px'; dirty = true; } });
}
