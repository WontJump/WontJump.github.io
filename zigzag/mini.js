// The homepage's string diagram: it solves one of the puzzles after another, by the shortest route.
{
const PICK = ['Algebra homomorphisms', 'Sliding', 'Eckmann–Hilton', 'Adjunctions compose (5a)', 'All the way round', 'Mates', 'Mates compose', 'Adjoint squares compose', 'A monoid of functors', 'Associativity, four strings', 'Monad morphisms compose: multiplication', 'Kleisli identities', 'Composite monads: unit', 'Adjoints are unique', 'Three right adjoints'];
const cv = Home.canvas(), ctx = cv.getContext('2d'), strip = Home.strip(), queue = LV.map((l, i) => i).filter(i => PICK.includes(LV[i].name)).map(i => [Math.random(), i]).sort((a, b) => a[0] - b[0]).map(x => x[1]);
let path = [], n = 0, t = 0, wait = 0, now = null, reg = null, goal = null, dirty = true, w = 1, h = 1, d = 1;

function solve(P) { // breadth first, so the first answer is the shortest
  const st = withU(P.start), goal = key(P.goal), q = [[st, []]], seen = new Set([key(st)]);
  while (q.length) { const [s, p] = q.shift(); if (key(s) === goal) return [st, p]; for (const m of moves(s)) { if (m.blocked) continue; const k = key(m.S2); if (seen.has(k)) continue; seen.add(k); q.push([m.S2, [...p, m]]); } }
  return [st, []];
}
const board = s => { S = s; cur = layout(S); now = cur; reg = regions(cur); dirty = true; }, say = (a, b) => { strip.innerHTML = '<b></b> <span></span>'; strip.children[0].textContent = a; strip.children[1].textContent = b; };
function next() {
  const i = queue.shift(); queue.push(i); lv = LV[i]; li = i; prep(lv); const P = lv.P[0], [st, p] = solve(P); path = p; n = 0; board(st);
  goal = layout(withU(P.goal)); goal = [goal, regions(goal)]; wait = 1.8; t = 0; say(lv.name, '');
}
const ease = x => x < .5 ? 2 * x * x : 1 - 2 * (1 - x) * (1 - x);
function tick(dt) {
  if (wait > 0) { if ((wait -= dt) > 0) return; if (n >= path.length) return next(); const m = path[n]; t = 0; if (!m.band) m.L2 = layout(m.S2); say(lv.name, m.rule); }
  const m = path[n]; t += dt / (m.band ? 1.25 : .7);
  if (t >= 1) { board(m.S2); n++; wait = n < path.length ? .45 : 3; if (n >= path.length) say(lv.name, 'Proved'); return; }
  now = m.band ? scene(m, t) : swapScene(m, ease(t)); reg = regions(now, m, t); dirty = true;
}
function draw() {
  if (!dirty) return; dirty = false; ctx.setTransform(1, 0, 0, 1, 0, 0); ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, cv.width, cv.height);
  // The diagram fills the box: the strings stand further apart, and the outer colours run to the edges.
  const k = h / 572, wide = w / k, l = 300 - wide / 2, sx = 1.32, X = x => 300 + (x - 300) * sx, move = o => Object.fromEntries(Object.entries(o).map(([i, q]) => [i, { ...q, x: X(q.x) }]));
  const G = { ...now, ropes: Object.fromEntries(Object.entries(now.ropes).map(([i, p]) => [i, p.map(q => ({ ...q, x: X(q.x) }))])), nodes: move(now.nodes), ends: move(now.ends), bends: now.bends.map(q => ({ ...q, x: X(q.x) })), labs: now.labs.map(q => ({ ...q, x: X(q.x + 16) - 18 })), fx: (now.fx || []).map(q => ({ ...q, x: X(q.x) })) };
  FS = w < 450 ? 1.5 : 1.2; ctx.setTransform(k * d, 0, 0, k * d, -l * k * d, -14 * k * d);
  drawG(ctx, G, { off: reg.off, labels: reg.labels.map(q => ({ ...q, x: X(q.x) })) }, { x0: X(X0), x1: X(X1), l, r: l + wide });
  // Where it is heading, small, in the empty corner. There is no room for it on a phone.
  if (w < 450) return; const s = 100 / (X1 - X0), gx = w - 114, gy = (TOP - 14) * k + 34;
  ctx.setTransform(d, 0, 0, d, 0, 0); ctx.fillStyle = '#666'; ctx.font = '13px "Helvetica Neue",Helvetica,Arial,sans-serif'; ctx.textAlign = 'left'; ctx.textBaseline = 'alphabetic'; ctx.fillText('goal', gx, gy - 8);
  ctx.save(); ctx.setTransform(s * d, 0, 0, s * d, (gx - X0 * s) * d, (gy - TOP * s) * d); ctx.beginPath(); ctx.rect(X0, TOP, X1 - X0, BOT - TOP); ctx.clip(); drawG(ctx, goal[0], { off: goal[1].off, labels: [] }, { small: true }); ctx.restore();
  ctx.strokeStyle = '#999'; ctx.lineWidth = 1; ctx.strokeRect(gx, gy, 100, (BOT - TOP) * s);
}
next();
Home.run({ tick, draw, resize(a, b, c) { w = a; h = b - strip.offsetHeight; d = c; cv.width = Math.round(w * d); cv.height = Math.round(h * d); cv.style.height = h + 'px'; dirty = true; } });
}
