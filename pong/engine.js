// Cloud Pong: the ball, and what can be known about it.
// The ball moves at random within known rules. Nobody sees it: there is only a noisy "ping" now and then.
// A belief is a particle filter, a few hundred guesses at the ball's position and velocity that are moved by
// the same rules and re-weighted by the evidence. With unknown wind there is one belief for each wind.
const Pong = (() => {
  const W = 800, H = 500, EDGE = 24, HALF = 48, R = 8, DT = 1 / 60, N = 320;
  const LEFT = EDGE, RIGHT = W - EDGE, REACH = HALF + R, DEG = Math.PI / 180;
  let spare = null;
  const gauss = () => {
    if (spare !== null) { const g = spare; spare = null; return g; }
    const r = Math.sqrt(-2 * Math.log(1 - Math.random())), a = 2 * Math.PI * Math.random();
    spare = r * Math.sin(a); return r * Math.cos(a);
  };
  const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
  // Reflect a height back into the court, as if the walls were mirrors.
  const fold = y => { const h = H - 2 * R; y = (y - R) % (2 * h); if (y < 0) y += 2 * h; return R + (y > h ? 2 * h - y : y); };

  // ---- the rules, shared by the real ball and by every guess
  // With o.calm, a fast ball is steadier. This is the share of the wobble, and of the scatter off a paddle, that is left at speed s:
  // all of it up to the starting speed, and a quarter at twice that.
  const calm = (s, o) => o.calm && s > o.speed ? (o.speed / s) ** 2 : 1;
  const shaky = (b, o) => o.calm ? o.wobble * calm(Math.hypot(b.vx, b.vy), o) : o.wobble;
  function move(b, wind, o) {
    b.vy += wind * DT + shaky(b, o) * Math.sqrt(DT) * gauss();
    b.x += b.vx * DT; b.y += b.vy * DT;
    if (b.y < R) { b.y = 2 * R - b.y; b.vy = -b.vy; } else if (b.y > H - R) { b.y = 2 * (H - R) - b.y; b.vy = -b.vy; }
  }
  function launch(b, dir, o) {
    const a = (Math.random() * 2 - 1) * 42 * DEG, s = o.speed * (1 + .05 * gauss());
    b.x = W / 2; b.y = H / 2; b.vx = dir * s * Math.cos(a); b.vy = s * Math.sin(a);
  }
  // How fast the ball leaves a paddle. off is where it hit, from 0 in the middle to 1 at an edge. The middle adds 3% and an edge 35%.
  // lean is from -1 to 1. A paddle moving the way the ball drifts adds up to 30%, and one moving against it takes up to 30% away.
  const TOP = 2, SLOW = .7, faster = (s, off, o, lean = 0) => clamp(s * (1.03 + .32 * off * off) * (1 + .3 * lean), o.speed * SLOW, o.speed * TOP);
  const lean = (push, vy) => push * clamp(vy / 150, -1, 1);
  // How hard a paddle is pushing, from -1 to 1: its recent speed, where 300 or more counts as full.
  const pushing = (was, moved, dt) => was + (clamp(moved / dt / 300, -1, 1) - was) * Math.min(1, dt / .07);
  function bounce(b, side, pad, o, push = 0) {
    const off = clamp((b.y - pad) / REACH, -1, 1), s = faster(Math.hypot(b.vx, b.vy), off, o, lean(push, b.vy)), a = (off * 38 + 7 * calm(s, o) * gauss()) * DEG;
    b.x = side ? RIGHT : LEFT; b.vx = (side ? -1 : 1) * s * Math.cos(a); b.vy = s * Math.sin(a);
  }

  // ---- beliefs
  // Move a copied guess slightly, so that copies do not sit on top of each other. A steady ball does not
  // spread them by itself, so then their speeds need a bigger nudge, or the cloud gets too sure of itself.
  const nudge = (p, o) => { const k = o.calm ? 5 : 1; p.x = clamp(p.x + 2 * gauss(), LEFT + .1, RIGHT - .1); p.y = clamp(p.y + 2 * gauss(), R, H - R); p.vx += 1.5 * k * gauss(); p.vy += 2.5 * k * gauss(); return p; };
  // Draw a new set of guesses in proportion to their weights. Returns the average weight, or 0 if none fit.
  function redraw(list, w) {
    let sum = 0; for (const v of w) sum += v;
    if (!(sum > 1e-200)) return null;
    const out = [], step = sum / N; let u = Math.random() * step, c = w[0], i = 0;
    for (let n = 0; n < N; n++, u += step) { while (u > c && i < N - 1) c += w[++i]; out.push({ ...list[i] }); }
    return { out, avg: sum / N };
  }
  function resample(B, w, o) { const r = redraw(B.p, w); if (!r) return 0; B.p = r.out.map(p => nudge(p, o)); return r.avg; }
  // Rarely, no guess fits the evidence. Then start again from a fresh ping.
  function restart(w, B) {
    const q = w.ball, dir = Math.sign(w.ball.vx), s = w.o.speed;
    B.p = B.p.map(() => { const a = (Math.random() * 2 - 1) * 42 * DEG; return { x: clamp(q.x + w.o.fog * gauss(), LEFT + 1, RIGHT - 1), y: clamp(q.y + w.o.fog * gauss(), R, H - R), vx: dir * s * Math.cos(a), vy: s * Math.sin(a) }; });
  }
  const settle = (w, B, avg) => { if (avg) B.like *= avg; else { B.like *= 1e-6; restart(w, B); } };
  function rescale(w) { const m = Math.max(...w.beliefs.map(b => b.like)) || 1; for (const b of w.beliefs) { b.like = Math.max(b.like / m, 1e-30); b.on = b.like > .02; } }

  // ---- an unknown paddle: the controls cut out at random, for half a second on average, and nobody is told.
  // o.grip is the share of the time they work. The paddle has its own guesses, B.q, each with a height and whether the controls work.
  const PACE = 600, OUT = .5, DRIFT = 22;
  function slide(q, target, grip, dt) {
    if (Math.random() < (q.on ? (1 - grip) / (grip * OUT) : 1 / OUT) * dt) q.on = !q.on || grip === 1;
    const by = q.on ? clamp(target - q.y, -PACE * dt, PACE * dt) : 0; q.y += by; q.v = pushing(q.v, by, dt);
    q.y = clamp(q.y + DRIFT * Math.sqrt(dt) * gauss(), HALF, H - HALF);
  }
  // Each point starts with the paddle's position known, but not whether the controls work.
  function equip(w, y) { const q = () => ({ y, v: 0, on: Math.random() < w.o.grip }); w.me = q(); w.beliefs.forEach(B => { B.q = Array.from({ length: N }, q); }); }
  function steer(w, target) { slide(w.me, target, w.o.grip, DT); for (const B of w.beliefs) for (const q of B.q) slide(q, target, w.o.grip, DT); }
  // A ping reads the paddle's height too, with the same error.
  function sight(w) {
    w.ping.me = w.me.y + w.o.fog * gauss(); const k = -.5 / (w.o.fog * w.o.fog + 1);
    for (const B of w.beliefs) { const r = redraw(B.q, B.q.map(q => Math.exp(k * (q.y - w.ping.me) ** 2))); if (r) { B.q = r.out; B.like *= r.avg; } else B.q.forEach(q => { q.y = clamp(w.me.y + w.o.fog * gauss(), HALF, H - HALF); }); }
  }
  // A return says that the paddle was wherever the ball was. Pair each guess at the ball with a guess at the paddle that fits it.
  function meet(B, p) { const s = Math.floor(Math.random() * N); let near = B.q[s]; for (let i = 0; i < N; i++) { const q = B.q[(s + i) % N], d = Math.abs(q.y - p.y); if (d <= REACH) return { ...q }; if (d < Math.abs(near.y - p.y)) near = q; } return { ...near }; }

  // With o.exact, a belief is a grid (see grid.js) in place of the guesses.
  const gsettle = (w, B, avg) => { if (avg > 1e-25) B.like *= avg; else { B.like *= 1e-6; B.g.restart(w.ball, [w.o.fog * gauss(), w.o.fog * gauss()]); } };

  // o: { speed, fog, gap, wobble, calm, wind, grip, exact }. fog is the ping's error, gap the time between pings.
  function serve(o, dir) {
    const winds = o.wind ? [-o.wind, 0, o.wind] : [0], ball = {};
    launch(ball, dir, o);
    return { o, ball, wind: winds[Math.floor(Math.random() * winds.length)], t: 0, next: o.gap, ping: null, path: [[ball.x, ball.y]],
      beliefs: winds.map(wind => o.exact ? { wind, like: 1, on: true, g: new api.Grid(o, wind, dir) } : ({ wind, like: 1, on: true, p: Array.from({ length: N }, () => { const p = {}; launch(p, dir, o); return p; }) })) };
  }
  // With o.calm, pings also come faster when the cloud is fast. They follow the cloud and not the ball, so their rhythm gives nothing away.
  function wait(w) {
    if (!w.o.calm) return w.o.gap;
    const on = w.beliefs.filter(B => B.on), s = on.reduce((c, B) => c + (B.g ? B.g.pace() : B.p.reduce((a, p) => a + Math.hypot(p.vx, p.vy), 0) / N), 0) / on.length;
    return w.o.gap * clamp(w.o.speed / s, 1 / TOP, 1);
  }
  // Advance by one tick. Returns { side, y } when the ball reaches a paddle's line, otherwise null.
  function tick(w) {
    const o = w.o, b = w.ball; w.t += DT;
    move(b, w.wind, o); w.path.push([b.x, b.y]);
    for (const B of w.beliefs) if (!B.g) for (const p of B.p) move(p, B.wind, o);
    if (b.x <= LEFT || b.x >= RIGHT) return { side: b.x >= RIGHT ? 1 : 0, y: b.y };
    // Silence is evidence too: a guess that has already reached a paddle must be wrong.
    for (const B of w.beliefs) {
      if (B.g) { gsettle(w, B, B.g.tick()); continue; }
      const live = B.p.filter(p => p.x > LEFT && p.x < RIGHT), n = live.length; if (n === N) continue;
      if (n) while (live.length < N) live.push(nudge({ ...live[Math.floor(Math.random() * n)] }, o));
      if (n) B.p = live;
      settle(w, B, n / N);
    }
    if (w.t >= w.next) {
      w.ping = { x: b.x + o.fog * gauss(), y: b.y + o.fog * gauss(), t: w.t };
      const k = -.5 / (o.fog * o.fog + 1);
      for (const B of w.beliefs) if (B.g) gsettle(w, B, B.g.ping(w.ping.x, w.ping.y)); else settle(w, B, resample(B, B.p.map(p => Math.exp(k * ((p.x - w.ping.x) ** 2 + (p.y - w.ping.y) ** 2))), o));
      if (w.me) sight(w);
      rescale(w); w.next += wait(w);
    }
    rescale(w); return null;
  }
  // The ball came off a paddle, which everybody notices. push is how the paddle was moving.
  function hit(w, side, pad, push = 0) {
    const line = side ? RIGHT : LEFT, lost = !side && w.me;
    for (const B of w.beliefs) {
      if (B.g) {
        const { avg, row } = B.g.hit(side, lost ? B.q.map(q => [q.y, q.v]) : [[pad, push]]); B.like *= avg || 1e-6;
        if (lost) { const r = redraw(B.q, B.q.map(q => row.reduce((s, v, i) => Math.abs(api.Grid.yOf(i) - q.y) <= REACH ? s + v : s, 0))); if (r) B.q = r.out; }
        continue;
      }
      for (const p of B.p) p.at = fold(p.y + p.vy * (line - p.x) / p.vx);
      const at = B.p.map(p => p.at), fit = lost ? at.map(y => share(B.q.map(q => q.y), y)) : at.map(y => Math.abs(y - pad) <= REACH ? 1 : 0), ok = B.p.map((p, i) => fit[i] ? fit[i] * Math.exp(-.5 * ((line - p.x) / 12) ** 2) : 0);
      B.p.forEach((p, i) => { p.y = at[i]; delete p.at; });
      const avg = resample(B, ok, w.o);
      if (avg) B.like *= avg; else { B.like *= 1e-6; for (const p of B.p) { p.y = clamp(pad + (Math.random() * 2 - 1) * REACH, R, H - R); p.vx = (side ? 1 : -1) * w.o.speed; p.vy = 0; } }
      if (lost) B.q = B.p.map(p => { const q = meet(B, p); bounce(p, side, q.y, w.o, q.v); return q; });
      else for (const p of B.p) bounce(p, side, pad, w.o, push);
    }
    bounce(w.ball, side, pad, w.o, push); w.ball.y = clamp(w.ball.y, R, H - R); w.path = [[w.ball.x, w.ball.y]]; w.ping = null; rescale(w); w.next = w.t + wait(w);
  }

  // ---- looking ahead
  // Where each guess would reach the line it is heading for.
  function landings(w, B) {
    const right = w.ball.vx > 0;
    return B.p.map(p => {
      const q = shaky(p, w.o); let T = Math.max(0, ((right ? RIGHT : LEFT) - p.x) / p.vx), y = p.y, v = p.vy;
      if (!B.wind) return fold(y + v * T + q * Math.sqrt(T * T * T / 3) * gauss());
      while (T > 0) { const d = Math.min(T, .05); y += v * d + B.wind * d * d / 2; v += B.wind * d + q * Math.sqrt(d) * gauss(); if (y < R) { y = 2 * R - y; v = Math.abs(v); } else if (y > H - R) { y = 2 * (H - R) - y; v = -Math.abs(v); } T -= d; }
      return y;
    });
  }
  // A list of heights, or a density on the grid.
  const share = (ys, c) => {
    if (ys instanceof Float64Array) { const { h } = api.Grid; let n = 0; for (let i = 0; i < ys.length; i++) n += ys[i] * clamp((REACH - Math.abs(R + (i + .5) * h - c)) / h + .5, 0, 1); return Math.min(1, n); }
     let n = 0; for (const y of ys) if (Math.abs(y - c) <= REACH) n++; return n / ys.length; };
  // Forecast for the paddle the ball is heading for: one list of landing heights for each belief still in play.
  const forecast = w => w.beliefs.filter(b => b.on).map(b => ({ wind: b.wind, ys: b.g ? b.g.land() : landings(w, b) }));
  // The same when the paddle is unknown too: let each guess at it run on until the ball arrives, still steering for the target.
  function chanceLost(w, target) {
    const v = w.beliefs.filter(b => b.on).map(B => {
      const ys = B.g ? B.g.land() : landings(w, B), T = B.g ? B.g.meanT() : B.p.reduce((s, p) => s + Math.max(0, (LEFT - p.x) / p.vx), 0) / N, qs = B.q.map(q => ({ ...q }));
      for (let t = T; t > 0; t -= .05) for (const q of qs) slide(q, target, w.o.grip, Math.min(t, .05));
      const at = qs.map(q => q.y); return B.g ? ys.reduce((s, p, i) => s + p * share(at, api.Grid.yOf(i)), 0) : ys.reduce((s, y) => s + share(at, y), 0) / N;
    });
    return [Math.min(...v), Math.max(...v)];
  }
  // The lowest and highest chance, over the beliefs, that a paddle held at c returns the ball.
  const chance = (f, c) => { const v = f.map(b => share(b.ys, c)); return [Math.min(...v), Math.max(...v)]; };
  // The paddle position with the best chance, judged by the worst belief when there are several.
  function best(f) {
    let top = -1, cs = [];
    for (let c = HALF; c <= H - HALF; c += 6) { const v = chance(f, c)[0]; if (v > top + .004) { top = v; cs = [c]; } else if (v > top - .004 && c - cs[cs.length - 1] <= 6) cs.push(c); }
    return top <= 0 ? mean(f) : (cs[0] + cs[cs.length - 1]) / 2;
  }
  const mean = f => { if (f[0].ys instanceof Float64Array) return f.reduce((s, b) => s + b.ys.reduce((c, p, i) => c + p * api.Grid.yOf(i), 0), 0) / f.length; const a = f.flatMap(b => b.ys); return a.reduce((s, y) => s + y, 0) / a.length; };
  const toward = (p, target, step) => clamp(p + clamp(target - p, -step, step), HALF, H - HALF);

  // ---- experiment: the same shots, received in four different ways
  const WAYS = ['Chase the latest ping', 'Aim at the average landing spot', 'Aim where a return is most likely', 'See the real ball'];
  function shot(o, pace) {
    const from = HALF + Math.random() * (H - 2 * HALF), w = serve(o, 1), pads = WAYS.map(() => H / 2);
    // Start with a hit from the far paddle.
    for (const b of [w.ball, ...w.beliefs.flatMap(B => B.p)]) { b.x = LEFT; b.y = clamp(from + (Math.random() * 2 - 1) * REACH, R, H - R); b.vx = -Math.abs(b.vx); bounce(b, 0, from, o); }
    let aim = pads.slice(), n = 0;
    for (;;) {
      const e = tick(w); if (e) return pads.map(p => Math.abs(e.y - p) <= REACH);
      if (n++ % 6 === 0) { const f = forecast(w), T = (RIGHT - w.ball.x) / w.ball.vx; aim = [w.ping ? w.ping.y : H / 2, mean(f), best(f), w.wind ? landings(w, { wind: w.wind, p: Array(24).fill(w.ball) }).reduce((s, y) => s + y / 24, 0) : fold(w.ball.y + w.ball.vy * T)]; }
      for (let i = 0; i < pads.length; i++) pads[i] = toward(pads[i], aim[i], pace * DT);
    }
  }
  const api = { W, H, LEFT, RIGHT, HALF, REACH, R, DT, N, WAYS, serve, tick, hit, forecast, chance, chanceLost, equip, steer, best, mean, toward, shot, clamp, faster, calm, lean, pushing }; return api;
})();
if (typeof module !== 'undefined') module.exports = Pong;
