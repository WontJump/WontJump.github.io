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
  function move(b, wind, wobble) {
    b.vy += wind * DT + wobble * Math.sqrt(DT) * gauss();
    b.x += b.vx * DT; b.y += b.vy * DT;
    if (b.y < R) { b.y = 2 * R - b.y; b.vy = -b.vy; } else if (b.y > H - R) { b.y = 2 * (H - R) - b.y; b.vy = -b.vy; }
  }
  function launch(b, dir, o) {
    const a = (Math.random() * 2 - 1) * 42 * DEG, s = o.speed * (1 + .05 * gauss());
    b.x = W / 2; b.y = H / 2; b.vx = dir * s * Math.cos(a); b.vy = s * Math.sin(a);
  }
  function bounce(b, side, pad, o) {
    const s = Math.min(Math.hypot(b.vx, b.vy) * 1.03, o.speed * 1.5), a = (clamp((b.y - pad) / REACH, -1, 1) * 38 + 7 * gauss()) * DEG;
    b.x = side ? RIGHT : LEFT; b.vx = (side ? -1 : 1) * s * Math.cos(a); b.vy = s * Math.sin(a);
  }

  // ---- beliefs
  // Move a copied guess slightly, so that copies do not sit on top of each other.
  const nudge = p => { p.x = clamp(p.x + 2 * gauss(), LEFT + .1, RIGHT - .1); p.y = clamp(p.y + 2 * gauss(), R, H - R); p.vx += 1.5 * gauss(); p.vy += 2.5 * gauss(); return p; };
  // Draw a new set of guesses in proportion to their weights. Returns the average weight, or 0 if none fit.
  function resample(B, w) {
    let sum = 0; for (const v of w) sum += v;
    if (!(sum > 1e-200)) return 0;
    const out = [], step = sum / N; let u = Math.random() * step, c = w[0], i = 0;
    for (let n = 0; n < N; n++, u += step) { while (u > c && i < N - 1) c += w[++i]; const p = B.p[i]; out.push({ x: p.x, y: p.y, vx: p.vx, vy: p.vy }); }
    B.p = out.map(nudge); return sum / N;
  }
  // Rarely, no guess fits the evidence. Then start again from a fresh ping.
  function restart(w, B) {
    const q = w.ball, dir = Math.sign(w.ball.vx), s = w.o.speed;
    B.p = B.p.map(() => { const a = (Math.random() * 2 - 1) * 42 * DEG; return { x: clamp(q.x + w.o.fog * gauss(), LEFT + 1, RIGHT - 1), y: clamp(q.y + w.o.fog * gauss(), R, H - R), vx: dir * s * Math.cos(a), vy: s * Math.sin(a) }; });
  }
  const settle = (w, B, avg) => { if (avg) B.like *= avg; else { B.like *= 1e-6; restart(w, B); } };
  function rescale(w) { const m = Math.max(...w.beliefs.map(b => b.like)) || 1; for (const b of w.beliefs) { b.like = Math.max(b.like / m, 1e-30); b.on = b.like > .02; } }

  // o: { speed, fog, gap, wobble, wind }. fog is the ping's error, gap the time between pings.
  function serve(o, dir) {
    const winds = o.wind ? [-o.wind, 0, o.wind] : [0], ball = {};
    launch(ball, dir, o);
    return { o, ball, wind: winds[Math.floor(Math.random() * winds.length)], t: 0, next: o.gap, ping: null, path: [[ball.x, ball.y]],
      beliefs: winds.map(wind => ({ wind, like: 1, on: true, p: Array.from({ length: N }, () => { const p = {}; launch(p, dir, o); return p; }) })) };
  }
  // Advance by one tick. Returns { side, y } when the ball reaches a paddle's line, otherwise null.
  function tick(w) {
    const o = w.o, b = w.ball; w.t += DT;
    move(b, w.wind, o.wobble); w.path.push([b.x, b.y]);
    for (const B of w.beliefs) for (const p of B.p) move(p, B.wind, o.wobble);
    if (b.x <= LEFT || b.x >= RIGHT) return { side: b.x >= RIGHT ? 1 : 0, y: b.y };
    // Silence is evidence too: a guess that has already reached a paddle must be wrong.
    for (const B of w.beliefs) {
      const live = B.p.filter(p => p.x > LEFT && p.x < RIGHT), n = live.length; if (n === N) continue;
      if (n) while (live.length < N) live.push(nudge({ ...live[Math.floor(Math.random() * n)] }));
      if (n) B.p = live;
      settle(w, B, n / N);
    }
    if (w.t >= w.next) {
      w.next += o.gap; w.ping = { x: b.x + o.fog * gauss(), y: b.y + o.fog * gauss(), t: w.t };
      const k = -.5 / (o.fog * o.fog + 1);
      for (const B of w.beliefs) settle(w, B, resample(B, B.p.map(p => Math.exp(k * ((p.x - w.ping.x) ** 2 + (p.y - w.ping.y) ** 2)))));
    }
    rescale(w); return null;
  }
  // The ball came off a paddle, which everybody notices.
  function hit(w, side, pad) {
    const line = side ? RIGHT : LEFT;
    for (const B of w.beliefs) {
      for (const p of B.p) p.at = fold(p.y + p.vy * (line - p.x) / p.vx);
      const at = B.p.map(p => p.at), ok = B.p.map((p, i) => Math.abs(at[i] - pad) <= REACH ? Math.exp(-.5 * ((line - p.x) / 12) ** 2) : 0);
      B.p.forEach((p, i) => p.y = at[i]);
      const avg = resample(B, ok);
      if (avg) B.like *= avg; else { B.like *= 1e-6; for (const p of B.p) { p.y = clamp(pad + (Math.random() * 2 - 1) * REACH, R, H - R); p.vx = (side ? 1 : -1) * w.o.speed; p.vy = 0; } }
      for (const p of B.p) bounce(p, side, pad, w.o);
    }
    bounce(w.ball, side, pad, w.o); w.ball.y = clamp(w.ball.y, R, H - R); w.path = [[w.ball.x, w.ball.y]]; w.ping = null; w.next = w.t + w.o.gap; rescale(w);
  }

  // ---- looking ahead
  // Where each guess would reach the line it is heading for.
  function landings(w, B) {
    const q = w.o.wobble, right = w.ball.vx > 0;
    return B.p.map(p => {
      let T = Math.max(0, ((right ? RIGHT : LEFT) - p.x) / p.vx), y = p.y, v = p.vy;
      if (!B.wind) return fold(y + v * T + q * Math.sqrt(T * T * T / 3) * gauss());
      while (T > 0) { const d = Math.min(T, .05); y += v * d + B.wind * d * d / 2; v += B.wind * d + q * Math.sqrt(d) * gauss(); if (y < R) { y = 2 * R - y; v = Math.abs(v); } else if (y > H - R) { y = 2 * (H - R) - y; v = -Math.abs(v); } T -= d; }
      return y;
    });
  }
  const share = (ys, c) => { let n = 0; for (const y of ys) if (Math.abs(y - c) <= REACH) n++; return n / ys.length; };
  // Forecast for the paddle the ball is heading for: one list of landing heights for each belief still in play.
  const forecast = w => w.beliefs.filter(b => b.on).map(b => ({ wind: b.wind, ys: landings(w, b) }));
  // The lowest and highest chance, over the beliefs, that a paddle held at c returns the ball.
  const chance = (f, c) => { const v = f.map(b => share(b.ys, c)); return [Math.min(...v), Math.max(...v)]; };
  // The paddle position with the best chance, judged by the worst belief when there are several.
  function best(f) {
    let top = -1, cs = [];
    for (let c = HALF; c <= H - HALF; c += 6) { const v = chance(f, c)[0]; if (v > top + .004) { top = v; cs = [c]; } else if (v > top - .004 && c - cs[cs.length - 1] <= 6) cs.push(c); }
    return top <= 0 ? mean(f) : (cs[0] + cs[cs.length - 1]) / 2;
  }
  const mean = f => { const a = f.flatMap(b => b.ys); return a.reduce((s, y) => s + y, 0) / a.length; };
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
  return { W, H, LEFT, RIGHT, HALF, REACH, R, DT, N, WAYS, serve, tick, hit, forecast, chance, best, mean, toward, shot, clamp };
})();
if (typeof module !== 'undefined') module.exports = Pong;
