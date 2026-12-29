// Cloud Pong without guesses: the probability of every possible state of the ball, worked out on a grid.
// Between two bounces the ball starts from a known line and its speed across the court never changes, so where it is
// across the court is x = x0 + u t. That leaves three unknowns: u (speed across), v (speed up or down) and y (height).
// F holds the density of (u, v, y), one slice for each u. Time moves it along y and spreads it along v, and evidence multiplies it.
{
const { H, LEFT, RIGHT, REACH, R, DT, clamp, faster, calm, lean } = Pong, DEG = Math.PI / 180;
const NU = 28, NV = 96, NY = 88, S = NV * NY, h = (H - 2 * R) / NY, PAD = NY, EVERY = 5;
const yOf = i => R + (i + .5) * h, A = 89, AN = Array.from({ length: A }, (_, i) => (i - 44) * 1.5 * DEG), COS = AN.map(Math.cos), SIN = AN.map(Math.sin);
const line = new Float32Array(NY + 2 * PAD), tmp = new Float32Array(S);
// Cubic weights for reading a row at a fraction f of the way from one cell to the next.
const cubic = f => [-f * (f - 1) * (f - 2) / 6, (f + 1) * (f - 1) * (f - 2) / 2, -(f + 1) * f * (f - 2) / 2, (f + 1) * f * (f - 1) / 6];

class Grid {
  constructor(o, wind, dir) {
    this.o = o; this.wind = wind; this.q = Math.max(o.wobble, 10); // a perfectly steady ball would be too sharp for the grid
    const s = o.speed; this.fresh(400, dir, s * .8 * Math.cos(42 * DEG), s * 1.2, s * 1.2 * Math.sin(42 * DEG));
    const yw = Float64Array.from({ length: NY }, (_, i) => Math.exp(-.5 * ((yOf(i) - H / 2) / h) ** 2)), t = yw.reduce((a, b) => a + b);
    for (let a = 0; a < 169; a++) for (let k = -16; k <= 16; k++) this.drop(s * (1 + .0125 * k), (a - 84) * .5 * DEG, Math.exp(-.5 * (k / 4) ** 2), yw, t);
    this.weigh(true);
  }
  // Start an empty grid at a line, for speeds across between lo and hi and speeds up or down below top.
  fresh(x0, dir, lo, hi, top) {
    this.x0 = x0; this.dir = dir; this.lo = lo; this.du = (hi - lo) / (NU - 1); this.t = 0; this.pend = 0; this.lag = 0; this.ks = {};
    this.dv = 2 * (top + 2.5 * this.q + 2 * Math.abs(this.wind)) / (NV - 1); this.F = new Float32Array(NU * S); this.m = new Float64Array(NU);
  }
  v(j) { return (j - (NV - 1) / 2) * this.dv; }
  u(s) { return this.lo + s * this.du; }
  // Add some probability at one speed and angle, over all heights at once, shared between the nearest cells.
  drop(speed, angle, w, yw, total) {
    const a = clamp((speed * Math.cos(angle) - this.lo) / this.du, 0, NU - 1.001), b = clamp(speed * Math.sin(angle) / this.dv + (NV - 1) / 2, 0, NV - 1.001), s = Math.floor(a), j = Math.floor(b), F = this.F;
    for (let p = 0; p < 2; p++) for (let r = 0; r < 2; r++) { const k = w / total * (p ? a - s : 1 - a + s) * (r ? b - j : 1 - b + j); if (k) { const n = (s + p) * S + (j + r) * NY; for (let i = 0; i < NY; i++) F[n + i] += k * yw[i]; } }
  }
  // Work out how much probability each slice holds. The total since the last call is the evidence.
  weigh(unit) {
    this.next = null;
    const F = this.F; for (let s = 0; s < NU; s++) { let c = 0; for (let n = s * S, e = n + S; n < e; n++) c += F[n]; this.m[s] = c; }
    this.E = this.total(); if (unit && this.E > 0) { const k = 1 / this.E; for (let n = 0; n < F.length; n++) F[n] *= k; for (let s = 0; s < NU; s++) this.m[s] *= k; this.E = 1; }
    return this.E;
  }
  // The share of a slice that has not reached the paddle yet. Silence rules out the rest.
  here(s) { return this.t <= 0 ? 1 : clamp((this.far() / this.t - this.u(s)) / this.du + .5, 0, 1); }
  far() { return this.dir > 0 ? RIGHT - this.x0 : this.x0 - LEFT; }
  total() { let c = 0; for (let s = 0; s < NU; s++) c += this.m[s] * this.here(s); return c * this.du; }

  // ---- time
  // Move every height by v dt. The walls are mirrors, so a row runs on into the row with the opposite speed.
  slide(a, p, b, q, dt) {
    for (let j = 0; j < NV; j++) {
      const from = p + j * NY, back = p + (NV - 1 - j) * NY, at = q + j * NY, d = -this.v(j) * dt / h, k = Math.floor(d), [c0, c1, c2, c3] = cubic(d - k), reach = Math.min(PAD, Math.abs(k) + 4);
      for (let i = 0; i < NY; i++) line[PAD + i] = a[from + i];
      for (let i = 0; i < reach; i++) { line[PAD - 1 - i] = a[back + i]; line[PAD + NY + i] = a[back + NY - 1 - i]; }
      for (let i = 0, n = PAD + k - 1; i < NY; i++, n++) { const z = c0 * line[n] + c1 * line[n + 1] + c2 * line[n + 2] + c3 * line[n + 3]; b[at + i] = z > 0 ? z : 0; }
    }
  }
  // Spread along v by the wobble, and push by the wind. part is the share of the wobble that is left, in steps of 1/32.
  kernel(dt, part = 32) {
    const id = Math.round(dt * 1e5) * 33 + part; if (this.ks[id]) return this.ks[id];
    const sd = Math.max(10, this.q * part / 32) * Math.sqrt(dt) / this.dv, mu = this.wind * dt / this.dv, k = []; let lo;
    if (sd >= .8) { const r = Math.ceil(3.3 * sd); lo = Math.round(mu) - r; for (let i = 0; i <= 2 * r; i++) k.push(Math.exp(-.5 * ((lo + i - mu) / sd) ** 2)); }
    else { const f = Math.floor(mu), c = cubic(mu - f).map((_, i, a) => a[i]), e = sd * sd / 2; lo = f - 2; for (let i = 0; i < 6; i++) k.push(e * (c[i] || 0) + (1 - 2 * e) * (c[i - 1] || 0) + e * (c[i - 2] || 0)); }
    const t = k.reduce((x, y) => x + y); return this.ks[id] = { lo, k: k.map(x => x / t) };
  }
  spread(a, b, q, dt, u) {
    b.fill(0, q, q + S);
    if (this.o.calm) { // the wobble depends on the speed, so each row spreads by its own amount
      for (let j = 0; j < NV; j++) {
        const { lo, k } = this.kernel(dt, Math.round(32 * calm(Math.hypot(u, this.v(j)), this.o))), x = j * NY;
        for (let n = Math.max(0, -j - lo), end = Math.min(k.length, NV - j - lo); n < end; n++) { const w = k[n], y = q + (j + lo + n) * NY; for (let i = 0; i < NY; i++) b[y + i] += w * a[x + i]; }
      }
      for (let n = q, e = q + S; n < e; n++) if (b[n] < 0) b[n] = 0;
      return;
    }
    const { lo, k } = this.kernel(dt);
    // Three rows at a time, which is faster than one.
    for (let j = 0; j < NV; j++) {
      const y = q + j * NY, end = Math.min(k.length, j - lo + 1); let n = Math.max(0, j - lo - NV + 1);
      for (; n + 2 < end; n += 3) { const w0 = k[n], w1 = k[n + 1], w2 = k[n + 2], x = (j - lo - n) * NY; for (let i = 0; i < NY; i++) b[y + i] += w0 * a[x + i] + w1 * a[x - NY + i] + w2 * a[x - 2 * NY + i]; }
      for (; n < end; n++) { const w = k[n], x = (j - lo - n) * NY; for (let i = 0; i < NY; i++) b[y + i] += w * a[x + i]; }
    }
    for (let n = q, e = q + S; n < e; n++) if (b[n] < 0) b[n] = 0;
  }
  each(f) { const top = Math.max(...this.m) * 1e-7; for (let s = 0; s < NU; s++) if (this.m[s] > top) { f(s * S); let c = 0; for (let n = s * S, e = n + S; n < e; n++) c += this.F[n]; const k = this.m[s] / (c || 1); for (let n = s * S, e = n + S; n < e; n++) this.F[n] *= k; } }
  // Half of each move is held back until the next one, so that moving and spreading alternate evenly.
  step() {
    const dt = this.lag * DT, d = this.pend + dt / 2; if (!this.lag) return;
    this.each(n => { this.slide(this.F, n, tmp, 0, d); this.spread(tmp, this.F, n, dt, this.u(n / S)); }); this.pend = dt / 2; this.lag = 0;
  }
  flush() { this.step(); if (this.pend) { this.each(n => { this.slide(this.F, n, tmp, 0, this.pend); this.F.set(tmp, n); }); this.pend = 0; } }
  // One tick. Returns the evidence in the ball not having reached the paddle.
  tick() { this.t += DT; if (++this.lag >= EVERY) this.step(); const e = this.total(), r = e / this.E; this.E = e; return r; }

  // ---- evidence
  // Use the same number of slices on a narrower range of u.
  zoom(lo, hi) {
    const du = (hi - lo) / (NU - 1), F = new Float32Array(NU * S);
    for (let s = 0; s < NU; s++) { const a = clamp((lo + s * du - this.lo) / this.du, 0, NU - 1.0001), k = Math.floor(a), f = a - k, n = s * S, p = k * S; for (let i = 0; i < S; i++) F[n + i] = (1 - f) * this.F[p + i] + f * this.F[p + S + i]; }
    this.F = F; this.lo = lo; this.du = du;
  }
  // Bayes' rule for a ping: multiply by how well each state explains it. Returns the evidence.
  ping(x, y) {
    this.flush(); const was = this.E, fog = this.o.fog, k = -.5 / (fog * fog + 1), z = this.dir * (x - this.x0), wide = 4.5 * fog / this.t, hi0 = this.u(NU - 1), end = this.far() / this.t;
    const lo = Math.max(this.lo, z / this.t - wide), hi = Math.min(hi0, z / this.t + wide, end + this.du / 2); if (hi - lo > 1 && hi - lo < .97 * (hi0 - this.lo)) this.zoom(lo, hi);
    const wy = Array.from({ length: NY }, (_, i) => Math.exp(k * (yOf(i) - y) ** 2)), F = this.F;
    for (let s = 0, n = 0; s < NU; s++) { const wu = Math.exp(k * (this.u(s) * this.t - z) ** 2); for (let j = 0; j < NV; j++) for (let i = 0; i < NY; i++, n++) F[n] *= wu * wy[i]; }
    const e = this.weigh(); if (!(e > was * 1e-25)) return 0;
    const top = Math.max(...this.m) * 1e-5; let a = 0, b = NU - 1; while (this.m[a] < top) a++; while (this.m[b] < top) b--;
    if (b - a < NU * .6) this.zoom(this.u(Math.max(0, a - 1)), this.u(Math.min(NU - 1, b + 1)));
    this.weigh(true); return e / was;
  }
  // The ball met a paddle. The time says exactly how fast it was crossing. Its height must be on the paddle, whose place may
  // itself be uncertain: pads is a list of equally likely [height, push]. Returns the evidence and the new density of the height.
  hit(side, pads) {
    this.flush(); const was = this.E, u = this.far() / (this.t - DT / 2), a = clamp((u - this.lo) / this.du, 0, NU - 1.0001), s = Math.floor(a), f = a - s, G = new Float64Array(S);
    for (let i = 0; i < S; i++) G[i] = (1 - f) * this.F[s * S + i] + f * this.F[(s + 1) * S + i];
    const bins = new Map(), many = pads.length > 1; for (let [p, push] of pads) { if (many) { p = Math.round(p / 4) * 4; push = Math.round(push * 2) / 2; } const k = p + ' ' + push, b = bins.get(k); if (b) b[2] += 1 / pads.length; else bins.set(k, [p, push, 1 / pads.length]); }
    // The angle and the speed it leaves at depend on where it met the paddle and how the paddle was moving. So each height has a
    // list of [how far from the middle of the paddle, from -1 to 1, how likely, push]. That is one entry if the paddle is known, and more if not.
    const turn = [], row = new Float64Array(NY); let e = 0, big = 0;
    for (let i = 0; i < NY; i++) {
      const ways = new Map(); let fit = 0;
      for (const [p, push, share] of bins.values()) { const on = clamp((REACH - Math.abs(yOf(i) - p)) / h + .5, 0, 1) * share; if (!on) continue; fit += on; const at = clamp((yOf(i) - p) / REACH, -1, 1), key = Math.round(at * (many ? 4 : 0)) + 9 * push, was = ways.get(key) || [0, 0]; ways.set(key, [was[0] + on * at, was[1] + on, push]); }
      turn.push([...ways.values()].map(([at, on, push]) => [at / on, on, push])); if (fit) for (let j = 0; j < NV; j++) { const g = G[j * NY + i] * fit; row[i] += g; e += g; if (g > big) big = g; }
    }
    const ok = e > was * 1e-25 && big > 0, old = this.dv, vs = j => (j - (NV - 1) / 2) * old, speed = (v, off, by = 0) => faster(Math.hypot(u, v), off, this.o, by);
    if (!ok) { G.fill(0); for (let i = 0; i < NY; i++) if (turn[i].length) for (let j = NV / 2 - 4; j < NV / 2 + 4; j++) G[j * NY + i] = big = row[i] = 1; }
    let far = 0; for (let j = 0; j < NV; j++) for (let i = 0; i < NY; i++) if (row[i] && G[j * NY + i] > big * 1e-5) far = Math.max(far, Math.abs(vs(j)));
    let most = 0, hard = 0; turn.forEach((t, i) => { if (row[i]) for (const [at, , push] of t) { most = Math.max(most, Math.abs(at)); hard = Math.max(hard, Math.abs(push)); } });
    const max = speed(far, most, hard), tiny = big * (many ? 1e-6 : 1e-9); this.fresh(side ? RIGHT : LEFT, side ? -1 : 1, speed(0, 0, -hard) * Math.cos(66 * DEG), max * 1.01, max * Math.sin(60 * DEG));
    // The weight of each angle, around the one the paddle gives. part is the share of the scatter that is left.
    const fan = (at, part) => { let t = 0; const g = AN.map(x => { const z = Math.exp(-.5 * ((x - at * 38 * DEG) / (7 * part * DEG)) ** 2); t += z; return z; }); return g.map(z => z / t); };
    for (let i = 0; i < NY; i++) if (row[i]) for (const [at, on, push] of turn[i]) {
      // If the paddle was still, up and down give the same speed, so take them together.
      const fans = {};
      for (let j = 0; j < (push ? NV : NV / 2); j++) {
        const g = (G[j * NY + i] + (push ? 0 : G[(NV - 1 - j) * NY + i])) * on, s = speed(vs(j), Math.abs(at), lean(push, vs(j))); if (!(g > tiny)) continue;
        const part = Math.round(32 * calm(s, this.o)) / 32, w = fans[part] || (fans[part] = fan(at, part));
        // The same as drop, for one height.
        for (let n = 0; n < A; n++) {
          const z = g * w[n]; if (!(z > tiny)) continue;
          const a = clamp((s * COS[n] - this.lo) / this.du, 0, NU - 1.001), b = clamp(s * SIN[n] / this.dv + (NV - 1) / 2, 0, NV - 1.001), p = a | 0, r = b | 0, x = a - p, y = b - r, at = p * S + r * NY + i, F = this.F;
          F[at] += z * (1 - x) * (1 - y); F[at + NY] += z * (1 - x) * y; F[at + S] += z * x * (1 - y); F[at + S + NY] += z * x * y;
        }
      }
    }
    this.weigh(true); return { avg: ok ? e / was : 0, row };
  }
  // Rarely, the evidence rules out the whole grid. Then start again near the truth, as blurred as a fresh ping.
  restart(b, noise) {
    const o = this.o, u = Math.abs(b.x + noise[0] - this.x0) / this.t, w = Math.max(o.fog / this.t, 5); this.pend = this.lag = 0; this.lo = Math.max(20, u - 3 * w); this.du = 6 * w / (NU - 1);
    for (let s = 0, n = 0; s < NU; s++) for (let j = 0; j < NV; j++) for (let i = 0; i < NY; i++, n++) this.F[n] = Math.exp(-.5 * (((this.u(s) - u) / w) ** 2 + ((yOf(i) - b.y - noise[1]) / Math.max(o.fog, h)) ** 2 + (this.v(j) / (o.speed * .5)) ** 2));
    this.weigh(true);
  }

  // ---- looking
  // The density of the height at which the ball reaches its line. The slowest slices travel longest, so start with them and pick up the others on the way.
  // Until there is new evidence the answer stays the same, so keep it.
  land() {
    if (this.next && Math.abs(this.E / this.nextE - 1) < .03) return this.next;
    let a = new Float32Array(S), b = new Float32Array(S), held = 0, mass = 0, mean = 0; const late = this.pend + this.lag * DT, T = s => Math.max(0, this.far() / this.u(s) - this.t), top = Math.max(...this.m) * 1e-6;
    const go = dt => { const n = Math.ceil(dt / .09 - 1e-6); for (let i = 0; i < n; i++) { this.slide(a, 0, tmp, 0, held + dt / n / 2); this.spread(tmp, b, 0, dt / n, mean); [a, b] = [b, a]; held = dt / n / 2; } };
    let now = null;
    for (let s = 0; s < NU; s++) {
      const c = this.here(s), left = T(s) + late; if (!c || this.m[s] <= top) continue;
      if (now === null) now = left; else if (now - left > .06) { go(now - left); now = left; }
      mass += c * this.m[s]; mean += (this.u(s) - mean) * c * this.m[s] / mass; // the slices picked up so far share their average speed across
      // This slice is due to land a little sooner than the others here. Set it back to match.
      this.slide(this.F, s * S, b, 0, left - now - held); for (let i = 0; i < S; i++) a[i] += c * b[i];
    }
    if (now) go(now);
    this.slide(a, 0, b, 0, held); const d = new Float64Array(NY); let t = 0; for (let n = 0; n < S; n++) { d[n % NY] += b[n]; t += b[n]; }
    for (let i = 0; i < NY; i++) d[i] /= t || 1; this.nextE = this.E; return this.next = d;
  }
  // The average speed.
  pace() { let c = 0, t = 0; for (let s = 0, n = 0; s < NU; s++) { const k = this.here(s), u = this.u(s); for (let j = 0; j < NV; j++) { let m = 0; for (let i = 0; i < NY; i++, n++) m += this.F[n]; c += k * m; t += k * m * Math.hypot(u, this.v(j)); } } return t / (c || 1); }
  meanT() { let c = 0, t = 0; for (let s = 0; s < NU; s++) { const w = this.m[s] * this.here(s); c += w; t += w * Math.max(0, this.far() / this.u(s) - this.t); } return t / (c || 1); }
  // The density of the height in each slice at this moment.
  heights() {
    const M = new Float64Array(NU * NY), d = this.pend + this.lag * DT, top = Math.max(...this.m) * 1e-6;
    for (let s = 0; s < NU; s++) {
      const c = this.here(s); if (!c || this.m[s] < top) continue;
      for (let j = 0; j < NV; j++) { const x = this.v(j) * d / h, k = Math.floor(x), f = x - k, n = s * S + j * NY; for (let i = 0; i < NY; i++) { const g = c * this.F[n + i]; if (g < 1e-14) continue; let p = i + k, q = p + 1; if (p < 0) p = -1 - p; else if (p >= NY) p = 2 * NY - 1 - p; if (q < 0) q = -1 - q; else if (q >= NY) q = 2 * NY - 1 - q; M[s * NY + p] += (1 - f) * g; M[s * NY + q] += f * g; } }
    }
    return M;
  }
  // The cloud over the court, in cells of CELL by h, blurred by the size of the ball.
  image() {
    const M = this.heights(), w = Grid.COLS, n = Grid.ROWS, a = new Float32Array(w * n), b = new Float32Array(w * n), gap = this.du * this.t / Grid.CELL, sub = Math.max(1, Math.ceil(gap * 2));
    for (let s = 0; s < NU - 1; s++) for (let k = 0; k < sub; k++) {
      const f = (k + .5) / sub, x = (this.x0 + this.dir * (this.u(s) + f * this.du) * this.t) / Grid.CELL - .5, c = clamp(Math.floor(x), 0, w - 2), g = clamp(x - c, 0, 1);
      for (let i = 0; i < NY; i++) { const z = ((1 - f) * M[s * NY + i] + f * M[(s + 1) * NY + i]) / sub; a[(i + 2) * w + c] += (1 - g) * z; a[(i + 2) * w + c + 1] += g * z; }
    }
    const soft = (p, q, d) => { for (let i = 0; i < p.length; i++) q[i] = .5 * p[i] + .25 * ((p[i - d] || 0) + (p[i + d] || 0)); };
    soft(a, b, 1); soft(b, a, 1); soft(a, b, w); return b;
  }
}
Object.assign(Grid, { CELL: 4, COLS: 200, ROWS: NY + 4, NY, h, yOf });
Pong.Grid = Grid;
if (typeof module !== 'undefined') module.exports = Grid;
}
