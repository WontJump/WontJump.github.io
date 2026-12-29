// The small court on the homepage: two computers playing Cloud Pong.
{
const { W, H, LEFT, RIGHT, HALF, REACH, R, DT } = Pong, cv = Home.canvas(), ctx = cv.getContext('2d');
const o = { speed: 300, fog: 26, gap: .55, wobble: 55, wind: 0 };
let w, pads = [H / 2, H / 2], aim = [H / 2, H / 2], push = [0, 0], score = [0, 0], dir = 1, n = 0, rest = 0, flash = null, acc = 0;
let pulse = true; try { pulse = localStorage.getItem('pong-pulse') !== 'off'; } catch (_) {}
const serve = () => { if (Math.max(...score) >= 7) score = [0, 0]; w = Pong.serve(o, dir); dir = -dir; n = 0; };
function tick() {
  if (rest > 0) { if ((rest -= DT) <= 0) serve(); return; }
  const e = Pong.tick(w);
  if (e) {
    if (Math.abs(e.y - pads[e.side]) > REACH) { score[1 - e.side]++; rest = 1.6; return; }
    flash = { side: e.side, y: e.y, t: 1 }; Pong.hit(w, e.side, pads[e.side], push[e.side]);
  }
  if (n++ % 6 === 0) { const s = w.ball.vx > 0 ? 1 : 0; aim[1 - s] = H / 2; aim[s] = Pong.best(Pong.forecast(w)); }
  const was = pads; pads = pads.map((p, i) => Pong.toward(p, aim[i], 330 * DT)); push = pads.map((p, i) => Pong.pushing(push[i], p - was[i], DT));
  if (flash && (flash.t -= DT * 2.5) <= 0) flash = null;
}
function draw() {
  const K = cv.width / W, disc = (x, y, r) => { ctx.beginPath(); ctx.arc(x * K, y * K, r * K, 0, 7); }, small = cv.clientWidth < 450 ? 1.4 : 1;
  ctx.globalAlpha = 1; ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, cv.width, cv.height);
  ctx.strokeStyle = '#ccc'; ctx.lineWidth = 2 * K; ctx.setLineDash([9 * K, 11 * K]); ctx.beginPath(); ctx.moveTo(W / 2 * K, 0); ctx.lineTo(W / 2 * K, H * K); ctx.stroke(); ctx.setLineDash([]);
  ctx.fillStyle = '#bbb'; ctx.font = `bold ${46 * K * small}px "Helvetica Neue",Helvetica,Arial,sans-serif`; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  score.forEach((s, i) => ctx.fillText(s, (W / 2 + (i ? 50 : -50) * small) * K, 42 * small * K));
  ctx.fillStyle = '#1a3fa8'; ctx.globalAlpha = rest > 0 ? .07 : .2; for (const p of w.beliefs[0].p) { disc(p.x, p.y, 5 * small); ctx.fill(); }
  ctx.strokeStyle = '#111'; ctx.lineWidth = 2 * K * small;
  if (rest > 0) { ctx.globalAlpha = 1; ctx.beginPath(); w.path.forEach((q, i) => ctx[i ? 'lineTo' : 'moveTo'](q[0] * K, q[1] * K)); ctx.stroke(); ctx.fillStyle = '#111'; disc(w.ball.x, w.ball.y, R); ctx.fill(); }
  else if (pulse && w.ping && w.t - w.ping.t < .5) { const a = (w.t - w.ping.t) / .5; ctx.globalAlpha = 1 - a; disc(w.ping.x, w.ping.y, 10 + 26 * a); ctx.stroke(); }
  if (pulse && flash) { ctx.globalAlpha = flash.t; disc(flash.side ? RIGHT : LEFT, flash.y, 8 + 22 * (1 - flash.t)); ctx.stroke(); }
  ctx.globalAlpha = 1; ctx.fillStyle = '#222'; pads.forEach((p, i) => ctx.fillRect((i ? RIGHT + 4 : LEFT - 14) * K, (p - HALF) * K, 10 * K, 2 * HALF * K));
}
serve(); for (let i = 0; i < 45; i++) tick();
Home.run({ draw, tick(dt) { acc += dt; while (acc >= DT) { acc -= DT; tick(); } }, resize(w, h, d) { cv.width = Math.round(w * d); cv.height = Math.round(h * d); } });
}
