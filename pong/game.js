{
const { W, H, LEFT, RIGHT, HALF, R, DT, WAYS, clamp } = Pong, $ = i => document.getElementById(i), cv = $('cv'), ctx = cv.getContext('2d');
const o = { speed: 340, fog: 26, gap: .55, wobble: 55, wind: 0, grip: .65, calm: false, exact: false }, WIN = 7, COL = { '-1': '#1a3fa8', 0: '#555555', 1: '#d06a00' };
let tall = false, K = 1, state = 'idle', demo = false, w = null, pads = [H / 2, H / 2], aim = [H / 2, H / 2], push = [0, 0], score = [0, 0], dir = 1, left = 0, acc = 0, last = 0, ticks = 0, fc = null, flash = null, keys = {}, end = null;
const you = () => demo ? 'The left computer' : 'You', foe = () => demo ? 'the right computer' : 'the computer';

// ---- court: wide on computers, upright on phones with your paddle at the bottom
const pt = (x, y) => tall ? [y * K, (W - x) * K] : [x * K, y * K];
function fit() {
  tall = $('stage').parentElement.clientWidth < 560; $('stage').classList.toggle('tall', tall);
  const d = devicePixelRatio || 1; cv.width = Math.round(cv.clientWidth * d); cv.height = Math.round(cv.clientHeight * d); K = cv.width / (tall ? H : W); names(); draw();
}
const windName = s => s === 0 ? 'No wind' : (s < 0) ? (tall ? 'Wind to the left' : 'Wind upwards') : tall ? 'Wind to the right' : 'Wind downwards';
function names() {
  $('winds').hidden = !o.wind; if (!o.wind) return;
  $('winds').innerHTML = [-1, 0, 1].map(s => { const b = w && w.beliefs.length > 1 && w.beliefs[s + 1]; return `<span style="--c:${COL[s]}" class="${b && !b.on ? 'out' : ''}">${windName(s)}</span>`; }).join('');
}

// ---- one point
let lost = false;
function newPoint() { w = Pong.serve(o, dir); if (lost) Pong.equip(w, pads[0]); dir = -dir; fc = Pong.forecast(w); push = [0, 0]; end = null; flash = null; ticks = 0; names(); }
function tick() {
  const e = Pong.tick(w);
  if (e) {
    if (Math.abs(e.y - pads[e.side]) <= Pong.REACH) { flash = { side: e.side, y: e.y, t: 1 }; Pong.hit(w, e.side, pads[e.side], push[e.side]); fc = Pong.forecast(w); }
    else { score[1 - e.side]++; end = { side: e.side, y: e.y, by: Math.round(Math.abs(e.y - pads[e.side]) - Pong.REACH) }; state = 'shown'; left = 1.9; say(); return; }
  }
  if (ticks++ % 6 === 0) {
    fc = Pong.forecast(w); const s = w.ball.vx > 0 ? 1 : 0;
    // Computers know only the cloud and the pings. They wait in the middle when the ball is going away.
    aim[1 - s] = H / 2; aim[s] = $('foe').value === 'ping' && !(demo && s === 0) ? (w.ping ? w.ping.y : H / 2) : Pong.best(fc); say();
  }
  const key = (keys.down ? 1 : 0) - (keys.up ? 1 : 0), was = pads.slice(); if (key && !demo) aim0 = w.me ? clamp(aim0 + key * 600 * DT, HALF, H - HALF) : clamp(pads[0] + key * 60, 0, H);
  if (w.me) { Pong.steer(w, goal()); pads[0] = w.me.y; } else pads[0] = Pong.toward(pads[0], goal(), (demo ? 330 : 900) * DT);
  pads[1] = Pong.toward(pads[1], aim[1], 330 * DT);
  push = pads.map((p, i) => i || !w.me ? Pong.pushing(push[i], p - was[i], DT) : w.me.v);
  if (flash && (flash.t -= DT * 2.5) <= 0) flash = null;
}
let aim0 = H / 2;
const goal = () => clamp(demo ? aim[0] : aim0, HALF, H - HALF);
function say() {
  names();
  if (state === 'shown') { const m = end.by < 1 ? 'by a whisker' : `by ${end.by}`; $('odds').textContent = end.side ? `${demo ? 'The right computer' : 'The computer'} missed ${m}. The line shows where the ball really went.` : `${you()} missed ${m}. The line shows where the ball really went${w.me ? ', and the outline is where the paddle really was' : ''}.`; return; }
  const s = w.ball.vx > 0 ? 1 : 0;
  if (s && !demo) { $('odds').textContent = 'The ball is on its way to the computer.'; return; }
  const [a, b] = (w.me && !s ? Pong.chanceLost(w, goal()) : Pong.chance(fc, pads[s])).map(v => Math.round(v * 100)), who = demo ? `${s ? 'Right' : 'Left'} computer’s chance of a return` : w.me ? 'Chance of a return if you keep steering there' : 'Chance of a return if you stay there';
  $('odds').textContent = `${who}: ${a === b ? a + '%' : `between ${a}% and ${b}%`}`;
}

// ---- running
function frame(now) {
  if (state !== 'play' && state !== 'shown') return;
  acc += Math.min(.05, (now - last) / 1000 || 0); last = now;
  while (acc >= DT) {
    acc -= DT;
    if (state === 'play') tick();
    else if ((left -= DT) <= 0) { if (Math.max(...score) >= WIN) { over(); break; } state = 'play'; newPoint(); }
  }
  draw(); requestAnimationFrame(frame);
}
let was = 'play';
function run(s) { state = s; last = performance.now(); acc = 0; $('over').hidden = true; $('stage').classList.add('live'); $('pause').disabled = $('restart').disabled = false; $('pause').textContent = 'Pause'; requestAnimationFrame(frame); }
function halt(msg, first) { state = 'idle'; $('stage').classList.remove('live'); $('over').hidden = false; $('msg').textContent = msg; $('play').textContent = first; draw(); }
function start(d) { demo = d; score = [0, 0]; pads = [H / 2, H / 2]; aim0 = H / 2; dir = d || Math.random() < .5 ? 1 : -1; newPoint(); run('play'); cv.focus({ preventScroll: true }); const b = $('stage').getBoundingClientRect(); if (b.top < 0 || b.bottom > innerHeight) $('stage').scrollIntoView({ block: 'center' }); }
function over() { const won = score[0] > score[1]; $('pause').disabled = true; halt(`${won ? you() : demo ? 'The right computer' : 'The computer'} won ${Math.max(...score)}–${Math.min(...score)}.`, demo ? 'Play' : 'Play again'); w = null; $('odds').textContent = ''; draw(); }
const paused = () => state === 'idle' && w && !$('pause').disabled;
function toggle() { if (paused()) run(was); else if (state !== 'idle') { was = state; halt('Paused.', demo ? 'Play yourself' : 'Carry on'); $('pause').textContent = 'Carry on'; } }
$('play').onclick = () => paused() && !demo ? toggle() : start(false);
$('watch').onclick = () => start(true);
$('pause').onclick = toggle; $('restart').onclick = () => start(demo);
document.addEventListener('visibilitychange', () => { if (document.hidden && state !== 'idle') toggle(); });

// ---- controls
const point = e => { const b = cv.getBoundingClientRect(); aim0 = tall ? (e.clientX - b.left) / b.width * H : (e.clientY - b.top) / b.height * H; };
cv.addEventListener('pointermove', point);
cv.addEventListener('pointerdown', e => { point(e); try { cv.setPointerCapture(e.pointerId); } catch (_) {} });
const KEY = { ArrowUp: 'up', ArrowLeft: 'up', w: 'up', a: 'up', ArrowDown: 'down', ArrowRight: 'down', s: 'down', d: 'down' };
addEventListener('keydown', e => {
  if (e.metaKey || e.ctrlKey || e.altKey || /INPUT|SELECT|BUTTON/.test(e.target.tagName)) return;
  if (KEY[e.key] && state !== 'idle') { keys[KEY[e.key]] = true; e.preventDefault(); }
  else if (e.key === ' ' && (state !== 'idle' || paused())) { toggle(); e.preventDefault(); }
});
addEventListener('keyup', e => { if (KEY[e.key]) { keys[KEY[e.key]] = false; if (!w || !w.me) aim0 = pads[0]; } });
const FMT = { fog: v => '±' + v, gap: v => (+v).toFixed(2) + ' s', wobble: v => v === '0' ? 'none' : v, speed: v => v, grip: v => Math.round(v * 100) + '% of the time' };
for (const k in FMT) { const s = $('s-' + k), show = () => { o[k] = +s.value; $('o-' + k).textContent = FMT[k](s.value); }; s.oninput = show; show(); }
// Switching a setting on or off replays the point, since the clouds have to start again.
$('c-wind').onchange = e => { o.wind = e.target.checked ? 90 : 0; $('windnote').hidden = !e.target.checked; replay(); };
$('c-lost').onchange = e => { lost = e.target.checked; $('lostnote').hidden = !lost; aim0 = pads[0]; replay(); };
$('c-calm').onchange = e => { o.calm = e.target.checked; $('calmnote').hidden = !o.calm; };
function replay() { if (w) { dir = w.ball.vx > 0 ? 1 : -1; newPoint(); if (state === 'shown') state = 'play'; if (was === 'shown') was = 'play'; } names(); draw(); }
$('kind').onchange = e => { o.exact = e.target.value === 'exact'; $('exactnote').hidden = !o.exact; replay(); }; $('kind').value = 'dots';
// The circles that spread from each ping and each hit. The homepage court follows this choice.
let pulse = true; try { pulse = localStorage.getItem('pong-pulse') !== 'off'; } catch (_) {}
$('c-pulse').checked = pulse;
$('c-pulse').onchange = e => { pulse = e.target.checked; try { localStorage.setItem('pong-pulse', pulse ? 'on' : 'off'); } catch (_) {} draw(); };
$('c-land').onchange = $('c-ball').onchange = () => draw();
$('c-wind').checked = $('c-lost').checked = $('c-calm').checked = $('c-land').checked = $('c-ball').checked = false;

// ---- drawing
const disc = (x, y, r) => { const [a, b] = pt(x, y); ctx.beginPath(); ctx.arc(a, b, r * K, 0, 7); };
const box = (x, y, bw, bh) => { const [a, b] = pt(x, y), [c, d] = pt(x + bw, y + bh); ctx.fillRect(Math.min(a, c), Math.min(b, d), Math.abs(c - a), Math.abs(d - b)); };
// The exact cloud: one small picture of the density, stretched smoothly over the court.
const pic = document.createElement('canvas'), pctx = pic.getContext('2d'); let dots = null;
function smoke(g, colour, strength) {
  const { CELL, COLS, ROWS, h } = Pong.Grid, a = g.image(), c = parseInt(colour.slice(1), 16);
  if (!dots) { pic.width = COLS; pic.height = ROWS; dots = pctx.createImageData(COLS, ROWS); }
  let top = 0; for (const v of a) if (v > top) top = v;
  const d = dots.data; for (let i = 0, n = 0; i < a.length; i++, n += 4) { d[n] = c >> 16; d[n + 1] = c >> 8 & 255; d[n + 2] = c & 255; d[n + 3] = 255 * strength * Math.pow(a[i] / top, .75); }
  pctx.putImageData(dots, 0, 0);
  ctx.save(); ctx.globalAlpha = 1; ctx.globalCompositeOperation = 'multiply'; ctx.imageSmoothingEnabled = true; ctx.imageSmoothingQuality = 'high';
  if (tall) ctx.setTransform(0, -K, K, 0, 0, W * K); else ctx.setTransform(K, 0, 0, K, 0, 0);
  ctx.drawImage(pic, 0, R - 2 * h, COLS * CELL, ROWS * h); ctx.restore();
}
function draw() {
  if (!cv.width) return;
  ctx.globalAlpha = 1; ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, cv.width, cv.height);
  ctx.strokeStyle = '#ccc'; ctx.lineWidth = 2 * K; ctx.setLineDash([9 * K, 11 * K]); ctx.beginPath(); ctx.moveTo(...pt(W / 2, 0)); ctx.lineTo(...pt(W / 2, H)); ctx.stroke(); ctx.setLineDash([]);
  ctx.fillStyle = '#bbb'; ctx.font = `bold ${46 * K}px "Helvetica Neue",Helvetica,Arial,sans-serif`; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  score.forEach((s, i) => ctx.fillText(s, ...(tall ? pt(W / 2 + (i ? 45 : -45), H - 34) : pt(W / 2 + (i ? 50 : -50), 38))));
  if (w) {
    if ($('c-land').checked && fc && !end) {
      const right = w.ball.vx > 0;
      for (const b of fc) if (b.ys instanceof Float64Array) { ctx.fillStyle = COL[Math.sign(b.wind)]; ctx.globalAlpha = .3; const { h } = Pong.Grid; ctx.beginPath(); ctx.moveTo(...pt(right ? RIGHT - 6 : LEFT + 6, R)); b.ys.forEach((v, i) => { const len = Math.min(400, v / h * 8400); ctx.lineTo(...pt(right ? RIGHT - 6 - len : LEFT + 6 + len, R + (i + .5) * h)); }); ctx.lineTo(...pt(right ? RIGHT - 6 : LEFT + 6, H - R)); ctx.fill(); }
      else { const n = Array(25).fill(0); for (const y of b.ys) n[clamp(Math.floor(y / 20), 0, 24)]++; ctx.fillStyle = COL[Math.sign(b.wind)]; ctx.globalAlpha = .3; n.forEach((v, i) => { const len = v / b.ys.length * 420; box(right ? RIGHT - 6 - len : LEFT + 6, i * 20 + 1, len, 18); }); }
    }
    const many = w.beliefs.length > 1;
    for (const b of w.beliefs) { if (!b.on) continue; if (b.g) { smoke(b.g, many ? COL[Math.sign(b.wind)] : COL[-1], end ? .3 : many ? .7 : .9); continue; } ctx.fillStyle = many ? COL[Math.sign(b.wind)] : COL[-1]; ctx.globalAlpha = (many ? .17 : .2) * (end ? .35 : 1); for (const p of b.p) { disc(p.x, p.y, 5); ctx.fill(); } }
    if (pulse && w.ping && !end) { const age = (w.t - w.ping.t) / .5; if (age < 1) { ctx.globalAlpha = 1 - age; ctx.strokeStyle = '#111'; ctx.lineWidth = 2 * K; disc(w.ping.x, w.ping.y, 10 + 26 * age); ctx.stroke(); } }
    ctx.globalAlpha = 1;
    if (end) { ctx.strokeStyle = '#111'; ctx.lineWidth = 2 * K; ctx.beginPath(); w.path.forEach((q, i) => ctx[i ? 'lineTo' : 'moveTo'](...pt(...q))); ctx.stroke(); }
    if (end || $('c-ball').checked) { ctx.fillStyle = '#111'; disc(w.ball.x, w.ball.y, R); ctx.fill(); }
    if (pulse && flash) { ctx.globalAlpha = flash.t; ctx.strokeStyle = '#111'; ctx.lineWidth = 3 * K; disc(flash.side ? RIGHT : LEFT, flash.y, 8 + 22 * (1 - flash.t)); ctx.stroke(); ctx.globalAlpha = 1; }
  }
  ctx.fillStyle = ctx.strokeStyle = demo ? '#222' : '#a11d10';
  if (w && w.me) {
    // Shade each spot by the chance that the paddle covers it.
    const on = w.beliefs.filter(b => b.on), n = Array(101).fill(0);
    for (const b of on) for (const q of b.q) { n[Math.round((q.y - HALF) / 5)]++; n[Math.min(100, Math.round((q.y + HALF) / 5))]--; }
    let c = 0; for (let i = 0; i < 100; i++) { c += n[i]; if (c > 0) { const k = c / (on.length * Pong.N), mix = demo ? [34, 34, 34] : [161, 29, 16]; ctx.fillStyle = `rgb(${mix.map(v => Math.round(255 - (255 - v) * k))})`; box(LEFT - 14, i * 5, 10, 5.4); } }
    ctx.fillStyle = demo ? '#222' : '#a11d10';
    const g = goal(), [x0, y0] = pt(LEFT + 2, g), [x1, y1] = pt(LEFT + 14, g - 7), [x2, y2] = pt(LEFT + 14, g + 7); ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.lineTo(x2, y2); ctx.fill();
    if (pulse && w.ping && w.ping.me !== undefined && !end) { const age = (w.t - w.ping.t) / .5; if (age < 1) { ctx.globalAlpha = 1 - age; ctx.lineWidth = 2 * K; disc(LEFT - 9, w.ping.me, 10 + 14 * age); ctx.stroke(); ctx.globalAlpha = 1; } }
    if (end || $('c-ball').checked) { const [a, b] = pt(LEFT - 15, pads[0] - HALF), [e, f] = pt(LEFT - 3, pads[0] + HALF); ctx.strokeStyle = '#111'; ctx.lineWidth = 2.5 * K; ctx.strokeRect(Math.min(a, e), Math.min(b, f), Math.abs(e - a), Math.abs(f - b)); }
  } else box(LEFT - 14, pads[0] - HALF, 10, 2 * HALF);
  ctx.fillStyle = '#222'; box(RIGHT + 4, pads[1] - HALF, 10, 2 * HALF);
}

// ---- experiment
$('sim').onclick = () => {
  const n = 200, got = WAYS.map(() => 0), set = { ...o, exact: false }; let k = 0; $('sim').disabled = true; if (state !== 'idle') toggle();
  const work = () => {
    const t = performance.now(); while (k < n && performance.now() - t < 30) { Pong.shot(set, 330).forEach((v, i) => got[i] += v); k++; }
    $('res').innerHTML = WAYS.map((x, i) => `<div><span>${x}</span><i style="width:${got[i] / k * 100}%"></i><b>${Math.round(got[i] / k * 100)}%</b></div>`).join('') + `<p class="small" style="margin-top:.9rem">${k < n ? `${k} shots so far…` : `Share of ${n} shots returned. Run it again and the numbers will move by a few points. Differences smaller than that are luck.`}</p>`;
    if (k < n) setTimeout(work); else { $('sim').disabled = false; $('sim').textContent = 'Simulate 200 more'; }
  };
  work();
};
new ResizeObserver(fit).observe($('stage').parentElement); fit();
window.__pong = { get s() { return { state, score, w, pads, tall, demo, end, aim0, lost }; }, step(n) { for (let i = 0; i < n && state === 'play'; i++) tick(); draw(); return state; }, aim(y) { aim0 = y; } };
}
