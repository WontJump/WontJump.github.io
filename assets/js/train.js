// The homepage's train. It runs along one line of a map, stops at every station, and the picture follows it.
{
const LAY = LAYS.wide, NS = 'http://www.w3.org/2000/svg', M = 22, world = document.createElement('div'), svg = document.createElementNS(NS, 'svg'), top = document.createElementNS(NS, 'svg');
world.className = 'world'; svg.id = 'svg'; for (const e of [svg, top]) { e.setAttribute('aria-hidden', 'true'); world.append(e); } Home.box.prepend(world); world.inert = true;
tubeMap(svg, { LINES, APPS, AREAS, LAY, banks: ['', ''] });
top.setAttribute('viewBox', svg.getAttribute('viewBox')); svg.querySelectorAll('[tabindex]').forEach(e => { e.removeAttribute('tabindex'); e.removeAttribute('role'); });
const strip = Home.strip(), name = Object.fromEntries(APPS.map(a => [a.id, a.n])), VW = LAY.W + 2 * M, VH = LAY.H + 2 * M;

// The line, as points two units apart, and how far along it each station is.
const keys = Object.keys(LINES).filter(k => LAY.L[k].o.length > 5), line = keys[Math.floor(Math.random() * keys.length)], stops = LAY.L[line].o, rail = svg.querySelector(`.rail[data-l="${line}"]`), LEN = rail.getTotalLength();
const pts = Array.from({ length: Math.ceil(LEN / 2) + 1 }, (_, i) => { const p = rail.getPointAtLength(Math.min(LEN, i * 2)); return [p.x, p.y]; });
let from = 0; const where = stops.map(id => { const [x, y] = LAY.P[id], d = i => Math.hypot(pts[i][0] - x, pts[i][1] - y); let i = from; while (i < pts.length - 1 && d(i) > 14) i++; while (i < pts.length - 1 && d(i + 1) <= d(i)) i++; from = i; return i * 2; });
const at = s => { // beyond either end, carry straight on
  const n = pts.length - 1, i = Math.max(0, Math.min(n - 1, Math.floor(s / 2))), a = pts[i], b = pts[i + 1], t = s / 2 - i; return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t]; };

// Three carriages, with a red cab at each end.
const CAR = 25, GAP = 3, cars = [-1, 0, 1].map(j => {
  const g = document.createElementNS(NS, 'g'), cab = j ? `<path d="M${j * 6} -6.5H${j * 9.5}q${j * 3} 0 ${j * 3} 3v7q0 3 ${j * -3} 3H${j * 6}z" fill="#dc241f"/>` : '';
  g.innerHTML = `<rect x="-12.5" y="-6.5" width="25" height="13" rx="3" fill="#fff"/>${cab}<path d="M${j < 0 ? -4 : -9} 0H${j > 0 ? 4 : 9}" stroke="#1c3f94" stroke-width="4"/><rect x="-12.5" y="-6.5" width="25" height="13" rx="3" fill="none" stroke="#111" stroke-width="1.8"/>`;
  top.append(g); return g; });

let i = Math.floor(Math.random() * stops.length), dir = i < stops.length / 2 ? 1 : -1, s = where[i], wait = 1.2, t = 0, w = 1, h = 1, k = 1, cam = null;
const label = LINES[line].n, esc = x => x.replace(/&/g, '&amp;'), mark = id => svg.querySelectorAll('.st').forEach(e => e.classList.toggle('sel', e.dataset.s === id));
const say = text => { strip.innerHTML = `<i style="background:${LINES[line].col}"></i><b class="line">${esc(label)} line</b> <span>${esc(text)}</span>`; };
const stop = () => { mark(stops[i]); say(name[stops[i]]); };
const ride = x => { x = Math.max(0, Math.min(1, x)); return x * x * (3 - 2 * x); };
function tick(dt) {
  if (wait > 0) { if ((wait -= dt) > 0) return follow(dt); if (!stops[i + dir]) dir = -dir; t = 0; mark(null); say('Next stop: ' + name[stops[i + dir]]); }
  const a = where[i], b = where[i + dir]; t += dt / (.9 + Math.abs(b - a) / 85); s = a + (b - a) * ride(t);
  if (t >= 1) { i += dir; s = b; wait = stops[i + dir] ? 1.3 : 2.2; stop(); }
  follow(dt);
}
const aim = () => { const [x, y] = at(s), lim = (v, view, all) => Math.max(0, Math.min(all - view, v - view / 2)); return [lim(x + M, w / k, VW), lim(y + M, h / k, VH)]; };
function follow(dt) { const a = aim(), f = 1 - Math.exp(-dt * 2.6); cam = cam ? cam.map((c, j) => c + (a[j] - c) * f) : a; }
function draw() {
  cars.forEach((g, n) => { const c = s + (n - 1) * (CAR + GAP), a = at(c - 8), b = at(c + 8); g.setAttribute('transform', `translate(${(a[0] + b[0]) / 2} ${(a[1] + b[1]) / 2}) rotate(${Math.atan2(b[1] - a[1], b[0] - a[0]) * 180 / Math.PI})`); });
  world.style.transform = `translate3d(${-cam[0] * k}px, ${-cam[1] * k}px, 0)`;
}
stop();
Home.run({ tick, draw, resize(W, H) { w = W; h = H - strip.offsetHeight; k = Math.max(.74, W / 860); world.style.width = VW * k + 'px'; world.style.height = VH * k + 'px'; cam = aim(); } });
}
