// The road map. The words are ordinary text. This measures where the stops are and draws the road through them by hand, more or less.
{
const plan = document.getElementById('plan'), svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg'), INK = '#2b2f36'; svg.setAttribute('aria-hidden', 'true'); plan.prepend(svg);
const wobble = (s, k) => 1.3 * Math.sin(s * .031 + k) + .8 * Math.sin(s * .083 + k * 2.3), f = n => n.toFixed(1), path = ps => 'M' + ps.map(p => f(p[0]) + ' ' + f(p[1])).join('L');
const line = (d, more) => `<path d="${d}" fill="none" stroke-linecap="round" stroke-linejoin="round" ${more}/>`;
// Corners rounded, then a point every few pixels, each pushed a little to one side.
function smooth(ps, r) {
  const out = [], add = (x, y) => out.push([x, y]), to = (a, b, d) => { const l = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, t = Math.min(d, l / 2) / l; return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t]; };
  const run = (a, b) => { const n = Math.max(1, Math.round(Math.hypot(b[0] - a[0], b[1] - a[1]) / 6)); for (let i = 0; i < n; i++) add(a[0] + (b[0] - a[0]) * i / n, a[1] + (b[1] - a[1]) * i / n); };
  let at = ps[0]; for (let i = 1; i < ps.length - 1; i++) { const p = to(ps[i], ps[i - 1], r), q = to(ps[i], ps[i + 1], r); run(at, p); for (let k = 0; k < 10; k++) { const t = k / 10, u = 1 - t; add(u * u * p[0] + 2 * u * t * ps[i][0] + t * t * q[0], u * u * p[1] + 2 * u * t * ps[i][1] + t * t * q[1]); } at = q; } run(at, ps[ps.length - 1]); add(...ps[ps.length - 1]);
  return out;
}
const beside = (ps, d, k) => { let s = 0; return ps.map((p, i) => { const a = ps[Math.max(0, i - 1)], b = ps[Math.min(ps.length - 1, i + 1)], l = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1; s += 6; const o = d + wobble(s, k); return [p[0] - (b[1] - a[1]) / l * o, p[1] + (b[0] - a[0]) / l * o]; }); };
// A circle drawn in one go, which doesn't quite meet itself.
const ring = (x, y, r, k, turns = 1.08) => path([...Array(Math.round(40 * turns))].map((_, i) => { const t = i / 40 * 2 * Math.PI - 2 + k, q = r + .9 * Math.sin(2 * t + k) + i * .035; return [x + q * Math.cos(t), y + q * Math.sin(t)]; }));
function draw() {
  const at = plan.getBoundingClientRect(), W = plan.clientWidth, H = plan.clientHeight; if (!W) return; const spots = [...plan.querySelectorAll('.spot')], mid = e => { const r = e.getBoundingClientRect(); return [r.left - at.left - plan.clientLeft + r.width / 2, r.top - at.top - plan.clientTop + r.height / 2]; };
  const p = spots.map(mid), rows = []; p.forEach((q, i) => { const l = rows[rows.length - 1]; if (l && Math.abs(p[l[0]][1] - q[1]) < 5) l.push(i); else rows.push([i]); });
  const wide = rows.some(r => r.length > 1), pts = [], built = spots.filter(s => s.closest('li').className === 'built').length; let done = 0;
  if (wide) rows.forEach((r, k) => { const right = k % 2 === 0, near = right ? 27 : W - 27, far = right ? W - 27 : 27, y = p[r[0]][1]; pts.push(k ? [near, y] : [6, y]); if (k < rows.length - 1) pts.push([far, y]); else pts.push([p[r[r.length - 1]][0] + (right ? 60 : -60), y]); });
  else pts.push([p[0][0], 6], ...p.flatMap((q, i) => i ? [[q[0] + (i % 2 ? 5 : -5), (q[1] + p[i - 1][1]) / 2], q] : [q]), [p[p.length - 1][0], H - 8]);
  const road = smooth(pts, wide ? 34 : 60), last = p[built - 1]; done = road.reduce((b, q, i) => Math.hypot(q[0] - last[0], q[1] - last[1]) < Math.hypot(road[b][0] - last[0], road[b][1] - last[1]) ? i : b, 0) + 9;
  let s = line(path(road.slice(0, done)), 'stroke="#d3d8de" stroke-width="18"') + line(path(beside(road, 10, 1)), `stroke="${INK}" stroke-width="2.6"`) + line(path(beside(road, -10, 4)), `stroke="${INK}" stroke-width="2.6"`) + line(path(beside(road, 0, 2)), `stroke="${INK}" stroke-width="1.8" stroke-dasharray="9 12" opacity=".6"`);
  spots.forEach((e, i) => { const li = e.closest('li'), [x, y] = p[i], tone = getComputedStyle(li).getPropertyValue('--pen');
    s += `<circle cx="${f(x)}" cy="${f(y)}" r="16" fill="#fff"/>` + line(ring(x, y, 16, i * 1.7), `stroke="${tone}" stroke-width="3.2"`);
    if (li.className === 'built') s += line(`M${f(x - 7)} ${f(y + 1)}l5 7l10 -15`, `stroke="${tone}" stroke-width="3.6"`);
    if (li.className === 'next') s += line(ring(x, y, 23, 1, 2.05), 'stroke="#d5342b" stroke-width="2.4"'); });
  const [x, y] = p[p.length - 1], fx = wide ? x + (rows.length % 2 ? 60 : -60) : x, fy = wide ? y - 6 : H - 12; if (wide) s += line(`M${f(fx)} ${f(fy + 12)}l1 -52M${f(fx + 1)} ${f(fy - 40)}l27 8l-26 10`, `stroke="${INK}" stroke-width="2.8"`);   // the flag at the end
  svg.setAttribute('viewBox', `0 0 ${W} ${H}`); svg.setAttribute('width', W); svg.setAttribute('height', H); svg.innerHTML = s;
}
new ResizeObserver(draw).observe(plan); if (document.fonts) document.fonts.ready.then(draw);
}
