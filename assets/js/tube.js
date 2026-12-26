// Draws a map in the manner of a tube map. LAY comes from layout-data.js.
function tubeMap(svg, { LINES, APPS, AREAS, LAY, banks }) {
  // The phone layout is tall and narrow, with larger names and no frame.
  const { W, H, P, S, L, Z, RV, TS = 14, LH = 15, WR = 16 } = LAY, phone = W < 700, M = phone ? 0 : 22, pad = phone ? 2 : 0, em = TS / 14;
  const esc = s => s.replace(/&/g, '&amp;');
  // One leg between two stations: straight, or with a single 45° bend.
  const route = (a, b, f) => {
    const dx = b[0] - a[0], dy = b[1] - a[1], m = Math.min(Math.abs(dx), Math.abs(dy)), x = Math.sign(dx), y = Math.sign(dy);
    if (m < 3 || Math.abs(Math.abs(dx) - Math.abs(dy)) < 3) return [a, b];
    return [a, f ? [a[0] + x * m, a[1] + y * m] : [b[0] - x * m, b[1] - y * m], b];
  };
  const leg = (k, i) => route(P[L[k].o[i]], P[L[k].o[i + 1]], L[k].f[i]);
  // Rounded polyline. Points marked with a third entry are stations, which get a tighter curve.
  const curve = (p, R) => {
    let d = 'M' + p[0][0] + ' ' + p[0][1];
    for (let i = 1; i < p.length; i++) {
      const a = p[i - 1], b = p[i], c = p[i + 1];
      if (!c) { d += `L${b[0]} ${b[1]}`; break; }
      const u = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, v = Math.hypot(c[0] - b[0], c[1] - b[1]) || 1, r = Math.min(b[2] ? 9 : R, u / 2, v / 2);
      d += `L${b[0] - (b[0] - a[0]) / u * r} ${b[1] - (b[1] - a[1]) / u * r}Q${b[0]} ${b[1]} ${b[0] + (c[0] - b[0]) / v * r} ${b[1] + (c[1] - b[1]) / v * r}`;
    }
    return d;
  };
  const points = k => L[k].o.slice(1).reduce((p, _, i) => { const r = leg(k, i); return [...p, ...r.slice(1, -1), [...r[r.length - 1], 1]]; }, [P[L[k].o[0]]]);
  const wrap = t => t.split(' ').reduce((o, w) => { const l = o[o.length - 1]; if (l.length > 1 && (l + ' ' + w).length > WR) o.push(w); else o[o.length - 1] = l ? l + ' ' + w : w; return o; }, ['']);

  // Track direction through a station, and whether the line ends there.
  const track = (id, k) => {
    const i = L[k].o.indexOf(id), v = [0, 0], q = P[id], end = i === 0 || i === L[k].o.length - 1;
    const add = (a, b) => { const n = Math.hypot(b[0] - a[0], b[1] - a[1]); v[0] += (b[0] - a[0]) / n; v[1] += (b[1] - a[1]) / n; };
    if (i > 0) { const r = leg(k, i - 1); add(r[r.length - 2], q); }
    if (i < L[k].o.length - 1) { const r = leg(k, i); add(q, r[1]); }
    const n = Math.hypot(...v) || 1; return { x: v[0] / n, y: v[1] / n, end };
  };
  const DIR = [[1, 0], [-1, 0], [0, -1], [0, 1], [1, -1], [-1, -1], [1, 1], [-1, 1]];
  const station = a => {
    const [x, y] = P[a.id], s = S[a.id], many = a.c.length > 1, ls = wrap(a.n), h = ls.length * LH, o = (many ? 13 : 12) + pad, [dx, dy] = DIR[s];
    const tx = s === 2 || s === 3 ? 0 : dx * (s < 2 ? o : 8), top = s < 2 ? -h / 2 : s === 2 ? -o - h : s === 3 ? o : dy < 0 ? -8 - h : 8;
    let mark;
    if (many) mark = '<circle class="ring" r="7.5"/><circle class="been" r="3"/>';
    else {
      const t = track(a.id, a.c[0]), g = dx * -t.y + dy * t.x < 0 ? -1 : 1, nx = -t.y * g * 11, ny = t.x * g * 11, b = t.end ? -1 : 0;
      mark = `<path class="tick" d="M${nx * b} ${ny * b}L${nx} ${ny}" style="stroke:${LINES[a.c[0]].col}"/><circle class="been" r="2"/>`;
    }
    return `<g class="st${many ? ' many' : ''}${a.r === 5 ? ' big' : ''}" data-s="${a.id}" tabindex="0" role="button" aria-label="${a.n.replace('&', 'and')}" transform="translate(${x} ${y})"><circle r="${phone ? 25 : 20}" fill="transparent"/><rect class="sign"/>${mark}<text text-anchor="${tx > 0 ? 'start' : tx < 0 ? 'end' : 'middle'}">${ls.map((l, i) => `<tspan x="${tx}" y="${top + LH * .787 + i * LH}">${esc(l)}</tspan>`).join('')}</text></g>`;
  };

  // The river, and a clear spot on each bank for its caption.
  const yc = (RV[1] + RV[3]) / 2, river = phone ? [[-5, yc + 14], [130, yc + 14], [160, yc - 14], [340, yc - 14], [368, yc + 14], [W + 5, yc + 14]] : [[-5, yc + 14], [170, yc + 14], [200, yc - 16], [420, yc - 16], [452, yc + 16], [690, yc + 16], [720, yc - 14], [W + 5, yc - 14]];
  const segs = Object.keys(L).flatMap(k => L[k].f.flatMap((_, i) => { const r = leg(k, i); return r.slice(1).map((b, j) => [r[j], b]); }));
  const dots = segs.flatMap(([a, b]) => { const n = Math.ceil(Math.hypot(b[0] - a[0], b[1] - a[1]) / 5); return Array.from({ length: n + 1 }, (_, i) => [a[0] + (b[0] - a[0]) * i / n, a[1] + (b[1] - a[1]) * i / n]); });
  const boxes = APPS.map(a => {
    const [x, y] = P[a.id], s = S[a.id], ls = wrap(a.n), w = Math.max(...ls.map(l => l.length)) * 7.6 * em, h = ls.length * LH, [dx, dy] = DIR[s];
    const cx = x + (s === 2 || s === 3 ? 0 : dx * ((s < 2 ? 13 + pad : 8) + w / 2)), cy = y + dy * ((s < 4 ? 13 + pad : 8) + h / 2);
    return [cx - w / 2, cy - h / 2, cx + w / 2, cy + h / 2];
  });
  const clear = (x0, x1, y) => !dots.some(([x, v]) => x > x0 - 9 && x < x1 + 9 && v > y - 20 && v < y + 10) && !boxes.some(b => b[0] < x1 + 8 && b[2] > x0 - 8 && b[1] < y + 10 && b[3] > y - 20);
  // Put a caption at the first clear spot, on one line if possible and otherwise on two.
  // ys(x0, x1) lists the baselines to try for text spanning x0 to x1.
  const caption = (cls, t, x0, x1, ys) => {
    const words = t.split(' '), half = words.reduce((b, _, i) => { const m = Math.max(words.slice(0, i).join(' ').length, words.slice(i).join(' ').length); return i && m < b[1] ? [i, m] : b; }, [0, 99])[0];
    for (const ls of [[t], [words.slice(0, half).join(' '), words.slice(half).join(' ')]]) {
      const w = Math.max(...ls.map(l => l.length)) * 6.5 * em, n = ls.length;
      const spots = []; for (let x = x0; x + w <= x1; x += 5) ys(x, x + w, n).forEach((y, i) => spots.push([i, x, y]));
      const hit = spots.sort((p, q) => p[0] - q[0]).find(([, x, y]) => ls.every((_, i) => clear(x, x + w, y + LH * i)));
      if (!hit) continue;
      boxes.push([hit[1], hit[2] - 12, hit[1] + w, hit[2] + LH * n - 11]);
      return `<text class="${cls}">${ls.map((l, i) => `<tspan x="${hit[1]}" y="${hit[2] + LH * i}">${esc(l)}</tspan>`).join('')}</text>`;
    }
    return '';
  };
  // The river's height where it runs level under the whole span, or nothing if it bends there.
  const level = (a, b) => { const i = river.findIndex((p, i) => i % 2 === 0 && p[0] - 1 <= a && river[i + 1][0] + 1 >= b); return i < 0 ? null : river[i][1]; };
  const far = phone ? [0, 8, 16, 24, 32, 40, 48] : [0, 8];
  const above = (a, b, n) => { const y = level(a, b); return y == null ? [] : far.map(d => y - 17 - d - LH * (n - 1)); };
  const below = (a, b) => { const y = level(a, b); return y == null ? [] : far.map(d => y + 25 + d); };
  const rows = (a, b, step) => Array.from({ length: Math.floor(Math.abs(b - a) / step) + 1 }, (_, i) => a + Math.sign(b - a) * step * i);

  // Frame with grid references.
  const C = 6, D = 9, cell = (n, i) => (i + .5) / n;
  let frame = phone ? '' : `<rect class="edge" x="${-M / 2}" y="${-M / 2}" width="${W + M}" height="${H + M}"/>`;
  if (!phone) for (let i = 0; i < C; i++) for (const y of [-M / 2, H + M / 2]) frame += `<text class="ref" x="${W * cell(C, i)}" y="${y + 4.5}">${'ABCDEF'[i]}</text>` + (i ? `<path class="edge-t" d="M${W * i / C} ${y - M / 2}v${M}"/>` : '');
  if (!phone) for (let i = 0; i < D; i++) for (const x of [-M / 2, W + M / 2]) frame += `<text class="ref" x="${x}" y="${H * cell(D, i) + 4.5}">${i + 1}</text>` + (i ? `<path class="edge-t" d="M${x - M / 2} ${H * i / D}h${M}"/>` : '');

  const bankText = caption('rt', banks[0], 6, W - 6, above) + caption('rt', banks[1], 6, W - 6, below);
  svg.style.fontSize = TS + 'px';
  svg.setAttribute('viewBox', `${-M} ${-M} ${W + 2 * M} ${H + 2 * M}`);
  svg.innerHTML = Object.entries(Z).map(([g, [a, b, c, d]], i) => (phone ? i : i + (i >> 1)) % 2 ? '' : `<rect class="zone" x="${a}" y="${b}" width="${c - a}" height="${d - b}"/>`).join('')
    + `<path class="riv" d="${curve(river, 22)}"/>` + frame
    + Object.entries(Z).map(([g, [a, b, c, d]]) => caption('zn', AREAS[g], a + 10, c - 8, () => rows(b + 21, d - 28, 12))).join('')
    + bankText
    + Object.keys(LINES).map(k => `<path class="rail" data-l="${k}" d="${curve(points(k), 24)}" style="stroke:${LINES[k].col}"><title>${LINES[k].n}</title></path>`).join('')
    + APPS.map(station).join('')
    + '<g id="tok" style="display:none"><rect x="-15" y="-6.5" width="30" height="13" rx="4"/><path d="M-9 0H9"/></g>';
  svg.querySelectorAll('.st').forEach(g => { const b = g.querySelector('text').getBBox(), r = g.querySelector('.sign'); for (const [k, v] of [['x', b.x - 5], ['y', b.y - 2], ['width', b.width + 10], ['height', b.height + 4]]) r.setAttribute(k, v); });

  // The train on the random walk.
  const tok = svg.querySelector('#tok'); let raf = 0;
  const place = (p, q, t) => tok.setAttribute('transform', `translate(${p[0] + (q[0] - p[0]) * t} ${p[1] + (q[1] - p[1]) * t}) rotate(${Math.atan2(q[1] - p[1], q[0] - p[0]) * 180 / Math.PI})`);
  return {
    toX: x => (x + M) / (W + 2 * M) * svg.clientWidth,
    toY: y => (y + M) / (H + 2 * M) * svg.clientHeight,
    // Drive from one station to the next stop on line k.
    drive(from, to, k, ms) {
      cancelAnimationFrame(raf);
      const i = L[k].o.indexOf(from), j = L[k].o.indexOf(to), r = j > i ? leg(k, i) : leg(k, j).reverse();
      const len = r.slice(1).map((b, n) => Math.hypot(b[0] - r[n][0], b[1] - r[n][1])), all = len.reduce((a, b) => a + b, 0);
      const at = f => { let d = f * all, n = 0; while (n < len.length - 1 && d > len[n]) d -= len[n++]; place(r[n], r[n + 1], Math.min(1, d / len[n])); };
      if (!ms) return at(1);
      const t0 = performance.now(), step = now => { const t = Math.min(1, Math.max(0, (now - t0) / ms)); at(t * t * (3 - 2 * t)); if (t < 1) raf = requestAnimationFrame(step); };
      at(0); raf = requestAnimationFrame(step);
    },
    park(id, k) { cancelAnimationFrame(raf); const i = L[k].o.indexOf(id), r = i ? leg(k, i - 1).slice(-2) : leg(k, 0).slice(0, 2); place(r[0], r[1], i ? 1 : 0); }
  };
}
