// The logo: the name behind glass. The glass thins out as the mouse gets near, but some of it always stays.
// The link keeps its real text underneath. This draws over it.
// To change the glass, change the last line to 'frosted', 'reeded', 'old window' or 'prism'.
{
const hash = (a, b = 0, c = 0) => { const s = Math.sin(a * 127.1 + b * 311.7 + c * 74.7) * 43758.5453; return s - Math.floor(s); }, ease = t => t * t * (3 - 2 * t);
const noise = (x, y, k) => { const i = Math.floor(x), j = Math.floor(y), a = ease(x - i), b = ease(y - j); return (hash(i, j, k) * (1 - a) + hash(i + 1, j, k) * a) * (1 - b) + (hash(i, j + 1, k) * (1 - a) + hash(i + 1, j + 1, k) * a) * b - .5; };
// How soft each copy of the name is, in ems (the size of the letters).
const SOFT = { light: .022, soft: .05, misty: .082 };
// Each glass says, for the point (u, v), where the light there came from: a list of [sideways, down, which copy, how much].
// It can also darken the glass, or send red, green and blue different ways.
const GLASS = {
  frosted: { look: (u, v, x, y) => [...Array.from({ length: 12 }, (_, i) => { const r = .15 * Math.sqrt(hash(x, y, i)), a = 6.283 * hash(y, x, i + 9); return [r * Math.cos(a), r * Math.sin(a), 'light', 1 / 24]; }), [0, 0, 'misty', .5]] },
  reeded: { look: u => [[(u / .2 - Math.floor(u / .2) - .5) * .18, 0, 'soft', 1]], dark: u => .14 * (1 - Math.cos((u / .2 - Math.floor(u / .2) - .5) * 2 * Math.PI)) },
  'old window': { look: (u, v) => [[.19 * noise(u * 2.6, v * 3.4, 1), .22 * noise(u * 2.9, v * 2.4, 2), 'soft', 1]] },
  prism: { colours: true, look: (u, v) => [-.075, 0, .075].map(d => [d + .08 * noise(u * 3, v * 3, 4), d * .3, 'soft', 1]) },
};
const PAD = .3, REACH = 220, LEAST = .4, still = matchMedia('(prefers-reduced-motion: reduce)').matches;

function behindGlass(name, kind) {
  const { look, dark, colours } = GLASS[kind], canvas = document.createElement('canvas'), pen = canvas.getContext('2d'), copies = {}; canvas.setAttribute('aria-hidden', 'true');
  let glass = 1, want = 1, last = 0, busy = false, W, H, ink, out, n, dx, dy, shade, from, part;
  // Blur by averaging along rows, then columns, three times over.
  function blur(a, r) {
    for (let k = 0; k < 3; k++) for (const [n, m, p, q] of [[H, W, W, 1], [W, H, 1, W]]) { const o = new Float32Array(a.length); for (let i = 0; i < n; i++) { let t = 0; for (let j = -r; j < m + r; j++) { if (j + r < m) t += a[i * p + (j + r) * q]; if (j > r) t -= a[i * p + (j - r - 1) * q]; if (j >= 0 && j < m) o[i * p + j * q] = t / (2 * r + 1); } } a = o; }
    return a;
  }
  // Draw the plain name once, exactly where the real one is, make the softer copies, and work out where the glass sends the light.
  function measure() {
    name.classList.remove('glass'); const css = getComputedStyle(name), size = parseFloat(css.fontSize), dots = Math.max(2, devicePixelRatio || 1), box = name.getBoundingClientRect(), pad = PAD * size, E = size * dots; W = Math.round((box.width + 2 * pad) * dots); H = Math.round((box.height + 2 * pad) * dots);
    canvas.width = W; canvas.height = H; canvas.style.cssText = `left: ${-pad}px; top: ${-pad}px; width: ${W / dots}px; height: ${H / dots}px`; ink = css.color.match(/[\d.]+/g).map(Number);
    pen.font = `${css.fontWeight} ${E}px ${css.fontFamily}`; const m = pen.measureText('W'), up = m.fontBoundingBoxAscent, base = pad * dots + (box.height * dots - up - m.fontBoundingBoxDescent) / 2 + up; pen.fillText(name.textContent, pad * dots, base);
    const d = pen.getImageData(0, 0, W, H).data, plain = new Float32Array(W * H).map((_, i) => d[i * 4 + 3] / 255); for (const k in SOFT) copies[k] = blur(plain, Math.max(1, Math.round(SOFT[k] * E)));
    const first = look(0, 0, 0, 0); n = first.length; from = first.map(l => l[2]); part = first.map(l => l[3]); dx = new Float32Array(W * H * n); dy = new Float32Array(W * H * n); shade = new Float32Array(W * H); out = pen.createImageData(W, H);
    for (let y = 0, i = 0; y < H; y++) for (let x = 0; x < W; x++, i++) { const u = (x + .5) / E - PAD + .2, v = (y + .5 - base) / E + 1.17; look(u, v, x, y).forEach((l, k) => { dx[i * n + k] = l[0] * E; dy[i * n + k] = l[1] * E; }); shade[i] = dark ? dark(u) : 0; }
    name.classList.add('glass'); draw();
  }
  function draw() {
    const D = out.data, thin = {}, got = [0, 0, 0]; for (const k of new Set(from)) thin[k] = copies.light.map((a, i) => a + (copies[k][i] - a) * glass); const see = from.map(k => thin[k]);
    for (let y = 0, i = 0; y < H; y++) for (let x = 0; x < W; x++, i++) {
      let sum = 0;
      for (let k = 0; k < n; k++) { const q = i * n + k, X = Math.max(0, Math.min(W - 1.001, x + dx[q] * glass)), Y = Math.max(0, Math.min(H - 1.001, y + dy[q] * glass)), a = X | 0, b = Y | 0, f = X - a, g = Y - b, s = see[k], p = b * W + a, z = (s[p] * (1 - f) + s[p + 1] * f) * (1 - g) + (s[p + W] * (1 - f) + s[p + W + 1] * f) * g; if (colours) got[k] = z; else sum += z * part[k]; }
      if (!colours) got[0] = got[1] = got[2] = sum * (1 - shade[i] * glass);
      const all = Math.max(got[0], got[1], got[2]), o = i * 4; for (let k = 0; k < 3; k++) D[o + k] = all ? 255 - (255 - ink[k]) * got[k] / all : 0; D[o + 3] = 255 * all;
    }
    pen.putImageData(out, 0, 0);
  }
  const step = t => { const gap = want - glass; glass = still || Math.abs(gap) < .01 ? want : glass + gap * (1 - Math.exp(-Math.min(50, t - last) / 70)); last = t; draw(); busy = glass !== want; if (busy) requestAnimationFrame(step); };
  const aim = d => { want = LEAST + (1 - LEAST) * Math.min(1, d / REACH); if (want !== glass && !busy) { busy = true; last = performance.now(); requestAnimationFrame(step); } };
  name.append(canvas); measure();
  addEventListener('pointermove', e => { if (e.pointerType !== 'mouse') return; const r = name.getBoundingClientRect(); aim(Math.hypot(Math.max(r.left - e.clientX, 0, e.clientX - r.right), Math.max(r.top - e.clientY, 0, e.clientY - r.bottom))); }, { passive: true });
  document.documentElement.addEventListener('pointerleave', () => aim(REACH));
  name.addEventListener('focus', () => { if (name.matches(':focus-visible')) aim(0); }); name.addEventListener('blur', () => aim(REACH));
  let wide = innerWidth; addEventListener('resize', () => { if (innerWidth !== wide) { wide = innerWidth; measure(); } });
}

behindGlass(document.querySelector('.site-name'), 'reeded');
}
