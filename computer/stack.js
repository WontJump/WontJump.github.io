// The cartridges: a stack beside the computer, in the same 3D scene and seen by the same camera, on a see-through canvas laid over it.
// The one you pick slides out, flies across and goes into the slot. On a narrow screen they go underneath, in a few piles.
const Stack = (() => {
  const $ = i => document.getElementById(i), GAME = ['#cc3333', '#fff'], PROGRAM = ['#ffcc33', '#2a2410'], CHANCE = ['#006666', '#fff'], LAWS = ['#333399', '#fff'], KERNEL = ['#663366', '#fff'], BLANK = ['#ffffcc', '#2a2410'];
  const KIND = { 'HOOM, the game': GAME, 'Cloud Pong': GAME, 'Functor laws, tested': LAWS, 'Laws of chance, tested': LAWS, 'Monty Hall': CHANCE, 'A coin of unknown bias': CHANCE, 'Find the walker': CHANCE, 'Crash and survive': KERNEL, 'Break-in attempt': KERNEL };
  const mini = 'mini' in $('pc').dataset, items = [...SAMPLES.map(([n]) => [n, ...(KIND[n] || PROGRAM)]), ['Your program', ...BLANK]], N = items.length, still = matchMedia('(prefers-reduced-motion: reduce)').matches;
  const FRAG = `precision highp float;
uniform vec2 res, cam; uniform vec4 view; uniform vec3 size; uniform float ground, middle, spread; uniform vec4 c[${N}]; uniform vec3 ink[${N}];
float box(vec3 p, vec3 b, float r) { vec3 q = abs(p) - b + r; return length(max(q, 0.)) + min(max(q.x, max(q.y, q.z)), 0.) - r; }
float cart(vec3 p, vec4 a) {
  vec3 q = p - a.xyz + vec3(0., 0., size.z); float d = box(q, size, .045);
  d = max(d, .03 - length(vec2(abs(q.x) - size.x, q.y)));                                       // a groove along each side
  d = max(d, -box(q - vec3(0., size.y, -size.z * .1), vec3(size.x * .78, .025, size.z * .62), .01)); // a hollow for the label on top
  return a.w > .5 ? max(d, -.09 - p.z) : d;                                                     // the rest is inside the computer
}
vec2 map(vec3 p) { vec2 r = vec2(p.y - ground, -1.); for (int i = 0; i < ${N}; i++) { float d = cart(p, c[i]); if (d < r.x) r = vec2(d, float(i)); } return r; }
vec3 normal(vec3 p) { vec2 e = vec2(.004, 0.); return normalize(vec3(map(p + e.xyy).x - map(p - e.xyy).x, map(p + e.yxy).x - map(p - e.yxy).x, map(p + e.yyx).x - map(p - e.yyx).x)); }
float shade(vec3 p, vec3 l) { float s = 1., t = .04; for (int i = 0; i < 24; i++) { float h = map(p + l * t).x; s = min(s, 7. * h / t); t += clamp(h, .04, .5); if (s < .01 || t > 7.) break; } return clamp(s, 0., 1.); }
float bayer(vec2 p) { p = mod(floor(p), 4.); vec2 a = mod(p, 2.), b = floor(p / 2.); return (4. * mod(2. * a.x + 3. * a.y, 4.) + mod(2. * b.x + 3. * b.y, 4.) + .5) / 16.; }
void main() {
  vec2 s = mix(view.xy, view.zw, gl_FragCoord.xy / res); vec3 o = vec3(cam, 11.), d = normalize(vec3(s, 0.) - o), p; float t = 7.; vec2 h;
  for (int i = 0; i < 90; i++) { p = o + d * t; h = map(p); if (h.x < .002 || t > 40.) break; t += h.x * .92; }
  gl_FragColor = vec4(0.); if (t > 40.) return;
  vec3 n = normal(p), l = normalize(vec3(-.55, .95, .8)); float lit = shade(p + n * .01, l), sun = max(dot(n, l), 0.) * lit, sky = .5 + .5 * n.y;
  float ao = 0., w = 1.; for (int i = 1; i <= 4; i++) { float g = float(i) * .07; ao += (g - map(p + n * g).x) * w; w *= .6; } ao = clamp(1. - 1.7 * ao, 0., 1.);
  if (h.y < 0.) { float fade = smoothstep(size.x + 1.7, size.x * .8, length(vec2(max(abs(p.x - middle) - spread, 0.), p.z + size.z))) * smoothstep(0., .4, min(view.z - s.x, s.y - view.y)); gl_FragColor = vec4(0., 0., 0., floor(.55 * max((1. - lit) * .8, 1. - ao) * fade * 5. + bayer(gl_FragCoord.xy)) / 5.); return; }
  vec3 q, col, tone; for (int i = 0; i < ${N}; i++) if (abs(h.y - float(i)) < .5) { q = p - c[i].xyz; tone = ink[i]; }
  if (n.z > .7 && abs(q.x) < size.x - .09 && abs(q.y) < size.y - .045) { gl_FragColor = vec4(tone, 1.); return; }   // the label is flat colour, so its words stay clear
  vec3 base = vec3(.13, .125, .12); if (n.y > .7 && abs(q.x) < size.x * .77 && q.y < size.y - .01) base = abs(q.z + size.z * 1.1 - .12) < .09 ? vec3(.85) : tone * tone;
  col = pow(clamp(base * (sun * vec3(1., .96, .88) * .95 + sky * ao * vec3(.34, .37, .42) + .06) + pow(max(dot(n, normalize(l - d)), 0.), 30.) * sun * .25, 0., 1.), vec3(1. / 2.2));
  gl_FragColor = vec4(floor(col * 5. + bayer(gl_FragCoord.xy)) / 5., 1.);
}`;
  const rack = $('rack'), canvas = $('carts'), gl = canvas.getContext('webgl', { antialias: false, preserveDrawingBuffer: true }), rgb = s => [1, 3, 5].map(i => parseInt(s.slice(i, i + 2), 16) / 255); let at = null;
  if (gl) {
    const pr = gl.createProgram(); let ok = true; for (const [k, s] of [[gl.VERTEX_SHADER, 'attribute vec2 a; void main() { gl_Position = vec4(a, 0., 1.); }'], [gl.FRAGMENT_SHADER, FRAG]]) { const x = gl.createShader(k); gl.shaderSource(x, s); gl.compileShader(x); if (!gl.getShaderParameter(x, gl.COMPILE_STATUS)) { console.error(gl.getShaderInfoLog(x)); ok = false; } gl.attachShader(pr, x); }
    gl.linkProgram(pr); if (ok && gl.getProgramParameter(pr, gl.LINK_STATUS)) { gl.useProgram(pr); gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW); const a = gl.getAttribLocation(pr, 'a'); gl.enableVertexAttribArray(a); gl.vertexAttribPointer(a, 2, gl.FLOAT, false, 0, 0); at = {}; for (const n of ['res', 'cam', 'view', 'size', 'ground', 'middle', 'spread', 'c', 'ink']) at[n] = gl.getUniformLocation(pr, n); gl.uniform3fv(at.ink, items.flatMap(x => rgb(x[1]))); }
  }
  const words = document.createElement('canvas'), pen = words.getContext('2d'); words.id = 'words'; words.setAttribute('aria-hidden', 'true'); if (at) rack.append(words); else rack.classList.add('plain');

  const carts = items.map(() => ({ x: 0, y: 0, z: 0, path: [], over: false })); let P = null, loaded = 0, busy = false, last = 0, hold = 0;
  // The piles, each from the top down. The first cartridge starts in the computer.
  let piles = [items.map((_, i) => i).slice(1)];
  const deal = n => { const all = piles.flat(), size = Math.ceil(all.length / n); return Array.from({ length: n }, (_, k) => all.slice(k * size, (k + 1) * size)); };
  const smallest = () => piles.reduce((a, b) => b.length < a.length ? b : a);
  const home = i => { const k = piles.findIndex(p => p.includes(i)); return { x: P.middle + (k - (P.piles - 1) / 2) * P.apart + ((i * 37 % 11) / 11 - .5) * P.half * .06, y: P.ground + P.pitch * (piles[k].length - piles[k].indexOf(i) - .5), z: 0 }; }, slot = () => ({ x: (P.disk[0] + P.disk[2]) / 2, y: (P.disk[1] + P.disk[3]) / 2, z: .05 });
  const buttons = items.map(([name, back, front], i) => { const b = document.createElement(mini ? 'span' : 'button'); b.className = 'cart'; b.textContent = name; b.style.cssText = `--back: ${back}; --front: ${front}`; b.onclick = () => { if (i !== loaded) api.pick(i); else if (P.under) rack.scrollIntoView({ block: 'center', behavior: still ? 'auto' : 'smooth' }); };
    rack.append(b); if (mini) return b; const over = on => () => { carts[i].over = on; wake(); }; b.onpointerenter = e => { if (e.pointerType === 'mouse') over(true)(); }; b.onfocus = () => { if (b.matches(':focus-visible')) over(true)(); }; b.onpointerleave = b.onblur = over(false); return b; });

  // The outline of the part of a cartridge that is nearer than some depth, as seen by the camera.
  function outline(c, from, cx, cy) {
    const pts = [], h = P.pitch * .47; for (const z of [Math.max(from, c.z - P.deep), c.z]) for (const x of [c.x - P.half, c.x + P.half]) for (const y of [c.y - h, c.y + h]) { const k = 11 / (11 - z); pts.push([cx + (x - cx) * k, cy + (y - cy) * k]); }
    pts.sort((a, b) => a[0] - b[0] || a[1] - b[1]); const turn = (a, b, c) => (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]), half = ps => { const o = []; for (const p of ps) { while (o.length > 1 && turn(o[o.length - 2], o[o.length - 1], p) <= 0) o.pop(); o.push(p); } o.pop(); return o; };
    return [...half(pts), ...half(pts.reverse())];
  }
  // The names are drawn at full sharpness over the pixels, leaving out whatever a nearer cartridge covers.
  function name(cx, cy) {
    const d = words.width / P.wide, X = x => (x - P.view[0]) * P.unit, Y = y => (P.view[3] - y) * P.unit; pen.setTransform(d, 0, 0, d, 0, 0); pen.clearRect(0, 0, P.wide, P.high); pen.textAlign = 'center'; pen.textBaseline = 'middle';
    carts.forEach((c, i) => { pen.save(); for (const o of carts) if (o.z > c.z + .01) { pen.beginPath(); pen.rect(0, 0, P.wide, P.high); outline(o, c.z, cx, cy).forEach(([x, y], j) => pen[j ? 'lineTo' : 'moveTo'](X(x), Y(y))); pen.closePath(); pen.clip('evenodd'); }
      const k = 11 / (11 - c.z); pen.font = `bold ${P.type * k}px Monaco, Menlo, Consolas, monospace`; pen.fillStyle = items[i][2]; pen.fillText(items[i][0], X(cx + (c.x - cx) * k), Y(cy + (c.y - cy) * k)); pen.restore(); });
  }
  function draw() {
    if (!P) return; const [x0, , , y1] = P.view, edge = P.edge, { x: cx, y: cy } = Model.eye(), s = slot();
    carts.forEach((c, i) => { const k = 11 / (11 - c.z), b = buttons[i].style, u = P.unit; b.transform = `translate(${((cx + (c.x - cx) * k) - edge) * u}px, ${(y1 - (cy + (c.y - cy) * k)) * u - P.above}px) translate(-50%, -50%) scale(${k.toFixed(4)})`; b.zIndex = c.z > .5 ? 3 : 2; });
    if (!at) return; name(cx, cy); const w = canvas.width, h = canvas.height, far = carts.some(c => c.path.length), px = x => Math.round((x - x0) / (P.view[2] - x0) * w), py = y => Math.round((y - P.view[1]) / (y1 - P.view[1]) * h);
    gl.viewport(0, 0, w, h); gl.uniform2f(at.res, w, h); gl.uniform2f(at.cam, cx, cy); gl.uniform4f(at.view, ...P.view); gl.uniform3f(at.size, P.half, P.pitch * .47, P.deep / 2); gl.uniform1f(at.ground, P.ground); gl.uniform1f(at.middle, P.middle); gl.uniform1f(at.spread, P.apart * (P.piles - 1) / 2);
    gl.uniform4fv(at.c, carts.flatMap(c => [c.x, c.y, c.z, Math.abs(c.x - s.x) < .02 && Math.abs(c.y - s.y) < .02 ? 1 : 0])); gl.disable(gl.SCISSOR_TEST); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT); gl.enable(gl.SCISSOR_TEST);
    // At rest only the stack and the slot need drawing.
    const parts = far ? [P.view] : [P.under ? [x0, P.view[1], P.view[2], P.floor] : [P.floor, P.view[1], P.view[2], P.view[3]], [P.disk[0] - .15, P.disk[1] - .15, P.disk[2] + .15, P.disk[3] + .15]];
    for (const [a, b, c, d] of parts) { gl.scissor(px(a), py(b), px(c) - px(a), py(d) - py(b)); gl.drawArrays(gl.TRIANGLES, 0, 3); }
  }
  function move(t) {
    const dt = Math.min(50, t - last); last = t; let go = false;
    carts.forEach((c, i) => {
      if (c.path.length) { go = true; const [to, ms, arc = 0] = c.path[0]; if (!c.from) { c.from = { x: c.x, y: c.y, z: c.z }; c.t = 0; } c.t = Math.min(1, c.t + dt / ms); const e = c.t * c.t * (3 - 2 * c.t); for (const k of ['x', 'y', 'z']) c[k] = c.from[k] + (to[k] - c.from[k]) * e; c.y += arc * Math.sin(Math.PI * e); if (c.t === 1) { Object.assign(c, to); c.path.shift(); c.from = null; } return; }
      const w = i === loaded ? slot() : home(i); if (i !== loaded && c.over) { if (P.under) w.x -= .1; else w.z = .22; } if (t < hold && i !== loaded) { go = true; return; }
      for (const k of ['x', 'y', 'z']) { const g = w[k] - c[k]; if (Math.abs(g) > .003) { c[k] += g * (1 - Math.exp(-dt / 55)); go = true; } else c[k] = w[k]; } });
    draw(); busy = go; if (go) requestAnimationFrame(move);
  }
  const settle = () => { carts.forEach((c, i) => { c.path = []; c.from = null; Object.assign(c, i === loaded ? slot() : home(i)); }); draw(); };
  const wake = () => { if (!P) return; if (still) return settle(); if (!busy) { busy = true; last = performance.now(); requestAnimationFrame(move); } };
  function insert(i, now) {
    const old = loaded; loaded = i; if (old !== i) { // the one that comes out goes on top of the smallest pile, so they slowly get out of order
      const from = piles.find(p => p.includes(i)); from.splice(from.indexOf(i), 1); smallest().unshift(old);
      piles.flat().forEach(k => rack.append(buttons[k])); }   // so that Tab follows the piles too
    buttons.forEach((b, k) => { b.setAttribute('aria-pressed', k === i); b.title = k === i ? 'In the computer' : ''; b.classList.toggle('in', k === i); }); if (!P || old === i) return; if (now || still) return settle();
    const c = carts[i], b = carts[old], s = slot(), h = home(old), out = p => ({ x: p.x, y: p.y, z: P.out }); c.over = false; c.from = b.from = null; hold = performance.now() + 230;
    // Straight out of the pile, across, level with the slot, then straight in. The part that is past the front of the case is cut away.
    c.path = [[out(c), 220], [out(s), 380, .5], [s, 340]]; b.path = [[out(b), 260], [out(h), 380, -.3], [h, 220]]; wake();
  }
  // Where everything goes, in the units of the computer's scene.
  function place() {
    const { L, tall, under, width, height } = Model.where(), [x0, y0, x1, y1] = L.view, unit = width / (x1 - x0), half = tall ? 1.15 : 1.1, pitch = tall ? .54 : .38, deep = under ? 1.1 : 1.7, count = !under ? 1 : tall ? 2 : 3; if (piles.length !== count) { piles = deal(count); piles.flat().forEach(k => rack.append(buttons[k])); } const room = pitch * Math.max(...piles.map(p => p.length));
    P = { piles: count, apart: tall ? 2.4 : 2.65, unit, half, pitch, deep, under, disk: L.disk, above: height, middle: under ? 0 : x1 + 1.12, ground: under ? y0 - 1.15 - room : L.bottom - .2 }; P.floor = under ? y0 - .02 : x1 - .02;
    // Coming towards the camera makes a cartridge look bigger, so the canvas reaches past the computer to the left and below.
    P.out = deep + .1; P.edge = x0; const k = 11 / (11 - P.out), [ex, ey] = L.cam, far = ex + (L.lean || 0), left = far - (far - (P.disk[0] + P.disk[2]) / 2 + half) * k, foot = under ? P.ground - .45 : y0;
    P.view = [Math.min(x0, left - .1), Math.min(foot, ey + .5 - (ey + .5 - P.ground) * k - .1), under ? x1 : x1 + 2.55, y1]; const w = (P.view[2] - P.view[0]) * unit, h = (y1 - P.view[1]) * unit;
    P.wide = w; P.high = h; P.type = unit * (tall ? .155 : .138); rack.style.cssText = `width: ${width}px; height: ${under ? (y1 - foot) * unit - height : 0}px; --below: ${h - height}px; left: ${$('pc').style.left || 0}; top: ${mini ? $('pc').offsetTop + height + 'px' : 0}; font-size: ${P.type}px`; rack.classList.toggle('under', under); canvas.style.cssText = `top: ${-height}px; left: ${(P.view[0] - x0) * unit}px; width: ${w}px; height: ${h}px`; canvas.width = Math.round(w / 2); canvas.height = Math.round(h / 2); words.style.cssText = canvas.style.cssText; const dots = devicePixelRatio || 1; words.width = Math.round(w * dots); words.height = Math.round(h * dots);
    buttons.forEach(b => { b.style.width = half * 2 * unit + 'px'; b.style.height = pitch * unit + 'px'; }); settle();
  }
  const api = { insert, pick: () => {}, loaded: () => loaded, own: N - 1 }; Model.watch(draw, place); place(); return api;
})();
