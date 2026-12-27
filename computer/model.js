// The computer's body: a small 3D scene, drawn at low resolution in the 216 colours of an old web page.
// The camera is off to one side, but the picture plane is the front of the case. So the front keeps its shape
// wherever the camera goes, and the real text and buttons can lie exactly on top of it.
const Model = (() => {
  const D = 11, $ = i => document.getElementById(i), mini = 'mini' in $('pc').dataset;   // the small one on the homepage
  // Sizes in the scene's units: half-width, top and bottom of the case, then boxes as [left, bottom, right, top].
  const WIDE = { half: 3.6, top: 2.85, bottom: -2.85, glass: [-3.12, -1.42, 3.12, 2.42], disk: [-3.12, -2.38, -.76, -1.94], neu: [.82, -2.44, 1.62, -1.88], run: [2.1, -2.44, 3.12, -1.88], lamp: [1.86, -2.16], view: [-4.1, -3.25, 4.1, 3.3], cam: [5.2, 5.4], lean: 2.4 };
  const TALL = { half: 2.3, top: 3.4, bottom: -3.95, glass: [-2.02, -2.0, 2.02, 3.08], disk: [-1.28, -2.92, 1.28, -2.32], neu: [-2.02, -3.66, -.92, -3.06], run: [-.32, -3.66, 2.02, -3.06], lamp: [-.62, -3.36], view: [-2.42, -4.35, 2.62, 4.0], cam: [3.6, 5.6] };
  const FRAG = `precision highp float;
uniform vec2 res, cam; uniform vec4 view, glass, disk, neu, run; uniform vec3 body; uniform vec2 lamp; uniform vec3 dark, lit; uniform float on, push, pushN;
float box(vec3 p, vec3 b, float r) { vec3 q = abs(p) - b + r; return length(max(q, 0.)) + min(max(q.x, max(q.y, q.z)), 0.) - r; }
float rect(vec2 p, vec4 a, float grow, float r) { vec2 q = abs(p - (a.xy + a.zw) * .5) - (a.zw - a.xy) * .5 - grow + r; return length(max(q, 0.)) + min(max(q.x, q.y), 0.) - r; }
float bulge(vec2 p) { vec2 q = (p - (glass.xy + glass.zw) * .5) / ((glass.zw - glass.xy) * .5); return -.27 + .17 * (1. - q.x * q.x) * (1. - q.y * q.y); }
float key(vec3 p, vec4 a, float down) { float top = mix(.2, .05, down), d = rect(p.xy, a, -.02 - max(p.z, 0.) * .28, .07); vec2 q = vec2(d, abs(p.z) - top); return min(max(q.x, q.y), 0.) + length(max(q, 0.)) - .015; }
float shell(vec3 p) {
  float hh = (body.y - body.z) * .5, yc = (body.y + body.z) * .5; vec3 c = p - vec3(0., yc, 0.);
  float front = box(c + vec3(0., 0., .55), vec3(body.x, hh, .55), .17);
  float t = clamp((-1. - p.z) / 2.9, 0., 1.), k = mix(.94, .74, t); vec3 q = vec3(c.x / k, (c.y + (1. - k) * hh * .55) / k, c.z + 2.4);
  float vents = smoothstep(.0, .06, abs(fract(p.x * 2.6) - .5) - .28) * step(abs(p.x), body.x * .62) * smoothstep(.0, .1, .85 - abs(p.z + 2.3)) * step(yc, p.y);
  float back = box(q, vec3(body.x, hh, 1.55), .22) * .72 + vents * .07;
  float d = min(front, back);
  d = max(d, -max(rect(p.xy, glass, .1 + p.z * .42, .3), -.42 - p.z));
  d = max(d, -max(rect(p.xy, disk, .03, .05), -.1 - p.z));
  d = max(d, -max(min(rect(p.xy, neu, .05, .09), rect(p.xy, run, .05, .09)), -.12 - p.z));
  d = max(d, -(length(vec2(p.y - (glass.y - .2), p.z)) - .022));
  return d;
}
float tube(vec3 p) { return max(max(rect(p.xy, glass, .06, .3), p.z - bulge(p.xy)), -.9 - p.z) * .85; }
float feet(vec3 p) { vec3 c = p - vec3(0., body.z - .06, -1.5); c.x = abs(c.x) - body.x * .72; return box(c, vec3(.42, .14, 1.1), .05); }
vec2 near(vec2 a, vec2 b) { return a.x < b.x ? a : b; }
vec2 map(vec3 p) {
  vec2 r = near(vec2(shell(p), 1.), vec2(tube(p), 2.)); r = near(r, vec2(key(p, run, push), 3.)); r = near(r, vec2(key(p, neu, pushN), 4.));
  r = near(r, vec2(length((p - vec3(lamp, 0.)) * vec3(1., 1., 1.4)) - .085, 5.)); r = near(r, vec2(feet(p), 6.)); return near(r, vec2(p.y - (body.z - .2), 7.));
}
vec3 normal(vec3 p) { vec2 e = vec2(.004, 0.); return normalize(vec3(map(p + e.xyy).x - map(p - e.xyy).x, map(p + e.yxy).x - map(p - e.yxy).x, map(p + e.yyx).x - map(p - e.yyx).x)); }
float shade(vec3 p, vec3 l) { float s = 1., t = .05; for (int i = 0; i < 30; i++) { float h = map(p + l * t).x; s = min(s, 7. * h / t); t += clamp(h, .04, .5); if (s < .01 || t > 9.) break; } return clamp(s, 0., 1.); }
float bayer(vec2 p) { p = mod(floor(p), 4.); vec2 a = mod(p, 2.), b = floor(p / 2.); return (4. * mod(2. * a.x + 3. * a.y, 4.) + mod(2. * b.x + 3. * b.y, 4.) + .5) / 16.; }
void main() {
  vec2 s = mix(view.xy, view.zw, gl_FragCoord.xy / res); vec3 o = vec3(cam, ${D}.), d = normalize(vec3(s, 0.) - o), p; float t = 8.; vec2 h;
  for (int i = 0; i < 110; i++) { p = o + d * t; h = map(p); if (h.x < .002 || t > 40.) break; t += h.x * .9; }
  vec3 col = vec3(1.);
  if (t < 40.) {
    vec3 n = normal(p), l = normalize(vec3(-.55, .95, .8)), v = -d; float sun = max(dot(n, l), 0.) * shade(p + n * .01, l), sky = .5 + .5 * n.y;
    float ao = 0., w = 1.; for (int i = 1; i <= 4; i++) { float g = float(i) * .09; ao += (g - map(p + n * g).x) * w; w *= .6; } ao = clamp(1. - 1.6 * ao, 0., 1.);
    float shine = pow(max(dot(n, normalize(l + v)), 0.), 40.) * sun;
    vec3 base = vec3(.80, .75, .62); if (h.y == 3.) base = vec3(.78, .09, .05); if (h.y == 4.) base = vec3(.86, .83, .74); if (h.y == 6.) base = vec3(.2);
    if (h.y == 1.) { if (rect(p.xy, disk, .02, .05) < 0. && p.z > -.2) base = vec3(.09, .085, .08); if (rect(p.xy, glass, .04, .3) < 0. && p.z > -.55 && p.z < -.03) base = vec3(.2, .19, .17); }
    col = base * (sun * vec3(1., .96, .88) * .95 + sky * ao * vec3(.34, .37, .42) + .06) + shine * .3;
    if (h.y == 2.) { vec2 q = (p.xy - (glass.xy + glass.zw) * .5) / ((glass.zw - glass.xy) * .5); col = mix(dark, lit, on * .6 + .4) * (1.25 - .7 * dot(q, q) * .5); vec3 r = reflect(d, n); float win = smoothstep(.5, .56, r.x * -.4 + r.y * .9) * smoothstep(.72, .66, r.x * -.4 + r.y * .9); col += win * .02; }
    if (h.y == 5.) col = mix(vec3(.2, .03, .02), vec3(1., .22, .1), on) + shine * .5;
    if (h.y == 7.) { float dark = 1. - shade(p + vec3(0., .01, 0.), l) , fade = smoothstep(7., 1.5, length(p.xz - vec2(1., -1.5))) * smoothstep(0., .5, min(view.z - s.x, min(s.x - view.x, s.y - view.y))); col = vec3(1. - .62 * max(dark * .8, 1. - ao) * fade); }
    if (h.y != 7.) col += on * vec3(.9, .1, .04) * .05 / (.05 + dot(p - vec3(lamp, .1), p - vec3(lamp, .1)) * 3.);
    col = pow(clamp(col, 0., 1.), vec3(1. / 2.2));
  }
  float steps = h.y == 2. && t < 40. ? 15. : 5.; // finer on the glass, so that text stays easy to read
  col = floor(col * steps + bayer(gl_FragCoord.xy)) / steps; gl_FragColor = vec4(col, 1.);
}`;
  const BLUE = [[.016, .017, .05], [.03, .032, .11]], PHOSPHOR = [[.012, .035, .022], [.02, .075, .045]];
  let glass = BLUE, gl, at = {}, L = WIDE, now = { x: 5, y: 5.6, on: 0, push: 0, pushN: 0 }, want = { ...now }, busy = false;
  const still = matchMedia('(prefers-reduced-motion: reduce)').matches;
  function setup() {
    gl = $('body').getContext('webgl', { antialias: false, preserveDrawingBuffer: true }); if (!gl) return false;
    const pr = gl.createProgram(); for (const [k, s] of [[gl.VERTEX_SHADER, 'attribute vec2 a; void main() { gl_Position = vec4(a, 0., 1.); }'], [gl.FRAGMENT_SHADER, FRAG]]) { const x = gl.createShader(k); gl.shaderSource(x, s); gl.compileShader(x); if (!gl.getShaderParameter(x, gl.COMPILE_STATUS)) { console.error(gl.getShaderInfoLog(x)); return false; } gl.attachShader(pr, x); }
    gl.linkProgram(pr); if (!gl.getProgramParameter(pr, gl.LINK_STATUS)) return false; gl.useProgram(pr); gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
    const a = gl.getAttribLocation(pr, 'a'); gl.enableVertexAttribArray(a); gl.vertexAttribPointer(a, 2, gl.FLOAT, false, 0, 0);
    for (const n of ['res', 'cam', 'view', 'glass', 'disk', 'neu', 'run', 'body', 'lamp', 'dark', 'lit', 'on', 'push', 'pushN']) at[n] = gl.getUniformLocation(pr, n); return true;
  }
  function draw() {
    if (!gl) return; const c = gl.canvas; gl.viewport(0, 0, c.width, c.height); gl.uniform2f(at.res, c.width, c.height); gl.uniform2f(at.cam, now.x, now.y);
    for (const n of ['view', 'glass', 'disk', 'neu', 'run']) gl.uniform4f(at[n], ...L[n]); gl.uniform3f(at.body, L.half, L.top, L.bottom); gl.uniform2f(at.lamp, ...L.lamp); gl.uniform3f(at.dark, ...glass[0]); gl.uniform3f(at.lit, ...glass[1]);
    for (const n of ['on', 'push', 'pushN']) gl.uniform1f(at[n], now[n]); gl.drawArrays(gl.TRIANGLES, 0, 3);
  }
  let looked = () => {}, moved = () => {}, under = true;   // the cartridges share this camera
  // Draw only while something is moving.
  function move() { let go = false; for (const k in now) { const d = want[k] - now[k], f = k === 'x' || k === 'y' ? .12 : .45; if (Math.abs(d) > .004 && !still) { now[k] += d * f; go = true; } else now[k] = want[k]; } draw(); if (now.x !== seen[0] || now.y !== seen[1]) { seen = [now.x, now.y]; looked(); } busy = go; if (go) requestAnimationFrame(move); }
  let seen = [];
  const set = o => { Object.assign(want, o); if (!busy) { busy = true; requestAnimationFrame(move); } };
  function fit() {
    const st = $('pc'), tall = !mini && st.parentElement.clientWidth < 560; L = tall ? TALL : WIDE; st.classList.toggle('tall', tall); const [x0, y0, x1, y1] = L.view; st.style.aspectRatio = `${x1 - x0} / ${y1 - y0}`; 
    // Leave the computer in the middle if the stack fits beside it, move over a little if it nearly fits, and otherwise put the stack underneath.
    const shape = (x1 - x0) / (y1 - y0), page = document.documentElement.clientWidth - 24, side = 2.55 / (x1 - x0); under = !mini && (tall || page < 860); let wide = Math.min(st.parentElement.clientWidth, tall ? 1e4 : Math.max(560, (innerHeight - 245) * shape), 790), over = 0;
    if (mini) { const { clientWidth: w, clientHeight: h } = st.parentElement; wide = Math.min(w / (1 + side), h * shape); over = (w - wide * (1 + side)) / 2; st.style.top = (h - wide / shape) / 2 + 'px'; }
    else if (!under && page < wide * (1 + 2 * side)) { wide = Math.min(wide, page / (1 + side)); over = -Math.max(0, wide * (1 + side) / 2 + wide * side / 2 - page / 2); } st.style.width = wide + 'px'; st.style.left = over + 'px';
    for (const [id, r] of [['screen', L.glass], ['new', L.neu], ['run', L.run]]) Object.assign($(id).style, { left: (r[0] - x0) / (x1 - x0) * 100 + '%', top: (y1 - r[3]) / (y1 - y0) * 100 + '%', width: (r[2] - r[0]) / (x1 - x0) * 100 + '%', height: (r[3] - r[1]) / (y1 - y0) * 100 + '%' });
    const c = $('body'); c.width = Math.round(st.clientWidth / 2); c.height = Math.round(st.clientHeight / 2); now.x = want.x = L.cam[0]; now.y = want.y = L.cam[1]; draw(); moved();
  }
  if (!setup()) $('pc').classList.add('flat');
  new ResizeObserver(fit).observe($('pc').parentElement); addEventListener('resize', fit); fit();
  // The camera leans a little towards the mouse.
  if (!still) addEventListener('pointermove', e => { if (e.pointerType !== 'mouse' || L !== WIDE) return; const b = $('pc').getBoundingClientRect(); if (b.bottom < 0 || b.top > innerHeight) return; set({ x: L.cam[0] + L.lean * Math.max(-1, Math.min(1, (e.clientX - b.left - b.width / 2) / (b.width * .8))), y: L.cam[1] - .9 * (e.clientY / innerHeight - .5) }); });
  for (const [id, k] of [['run', 'push'], ['new', 'pushN']]) { $(id).addEventListener('pointerdown', () => set({ [k]: 1 })); for (const ev of ['pointerup', 'pointerleave', 'pointercancel']) $(id).addEventListener(ev, () => set({ [k]: 0 })); }
  return { eye: () => now, where: () => ({ L, tall: L === TALL, under, width: $('pc').clientWidth, height: $('pc').clientHeight }), watch: (f, g) => { looked = f; moved = g; }, tint: green => { glass = green ? PHOSPHOR : BLUE; draw(); }, lamp: on => set({ on: on ? 1 : 0 }) };
})();
