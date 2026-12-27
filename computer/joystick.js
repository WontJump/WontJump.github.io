// The joystick: a second small 3D scene in the same 216 colours. It leans with the finger, the mouse or the arrow keys, and springs back.
const Joystick = (() => {
  const $ = i => document.getElementById(i), EYE = [.7, 3.5, 5], AIM = [0, .41, 0], ZOOM = 3.75, ASPECT = 5 / 3, PIVOT = [-.62, .3, 0], BUTTON = [.88, .42, .12];
  const v3 = a => `vec3(${a.map(x => x.toFixed(3)).join(', ')})`;
  const FRAG = `precision highp float;
uniform vec2 res, tilt; uniform float push;
float box(vec3 p, vec3 b, float r) { vec3 q = abs(p) - b + r; return length(max(q, 0.)) + min(max(q.x, max(q.y, q.z)), 0.) - r; }
float disc(vec3 p, float r, float h, float e) { vec2 q = vec2(length(p.xz), abs(p.y)) - vec2(r, h) + e; return min(max(q.x, q.y), 0.) + length(max(q, 0.)) - e; }
vec3 top() { return ${v3(PIVOT)} + normalize(vec3(tilt.x * .62, 1., -tilt.y * .62)) * 1.22; }
float rod(vec3 p, vec3 a, vec3 b, float r) { vec3 q = p - a, s = b - a; return length(q - s * clamp(dot(q, s) / dot(s, s), 0., 1.)) - r; }
vec2 near(vec2 a, vec2 b) { return a.x < b.x ? a : b; }
vec2 map(vec3 p) {
  float slope = p.y + .05 * p.z; vec2 r = vec2(max(box(p, vec3(1.6, .32, 1.02), .1), slope - .3), 1.);
  r = near(r, vec2(disc(p - ${v3(PIVOT)}, .56, .06, .03), 2.));
  vec3 a = ${v3(PIVOT)}, t = top(), n = normalize(t - a); float along = dot(p - a, n), wide = length(p - a - n * along);
  r = near(r, vec2(max(wide - .4 + clamp(along, 0., .5) * .56 + .025 * cos(along * 44.), max(along - .42, -along - .1)) * .7, 2.));
  r = near(r, vec2(rod(p, a, t, .09), 3.)); r = near(r, vec2(length(p - t) - .32, 4.));
  r = near(r, vec2(disc(p - vec3(.88, .3, .12), .46, .06, .03), 2.)); r = near(r, vec2(disc(p - vec3(.88, .42 - push * .11, .12), .36, .1, .06), 4.));
  return near(r, vec2(p.y + .32, 7.));
}
vec3 normal(vec3 p) { vec2 e = vec2(.004, 0.); return normalize(vec3(map(p + e.xyy).x - map(p - e.xyy).x, map(p + e.yxy).x - map(p - e.yxy).x, map(p + e.yyx).x - map(p - e.yyx).x)); }
float shade(vec3 p, vec3 l) { float s = 1., t = .04; for (int i = 0; i < 24; i++) { float h = map(p + l * t).x; s = min(s, 8. * h / t); t += clamp(h, .03, .4); if (s < .01 || t > 5.) break; } return clamp(s, 0., 1.); }
float bayer(vec2 p) { p = mod(floor(p), 4.); vec2 a = mod(p, 2.), b = floor(p / 2.); return (4. * mod(2. * a.x + 3. * a.y, 4.) + mod(2. * b.x + 3. * b.y, 4.) + .5) / 16.; }
void main() {
  vec2 s = gl_FragCoord.xy / res * 2. - 1.; vec3 o = ${v3(EYE)}, f = normalize(${v3(AIM)} - o), r = normalize(cross(f, vec3(0., 1., 0.))), u = cross(r, f), d = normalize(f * ${ZOOM} + r * s.x * ${ASPECT.toFixed(4)} + u * s.y), p; float t = 3.; vec2 h;
  for (int i = 0; i < 90; i++) { p = o + d * t; h = map(p); if (h.x < .002 || t > 20.) break; t += h.x * .9; }
  vec3 col = vec3(1.);
  if (t < 20.) {
    vec3 n = normal(p), l = normalize(vec3(-.55, .95, .6)); float dark = shade(p + n * .01, l), sun = max(dot(n, l), 0.) * dark, sky = .5 + .5 * n.y, shine = pow(max(dot(n, normalize(l - d)), 0.), 40.) * sun;
    float ao = 0., w = 1.; for (int i = 1; i <= 4; i++) { float g = float(i) * .07; ao += (g - map(p + n * g).x) * w; w *= .6; } ao = clamp(1. - 1.8 * ao, 0., 1.);
    vec3 base = vec3(.80, .75, .62); if (h.y == 2.) base = vec3(.1, .095, .09); if (h.y == 3.) base = vec3(.55, .55, .58); if (h.y == 4.) base = vec3(.78, .09, .05);
    col = base * (sun * vec3(1., .96, .88) * .95 + sky * ao * vec3(.34, .37, .42) + .06) + shine * (h.y == 1. ? .15 : .55);
    if (h.y == 7.) col = vec3(1. - .6 * max((1. - dark) * .8, 1. - ao) * smoothstep(3.4, 1.6, length(p.xz)));
    col = pow(clamp(col, 0., 1.), vec3(1. / 2.2));
  }
  gl_FragColor = vec4(floor(col * 5. + bayer(gl_FragCoord.xy)) / 5., 1.);
}`;
  const c = $('joy'), gl = c.getContext('webgl', { antialias: false, preserveDrawingBuffer: true }), still = matchMedia('(prefers-reduced-motion: reduce)').matches;
  const now = { x: 0, y: 0, vx: 0, vy: 0, push: 0 }, want = { x: 0, y: 0, push: 0 }; let at = null, busy = false, last = 0;
  if (gl) {
    const pr = gl.createProgram(); let ok = true; for (const [k, s] of [[gl.VERTEX_SHADER, 'attribute vec2 a; void main() { gl_Position = vec4(a, 0., 1.); }'], [gl.FRAGMENT_SHADER, FRAG]]) { const x = gl.createShader(k); gl.shaderSource(x, s); gl.compileShader(x); if (!gl.getShaderParameter(x, gl.COMPILE_STATUS)) { console.error(gl.getShaderInfoLog(x)); ok = false; } gl.attachShader(pr, x); }
    gl.linkProgram(pr); if (ok && gl.getProgramParameter(pr, gl.LINK_STATUS)) { gl.useProgram(pr); gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW); const a = gl.getAttribLocation(pr, 'a'); gl.enableVertexAttribArray(a); gl.vertexAttribPointer(a, 2, gl.FLOAT, false, 0, 0); at = {}; for (const n of ['res', 'tilt', 'push']) at[n] = gl.getUniformLocation(pr, n); }
  }
  if (!at) $('pad').classList.add('plain');
  function draw() { if (!at) return; gl.viewport(0, 0, c.width, c.height); gl.uniform2f(at.res, c.width, c.height); gl.uniform2f(at.tilt, now.x, now.y); gl.uniform1f(at.push, now.push); gl.drawArrays(gl.TRIANGLES, 0, 3); }
  // A spring with a little bounce. It draws only while something is moving.
  function move(t) {
    const steps = Math.max(1, Math.min(12, Math.round((t - last) / 8))); last = t; let go = false;
    for (let i = 0; i < steps; i++) for (const k of ['x', 'y']) { const v = 'v' + k; now[v] = (now[v] + (want[k] - now[k]) * .1) * .76; now[k] += now[v]; }
    now.push += (want.push - now.push) * Math.min(1, .3 * steps);
    for (const k of ['x', 'y', 'push']) if (Math.abs(want[k] - now[k]) > .004 || Math.abs(now['v' + k] || 0) > .004) go = true;
    if (!go || still) { Object.assign(now, want, { vx: 0, vy: 0 }); go = false; }
    draw(); busy = go; if (go) requestAnimationFrame(move);
  }
  const set = o => { Object.assign(want, o); if (!busy) { busy = true; last = performance.now(); requestAnimationFrame(move); } };
  // Where a point of the scene lands on the picture, so that fingers find the stick and the button.
  const sub = (a, b) => a.map((x, i) => x - b[i]), dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0), cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], unit = a => { const l = Math.hypot(...a); return a.map(x => x / l); };
  const f = unit(sub(AIM, EYE)), r = unit(cross(f, [0, 1, 0])), u = cross(r, f), land = p => { const q = sub(p, EYE), z = dot(q, f); return [50 + 50 * dot(q, r) * ZOOM / z / ASPECT, 50 - 50 * dot(q, u) * ZOOM / z]; };
  for (const [id, p] of [['stick', [PIVOT[0], PIVOT[1] + .75, 0]], ['fire', BUTTON]]) { const [x, y] = land(p); $(id).style.left = x + '%'; $(id).style.top = y + '%'; }
  new ResizeObserver(() => { if (!c.clientWidth) return; c.width = Math.round(c.clientWidth / 2); c.height = Math.round(c.clientHeight / 2); draw(); }).observe(c);
  return { lean: (x, y) => set({ x, y }), push: on => set({ push: on ? 1 : 0 }) };
})();
