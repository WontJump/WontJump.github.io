// The moving picture at the top of the homepage. Each visit shows a different scene, and all of them come up before any repeats.
// Add "?scene=pong" (or computer, probability-map, track-b-map, zigzag) to the address to see a particular one.
{
const SCENES = {
  'computer': { say: 'A computer simulated one logic gate at a time, playing HOOM.', go: 'Use the computer', alt: 'A small retro computer beside a stack of cartridges, playing a first-person shooter.', css: 'assets/css/computer.css', js: ['hardware', 'fast', 'engine', 'system', 'software', 'machine', 'model', 'stack', 'mini'].map(f => `computer/${f}.js`),
    html: '<span class="mini"><span id="pc" data-mini><canvas id="body"></canvas><span id="screen"><span class="top"><span>CATEGORICAL COMPUTER</span><span id="status">RUNNING</span></span><canvas id="tv" width="64" height="48"></canvas></span><span id="new" class="key">NEW</span><span id="run" class="key">STOP</span></span><span id="rack"><canvas id="carts"></canvas></span></span>' },
  'pong': { say: 'Two computers playing Pong. Neither can see the ball.', go: 'Play it yourself', alt: 'Two computers playing Pong. The ball is shown only as a cloud of places it could be.', js: ['pong/engine.js', 'pong/mini.js'] },
  'probability-map': { say: 'A train crossing the map of what probability theory is for.', go: 'Explore the map', alt: 'A train running along a line of a tube map.', css: 'assets/css/map.css', js: ['assets/js/tube.js', 'probability-map/data.js', 'probability-map/layout-data.js', 'assets/js/train.js'] },
  'track-b-map': { say: 'A train crossing the map of what Track B theoretical computer science is for.', go: 'Explore the map', alt: 'A train running along a line of a tube map.', css: 'assets/css/map.css', js: ['assets/js/tube.js', 'track-b-map/data.js', 'track-b-map/layout-data.js', 'assets/js/train.js'] },
  'zigzag': { say: 'A category theory proof, done by pulling strings.', go: 'Solve one yourself', alt: 'A string diagram changing step by step until it matches its goal.', js: ['zigzag/engine.js', 'zigzag/mini.js'] },
};
const $ = i => document.getElementById(i), me = document.currentScript, root = me.dataset.root, v = me.dataset.v, box = $('scene'), btn = $('scene-stop'), ids = Object.keys(SCENES);

function choose() {
  const asked = new URLSearchParams(location.search).get('scene'); if (SCENES[asked]) return asked;
  let was = {}; try { was = JSON.parse(localStorage.getItem('home-scenes')) || {}; } catch (_) {}
  let left = (Array.isArray(was.left) ? was.left : []).filter(i => SCENES[i]);
  if (!left.length) { left = ids.map(i => [Math.random(), i]).sort((a, b) => a[0] - b[0]).map(x => x[1]); if (left[0] === was.last) left.push(left.shift()); }
  const id = left.shift(); try { localStorage.setItem('home-scenes', JSON.stringify({ left, last: id })); } catch (_) {}
  return id;
}

const id = choose(), s = SCENES[id];
$('scene-say').textContent = s.say; $('scene-go').textContent = s.go; $('scene-go').href = box.href = `${root}${id}/`;
box.setAttribute('aria-label', `${s.alt} ${s.go}.`); box.parentElement.hidden = false;

// A scene calls Home.run with resize(width, height, pixels per point), tick(seconds) and draw(). It moves only while it can be seen.
window.Home = {
  box,
  canvas() { const c = document.createElement('canvas'); box.prepend(c); return c; },
  strip() { const p = document.createElement('span'); p.className = 'strip'; box.append(p); return p; },
  run({ resize, tick, draw }) {
    let stopped = matchMedia('(prefers-reduced-motion: reduce)').matches, seen = true, going = false, last = 0;
    const frame = now => { if (stopped || !seen || document.hidden) { going = false; return; } tick(Math.min(.05, Math.max(0, now - last) / 1000)); last = now; draw(); requestAnimationFrame(frame); };
    const go = () => { btn.textContent = stopped ? 'Start' : 'Pause'; if (!going && !stopped && seen && !document.hidden) { going = true; last = performance.now(); requestAnimationFrame(frame); } };
    btn.onclick = () => { stopped = !stopped; go(); };
    new IntersectionObserver(es => { seen = es[es.length - 1].isIntersecting; go(); }).observe(box);
    document.addEventListener('visibilitychange', go);
    // Draw at once, and again whenever the browser may have thrown the picture away, rather than trusting it to ask.
    const fresh = () => { if (box.clientWidth) { resize(box.clientWidth, box.clientHeight, devicePixelRatio || 1); draw(); } };
    fresh(); new ResizeObserver(fresh).observe(box); addEventListener('pageshow', fresh); document.addEventListener('visibilitychange', () => { if (!document.hidden) fresh(); });
    btn.hidden = false; go();
  }
};
// Everything is fetched at once and run in order. A file that fails or stalls is asked for again, twice, before giving up.
const fetchAll = files => files.forEach(f => { const l = document.createElement('link'); l.rel = 'preload'; l.as = /css$/.test(f) ? 'style' : 'script'; l.href = `${root}${f}?v=${v}`; document.head.append(l); });
const once = (file, again) => new Promise((yes, no) => {
  const css = /css$/.test(file), e = document.createElement(css ? 'link' : 'script'), url = `${root}${file}?v=${v}${again ? '&again=' + again : ''}`, late = setTimeout(() => { e.remove(); no(); }, 7000);
  if (css) { e.rel = 'stylesheet'; e.href = url; } else e.src = url;
  e.onload = () => { clearTimeout(late); yes(); }; e.onerror = () => { clearTimeout(late); e.remove(); no(); }; document.head.append(e); });
const pause = ms => new Promise(r => setTimeout(r, ms));
async function get(file) { for (let i = 0; ; i++) try { return await once(file, i); } catch (_) { if (i === 2) throw file; await pause(600 * (i + 1)); } }
(async () => {
  const files = [...(s.css ? [s.css] : []), ...s.js]; fetchAll(files);
  try { for (const f of files) { if (s.html && f === s.js[0]) box.innerHTML = s.html; await get(f); } } catch (_) { box.hidden = true; }
})();
}
