// The moving picture at the top of the homepage. Each visit shows a different scene, and all of them come up before any repeats.
// Add "?scene=pong" (or probability-map, track-b-map, zigzag) to the address to see a particular one.
{
const SCENES = {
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
    new IntersectionObserver(([e]) => { seen = e.isIntersecting; go(); }).observe(box);
    document.addEventListener('visibilitychange', go);
    new ResizeObserver(() => { resize(box.clientWidth, box.clientHeight, devicePixelRatio || 1); draw(); }).observe(box);
    btn.hidden = false; go();
  }
};
const load = src => { const e = document.createElement('script'); e.src = `${root}${src}?v=${v}`; e.async = false; e.onerror = () => { box.hidden = true; }; document.head.append(e); };
if (s.css) { const l = document.createElement('link'); l.rel = 'stylesheet'; l.href = `${root}${s.css}?v=${v}`; l.onload = l.onerror = () => s.js.forEach(load); document.head.append(l); } else s.js.forEach(load);
}
