// The page around the computer: the screen, the cartridges and the games.
{
// The page leaves out some of the panels this can fill in. Writing to a missing one does nothing.
const absent = {}, $ = id => document.getElementById(id) || (absent[id] = absent[id] || Object.assign(document.createElement('div'), { value: id === 'eng' ? 'gates' : '' })), notes = !!document.getElementById('verdict'), esc = s => String(s).replace(/[&<>"']/g, c => '&#' + c.charCodeAt(0) + ';'), num = n => n.toLocaleString('en-US');
const gatesN = ENGINE.circuit.gates.length;
let step; try { new Function('return 1')(); step = 'fast'; } catch (e) { step = null; $('eng').value = 'spec'; $('eng').disabled = true; }   // the engine writes programs, which some browsers forbid
let m = null, im = null, expect = null, raf = 0, runId = 0;
const keysOf = () => [...$('keys').value].map(c => c.charCodeAt(0) & 0x3fff);
const WHYNOT = { 'waiting for input': 'waits for input that never comes' };
let seed = 0;
const chances = i => { const t = tosses(seed); return { toss: () => t(i) }; };   // the machine and the mathematics are given the same tosses
const fuel = p => p.asm.labels.has('rt_coin') ? 2e7 : 5e6;   // sampling takes many tries
function meanings(im) { let inp = [], ok = true; return im.progs.map((p, i) => { if (p.raw || !ok) { ok = false; return null; } const r = SW.meaning(p.all, inp, im.n === 1 ? keysOf() : [], fuel(p), chances(i)); inp = r.sent; if (r.end !== 'done') ok = i === im.n - 1; return r; }); }
function independent(im) { // a process that never receives can be given a meaning on its own
  return im.progs.map((p, i) => p.raw ? null : expect[i] || (/\brecv\b/.test(SW.split($('src').value)[i][0]) ? null : SW.meaning(p.all, [], [], fuel(p), chances(i)))); }
// ---- games: a program that draws takes over the screen
const tv = $('tv'), g2 = tv.getContext('2d'), pixels = g2.createImageData(64, 48), G = SW.SCREEN, touch = matchMedia('(hover: none)').matches, keep = (k, v) => { try { localStorage.setItem(k, v); } catch (_) {} }, kept = k => { try { return localStorage.getItem(k); } catch (_) { return null; } };
let game = '', odds = '–', held = 0, tapped = 0, due = 0, asked = 0, spare = 0, slow = 0, fpsAt = 0, fpsN = 0, fps = 0, mute = kept('hoom-quiet') === '1', green = kept('crt-green') === '1', best = +kept('hoom-best') || 0, was = [100, 20, -2], began = 0, time = '', audio = null;
// The tube glows in one colour, so a picture becomes sixteen shades of green. Reds are lifted, or the fire would be lost in the dark.
const GREEN = ART.palette.map(([r, g, b]) => { const l = Math.round(Math.min(1, (r * .5 + g * .42 + b * .3) / 255) ** .8 * 15) / 15; return [10 + 168 * l * l, 28 + 216 * l, 24 + 40 * l + 128 * l * l]; });
const onGates = () => $('eng').value === 'gates';
const pace = () => { $('pace').textContent = `Running on ${onGates() ? 'logic gates' : 'the specification'}${fps ? `, ${fps.toFixed(0)} frames a second` : ''}`; $('faster').textContent = onGates() ? 'Skip the gates' : 'Use the gates'; $('mute').textContent = mute ? 'Sound off' : 'Sound on'; $('tint').textContent = green ? 'Green screen' : 'Colour screen'; };
const swap = () => { fps = fpsN = 0; fpsAt = performance.now(); if (m && m.on) { m.engine(onGates() ? step : null); $('nmach').textContent = onGates() ? 'Gates' : 'Specification'; $('ncode').textContent = onGates() ? num(gatesN) + ' of them' : 'plain code'; } pace(); };
$('faster').onclick = () => { if ($('eng').disabled) return; $('eng').value = onGates() ? 'spec' : 'gates'; swap(); };
$('mute').onclick = () => { mute = !mute; keep('hoom-quiet', mute ? '1' : '0'); pace(); };
const tint = () => { $('pc').classList.toggle('mono', green); Model.tint(green); if (m && im.graphics) paintTV(m.mem); pace(); };
$('tint').onclick = () => { green = !green; keep('crt-green', green ? '1' : '0'); tint(); };
const press = (k, on) => { if (on) { wake(); held |= 1 << k; tapped |= 1 << k; } else held &= ~(1 << k); lean(); };
// Sound effects, made from noise and tones. They follow the numbers the program reports.
const wake = () => { try { audio = audio || new (window.AudioContext || window.webkitAudioContext)(); if (audio.state === 'suspended') audio.resume(); } catch (_) {} };
const tone = (from, to, secs, type = 'square', vol = .08, at = 0) => { if (!audio || mute) return; const t = audio.currentTime + at, o = audio.createOscillator(), g = audio.createGain(); o.type = type; o.frequency.setValueAtTime(from, t); o.frequency.exponentialRampToValueAtTime(to, t + secs); g.gain.setValueAtTime(vol, t); g.gain.exponentialRampToValueAtTime(.001, t + secs); o.connect(g).connect(audio.destination); o.start(t); o.stop(t + secs); };
const blast = (secs, cut, vol) => { if (!audio || mute) return; const n = audio.sampleRate * secs | 0, b = audio.createBuffer(1, n, audio.sampleRate), d = b.getChannelData(0); for (let i = 0; i < n; i++) d[i] = (Math.random() * 2 - 1) * (1 - i / n) ** 3; const s = audio.createBufferSource(), f = audio.createBiquadFilter(), g = audio.createGain(); f.type = 'lowpass'; f.frequency.value = cut; g.gain.value = vol; s.buffer = b; s.connect(f).connect(g).connect(audio.destination); s.start(); };
const flash = (c, ms) => { tv.classList.add(c); setTimeout(() => tv.classList.remove(c), ms); };
const clock = s => `${Math.floor(s / 60)}:${(s % 60).toFixed(1).padStart(4, '0')}`;
const beeps = (us, them, n) => {
  const [, , N] = was; was = [us, them, n]; if (n === N) return;
  if (n === -2) return; if (n === -1) return [440, 550, 660, 880].forEach((f, i) => tone(f, f, .22, 'square', .07, i * .13)); if (n === -3) return tone(220, 40, .9, 'sawtooth', .1);
  const e = n >> 8; if (e === 1) tone(460, 460, .07); if (e === 2) tone(340, 340, .07); if (e === 3) tone(1250, 1100, .09, 'sine', .035); if (e === 4) tone(200, 80, .35, 'sawtooth', .08); if (e === 5) { tone(520, 520, .1); tone(780, 780, .16, 'square', .08, .1); }
};
const react = (h, a, n) => {
  const [H, A, N] = was; was = [h, a, n]; if (n === -2) return;
  if (N === -2) { began = performance.now(); tone(110, 220, .5, 'sawtooth', .06); return; }
  if (a < A) { blast(.28, 1400, .5); tone(160, 40, .16, 'square', .1); flash('kick', 70); }
  if (a > A || h > H) { tone(520, 780, .09); tone(780, 1040, .1, 'square', .08, .09); }
  if (h < H) { tone(190, 70, .18, 'sawtooth', .1); flash('hurt', 110); }
  if (n >= 0 && n < N) { blast(.45, 500, .5); tone(320, 45, .4, 'sawtooth', .09); }
  if (n === 0 && N > 0) [330, 440, 550].forEach((f, i) => tone(f, f, .2, 'square', .06, .3 + i * .14));
  if (h === 0 && H > 0) tone(220, 30, 1.1, 'sawtooth', .12);
  if (n === -1 && N !== -1) { [440, 550, 660, 880].forEach((f, i) => tone(f, f, .22, 'square', .07, i * .13)); const t = (performance.now() - began) / 1000; time = clock(t); if (!best || t < best) { best = t; time += ', a new best'; keep('hoom-best', String(t)); } }
};
const paintTV = M => { const look = green ? GREEN : ART.palette;
  for (let x = 0; x < 64; x++) for (let y = 0; y < 48; y++) { const c = look[M[G.PIXELS + x * 48 + y] & 255], o = (y * 64 + x) * 4; pixels.data[o] = c[0]; pixels.data[o + 1] = c[1]; pixels.data[o + 2] = c[2]; pixels.data[o + 3] = 255; }
  g2.putImageData(pixels, 0, 0); };
// Touch the page only where something changed: redrawing glowing text is slower than running the game.
const write = (id, s) => { s = String(s); if ($(id).textContent !== s) $(id).textContent = s; };
const show = M => {
  paintTV(M); const [h, a, n] = m.status, t = performance.now(), fire = touch ? 'FIRE' : 'SPACE'; (game === 'pong' ? beeps : react)(h, a, n); m.pause = true; fpsN++;
  if (t - fpsAt > 1000) { fps = fpsN * 1000 / (t - fpsAt); fpsN = 0; fpsAt = t; }
  write('h3', fps ? fps.toFixed(0) : '–');
  if (game === 'pong') { if (n >= 0 && (n & 255) !== 127) odds = (n & 255) + '%'; else if (n < 0 || n >> 8 !== 3) odds = '–'; write('h0', h); write('h1', odds); write('h2', Math.max(0, a)); write('say', n === -2 ? `CLOUD PONG\nPRESS ${fire} TO PLAY` : n === -1 ? `YOU WIN ${h}–${a}\nPRESS ${fire} TO PLAY AGAIN` : n === -3 ? `THE COMPUTER WINS ${a}–${h}\nPRESS ${fire} TO PLAY AGAIN` : ''); return; }
  write('h0', h); write('h1', a); write('h2', n >= 0 ? n : n === -2 ? 9 : 0);
  write('say', game !== 'hoom' ? '' : n === -2 ? `PRESS ${fire} TO START` + (best ? `\nBEST TIME ${clock(best)}` : touch ? '' : '\nARROWS MOVE, A AND D SIDESTEP') : n === -1 ? `YOU MADE IT OUT IN ${time.toUpperCase()}\nPRESS ${fire} TO GO AGAIN` : h === 0 ? `YOU DIED\nPRESS ${fire} TO TRY AGAIN` : n === 0 ? 'BASE CLEAR. FIND THE STRIPED AIRLOCK' : '');
};
const buttons = () => { const t = performance.now(), d = Math.min(6, (t - asked) / 33.3 + spare), n = Math.max(1, Math.floor(d)); spare = Math.min(1, Math.max(0, d - n)); asked = t; const k = held | tapped; tapped = 0; return k | n << 7; };
// The joystick: up and down walk, left and right turn. It leans with the keys as well.
let grip = null; const bit = k => held >> k & 1, lean = () => { if (!grip) Joystick.lean(Math.sign(bit(3) + bit(5) - bit(2) - bit(4)), bit(0) - bit(1)); Joystick.push(bit(6)); };
const steer = (x, y) => { for (const [k, on] of [[0, y > .35], [1, y < -.35], [2, x < -.35], [3, x > .35]]) if (!!bit(k) !== on) press(k, on); };
const pull = e => { const b = $('stick').getBoundingClientRect(), r = b.width * .38; let x = (e.clientX - grip.x) / r, y = (grip.y - e.clientY) / r; const l = Math.max(1, Math.hypot(x, y)); x /= l; y /= l; Joystick.lean(x, y); steer(x, y); };
$('stick').onpointerdown = e => { e.preventDefault(); try { $('stick').setPointerCapture(e.pointerId); } catch (_) {} const b = $('stick').getBoundingClientRect(); grip = { id: e.pointerId, x: b.left + b.width / 2, y: b.top + b.height * .45 }; pull(e); };
$('stick').onpointermove = e => { if (grip && e.pointerId === grip.id) pull(e); };
$('stick').onpointerup = $('stick').onpointercancel = $('stick').onlostpointercapture = e => { if (grip && e.pointerId === grip.id) { grip = null; steer(0, 0); lean(); } };
const trigger = on => e => { if (e.cancelable) e.preventDefault(); if (on) try { $('fire').setPointerCapture(e.pointerId); } catch (_) {} if (!!bit(6) !== on) press(6, on); };
$('fire').onpointerdown = trigger(true); $('fire').onpointerup = $('fire').onpointercancel = $('fire').onlostpointercapture = trigger(false);
$('stick').oncontextmenu = $('fire').oncontextmenu = e => e.preventDefault();
const KEYS = { ArrowUp: 0, KeyW: 0, ArrowDown: 1, KeyS: 1, ArrowLeft: 2, ArrowRight: 3, KeyA: 4, KeyD: 5, Space: 6 };
const key = on => e => {
  if (on && e.code === 'Escape' && $('pc').classList.contains('gaming')) { if (m && m.on) stop(); return code(); }
  const k = KEYS[e.code]; if (k === undefined || !m || !m.on || !im.graphics || e.metaKey || e.ctrlKey || /^(TEXTAREA|INPUT|SELECT)$/.test(e.target.tagName) || e.target.closest?.('details') || on && e.code === 'Space' && e.target.tagName === 'BUTTON' && !e.target.closest('#pad')) return;
  e.preventDefault(); if (!e.repeat) press(k, on); };
addEventListener('keydown', key(true)); addEventListener('keyup', key(false)); addEventListener('blur', () => { held = 0; grip = null; lean(); });
const gaming = on => { $('pc').classList.toggle('gaming', on); $('pc').parentElement.classList.toggle('playing', on); $('play').hidden = !on; }, code = () => gaming(false);
tv.onclick = () => { if (m && m.on) tv.focus({ preventScroll: true }); else code(); };

function paint() {
  if (im.graphics) pace();
  // Processes with something to show come first. The silent ones share one line.
  const all = im.progs.map((_, i) => i), loud = all.filter(i => m.out[i] || m.why[i]), quiet = all.filter(i => !loud.includes(i)), names = quiet.map(i => i + 1).join(', ').replace(/, (\d+)$/, ' and $1');
  $('cons').innerHTML = loud.map(i => `<div class="con"><small>${im.n > 1 ? `Process ${i + 1}` : 'Output'}</small>${m.out[i] ? `<pre>${esc(m.out[i])}</pre>` : ''}${m.why[i] ? `<div class="bad">Stopped by the kernel: ${esc(m.why[i])}</div>` : ''}</div>`).join('') + (quiet.length ? `<div class="con dim">${im.n > 1 ? `Process${quiet.length > 1 ? 'es' : ''} ${names}: ` : ''}${quiet.every(i => m.done[i]) ? 'printed nothing' : 'nothing printed yet'}</div>` : '');
  $('stats').innerHTML = [[num(m.cycles), 'clock cycles'], im.graphics ? [fps ? fps.toFixed(0) : '…', 'frames a second'] : [num(m.gcs()), 'garbage collections'], [num(m.switches), 'entries to the kernel'], [num(im.progs.reduce((n, p) => n + p.asm.code.length, 0)), 'words of code']].map(([b, t]) => `<div><b>${b}</b>${t}</div>`).join('');
  const s = m.state(), h = v => v.toString(16).padStart(4, '0');
  $('x-cpu').textContent = `mode    ${s.user ? 'user' : 'kernel'}, about to ${s.phase ? 'execute' : 'fetch'}\npc      ${h(s.pc)}\nir      ${h(s.ir)}\n${s.regs.map((r, i) => `r${i}      ${h(r)}`).join('\n')}\nbase    ${h(s.base)}    limit   ${h(s.limit)}\ntimer   ${h(s.timer)}    cause   ${h(s.cause)}\nepc     ${h(s.epc)}    scratch ${h(s.scratch)}`;
  $('x-procs').textContent = im.progs.map((p, i) => { const b = im.pcb(i); return `process ${i + 1}  ${m.why[i] ? 'stopped: ' + m.why[i] : m.done[i] ? 'finished' : 'alive'}\n  memory ${h(m.mem[b + 8])} to ${h(m.mem[b + 8] + m.mem[b + 9] - 1)}, saved pc ${h(m.mem[b])}${p.raw ? '' : `, heap 2 × ${num(p.half)} words, ${m.mem[SW.FIRST + i * SW.REGION + SW.V.GCS]} collections`}`; }).join('\n');
}
function finish() {
  paint(); button(false); status('READY'); if (im.graphics) { if (m.halted === 2 || !m.frames || m.why.some(Boolean)) code(); else $('say').textContent = 'FINISHED. PRESS ESC OR TAP HERE FOR THE CODE'; } if (!notes) return; const eq = $('eq'), v = $('verdict');
  if (m.halted === 2) { eq.textContent = '?'; v.textContent = 'Every process is waiting for another one, so the kernel stopped the machine.'; }
  const e = im.graphics ? expect : independent(im); let same = 0, bad = 0, none = 0;
  e.forEach((r, i) => { if (!r || r.end !== 'done' || m.why[i]) none++; else if (r.out === m.out[i]) same++; else bad++; });
  if (m.halted === 2) return;
  if (im.graphics && !m.why.some(Boolean)) { eq.textContent = '–'; v.textContent = 'The program finished. This page doesn’t compare pictures with the mathematics, only text.'; return; }
  if (bad) { eq.textContent = '≠'; v.textContent = 'The two results differ. That is a bug in this computer.'; }
  else if (!none) { eq.textContent = '='; v.textContent = 'The square commutes: running the compiled program gives exactly what the mathematics says it should.'; }
  else { const many = none > 1; eq.textContent = same ? '=' : '–'; v.textContent = (same ? `The square commutes for ${same} of ${im.n} processes. The ${many ? 'others have' : 'other has'}` : `${im.n > 1 ? 'These programs have' : 'This program has'}`) + ` no finished value to compare, so the kernel’s job is to end ${many || !same && im.n > 1 ? 'them' : 'it'} safely.`; }
}
// The program in colour. The coloured copy lies exactly under the text being typed, whose own letters are see-through.
const TOKENS = /(--[^\n]*)|("(?:\\.|[^"\\\n])*"?|'(?:\\.|[^'\\\n])')|\b(def|let|in|if|then|else|fun|match|with|type|true|false)\b|\b(\d+)\b|\b([A-Z][\w']*)|([a-z_][\w']*)|([-+*\/%<>=|:!&#]+)/g, KIND = ['', 'note', 'text', 'word', 'num', 'kind', '', 'op'];
const colour = () => { const raw = /^%raw/m.test($('src').value), re = raw ? /(;[^\n]*)|(%raw)/g : TOKENS, s = $('src').value; let out = '', at = 0;
  for (const x of s.matchAll(re)) { const k = raw ? (x[1] ? 1 : 3) : x.findIndex((g, i) => i && g !== undefined); out += esc(s.slice(at, x.index)) + (KIND[k] ? `<i class="${KIND[k]}">${esc(x[0])}</i>` : esc(x[0])); at = x.index + x[0].length; }
  $('ink').innerHTML = out + esc(s.slice(at)) + '\n'; follow(); };
const follow = () => { $('ink').style.transform = `translate(${-$('src').scrollLeft}px, ${-$('src').scrollTop}px)`; };
$('src').onscroll = follow;
const askable = () => { colour(); $('ask').hidden = !/\bgetc\b/.test($('src').value); };
const status = s => { $('status').textContent = s; $('status').dataset.is = s; };
const button = on => { $('run').textContent = on ? 'STOP' : 'RUN'; Model.lamp(on); m && (m.on = on); };
function run() {
  $('pc').classList.add('ran');
  cancelAnimationFrame(raf); const id = ++runId;
  try { im = SW.build($('src').value, { pictures: ART.load }); }
  catch (e) {
    m = null; code(); const p = e.pos ?? 0, s = $('src').value, line = s.slice(0, p).split('\n').length; button(false);
    $('eq').textContent = '✕'; const why = `${/^%raw/m.test(s) && !(e instanceof SW.LangError) ? '' : `Line ${line}: `}${e.message}.`; $('verdict').textContent = 'The program was rejected before it ran, so there is nothing to compare.'; status('ERROR'); $('cons').innerHTML = `<div class="con"><div class="bad">${esc(why)}</div></div>`; $('stats').innerHTML = ''; return;
  }
  const gates = onGates() && step; seed = crypto.getRandomValues(new Uint32Array(1))[0]; m = makeMachine(im, gates ? step : null, keysOf(), tosses(seed)); button(true);
  $('nprog').textContent = im.n === 1 ? '1 process' : im.n + ' processes'; $('nmach').textContent = gates ? 'Gates' : 'Specification'; $('ncode').textContent = gates ? num(gatesN) + ' of them' : 'plain code';
  $('eq').textContent = '…'; $('verdict').textContent = im.graphics ? 'A game never finishes, so it has no final value to compare. In testing, 480 scripted frames were the same on the gates and the specification.' : 'Running…'; status('RUNNING');
  gaming(im.graphics); if (im.graphics) { wake(); game = (/^-- (HOOM|CLOUD PONG)/.exec($('src').value) || [''])[0].slice(-4).toLowerCase(); $('hud').hidden = !game; for (const g of ['hoom', 'pong']) $('howto-' + g).hidden = game !== g; (game === 'pong' ? ['YOU', 'ODDS', 'COMPUTER'] : ['HEALTH', 'SHELLS', 'DEMONS']).forEach((s, i) => write('n' + i, s)); $('say').textContent = ''; m.onflip = show; m.onkeys = buttons; held = tapped = 0; was = [100, 20, -2]; fps = fpsN = 0; asked = fpsAt = performance.now(); lean(); tv.focus({ preventScroll: true });
    // Bring the computer and the joystick into view together, if they fit.
    const low = $('pad').getBoundingClientRect().bottom + 14 - innerHeight, high = $('screen').getBoundingClientRect().top - 6; if (low > 0) scrollBy({ top: Math.max(0, Math.min(low, high)), behavior: 'smooth' }); }
  $('x-types').textContent = im.progs.map((p, i) => (im.n > 1 ? `process ${i + 1}\n` : '') + (p.raw ? '  raw machine code has no types' : p.sigs.map(([n, t]) => `  ${n} : ${t}`).join('\n'))).join('\n');
  $('x-arrows').textContent = im.progs.map((p, i) => (im.n > 1 ? `process ${i + 1}\n` : '') + (p.raw ? '  raw machine code' : p.defs.filter(d => p.sigs.some(s => s[0] === d.name)).map(d => `${d.name} =\n  ${SW.showM(d.m)}`).join('\n\n'))).join('\n\n');
  $('x-asm').textContent = im.progs.map((p, i) => (im.n > 1 ? `process ${i + 1}\n` : '') + p.asm.text.map(t => `${t.pc.toString(16).padStart(4, '0')}  ${p.asm.code[t.pc].toString(16).padStart(4, '0')}  ${(t.label && t.label + ': ')}${t.src}`).join('\n')).join('\n\n');
  try { expect = im.graphics || !notes ? im.progs.map(() => null) : meanings(im); } catch (e) { expect = im.progs.map(() => null); }
  const tick = () => { if (id !== runId) return; const t = performance.now(); while (performance.now() - t < (im.graphics ? 30 : 24) && !m.halted) { if (m.pause) { const now = performance.now(); if (now < due - 3) break; due = Math.max(due + 33.3, now + 8); m.pause = false; } m.run(3000); } if (m.halted) return finish(); if (!im.graphics || t - slow > 500) { slow = t; paint(); } raf = requestAnimationFrame(tick); }; tick();
}
function stop() { if (im.graphics) code(); runId++; cancelAnimationFrame(raf); button(false); status('STOPPED'); $('eq').textContent = '–'; $('verdict').textContent = 'Stopped. The state below is where it was.'; }
// Your own program has a cartridge too. It keeps what you typed while another one is in the computer.
const HELLO = 'def main = print "hello"\n'; let own = [HELLO, ''];
const load = i => { const [src, keys] = i === Stack.own ? own : [SAMPLES[i][1], SAMPLES[i][2] || '']; $('src').value = src; $('keys').value = keys; };
const blank = () => { askable(); code(); $('pc').classList.remove('ran'); runId++; cancelAnimationFrame(raf); m = null; button(false); status('READY'); $('cons').innerHTML = ''; $('eq').textContent = '='; $('verdict').textContent = 'Press RUN to compare the two.'; $('stats').innerHTML = $('nprog').textContent = $('ncode').textContent = ''; };
Stack.pick = i => { Stack.insert(i); load(i); $('src').scrollTop = $('src').scrollLeft = 0; blank(); };
$('new').onclick = () => { own = [HELLO, '']; Stack.pick(Stack.own); $('src').focus(); };
$('src').oninput = () => { Stack.insert(Stack.own); own = [$('src').value, $('keys').value]; askable(); };
$('keys').oninput = () => { if (Stack.loaded() === Stack.own) own[1] = $('keys').value; };
$('run').onclick = () => m && m.on ? stop() : run();
$('eng').onchange = () => m && m.on && swap();
$('keys').onkeydown = e => { if (e.key === 'Enter') run(); };
$('src').onkeydown = e => { if (e.key === 'Enter' && (e.metaKey || e.ctrlKey)) { e.preventDefault(); run(); } };
load(0); Stack.insert(0, true); blank(); tint();
}
