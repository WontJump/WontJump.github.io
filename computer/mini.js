// The homepage's computer. It really runs HOOM on the simulated gates; only the button presses are a recording.
// A letter is a set of buttons held down (a number from HELD), followed by how many frames, if more than one.
{
const HELD = [0, 1, 4, 5, 8, 9, 17, 20, 21, 22, 24, 25, 26, 33, 36, 38, 40, 42, 64, 65, 73, 80, 81, 82, 84, 86, 88, 89, 96, 98, 100, 102, 106], SCRIPT = 'A5S2F8B26D3B14CDI2F2IE17FH2JE4FC5DJ7E12FJ17P6fdc2fcdcedc2ececdedc2C4D3M8K3XaVaV2aVaXVaD2B26F7B17FBF5CK7MKX2C17D4T7W2LW2bW3F2IF3H2F2HYF2JXaFZaXaVF7B9C2D12B6FB9E4F7M8Qc2OPOfdgcd2c17dc2dD3BFC19D9B5FB22FB2E28F8B13D3B14DB5DB2DB11FBDB5D8B50E16F8B11C4D3CD9B3O9cd2cdcd7gcd6gc2dcd2cd2cec2dXVaVaXVKVaVaV2KVaVaV2aE11FJF2JEFJEFJFJEFJEFJFC3DJE5FJFJFJFJFJFJFJFJFJFJFJFJFJFJFJFJFJFP2FPFP2FP2BP2DP6C4DdDgDgD3R2DRDRDRDRgDgDgDgDgDgDgDgD3R2DRDRDRDRD2R2gD7B2DE11F6D10B29DB27DE7F4E7F3UT11D3B2EF9B7C4D15F10BDB2F2B5DB5F4B21DB2FDB3E14F4B8N4G4WbW4T10W6E25F7D13B84F4B10F7B7DB3FB2DB3FB2DB3FBDB2FB2DB2FBDB2FC7D4B4A44S';
const presses = [...SCRIPT.matchAll(/([A-Za-z])(\d*)/g)].flatMap(([, c, n]) => Array(+n || 1).fill(HELD[c < 'a' ? c.charCodeAt(0) - 65 : c.charCodeAt(0) - 71]));
let fast = 'fast'; try { new Function('return 1')(); } catch (_) { fast = null; }
const im = SW.build(SAMPLES[0][1], { pictures: ART.load }), m = makeMachine(im, fast, []), g = document.getElementById('tv').getContext('2d'), pic = g.createImageData(64, 48), P = SW.SCREEN.PIXELS;
let n = 0, due = 0; m.onkeys = () => presses[n % presses.length] | 1 << 7; m.onflip = () => { n++; m.pause = true; };
const frame = () => { const was = n; m.pause = false; while (n === was && !m.halted) m.run(3000); };
function draw() { for (let x = 0; x < 64; x++) for (let y = 0; y < 48; y++) { const c = ART.palette[m.mem[P + x * 48 + y] & 255], o = (y * 64 + x) * 4; pic.data[o] = c[0]; pic.data[o + 1] = c[1]; pic.data[o + 2] = c[2]; pic.data[o + 3] = 255; } g.putImageData(pic, 0, 0); }
Model.lamp(true); for (let i = 0; i < 9; i++) frame();
Home.run({ draw, resize() {}, tick(dt) { due = Math.min(due + dt, .07); if (due >= 1 / 30) { due -= 1 / 30; frame(); } } });
}
