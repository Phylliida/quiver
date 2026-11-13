function tail(n) { const B = Array.from({length: n}, () => Array(n).fill(0)); const s = (i, j, w) => { B[i][j] = w; B[j][i] = -w; };
  s(0, 1, 1); s(1, 2, 2); s(2, 0, 2); for (let i = 2; i + 1 < n; i++) s(i, i + 1, 1); return B; }
function mutate(B, k) { const n = B.length, C = B.map(r => r.slice());
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
    if (i === k || j === k) C[i][j] = -B[i][j];
    else C[i][j] = B[i][j] + Math.max(B[i][k], 0) * Math.max(B[k][j], 0) - Math.max(-B[i][k], 0) * Math.max(-B[k][j], 0); }
  return C; }
const out = [];
const cases = [['tail n=16', tail(16)], ['tail n=20', tail(20)], ['tail n=24', tail(24)], ['triangle (2,3,2) + tail n=17', (() => { const B = tail(17); B[0][1] = 2; B[1][0] = -2; B[1][2] = 3; B[2][1] = -3; return B; })()]];
let B = tail(18); for (const k of [3, 0, 5, 1, 9, 2, 7]) B = mutate(B, k); cases.push(['mutated tail n=18', B]);
for (const [name, Bq] of cases) {
  const t = performance.now();
  try { const r = window.MutationAcyclic.decide(Bq, {autoSkip: ['comb']}); out.push(name + ': ' + r.answer + ' — ' + r.reason.slice(0, 60) + ' (' + Math.round(performance.now() - t) + ' ms)'); }
  catch (e) { out.push(name + ': ' + e.constructor.name + ': ' + e.message); }
}
document.getElementById('o').textContent = document.title + '\n' + out.join('\n');
