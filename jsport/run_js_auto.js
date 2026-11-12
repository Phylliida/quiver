// Run js/mutationAcyclic.js on a file of upper tuples (JSON lines) and print one JSON line per case in the format of
// rust/tests/run_py_auto.py (answer, reason, certificate order/m/s/acyclic, mutation path, end, reflection class,
// scheduler stats, seconds), so that compare.py / cmp_full.py can diff it against the Python reference.
//   node run_js_auto.js [--orders auto|all|proper] [--shard I/K] cases.jsonl
// Test knobs as in run_py_auto.py: MA_AUTO_SKIP=vortex,sub3,comb, MA_AUTO_LATE=N. MA_JS overrides the solver path.
'use strict';
const fs = require('fs');
const M = require(process.env.MA_JS || '/home/bepis/math/phylliida.github.io/js/mutationAcyclic.js');
let args = process.argv.slice(2), orders = 'auto', shard = null;
for (;;) {
  if (args[0] === '--orders') { orders = args[1]; args = args.slice(2); }
  else if (args[0] === '--shard') { shard = args[1].split('/').map(Number); args = args.slice(2); }
  else break;
}
const skip = (process.env.MA_AUTO_SKIP || '').split(',').filter(x => x);
const late = process.env.MA_AUTO_LATE ? Number(process.env.MA_AUTO_LATE) : undefined;
const lines = fs.readFileSync(args[0], 'utf8').split('\n').filter(l => l.trim());
function compInfo(B, comp, r) {
  const c = r.certificate, d = { vertices: comp, answer: r.answer, reason: r.reason };
  if (c) {
    d.kind = c.kind; let path, end;
    if (c.kind === 'acyclic-input') { path = []; end = c.acyclic; }
    else if (c.kind === 'mutation-path') { path = c.path; end = c.acyclic; }
    else { path = c.path; end = c.path_end; d.acyclic = c.acyclic.map(x => x.map(Number)); d.order = c.order; d.m = c.m; d.s = c.s; }
    d.path = path; d.end = M.upper(end).map(Number); d.cls = end.length <= 7 ? M.reflectionClass(end).map(Number) : null;
    let X = comp.map(i => comp.map(j => B[i][j]));                  // independent re-check of the path
    for (const k of path) X = M.mutate(X, k);
    d.applied_ok = M.isAcyclic(X) && M.upper(X).map(Number).join(',') === d.end.join(',');
  }
  d.stats = r.stats;
  return d;
}
lines.forEach((l, idx) => {
  if (shard && idx % shard[1] !== shard[0]) return;
  const q = JSON.parse(l), B = M.fromUpper(q), t = process.hrtime.bigint();
  const r = M.decide(B, { orders, autoSkip: skip, lateFiltersAfter: late });
  const dt = Number(process.hrtime.bigint() - t) / 1e9;
  const parts = r.components ? r.components : [[[...Array(B.length).keys()], r]];
  const comps = parts.map(([comp, rc]) => compInfo(B, comp, rc));
  console.log(JSON.stringify({ i: idx, u: q, answer: r.answer, comps, seconds: +dt.toFixed(4) }));
});
