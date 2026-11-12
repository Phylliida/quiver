const M = require(process.env.MA_JS || '/home/bepis/math/phylliida.github.io/js/mutationAcyclic.js');
const fs = require('fs');
const lines = fs.readFileSync(process.argv[2], 'utf8').split('\n').filter(l => l.trim());
function compInfo(comp, r) {
  const c = r.certificate, d = { vertices: comp, answer: r.answer, reason: r.reason };
  if (c) {
    d.kind = c.kind; let path, end;
    if (c.kind === 'acyclic-input') { path = []; end = c.acyclic; }
    else if (c.kind === 'mutation-path') { path = c.path; end = c.acyclic; }
    else { path = c.path; end = c.path_end; d.acyclic = c.acyclic.map(r => r.map(Number)); d.order = c.order; d.m = c.m; d.s = c.s; }
    d.path = path; d.end = M.upper(end).map(Number); d.cls = M.reflectionClass(end).map(Number);
    // independent re-check: apply the path to the input component and test acyclicity
    d.applied_ok = null;
  }
  return d;
}
for (const l of lines) {
  const q = JSON.parse(l), B = M.fromUpper(q), t = process.hrtime.bigint();
  const r = M.decide(B); const dt = Number(process.hrtime.bigint() - t) / 1e9;
  const parts = r.components ? r.components : [[[...Array(B.length).keys()], r]];
  const comps = parts.map(([comp, rc]) => {
    const d = compInfo(comp, rc);
    if (d.path) {
      let X = comp.map(i => comp.map(j => B[i][j]));
      for (const k of d.path) X = M.mutate(X, k);
      d.applied_ok = M.isAcyclic(X) && M.upper(X).map(Number).join(',') === d.end.join(',');
    }
    return d;
  });
  console.log(JSON.stringify({ u: q, answer: r.answer, comps, seconds: +dt.toFixed(4) }));
}
