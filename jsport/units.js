// Check building blocks of the JS 'auto' port against gen_units.py:  node units.js ref/units.jsonl
'use strict';
const fs = require('fs');
const M = require(process.env.MA_JS || '/home/bepis/math/phylliida.github.io/js/mutationAcyclic.js'), I = M._internal;
const big = B => M.toBigMatrix(B), num = x => JSON.parse(JSON.stringify(x, (k, v) => typeof v === 'bigint' ? Number(v) : v));
const lines = fs.readFileSync(process.argv[2], 'utf8').split('\n').filter(l => l.trim());
const stat = {}; let bad = 0;
for (const l of lines) {
  const c = JSON.parse(l), inp = c.inp; let got;
  const t = Date.now();
  switch (c.fn) {
    case 'coxeter_candidates': { const r = I.coxeterCandidates(inp.f.map(BigInt), inp.budget); got = r === null ? null : num(r); break; }
    case 'late_filters': got = M.decide([[0]]) && I.lateFilters(big(inp.B), inp.f.map(BigInt)); break;   // decide([[0]]) clears the caches
    case 'lambda_classes': got = I.lambdaClasses(big(inp.B)); break;
    case 'winding_order': got = I.windingOrder(big(inp.B)); break;
    case 'chordless_cycle_basis': got = I.chordlessCycleBasis(big(inp.B)); break;
    case 'canonical_form': { const k = M.canonicalForm(big(inp.Bs[0])); got = inp.Bs.map(X => M.canonicalForm(big(X)) === k); break; }
    case 'finite_search': { const r = M.finiteSearch(big(inp.B)); got = r === null ? null : num(r); break; }
  }
  const ok = JSON.stringify(got) === JSON.stringify(c.out);
  const s = stat[c.fn] || (stat[c.fn] = { n: 0, bad: 0, ms: 0 }); s.n++; s.ms += Date.now() - t;
  if (!ok) { s.bad++; bad++; if (bad <= 10) console.log('DIFF', c.fn, JSON.stringify(inp).slice(0, 200), '\n  py', JSON.stringify(c.out).slice(0, 200), '\n  js', JSON.stringify(got).slice(0, 200)); }
}
for (const k in stat) console.log(k.padEnd(24), stat[k].n + ' cases, ' + stat[k].bad + ' mismatches, ' + stat[k].ms + ' ms');
console.log(bad ? 'UNITS: ' + bad + ' MISMATCHES' : 'UNITS: all agree');
