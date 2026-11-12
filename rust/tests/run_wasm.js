// Run the WebAssembly engine under Node on a file of upper tuples (JSON lines) and print one JSON line per case in
// the format of the reference test drivers (run_py.py / run_js.js), so that compare.py can diff the results.
//   node tests/run_wasm.js [--pkg DIR] [--orders auto|all|proper] cases.jsonl      (default orders: auto)
// The environment knobs MA_AUTO_SKIP / MA_AUTO_LATE are passed to the engine as in the native binary.
'use strict';
const fs = require('fs'), path = require('path');
let args = process.argv.slice(2), pkg = path.join(__dirname, '..', 'pkg'), orders = 'auto';
for (;;) {
  if (args[0] === '--pkg') { pkg = args[1]; args = args.slice(2); }
  else if (args[0] === '--orders') { orders = args[1]; args = args.slice(2); }
  else break;
}
const glue = fs.readFileSync(path.join(pkg, 'mutation_acyclic.js'), 'utf8');
const wb = new Function(glue + '\nreturn wasm_bindgen;')();
wb.initSync({ module: fs.readFileSync(path.join(pkg, 'mutation_acyclic_bg.wasm')) });
const M = require(process.env.MA_JS || '/home/bepis/math/phylliida.github.io/js/mutationAcyclic.js');
if (process.env.MA_AUTO_SKIP || process.env.MA_AUTO_LATE)   // the native test knobs (auto.rs), passed explicitly
  wb.set_test_knobs(process.env.MA_AUTO_SKIP || '', process.env.MA_AUTO_LATE ? parseInt(process.env.MA_AUTO_LATE) : -1);
if (args[0] === '--selftest') { console.log('wasm selftest', wb.selftest_ok() ? 'OK' : 'FAILED'); process.exit(0); }
const lines = fs.readFileSync(args[0], 'utf8').split('\n').filter(l => l.trim());
for (const l of lines) {
  const q = JSON.parse(l), B = M.fromUpper(q);
  const t = process.hrtime.bigint();
  const out = JSON.parse(wb.decide_json(JSON.stringify(B.map(r => r.map(String))), orders, null));
  const dt = Number(process.hrtime.bigint() - t) / 1e9;
  if (out.error) throw new Error(out.error);
  const r = out.result;
  const comps = out.paths.map((p, ci) => {
    const d = { vertices: p.vertices, answer: p.answer, reason: p.reason };
    if (p.kind) {
      d.kind = p.kind;
      const rc = r.components ? r.components[ci][1] : r, c = rc.certificate;
      if (p.kind === 'c-vectors') { d.acyclic = c.acyclic.map(x => x.map(Number)); d.order = c.order; d.m = c.m; d.s = c.s; }
      d.path = p.path;
      const end = M.toBigMatrix(p.end);
      d.end = M.upper(end).map(Number); d.cls = end.length <= 7 ? M.reflectionClass(end).map(Number) : null;   // n! canonical forms
      let X = p.vertices.map(i => p.vertices.map(j => B[i][j]));
      for (const k of p.path) X = M.mutate(X, k);
      d.applied_ok = M.isAcyclic(X) && M.upper(X).map(Number).join(',') === d.end.join(',');
    }
    const rs = r.components ? r.components[ci][1] : r;   // scheduler statistics (compared by cmp_full.py)
    if (rs.stats) d.stats = rs.stats;
    return d;
  });
  console.log(JSON.stringify({ u: q, answer: r.answer, comps, seconds: +dt.toFixed(4) }));
}
