// Headless-Chromium test of quiver3.html's MUTATION-ACYCLIC? button with the JavaScript engine running orders 'auto'
// (WebAssembly disabled: requested with MA_FORCE_JS, then as a fallback when the wasm fetch fails or the glue is broken).
// Adapted from rust/tests/cdp_quiver3.js. Checks verdicts, explanations, mutation paths (against the Python
// reference), progress with descent steps, cancel, the n! warning (only with orders 'all'), and orders 'all'.
// Needs: python3 -m http.server $HTTP_PORT in the site root, chromium --headless --remote-debugging-port=$CDP_PORT.
//   CDP_PORT=9444 HTTP_PORT=8876 node cdp_quiver3_js.js [outdir]
'use strict';
const fs = require('fs');
const out = process.argv[2] || '.';
const CDP = process.env.CDP_PORT || '9444', HTTP = process.env.HTTP_PORT || '8876';
const sleep = ms => new Promise(r => setTimeout(r, ms));
(async () => {
  const t = await (await fetch('http://127.0.0.1:' + CDP + '/json/new?about:blank', { method: 'PUT' })).json();
  const ws = new WebSocket(t.webSocketDebuggerUrl); let id = 0; const pend = new Map(); const logs = [];
  ws.onmessage = ev => { const m = JSON.parse(ev.data);
    if (m.id && pend.has(m.id)) { pend.get(m.id)(m); pend.delete(m.id); }
    else if (m.method === 'Runtime.exceptionThrown') logs.push('EXC ' + JSON.stringify(m.params.exceptionDetails).slice(0, 300));
    else if (m.method === 'Runtime.consoleAPICalled' && (m.params.type === 'error' || m.params.type === 'warning')) logs.push(m.params.type + ' ' + JSON.stringify(m.params.args).slice(0, 300));
    else if (m.method === 'Log.entryAdded' && m.params.entry.level === 'error') logs.push('LOG ' + m.params.entry.text.slice(0, 200)); };
  await new Promise(r => ws.onopen = r);
  const send = (method, params = {}) => new Promise(r => { const i = ++id; pend.set(i, r); ws.send(JSON.stringify({ id: i, method, params })); });
  const ev = async expr => { const r = await send('Runtime.evaluate', { expression: expr, awaitPromise: true, returnByValue: true });
    if (r.result.exceptionDetails) throw new Error(JSON.stringify(r.result.exceptionDetails).slice(0, 400)); return r.result.result.value; };
  const waitFor = async (expr, ms = 300000) => { const t0 = Date.now(); while (Date.now() - t0 < ms) { if (await ev(expr)) return Date.now() - t0; await sleep(50); } throw new Error('timeout: ' + expr); };
  await send('Runtime.enable'); await send('Log.enable'); await send('Page.enable');
  await send('Emulation.setDeviceMetricsOverride', { width: 1400, height: 900, deviceScaleFactor: 1, mobile: false });
  await send('Page.navigate', { url: 'http://127.0.0.1:' + HTTP + '/quiver3.html' });
  await waitFor('typeof simulation !== "undefined" && !!simulation && typeof MutationAcyclic !== "undefined"');
  await waitFor('maWasm.module !== null || maWasm.error !== null', 30000);
  const results = [];
  const check = (ok, label, detail) => { results.push(ok); console.log((ok ? 'PASS' : 'FAIL') + ' [' + label + '] ' + (detail || '')); };
  const run = async (label, expect) => {
    await ev('document.getElementById("extrasPanel").style.display = "flex"; document.getElementById("mutationAcyclicButton").click(); true');
    const ms = await waitFor('!maState.running && /YES|NO|ERROR/.test(document.getElementById("maStatus").textContent)');
    const st = await ev('document.getElementById("maStatus").innerText.replace(/\\s+/g, " ")');
    const body = await ev('document.getElementById("maBody").innerText.replace(/\\s+/g, " ")');
    const steps = await ev('maState.plan ? JSON.stringify(maState.plan.names) : null');
    check(expect.every(x => (st + ' ' + body).includes(x)), label, ms + 'ms | ' + st.slice(0, 220) + ' | path ' + (steps || '').slice(0, 80) + ' | ' + body.slice(0, 120));
    return { st, body, steps, ms };
  };
  const load = up => `(function(){ var B = MutationAcyclic.fromUpper(${JSON.stringify(up)}); var n = B.length, nodes = [], links = [];
      for (var i = 0; i < n; i++) nodes.push({id: String(i), color: 'white', x: 300 * Math.cos(2 * Math.PI * i / n), y: 300 * Math.sin(2 * Math.PI * i / n), label: 'v' + i});
      for (var i = 0; i < n; i++) for (var j = 0; j < n; j++) if (B[i][j] > 0n) links.push({source: String(i), target: String(j), color: 'white', label: '' + B[i][j]});
      closeMutationAcyclicPanel(); svg.selectAll('*').remove(); ForceGraph({nodes: nodes, links: links}); resetMutationGraph(); return true; })()`;
  const names = p => JSON.stringify(p.map(k => 'v' + k));
  const pathOk = (r, want, label) => check(r.steps === names(want), 'mutation path = Python ' + label, 'want ' + names(want).slice(0, 80) + ' got ' + (r.steps || '').slice(0, 80));
  // the solver the page loaded is the 'auto' one
  const def = await ev('(function(){ var r = MutationAcyclic.decide([[0,1,-2],[-1,0,2],[2,-2,0]]); return r.stats && r.stats.select === 1; })()');
  check(def, "MutationAcyclic.decide defaults to orders 'auto' (stats.select present)");
  // 1. JS engine requested (MA_FORCE_JS), orders 'auto'
  await ev('window.MA_FORCE_JS = true; true');
  await run('default quiver, JS auto', ['engine: JavaScript', 'requested']);
  await ev(load([0, 7, -110, -5, 79, -379])); await sleep(300);
  const j1 = await run('worked example, JS auto: unforking path', ['YES', 'engine: JavaScript', 'Unforking', 're-checked in the page', 'ACYCLIC QUIVER REACHED']);
  pathOk(j1, [1, 2, 0, 3, 1], '[1, 2, 0, 3, 1]');
  await send('Page.captureScreenshot', { format: 'png' }).then(r => fs.writeFileSync(out + '/js_auto_yes.png', Buffer.from(r.result.data, 'base64')));
  await ev(load([1, 2, -2, 0, -2, 2])); await sleep(300);
  const j2 = await run('Fomin-Neville Q, JS auto', ['NO', 'engine: JavaScript', 'Markov triangle']);
  await ev(load([0, 1, 2, -2, 0, -2, 2, 2, 0, 0])); await sleep(300);
  const j3 = await run('rank 5 NO (JS all orders took 8.5 s), JS auto', ['NO', 'engine: JavaScript']);
  await ev(load([0, 0, -1, -1, 0, 1, 0, 0, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0])); await sleep(300);
  const j4 = await run('rank 7 NO, JS auto', ['NO', 'engine: JavaScript']);
  await ev(load([-1, 2, 0, 0, -2, -2])); await sleep(300);
  await run("Fomin-Neville Q', JS auto: acyclic input", ['YES', 'already acyclic', 'engine: JavaScript']);
  await ev(load([2, -2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, -1, 1])); await sleep(300);
  await run('disconnected (Markov + A3 cycle), JS auto', ['NO', '1 of the 2 connected components', 'engine: JavaScript', 'component {v3, v4, v5}: YES']);
  // SELECT's c-vector certificate: triangle (2, 1000, 1002) with a pendant vertex (combinatorial_yes fails)
  await ev(load([2, -1002, 0, 1000, 0, 1])); await sleep(300);
  const j5 = await run('triangle (2,1000,1002)+tail, JS auto: c-vector certificate from SELECT', ['YES', 'engine: JavaScript', 'c-vector certificate', 're-checked in the page']);
  const want5 = process.env.WANT_PATH_TRI ? JSON.parse(process.env.WANT_PATH_TRI) : null;
  if (want5) pathOk(j5, want5, '(' + want5.length + ' mutations)');
  // 2. progress with descent steps, then cancel (triangle (2, 30000, 30002) + path of length 3: about 180k descent steps)
  await ev(load([2, -30002, 0, 0, 0, 30000, 0, 0, 0, 1, 0, 0, 1, 0, 1])); await sleep(300);
  await ev('document.getElementById("mutationAcyclicButton").click(); true'); await sleep(2500);
  let during = await ev('document.getElementById("maStatus").innerText.replace(/\\s+/g, " ") + " | cancel visible: " + (document.getElementById("maCancelButton").style.display !== "none")');
  await ev('document.getElementById("maCancelButton").click(); true'); await sleep(200);
  let after = await ev('document.getElementById("maStatus").innerText + " | worker: " + maState.worker + " | running: " + maState.running');
  check(/running/.test(during) && /descent task \d+\/13, [\d,]+ descent steps/.test(during) && /cancel visible: true/.test(during) && /cancelled/.test(after) && /worker: null/.test(after),
        'JS auto progress (descent steps) + cancel', 'during: ' + during + ' || after: ' + after);
  // 3. orders 'all' in the JS engine: n! warning, progress by linear orders, the all-orders NO reason
  const bodyAfterClick = 'new Promise(function (res) { document.getElementById("mutationAcyclicButton").click(); setTimeout(function () { res(document.getElementById("maBody").innerText.replace(/\\s+/g, " ")); }, 0); })';
  await ev(load([2, -2, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1])); await sleep(300);
  const noWarnBody = await ev(bodyAfterClick);
  await waitFor('!maState.running');
  check(!/720 linear orders/.test(noWarnBody), "no n! warning with orders 'auto' (JS engine, rank 6)", noWarnBody.slice(0, 120));
  await ev('window.MA_ORDERS = "all"; true');
  const warnBody = await ev(bodyAfterClick);
  await ev('if (maState.running) document.getElementById("maCancelButton").click(); true'); await sleep(200);
  check(/orders 'all'\) a NO answer has to try all 720 linear orders/.test(warnBody), "n! warning with orders 'all' (rank 6)", warnBody.slice(0, 160));
  await ev(load([1, 2, -2, 0, -2, 2])); await sleep(300);
  await run("Fomin-Neville Q, JS orders 'all'", ['NO', 'engine: JavaScript', 'no linear order of the vertices gives a certificate']);
  await ev(load([0, 1, -1, 1, 2, -2, 2, -1, -2, -1])); await sleep(300);
  await ev('document.getElementById("mutationAcyclicButton").click(); true'); await sleep(2000);
  during = await ev('document.getElementById("maStatus").innerText.replace(/\\s+/g, " ")');
  await ev('if (maState.running) document.getElementById("maCancelButton").click(); true'); await sleep(200);
  check(/linear order \d+\/120/.test(during) || /YES|NO/.test(during), "JS orders 'all' progress by linear orders", during);
  await ev('window.MA_ORDERS = undefined; delete window.MA_ORDERS; true');
  await ev(load([0, 1, -1, 1, 2, -2, 2, -1, -2, -1])); await sleep(300);
  const j6 = await run('former hard rank 5 case [0,1,-1,1,2,-2,2,-1,-2,-1], JS auto', ['engine: JavaScript']);
  await ev('window.MA_FORCE_JS = false; true');
  // 4. JS fallback because the WebAssembly files cannot be fetched
  await ev('maWasm = { promise: null, glue: null, module: null, error: null }; window.__realFetch = window.fetch; window.fetch = function (u) { return /\\/wasm\\//.test(String(u)) ? Promise.reject(new Error("blocked by the test")) : window.__realFetch.apply(this, arguments); }; maState.workerUrls = {}; true');
  await ev(load([0, 7, -110, -5, 79, -379])); await sleep(300);
  const f1 = await run('worked example, wasm fetch blocked -> JS auto', ['YES', 'engine: JavaScript', 'WebAssembly engine unavailable', 'blocked by the test']);
  await send('Page.captureScreenshot', { format: 'png' }).then(r => fs.writeFileSync(out + '/js_fallback.png', Buffer.from(r.result.data, 'base64')));
  await ev(load([2, -1002, 0, 1000, 0, 1])); await sleep(300);
  const f2 = await run('triangle (2,1000,1002)+tail, wasm fetch blocked -> JS auto', ['YES', 'engine: JavaScript', 'c-vector certificate']);
  // 5. JS fallback because the glue is broken inside the worker
  await ev('window.fetch = window.__realFetch; maWasm = { promise: null, glue: null, module: null, error: null }; maState.workerUrls = {}; maLoadWasm().then(function () { maWasm.glue = "/* broken */"; return true; })');
  await ev(load([1, 2, -2, 0, -2, 2])); await sleep(300);
  await run('FN Q, glue missing in worker -> JS auto', ['NO', 'engine: JavaScript', 'glue missing', 'Markov triangle']);
  check(j1.steps === f1.steps && j5.steps === f2.steps, 'same mutation paths from the JS engine, requested or as fallback');
  console.log('timings (button to verdict, ms, JS auto): FN Q ' + j2.ms + '; rank-5 NO ' + j3.ms + '; rank-7 NO ' + j4.ms + '; triangle+tail ' + j5.ms + '; former hard rank 5 ' + j6.ms);
  console.log('page errors/warnings:', logs.length ? '\n' + logs.join('\n') : 'none');
  console.log(results.every(x => x) ? 'ALL PASS (' + results.length + ' checks)' : 'SOME FAILED');
  ws.close(); process.exit(results.every(x => x) ? 0 : 1);
})().catch(e => { console.error('CDP FAIL', e.message); process.exit(1); });
