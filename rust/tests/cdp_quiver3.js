// Headless-Chromium test of quiver3.html's MUTATION-ACYCLIC? button with the WebAssembly engine and the JS fallback.
// Needs: python3 -m http.server 8765 in the site root, chromium --headless --remote-debugging-port=9333.
//   node tests/cdp_quiver3.js [outdir]
'use strict';
const fs = require('fs');
const out = process.argv[2] || '.';
const sleep = ms => new Promise(r => setTimeout(r, ms));
(async () => {
  const t = await (await fetch('http://127.0.0.1:9333/json/new?about:blank', { method: 'PUT' })).json();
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
  await send('Page.navigate', { url: 'http://127.0.0.1:8765/quiver3.html' });
  await waitFor('typeof simulation !== "undefined" && !!simulation && typeof MutationAcyclic !== "undefined"');
  const wl = await waitFor('maWasm.module !== null || maWasm.error !== null', 30000);
  console.log('[wasm load] ' + wl + 'ms after page ready: ' + await ev('maWasm.module ? "compiled module, glue " + maWasm.glue.length + " chars" : "ERROR " + maWasm.error'));
  const results = [];
  const run = async (label, expect) => {
    await ev('document.getElementById("extrasPanel").style.display = "flex"; document.getElementById("mutationAcyclicButton").click(); true');
    const ms = await waitFor('!maState.running && /YES|NO|ERROR/.test(document.getElementById("maStatus").textContent)');
    const st = await ev('document.getElementById("maStatus").innerText.replace(/\\s+/g, " ")');
    const body = await ev('document.getElementById("maBody").innerText.replace(/\\s+/g, " ")');
    const steps = await ev('maState.plan ? JSON.stringify(maState.plan.names) : null');
    const ok = expect.every(x => (st + ' ' + body).includes(x));
    results.push(ok);
    console.log((ok ? 'PASS' : 'FAIL') + ' [' + label + '] ' + ms + 'ms | ' + st.slice(0, 200) + ' | path ' + steps + ' | ' + body.slice(0, 140));
    return { st, body, steps, ms };
  };
  const load = up => `(function(){ var B = MutationAcyclic.fromUpper(${JSON.stringify(up)}); var n = B.length, nodes = [], links = [];
      for (var i = 0; i < n; i++) nodes.push({id: String(i), color: 'white', x: 300 * Math.cos(2 * Math.PI * i / n), y: 300 * Math.sin(2 * Math.PI * i / n), label: 'v' + i});
      for (var i = 0; i < n; i++) for (var j = 0; j < n; j++) if (B[i][j] > 0n) links.push({source: String(i), target: String(j), color: 'white', label: '' + B[i][j]});
      closeMutationAcyclicPanel(); svg.selectAll('*').remove(); ForceGraph({nodes: nodes, links: links}); resetMutationGraph(); return true; })()`;
  // 1. WebAssembly engine
  await run('default quiver, wasm', ['engine: WebAssembly']);
  await ev(load([0, 7, -110, -5, 79, -379])); await sleep(300);
  const w1 = await run('worked example, wasm', ['YES', 'engine: WebAssembly', 're-checked in the page']);
  await send('Page.captureScreenshot', { format: 'png' }).then(r => fs.writeFileSync(out + '/wasm_yes.png', Buffer.from(r.result.data, 'base64')));
  await ev(load([1, 2, -2, 0, -2, 2])); await sleep(300);
  const w2 = await run('Fomin-Neville Q, wasm', ['NO', 'engine: WebAssembly']);
  await ev(load([0, 1, 2, -2, 0, -2, 2, 2, 0, 0])); await sleep(300);
  const w3 = await run('rank 5 NO (py 48 s, js 8.5 s), wasm', ['NO', 'engine: WebAssembly']);
  // 2. progress + cancel on a long rank-5 case
  await ev(load([0, 1, -1, 1, 2, -2, 2, -1, -2, -1])); await sleep(300);
  await ev('document.getElementById("mutationAcyclicButton").click(); true'); await sleep(3000);
  const during = await ev('document.getElementById("maStatus").innerText.replace(/\\s+/g, " ") + " | cancel visible: " + (document.getElementById("maCancelButton").style.display !== "none")');
  await ev('document.getElementById("maCancelButton").click(); true'); await sleep(200);
  const after = await ev('document.getElementById("maStatus").innerText + " | worker: " + maState.worker + " | running: " + maState.running');
  const cancelOk = /linear order \d+\/120/.test(during) && /cancelled/.test(after) && /worker: null/.test(after);
  results.push(cancelOk);
  console.log((cancelOk ? 'PASS' : 'FAIL') + ' [progress + cancel] during: ' + during + ' || after: ' + after);
  // 3. JS fallback, requested
  await ev('window.MA_FORCE_JS = true; true');
  await ev(load([0, 7, -110, -5, 79, -379])); await sleep(300);
  const j1 = await run('worked example, forced JS', ['YES', 'engine: JavaScript', 'requested']);
  await ev(load([1, 2, -2, 0, -2, 2])); await sleep(300);
  const j2 = await run('Fomin-Neville Q, forced JS', ['NO', 'engine: JavaScript']);
  await ev(load([0, 1, 2, -2, 0, -2, 2, 2, 0, 0])); await sleep(300);
  const j3 = await run('rank 5 NO, forced JS', ['NO', 'engine: JavaScript']);
  await ev('window.MA_FORCE_JS = false; true');
  // 4. JS fallback because the WebAssembly files cannot be fetched
  await ev('maWasm = { promise: null, glue: null, module: null, error: null }; window.__realFetch = window.fetch; window.fetch = function (u) { return /\\/wasm\\//.test(String(u)) ? Promise.reject(new Error("blocked by the test")) : window.__realFetch.apply(this, arguments); }; maState.workerUrls = {}; true');
  await ev(load([0, 7, -110, -5, 79, -379])); await sleep(300);
  const f1 = await run('worked example, wasm fetch blocked', ['YES', 'engine: JavaScript', 'WebAssembly engine unavailable', 'blocked by the test']);
  await send('Page.captureScreenshot', { format: 'png' }).then(r => fs.writeFileSync(out + '/js_fallback.png', Buffer.from(r.result.data, 'base64')));
  // 5. JS fallback because the glue is broken inside the worker
  await ev('window.fetch = window.__realFetch; maWasm = { promise: null, glue: null, module: null, error: null }; maState.workerUrls = {}; maLoadWasm().then(function () { maWasm.glue = "/* broken */"; return true; })');
  await ev(load([1, 2, -2, 0, -2, 2])); await sleep(300);
  await run('FN Q, glue missing in worker', ['NO', 'engine: JavaScript', 'glue missing']);
  const same = JSON.stringify(w1.steps) === JSON.stringify(j1.steps) && JSON.stringify(j1.steps) === JSON.stringify(f1.steps);
  results.push(same);
  console.log((same ? 'PASS' : 'FAIL') + ' [same mutation path from both engines] ' + w1.steps);
  console.log('timings (button to verdict, ms): FN Q wasm ' + w2.ms + ' js ' + j2.ms + '; rank-5 NO wasm ' + w3.ms + ' js ' + j3.ms);
  console.log('page errors/warnings:', logs.length ? '\n' + logs.join('\n') : 'none');
  console.log(results.every(x => x) ? 'ALL PASS' : 'SOME FAILED');
  ws.close(); process.exit(results.every(x => x) ? 0 : 1);
})().catch(e => { console.error('CDP FAIL', e.message); process.exit(1); });
