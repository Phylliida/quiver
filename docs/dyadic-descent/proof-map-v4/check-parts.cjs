// Structural and UI regression: mathematical dependencies are distinct from optional examples.
const {chromium}=require(process.env.PW||'playwright'), assert=require('node:assert/strict'), fs=require('fs');
const url=require('url').pathToFileURL(process.cwd()+'/index.html').href;
(async()=>{const b=await chromium.launch({executablePath:process.env.CH,args:['--no-sandbox']});try{
 const p=await b.newPage({viewport:{width:1360,height:902},offline:true});p.setDefaultTimeout(6000);let faults=[];p.on('pageerror',e=>faults.push(String(e)));p.on('request',q=>{if(q.url().startsWith('http'))faults.push(q.url())});await p.goto(url);
 const result=await p.evaluate(()=>{
 let count=0,issues=[];function check(q,m){if(!q)issues.push(m)}
 function run(i,v){const k=Object.keys(choices)[i];if(k){for(const [id] of choices[k].slice(1))run(i+1,{...v,[k]:id});return}
 for(const mode of Object.keys(routes)){
  const p={...v,mode};if(pointChoice(p.exact)&&!supportsSharp(p))continue;let active=new Set();
  for(const role of Object.keys(partInfo(p))){let ys=reading(p,role),root=partInfo(p)[role][1],got=new Set();for(let x of ys){check(!got.has(x)&&deps(x,p).every(y=>got.has(y)),x+' topo '+mode);got.add(x);if(role==='all')active.add(x);else if(role!=='law'&&role!=='meter'&&role!=='sample')check(active.has(x),'subset '+mode+x)}check(ys.at(-1)===root,role+' endpoint');
   if(role==='finite'){check(!['sweeps','plane','gradient','kernel','correct','switch','cross','positive'].some(z=>got.has(z)),'PSD scope');if(p.pivot==='pivots')check(!got.has('cox')&&!got.has('seed')&&got.has('psdbridge'),'PSD independence');else check(got.has('seedbridge'),'shared seed proof')}
   if(role==='law')check(['ray','mutlaw','ready','braidlaw','seedtail','slide'].every(y=>got.has(y))&&!got.has('rotate'),'law');
   if(role==='selector'||role==='logic'){
     check(got.has('seedtail')===(p.existence==='seedtail')&&got.has('rotate')===(p.existence==='sinkpass'),'route leakage');
     check(!got.has('mutlaw')&&!got.has('ready')&&!got.has('braidlaw'),'optional consequence on recognition route');
     if(p.existence==='seedtail')check(['forward','tailbase','tailalign','tailstep','family','transfer','st','tails'].every(y=>got.has(y)),'family step missing');
   }
   if(role==='logic'){
    check(got.has(p.rows)&&got.has('kernel'),'rows missing');
    check(got.has('plane')===(p.rows==='geometricK'),'unrequested projector');
    if(p.mode==='orbit')check(['current','onegap','onesign','orbitbound','onebound','cofactor','dualnorm','tails'].every(k=>got.has(k))&&!got.has('gradient')&&!got.has('cleargrid')&&!got.has('balance'),'one chamber');
    check(!got.has('sweeps')&&!got.has('barrier')&&!got.has('epochs'),'scheduler leak');if(projected(p))check(['freeze','noreturn','haltfree','recognize'].every(z=>got.has(z)),'missing termination');else check(!got.has('haltfree'),'overclaim')}
   if(role==='sample')check(got.has('samplewidth')&&got.has('samplepoint')&&got.has('sampleaudit')&&!got.has('cachedcount')&&!got.has('flatscope'),'sample');
   if(role==='meter')check(got.has('cachedcount')&&got.has('flatscope')&&!got.has('decode'),'audit');
   if(role==='cost'&&sharpPlan(p))check(['unitcost','radscale','heightcap','probelevels','epochs','cachedcount','weightjump','storedwidth','querypoly','decode','isocost','signature',p.exact,'rationalrun'].every(x=>got.has(x))&&!got.has('flatscope')&&!got.has('etrule')&&!got.has('bill')&&!got.has('projsize')&&!got.has(p.exact==='earlypoint'?'latepoint':'earlypoint'),'point proof');
   if(role==='cost'&&projected(p)&&!sharpPlan(p))check(['arithscale','widthstep','epochs','projsize','bill'].every(k=>got.has(k)),'width omission');
   if(role==='cost')check(got.has('sweeps')&&got.has('barrier'),'cost without schedule');
   if(role==='all'){check(ys.indexOf('correct')<ys.indexOf('sweeps')&&ys.indexOf(partInfo(p).cost[1])<ys.indexOf('finite')&&!got.has('qm'),'narrative order');check(got.has('ratmain')===sharpPlan(p)&&got.has('fastgame')===sharpPlan(p)&&got.has('cachedcount')===sharpPlan(p)&&!got.has('flatscope'),'scope');if(!sharpPlan(p))check(got.has('runtime')&&got.has(p.exact),'short path')}
   count++;
  }
 }}run(0,defaultPlan());return {count,issues:issues.slice(0,5),order:closure,psd:reading(plan,'finite'),logic:reading(plan,'logic').length,cost:reading(plan,'cost').length};
 });console.log(result);assert.deepEqual(result.issues,[]);assert.equal(result.count,29952);
 const click=q=>p.locator(q).first().click();await click('[data-tab=list]');
 for(const part of ['selector','law','logic','cost','meter','sample','finite','all']){
  await click(`[data-part=${part}]`);await click('[data-act=readplan]');
  const r=await p.evaluate(()=>({part,extras:$$('.mathPause').length,n:$$('.routeReader>.claim').length,want:selectedReading().length,errors:mathErr}));assert.equal(r.part,part);assert.equal(r.n,r.want);assert(r.extras>0);assert(!r.errors.length);await p.keyboard.press('Escape');
  const wait=p.waitForEvent('download');await click(part==='all'?'[data-act=textsave]':'[data-act=partsave]');const f=await wait;const md=fs.readFileSync(await f.path(),'utf8');assert(md.includes('## Definitions and conventions'));assert(md.includes('Example (not a premise)'));if(part==='selector')assert(md.includes('One mutation, one matrix')&&!md.includes('Sink reversals on a seed'));if(part==='law')assert(md.includes('Mutate the selected companion')&&md.includes('The signed linear move'));if(part==='finite')assert(!md.includes('Dyadic scheduling')&&!md.includes('Coxeter identities'));if(part==='logic')assert(md.includes('Recognition without epochs')&&!md.includes('### '+r.want+'. Dyadic scheduling'));if(part==='all')assert(md.includes('Background (not a premise)')&&md.includes('III · Semidefinite recognition'));if(process.env.T)fs.writeFileSync(process.env.T+'/export-'+part+'.md',md)
 }
 await p.setViewportSize({width:390,height:844});await click('[data-part=finite]');await click('[data-goalpart=fastgame]');assert.equal(await p.evaluate(()=>root),'fastgame');await p.reload();await p.waitForFunction(()=>sel==='fastgame');assert.deepEqual(faults,[]);console.log('All 4224 configurations · 29952 part orders pass. Reader, exports, small-screen focus, reload and offline checks passed.');
}finally{await b.close()}})().catch(e=>{console.error(e);process.exit(1)});
