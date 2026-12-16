const {chromium}=require(process.env.PW||'playwright'),assert=require('node:assert/strict'),fs=require('node:fs');
const url=require('node:url').pathToFileURL(process.cwd()+'/index.html').href;
(async()=>{const browser=await chromium.launch({executablePath:process.env.CH,args:['--no-sandbox']});try{
 const p=await browser.newPage({viewport:{width:1392,height:907},offline:true});p.setDefaultTimeout(14000);
 let err=[];p.on('pageerror',e=>err.push(e.message));p.on('request',r=>{if(/^https?:/.test(r.url()))err.push(r.url())});
 const click=s=>p.locator(s).first().click(),ev=fn=>p.evaluate(fn),esc=()=>p.keyboard.press('Escape');
 await p.goto(url);await ev(async()=>{await preload();await document.fonts.ready});
 const stats=await ev(()=>{
  let goal=k=>'QuiverMutation.Plane.'+k;
  const walk=k=>new Set([...reach(fId(snap.roots[k]))].filter(i=>project(d[i])).map(i=>d[i][0]));
  const flat=walk('Free.Scalar.all_descents_seven'),bit=walk('Free.projected_in_P'),one=walk('Free.Sample.one_sample');let errors=[];
  for(let [set,list] of [[flat,['Free.Scalar.spend','Free.Scalar.same','Free.Scalar.jump_pay','Free.Scalar.descent_seven','Free.Scalar.descents_spec','Free.sharp_start']],[one,['Free.Ledger.Account.next','Free.Sample.exact_sign','Free.Ledger.loop_zero','Free.Sample.bills','Free.Sample.audit_fees']]])for(let name of list)if(!set.has(goal(name)))errors.push(name);
  if(bit.has(goal('Free.Scalar.all_descents_seven'))||flat.has(goal('Free.projectedC_cost'))||one.has(goal('Free.Scalar.all_descents_seven')))errors.push('wrong charge attribution');
  let n=0;const initial={...plan};
  for(let mode of ['simple','orbit','grid'])for(let exact of ['latepoint','earlypoint','etrule','signature']){
   plan=canonical({...plan,mode,exact});usePlan();root=sel=routeRoot();commands.expand();
   const expect=new Set(closure.flatMap(x=>deps(x).map(y=>x+'/'+y))),actual=new Set($$('.wire').map(e=>e.dataset.from+'/'+e.dataset.to));
   if(visible.length!==closure.length||expect.size!==actual.size||![...actual].every(k=>expect.has(k)))errors.push([mode,exact,'edges']);
   if(visible.some(x=>!inPlan.has(x)))errors.push('scope');
   const md=planText('cost');if(!reading(plan,'cost').every(x=>md.includes(paper[x].title))||md.includes('Uses: 0.'))errors.push('export');
   if(sharpPlan(plan)!==md.includes('Never round an update'))errors.push('cost scope');
   if(sharpPlan(plan)&&(!md.includes(paper[exact].title)||!md.includes('Example (not a premise): Decode a wall')))errors.push('example');
   if(sharpPlan(plan)&&planText('all').includes('What Lean counts'))errors.push('tariff on main proof');
   n++;
  }
  plan=initial;usePlan();reset(routeRoot(),'map');
  return {flat:flat.size,bit:bit.size,one:one.size,errors,n,guide:Object.keys(snap.tour).length,parts:Object.fromEntries(Object.keys(partInfo()).map(k=>[k,reading(plan,k).length]))};
 });console.log(stats);assert.deepEqual(stats.errors,[]);assert.equal(stats.n,12);
 assert.equal(await ev(()=>sel),'ratmain');await click('[data-tab=list]');await click('[data-part=cost]');
 for(const key of ['earlypoint','etrule','signature','latepoint']){
   await click(`[data-cost=${key}]`);assert.equal(await ev(()=>plan.exact),key);assert.equal(await ev(()=>part),'cost');
   assert.equal(await ev(()=>sel),key.endsWith('point')?'rationalrun':'runtime');
   assert.equal(await ev(()=>selectedReading().includes('weightjump')),key.endsWith('point'));
 }
 await click('[data-act=readplan]');const demo=p.locator('.routeReader .mathPause').filter({hasText:'Decode a wall'});await demo.locator('summary').first().click();
 const slider=demo.locator('input[type=range]'); const decode=async j=>{await slider.fill(String(j));return demo.locator('[data-decoded]').allTextContents()};
 assert.deepEqual(await decode(5),['pending','pending']);assert((await demo.locator('.probeResult').textContent()).includes('-7/4096'));
 for(let j=0;j<=18;j++)assert.deepEqual(await decode(j),j<9?['pending','pending']:['zero','negative']);
 await slider.fill('9');await demo.locator('.pointDemo').scrollIntoViewIfNeeded();if(process.env.QA)await demo.locator('.pointDemo').screenshot({path:process.env.QA+'/example.png'});
 await esc();await click('[data-cost=earlypoint]');await p.reload();await p.waitForFunction(()=>plan.exact==='earlypoint'&&part==='cost');
 await click('[data-act=route]');await click('[data-path=oldmass]');assert.deepEqual(await p.locator('[data-choice=exact] option').evaluateAll(v=>v.map(x=>x.value)),['etrule','signature']);
 await click('[data-act=apply]');assert.equal(await ev(()=>routeRoot()),'main');assert.equal(await p.locator('[data-part=meter]').count(),0);
 await click('[data-act=route]');await click('[data-act=defaults]');await click('[data-act=apply]');await click('[data-part=meter]');assert.equal(await ev(()=>sel),'flatscope');
 await click('#save');const prior={format:'atlas.plan.v3',plan:{mode:'orbit',rows:'rawK',existence:'seedtail',exact:'etrule',column:'dual'},notes:{seedtail:'old passing',_321:'old formal'},byName:{_321:'QuiverMutation.Plane.V3.passing'}};
 await p.locator('#upload').setInputFiles({name:'old-v3.json',mimeType:'application/json',buffer:Buffer.from(JSON.stringify(prior))});await p.waitForFunction(()=>notes.seedtail==='old passing');assert(await ev(()=>plan.existence==='seedtail'&&plan.exact==='etrule'&&routeRoot()==='main'&&notes[fId(snap.roots['V3.passing'])]==='old formal'));
 await click('[data-cost=latepoint]');await click('[data-tab=lean]');assert.equal(await ev(()=>lrec(sel)[0]),'QuiverMutation.Plane.Free.Scalar.all_descents_seven');
 await p.locator('#formalPick').selectOption('Free.Sample.one_sample');await p.waitForFunction(()=>sel===fId(snap.roots['Free.Sample.one_sample']));await click('#save');let dl=p.waitForEvent('download');await click('[data-act=leanexport]');let data=JSON.parse(fs.readFileSync(await(await dl).path(),'utf8'));assert(data.files['QuiverMutation.Plane.Free.OneSample'].includes('theorem one_sample'));assert.equal(data.root,'QuiverMutation.Plane.Free.Sample.one_sample');assert(data.declarations.some(t=>t.name.endsWith('Ledger.Account.wide')));
 await esc();await p.setViewportSize({width:390,height:844});await click('[data-tab=list]');await click('[data-part=cost]');await click('[data-cost=earlypoint]');assert.equal(await ev(()=>plan.exact),'earlypoint');assert(await ev(()=>document.body.scrollWidth<=innerWidth+2&&$('list').scrollWidth<=$('list').clientWidth+2));
 assert.equal(await ev(()=>localStorage.getItem('mutationAtlasEdition3-notes')),null);assert.deepEqual(err,[]);console.log('OK: sharp and short views, exact demo, old notes, scalar and one-point scopes, export, offline and mobile.');
}finally{await browser.close()}})().catch(e=>{console.error(e);process.exit(1)});
