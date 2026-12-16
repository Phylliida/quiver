// Test from an otherwise empty directory containing only the v3 HTML.
const {chromium}=require(process.env.PW||'playwright'),assert=require('node:assert/strict'),fs=require('node:fs');
const url=require('node:url').pathToFileURL(process.cwd()+'/index.html').href;
(async()=>{const browser=await chromium.launch({executablePath:process.env.CH,args:['--no-sandbox']});try{
 const p=await browser.newPage({viewport:{width:1460,height:930},offline:true});p.setDefaultTimeout(12000);
 let err=[];p.on('pageerror',e=>err.push(String(e)));p.on('request',r=>{if(/^https?:/.test(r.url()))err.push(r.url())});
 await p.goto(url);await p.evaluate(async()=>{await preload();await document.fonts.ready});
 const stats=await p.evaluate(()=>{
  const walk=x=>new Set([...reach(fId(snap.roots[x]))].filter(i=>project(d[i])).map(i=>d[i][0]));
  const old=walk('Laurent.order_complete'),fresh=walk('V3.order_complete');let fail=[];
  for(const name of ['select_pass_cls','perron_limit_plus','select_exists_lambda_cls','signstable_plus_cls','Plane.Laurent.order_complete']){
    const full='QuiverMutation.'+name;if(!old.has(full)||fresh.has(full))fail.push(full)}
  for(const name of ['V3.step','V3.passing','V3.wall_tail','V3.recover','V3.positive_solve','V3.order_complete']){
    if(!fresh.has('QuiverMutation.Plane.'+name)||!getCode(fId(snap.roots[name])))fail.push(name)}
  const parts=Object.fromEntries(Object.keys(partInfo()).map(k=>[k,reading(plan,k).length]));
  if(!parts.law||!parts.selector||plan.existence!=='seedtail'||plan.column!=='dual')fail.push('defaults');
  for(const proof of ['seedtail','sinkpass'])for(const goal of ['twotest','braidlaw','ratmain']){
    plan.existence=proof;usePlan();root=sel=goal;commands.expand();
    const wanted=new Set(post(goal,x=>deps(x))),links=new Set([...wanted].flatMap(x=>deps(x).map(y=>x+'/'+y)));
    const given=new Set($$('.wire').map(e=>e.dataset.from+'/'+e.dataset.to));
    if(!visible.every(k=>wanted.has(k))||visible.length!==wanted.size||given.size!==links.size||![...given].every(e=>links.has(e)))fail.push(goal+proof);
    for(const el of $$('.box strong'))if(el.offsetHeight>59)fail.push(el.innerText);
  }
  return {fail,old:old.size,now:fresh.size,parts};
 });console.log(stats);assert.deepEqual(stats.fail,[]);assert(stats.now<stats.old);
 await p.goto(url+'#tab=list&goal=twotest&read=twotest&part=selector&sort=route&route=orbit.published.dual.brtbridge.pivots.etrule.gamefree.rawK.seedtail');await p.reload();await p.waitForFunction(()=>part==='selector');
 await p.click('[data-part=law]');await p.click('[data-act=readplan]');await p.locator('.mathPause summary').first().click();assert.equal(await p.evaluate(()=>!!document.querySelector('.mathPause [data-card=wrongpivot]')),true);await p.keyboard.press('Escape');
 await p.click('#save');const old={format:'atlas.plan.v2',plan:{mode:'orbit',rows:'rawK',column:'opp'},notes:{rotate:'v2 note',_88:'v2 formal'},byName:{_88:'QuiverMutation.Plane.Laurent.order_complete'}};
 await p.locator('#upload').setInputFiles({name:'demo.json',mimeType:'application/json',buffer:Buffer.from(JSON.stringify(old))});await p.waitForFunction(()=>notes.rotate==='v2 note');assert.equal(await p.evaluate(()=>inPlan.has('rotate')&&!inPlan.has('seedtail')&&notes[fId(snap.roots['Laurent.order_complete'])]==='v2 formal'),true);
 await p.click('[data-act=route]');await p.locator('[data-choice=existence]').selectOption('seedtail');await p.click('[data-act=apply]');assert(await p.evaluate(()=>!inPlan.has('rotate')&&inPlan.has('seedtail')));
 await p.click('[data-tab=lean]');await p.locator('#formalPick').selectOption('V3.order_complete');assert.equal(await p.evaluate(()=>lrec(sel)[0]),'QuiverMutation.Plane.V3.order_complete');await p.click('[data-act=guide]');await p.waitForSelector('#mBody [data-go]');await p.keyboard.press('Escape');
 await p.click('#save');let dl=p.waitForEvent('download');await p.click('[data-act=leanexport]');let v=JSON.parse(fs.readFileSync(await(await dl).path(),'utf8'));assert.equal(v.root,'QuiverMutation.Plane.V3.order_complete');assert(v.files['QuiverMutation.Plane.V3'].includes('theorem wall_tail'));assert.equal(await p.evaluate(()=>localStorage.getItem('mutationAtlasEdition2-notes')),null);assert.deepEqual(err,[]);console.log('OK: selector, signed-move map, archived proof comparisons, old note import, V3 module export.');
}finally{await browser.close()}})().catch(e=>{console.error(e);process.exit(1)});
