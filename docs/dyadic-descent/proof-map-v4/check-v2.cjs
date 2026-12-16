// Usage: node check-v2.cjs in the directory of a standalone v3 HTML.
const {chromium}=require(process.env.PW||'playwright'), assert=require('node:assert/strict'), fs=require('node:fs');
const url=require('node:url').pathToFileURL(process.cwd()+'/index.html').href;
(async()=>{const browser=await chromium.launch({executablePath:process.env.CH,args:['--no-sandbox']});try{
 const p=await browser.newPage({viewport:{width:1280,height:930},offline:true});p.setDefaultTimeout(12000);
 let err=[];p.on('pageerror',e=>err.push(String(e)));p.on('request',r=>{if(/^https?:/.test(r.url()))err.push(r.url())});
 await p.goto(url);await p.evaluate(async()=>{await preload();await document.fonts.ready});
 const stats=await p.evaluate(()=>{
 const rows=plan.rows;const snapKey=snap.roots['Free.projected_in_P'], reachIds=reach(fId(snapKey));
 const problems=[];let epochs=closure.indexOf('sweeps');if(closure.indexOf('recognize')>=epochs)problems.push('order');
 if(v1Index.length!==31713||v1Index.includes(-1))problems.push('missing v1 names');
 for(let name of ['Free.projectedC_iff','Free.projectedC_cost','Free.components_cost','Free.realGeometry'])if(!reachIds.has(snap.roots[name]))problems.push(name);
 let proofs=['rawK','onegap','orbitbound','onebound','onesign','querypoly','widthstep','sink','factor','radscale'];
 for(let key of proofs)if(!inPlan.has(key)||!paper[key].proof)problems.push(key);
 let viewed=0;for(let mode of Object.keys(routes))for(let row of ['rawK','geometricK']){plan=canonical({...plan,rows:row,mode});usePlan();root=sel=routeRoot();commands.expand();
 if(!visible.every(k=>inPlan.has(k))||visible.length!==closure.length)problems.push('card set');
 const edgesWant=new Set(closure.flatMap(x=>deps(x).map(y=>x+'/'+y))),edgesSeen=new Set($$('.wire').map(e=>e.dataset.from+'/'+e.dataset.to));
 if(edgesWant.size!==edgesSeen.size||![...edgesWant].every(e=>edgesSeen.has(e)))problems.push([mode,row,'edge count',edgesWant.size,edgesSeen.size]);viewed++}
 return {problems,viewed,rows,records:d.length,reach:reachIds.size,project:d[snapKey][0],goal:snap.roots['Free.components_iff'],old:v1Index.indexOf(snap.roots['Free.components_iff'])}
 });console.log('Snapshot and graph:',stats);assert.deepEqual(stats.problems,[]);assert.equal(stats.rows,'rawK');assert(stats.old>=0);
 await p.goto(url.split('#')[0]+'#tab=list&part=logic&goal=recognize&read=recognize');await p.reload();await p.waitForFunction(()=>part==='logic');
 await p.click('#save');const m={format:'atlas.plan.v1',plan:{mode:'simple'},notes:{kernel:'first',['_'+stats.old]:'v1 formal'}};
 await p.locator('#upload').setInputFiles({name:'demo.json',mimeType:'application/json',buffer:Buffer.from(JSON.stringify(m))});await p.waitForFunction(()=>notes.kernel==='first');assert.equal(await p.evaluate(()=>plan.rows),'geometricK');assert.equal(await p.evaluate(i=>notes['_'+i],stats.goal),'v1 formal');
 await p.click('#save');let wait=p.waitForEvent('download');await p.click('[data-act=jsonsave]');let f=JSON.parse(fs.readFileSync(await(await wait).path(),'utf8'));assert.equal(f.byName['_'+stats.goal],'QuiverMutation.Plane.Free.components_iff');assert.equal(f.format,'atlas.plan.v4');assert.equal(f.plan.existence,'sinkpass');assert.equal(await p.evaluate(()=>localStorage.getItem('mutationAtlas-notes')),null);
 await p.keyboard.press('Escape');await p.click('[data-tab=lean]');await p.waitForSelector('#formalPick');assert.equal(await p.evaluate(()=>lrec(sel)[0]),'QuiverMutation.Plane.Free.Scalar.all_descents_seven');
 assert.deepEqual(err,[]);console.log('v1 → v4 import by Lean name, v4 export, independent storage, all principal graphs and full new cost closure passed.');
}finally{await browser.close()}})().catch(e=>{console.error(e);process.exit(1)});
