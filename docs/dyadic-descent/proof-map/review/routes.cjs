// Visit the shipped planner without changing preference storage or accessing the network.
const {chromium}=require(process.env.PW||'playwright'),assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
(async()=>{const b=await chromium.launch({executablePath:process.env.CH||undefined,args:['--no-sandbox']});try{
 const p=await b.newPage({offline:true});const src=path.resolve(__dirname,'../index.html');
 await p.goto(require('node:url').pathToFileURL(src).href);
 const data=await p.evaluate(()=>{
  let variants=[];function run(i,p){let k=Object.keys(choices)[i];if(k){for(let [a] of choices[k].slice(1))run(i+1,{...p,[k]:a});return}
   for(let mode in routes){plan={...p,mode};usePlan();let keys=vocabKeys(closure);let text=planText();let bad=closure.filter(k=>!text.includes(paper[k].title)||deps(k).some(a=>closure.indexOf(a)<0||closure.indexOf(a)>=closure.indexOf(k)));if(bad.length||keys.some(k=>!text.includes(glossary[k].body)))throw Error('Missing content '+bad.join(','));variants.push([Object.values(plan).join('.'),closure.slice(),keys]);}}
  let base=defaultPlan();run(0,base);return {base:Object.values(base).join('.'),variants,guide:Object.keys(snap.tour).length};
 });assert.equal(new Set(data.variants.map(x=>x[0])).size,672);console.log('Variants',data.variants.length,'guide',data.guide);
 const keys=[...new Map(data.variants.flatMap(([route,xs])=>xs.map(k=>[k,route]))).keys()];
 const cards=fs.readFileSync(path.join(__dirname,'cards.txt'),'utf8').trim().split('\n').map(x=>x.split(' ')[0]);
 for(let key of ['test','checks','projsize','monoe','fpt','cleargrid','qfive']){let route=data.variants.find(t=>t[1].includes(key))?.[0]||data.base;await p.goto('about:blank');await p.goto(require('node:url').pathToFileURL(src).href+`#tab=map&goal=${key}&read=${key}&route=${route}`);await p.waitForFunction(k=>sel===k, key,{timeout:5000})}
 console.log('Additional entries vs review baseline:',keys.filter(k=>!cards.includes(k)));if(process.env.ROUTE_OUT) fs.writeFileSync(process.env.ROUTE_OUT,JSON.stringify(data)+'\n');
}finally{await b.close()}})().catch(e=>{console.error(e);process.exit(1)});
