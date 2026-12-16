{
/* ---------------- DATA: original passages ---------------- */
const getORF=(f,s)=>(f==="B"?ORF_B:ORF)[s],getWRF=(f,s)=>(f==="B"?WRF_B:WRF)[s];

const G={ /* [boy,moy,eoy] */
comp:{n:"Reading Composite",above:[289,349,405],at:[220,285,330],below:[180,235,280]},
orf:{n:"ORF Words Correct",above:[90,105,118],at:[70,86,100],below:[55,68,80]},
acc:{n:"ORF Accuracy",above:[98,99,99],at:[95,96,97],below:[89,92,94],pct:1},
ret:{n:"Retell",above:[33,40,46],at:[20,26,30],below:[10,18,20]},
rq:{n:"Retell Quality",above:[99,99,99],at:[2,2,3],below:[1,1,2]},
maze:{n:"Maze Adjusted",above:[11,16,23],at:[8,11,19],below:[5,7,14]}};
const SI={boy:0,moy:1,eoy:2},SN={boy:"Fall",moy:"Winter",eoy:"Spring"},SL={boy:"Beginning of year",moy:"Middle of year",eoy:"End of year"};
const LV={above:"Above Benchmark",at:"At Benchmark",below:"Below Benchmark",well:"Well Below Benchmark"};
function level(m,v,s){const g=G[m],i=SI[s];if(v==null||isNaN(v))return null;if(v>=g.above[i])return"above";if(v>=g.at[i])return m==="rq"?"at":"at";if(v>=g.below[i])return"below";return"well"}

/* ---------------- helpers ---------------- */
const $=id=>document.getElementById(id);
const esc=s=>String(s).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const NUM={"0":"zero","1":"one","2":"two","3":"three","4":"four","5":"five","6":"six","7":"seven","8":"eight","9":"nine","10":"ten","11":"eleven","12":"twelve","20":"twenty","100":"hundred","1000":"thousand","2000":"two"};
const HG=["to too two","there their theyre","for four fore","know no","right write","hear here","see sea","by buy bye","ate eight","one won","new knew","blue blew","through threw","wood would","made maid","tail tale","sun son","flour flower","whole hole","weak week","road rode","pair pear","our hour","dear deer","night knight","red read","plain plane","sale sail","its it","mr mister","ok okay","oclock","dont do","whats what"];
const HM={};HG.forEach(g=>{const a=g.split(" ");a.forEach(w=>HM[w]=a[0])});
const FILL=new Set(["um","uh","umm","uhh","er","erm","ah","hmm","mm","mhm","uhm"]);
function norm(w){w=w.toLowerCase().replace(/[’'`]/g,"").replace(/[^a-z0-9]/g,"");return NUM[w]||w}
function canon(w){return HM[w]||w}
function lev(a,b){if(Math.abs(a.length-b.length)>1)return 2;const m=[];for(let i=0;i<=a.length;i++){m[i]=[i];for(let j=1;j<=b.length;j++)m[i][j]=i?Math.min(m[i-1][j]+1,m[i][j-1]+1,m[i-1][j-1]+(a[i-1]===b[j-1]?0:1)):j}return m[a.length][b.length]}
function same(a,b){if(!a||!b)return false;a=canon(a);b=canon(b);if(a===b)return true;return a.length>=6&&b.length>=6&&lev(a,b)<=1}
function toks(t){return t.replace(/[-–—/]/g," ").split(/\s+/).map(norm).filter(x=>x&&!FILL.has(x))}
function median(a){a=a.filter(v=>v!=null).slice().sort((x,y)=>x-y);if(!a.length)return null;if(a.length===2)return Math.round((a[0]+a[1])/2);return a[Math.floor(a.length/2)]}
function rng(seed){let s=seed>>>0;return()=>{s=(s*1664525+1013904223)>>>0;return s/4294967296}}
function hash(str){let h=2166136261;for(const c of str)h=Math.imul(h^c.charCodeAt(0),16777619);return h>>>0}

/* ---------------- alignment of speech to text ---------------- */
function align(wn,text,forced){
  const N=wn.length,st=new Uint8Array(N),T=toks(text);let p=0;
  for(let i=0;i<T.length;i++){
    let t=T[i],used=false;
    while(p<N&&forced.has(p)){st[p]=2;if(same(wn[p],t)){p++;used=true;break}p++}
    if(used)continue;if(p>=N)break;
    if(same(wn[p],t)){st[p]=1;p++;continue}
    let sc=-1;for(let k=p-1;k>=Math.max(0,p-3);k--)if(st[k]===3&&same(wn[k],t)){sc=k;break}
    if(sc>=0){st[sc]=1;continue}
    let j=-1;for(let k=p;k<Math.min(N,p+5);k++)if(same(wn[k],t)){j=k;break}
    if(j>p&&t.length<=3&&!(i+1<T.length&&j+1<N&&same(wn[j+1],T[i+1])))j=-1;
    if(j<0&&i+1<T.length)for(let k=p+5;k<Math.min(N-1,p+16);k++)if(same(wn[k],t)&&same(wn[k+1],T[i+1])){j=k;break}
    if(j>=0){for(let k=p;k<j;k++)st[k]=2;st[j]=forced.has(j)?2:1;p=j+1;continue}
    let back=-1;for(let k=p-1;k>=Math.max(0,p-3);k--)if(same(wn[k],t)){back=k;break}
    if(back>=0){if(st[back]===3)st[back]=1;continue}
    st[p]=3;p++;
  }
  return{p,st:Array.from(st)};
}
function isErr(r,i){if(r.tOk.includes(i))return false;if(r.tErr.includes(i))return true;return(r.st[i]||0)>=2}
function readScore(r){const b=r.bracket||0;let e=0;for(let i=0;i<b;i++)if(isErr(r,i))e++;return{total:b,err:e,wc:b-e}}

/* ---------------- retell scoring ---------------- */
const STOP=new Set("about after again also because been before being came come could does doing down each even every from going have here into just like made make many more most much must only other over really said same some such than that their them then there these they thing things this those through very want went were what when where which while will with would your yeah okay kind sort stuff".split(" "));
function retellParts(text,content){
  const out=[];const sents=text.split(/(?<=[.!?])\s+/);const cs=new Set(content);
  sents.forEach(s=>{
    const raw=s.split(/\s+/).filter(Boolean);
    const words=raw.map(w=>({w,n:norm(w)})).filter(o=>o.n&&!FILL.has(o.n));
    const rel=words.some(o=>o.n.length>=4&&!STOP.has(o.n)&&cs.has(o.n.slice(0,5)));
    words.forEach(o=>out.push({w:o.w,n:o.n,on:rel}));
  });
  for(let i=4;i<=out.length;i++){/* drop exact repeats of 4-word runs */
    const g=out.slice(i-4,i).map(o=>o.n).join(" ");
    for(let k=0;k+4<=i-4;k++){if(out.slice(k,k+4).map(o=>o.n).join(" ")===g){for(let q=i-4;q<i;q++)out[q].on=false;break}}
  }
  return out;
}
function contentStems(words){const s=new Set();words.forEach(w=>{const n=norm(w);if(n.length>=4&&!STOP.has(n))s.add(n.slice(0,5))});return[...s]}
function retellScore(rt){
  if(!rt||!rt.given)return null;
  if(rt.override!=null&&rt.override!=="")return+rt.override;
  if(rt.mic===false)return null;
  return rt.parts.filter((o,i)=>rt.off.includes(i)?!o.on:o.on).length;
}
function retellOnFlag(rt,i){const o=rt.parts[i];return rt.off.includes(i)?!o.on:o.on}
function suggestQ(rt,content){const cs=new Set(content),d=new Set();rt.parts.forEach((o,i)=>{if(retellOnFlag(rt,i)&&o.n.length>=4&&!STOP.has(o.n)&&cs.has(o.n.slice(0,5)))d.add(o.n.slice(0,5))});const n=d.size;return n<=2?1:n<=5?2:3}

/* ---------------- maze build ---------------- */
function buildMaze(s){
  const m=MAZE[s],R=rng(hash(s+"maze")),items=[],parts=[];
  m.x.split(/\s+/).forEach(w=>{const mm=w.match(/^([^{]*)\{([^}]+)\}(.*)$/);
    if(!mm){parts.push({text:w});return}
    const all=mm[2].split("|"),ans=all[0];
    for(let k=all.length-1;k>0;k--){const j=Math.floor(R()*(k+1));[all[k],all[j]]=[all[j],all[k]]}
    items.push({ans,opts:all});parts.push({pre:mm[1],item:items.length-1,post:mm[3]});});
  return{title:m.t,items,parts};
}
function mazeScore(mz){if(!mz)return null;let last=-1;mz.ans.forEach((a,i)=>{if(a!=null)last=i});let c=0,inc=0;for(let i=0;i<=last;i++){if(mz.ans[i]===mz.key[i])c++;else inc++}return{c,inc,adj:Math.max(0,Math.floor(c-inc/2+0.5))}}

/* ---------------- storage ---------------- */
const KEY="rcu3.results.v1";
function loadAll(){try{return JSON.parse(localStorage.getItem(KEY)||"[]")}catch(e){return[]}}
function saveAll(a){try{localStorage.setItem(KEY,JSON.stringify(a))}catch(e){}}
function saveRec(r){const a=loadAll();const i=a.findIndex(x=>x.id===r.id);if(i>=0)a[i]=r;else a.unshift(r);saveAll(a)}

/* ---------------- capabilities ---------------- */
let dict=null,tts=null,dictState="idle",sink=null;
var micChecked=false;function micChecked0(){micChecked=true;micPill()}setTimeout(micChecked0,6000);
const INCLAUDE=!!(window.claude&&claude.use);
const use=n=>INCLAUDE?claude.use(n).catch(()=>null):Promise.resolve(null);
/* Outside Claude: the browser's own speech recognition (Chrome, Edge) with the same shape as Claude's dictation */
function browserDict(){
  const SR=window.SpeechRecognition||window.webkitSpeechRecognition;if(!SR)return null;
  let rec=null,want=false,state="idle",lastErr=null,stopRes=null,startRes=null,startRej=null;const P=[],F=[],ST=[];
  const set=(st,reason)=>{state=st;ST.forEach(h=>h(reason?{state:st,reason}:{state:st}))};
  function mk(){rec=new SR();rec.lang="en-US";rec.continuous=true;rec.interimResults=true;rec.maxAlternatives=1;
    rec.onstart=()=>{set("listening");if(startRes){startRes();startRes=startRej=null}};
    rec.onresult=e=>{let interim="";for(let i=e.resultIndex;i<e.results.length;i++){const r=e.results[i];if(r.isFinal)F.forEach(h=>h({text:" "+r[0].transcript}));else interim+=r[0].transcript}P.forEach(h=>h({text:interim}))};
    rec.onerror=e=>{lastErr=e.error;if((e.error==="not-allowed"||e.error==="service-not-allowed")&&startRej){startRej({code:"not_granted",message:e.error});startRes=startRej=null}};
    rec.onend=()=>{const fatal=lastErr==="not-allowed"||lastErr==="service-not-allowed"||lastErr==="audio-capture";
      if(want&&!fatal){lastErr=null;try{rec.start();return}catch(_){}}
      P.forEach(h=>h({text:""}));set("idle",fatal?"not_granted":"stopped");if(stopRes){stopRes();stopRes=null}};}
  return{start(){return new Promise((res,rej)=>{want=true;lastErr=null;startRes=res;startRej=rej;mk();set("starting");try{rec.start()}catch(e){rej({code:"upstream_error",message:String(e)})}})},
    stop(){want=false;return new Promise(r=>{if(!rec||state==="idle")return r();stopRes=r;set("finishing");try{rec.stop()}catch(_){r()}setTimeout(()=>{if(stopRes){stopRes();stopRes=null}},2500)})},
    active(){return state!=="idle"},onPartial(h){P.push(h)},onFinal(h){F.push(h)},onState(h){ST.push(h)}};
}
function browserTts(){if(!window.speechSynthesis)return null;return{speak(t){return new Promise(r=>{speechSynthesis.cancel();const u=new SpeechSynthesisUtterance(t);u.rate=.95;u.onend=r;u.onerror=r;speechSynthesis.speak(u)})},active(){return speechSynthesis.speaking},stop(){speechSynthesis.cancel();return Promise.resolve()}}}
function hookDict(d){dict=d;micPill();if(!d)return;
  d.onPartial(e=>sink&&sink.partial&&sink.partial(e.text));
  d.onFinal(e=>sink&&sink.final&&sink.final(e.text));
  d.onState(e=>{dictState=e.state;sink&&sink.state&&sink.state(e)});}
if(INCLAUDE){use("dictation").then(hookDict);use("tts").then(t=>{tts=t;$("hearBtn").classList.toggle("hide",!t)})}
else{hookDict(browserDict());tts=browserTts();$("hearBtn").classList.toggle("hide",!tts);micChecked0()}

function micPill(){const el=$("micPill");if(dict){el.className="mic on";el.lastElementChild.textContent="Microphone listening is ready"}else if(micChecked){el.className="mic off";el.lastElementChild.textContent=INCLAUDE?"Listening isn't available here, so you'll tap errors instead (use Chrome or Edge on a computer to listen)":"This browser can't listen, so you'll tap errors instead. Use Chrome or Edge to listen."}}
function useMic(){return !!dict&&S.listen==="mic"}

/* ---------------- views ---------------- */
const VIEWS=["home","intro","read","retell","maze","done","report"];
function show(v){VIEWS.forEach(x=>$(x).classList.toggle("hide",x!==v));if(v==="home"&&typeof applyLock==="function")applyLock();window.scrollTo(0,0)}

/* ---------------- setup ---------------- */
const S={season:null,listen:"mic",form:"A"};
function setForm(f){S.form=f;document.querySelectorAll("#formSeg button").forEach(b=>b.setAttribute("aria-pressed",b.dataset.f===f));if(window.__ready)savePrefs()}
document.querySelectorAll("#formSeg button").forEach(b=>b.addEventListener("click",()=>setForm(b.dataset.f)));
function defSeason(){const m=new Date().getMonth();return m>=7&&m<=10?"boy":(m===11||m<=2)?"moy":"eoy"}
function setSeason(s){S.season=s;document.querySelectorAll("#seasonSeg button").forEach(b=>b.setAttribute("aria-pressed",b.dataset.s===s));drawGoals();if(typeof savePrefs==="function"&&window.__ready)savePrefs()}
document.querySelectorAll("#seasonSeg button").forEach(b=>b.addEventListener("click",()=>setSeason(b.dataset.s)));
function drawGoals(){
  const i=SI[S.season];const cols=["boy","moy","eoy"];
  let h="<thead><tr><th>Measure</th>"+cols.map(c=>`<th>${SN[c]}</th>`).join("")+"</tr></thead><tbody>";
  ["comp","orf","acc","ret","rq","maze"].forEach(m=>{const g=G[m];h+=`<tr><td>${g.n}</td>`+cols.map((c,k)=>`<td class="${k===i?"cur":""}">${g.at[k]}${g.pct?"%":""} / ${g.below[k]}${g.pct?"%":""}</td>`).join("")+"</tr>"});
  $("goalTable").innerHTML=h+"</tbody>";
}
let PREF={};try{PREF=JSON.parse(localStorage.getItem("rcu3.prefs")||"{}");const p=PREF;if(p.retell)$("sRetell").value=p.retell;if(p.hes!=null)$("sHes").value=p.hes;if(p.r40)$("sR40").value=p.r40;if(p.listen)$("sListen").value=p.listen;if(p.m){$("mOrf").checked=!!p.m.orf;$("mMaze").checked=!!p.m.maze;$("mWrf").checked=!!p.m.wrf}}catch(e){}
function savePrefs(){PREF={retell:+$("sRetell").value,hes:+$("sHes").value,r40:$("sR40").value,listen:$("sListen").value,season:S.season,form:S.form,m:{orf:$("mOrf").checked,maze:$("mMaze").checked,wrf:$("mWrf").checked}};try{localStorage.setItem("rcu3.prefs",JSON.stringify(PREF))}catch(e){}summ()}
function summ(){const m=[$("mOrf").checked&&"Reading + Retell",$("mMaze").checked&&"Maze",$("mWrf").checked&&"Word Reading"].filter(Boolean).join(", ");$("setSummary").textContent=`${SN[S.season]} · Form ${S.form} · ${m||"nothing picked"}`}
["sRetell","sHes","sR40","sListen","mOrf","mMaze","mWrf"].forEach(id=>$(id).addEventListener("change",savePrefs));
setSeason(defSeason());

let REC=null,TASKS=[],TI=0;
$("setupForm").addEventListener("submit",e=>{
  e.preventDefault();
  const name=$("stuName").value.trim();if(!name){$("stuName").focus();return}
  S.retell=+$("sRetell").value;S.hes=+$("sHes").value;S.r40=$("sR40").value;S.listen=$("sListen").value;
  savePrefs();
  const d=new Date();
  REC={id:"r"+Date.now(),name,season:S.season,form:S.form,date:`${d.getFullYear()}-${String(d.getMonth()+1).padStart(2,"0")}-${String(d.getDate()).padStart(2,"0")}`,retellSec:S.retell,orf:[],maze:null,wrf:null};
  TASKS=[];
  if($("mOrf").checked)[0,1,2].forEach(i=>TASKS.push({k:"orf",i}));
  if($("mMaze").checked)TASKS.push({k:"maze"});
  if($("mWrf").checked)TASKS.push({k:"wrf"});
  if(!TASKS.length)return;
  TI=0;document.querySelectorAll(".who").forEach(el=>el.textContent=name+" · "+SN[S.season]+" · Form "+S.form);teacherOK=false;
  runTask();
});
document.querySelectorAll("[data-quit]").forEach(b=>b.addEventListener("click",()=>requirePin(()=>{stopAll();if(REC&&(REC.orf.length||REC.maze||REC.wrf)){saveRec(REC);openReport(REC.id)}else{show("home");drawHist()}})));
function stopAll(){clearInterval(tick);tick=null;sink=null;if(dict&&dict.active())dict.stop().catch(()=>{});if(tts&&tts.active())tts.stop().catch(()=>{})}

function drawDots(){const h=TASKS.map((t,i)=>`<i class="${i<TI?"done":i===TI?"now":""}"></i>`).join("");["dots","dots2","dots3","dots4"].forEach(id=>$(id).innerHTML=h)}

/* ---------------- task runner ---------------- */
const ART={
orf:`<rect x="22" y="30" width="96" height="80" rx="8" fill="var(--sky)"/><path d="M70 36v68" stroke="#1f2a44" stroke-width="4"/><g stroke="var(--soft)" stroke-width="4" stroke-linecap="round"><path d="M32 52h28M32 64h28M32 76h22M80 52h28M80 64h28M80 76h22"/></g>`,
maze:`<rect x="18" y="40" width="104" height="60" rx="14" fill="var(--sky)"/><rect x="26" y="52" width="26" height="36" rx="8" fill="var(--card)"/><rect x="57" y="52" width="26" height="36" rx="8" fill="var(--brand)"/><rect x="88" y="52" width="26" height="36" rx="8" fill="var(--card)"/>`,
wrf:`<g fill="var(--sky)"><rect x="16" y="28" width="32" height="22" rx="6"/><rect x="54" y="28" width="32" height="22" rx="6"/><rect x="92" y="28" width="32" height="22" rx="6"/><rect x="16" y="60" width="32" height="22" rx="6"/><rect x="54" y="60" width="32" height="22" rx="6"/><rect x="92" y="60" width="32" height="22" rx="6"/><rect x="16" y="92" width="32" height="22" rx="6"/><rect x="54" y="92" width="32" height="22" rx="6"/></g><rect x="92" y="92" width="32" height="22" rx="6" fill="var(--brand)"/>`};
let introText="";
function runTask(){
  if(TI>=TASKS.length){finish();return}
  const t=TASKS[TI];drawDots();
  $("introArt").innerHTML=ART[t.k];
  const mic=useMic();
  if(t.k==="orf"){
    $("introTitle").textContent=t.i===0?"Let's read a story":"Story "+(t.i+1)+" of 3";
    introText=t.i===0?"Read the story out loud and do your best reading. If you get stuck on a word, you'll get help, so keep going. Read until the timer stops. Then tell all about what you read.":"Now read this story out loud. Do your best reading.";
    $("introNote").innerHTML=mic?"Teacher: the one-minute timer starts when the student reads the first words of the story (directions or talking won't start it). Words the student is stuck on for "+(S.hes||"a few")+" seconds are shown in yellow and marked as errors. You can also tap any word to mark it.":"Teacher: press <b>Start timer</b> when the student says the first word. Tap words the student misses. At the end you'll tap the last word read.";
  }else if(t.k==="maze"){
    $("introTitle").textContent="Pick the word that fits";
    introText="Read the story to yourself. When you come to a box with three words, tap the one word that makes sense. You have three minutes. Do your best!";
    $("introNote").textContent="Teacher: Maze is three minutes and the student can do it on their own. Scoring uses correct minus half of incorrect, through the last item answered.";
  }else{
    $("introTitle").textContent="Read the words";
    introText="Read each word out loud, going across the rows. If you get stuck, go on to the next word. Read until the timer stops.";
    $("introNote").textContent=mic?"Teacher: one minute. The timer starts when the first word is heard.":"Teacher: press Start timer when the student says the first word, and tap any word they miss.";
  }
  $("introSay").textContent=introText;
  show("intro");
}
$("hearBtn").addEventListener("click",()=>{if(tts)tts.speak(introText).catch(()=>{})});
$("introGo").addEventListener("click",()=>{if(tts)tts.stop().catch(()=>{});const t=TASKS[TI];if(t.k==="maze")startMaze();else startRead(t)});

/* ---------------- reading engine ---------------- */
let E=null,tick=null;const CIRC=2*Math.PI*37,BIGC=2*Math.PI*74;
$("ringFg").style.strokeDasharray=CIRC;$("mRingFg").style.strokeDasharray=CIRC;$("rRingFg").style.strokeDasharray=BIGC;
function startRead(t){
  const isW=t.k==="wrf";let words,html;
  if(isW){words=getWRF(REC.form,S.season).slice();$("pTitle").textContent="Word list";html=`<div class="wgrid">${words.map((w,i)=>`<span class="w" data-i="${i}">${esc(w)}</span>`).join("")}</div>`}
  else{const P=getORF(REC.form,S.season)[t.i];$("pTitle").textContent=P.t;let i=0;words=[];
    html=`<div class="ptext">${P.x.split(/\n\s*\n/).map(par=>"<p>"+par.trim().split(/\s+/).map(w=>{words.push(w);return`<span class="w" data-i="${i++}">${esc(w)}</span>`}).join(" ")+"</p>").join("")}</div>`}
  $("pBody").innerHTML=html;
  E={t,isW,words,wn:words.map(norm),forced:new Set(),tErr:new Set(),finals:"",partial:"",p:0,st:[],started:false,ended:false,t0:0,begin:0,lastProg:0,bracket:null,mic:useMic(),help:null,drop:0,seen:0};
  $("readBegin").classList.remove("hide");$("readBegin").disabled=false;
  $("readBegin").textContent=E.mic?"Begin":"Start timer";
  $("bracketAsk").classList.add("hide");$("tapHint").classList.remove("hide");$("readStop").classList.add("hide");
  $("tapHint").innerHTML=E.mic?"Teacher: tap any word the student misses to mark it. Tap again to undo.":(dict?"<b>Microphone is off in Settings.</b> Teacher: tap each word the student misses.":(INCLAUDE?"<b>This device can't listen</b> (phones, iPads and Safari can't). Words won't be marked by the computer. Teacher: tap each word the student misses. For listening, use Chrome or Edge on a computer.":"<b>This browser can't listen.</b> Words won't be marked by the computer. Teacher: tap each word the student misses, or open this page in Chrome or Edge."));
  $("tapHint").style.borderColor=E.mic?"":"var(--pink)";
  $("helpWord").classList.add("hide");
  setRing(60,60);
  status(E.mic?"Press Begin, then start reading out loud.":"Teacher: press Start timer when the student says the first word.","");
  show("read");fitPaper();if(document.fonts&&document.fonts.ready)document.fonts.ready.then(fitPaper);
}
function fitPaper(){
  const pp=$("pPaper");if(!pp||$("read").classList.contains("hide"))return;
  const avail=window.innerHeight-pp.getBoundingClientRect().top-window.scrollY-10;
  let lo=15,hi=E&&E.isW?30:28;
  const fits=f=>{pp.style.fontSize=f+"px";return pp.scrollHeight<=avail};
  if(fits(hi))return;for(let k=0;k<10;k++){const m=(lo+hi)/2;if(fits(m))lo=m;else hi=m}
  pp.style.fontSize=Math.max(15,lo)+"px";
}
window.addEventListener("resize",()=>{clearTimeout(window.__fz);window.__fz=setTimeout(fitPaper,120)});
function status(a,b){$("readStatus").innerHTML=`${E&&E.listening?'<span class="listen on"><i></i><i></i><i></i><i></i></span>':""}${esc(a)}${b?`<small>${esc(b)}</small>`:""}`}
function setRing(left,total){$("ringTxt").textContent=Math.ceil(left);$("ringFg").style.strokeDashoffset=CIRC*(1-left/total)}
$("pBody").addEventListener("click",e=>{
  const s=e.target.closest(".w");if(!s||!E)return;const i=+s.dataset.i;
  if(E.awaitBracket){E.bracket=i+1;E.awaitBracket=false;$("bracketAsk").classList.add("hide");endRead2();return}
  if(E.ended)return;
  if(E.tErr.has(i))E.tErr.delete(i);else E.tErr.add(i);s.classList.toggle("terr",E.tErr.has(i));
});
$("readBegin").addEventListener("click",()=>{
  if(!E)return;
  if(E.mic){
    const pr=dict.start();/* must be first, from the click */
    if(tts)tts.stop().catch(()=>{});
    pr.catch(err=>{if(E&&!E.ended){E.mic=false;E.listening=false;$("readBegin").classList.remove("hide");$("readBegin").textContent="Start timer";status("Listening didn't start ("+(err&&err.code||"error")+"). Teacher: press Start timer when the student begins, and tap missed words.","")}});
    sink={partial:txt=>{if(!E)return;E.partial=txt;upd()},final:txt=>{if(!E)return;E.finals+=" "+txt;E.partial="";upd()},state:ev=>{if(!E)return;E.listening=ev.state==="listening";if(ev.state==="listening"&&!E.begin){E.begin=Date.now();status("I'm listening. Start reading!","The timer starts when you read the first words of the story.")}}};
    $("readBegin").classList.add("hide");$("readStop").classList.remove("hide");
    status("Getting the microphone ready…","");
    tick=setInterval(loop,150);
  }else{
    $("readBegin").classList.add("hide");$("readStop").classList.remove("hide");
    E.started=true;E.t0=Date.now();status("Reading…","Tap words the student misses.");tick=setInterval(loop,150);
  }
});
$("readStop").addEventListener("click",()=>{if(E&&!E.ended)endRead()});
/* the timer starts only when the student reads the start of the passage, not on directions or chatter */
function findStart(T,wn){for(let i=0;i+1<T.length;i++){if(same(T[i],wn[0])&&same(T[i+1],wn[1]))return i;if(same(T[i],wn[1])&&same(T[i+1],wn[2]))return i}return -1}
function upd(){
  if(!E||E.ended&&E.frozen)return;
  const T=toks(E.finals+" "+E.partial);
  if(!E.started){
    const i=findStart(T,E.wn);
    if(i<0){if(T.length>E.seen){E.seen=T.length;E.begin=Date.now()}return}
    E.drop=i;E.started=true;E.t0=Date.now();E.lastProg=Date.now();status("Reading…","Keep going until the timer stops.");
  }
  const prev=E.p;const r=align(E.wn,T.slice(E.drop).join(" "),E.forced);E.p=r.p;E.st=r.st;
  if(E.p>prev){E.lastProg=Date.now();clearHelp()}
  if(E.p>=E.words.length&&!E.ended)endRead();
}
function showHelp(i){clearHelp();const el=$("pBody").querySelector(`[data-i="${i}"]`);if(el){el.classList.add("help");el.scrollIntoView({block:"nearest",behavior:"smooth"})}$("helpWord").innerHTML=`<small>The word is</small>${esc(E.words[i].replace(/[^A-Za-z0-9’']/g,""))}`;$("helpWord").classList.remove("hide");E.help=setTimeout(clearHelp,2500)}
function clearHelp(){if(E&&E.help){clearTimeout(E.help);E.help=null}$("helpWord").classList.add("hide");document.querySelectorAll(".w.help").forEach(x=>x.classList.remove("help"))}
function loop(){
  if(!E||E.ended)return;const now=Date.now();
  if(E.mic&&!E.started){
    if(E.begin&&E.listening&&!E.nudged&&now-E.begin>4000){E.nudged=true;status("I'm listening. Start reading when you're ready!","The timer starts when you read the first words of the story.")}
    return;
  }
  if(!E.started)return;
  const left=Math.max(0,60-(now-E.t0)/1000);setRing(left,60);
  if(E.mic&&S.hes&&E.listening&&E.p<E.words.length&&now-E.lastProg>S.hes*1000){E.forced.add(E.p);showHelp(E.p);E.lastProg=now;upd()}
  if(left<=0)endRead();
}
function endRead(){
  if(!E||E.ended)return;E.ended=true;clearInterval(tick);tick=null;setRing(0,60);clearHelp();
  $("readStop").classList.add("hide");
  if(E.mic){status("Stop! Nice reading.","");
    setTimeout(()=>{if(!E)return;upd();E.frozen=true;E.bracket=E.p;const stopP=dict&&dict.active()?dict.stop():Promise.resolve();sink=null;stopP.catch(()=>{}).finally(()=>endRead2())},1000);
  }else{status("Stop! Nice reading.","Teacher: tap the last word read.");E.awaitBracket=true;$("bracketAsk").classList.remove("hide");$("tapHint").classList.add("hide");$("bracketAsk").scrollIntoView({block:"nearest"})}
}
function endRead2(){
  const r={st:E.st.length?E.st:new Array(E.words.length).fill(0),tErr:[...E.tErr],tOk:[],bracket:E.bracket||0,heard:E.finals.trim()};
  if(!E.mic)r.st=new Array(E.words.length).fill(0);
  const sc=readScore(r);
  if(E.isW){REC.wrf=r;saveRec(REC);TI++;E=null;runTask();return}
  const t=E.t;r.pi=t.i;REC.orf[t.i]=r;
  const P=getORF(REC.form,S.season)[t.i];
  const giveRetell=sc.wc>=40||(sc.wc>=10&&S.r40==="give");
  if(!giveRetell)r.retell={given:false};
  saveRec(REC);
  const readWords=E.words.slice(0,Math.max(r.bracket,1));E=null;
  if(t.i===0&&sc.wc<10){TASKS=TASKS.filter(x=>x.k!=="orf"||x.i===0);}
  if(giveRetell)startRetell(r,P,readWords);else{TI++;runTask()}
}

/* ---------------- retell ---------------- */
let RT=null;
function startRetell(r,P,readWords){
  RT={r,content:contentStems([...readWords,...P.t.split(/\s+/)]),text:"",partial:"",left:S.retell,running:false,mic:useMic()};
  $("rRingTxt").textContent=S.retell;$("rRingFg").style.strokeDashoffset=0;$("heard").textContent=RT.mic?"":"Teacher: press Start, listen to the retell, and count related words. You can type the count on the results page.";
  $("retellGo").classList.remove("hide");$("retellGo").disabled=false;$("retellDone").classList.add("hide");$("retellGo").textContent="Start talking";
  show("retell");
}
$("retellGo").addEventListener("click",()=>{
  if(!RT||RT.running)return;
  if(RT.mic){
    dict.start().catch(err=>{if(RT){RT.mic=false;$("heard").textContent="Listening didn't start. Teacher: count the related words and type the count on the results page."}});
    sink={partial:t=>{if(RT){RT.partial=t;heard()}},final:t=>{if(RT){RT.text+=" "+t;RT.partial="";heard()}},state:()=>{}};
  }
  RT.running=true;RT.t0=Date.now();$("retellGo").classList.add("hide");$("retellDone").classList.remove("hide");
  tick=setInterval(()=>{const left=Math.max(0,S.retell-(Date.now()-RT.t0)/1000);$("rRingTxt").textContent=Math.ceil(left);$("rRingFg").style.strokeDashoffset=BIGC*(1-left/S.retell);if(left<=0)endRetell()},150);
});
function heard(){const n=toks(RT.text+" "+RT.partial).length;$("heard").textContent=n?"🎤 I'm listening…":""}
$("retellDone").addEventListener("click",()=>endRetell());
function endRetell(){
  if(!RT||!RT.running)return;RT.running=false;clearInterval(tick);tick=null;$("retellDone").disabled=true;
  const fin=()=>{sink=null;const text=RT.text.trim();const parts=retellParts(text,RT.content);
    RT.r.retell={given:true,text,parts,off:[],override:RT.mic?null:"",quality:null,content:RT.content,mic:RT.mic};
    saveRec(REC);RT=null;$("retellDone").disabled=false;TI++;runTask()};
  if(RT.mic&&dict&&dict.active())dict.stop().catch(()=>{}).finally(fin);else fin();
}

/* ---------------- maze ---------------- */
let MZ=null;
function startMaze(){
  const m=buildMaze(S.season);MZ={m,ans:new Array(m.items.length).fill(null),left:180};
  $("mTitle").textContent=m.title;
  $("mBody").innerHTML=m.parts.map(p=>p.text!=null?esc(p.text):`${esc(p.pre)}<span class="mz" data-it="${p.item}">${m.items[p.item].opts.map(o=>`<button type="button" aria-pressed="false" data-o="${esc(o)}">${esc(o)}</button>`).join("")}</span>${esc(p.post)}`).join(" ");
  show("maze");MZ.t0=Date.now();
  tick=setInterval(()=>{const left=Math.max(0,180-(Date.now()-MZ.t0)/1000);const s=Math.ceil(left);$("mRingTxt").textContent=Math.floor(s/60)+":"+String(s%60).padStart(2,"0");$("mRingFg").style.strokeDashoffset=CIRC*(1-left/180);if(left<=0)endMaze()},250);
}
$("mBody").addEventListener("click",e=>{const b=e.target.closest(".mz button");if(!b||!MZ)return;const box=b.parentElement,it=+box.dataset.it;MZ.ans[it]=b.dataset.o;box.querySelectorAll("button").forEach(x=>x.setAttribute("aria-pressed",x===b))});
$("mazeDone").addEventListener("click",()=>endMaze());
function endMaze(){if(!MZ)return;clearInterval(tick);tick=null;REC.maze={ans:MZ.ans,key:MZ.m.items.map(i=>i.ans),opts:MZ.m.items.map(i=>i.opts)};MZ=null;saveRec(REC);TI++;runTask()}

function finish(){saveRec(REC);show("done")}
$("toReport").addEventListener("click",()=>requirePin(()=>openReport(REC.id)));

/* ---------------- scoring summary ---------------- */
function summary(r){
  const s=r.season,o={};
  const ps=r.orf.filter(Boolean).map(readScore);
  if(ps.length){o.wc=median(ps.map(p=>p.wc));o.err=median(ps.map(p=>p.err));o.acc=o.wc+o.err>0?Math.round(100*o.wc/(o.wc+o.err)):null;
    const rts=r.orf.filter(Boolean).map(p=>p.retell).filter(x=>x&&x.given);
    o.ret=rts.length?median(rts.map(retellScore)):null;
    const exs=r.orf.filter(Boolean).map(p=>p.expr).filter(x=>x!=null);o.expr=exs.length?median(exs):null;
    const qs=rts.map(x=>x.quality).filter(x=>x!=null&&x!=="").map(Number);o.rq=qs.length?median(qs):null;}
  const mz=mazeScore(r.maze);if(mz)o.maze=mz.adj,o.mz=mz;
  if(r.wrf)o.wrf=readScore(r.wrf);
  if(o.wc!=null&&o.maze!=null){
    let ret=o.ret;if(ret==null&&o.wc<40)ret=0;
    if(ret!=null&&o.acc!=null){const av=o.acc<=85?0:Math.min(120,(o.acc-85)*8);o.comp=o.wc+ret*2+o.maze*4+av;o.av=av}
  }
  return o;
}

/* ---------------- report ---------------- */
let RR=null,modes={};
function openReport(id){RR=loadAll().find(x=>x.id===id)||REC;if(!RR){show("home");return}modes={};drawReport();show("report")}
function chip(m,v,s){const l=level(m,v,s);if(!l)return`<span class="chip na">${m==="rq"?"Choose a rating below":"Not given"}</span>`;if(m==="rq"&&l!=="well")return`<span class="chip ${l==="above"?"at":l}">${l==="below"?"Below Benchmark":"At or Above Benchmark"}</span>`;return`<span class="chip ${l}">${LV[l]}</span>`}
function drawReport(){
  const r=RR,s=r.season,i=SI[s],o=summary(r);
  $("rName").textContent=r.name;$("rMeta").textContent=`${SN[s]} (${SL[s].toLowerCase()}) · Form ${r.form||"A"} · ${r.date} · 3rd grade`;
  $("rWarn").innerHTML=`Check the marks below before you use these scores: speech listening can miss or mishear words. Tap a word to switch it between right and wrong. Retell was timed at ${r.retellSec||30} seconds; the Acadience retell allows up to one minute, so retell scores here may run lower than the goal expects.`;
  const card=(m,v,label,extra)=>`<div class="sc"><span class="lbl">${label||G[m].n}</span><span class="val">${v==null?"—":v+(G[m].pct?"%":"")}</span>${chip(m,v,s)}<span class="goal">Goal ${G[m].at[i]}${G[m].pct?"%":""} · cut point ${G[m].below[i]}${G[m].pct?"%":""}${extra||""}</span></div>`;
  let h=`<div class="sc hero"><div><span class="lbl">Reading Composite</span><div class="val">${o.comp==null?"—":o.comp}</div></div><div>${o.comp==null?`<span class="chip na">Not ready</span><p class="small muted" style="margin:6px 0 0">${o.maze==null?"The composite needs Oral Reading Fluency and Maze.":o.wc==null?"The composite needs Oral Reading Fluency.":"Add a retell count or quality to finish the composite."}</p>`:chip("comp",o.comp,s)+`<p class="small muted" style="margin:6px 0 0">Words correct ${o.wc} + retell ${o.ret??0} × 2 + Maze ${o.maze} × 4 + accuracy value ${o.av}. Goal ${G.comp.at[i]}, cut point ${G.comp.below[i]}.</p>`}</div></div>`;
  h+=card("orf",o.wc)+card("acc",o.acc)+card("ret",o.ret)+card("rq",o.rq)+card("maze",o.maze,null,o.mz?` · ${o.mz.c} right, ${o.mz.inc} wrong`:"");
  h+=`<div class="sc"><span class="lbl">Expression</span><span class="val">${o.expr??"—"}</span><span class="chip na">${o.expr==null?"Rate below":"Teacher, 1–4"}</span><span class="goal">Not part of the composite</span></div>`;
  if(o.wrf)h+=`<div class="sc"><span class="lbl">Word Reading Fluency</span><span class="val">${o.wrf.wc}</span><span class="chip na">No Acadience goal</span><span class="goal">${o.wrf.err} errors · use it to watch growth</span></div>`;
  $("rScores").innerHTML=h;
  /* detail */
  let d="";
  r.orf.forEach((p,k)=>{if(!p)return;const P=getORF(r.form,s)[k],sc=readScore(p);d+=passageBlock("p"+k,`Passage ${k+1}: ${P.t}`,P.x,p,sc,false);
    if(p.retell)d+=retellBlock(k,p.retell)});
  if(r.wrf){const sc=readScore(r.wrf);d+=passageBlock("w","Word Reading Fluency",getWRF(r.form,s).join(" "),r.wrf,sc,true)}
  if(r.maze)d+=mazeBlock(r.maze);
  $("rDetail").innerHTML=d;
}
function passageBlock(key,title,text,p,sc,isW){
  const mode=modes[key]||"mark";let i=0;
  const span=w=>{const k=i++;const cls=k<p.bracket?(isErr(p,k)?"err":"ok"):"after";return`<span class="w ${cls}${k===p.bracket-1?" brk":""}" data-k="${key}" data-i="${k}">${esc(w)}</span>`};
  const body=isW?`<div class="wgrid" style="font-size:19px">${text.split(" ").map(span).join("")}</div>`:`<div class="ptext rv">${text.split(/\n\s*\n/).map(par=>"<p>"+par.trim().split(/\s+/).map(span).join(" ")+"</p>").join("")}</div>`;
  return`<div class="psec"><div class="paper"><h3>${esc(title)}</h3>
  <div class="pstats"><span>Words correct <b>${sc.wc}</b></span><span>Errors <b>${sc.err}</b></span><span>Words read <b>${sc.total}</b></span><span>Accuracy <b>${sc.wc+sc.err?Math.round(100*sc.wc/(sc.wc+sc.err))+"%":"—"}</b></span></div>
  ${isW?"":`<div class="rrow" style="margin:0 0 6px"><label>Expression (teacher rates) <select data-ex="${key}"><option value="">Choose…</option>${[[1,"word by word"],[2,"choppy, some phrases"],[3,"mostly smooth phrases"],[4,"smooth with expression"]].map(([v,t])=>`<option value="${v}"${+p.expr===v?" selected":""}>${v} · ${t}</option>`).join("")}</select></label></div>`}
  <div class="modes" role="group"><button type="button" class="${mode==="mark"?"":"alt"}" data-mode="mark" data-k="${key}">Tap to mark right or wrong</button><button type="button" class="${mode==="br"?"":"alt"}" data-mode="br" data-k="${key}">Tap to move the end bracket</button></div>
  <div class="legend"><span class="l1">Read correctly</span><span class="l2">Error</span><span>] last word in one minute</span></div>
  ${body}</div></div>`;
}
function retellBlock(k,rt){
  if(!rt.given)return`<div class="psec"><div class="card"><h3>Retell ${k+1}</h3><p class="muted">Not given (fewer than ${RR.orf[k]&&readScore(RR.orf[k]).wc<10?"10":"40"} words correct).</p></div></div>`;
  const sc=retellScore(rt),sq=suggestQ(rt,rt.content||[]);
  const toks=rt.parts.length?rt.parts.map((o,i)=>`<span class="rt ${retellOnFlag(rt,i)?"on":"off"}" data-r="${k}" data-i="${i}">${esc(o.w)}</span>`).join(" "):`<span class="muted">${rt.mic===false?"Scored by the teacher. Type the count below.":"No words were heard."}</span>`;
  return`<div class="psec"><div class="card"><h3>Retell ${k+1}: <span style="color:var(--brand)">${sc??"—"} words</span></h3>
  <p class="small muted">Green words count. Words in sentences that don't connect to the passage, and repeated phrases, are left out. Tap a word to switch it.</p>
  <div class="rtokens">${toks}</div>
  <div class="rrow"><label>Quality of response <select data-q="${k}"><option value="">Choose…</option>${[1,2,3,4].map(v=>`<option value="${v}"${+rt.quality===v?" selected":""}>${v}${v===1?" · 2 or fewer details":v===2?" · 3 or more details":v===3?" · 3+ details in order":" · in order with the main idea"}</option>`).join("")}</select></label>
  <span class="small muted">Suggested: ${sq}</span>
  <label>Count by hand <input type="number" min="0" inputmode="numeric" data-ov="${k}" value="${rt.override??""}" placeholder="auto"></label></div></div></div>`;
}
function mazeBlock(mz){
  const b=buildMaze(RR.season);const sc=mazeScore(mz);if(mz.opts.length!==b.items.length)return`<div class="psec"><div class="card"><h3>Maze</h3><p>Correct ${sc.c} · Incorrect or skipped ${sc.inc} · Adjusted score ${sc.adj}</p></div></div>`;
  const body=b.parts.map(p=>p.text!=null?esc(p.text):`${esc(p.pre)}<span class="mz rv">${mz.opts[p.item].map(o=>`<button type="button" tabindex="-1" aria-pressed="${mz.ans[p.item]===o}" class="${o===mz.key[p.item]?"ok":mz.ans[p.item]===o?"no":""}">${esc(o)}</button>`).join("")}</span>${esc(p.post)}`).join(" ");
  return`<div class="psec"><div class="paper"><h3>Maze: ${esc(b.title)}</h3><div class="pstats"><span>Correct <b>${sc.c}</b></span><span>Incorrect or skipped <b>${sc.inc}</b></span><span>Adjusted score <b>${sc.adj}</b></span></div><p class="small muted">Green outline is the right answer; red outline is a wrong choice. Items after the last one answered are not counted.</p><div class="mazeText" style="font-size:18px">${body}</div></div></div>`;
}
function getP(key){return key==="w"?RR.wrf:RR.orf[+key.slice(1)]}
$("rDetail").addEventListener("click",e=>{
  const m=e.target.closest("[data-mode]");if(m){modes[m.dataset.k]=m.dataset.mode;drawReport();return}
  const w=e.target.closest(".w[data-k]");
  if(w){const p=getP(w.dataset.k),i=+w.dataset.i;
    if((modes[w.dataset.k]||"mark")==="br"){p.bracket=i+1}
    else{const was=isErr(p,i);p.tErr=p.tErr.filter(x=>x!==i);p.tOk=p.tOk.filter(x=>x!==i);const auto=(p.st[i]||0)>=2;if(was&&auto)p.tOk.push(i);else if(!was&&!auto)p.tErr.push(i);if(i>=p.bracket)p.bracket=i+1}
    saveRec(RR);const y=window.scrollY;drawReport();window.scrollTo(0,y);return}
  const t=e.target.closest(".rt");
  if(t){const rt=RR.orf[+t.dataset.r].retell,i=+t.dataset.i;rt.off=rt.off.includes(i)?rt.off.filter(x=>x!==i):[...rt.off,i];saveRec(RR);const y=window.scrollY;drawReport();window.scrollTo(0,y)}
});
$("rDetail").addEventListener("change",e=>{
  const q=e.target.closest("[data-q]");if(q){RR.orf[+q.dataset.q].retell.quality=q.value===""?null:+q.value}
  const ex=e.target.closest("[data-ex]");if(ex){getP(ex.dataset.ex).expr=ex.value===""?null:+ex.value}
  const ov=e.target.closest("[data-ov]");if(ov){RR.orf[+ov.dataset.ov].retell.override=ov.value===""?null:Math.max(0,+ov.value)}
  saveRec(RR);const y=window.scrollY;drawReport();window.scrollTo(0,y);
});
$("rHome").addEventListener("click",()=>{show("home");drawHist();$("stuName").value=""});
let delArm=false;
$("rDel").addEventListener("click",()=>{if(!delArm){delArm=true;$("rDel").textContent="Tap again to delete";setTimeout(()=>{delArm=false;$("rDel").textContent="Delete"},3000);return}saveAll(loadAll().filter(x=>x.id!==RR.id));delArm=false;$("rDel").textContent="Delete";show("home");drawHist()});
const HEAD=["Name","Season","Form","Date","Composite","Composite status","ORF words correct","ORF status","Errors","Accuracy %","Accuracy status","Retell","Retell status","Retell quality","Expression","Maze adjusted","Maze status","WRF words correct"];
function rowOf(r){const o=summary(r),s=r.season,L=(m,v)=>{const l=level(m,v,s);return l?LV[l]:""};return[r.name,SN[s],r.form||"A",r.date,o.comp??"",L("comp",o.comp),o.wc??"",L("orf",o.wc),o.err??"",o.acc??"",L("acc",o.acc),o.ret??"",L("ret",o.ret),o.rq??"",o.expr??"",o.maze??"",L("maze",o.maze),o.wrf?o.wrf.wc:""]}
const tsv=rows=>rows.map(r=>r.map(c=>String(c).replace(/\t|\n/g," ")).join("\t")).join("\n");
function copyText(txt,msgEl){navigator.clipboard.writeText(txt).then(()=>{msgEl.textContent="Copied. Paste into a spreadsheet."}).catch(()=>{msgEl.innerHTML="Copy was blocked. Select this text and copy it:<br><textarea style='width:100%;height:120px'>"+esc(txt)+"</textarea>"})}
$("rCopy").addEventListener("click",()=>copyText(tsv([HEAD,rowOf(RR)]),$("rCopyMsg")));
$("copyAll").addEventListener("click",()=>{const a=loadAll();if(!a.length){$("copyMsg").textContent="Nothing saved yet.";return}copyText(tsv([HEAD,...a.map(rowOf)]),$("copyMsg"))});

const csv=rows=>rows.map(r=>r.map(c=>{c=String(c);return/[",\n]/.test(c)?'"'+c.replace(/"/g,'""')+'"':c}).join(",")).join("\n");
function dl(name,txt){const a=document.createElement("a");a.href=URL.createObjectURL(new Blob([txt],{type:"text/csv"}));a.download=name;document.body.appendChild(a);a.click();setTimeout(()=>{URL.revokeObjectURL(a.href);a.remove()},500)}
if(!INCLAUDE){$("dlAll").classList.remove("hide");$("rDl").classList.remove("hide")}
$("dlAll").addEventListener("click",()=>{const a=loadAll();if(!a.length){$("copyMsg").textContent="Nothing saved yet.";return}dl("reading-check-up-results.csv",csv([HEAD,...a.map(rowOf)]))});
$("rDl").addEventListener("click",()=>dl((RR.name+"-"+SN[RR.season]+"-"+RR.date).replace(/[^A-Za-z0-9 ._-]/g,"")+".csv",csv([HEAD,rowOf(RR)])));
function drawHist(){
  const a=loadAll();
  $("histList").innerHTML=a.length?a.map(r=>{const o=summary(r);const l=o.comp!=null?level("comp",o.comp,r.season):o.wc!=null?level("orf",o.wc,r.season):null;
    return`<button type="button" class="card hitem alt" data-id="${esc(r.id)}" style="text-align:left"><span><b>${esc(r.name)}</b><br><span class="small muted">${SN[r.season]} · Form ${esc(r.form||"A")} · ${esc(r.date)} · ORF ${o.wc??"—"} · Composite ${o.comp??"—"}</span></span>${l?`<span class="chip ${l}">${LV[l]}</span>`:""}</button>`}).join(""):`<p class="muted">No results yet. Start a check-up above.</p>`;
}
$("histList").addEventListener("click",e=>{const b=e.target.closest("[data-id]");if(b)openReport(b.dataset.id)});
drawHist();
/* ---------- teacher PIN (a classroom lock kept in this browser) ---------- */
var teacherOK=false;let pinCb=null,pinMode="unlock",forgotArm=false;
const PINKEY="rcu3.pin";const pinHash=v=>String(hash("tte-rcu|"+v+"|pin"));
const PINH="325868483";function getPin(){return PINH}
function requirePin(cb,canCancel=true){
  if(teacherOK){cb&&cb();return}
  pinCb=cb;pinMode=getPin()?"unlock":"create";forgotArm=false;
  $("pinTitle").textContent=pinMode==="create"?"Create a teacher PIN":"Enter the teacher PIN";
  $("pinSub").textContent=pinMode==="create"?"4 to 8 numbers. Students will need it to quit a test or see results.":"Students: please ask your teacher.";
  $("pin2").classList.toggle("hide",pinMode!=="create");$("pinOk").textContent=pinMode==="create"?"Save PIN":"Unlock";
  $("pinCancel").classList.toggle("hide",!canCancel);$("pinForgot").classList.add("hide");
  $("pin1").placeholder=pinMode==="create"?"New PIN":"PIN";$("pin1").value="";$("pin2").value="";$("pinErr").textContent="";
  $("pinGate").classList.remove("hide");setTimeout(()=>$("pin1").focus(),50);
}
function pinFail(msg){$("pinErr").textContent=msg;const c=$("pinForm");c.classList.remove("shake");void c.offsetWidth;c.classList.add("shake");$("pin1").value="";$("pin1").focus()}
$("pinForm").addEventListener("submit",e=>{
  e.preventDefault();const a=$("pin1").value.trim(),b=$("pin2").value.trim();
  if(pinMode==="create"){if(!/^[0-9]{4,8}$/.test(a))return pinFail("Use 4 to 8 numbers.");if(a!==b)return pinFail("The two PINs don't match.");try{localStorage.setItem(PINKEY,pinHash(a))}catch(x){}}
  else if(pinHash(a)!==getPin())return pinFail("That PIN isn't right.");
  teacherOK=true;applyLock();$("pinGate").classList.add("hide");const cb=pinCb;pinCb=null;cb&&cb();
});
$("pinCancel").addEventListener("click",()=>{pinCb=null;$("pinGate").classList.add("hide")});
$("pinForgot").addEventListener("click",()=>{

});
function applyLock(){document.querySelectorAll(".tonly").forEach(e=>e.classList.toggle("hide",!teacherOK));$("teachBtn").textContent=teacherOK?"🔓 Lock":"🔒 Teacher"}
$("lockBtn").addEventListener("click",()=>{teacherOK=false;applyLock();window.scrollTo(0,0)});
$("teachBtn").addEventListener("click",()=>{if(teacherOK){teacherOK=false;applyLock()}else requirePin(()=>{})});
if(PREF.season)setSeason(PREF.season);if(PREF.form)setForm(PREF.form);
window.__ready=true;summ();applyLock();
/* ---------- paper copies ---------- */
const canPrint=!INCLAUDE;
if(canPrint)$("rPrint").classList.remove("hide");
function lines(text,per=11){const out=[];text.split(/\n\s*\n/).forEach(par=>{const w=par.trim().split(/\s+/);for(let i=0;i<w.length;i+=per){let seg=w.slice(i,i+per);if(w.length-(i+per)>0&&w.length-(i+per)<4){seg=w.slice(i);i=w.length}out.push(seg)}});return out}
function head(tag,title,sub){return`<div class="ph"><div><span class="tag">${esc(tag)}</span><h1>${esc(title)}</h1></div><div style="font-size:9pt;text-align:right">${esc(sub)}</div></div>`}
function buildPrint(kind){
  const s=S.season,f=S.form,sub=`3rd grade · ${SN[s]} · Form ${f} · Taylor Tackles Everything`;let h="";
  if(kind==="student")getORF(f,s).forEach((P,i)=>{h+=`<section class="pg">${head("Passage "+(i+1),P.t,sub)}<div class="stu">${P.x.split(/\n\s*\n/).map(par=>"<p>"+esc(par.trim())+"</p>").join("")}</div></section>`});
  if(kind==="teacher")getORF(f,s).forEach((P,i)=>{let c=0;const L=lines(P.x);
    h+=`<section class="pg">${head("Teacher scoring · Passage "+(i+1),P.t,sub)}<div class="nm"><span>Student</span><span>Date</span></div>
    <table class="tl">${L.map(seg=>{c+=seg.length;return`<tr><td>${esc(seg.join(" "))}</td><td class="n">${c}</td></tr>`}).join("")}</table>
    <div class="boxes"><div>Total words read</div><div>Errors</div><div>Words correct</div><div>Accuracy %</div></div>
    <div class="note"><b>Directions:</b> Start timing on the first word. Slash each error (skipped, misread, or stuck for 3 seconds: say the word). At one minute, put a bracket after the last word.</div>
    <div class="note"><b>Retell</b> (${S.retell||30} seconds): count words related to the passage. &nbsp; Quality: 1 &nbsp; 2 &nbsp; 3 &nbsp; 4 &nbsp; (circle)</div>
    <div class="tally">${Array.from({length:60},(_,k)=>`<span>${k+1}</span>`).join("")}</div></section>`});
  if(kind==="wrf"){const W=getWRF(f,s);
    h+=`<section class="pg">${head("Word list","Read the Words",sub)}<div class="wl">${W.map(w=>`<span>${esc(w)}</span>`).join("")}</div></section>`;
    h+=`<section class="pg">${head("Teacher scoring","Word List",sub)}<div class="nm"><span>Student</span><span>Date</span></div><div class="wl t" style="grid-template-columns:repeat(6,1fr)">${W.map((w,i)=>`<span>${esc(w)}</span>${i%5===4?`<span class="rc">${i+1}</span>`:""}`).join("")}</div><div class="boxes"><div>Words read</div><div>Errors</div><div>Words correct</div><div>Notes</div></div><div class="note">One minute. Slash each error. Bracket the last word read. The shaded column is the running count.</div></section>`}
  if(kind==="maze"){const m=buildMaze(s);const mk=key=>m.parts.map(p=>p.text!=null?esc(p.text):`${esc(p.pre)}<span class="mzc">${m.items[p.item].opts.map(o=>key&&o===m.items[p.item].ans?`<b>${esc(o)}</b>`:esc(o)).join(" / ")}</span>${esc(p.post)}`).join(" ");
    h+=`<section class="pg">${head("Maze · 3 minutes",m.title,`3rd grade · ${SN[s]} · Taylor Tackles Everything`)}<div class="nm"><span>Name</span><span>Date</span></div><div class="note" style="margin:0 0 6px">Read the story. Circle the word in each box that makes sense.</div><div class="mzp">${mk(false)}</div></section>`;
    h+=`<section class="pg">${head("Answer key",m.title,`${m.items.length} items · score = correct − (incorrect ÷ 2), counted through the last item tried`)}<div class="mzp">${mk(true)}</div></section>`}
  return h;
}
document.querySelectorAll("[data-print]").forEach(b=>b.addEventListener("click",()=>{
  $("printView").innerHTML=buildPrint(b.dataset.print);
  if(!canPrint){$("printMsg").textContent="Printing is blocked inside Claude. Open your standalone copy (the Netlify link or index.html) and print from there.";return}
  document.body.classList.add("pp");setTimeout(()=>{window.print();},50);
}));
$("rPrint").addEventListener("click",()=>{document.body.classList.add("pr");setTimeout(()=>window.print(),50)});
window.addEventListener("afterprint",()=>document.body.classList.remove("pp","pr"));
window.__rcu={buildPrint,align,norm,retellParts,buildMaze,mazeScore,summary,ORF,ORF_B,MAZE};
}
