// The puzzle itself. The diagrams come from engine.js.
{
// ---------- state & interaction ----------
let goal,curM=[],undo=[],log=[],hists=[],logs=[],pi=0,won=false,anim=null,drag=null,hover=null,preview=null,reg=null,regKey='';
let solved=new Set();try{solved=new Set(JSON.parse(localStorage.getItem('zigzag-solved-v3')||'[]'))}catch(e){}
const cv=document.getElementById('cv');let K=1;
function setState(S2){S=S2;cur=layout(S);curM=moves(S);curM.forEach(m=>{if(!m.blocked)m.L2=layout(m.S2)});renderMoves()}
function toW(e){const b=cv.getBoundingClientRect();return{x:(e.clientX-b.left)/b.width*W,y:(e.clientY-b.top)/b.height*W}}
function pickH(p,touch){let best=null,bd2=1e9;const ctx=cv.getContext('2d');for(const u in cur.nodes){const b=cur.nodes[u],hw=beadW(ctx,GN(b.g).n)/2+6,dx=Math.abs(b.x-p.x),dy=Math.abs(b.y-p.y);if(dx<hw&&dy<BR+8){const d=dx+dy;if(d<bd2){bd2=d;best={t:'n',u}}}}if(best)return best;
  bd2=touch?28:18;for(const k in cur.ropes)cur.ropes[k].forEach((q,i)=>{const d=Math.hypot(q.x-p.x,q.y-p.y);if(d<bd2){bd2=d;best={t:'r',k,i}}});return best}
function posOf(L,h){return h.t==='n'?L.nodes[h.u]:(L.ropes[h.k]||[])[h.i]}
function anyPos(L,u){return L.nodes[u]||L.bends.find(b=>b.u==u)}
function candFor(h){const a=posOf(cur,h);if(!a)return[];return curM.filter(m=>!m.blocked).map(m=>{const b=posOf(m.L2,h);let d=b?{x:b.x-a.x,y:b.y-a.y}:null;
  if(h.t==='n'&&(!d||Math.hypot(d.x,d.y)<8)&&m.cons&&m.cons.includes(+h.u)&&m.kind==='rule'){const ps=m.cons.map(u=>anyPos(cur,u)).filter(Boolean);let cx=0,cy=0;ps.forEach(q=>{cx+=q.x;cy+=q.y});cx/=ps.length;cy/=ps.length;d={x:cx-a.x,y:cy-a.y};if(Math.hypot(d.x,d.y)<10)d={x:0,y:-36}}
  return d?{m,d}:null}).filter(c=>c&&Math.hypot(c.d.x,c.d.y)>8)}
// A new pull finishes the move in progress at once, so no click is lost to an animation.
function settle(){if(!anim)return;const a=anim;anim=null;if(a.to===1)commit(a.m)}
cv.addEventListener('pointerdown',e=>{const had=anim;settle();if(had&&won||!document.getElementById('win').hidden)return;const p=toW(e),h=pickH(p,e.pointerType==='touch');if(!h)return;e.preventDefault();try{cv.setPointerCapture(e.pointerId)}catch(_){}drag={h,p0:p,c:candFor(h),t:0,m:null,v:{x:0,y:0}};cv.classList.add('drag')});
// A finger on a string or bead drags it. Anywhere else on the board scrolls the page.
cv.addEventListener('touchstart',e=>{if(e.touches.length===1&&document.getElementById('win').hidden&&pickH(toW(e.touches[0]),true))e.preventDefault()},{passive:false});
cv.addEventListener('pointermove',e=>{const p=toW(e);if(!drag){hover=anim?null:pickH(p,e.pointerType==='touch');cv.style.cursor=hover?'grab':'default';return}
  const v={x:p.x-drag.p0.x,y:p.y-drag.p0.y};drag.v=v;let best=null,bt=0;for(const c of drag.c){const dd=c.d.x*c.d.x+c.d.y*c.d.y,dot=v.x*c.d.x+v.y*c.d.y,cos=dot/Math.sqrt(dd)/(Math.hypot(v.x,v.y)||1);if(cos>0.5){const t=dot/dd;if(t>bt){bt=t;best=c}}}
  drag.m=best?best.m:null;drag.t=best?Math.min(1,bt):0});
function release(e){if(!drag)return;const d=drag;drag=null;cv.classList.remove('drag');const moved=Math.hypot(d.v.x,d.v.y);
  if(d.m&&d.t>=0.4)apply(d.m,d.t);
  else if(moved<5){if(d.c.length===1)apply(d.c[0].m,0);else if(d.c.length>1)say('More than one rule moves this. Pull it in the direction you want, or pick a rule from the list.');else say(nothingMsg())}
  else if(d.m)anim={m:d.m,t0:performance.now(),from:d.t,to:0};
  else if(moved>25)say(nothingMsg())}
function nothingMsg(){const b=curM.find(m=>m.blocked);return b?`No rule moves it that way. Note: ${b.eq.replace(/<[^>]+>/g,'')}.`:'No rule moves it that way. '+(matchMedia('(hover:none)').matches?'The rules that apply are listed below the board.':'Hover a rule in the list to see what it does.')}
cv.addEventListener('pointerup',release);cv.addEventListener('pointercancel',release);cv.addEventListener('pointerleave',()=>{hover=null});
function apply(m,from){anim={m,t0:performance.now(),from:from||0,to:1}}
function commit(m){undo.push({S,log:log.slice(),h:hists[pi].slice()});hists[pi].push(m);log.push(`<b>${m.rule}</b> <span class="m">${m.eq}</span>`);logs[pi]=log;setState(m.S2);renderLog();
  if(key(S)===key(goal)&&!won){if(pi<lv.P.length-1){won=true;say(`Part ${pi+1} proved. On to part ${pi+2}.`);later(()=>startPart(pi+1),900)}else{won=true;later(showWin,250)}}}
// Skip a delayed step if the player has undone the move or changed level meanwhile.
function later(f,ms){const s=S;setTimeout(()=>{if(won&&S===s)f()},ms)}
let tt=0;function say(m){const T=document.getElementById('toast');T.textContent=m;T.classList.add('on');clearTimeout(tt);tt=setTimeout(()=>T.classList.remove('on'),2800)}
const ease=t=>t<.5?2*t*t:1-2*(1-t)*(1-t);
function frame(now){
  try{
    let G=cur,m=null,t=0,hi=null,hb=null;
    if(anim){const am=anim.m,dur=matchMedia('(prefers-reduced-motion: reduce)').matches?1:am.kind==='swap'?(am.rule==='Eckmann–Hilton'?620:450):am.r&&am.r.anim&&am.r.anim.snap?1500:900,k=Math.min(1,(now-anim.t0)/dur);t=anim.from+(anim.to-anim.from)*(am.band?k:ease(k));m=anim.m;if(k>=1){const a=anim;anim=null;if(a.to===1){commit(a.m);G=cur;m=null}}}
    else if(drag&&drag.m){m=drag.m;t=drag.t}
    else if(preview){m=preview;t=0.35}
    if(m)G=m.band?scene(m,t):swapScene(m,t);
    const rk=m?'x'+t.toFixed(3)+m.rule+m.i+key(m.S2):'c'+key(S)+pi;if(rk!==regKey||!reg){reg=m?regions(G,m,t):regions(G);regKey=rk}
    const h=drag?drag.h:hover;if(h){if(h.t==='r')hi=new Set([h.k]);else hb=h.u}
    const ctx=cv.getContext('2d');ctx.setTransform(1,0,0,1,0,0);ctx.clearRect(0,0,cv.width,cv.height);ctx.setTransform(K,0,0,K,0,0);
    drawG(ctx,G,reg,{hi,hb});
    if(h&&!anim&&!(drag&&drag.m)){const a=posOf(cur,h);if(a)(drag?drag.c:candFor(h)).forEach(c=>arrow(ctx,a,c.d,c.m.rule))}
  }catch(err){console.error(err);anim=null;drag=null}
  requestAnimationFrame(frame);
}
function arrow(ctx,a,d,txt){const l=Math.hypot(d.x,d.y),ux=d.x/l,uy=d.y/l,L=Math.min(l,70),bx=a.x+ux*L,by=a.y+uy*L;ctx.save();ctx.strokeStyle=ctx.fillStyle=ACC;ctx.lineWidth=1.6;ctx.setLineDash([5,4]);ctx.beginPath();ctx.moveTo(a.x+ux*16,a.y+uy*16);ctx.lineTo(bx,by);ctx.stroke();ctx.setLineDash([]);ctx.beginPath();ctx.moveTo(bx+ux*8,by+uy*8);ctx.lineTo(bx-uy*6,by+ux*6);ctx.lineTo(bx+uy*6,by-ux*6);ctx.fill();ctx.restore();ctx.font=`${14*FS}px Helvetica,Arial,sans-serif`;ctx.textAlign=ux<-0.3?'right':ux>0.3?'left':'center';ctx.textBaseline=uy<-0.3?'bottom':uy>0.3?'top':'middle';ctx.lineWidth=4;ctx.strokeStyle='rgba(255,255,255,.95)';const tx=bx+ux*14,ty=by+uy*14;ctx.strokeText(txt,tx,ty);ctx.fillStyle=INK;ctx.fillText(txt,tx,ty)}
function fit(){const d=devicePixelRatio||1,w=cv.clientWidth;cv.width=Math.round(w*d);cv.height=Math.round(w*d);K=cv.width/W;FS=w<480?1.35:1}
const ro=new ResizeObserver(fit);ro.observe(cv);

// ---------- checking: every reachable move, and a solution ----------
function leanAll(i,cap){load(i);cap=cap||3000;const out=[],paths=[];let edges=0,states=0;
  lv.P.forEach((P,k)=>{const st=withU(P.start),seen=new Map([[key(st),st]]),q=[st],par2=new Map();
    while(q.length){const s=q.shift();for(const m of moves(s)){if(m.blocked)continue;edges++;out.push({from:s,m});const kk=key(m.S2);if(!seen.has(kk)&&seen.size<cap){seen.set(kk,m.S2);par2.set(kk,{from:key(s),m});q.push(m.S2)}}}
    states+=seen.size;const path=[];let c=key(P.goal);while(par2.has(c)){const p=par2.get(c);path.unshift(p.m);c=p.from}paths.push(seen.has(key(P.goal))?path:null)});
  const sig=leanSig(),lem=(o,n)=>`theorem e${n} ${sig} :\n    ${leanDiagram(o.from)} =\n    ${leanDiagram(o.m.S2)} := by\n  ${o.m.lean}\n`;
  return{edges,states,solved:paths.every(Boolean),moves:paths.map(p=>p&&p.length),lemmas:out.map(lem),solution:paths.every(Boolean)?leanProof(paths,null,lv.P.length):null}}

// ---------- panel ----------
function renderMoves(){const ul=document.getElementById('mv');ul.innerHTML=curM.map((m,i)=>m.blocked?`<li class="no"><b>${m.rule} blocked</b>${m.eq}</li>`:`<li><button id="mv${i}"><b>${m.rule}</b><span class="m">${m.eq}</span></button></li>`).join('');
  curM.forEach((m,i)=>{if(m.blocked)return;const b=document.getElementById('mv'+i);b.onclick=()=>{if(!anim){preview=null;apply(m,0)}};b.onmouseenter=b.onfocus=()=>{preview=m};b.onmouseleave=b.onblur=()=>{if(preview===m)preview=null}})}
function renderLog(){document.getElementById('undo').disabled=!undo.length;document.getElementById('reset').disabled=!log.length;const L=document.getElementById('log');L.innerHTML=log.map(x=>`<li>${x}</li>`).join('');L.scrollTop=L.scrollHeight;document.getElementById('lean').textContent=leanProof(hists,S,pi)}
function showWin(){solved.add(lv.name);try{localStorage.setItem('zigzag-solved-v3',JSON.stringify([...solved]))}catch(e){}
  document.getElementById('wstmt').innerHTML=lv.stmt;
  document.getElementById('wlog').innerHTML=logs.map((lg,k)=>(lv.P.length>1?`<li class="pt">Part ${k+1}${lv.P[k].t?': '+lv.P[k].t:''}</li>`:'')+lg.map(x=>`<li>${x}</li>`).join('')).join('');
  document.getElementById('next').textContent=li<LV.length-1?'Next lemma':'Back to the start';
  document.getElementById('win').hidden=false;renderLv()}
function renderLv(){const c=LV[li].ch;
  document.getElementById('chs').innerHTML=CH.map((h,k)=>{const ls=LV.filter(l=>l.ch===k),d=ls.filter(l=>solved.has(l.name)).length;return`<button id="ch${k}" class="${k===c?'cur':''} ${d===ls.length?'ok':''}" aria-label="Chapter ${k+1}: ${h.t}, ${d} of ${ls.length} solved"><b>${h.s}</b><span>${d}/${ls.length}</span></button>`}).join('');
  CH.forEach((h,k)=>document.getElementById('ch'+k).onclick=()=>load(LV.findIndex(l=>l.ch===k)));
  document.getElementById('chname').textContent=`${CH[c].s==='Extra'?'':CH[c].s+' '}${CH[c].t}`;document.getElementById('chabout').textContent=CH[c].about;
  document.getElementById('lvs').innerHTML=LV.map((l,i)=>l.ch!==c?'':`<button id="lv${i}" class="${solved.has(l.name)?'ok':''} ${i===li?'cur':''}" aria-label="Level ${c+1}.${levelNo(i)}: ${l.name}">${c+1}.${levelNo(i)}</button>`).join('');
  LV.forEach((l,i)=>{if(l.ch===c)document.getElementById('lv'+i).onclick=()=>load(i)})}
function thumb(id,G){const c=document.getElementById(id),x=c.getContext('2d');x.setTransform(1,0,0,1,0,0);x.clearRect(0,0,c.width,c.height);x.setTransform(c.width/W,0,0,c.width/W,0,0);drawG(x,G,regions(G),{small:true})}
function startPart(k){pi=k;const P=lv.P[k];goal=P.goal;undo=[];log=logs[k]||[];won=false;anim=null;drag=null;preview=null;setState(withU(P.start));
  document.getElementById('part').hidden=lv.P.length<2;document.getElementById('part').textContent=`Part ${k+1} of ${lv.P.length}${P.t?': '+P.t:''}`;
  thumb('tl',cur);thumb('tr',layout(withU(goal)));renderLog()}
function load(i){li=i;lv=LV[i];prep(lv);
  for(const P of lv.P)for(const s of[P.start,P.goal])if(!typecheck(s))console.error('ill-typed',lv.name);
  hists=lv.P.map(()=>[]);logs=lv.P.map(()=>[]);
  document.getElementById('lname').textContent=`${lv.ch+1}.${levelNo(i)} ${lv.name}`;document.getElementById('ref').textContent=lv.ref?`Paper: ${lv.ref}`:'Not in the paper';
  document.getElementById('stmt').innerHTML=lv.stmt;document.getElementById('blurb').innerHTML=lv.blurb;
  const h=document.getElementById('hint');h.textContent=lv.hint;h.hidden=true;document.getElementById('win').hidden=true;
  startPart(0);renderLv()}
document.getElementById('undo').onclick=()=>{if(anim){const a=anim;anim=null;if(a.to===1)return}const u=undo.pop();if(!u)return;log=u.log;logs[pi]=log;hists[pi]=u.h;won=false;setState(u.S);renderLog()};
document.getElementById('reset').onclick=()=>{hists[pi]=[];logs[pi]=[];startPart(pi)};
document.getElementById('hbtn').onclick=()=>{const h=document.getElementById('hint');h.hidden=!h.hidden};
document.getElementById('next').onclick=()=>load((li+1)%LV.length);
document.getElementById('copy').onclick=async()=>{try{await navigator.clipboard.writeText(document.getElementById('lean').textContent);say('Lean proof copied.')}catch(e){say('Copy was blocked. Select the text and copy it instead.')}};
document.getElementById('kcopy').onclick=async()=>{try{await navigator.clipboard.writeText(document.getElementById('kern').textContent);say('Kernel copied.')}catch(e){say('Copy was blocked. Select the text and copy it instead.')}};
document.getElementById('wcopy').onclick=()=>document.getElementById('copy').click();
document.getElementById('stay').onclick=()=>{document.getElementById('win').hidden=true};
addEventListener('keydown',e=>{if((e.metaKey||e.ctrlKey)&&e.key==='z'){e.preventDefault();document.getElementById('undo').click()}});
window.__movesAt=s=>moves(s).filter(m=>!m.blocked);
window.__zz={leanAll,leanProof:()=>leanProof(hists,S,pi),LV,CH,load,moves:()=>curM,apply:m=>commit(m),get S(){return S},get won(){return won},get pi(){return pi},get cur(){return cur},candFor,
  film(m,ts,w){w=w||300;const c=document.createElement('canvas');c.width=w*ts.length;c.height=w;const x=c.getContext('2d');ts.forEach((t,i)=>{const G=t<=0?cur:m.band?scene(m,t):swapScene(m,t);x.setTransform(w/W,0,0,w/W,i*w,0);drawG(x,G,regions(G),{})});return c.toDataURL()}};
function start(d){load(d&&d.li!=null&&d.li<LV.length?d.li:0);fit();requestAnimationFrame(frame)}
document.fonts&&document.fonts.ready.then(()=>{if(lv&&!log.length)load(li)});
start({});

}
