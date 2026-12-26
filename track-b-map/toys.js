// One small simulation per line. init(v,S) resets state; draw(c,w,h,S,C) advances one frame, paints it and returns a readout.
const rnd=Math.random,ri=n=>Math.floor(rnd()*n),RED='#d6261f',FT=(s,b=600)=>b+' '+s+'px Helvetica,Arial,sans-serif';
const every=(S,n)=>(S.f=(S.f||0)+1)%n===0;
const txt=(c,s,x,y,col,f,al='center')=>{c.fillStyle=col;c.font=f;c.textAlign=al;c.textBaseline='middle';c.fillText(s,x,y)};
const TOYS={
auto:{t:'Watch a tiny machine search text',q:'This machine finds every “abb”. It has four states and no other memory, and it never has to look back.',sl:['Share of the letter a (%)',5,95,5,40],D:[[1,0],[1,2],[1,3],[1,0]],
  init(v,S){S.p=v/100;S.s=0;S.n=0;S.m=0;S.t=[];S.f=0},
  draw(c,w,h,S,C){const step=()=>{const k=rnd()<S.p?0:1;S.s=this.D[S.s][k];S.n++;if(S.s===3)S.m++;S.t.push([k,S.s===3]);if(S.t.length>60)S.t.shift()};if(every(S,16))step();
    const X=i=>w*(.13+.247*i),y=h*.44;c.lineWidth=1.8;
    const arc=(a,b,up,l)=>{const p=X(a),q=X(b),m=(p+q)/2,H=up*(18+Math.abs(b-a)*17),e=Math.sign(q-p)*13;c.strokeStyle=c.fillStyle=C.mute;c.beginPath();c.moveTo(p+e,y+up*13);c.quadraticCurveTo(m,y+up*13+H*1.2,q-e,y+up*13);c.stroke();c.beginPath();c.arc(q-e,y+up*13,3.5,0,7);c.fill();txt(c,l,m,y+up*13+H*.6+up*9,C.ink,FT(13))};
    const loop=(a,l)=>{c.strokeStyle=C.mute;c.beginPath();c.arc(X(a),y-24,11,2.4,7.0);c.stroke();txt(c,l,X(a),y-46,C.ink,FT(13))};
    for(let i=0;i<3;i++){c.strokeStyle=C.mute;c.beginPath();c.moveTo(X(i)+19,y);c.lineTo(X(i+1)-20,y);c.stroke();c.fillStyle=C.mute;c.beginPath();c.arc(X(i+1)-21,y,3.5,0,7);c.fill();txt(c,'abb'[i],(X(i)+X(i+1))/2,y-10,C.ink,FT(13))}
    loop(0,'b');loop(1,'a');arc(2,1,1,'a');arc(3,1,-1,'a');arc(3,0,1,'b');
    for(let i=0;i<4;i++){c.beginPath();c.arc(X(i),y,17,0,7);c.fillStyle=S.s===i?C.col:C.soft;c.fill();c.strokeStyle=C.ink;c.lineWidth=2;c.stroke();if(i===3){c.beginPath();c.arc(X(i),y,13,0,7);c.stroke()}txt(c,i,X(i),y,S.s===i?'#fff':C.ink,FT(13,700))}
    const g=13,k=Math.floor((w-16)/g);S.t.slice(-k).forEach(([a,hit],i)=>txt(c,'ab'[a],14+i*g,h-16,hit?RED:C.ink,FT(16,hit?800:500)));
    return S.n.toLocaleString('en')+' letters, '+S.m+' matches, 2 bits of memory'}},
gram:{t:'Match brackets with a stack',q:'Arcs join each opening bracket to its partner. A finite machine cannot do this for every depth, but one with a stack can. RNA folds in the same pattern.',sl:['Tendency to nest (%)',20,90,5,60],
  init(v,S){const n=44;S.s=[];let k=0;for(let i=0;i<n;i++){const o=k===0||(k<n-i&&rnd()*100<v);S.s.push(o);k+=o?1:-1}S.i=0;S.k=[];S.a=[];S.m=0;S.f=0},
  draw(c,w,h,S,C){if(S.i<S.s.length&&every(S,7)){if(S.s[S.i])S.k.push(S.i);else S.a.push([S.k.pop(),S.i,S.k.length]);S.m=Math.max(S.m,S.k.length);S.i++}
    const X=i=>10+(i+.5)*(w-20)/S.s.length,y=h-34;c.lineWidth=2;c.strokeStyle=C.col;for(const[a,b]of S.a){const r=(X(b)-X(a))/2;c.beginPath();c.ellipse((X(a)+X(b))/2,y-10,r,Math.min(h-54,r*1.05),0,Math.PI,2*Math.PI);c.stroke()}
    S.s.forEach((o,i)=>txt(c,o?'(':')',X(i),y,i<S.i?C.ink:C.mute,FT(16,i===S.i-1?800:500)));
    S.k.forEach((_,i)=>{c.fillStyle=C.ink;c.fillRect(10+i*13,h-16,10,8)});
    return S.i<S.s.length?'Stack height '+S.k.length+', deepest so far '+S.m:'Balanced. Deepest nesting: '+S.m}},
temp:{t:'Hunt for a bad schedule',q:'Two programs share one printer. Each dot is a state of the whole system, and the machine visits all of them. With no protocol, both can print at once. Peterson’s protocol rules that out.',sl:['Protocol (0 look then go, 1 Peterson)',0,1,1,0],
  init(v,S){const N=v?s=>[0,1].flatMap(i=>{const p=s[i],o=s[1-i],q=[...s];if(p===2&&!(o===0||s[2]===i))return[];q[i]=(p+1)%4;if(p===1)q[2]=1-i;return[q]}):s=>[0,1].flatMap(i=>{const p=s[i],o=s[1-i],q=[...s];if(p===0&&o===2)return[];q[i]=(p+1)%3;return[q]});
    const cs=v?3:2,st=[[0,0,0]],id={'0,0,0':0};S.V=[{d:0,p:-1,b:0}];S.E=[];for(let a=0;a<st.length;a++)for(const q of N(st[a])){if(!(q in id)){id[q]=st.length;st.push(q);S.V.push({d:S.V[a].d+1,p:a,b:q[0]===cs&&q[1]===cs})}S.E.push([a,id[q]])}
    const L=[];S.V.forEach(o=>{(L[o.d]??=[]).push(o)});L.forEach((l,d)=>l.forEach((o,i)=>{o.x=(d+.5)/L.length;o.y=(i+.5)/l.length}));S.n=1;S.f=0;S.w=-1},
  draw(c,w,h,S,C){if(S.n<S.V.length&&S.w<0&&every(S,16)){if(S.V[S.n].b)S.w=S.n;S.n++}
    const P=o=>[12+o.x*(w-24),10+o.y*(h-20)],T=new Set();for(let i=S.w;i>=0;i=S.V[i].p)T.add(i);
    for(const[a,b]of S.E)if(a<S.n&&b<S.n){const t=T.has(a)&&T.has(b)&&S.V[b].p===a;c.strokeStyle=t?RED:C.mute;c.globalAlpha=t?1:.45;c.lineWidth=t?4:1.4;c.beginPath();c.moveTo(...P(S.V[a]));c.lineTo(...P(S.V[b]));c.stroke()}c.globalAlpha=1;
    S.V.slice(0,S.n).forEach((o,i)=>{c.beginPath();c.arc(...P(o),i===S.w?10:7,0,7);c.fillStyle=T.has(i)?RED:C.ink;c.fill()});
    return S.w>=0?'Bug found: both print, after '+S.V[S.w].d+' steps':S.n<S.V.length?S.n+' states visited':'All '+S.n+' reachable states are safe'}},
sat:{t:'Find where puzzles become impossible',q:'Random logic puzzles with three-way constraints. Curve: share that can be solved. Bars: how hard the solver worked. With many variables the drop sharpens near 4.27, and the hard cases gather around it.',sl:['Variables',6,30,2,20],
  init(v,S){S.n=v;S.B=Array.from({length:28},()=>[0,0,0]);S.N=0},
  solve(F,n){let work=0;const go=A=>{work++;for(let ch=true;ch;){ch=false;for(const cl of F){let f=0,u=0,ok=false;for(const l of cl){const a=A[Math.abs(l)];if(!a){f++;u=l}else if(a*l>0){ok=true;break}}if(ok)continue;if(!f)return false;if(f===1){A[Math.abs(u)]=Math.sign(u);ch=true}}}
      let x=0;for(const cl of F){let ok=false,u=0;for(const l of cl){const a=A[Math.abs(l)];if(!a)u=l;else if(a*l>0){ok=true;break}}if(!ok){x=u;break}}if(!x)return true;
      for(const s of[Math.sign(x),-Math.sign(x)]){const B=A.slice();B[Math.abs(x)]=s;if(go(B))return true}return false};return[go(Array(n+1).fill(0)),work]},
  draw(c,w,h,S,C){for(let r=0;r<3;r++){const b=ri(28),m=Math.round((1+(b+.5)/4)*S.n),F=Array.from({length:m},()=>{const v=new Set();while(v.size<3)v.add(1+ri(S.n));return[...v].map(x=>rnd()<.5?x:-x)}),[ok,k]=this.solve(F,S.n),q=S.B[b];q[0]++;q[1]+=ok;q[2]+=k;S.N++}
    const X=b=>(b+.5)/28*w,H=h-24,M=Math.max(2,...S.B.map(q=>q[0]?q[2]/q[0]:0));c.fillStyle=C.col;c.globalAlpha=.6;S.B.forEach((q,b)=>{if(q[0]){const y=q[2]/q[0]/M*H*.9;c.fillRect(X(b)-w/60,H-y,w/30,y)}});c.globalAlpha=1;
    c.strokeStyle=C.ink;c.lineWidth=2.5;c.beginPath();S.B.forEach((q,b)=>{if(q[0])c.lineTo(X(b),8+(1-q[1]/q[0])*(H-10))});c.stroke();
    for(let r=2;r<8;r++)txt(c,r,(r-1)/7*w,h-10,C.mute,FT(13));txt(c,'constraints per variable',w-4,14,C.mute,FT(13),'right');return S.N.toLocaleString('en')+' puzzles solved or refuted'}},
hoare:{t:'Sort with a proof attached',q:'The coloured part is always in order. That is true at the start, each round keeps it true, and at the end it covers everything. Those three facts prove the method for lists of any length.',sl:['Items',5,60,5,25],
  init(v,S){S.a=Array.from({length:v},(_,i)=>i+1);for(let i=v-1;i>0;i--){const j=ri(i+1);[S.a[i],S.a[j]]=[S.a[j],S.a[i]]}S.k=1;S.j=1;S.c=0;S.f=0;S.ok=true},
  draw(c,w,h,S,C){const a=S.a,n=a.length;for(let r=0;r<Math.ceil(n/12);r++)if(S.k<n&&every(S,n>20?2:6)){if(S.j>0&&a[S.j-1]>a[S.j]){[a[S.j-1],a[S.j]]=[a[S.j],a[S.j-1]];S.j--}else{S.k++;S.j=S.k;S.c++;for(let i=1;i<S.k;i++)if(a[i-1]>a[i])S.ok=false}}
    const b=(w-8)/n;a.forEach((v,i)=>{const y=v/n*(h-14);c.fillStyle=S.k<n&&i===S.j?C.ink:i<=S.k&&(i<S.k||S.k>=n||S.j<S.k)?C.col:C.mute;c.globalAlpha=i>S.k?.45:1;c.fillRect(4+i*b+1,h-y,b-2,y)});c.globalAlpha=1;
    return(S.k>=n?'Sorted. ':'')+'Invariant checked '+S.c+(S.c===1?' time: ':' times: ')+(S.ok?'always true':'broken')}},
type:{t:'Try to crash a well-typed program',q:'Random little programs are type checked and then run anyway. The theorem says that the shaded box stays empty for ever. The price is the programs rejected although they would have run.',sl:['Program size',1,5,1,3],
  gen(d){const k=d<=0||rnd()<.35?ri(2):2+ri(4);return k===0?['n',1+ri(9)]:k===1?['b',rnd()<.5]:k===5?['if',this.gen(d-1),this.gen(d-1),this.gen(d-1)]:[k===2?'+':k===3?'<':'and',this.gen(d-1),this.gen(d-1)]},
  ty(e){const[o,a,b,d]=e;if(o==='n')return'N';if(o==='b')return'B';const x=this.ty(a),y=this.ty(b);if(!x||!y)return 0;if(o==='if'){const z=this.ty(d);return x==='B'&&y===z?y:0}return o==='and'?x==='B'&&y==='B'&&'B':x==='N'&&y==='N'&&(o==='+'?'N':'B')},
  run(e){const[o,a,b,d]=e;if(o==='n'||o==='b')return a;const x=this.run(a);if(o==='if'){if(typeof x!=='boolean')throw 0;return this.run(x?b:d)}const y=this.run(b),t=o==='and'?'boolean':'number';if(typeof x!==t||typeof y!==t)throw 0;return o==='+'?x+y:o==='<'?x<y:x&&y},
  str(e){const[o,a,b,d]=e;return o==='n'||o==='b'?''+a:o==='if'?`if ${this.str(a)} then ${this.str(b)} else ${this.str(d)}`:`(${this.str(a)} ${o} ${this.str(b)})`},
  init(v,S){S.d=v;S.K=[[0,0],[0,0]];S.s='';S.f=0},
  draw(c,w,h,S,C){for(let r=0;r<25;r++){const e=this.gen(S.d),t=this.ty(e);let ok=1;try{this.run(e)}catch(x){ok=0}S.K[t?0:1][ok?0:1]++;if(r===0&&(S.f===0||S.f%50===0)){S.s=this.str(e);S.r=(t?'accepted':'rejected')+', '+(ok?'runs':'crashes')}}S.f++;
    const x0=78,y0=24,W=(w-x0-6)/2,H=(h-y0-36)/2;txt(c,'Runs',x0+W/2,12,C.ink,FT(14));txt(c,'Crashes',x0+W*1.5,12,C.ink,FT(14));
    ['Accepted','Rejected'].forEach((t,i)=>{txt(c,t,4,y0+H*(i+.5),C.ink,FT(14),'left');for(let j=0;j<2;j++){const x=x0+j*W,y=y0+i*H,z=!i&&j;c.fillStyle=z?C.soft:C.col;c.globalAlpha=z?1:.16;c.fillRect(x+3,y+3,W-6,H-6);c.globalAlpha=1;if(z){c.strokeStyle=C.ink;c.lineWidth=2;c.strokeRect(x+3,y+3,W-6,H-6)}txt(c,S.K[i][j].toLocaleString('en'),x+W/2,y+H/2,C.ink,FT(20,800))}});
    let s=S.s;c.font=FT(13,500);while(c.measureText(s+'…: '+S.r).width>w-10&&s.length>4)s=s.slice(0,-2);txt(c,(s===S.s?s:s+'…')+': '+S.r,4,h-14,C.mute,FT(13,500),'left');
    return S.K[0][1]+' crashes among '+(S.K[0][0]+S.K[0][1]).toLocaleString('en')+' accepted programs'}},
sem:{t:'Surround a program with a shape',q:'Each dot is a possible value inside a loop that turns and shrinks. A box is easy to track but can blow up, which is a false alarm. A disc fits this loop. Airbus’s analyser needed special shapes for just this reason.',sl:['Turn per step (degrees)',0,45,5,30],
  init(v,S){S.t=v*Math.PI/180;S.P=Array.from({length:260},()=>[2*rnd()-1,2*rnd()-1]);S.b=1;S.r=Math.SQRT2;S.k=0;S.f=0},
  draw(c,w,h,S,C){const R=.9;if(S.k<16&&every(S,26)){const a=Math.cos(S.t)*R,b=Math.sin(S.t)*R;S.P=S.P.map(([x,y])=>[a*x-b*y,b*x+a*y]);S.b*=Math.abs(a)+Math.abs(b);S.r*=R;S.k++}
    const z=h/5.2,X=x=>w/2+x*z,Y=y=>h/2-y*z;c.fillStyle=C.col;c.globalAlpha=.13;c.fillRect(X(-S.b),Y(S.b),2*S.b*z,2*S.b*z);c.globalAlpha=1;c.strokeStyle=C.col;c.lineWidth=2.5;c.strokeRect(X(-S.b),Y(S.b),2*S.b*z,2*S.b*z);
    c.strokeStyle=C.ink;c.setLineDash([6,5]);c.beginPath();c.arc(X(0),Y(0),S.r*z,0,7);c.stroke();c.setLineDash([]);c.fillStyle=C.ink;for(const[x,y]of S.P)c.fillRect(X(x)-1.2,Y(y)-1.2,2.4,2.4);
    const m=Math.max(...S.P.map(p=>Math.max(Math.abs(p[0]),Math.abs(p[1]))));return'Step '+S.k+'. Box '+S.b.toFixed(2)+', disc '+S.r.toFixed(2)+', truth '+m.toFixed(2)}},
conc:{t:'Seat the dining philosophers',q:'Each needs both neighbouring forks to eat. If everyone reaches left first, sooner or later all hold one fork and wait for ever. Let one person reach right first and that can never happen.',sl:['People who reach right first',0,1,1,0],
  init(v,S){S.v=v;S.F=Array(5).fill(-1);S.h=Array(5).fill(0);S.e=0;S.k=0;S.d=false;S.f=0},
  draw(c,w,h,S,C){const fk=(i,k)=>(S.v&&i===0?[1,0]:[0,1])[k]?(i+1)%5:i;
    const act=()=>{const B=[0,1,2,3,4].filter(i=>S.h[i]),i=B.length&&rnd()<.72?B[ri(B.length)]:ri(5);if(S.h[i]===2){if(rnd()<.5){S.F[i]=S.F[(i+1)%5]=-1;S.h[i]=0;S.e++}}else{const g=fk(i,S.h[i]);if(S.F[g]<0){S.F[g]=i;S.h[i]++}}S.k++;S.d=S.h.every(x=>x===1)};
    if(!S.d&&every(S,S.e<12?7:1))for(let r=0;r<(S.e<12?1:4)&&!S.d;r++)act();
    const cx=w/2,cy=h/2,R=h*.37,A=i=>i*Math.PI*.4-Math.PI/2;c.fillStyle=C.soft;c.beginPath();c.arc(cx,cy,R-24,0,7);c.fill();
    for(let i=0;i<5;i++){const a=A(i),x=cx+Math.cos(a)*R,y=cy+Math.sin(a)*R;c.beginPath();c.arc(x,y,17,0,7);c.fillStyle=S.d?RED:S.h[i]===2?C.col:C.soft;c.fill();c.strokeStyle=C.ink;c.lineWidth=2;c.stroke();if(S.h[i]===2)txt(c,'eat',x,y,'#fff',FT(12,700))}
    for(let g=0;g<5;g++){const o=S.F[g],m=A(g-.5),a=o<0?m:A(o)+(o===g?-.27:.27),r=o<0?R-34:R-22;c.strokeStyle=C.ink;c.lineWidth=4;c.lineCap='round';c.beginPath();c.moveTo(cx+Math.cos(a)*(r-16),cy+Math.sin(a)*(r-16));c.lineTo(cx+Math.cos(a)*r,cy+Math.sin(a)*r);c.stroke()}c.lineCap='butt';
    return S.d?'Deadlock after '+S.e+(S.e===1?' meal':' meals')+'. Everyone holds one fork.':S.e.toLocaleString('en')+' meals served'}},
db:{t:'Let a rule run until nothing changes',q:'The query has two lines: the start is reachable, and anything linked from a reachable point is reachable. The database repeats the second line until no new facts appear. That must happen, since there are finitely many points.',sl:['Links per point',0.4,3,0.2,2],
  init(v,S){const n=60;S.P=[];while(S.P.length<n){let b=null,bd=-1;for(let k=0;k<8;k++){const p=[rnd(),rnd()],d=Math.min(9,...S.P.map(q=>(q[0]-p[0])**2*2.8+(q[1]-p[1])**2));if(d>bd){bd=d;b=p}}S.P.push(b)}
    S.E=[];for(let k=0;k<v*n;k++){const a=ri(n),o=S.P.map((p,i)=>[(p[0]-S.P[a][0])**2*2.8+(p[1]-S.P[a][1])**2,i]).sort((x,y)=>x[0]-y[0]);S.E.push([a,o[1+ri(6)][1]])}S.s=S.E.reduce((m,[a])=>S.P[a][0]<S.P[m][0]?a:m,S.E[0][0]);S.R={[S.s]:0};S.k=0;S.done=false;S.f=0},
  draw(c,w,h,S,C){if(!S.done&&every(S,34)){const N=S.E.filter(([a,b])=>a in S.R&&!(b in S.R)).map(e=>e[1]);S.k++;N.forEach(b=>S.R[b]=S.k);S.done=!N.length}
    const P=i=>[14+S.P[i][0]*(w-28),14+S.P[i][1]*(h-28)];for(const[a,b]of S.E){const[x,y]=P(a),[p,q]=P(b),L=Math.hypot(p-x,q-y)||1,u=(p-x)/L,v=(q-y)/L,on=a in S.R&&b in S.R;c.strokeStyle=c.fillStyle=on?C.col:C.mute;c.globalAlpha=on?1:.45;c.lineWidth=on?2.4:1.3;c.beginPath();c.moveTo(x,y);c.lineTo(p-u*8,q-v*8);c.stroke();c.beginPath();c.moveTo(p-u*6,q-v*6);c.lineTo(p-u*13-v*4,q-v*13+u*4);c.lineTo(p-u*13+v*4,q-v*13-u*4);c.fill()}c.globalAlpha=1;
    S.P.forEach((_,i)=>{const on=i in S.R;c.beginPath();c.arc(...P(i),i===S.s?8:5.5,0,7);c.fillStyle=i===S.s?C.ink:on?C.col:C.soft;c.fill();c.strokeStyle=on?C.ink:C.mute;c.lineWidth=1.5;c.stroke()});
    return'Round '+S.k+': '+Object.keys(S.R).length+' of 60 reachable'+(S.done?'. Nothing new, so stop.':'')}},
rew:{t:'Apply rules in any order',q:'Two rules: neighbours out of order may swap, and equal neighbours merge. Three copies apply them at random places, yet always finish the same. Shared documents that never conflict rely on this.',sl:['Starting length',6,30,2,18],
  init(v,S){const s=Array.from({length:v},()=>ri(6));S.n=v;S.W=[0,1,2].map(()=>({s:[...s],k:0,d:false}));S.f=0},
  draw(c,w,h,S,C){const st=S.n>18?2:4;if(every(S,st))for(const o of S.W){const r=[];for(let i=1;i<o.s.length;i++)if(o.s[i-1]>=o.s[i])r.push(i);if(!r.length){o.d=true;continue}const i=r[ri(r.length)];if(o.s[i-1]===o.s[i])o.s.splice(i,1);else[o.s[i-1],o.s[i]]=[o.s[i],o.s[i-1]];o.k++}
    const g=Math.min(24,(w-62)/S.n),K=['#0a5cff','#e6261f','#f0a000','#00a05a','#7a4dd8','#00a3c4'];S.W.forEach((o,r)=>{const y=h*(r+.5)/3;o.s.forEach((v,i)=>{c.fillStyle=K[v];c.beginPath();c.roundRect(6+i*g,y-17,g-2,34,3);c.fill();if(g>14)txt(c,v+1,6+i*g+g/2-1,y,v===2?'#111':'#fff',FT(13,700))});txt(c,o.k+(o.k===1?' step':' steps'),w-4,y,C.mute,FT(13),'right')});
    const j=S.W.map(o=>o.s.join());return S.W.every(o=>o.d)?(j[0]===j[1]&&j[1]===j[2]?'All three finished with the same result':'The copies disagree'):'Rewriting…'}},
game:{t:'Force a win against an opponent',q:'A token moves along the arrows towards the right-hand edge. You choose on open cells and an opponent chooses on dotted ones. Colour spreads backwards to every cell from which you can force a win.',sl:['Cells the opponent controls (%)',0,100,5,25],
  init(v,S){S.X=16;S.Y=9;const n=S.X*S.Y;S.o=Array.from({length:n},()=>rnd()*100<v);S.m=Array.from({length:n},(_,i)=>{const x=i%S.X,y=i/S.X|0,a=[];if(x<S.X-1)a.push([1,0]);if(x>0)a.push([-1,0]);if(y>0)a.push([0,-1]);if(y<S.Y-1)a.push([0,1]);const b=a.filter(([p,q])=>rnd()<(p>0?.75:p<0?.3:.55));return b.length?b:[a[ri(a.length)]]});S.w=Array.from({length:n},(_,i)=>i%S.X===S.X-1);S.k=0;S.done=false;S.f=0},
  draw(c,w,h,S,C){if(!S.done&&every(S,11)){const N=[];S.w.forEach((z,i)=>{if(z)return;const t=S.m[i].map(([a,b])=>S.w[i+a+b*S.X]);if(S.o[i]?t.every(Boolean):t.some(Boolean))N.push(i)});N.forEach(i=>S.w[i]=true);S.k++;S.done=!N.length}
    const g=w/S.X,k=h/S.Y;S.w.forEach((z,i)=>{const x=(i%S.X)*g,y=(i/S.X|0)*k,cx=x+g/2,cy=y+k/2;c.fillStyle=z?'#f0a000':C.soft;c.fillRect(x+1,y+1,g-2,k-2);c.strokeStyle=z?'#111':C.mute;c.lineWidth=1.6;if(i%S.X<S.X-1)for(const[a,b]of S.m[i]){c.beginPath();c.moveTo(cx+a*4,cy+b*4);c.lineTo(cx+a*g*.42,cy+b*k*.42);c.stroke()}if(S.o[i]&&i%S.X<S.X-1){c.fillStyle=z?'#111':C.ink;c.beginPath();c.arc(cx,cy,4,0,7);c.fill()}});
    const r=S.w.filter((z,i)=>z&&i%S.X<S.X-1).length;return(S.done?'Finished: a':'A')+' sure win from '+Math.round(r/(S.X-1)/S.Y*100)+'% of cells'}}
};
