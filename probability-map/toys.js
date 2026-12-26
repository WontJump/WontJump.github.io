// One small simulation per line. init(v,S) resets state; draw(c,w,h,S,C) advances one frame, paints it and returns a readout.
const rnd=Math.random,gs=()=>Math.sqrt(-2*Math.log(1-rnd()))*Math.cos(2*Math.PI*rnd()),ex=()=>-Math.log(1-rnd());
function bars(c,w,h,H,tot,x0,x1,f,C){const n=H.length,bw=w/n,dx=(x1-x0)/n;let m=0;for(let i=0;i<=80;i++)m=Math.max(m,f(x0+(x1-x0)*i/80));m*=1.35;
  c.fillStyle=C.col;c.globalAlpha=.55;H.forEach((v,i)=>{const y=Math.min(1,v/tot/dx/m)*(h-10);c.fillRect(i*bw+1,h-y,bw-2,y)});c.globalAlpha=1;
  c.strokeStyle=C.ink;c.lineWidth=2.5;c.beginPath();for(let i=0;i<=160;i++){const y=h-f(x0+(x1-x0)*i/160)/m*(h-10);i?c.lineTo(i/160*w,y):c.moveTo(0,y)}c.stroke()}
const TOYS={
lim:{t:'Add up dice until a bell appears',q:'Bars: simulated totals. Curve: the Gaussian that the central limit theorem predicts.',sl:['Dice per throw',1,20,1,3],
  init(v,S){S.n=v;S.H=Array(41).fill(0);S.N=0},
  draw(c,w,h,S,C){const sd=Math.sqrt(35/12*S.n);for(let k=0;k<60;k++){let s=0;for(let i=0;i<S.n;i++)s+=1+Math.floor(rnd()*6);const z=(s+rnd()-.5-3.5*S.n)/sd,b=Math.floor((z+4)/8*41);if(b>=0&&b<41)S.H[b]++;S.N++}
    bars(c,w,h,S.H,S.N,-4,4,x=>Math.exp(-x*x/2)/2.5066,C);return S.N.toLocaleString('en')+' throws of '+S.n+(S.n>1?' dice':' die')}},
conc:{t:'Watch averages get trapped',q:'Each thread is the running average of fair coin flips. At any fixed time, Hoeffding’s bound puts at least 95% of threads inside the band.',sl:['Coin flips',50,1000,50,400],
  init(v,S){S.n=v;S.k=0;S.P=Array.from({length:60},()=>({s:0,p:[]}))},
  draw(c,w,h,S,C){const st=Math.max(1,Math.round(S.n/200));for(let r=0;r<st&&S.k<S.n;r++){S.k++;for(const q of S.P){q.s+=rnd()<.5;if(S.k%st===0)q.p.push(q.s/S.k)}}
    const y=a=>h/2-(a-.5)*h*1.6,x=k=>k/S.n*w,B=k=>Math.sqrt(Math.log(40)/2/k);
    c.fillStyle=C.col;c.globalAlpha=.22;c.beginPath();for(let k=1;k<=S.n;k+=st)c.lineTo(x(k),Math.max(0,y(.5+B(k))));for(let k=S.n;k>=1;k-=st)c.lineTo(x(k),Math.min(h,y(.5-B(k))));c.fill();
    c.globalAlpha=.35;c.strokeStyle=C.ink;c.lineWidth=1;for(const q of S.P){c.beginPath();q.p.forEach((a,i)=>c.lineTo(x((i+1)*st),y(a)));c.stroke()}c.globalAlpha=1;
    const o=S.P.filter(q=>Math.abs(q.s/S.k-.5)>B(S.k)).length;return 'After '+S.k+' flips, '+o+' of 60 threads are outside the band'}},
mark:{t:'Follow the random surfer',q:'The dot follows links, and sometimes jumps anywhere. Page size shows the share of time spent there, which is its PageRank.',sl:['Chance of following a link (%)',0,99,1,85],
  G:[[1,2],[2],[0],[2,0],[2,3],[2,4]],
  init(v,S){S.d=v/100;S.at=5;S.v=Array(6).fill(0);S.N=0;S.f=0},
  draw(c,w,h,S,C){const G=this.G,XY=G.map((_,i)=>[w/2+Math.cos(i*Math.PI/3-1.57)*w*.33,h/2+Math.sin(i*Math.PI/3-1.57)*h*.3]);
    const hop=()=>{S.at=rnd()<S.d?G[S.at][Math.floor(rnd()*G[S.at].length)]:Math.floor(rnd()*6);S.v[S.at]++;S.N++};
    if(S.N<40){if(S.f++%10===0)hop()}else for(let i=0;i<8;i++)hop();
    c.strokeStyle=C.mute;c.fillStyle=C.mute;c.lineWidth=1.5;G.forEach((o,i)=>o.forEach(j=>{const[a,b]=XY[i],[p,q]=XY[j],L=Math.hypot(p-a,q-b),ux=(p-a)/L,uy=(q-b)/L,off=5,ox=-uy*off,oy=ux*off,ex=p-ux*34+ox,ey=q-uy*34+oy;c.beginPath();c.moveTo(a+ox,b+oy);c.lineTo(ex,ey);c.stroke();c.beginPath();c.moveTo(ex+ux*8,ey+uy*8);c.lineTo(ex-uy*4,ey+ux*4);c.lineTo(ex+uy*4,ey-ux*4);c.fill()}));
    XY.forEach(([x,y],i)=>{const s=S.N?S.v[i]/S.N:0;c.beginPath();c.arc(x,y,9+Math.sqrt(s)*34,0,7);c.fillStyle=C.col;c.fill();c.fillStyle='#fff';c.font='700 13px Helvetica,Arial,sans-serif';c.textAlign='center';c.textBaseline='middle';if(s>.02)c.fillText(Math.round(s*100)+'%',x,y)});
    const[x,y]=XY[S.at];c.beginPath();c.arc(x,y-20,6,0,7);c.fillStyle=C.ink;c.fill();return S.N.toLocaleString('en')+' steps'}},
mart:{t:'Polarise a noisy channel',q:'Each path tracks the quality of one descendant channel. Quality neither rises nor falls on average, yet every path is driven to useless (0) or perfect (1). This is the proof behind 5G’s polar codes.',sl:['Channel capacity (%)',10,90,5,50],
  init(v,S){S.x=v/100;S.k=0;S.f=0;S.P=Array.from({length:120},()=>[S.x])},
  draw(c,w,h,S,C){const K=22;if(S.k<K&&S.f++%7===0){S.k++;for(const p of S.P){const x=p[p.length-1];p.push(rnd()<.5?x*x:2*x-x*x)}}
    c.strokeStyle=C.col;c.globalAlpha=.28;c.lineWidth=1.4;for(const p of S.P){c.beginPath();p.forEach((v,i)=>c.lineTo(i/K*w,h-8-v*(h-16)));c.stroke()}c.globalAlpha=1;
    const av=S.P.reduce((a,p)=>a+p[p.length-1],0)/120,g=S.P.filter(p=>p[p.length-1]>.99).length,b=S.P.filter(p=>p[p.length-1]<.01).length;
    c.strokeStyle=C.ink;c.setLineDash([5,5]);c.beginPath();c.moveTo(0,h-8-S.x*(h-16));c.lineTo(w,h-8-S.x*(h-16));c.stroke();c.setLineDash([]);
    return 'Step '+S.k+': '+Math.round(g/1.2)+'% perfect, '+Math.round(b/1.2)+'% useless, average '+Math.round(av*100)+'%'}},
sde:{t:'Run a diffusion backwards',q:'Particles begin as pure noise. Following the reversed equation, with its exact drift, brings them back to the shape. Image generators learn that drift from data.',
  init(v,S){const o=document.createElement('canvas');o.width=150;o.height=70;const g=o.getContext('2d');g.font='800 54px Helvetica,Arial,sans-serif';g.textAlign='center';g.textBaseline='middle';g.fillText('P(A)',75,37);const d=g.getImageData(0,0,150,70).data,a=[];for(let y=0;y<70;y++)for(let x=0;x<150;x++)if(d[(y*150+x)*4+3]>128)a.push([(x-75)/36,(y-35)/36]);
    S.D=Array.from({length:420},()=>a[Math.floor(rnd()*a.length)]);S.X=Array.from({length:420},()=>[gs(),gs()]);S.k=0;S.hold=0},
  draw(c,w,h,S,C){const K=140,tm=k=>3*Math.pow(.0003/3,k/K);
    if(S.k<K){const t=tm(S.k),u=tm(S.k+1),a=Math.exp(-t),A=Math.exp(-u),s2=1-a*a,u2=1-A*A,e2=u2/s2*(1-a*a/A/A),q=Math.sqrt(Math.max(0,u2-e2)),e=Math.sqrt(e2),sg=Math.sqrt(s2);
      for(const x of S.X){let W=0,m0=0,m1=0,mn=1e9;const r=S.D.map(p=>{const z=((x[0]-a*p[0])**2+(x[1]-a*p[1])**2)/2/s2;if(z<mn)mn=z;return z});r.forEach((z,i)=>{const o=Math.exp(mn-z);W+=o;m0+=o*S.D[i][0];m1+=o*S.D[i][1]});m0/=W;m1/=W;x[0]=A*m0+q*(x[0]-a*m0)/sg+e*gs();x[1]=A*m1+q*(x[1]-a*m1)/sg+e*gs()}S.k++}
    else if(S.hold++>130)this.init(0,S);
    const z=Math.min(w/5.4,h/3.6);c.fillStyle=C.col;c.globalAlpha=.75;for(const x of S.X){c.beginPath();c.arc(w/2+x[0]*z,h/2+x[1]*z,2.4,0,7);c.fill()}c.globalAlpha=1;
    return S.k<K?'Noise remaining: '+Math.round(100*Math.sqrt(1-Math.exp(-2*tm(S.k))))+'%':'Done. It will start again shortly.'}},
pois:{t:'Push a queue to its limit',q:'Customers arrive at random and are served at random. The dashed line is the long-run average queue that theory predicts. See what happens near full load.',sl:['Load (%)',30,98,1,80],
  init(v,S){S.r=v/100;S.q=0;S.L=[];S.a=0;S.T=0},
  draw(c,w,h,S,C){for(let i=0;i<4;i++){for(let j=0;j<4;j++){const R=S.q?S.r+1:S.r,d=ex()/R;S.a+=S.q*d;S.T+=d;if(rnd()<S.r/R)S.q++;else S.q--}S.L.push(S.q)}if(S.L.length>w)S.L.splice(0,S.L.length-Math.floor(w));
    const th=S.r/(1-S.r),m=Math.max(12,th*1.6,...S.L)*1.05;c.fillStyle=C.col;c.globalAlpha=.7;S.L.forEach((q,i)=>c.fillRect(i,h-q/m*h,1.2,q/m*h));c.globalAlpha=1;
    c.strokeStyle=C.ink;c.lineWidth=2;c.setLineDash([6,5]);c.beginPath();c.moveTo(0,h-th/m*h);c.lineTo(w,h-th/m*h);c.stroke();c.setLineDash([]);return 'Average so far '+(S.a/S.T).toFixed(1)+', theory '+th.toFixed(1)}},
info:{t:'Send a picture through noise',q:'Left: what arrives. Right: the same picture sent five times and decided by majority. Repetition is crude: it uses a fifth of the channel, while Shannon says you could use the capacity shown.',sl:['Bits flipped (%)',0,50,1,12],
  init(v,S){S.p=v/100;S.f=0;const o=document.createElement('canvas');o.width=34;o.height=34;const g=o.getContext('2d');g.font='800 32px Helvetica,Arial,sans-serif';g.textAlign='center';g.textBaseline='middle';g.fillText('σ',17,16);const d=g.getImageData(0,0,34,34).data;S.B=Array.from({length:1156},(_,i)=>+(d[i*4+3]>110))},
  draw(c,w,h,S,C){if(S.f++%24===0){S.A=S.B.map(b=>b^(rnd()<S.p));S.M=S.B.map(b=>{let k=0;for(let i=0;i<5;i++)k+=b^(rnd()<S.p);return +(k>2)})}
    const s=Math.min((w-24)/68,h/34);[S.A,S.M].forEach((Z,k)=>{const x0=w/2+(k?12:-12-34*s);Z.forEach((b,i)=>{c.fillStyle=b?C.col:C.soft;c.fillRect(x0+(i%34)*s,(h-34*s)/2+Math.floor(i/34)*s,s-.6,s-.6)})});
    const p=S.p,H=p&&p<1?-p*Math.log2(p)-(1-p)*Math.log2(1-p):0,er=S.M.filter((b,i)=>b!==S.B[i]).length;return 'Capacity '+(1-H).toFixed(2)+' bits per use. Errors after majority vote: '+(er/11.56).toFixed(1)+'%'}},
ext:{t:'Take the maximum, not the sum',q:'Bars: the largest of n exponential waiting times, shifted by log n. Curve: the Gumbel law. It leans to the right, and no amount of data makes it a bell.',sl:['Sample size n',1,300,1,60],
  init(v,S){S.n=v;S.H=Array(44).fill(0);S.N=0},
  draw(c,w,h,S,C){const l=Math.log(S.n);for(let k=0;k<50;k++){let m=0;for(let i=0;i<S.n;i++)m=Math.max(m,ex());const b=Math.floor((m-l+3)/11*44);if(b>=0&&b<44)S.H[b]++;S.N++}
    bars(c,w,h,S.H,S.N,-3,8,x=>Math.exp(-x-Math.exp(-x)),C);return S.N.toLocaleString('en')+' maxima of '+S.n+' draws'}},
rmt:{t:'Listen to pure noise',q:'Fill a symmetric matrix with random numbers and plot its eigenvalues. Curve: Wigner’s semicircle. Any eigenvalue well outside it would be a real signal.',sl:['Matrix size',2,200,1,40],
  init(v,S){S.n=v;S.H=Array(36).fill(0);S.N=0;S.m=0},
  draw(c,w,h,S,C){const n=S.n,sc=Math.sqrt(2*n);for(let r=0;r<(n<60?6:2);r++){const a=Array.from({length:n},gs),b=Array.from({length:n-1},(_,i)=>{const k=n-1-i;let x;if(k>30)x=Math.sqrt(k-.5)+gs()*.7071;else{x=0;for(let j=0;j<k;j++)x+=gs()**2;x=Math.sqrt(x)}return x*x/2});
      const cnt=x=>{let q=a[0]-x,k=q<0;for(let i=1;i<n;i++){q=a[i]-x-b[i-1]/(q||1e-12);k+=q<0}return +k};let p=cnt(-1.5*sc);for(let i=0;i<36;i++){const z=cnt((-1.5+(i+1)/12)*sc);S.H[i]+=z-p;p=z}S.N+=n;S.m++}
    bars(c,w,h,S.H,S.N,-1.5,1.5,x=>Math.abs(x)<1?2/Math.PI*Math.sqrt(1-x*x):0,C);return S.m.toLocaleString('en')+' random matrices of size '+n}},
disc:{t:'One extra choice changes everything',q:'Each job looks at a few random servers and joins the shortest queue. Compare one choice with two.',sl:['Servers inspected',1,4,1,2],
  init(v,S){S.d=v;S.b=Array(60).fill(0);S.N=0;S.hold=0},
  draw(c,w,h,S,C){if(S.N<600)for(let i=0;i<4;i++){let t=-1;for(let j=0;j<S.d;j++){const q=Math.floor(rnd()*60);if(t<0||S.b[q]<S.b[t])t=q}S.b[t]++;S.N++}
    const m=Math.max(...S.b),bw=w/60,u=h/26;S.b.forEach((v,i)=>{c.fillStyle=v===m?C.ink:C.col;const y=Math.min(h,v*u);c.fillRect(i*bw+.8,h-y,bw-1.6,y)});c.strokeStyle=C.ink;c.setLineDash([5,5]);c.beginPath();c.moveTo(0,h-S.N/60*u);c.lineTo(w,h-S.N/60*u);c.stroke();c.setLineDash([]);
    return S.N+' jobs, average load '+(S.N/60).toFixed(1)+', fullest server '+m}},
bayes:{t:'Track something you cannot see',q:'Dots are noisy sightings. The thick line is the Kalman filter’s running estimate, and the thin line is the hidden truth.',sl:['Sensor noise',2,60,1,26],
  init(v,S){S.s=v;S.t=0;S.Z=[];S.X=[];S.E=[];S.m=null;S.f=0;S.e=[0,0,0]},
  draw(c,w,h,S,C){if(S.f++%2===0){S.t+=.022;const T=S.t,x=[w/2+Math.sin(T)*w*.36,h/2+Math.sin(2*T+.6)*h*.3],r=S.s*S.s,z=[x[0]+gs()*S.s,x[1]+gs()*S.s];
      if(!S.m)S.m=[0,1].map(i=>({x:z[i],v:0,a:r,b:0,d:20}));else S.m.forEach((k,i)=>{k.x+=k.v;k.a+=2*k.b+k.d+.02;k.b+=k.d+.02;k.d+=.045;const K=k.a/(k.a+r),L=k.b/(k.a+r),y=z[i]-k.x;k.x+=K*y;k.v+=L*y;k.d-=L*k.b;k.b*=1-K;k.a*=1-K});
      const e=S.m.map(k=>k.x);S.X.push(x);S.Z.push(z);S.E.push(e);for(const q of[S.X,S.Z,S.E])if(q.length>110)q.shift();if(S.t>1){S.e[0]+=(z[0]-x[0])**2+(z[1]-x[1])**2;S.e[1]+=(e[0]-x[0])**2+(e[1]-x[1])**2;S.e[2]++}}
    c.fillStyle=C.mute;for(const[a,b]of S.Z){c.beginPath();c.arc(a,b,2.4,0,7);c.fill()}const ln=(Q,l,o)=>{c.lineWidth=l;c.strokeStyle=o;c.beginPath();Q.forEach(q=>c.lineTo(...q));c.stroke()};ln(S.E,5,C.col);ln(S.X,1.6,C.ink);
    return S.e[2]?'Typical error: sensor '+Math.sqrt(S.e[0]/S.e[2]).toFixed(0)+', filter '+Math.sqrt(S.e[1]/S.e[2]).toFixed(0):'Warming up'}}
};
