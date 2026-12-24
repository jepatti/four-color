/* Draws a piece of a map as countries, the way Franklin (1922) did: the borders to be erased are dotted, and afterwards they are gone.
   A map is {p, e, c, box, col, base, tag, num, hub}: p = positions of the countries in the unit disk, e = pairs that share a border (every
   gap inside the ring is a triangle), c = pairs that become one country, box = [center x, center y, scale] in the svg, col(v) = color of a
   merged country. Optional: base(v) = [fill, text color] of an unmerged country, tag(v) = a name written in it, num(v) = false for no number. */
window.Contraction=(()=>{
function groups(o){const r=o.p.map((_,i)=>i),f=x=>{while(r[x]!==x)x=r[x];return x};for(const [a,b] of o.c)r[f(a)]=f(b);
 const id={},n={};let k=0;const g=o.p.map((_,v)=>id[f(v)]??=k++);g.forEach(x=>n[x]=(n[x]||0)+1);return {g,n,k}}
// neighbors of every country in order around it
function around(o){const N=o.p.map(()=>[]);for(const [a,b] of o.e){N[a].push(b);N[b].push(a)}
 N.forEach((l,v)=>{const an=u=>Math.atan2(o.p[u][1]-o.p[v][1],o.p[u][0]-o.p[v][0]);l.sort((a,b)=>an(a)-an(b))});return N}
// sides of a country afterwards: neighbors in the same merged country next to each other count once
const sides=(N,g,v)=>N[v].filter((x,i)=>g[x]!==g[N[v][(i+1)%N[v].length]]).length;
function shape(o){const N=around(o),P=o.p,key=(...t)=>t.sort((a,b)=>a-b).join(),T={},by={},OUT=1.27*Math.max(...P.map(q=>Math.hypot(...q)));
 const next=(v,a,b)=>{const l=N[v],d=Math.abs(l.indexOf(a)-l.indexOf(b));return d===1||d===l.length-1};
 const ccw=(a,b,c)=>(P[b][0]-P[a][0])*(P[c][1]-P[a][1])-(P[b][1]-P[a][1])*(P[c][0]-P[a][0]);
 // three countries that meet in a point; the point is drawn in the middle of their three positions
 N.forEach((l,v)=>l.forEach((a,i)=>{const b=l[(i+1)%l.length];if(a===b||!N[a].includes(b)||T[key(v,a,b)]||ccw(v,a,b)<=1e-9||!next(a,v,b)||!next(b,v,a))return;
  T[key(v,a,b)]=[0,1].map(j=>(P[v][j]+P[a][j]+P[b][j])/3);for(const [x,y,z] of [[v,a,b],[v,b,a],[a,b,v]])(by[key(x,y)]??=[]).push(T[key(x,y,z)])}));
 const E=[],out={};for(const [a,b] of o.e){const t=by[key(a,b)];if(!t)continue;if(t.length>1){E.push([a,b,t[0],t[1]]);continue}
  const m=[0,1].map(j=>(P[a][j]+P[b][j])/2),r=Math.hypot(...m),q=m.map(x=>x/r*OUT);out[key(a,b)]=q;(out[a]??=[]).push([b,q]);(out[b]??=[]).push([a,q]);E.push([a,b,t[0],q])}
 const poly=P.map((_,v)=>{const l=N[v],k=l.length;let pts=[];
  if(!out[v]){l.forEach((a,i)=>pts.push(T[key(v,a,l[(i+1)%k])]));return pts}
  // a ring country: start after the gap that faces outward, and close along the rim
  let s=l.findIndex((a,i)=>!T[key(v,a,l[(i+1)%k])]);s=(s+1)%k;for(let i=0;i<k-1;i++)pts.push(T[key(v,l[(s+i)%k],l[(s+i+1)%k])]);
  const A=out[key(v,l[(s+k-1)%k])],B=out[key(v,l[s])],a0=Math.atan2(A[1],A[0]);let d=Math.atan2(B[1],B[0])-a0;d=((d+Math.PI)%(2*Math.PI)+2*Math.PI)%(2*Math.PI)-Math.PI;
  for(let i=0;i<=16;i++)pts.push([OUT*Math.cos(a0+d*i/16),OUT*Math.sin(a0+d*i/16)]);return pts});
 return {N,E,poly,OUT,ring:v=>!!out[v]}}
const mid=p=>{let A=0,x=0,y=0;p.forEach((a,i)=>{const b=p[(i+1)%p.length],c=a[0]*b[1]-b[0]*a[1];A+=c;x+=(a[0]+b[0])*c;y+=(a[1]+b[1])*c});return [x/3/A,y/3/A]};
// step 0: the countries, 1: the borders to erase are dotted, 2: they are gone; t = how far they have faded
function markup(o,step,t){const {g,n}=groups(o),{N,E,poly,OUT,ring}=shape(o),[cx,cy,s]=o.box,z=s*1.09/OUT,f=x=>x.toFixed(3),W=OUT/1.27;let h='';
 const big=v=>step>0&&n[g[v]]>1;
 poly.forEach((p,v)=>{const pts=p.map(q=>q.map(f).join()).join(' '),b=o.base&&o.base(v),c=big(v)?`color-mix(in srgb,${o.col(v)} 50%,#fff)`:b?b[0]:ring(v)?'#eceef1':'#fff';
  h+=`<polygon points="${pts}" style="fill:${c};stroke:${c};stroke-width:${f(.006*W)}"/>`});
 for(const [a,b,p,q] of E){const same=step>0&&g[a]===g[b];if(same&&t===1)continue;
  h+=`<line x1="${f(p[0])}" y1="${f(p[1])}" x2="${f(q[0])}" y2="${f(q[1])}" stroke-linecap="round" `+(same?`stroke="#8a0f3c" stroke-width="${f(.022*W)}" stroke-dasharray="${f(.004*W)} ${f(.044*W)}" opacity="${f(1-t)}"/>`:`stroke="#222" stroke-width="${f(.016*W)}"/>`)}
 poly.forEach((p,v)=>{const [x,y]=mid(p),b=o.base&&o.base(v),k=N[v].length,w=o.tag&&o.tag(v)!=null?o.tag(v):ring(v)||o.num&&o.num(v)===false||step===2&&t===1&&n[g[v]]>1?'':step===2?sides(N,g,v):k;
  if(w===''||step===2&&t<1&&!(o.tag&&o.tag(v)!=null))return;const m=Math.min(...p.map(q=>Math.hypot(q[0]-x,q[1]-y))),e=Math.max(.05*W,Math.min((v===o.hub?.12:.095)*W,m*.95))*(ring(v)?.8:1);
  h+=`<text x="${f(x)}" y="${f(y+e*.36)}" text-anchor="middle" style="font-family:system-ui,sans-serif;font-weight:700;font-size:${f(e)}px;fill:${!big(v)&&b&&b[1]||'#1a1a1a'};stroke:none;dominant-baseline:auto">${w}</text>`});
 return `<g transform="translate(${cx} ${cy}) scale(${z.toFixed(4)})">${h}</g>`}
const draw=(svg,o,step,t)=>{svg.innerHTML=markup(o,step,t)};
const PAL=['#f0655a','#4d8ff5','#e9a23b','#3fb886','#a184e8'];
// a map from named countries: g = {pos: {name: position}, edges}, c = pairs that become one, hl = countries to show in green (then without numbers)
function of(g,c,hl){const nm=Object.keys(g.pos),id=x=>nm.indexOf(String(x)),HL=new Set((hl||[]).map(String)),o={p:nm.map(v=>g.pos[v]),e:g.edges.map(e=>e.map(id)),c:(c||[]).map(e=>e.map(id)),box:[0,0,1]};
 const G=groups(o).g,first=[...new Set(o.c.map(e=>G[e[0]]))];o.col=v=>PAL[first.indexOf(G[v])%5];o.base=v=>HL.has(nm[v])?['#a9dcc0']:null;o.num=()=>!hl;return o}
const anim=new WeakMap();
return {of,svg:(o,step=0)=>markup(o,step,step===2?1:0),count:o=>groups(o).k,
 // how many borders get erased
 erased:o=>{const {g}=groups(o);return o.e.filter(([a,b])=>g[a]===g[b]).length},
 // every pair of countries that shares a border afterwards (used by the page tests)
 after:o=>{const {g}=groups(o);return [...new Set(o.e.filter(([a,b])=>g[a]!==g[b]).map(([a,b])=>[g[a],g[b]].sort((x,y)=>x-y).join()))]},
 stop(svg){cancelAnimationFrame(anim.get(svg))},
 // step as in draw; with move, step 2 starts from the dotted borders and lets them fade
 show(svg,o,step,move){this.stop(svg);if(step!==2||!move||matchMedia('(prefers-reduced-motion:reduce)').matches)return draw(svg,o,step,step===2?1:0);
  const t0=performance.now();(function tick(now){const u=Math.min(1,Math.max(0,(now-t0)/900));draw(svg,o,2,u);if(u<1)anim.set(svg,requestAnimationFrame(tick))})(t0)}}
})();
