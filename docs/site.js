/* Small screens: thin top bar with a Menu button; the bar hides while scrolling down and returns on scroll up. */
(()=>{const n=document.getElementById('sitenav');if(!n)return;const inn=n.querySelector('.in');if(!inn)return;
 const cur=n.querySelector('a[aria-current]');
 const b=document.createElement('button');b.id='navtog';b.type='button';b.setAttribute('aria-expanded','false');b.setAttribute('aria-label','Site menu');
 const lab=cur&&!cur.classList.contains('home')?cur.textContent:'';
 const paint=()=>{const o=n.classList.contains('open');b.innerHTML=(lab&&!o?'<span class="cur">'+lab+'</span>':'')+'<span class="ic">'+(o?'Close ✕':'Menu ☰')+'</span>';b.setAttribute('aria-expanded',o)};
 paint();inn.appendChild(b);
 const fire=()=>dispatchEvent(new Event('resize'));
 b.onclick=()=>{n.classList.toggle('open');n.classList.remove('hid');paint();fire()};
 const mq=matchMedia('(max-width:700px)');let last=scrollY;
 addEventListener('scroll',()=>{const y=scrollY;
  if(!mq.matches||n.classList.contains('open')){if(n.classList.contains('hid')){n.classList.remove('hid');fire()}last=y;return}
  if(y>last+6&&y>80){if(!n.classList.contains('hid')){n.classList.add('hid');fire()}}
  else if(y<last-6&&n.classList.contains('hid')){n.classList.remove('hid');fire()}
  last=y},{passive:true});
 mq.addEventListener&&mq.addEventListener('change',()=>{n.classList.remove('open','hid');paint();fire()});
 window.navShownH=()=>n.classList.contains('hid')?0:n.offsetHeight;
})();

(function(){function lab(){document.querySelectorAll('table.mstack').forEach(function(t){var hr=t.querySelector('thead tr')||t.querySelector('tr');if(!hr)return;if(!t.tHead)hr.classList.add('hdr');var h=[].map.call(hr.children,function(c){return c.textContent.trim()});
t.querySelectorAll('tbody tr').forEach(function(r){if(r===hr)return;[].forEach.call(r.children,function(c,i){if(h[i]&&!c.hasAttribute('data-l'))c.setAttribute('data-l',h[i])})})})}
if(document.readyState!=='loading')setTimeout(lab,0);else document.addEventListener('DOMContentLoaded',function(){setTimeout(lab,0)});
window.addEventListener('load',function(){setTimeout(lab,300)});window.mstackLabel=lab;})();

/* contact email: assembled only when pressed */
document.addEventListener('click',function(ev){var b=ev.target.closest&&ev.target.closest('#showmail');if(!b)return;var e=['Jeff','Patti'].join('')+'@'+['gmail','com'].join('.'),a=document.createElement('a');a.href='mailto:'+e;a.textContent=e;var o=document.getElementById('mailout');if(o)o.appendChild(a);b.remove();});

/* five seconds of confetti in the map colors, bursting from the solved map */
function confetti(from){
 if(matchMedia('(prefers-reduced-motion: reduce)').matches)return;
 from.classList.remove('pop');void from.getBoundingClientRect();from.classList.add('pop');
 const c=document.createElement('canvas'),x=c.getContext('2d'),W=c.width=innerWidth,H=c.height=innerHeight,cs=getComputedStyle(document.documentElement);
 c.className='confetti';c.setAttribute('aria-hidden','true');c.style.cssText='position:fixed;inset:0;width:100%;height:100%;pointer-events:none;z-index:99';document.body.appendChild(c);
 const cols=['--k0','--k1','--k2','--k3'].map(v=>cs.getPropertyValue(v).trim()),r=from.getBoundingClientRect(),ox=r.left+r.width/2,oy=Math.min(H*.8,Math.max(H*.2,r.top+r.height/2));
 const bits=Array.from({length:160},()=>{const a=Math.random()*Math.PI*2,s=3+Math.random()*5;return{x:ox,y:oy,vx:Math.cos(a)*s,vy:Math.sin(a)*s-3,w:6+Math.random()*7,h:4+Math.random()*5,r:Math.random()*6,vr:(Math.random()-.5)*.15,c:cols[Math.random()*4|0]}});
 const t0=performance.now();let last=t0;
 const step=now=>{const k=Math.min(3,Math.max(0,now-last)/16.7),t=now-t0;last=now;x.clearRect(0,0,W,H);
  for(const b of bits){b.vy+=.09*k;b.vx*=Math.pow(.993,k);b.x+=b.vx*k;b.y+=b.vy*k;b.r+=b.vr*k;x.save();x.translate(b.x,b.y);x.rotate(b.r);x.globalAlpha=Math.max(0,Math.min(1,(5000-t)/1200));x.fillStyle=b.c;x.fillRect(-b.w/2,-b.h/2,b.w,b.h);x.restore()}
  if(t<5000)requestAnimationFrame(step);else c.remove()};
 requestAnimationFrame(step)}
