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
