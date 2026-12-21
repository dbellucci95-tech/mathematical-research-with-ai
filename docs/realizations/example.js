'use strict';
for (const figure of document.querySelectorAll('.residues')) {
  const panel = figure.querySelector('[role=group]');
  const [count, size] = panel.querySelectorAll('select');
  const svg = figure.querySelector('svg');
  const row = svg.querySelector('g');
  const eq = svg.querySelector('text');
  const status = figure.querySelector('[role=status]');
  function add(tag, attrs) {
    const node = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [k,v] of Object.entries(attrs)) node.setAttribute(k, v);
    row.appendChild(node);
  }
  function show() {
    const s = Number(count.value), m = Number(size.value);
    const q = Math.floor(s/m), r = s%m;
    const groups = q + (r ? 1 : 0), gap = 9;
    const step = Math.min(37, (384 - (groups-1)*gap)/s);
    let x = (410 - s*step - (groups-1)*gap)/2;
    row.replaceChildren();
    for(let i=0;i<groups;i++) {
      const extra = i===q, n = extra ? r : m;
      add('rect', {x:x,y:14,width:n*step,height:48,rx:11,
        class:extra ? 'rembox':'groupbox'});
      for(let j=0;j<n;j++){
        add('circle',{cx:x+(j+0.5)*step,cy:38,r:7.8,class:extra ? 'rest':'full'});
      }
      x+=n*step+gap;
    }
    eq.textContent = s+' = '+q+' × '+m+' + '+r;
    svg.setAttribute('aria-label',s+' points in '+q+' full groups of '+m+' with '+r+' left over.');
    status.textContent = r===0 ?
      'Every group is complete. The constant point has a finite model.' :
      (r===1?'One point remains. ':r+' points remain. ')+'The constant point is finitely dominated but has no finite model.';
  }
  panel.addEventListener('change',show);
  show();
  panel.hidden = false;
}
