'use strict';
{
  const group = document.querySelector('.lattice .picks');
  const status = document.getElementById('kernel-result');
  const labels = {
    0: 'With no generators the kernel is the whole group. None of the three path families is generated.',
    1: 'The common kernel is ker x. Only the path family for x is generated.',
    2: 'The common kernel is ker y. Only the path family for y is generated.',
    4: 'The common kernel is ker (x + y). Only the path family for x + y is generated.',
    7: 'The common kernel is zero. All three path families are generated.'
  };
  function update() {
    let mask = 0;
    for (const b of group.querySelectorAll('[aria-pressed="true"]')) mask |= Number(b.dataset.mask);
    const current = Object.hasOwn(labels, mask) ? mask : 7;
    for (const key of Object.keys(labels)) {
      const node = document.getElementById('ker' + key);
      const active = Number(key) === current;
      node.classList.toggle('chosen', active);
      node.classList.toggle('empty', !active);
      node.setAttribute('r', active ? 7 : 5);
    }
    status.textContent = labels[current];
  }
  for (const button of group.querySelectorAll('button')) {
    button.addEventListener('click', () => {
      button.setAttribute('aria-pressed', String(button.getAttribute('aria-pressed') !== 'true'));
      update();
    });
  }
  update();
  group.hidden = false;
}
