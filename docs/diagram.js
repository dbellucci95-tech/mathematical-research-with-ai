const controls = document.querySelector('.switch');
if (controls) {
  controls.hidden = false;
  let active = 3;
  for (const button of controls.querySelectorAll('button')) {
    button.addEventListener('click', () => {
      active = (active + Number(button.dataset.move) + 3) % 4 + 1;
      document.querySelectorAll('[data-step]').forEach(g => g.classList.toggle('active', Number(g.dataset.step) === active));
      document.querySelectorAll('[data-k]').forEach(v => v.classList.toggle('empty', Number(v.dataset.k) > active));
      document.getElementById('caption').innerHTML = 'Filled vertices neighbour <i>y' + '₁₂₃₄'[active - 1] + '</i> in <i>G₅</i>.';
    });
  }
}
