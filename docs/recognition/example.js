'use strict';
for (const figure of document.querySelectorAll('.exchange')) {
  const controls = figure.querySelector('[role=group]');
  const choices = controls.querySelectorAll('button');
  const paths = figure.querySelectorAll('g[data-origin]');
  function choose(value) {
    for (const button of choices) {
      button.setAttribute('aria-pressed', String(button.dataset.choice === value));
    }
    for (const group of paths) {
      group.classList.toggle('selected', group.dataset.origin === value);
    }
    const image = value === 'a' ? 'b' : 'a';
    figure.querySelector('[role=status]').textContent =
      'The symmetry sends ' + value + ' to ' + image + '. Neither witness stays fixed.';
  }
  for (const button of choices) {
    button.addEventListener('click', () => choose(button.dataset.choice));
  }
  choose('a');
  controls.hidden = false;
}
