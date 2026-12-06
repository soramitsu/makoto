/* The install command and its platform hint. ui.js wires the copy buttons. */
{
  if (location.hostname === 'makoto-lang-org.vercel.app') {
    for (const command of document.querySelectorAll('[data-install-command]')) {
      const text = document.createTreeWalker(command, NodeFilter.SHOW_TEXT);
      for (let node; (node = text.nextNode());) node.data = node.data.replace('https://makoto-lang.org/', location.origin + '/');
    }
  }
  const platform = navigator.userAgentData?.platform || navigator.platform || '';
  const mobile = /Android|iPad|iPhone|iPod/.test(navigator.userAgent)
    || (platform === 'MacIntel' && navigator.maxTouchPoints > 1);
  // The page carries the no-script wording; a recognised desktop platform gets a shorter one.
  let hint;
  if (!mobile) {
    if (/Win/i.test(platform)) hint = 'Run this in a WSL terminal.';
    else if (/Mac/i.test(platform)) hint = 'Paste this into Terminal.';
    else if (/Linux/i.test(platform)) hint = 'Paste this into your terminal.';
  }
  if (hint) {
    for (const label of document.querySelectorAll('[data-platform-hint]')) {
      const tail = label.querySelector('[data-hint-keep]');
      label.textContent = hint + (tail ? ' ' : '');
      if (tail) label.append(tail);
    }
  }
}
