{
  if (location.hostname === 'makoto-lang-org.vercel.app') {
    const command = document.getElementById('install-command');
    command.textContent = command.textContent.replace('https://makoto-lang.org/', location.origin + '/');
  }
  const platform = navigator.userAgentData?.platform || navigator.platform || '';
  const mobile = /Android|iPad|iPhone|iPod/.test(navigator.userAgent)
    || (platform === 'MacIntel' && navigator.maxTouchPoints > 1);
  let hint;
  if (!mobile) {
    if (/Win/i.test(platform)) hint = 'On Windows, run this in your WSL Linux terminal.';
    else if (/Mac/i.test(platform)) hint = 'On macOS, paste this into Terminal.';
    else if (/Linux/i.test(platform)) hint = 'On Linux, paste this into your terminal.';
  }
  if (hint) {
    for (const label of document.querySelectorAll('[data-platform-hint]')) {
      label.textContent = hint;
    }
  }

  const status = document.createElement('span');
  status.className = 'visually-hidden';
  status.setAttribute('role', 'status');
  document.body.append(status);

  for (const button of document.querySelectorAll('[data-copy]')) {
    const command = document.getElementById(button.dataset.copy);
    button.hidden = false;
    let restore;
    button.addEventListener('click', async () => {
      clearTimeout(restore);
      try {
        await navigator.clipboard.writeText(command.textContent);
        button.textContent = 'Copied';
        status.textContent = 'Copied to clipboard.';
      } catch {
        const range = document.createRange();
        range.selectNodeContents(command);
        const selection = window.getSelection();
        selection.removeAllRanges();
        selection.addRange(range);
        button.textContent = 'Selected';
        status.textContent = 'Command selected. Use your device’s Copy action.';
      }
      restore = setTimeout(() => {
        button.textContent = 'Copy';
        status.textContent = '';
      }, 2400);
    });
  }
}
