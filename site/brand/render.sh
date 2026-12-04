#!/bin/sh
# Render the PNG assets that social sites and iOS need from the SVG sources, with headless
# Chrome. Run from anywhere after build_marks.py:
#
#     sh site/brand/render.sh
#
# Writes og.png (1200x630) and apple-touch-icon.png (180x180) into each site's assets/.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
site=$(dirname "$here")
chrome=${CHROME:-"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"}

shot() { # url width height output
    "$chrome" --headless=new --disable-gpu --hide-scrollbars --force-device-scale-factor=1 \
        --virtual-time-budget=8000 --window-size="$2,$3" --screenshot="$4" "$1" >/dev/null 2>&1 || true
    test -s "$4"
    echo "wrote ${4#"$site"/}"
}

shot "file://$here/cards/og.html?site=makoto" 1200 630 "$site/makoto-lang.org/assets/og.png"
shot "file://$here/cards/og.html?site=kamotsu" 1200 630 "$site/kamotsu.io/assets/og.png"
shot "file://$here/cards/icon.html?mark=makoto-mark.svg" 180 180 "$site/makoto-lang.org/assets/apple-touch-icon.png"
shot "file://$here/cards/icon.html?mark=kamotsu-mark.svg" 180 180 "$site/kamotsu.io/assets/apple-touch-icon.png"
