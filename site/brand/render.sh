#!/bin/sh
# Render the PNG assets that social sites and iOS need from the SVG sources, with headless
# Chrome. Run from anywhere after build_marks.py:
#
#     sh site/brand/render.sh          # share cards and touch icons
#     sh site/brand/render.sh cards    # share cards only
#     sh site/brand/render.sh icons    # touch icons only
#
# Cards: og.png (1200x630) into each site's assets/, and og-<page>.png for each guide page in the
# loop below into makoto-lang.org/assets/, with the headline and subline in cards/og.html.
# Icons: apple-touch-icon.png (180x180) into each site's assets/. The cards load their fonts
# from Google Fonts, so rendering them needs the network.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
site=$(dirname "$here")
chrome=${CHROME:-"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"}
what=${1:-all}
profile=$(mktemp -d)
trap 'rm -rf "$profile"' EXIT

shot() { # url width height output
    "$chrome" --headless=new --disable-gpu --hide-scrollbars --force-device-scale-factor=1 \
        --user-data-dir="$profile" --no-first-run --virtual-time-budget=8000 \
        --window-size="$2,$3" --screenshot="$4" "$1" >/dev/null 2>&1 || true
    test -s "$4"
    echo "wrote ${4#"$site"/}"
}

if [ "$what" = all ] || [ "$what" = cards ]; then
    shot "file://$here/cards/og.html?site=makoto" 1200 630 "$site/makoto-lang.org/assets/og.png"
    shot "file://$here/cards/og.html?site=kamotsu" 1200 630 "$site/kamotsu.io/assets/og.png"
    for page in learn rust docs install makoto-learn errors language; do
        shot "file://$here/cards/og.html?site=makoto&page=$page" 1200 630 "$site/makoto-lang.org/assets/og-$page.png"
    done
fi
if [ "$what" = all ] || [ "$what" = icons ]; then
    shot "file://$here/cards/icon.html?mark=makoto-mark.svg" 180 180 "$site/makoto-lang.org/assets/apple-touch-icon.png"
    shot "file://$here/cards/icon.html?mark=kamotsu-mark.svg" 180 180 "$site/kamotsu.io/assets/apple-touch-icon.png"
fi
