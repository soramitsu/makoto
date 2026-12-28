#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/parse-paths.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then
    exe=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    exe=$tmp/target/debug/parse_paths
fi
cd "$tmp"
# This synthetic graph tests the renderer. Lean checks the actual linked
# instructions in the --parse run. The scan node subsumes six instructions.
echo '000000004c1540380000000000000000800000000000000000000000000000000000000000000000' | xxd -r -p > raw
printf 'theorem literalCase : True := by trivial\n' > loans
jq -cn '{start:16,utf:88,prefix:92,graph:[
    ["choose",[20,44]],
    (range(0;6)|["next",[]]),
    ["call",[88,48]],["call",[92,52]],["return",[]]
]}' > trace

project() {
    "$exe" "$1" "$2" loans "$here/../../core_axioms.lean.inc" "$here/Arguments.lean.inc" \
        "$here/../scan_bytes.lean.inc" "$here/../literal_parse_progress.lean.inc" "$here/Progress.lean.inc"
}
project trace raw > packet
jq -e '.[2:]==[20,[[44,88],[48,92]]]' packet >/dev/null
jq -j '.[0]' packet > ParseArguments.lean
jq -j '.[1]' packet > ParseProgress.lean
shasum -a 256 -c <<'SUMS'
386578292196223063ee16c44a89181066bb959460568aa6c624dada066b2a35  ParseArguments.lean
59659bc30026ae61f1cdfc9242f9f858598bed1305a69bf0eba6886a5c1be1da  ParseProgress.lean
SUMS

reject() {
    if "$@" > stdout 2> stderr || [ -s stdout ] ||
       ! grep -q 'invalid parser observations' stderr; then
        echo 'expected refusal without partial output' >&2
        exit 1
    fi
}
for change in '.graph[7][1][0]=92' '.graph[0]=["stop",[]]' '.graph[7][1][0]=100' \
              '.graph[7][1][1]=24' '.graph[9]=["next",[16]]' '.graph[0][1][0]=22' \
              'del(.graph[9])' '.graph[9]=["next",[56]]' '.graph[8]=["return",[]]'; do
    jq -c "$change" trace > changed
    reject project changed raw
done
head -c 39 raw > truncated
reject project trace truncated
jq -c '.graph[3]=["return",[]]' trace > changed
project changed raw | cmp packet -
echo 'Checked parser proof text, call sites, tag comparison, cycle and transfer controls.'

# The frame reader scans padding in four steps. The call positions come
# from independent observations of the reader's loads and argument loans.
echo '000000000a154038800000000000000000000000000000000000000000000000' | xxd -r -p > raw
printf 'theorem openReaderLoans : True := by trivial\n' > loans
jq -cn '{mode:"frame", start:16,header:88,helper:92,bound:15,header_site:36,helper_site:40,graph:[
    ["choose",[20,36]],
    (range(0;4)|["next",[]]),
    ["call",[88,40]],["call",[92,44]],["return",[]]
]}' > trace
frame() {
    "$exe" "$1" "$2" loans "$here/../../core_axioms.lean.inc" "$here/FrameArguments.lean.inc" \
        "$here/../scan_bytes.lean.inc" "$here/../frame_open_progress.lean.inc" "$here/Frame.lean.inc"
}
frame trace raw > packet
jq -e '.[2:]==[20,[[36,88],[40,92]],40]' packet >/dev/null
jq -j '.[0]' packet > FrameArguments.lean
jq -j '.[1]' packet > Frame.lean
shasum -a 256 -c <<'SUMS'
958bafc14fe8c2f054cd30341798dedeb0001388a1cfe4a925a655d8284aa43e  Frame.lean
43a35b253d83834b46173f89a136b8843d20bc8bb5d4bc4d449a2a684bd13329  FrameArguments.lean
SUMS
for change in '.mode="other"' '.helper_site=36' '.header_site=40' '.graph[5][1][0]=92' \
              '.graph[5][1][1]=28' '.graph[7]=["next",[20]]' 'del(.bound)'; do
    jq -c "$change" trace > changed
    reject frame changed raw
done
echo 'Checked reader proof text, padding exits, reader call sites and callee bound.'
