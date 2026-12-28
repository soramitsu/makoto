#!/bin/sh
# Frozen hashes come from the original independent integer and C generators.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/count_trials
else
    tool=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    if "$tool" "$@" >bad 2>error || [ -s bad ]; then
        echo "accepted changed $1" >&2
        exit 1
    fi
    grep -qx 'invalid SVE trial or exception record' error
}
for mode in cases harness; do
    jq -cn --arg mode "$mode" -f "$here/fixture.jq" >"$mode"
done
"$tool" cases cases >streams
test "$(shasum -a 256 streams | cut -d' ' -f1)" = e91124e238c88f600a35dd9594a6926d6bb7f0a1ab98ef904dbc1f455a62cecf
sh "$here/model.sh" harness >model
printf '/* reset interface */' >reset
set -- reset "$here/ABI.c.in" "$here/PRE.c.in" "$here/POST.c.in" "$here/TRAPS.c.in"
"$tool" harness harness model "$@" >driver
test "$(shasum -a 256 driver | cut -d' ' -f1)" = a5e03b03ea84ebd294a11d23859456654a62b35433ad3532811fd3a4c0af0faf
for name in zR30 zSP_EL0 zSP_EL3 'size_t len' zCheckSVEEnabled z_P z_Z \
        zCPTR_EL3_Type zZCR_EL3_Type throw_location current_exception 'unit zcount3(' \
        'enum kind_zexception' 'static void CREATE(zexception)'; do
    sed "s/$name/changed/g" model >changed
    reject harness harness changed "$@"
done
for edit in '.[1][0][8]=512' '.[1]|=.[1:]' '.[0][1].parameters[0][0]="unknown"'; do
    jq -c "$edit" harness >changed
    reject harness changed model "$@"
done
for edit in '.[0]|=.[1:]' '.[1][0][2][0][1]=1' '.[0][0].source="unknown"' \
        '.[1][0][2][0]=[999,999]' '.[0][0].sizes=[0]'; do
    jq -c "$edit" cases >changed
    reject cases changed
done
printf '\001\000\000\000\000\000\000\000\000\000\000\146\000\000\000\000' >row
dd if=/dev/zero bs=320 count=1 >>row 2>/dev/null
i=0
while [ "$i" -lt 65 ]; do
    cat row >>records
    i=$((i+1))
done
test "$("$tool" traps records)" = 65
reject traps row
i=0
while [ "$i" -lt 65 ]; do
    cp records changed
    printf '\000' | dd of=changed bs=1 seek=$((i*336)) conv=notrunc 2>/dev/null
    reject traps changed
    i=$((i+1))
done
echo "Matched 89,600 SVE inputs and results, the C driver and 65 exception records."
