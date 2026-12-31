#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/count_sites
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid SVE count sites" err
}

jq -cn --arg mode harness -f "$here/../count_trials/fixture.jq" > trial
for mode in bindings catalog samples groups mutations; do
    jq -c --arg mode "$mode" -f "$here/fixture.jq" trial > "$mode"
done

# Canonical digests from the earlier call reader and signature checker.
"$checker" bindings bindings > calls
jq -cS . calls > canonical
test "$(shasum -a 256 canonical | cut -d' ' -f1)" = 52c7c4757d18952a14e4b4fde5878670e629af67b26f8709fbde2f425cde995f
jq -c '.[]' samples > examples
while IFS= read -r row; do
    printf '%s\n' "$row" > sample
    "$checker" target sample >> tables
    printf '\n' >> tables
done < examples
jq -csS . tables > canonical
test "$(shasum -a 256 canonical | cut -d' ' -f1)" = a11ae026eb9d6b84f009b69641c17c328277a2c71a78deca7c8e0f467c16a5d3
"$checker" catalog catalog > names
jq -se '.[0]==(.[1]|map(.target)|sort)' names canonical > /dev/null
"$checker" groups groups > distribution
jq -e 'length==10 and ([.[]]|add)==89600' distribution > /dev/null
"$checker" mutations mutations > edits
jq -e 'length==272 and ([.[]|select(.[1])]|length)==64' edits > /dev/null

for edit in '.[0]|.[5].imm|=.[1:]' '.[0]|.[4]|=reverse' '.[0]|.[7][0]="pred"' \
    '.[0]|.[5].esize=[7]' '.[-1]|.[5].d+=[16]'; do
    jq -c "$edit" samples > changed
    reject target changed
done
for edit in '.[1].complete[0]=false' '.[1].calls.decoder0[0]=9000' '.[4][0][0]=true' \
    '.[3][0]=.[3][1]' '.[3]|=.[1:]' '.[4]|=.[1:]' '.[4]|=map([.[0],0])' \
    '.[0][0].sizes=[4]' '.[2].decoder0.calls=[]' '.[3][0][2]="other"'; do
    jq -c "$edit" bindings > changed
    reject bindings changed
done
jq -c '.[-1][1]="different"' catalog > changed
reject catalog changed
jq -c '.[1][0]+=1' groups > changed
reject groups changed
jq -c '.[1][2]="missing edit"' mutations > changed
reject mutations changed
echo "Checked 64 signatures, 176 calls, 272 mutations, trial totals and 18 rejects."
