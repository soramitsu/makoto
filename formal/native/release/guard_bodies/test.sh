#!/bin/sh
# Replay a protected SHA update, then use synthetic group envelopes to
# check the proof archive reader independently of Lean and a signed image.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/guard-bodies.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case "$#" in
    0)
        for name in guard_bodies guard_goals guard_writes; do
            mkdir "$tmp/$name"
            cp -R "$here/../$name/Kamotsu.toml" "$here/../$name/src" "$tmp/$name/"
            "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
        done
        bodies=$tmp/guard_bodies/target/debug/guard_bodies
        goals=$tmp/guard_goals/target/debug/guard_goals
        writes=$tmp/guard_writes/target/debug/guard_writes ;;
    3)
        absolute() (CDPATH='' cd -- "$(dirname "$1")" && printf '%s/%s\n' "$PWD" "$(basename "$1")")
        bodies=$(absolute "$1")
        goals=$(absolute "$2")
        writes=$(absolute "$3") ;;
    *) exit 2 ;;
esac
cd "$tmp"
hash() { shasum -a 256 "$1" | cut -d' ' -f1; }
reject() {
    if "$bodies" "$@" >partial 2>err || [ -s partial ]; then
        echo "accepted or emitted partial evidence for $*" >&2
        exit 1
    fi
    grep -q 'invalid guard body evidence' err
}
ln -s "$here/.." release
xxd -r -p "$here/code.hex" >code
cp code image
printf '{}' >core
echo '[[8,2096,0,236]]' >ranges
jq -c '{start:2096,slot,terminal,rows:[{start:2096,size:236}]}' "$here/entry.json" >observed
jq -c '{rows:[.entry]}' "$here/entry.json" >input
"$bodies" jobs >requests
read -r pc skip size metadata <requests
[ "$pc $skip $size" = "2096 0 59" ]
printf '%s' "$metadata" >request
"$goals" sequence request code release/guard_goals/GuardSequence.lean.inc >sequence-2096
"$bodies" scan >scan
jq -cSj '.rows[0]' scan >row
[ "$(hash row)" = 0cacf29f695eb0ac50f26908529139d67af9f8fa6b6220e473b779394dfa88a8 ]

jq -r '.[]|[.[0],.[2],.[3],.[4]]|@tsv' "$here/groups.json" >families
while read -r family report file key; do
    mkdir -p "guards/$family"
    if [ "$family" = update ]; then continue; fi
    printf 'import Flow\nexample : True := by trivial\n' >"guards/$family/$file"
    jq -n --arg i "$(hash image)" --arg key "$key" --arg v "$(hash "guards/$family/$file")" \
        '{image_sha256:$i,entries:[],($key):$v}' >"guards/$family/$report"
done <families

target=guards/update
jq -c '{updates:[{routine:.entry.name}],sites:.calls}' "$here/entry.json" >"$target/sha-guard.json"
"$bodies" updates >updates
read -r pc skip size metadata <updates
[ "$pc $skip $size" = "2096 0 59" ]
printf '%s' "$metadata" >request
src=release/guard_writes
"$writes" updates request code "$src/Guarded.lean.inc" "$src/Overlap.lean.inc" \
    "$src/Indexed.lean.inc" "$src/Wider.lean.inc" "$src/Context.lean.inc" "$src/Inventory.lean.inc" \
    "$src/Site.json.in" "$src/Update.json.in" "$src/Overlap.json.in" >update-2096
[ "$(hash update-2096)" = 3577466282c41956996abdbd9bb3123a581c2e07c1a1576ce3db7bc91b478d82 ]
jq -rj '.[0]' update-2096 >"$target/GuardShaAt2096.lean"
jq --arg i "$(hash image)" '{image_sha256:$i,updates:[.[2]],sites:.[1]}' update-2096 >"$target/sha-guard.json"
# Use the archived words directly. The light fixture omits the callee proofs.
od -An -tu4 -v code | tr -s ' ' '\n' | sed '/^$/d' | paste -sd, - >words
printf 'def code : Array Nat := #[%s]\n' "$(cat words)" >"$target/ShaLoansAt2096.lean"
loans() {
    jq -n --arg i "$(hash image)" --arg c "$(hash core)" --arg h "$(hash "$target/ShaLoansAt2096.lean")" \
        '{image_sha256:$i,sorted_core_json_sha256:$c,lean_sha256:{"ShaLoansAt2096.lean":$h}}' >"$target/composition.json"
}
loans
"$bodies" collect >collected
"$bodies" claims >records
jq -cSj '.groups[5][3][0]' records >record
[ "$(hash record)" = debbeced70f5abe02196c2bb79d5b0cbcc60aefc0e3d4b26eb89153086455696 ]

mv ranges saved
echo '[]' >ranges
reject collect
mv saved ranges
cp "$target/sha-guard.json" accepted
jq '.sites=[]' accepted >"$target/sha-guard.json"
reject updates
jq '.updates[0].context_bytes+=1' accepted >"$target/sha-guard.json"
reject collect
mv accepted "$target/sha-guard.json"
echo changed >>"$target/GuardShaAt2096.lean"
reject collect
jq -rj '.[0]' update-2096 >"$target/GuardShaAt2096.lean"
echo '{}' >"$target/composition.json"
reject collect
echo 'def code : Array Nat := #[0]' >"$target/ShaLoansAt2096.lean"
loans
reject collect
echo 'Checked independent update and inventory regeneration, eight group envelopes and six refusals'
