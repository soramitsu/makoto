#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/guard_goals
else
    bin=$1
fi

digest() {
    shasum -a 256 | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/errors"; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    test ! -s "$temp/rejected"
}

# The two guarded functions appear in the reverse order in the linked
# epilogue table. Expected module hashes are from the Python generators.
cat > "$temp/rows" <<'JSON'
{
 "flow":{"image_sha256":"i","entries":53,"guard_contracts_sha256":"n","proof_sha256":"p"},
 "proof_sha256":"p","normal_sha256":"n",
 "normal":{"image_sha256":"i","assumptions":["test"],"entries":[
    {"name":"module::frame","check":512,"model":"GuardNormal0","sha256":"f","theorems":["checkedNormal0_0"]},
    {"name":"module::units","check":592,"model":"GuardNormal1","sha256":"u","theorems":["checkedNormal1_0","checkedNormal1_1"]}
 ]},
 "reload":{"image_sha256":"i","entries":[{"name":"module::units"},{"name":"module::frame"}]},
 "linked":{"image_sha256":"i","flow_sha256":"p","proof_sha256":"l"},
 "linked_sha256":"l","sources":{"GuardNormal0":"f","GuardNormal1":"u"},
 "groups":[{"image_sha256":"i","entries":[{"name":"module::frame"}]},
           {"image_sha256":"i","updates":[{"routine":"module::units"}]}]
}
JSON
"$bin" linked "$temp/rows" > "$temp/link"
expected=cba8a8eac24440b043ed7b40e5a65c39e7ad704dc89f12c84048943deb705d02
test "$(jq -jr .source "$temp/link" | digest)" = "$expected"
jq -e --arg hash "$expected" '.report.proof_sha256 == $hash and .report.guard_words == 12' "$temp/link" >/dev/null
"$bin" typed "$temp/rows" > "$temp/typed"
test "$(jq -jr '.jobs[0][3]' "$temp/typed" | digest)" = f33609d246413345043b8cfe6e2ea8835a1050114c543c087f6715ae3c9a8f6d
test "$(jq -jr '.jobs[1][3]' "$temp/typed" | digest)" = ab5dc24df8bafd1fc7ea14cc54f41514a2edace2c2d54ecf998daf14ede654fe
jq -e '.report.typed_variants == 3 and .report.entries["module::units"].check == 592' "$temp/typed" >/dev/null
for change in '.normal_sha256="bad"' '.proof_sha256="bad"' '.reload.image_sha256="bad"' \
              '.reload.entries[1]=.reload.entries[0]'; do
    jq "$change" "$temp/rows" > "$temp/change"
    reject linked "$temp/change"
    reject typed "$temp/change"
done
for change in '.sources.GuardNormal0="bad"' '.linked_sha256="bad"' '.groups[1].updates=[]' \
              '.groups[0].image_sha256="bad"' '.normal.entries[0].theorems=["bad label"]'; do
    jq "$change" "$temp/rows" > "$temp/change"
    reject typed "$temp/change"
done
echo "Linked and typed guard goals passed"

# One protected entry from each family. Instruction observations come
# from the release image. Body records exercise the theorem interfaces.
jq '.expected = [.rows[].name] | del(.groups)' "$here/body-observations.json" > "$temp/obs"
base=$here/../guard_indirect_reload.lean.inc
"$bin" reload "$temp/obs" "$base" > "$temp/reloads"
expected=39a164e4b87e6336945187af5ea45ff753098ea4e0d922e576b9047896dfb374
test "$(jq -jr .source "$temp/reloads" | digest)" = "$expected"
jq -e --arg hash "$expected" '.report.source_sha256 == $hash and (.report.entries | length == 8)' "$temp/reloads" >/dev/null
jq '.expected |= .[1:]' "$temp/obs" > "$temp/change"
reject reload "$temp/change" "$base"
jq '.rows[0].site.fp_offset = 1' "$temp/obs" > "$temp/change"
reject reload "$temp/change" "$base"
jq --slurpfile saved "$temp/reloads" '.reload = $saved[0].report' "$here/body-observations.json" > "$temp/obs"
"$bin" normal "$temp/obs" > "$temp/normal"
test "$(jq -jr '.jobs[][1]' "$temp/normal" | digest)" = 400f5f8d8e418b628fd22b3ee27f359248ee4673640f1dd704f3f5c0b79226a9
jq -e '[.report.entries[].theorems[]] | length == 18' "$temp/normal" >/dev/null
for change in '.reload.image_sha256="bad"' '.reload.entries[0].save=0' \
              '.groups[0][1].entries=[]' '.groups[-1][1].sites=[]' \
              '.groups[-1][1].sites[0].caller_stack_bytes=0'; do
    jq "$change" "$temp/obs" > "$temp/change"
    reject normal "$temp/change"
done
echo "Reload and normal guard goals passed"
