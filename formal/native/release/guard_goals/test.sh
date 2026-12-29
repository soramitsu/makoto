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

# A 30-word guarded routine and another with the opposite reload order.
cat > "$temp/routine.hex" <<'HEX'
ff0302d1fd7b07a9fdc3019189000090297d42f9290140f9a9831ff800e4006f
e00301ade00302ad490000f029211f91200540ade00700ad000500ade00741ad
000501ade00742ad000502ad1f3100f9a8835ff889000090297d42f9290140f9
3f0108eb81000054fd7b47a9ff030291c0035fd6f72b0094
HEX
xxd -r -p "$temp/routine.hex" > "$temp/code"
xxd -r -p > "$temp/depths" <<'HEX'
0000000080000000800000008000000080000000800000008000000080000000
8000000080000000800000008000000080000000800000008000000080000000
8000000080000000800000008000000080000000800000008000000080000000
800000008000000080000000800000000000000080000000
HEX
xxd -r -p > "$temp/reversed" <<'HEX'
ff8301d1fd7b05a9fd430191690000f0297d42f9290140f9a9831ff81f080071
400100541f040071a000005440010035490000d02921249109000014490000d0
2921259106000014490000d02921269103000014490000d029212791200540ad
e00700ad200541ade00701ade00740ad0081803c0181813ce00741ad0081823c
007d00290181833c00e4006f0081843c0081853c0081863c0081873c0081883c
0081893c00818a3c00818b3c1ffd0ca9680000f0087d42f9080140f9a9835ff8
1f0109eb81000054fd7b45a9ff830191c0035fd662280094
HEX
cat > "$temp/meta" <<'JSON'
{"start":1456,"index":0,"rows":[{"start":1456,"size":120,"symbol":"_mk_fn6"}],
 "imports":[46592],"probes":[],"terminal":46592,"slot":66808}
JSON
sequence=$here/GuardSequence.lean.inc
site=$here/GuardSite.json.in
controls=$here/GuardMutations.lean.inc
"$bin" canaries "$temp/meta" "$temp/code" "$temp/depths" "$sequence" "$site" "$controls" > "$temp/packet"
test "$(digest < "$temp/packet")" = af70b323c19a31a9eab714bd501210300416a0a0ab1bd8ad7d47ed0ecb9c5e1c
jq -e '.[3].direct_frame_store_instructions==3 and .[3].sites[0].frameDepth==16 and
       .[3].sites[0].fp_offset== -8 and .[3].sites[0].failure==1572 and .[3].mutation_checks==9' "$temp/packet" >/dev/null
"$bin" sequence "$temp/meta" "$temp/code" "$sequence" > "$temp/forward"
test "$(digest < "$temp/forward")" = 4d032d945c61be0055b894e65eccad02b93de76bcf9cf240711df8757ee04394
jq '.start=5028 | .index=15' "$temp/meta" > "$temp/change"
"$bin" sequence "$temp/change" "$temp/reversed" "$sequence" > "$temp/opposite"
test "$(digest < "$temp/opposite")" = ca9645c016f7837c065bdc48fff15689b1cfe6dc29cbda4a25c2be4162e47df8
for change in '.start+=4' '.rows[0].size-=4' '.terminal+=4' '.slot+=8'; do
    jq "$change" "$temp/meta" > "$temp/change"
    reject canaries "$temp/change" "$temp/code" "$temp/depths" "$sequence" "$site" "$controls"
done
for edit in 's/fdc30191/1f2003d5/' 's/297d42f9/297942f9/' 's/a9831ff8/1f2003d5/' \
            's/a8835ff8/a9835ff8/' 's/81000054/80000054/' 's/f72b0094/f82b0094/'; do
    sed "$edit" "$temp/routine.hex" | xxd -r -p > "$temp/change"
    reject canaries "$temp/meta" "$temp/change" "$temp/depths" "$sequence" "$site" "$controls"
    reject sequence "$temp/meta" "$temp/change" "$sequence"
done
echo 'Matched both guard load orders, nine Lean mutation controls and sixteen refusals.'

if [ "${GUARD_GOALS_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    cp "$here/../../Flow.lean" Flow.lean
    { echo 'import Flow'; cat "$here/../guards.lean.inc"; } > GuardModel.lean
    jq -jr '.[0]' packet > GuardSequences.lean
    cat opposite >> GuardSequences.lean
    jq -jr '.[1][0]' packet > GuardEdges0.lean
    jq -jr '.[2]' packet > GuardMutations.lean
    export LEAN_PATH=$temp
    for name in Flow GuardModel GuardSequences GuardEdges0 GuardMutations; do
        lean -j1 -DwarningAsError=true -R . -o "$name.olean" "$name.lean"
        leanchecker "$name"
    done
fi
