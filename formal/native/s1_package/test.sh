#!/bin/sh
# Archive-independent tests for dependency ordering and the canonical report.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
s1=$here/../../lean/audit/S1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$(sh "$s1/service_build.sh" s1_package "$work")
    if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(sh "$s1/service_build.sh" s1_calls "$work"); fi
    export S1_CALLS
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
reject() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
}
cd "$work"
mkdir tree logs
mkdir -p earlier/shared earlier/Count
printf 'import Lean\n' >earlier/shared/A.lean
printf 'import A\n' >earlier/Count/B.lean
cat >parent <<'EOF'
{"sources":{"shared/A":"f9d646b1e1b6498ec413286e9310c564c992f6fd6479ae9cc9e9cdd29058ab78","Count/B":"c47b9df594933e006adfde2bb2bd6d272fa3ef169b4c45876aea6ac26bdfb2fe","Other/B":"unused"}}
EOF
"$bin" parent parent earlier Count >joined
"$bin" digests joined >hashes
printf '%s' '{"A":"f9d646b1e1b6498ec413286e9310c564c992f6fd6479ae9cc9e9cdd29058ab78","B":"c47b9df594933e006adfde2bb2bd6d272fa3ef169b4c45876aea6ac26bdfb2fe"}' >expected
cmp hashes expected
reject parent parent earlier Missing
reject parent parent earlier ../other
cp earlier/Count/B.lean earlier/Count/A.lean
sed 's|Count/B|Count/A|' parent >shadow
reject parent shadow earlier Count
printf '%s\n' '-- change' >>earlier/shared/A.lean
reject parent parent earlier Count
printf '%s' '{"z":[2,"α"],"a":true}' >unordered
"$bin" encode unordered >encoded
cat >expected <<'EOF'
{
  "a": true,
  "z": [
    2,
    "\u03b1"
  ]
}
EOF
cmp encoded expected
printf '%s' '{"a":0,"\u0061":1}' >bad
reject encode bad
reject digests unordered
cat >sources <<'EOF'
{"Kernel.A":"import Lean\n-- \u03b1\n","Z":"import Kernel.A B\n","B":"import Std\n"}
EOF
"$bin" stage sources tree >layers
printf 'B Kernel.A\nZ\n' >expected
cmp layers expected
reject stage sources tree
mkdir -p cache/Kernel
cp tree/B.lean tree/Z.lean cache/
cp tree/Kernel/A.lean cache/Kernel/
for name in B Z Kernel/A; do : >"cache/$name.olean"; done
bash "$here/reuse.sh" "$work/tree" "$work/layers" "$work/cache"
for name in B Z Kernel/A; do test -L "tree/$name.olean"; rm "tree/$name.olean"; done
printf '%s\n' '-- changed' >>cache/B.lean
if bash "$here/reuse.sh" "$work/tree" "$work/layers" "$work/cache" >/dev/null 2>&1; then exit 1; fi
test ! -L tree/B.olean
printf 'Kernel.A\nKernel.A\n' >changed
"$bin" affected sources changed >dirty
printf 'Kernel.A\nZ\n' >expected
cmp dirty expected
printf 'Missing\n' >changed
reject affected sources changed
reject postorder sources changed
printf 'Z\nKernel.A\n' >roots
"$bin" postorder sources roots >ordered
printf 'Kernel.A\nB\nZ\n' >expected
cmp ordered expected
"$bin" closure sources roots >ordered
printf 'Z\nKernel.A\nB\n' >expected
cmp ordered expected
printf 'import Lean Init.Data A B A Std\n' >input
"$bin" imports input >names
printf 'A\nB\nA\n' >expected
cmp names expected
# An unselected module may refer to a parent outside this stage. A
# requested closure must still account for all of its own imports.
cat >part <<'EOF'
{"Z":"import P B\n","B":"import Init\n"}
EOF
mkdir additional pieces
printf 'Z\n' >chosen
reject closure part chosen
printf 'B\n' >chosen
"$bin" closure part chosen >ordered
cmp chosen ordered
reject stage part additional
"$bin" incremental part additional >added
printf 'B\nZ\n' >expected
cmp added expected
printf 'ok\n' >pieces/Z.log
reject transcript part additional pieces
: >pieces/B.log
"$bin" transcript part additional pieces >observed
printf '{"B":[],"Z":["ok"]}' >expected
cmp observed expected
echo changed >>additional/Z.lean
reject transcript part additional pieces
printf '{"A":"import B","B":"import A"}' >cycle
reject incremental cycle additional
# Resolve generated roots before checkout imports and preserve the
# depth-first order, even for shared or repeated prerequisites.
mkdir -p example/audit/S1 example/audit/NativeProof example/Kernel stage
printf 'import B Kernel.A\n' >stage/Root.lean
printf 'import Wrong\n' >example/audit/S1/Root.lean
printf 'import CoreJson Kernel.A\n' >example/audit/S1/B.lean
printf 'import Lean Std.Init\n' >example/audit/NativeProof/CoreJson.lean
printf 'import Init\n' >example/Kernel/A.lean
printf 'Root\nB\n' >entry
"$bin" collect entry example/audit/S1 stage >modules
printf 'CoreJson CoreJson.lean\nKernel.A Kernel/A.lean\nB B.lean\nRoot Root.lean\n' >expected
cmp expected modules
cmp stage/Kernel/A.lean example/Kernel/A.lean
"$bin" layers entry example/audit/S1 stage >layers
test "$(wc -l <layers)" -eq 3
test "$(sed -n '2p' layers)" = B
test "$(sed -n '3p' layers)" = Root
printf 'import Root\n' >stage/B.lean
reject collect entry example/audit/S1 stage
reject layers entry example/audit/S1 stage
printf 'import Unknown\n' >stage/B.lean
reject collect entry example/audit/S1 stage
printf '../Root\n' >entry
reject collect entry example/audit/S1 stage
printf '%s' '{"A":"","B":"import A","C":"import A B","D":"import C","E":""}' >graph
echo A >changed
"$bin" affected graph changed >dirty
printf 'A\nB\nC\nD\n' >expected
cmp dirty expected
printf '%s' '{"A":"import B","B":"import A"}' >cycle
reject affected cycle changed
reject postorder cycle changed
printf 'D\nB\nD\n' >roots
"$bin" postorder graph roots >ordered
printf 'A\nB\nC\nD\n' >expected
cmp ordered expected
printf 'proved \316\261\n' >logs/Kernel.A.log
printf 'b\nc\n' >logs/Z.log
: >logs/B.log
echo 'Audited 7 theorem declarations.' >logs/audit
: >logs/escape
echo null >logs/octet
echo null >logs/transfer
"$bin" audit sources tree logs Kernel >partial-report
jq -e '(.inputs|length)==3 and (.replay|keys)==["Kernel.A"] and (keys|length)==3' partial-report >/dev/null
"$bin" report sources tree logs >base
echo 'fc3738b11a625003134f5d43e88c32d96e57a89026d1626d57385fe0b0ed0fbd  base' | shasum -a 256 -c -
echo 'sha256:1111111111111111111111111111111111111111111111111111111111111111' >logs/escape
echo '{"core":"a","evidence":["b","c"]}' >logs/octet
echo '{"core":"d","counts":[1,2],"examples":[]}' >logs/transfer
echo vm >tree/DataPackageFilesVM.lean
echo 'transfer 10 20 8 8' >logs/transfer-run
"$bin" report sources tree logs >observed
echo '8b9e9cf5bb3c17d6f6f6ca20a585ff8a4f2f9f66c318c632a379029c2d44dd84  observed' | shasum -a 256 -c -
echo extra >>logs/transfer-run
reject report sources tree logs
echo 'transfer 10 20 8 8' >logs/transfer-run
echo 'another result' >>logs/audit
reject report sources tree logs
echo 'Audited 7 theorem declarations.' >logs/audit
echo changed >>tree/Kernel/A.lean
reject report sources tree logs
mkdir invalid
for doc in '{}' '{"A":"import B"}' '{"A":"import B","B":"import A"}' \
    '{"A":"import A"}' '{"./X":""}' '{"A..B":""}' '{"A.":""}' '{"../escaped":""}' \
    '{"A":"","\u0041":"other"}' '{"A":null}' '{"A":"import Std\n"}[]'; do
    printf %s "$doc" >changed
    reject stage changed invalid
done
test -z "$(ls -A invalid)"
test ! -e escaped.lean
for args in '--jobs 0' '--jobs 9' '--core lone' '--transfer lone' '--unknown x'; do
    # shellcheck disable=SC2086
    if sh "$s1/data_package.sh" --work unexpectedly-created $args >out 2>&1; then exit 1; fi
    test ! -e unexpectedly-created
done
# The recorded layer order comes from the prior TopologicalSorter run.
# Compare the actual import closure when the companion reader is available.
if [ -n "${S1_CALLS:-}" ]; then
    sh "$here/sources.sh" >current
    mkdir checked
    "$bin" stage current checked >live
    cmp "$here/layers.expected" live
    "$S1_CALLS" theorems "$here/roots" "$here/modules" "$here/targets" >proof
    echo 'ec0a703d9deab39d0e6ca992a2b3bfebda3b3343b0f744a7cdca0ade2ddde40a  proof' | shasum -a 256 -c -
fi
echo 'Checked package layers, optional observations, canonical reports and rejection controls.'
