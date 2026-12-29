#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/receipt_checks
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}
# The expected source and interface identifiers and both authorizing
# digests were computed independently of the native implementation.
ref=$here/reference.json
jq -j '.files["src/codec.spec.mkt"]' "$ref" > codec
jq -j '.files["src/wire.spec.mkt"]' "$ref" > wire
jq -j .image "$ref" > image
jq -cj .ofuda "$ref" > doc
jq -cj .output "$ref" > result
jq '.request + {paths: {"src/wire.spec.mkt":0,"src/codec.spec.mkt":1}}' "$ref" > request
jq -cjS '.ofuda | {interfaces,sources:.sources.files}' "$ref" > expected
"$bin" records request wire codec > actual
cmp actual expected
"$bin" bind request doc image wire codec > actual
cmp actual result
"$bin" controls request doc image wire codec > actual
cmp actual result
printf 'altered' > bad-image
refuse controls request doc bad-image wire codec
"$bin" seals request doc wire codec > actual
test "$(cat actual)" = true
jq '.sources.files |= [{role:"module",path:"src/codec.mkt",digest:"body"}] + .' doc > mixed
"$bin" seals request mixed wire codec > actual
test "$(cat actual)" = true

for edit in 'del(.edition)' 'del(.sources)' 'del(.interfaces)' '.edition=2027' '.edition="2026"' \
            '.sources={}' '.sources=null' '.sources.files=null' '.interfaces=null' \
            '.sources.files[0].role="module"' '.sources.files[1].path="src/wire.mkt"' \
            '.sources.files += [(.sources.files[0] | .path="src/other.mkt")]' \
            '.sources.files += [(.sources.files[1] | .role="module")]' \
            '.sources.files[1]={role:"module"}' '.sources.files[1]={role:"module",path:null}' \
            '.interfaces[0].module="wire"' '.interfaces[1].module="codec"'; do
    jq "$edit" doc > bad
    refuse seals request bad wire codec
done
for field in .sources.files .interfaces; do
    for edit in '[]' '.[0:1]' '.[1:2]' '[.[0],.[0]]' '.+[.[1]]' 'reverse' \
                '.[0].digest=.[1].digest' '.[1].extra=true'; do
        jq "$field |= ($edit)" doc > bad
        refuse seals request bad wire codec
    done
done
for data in '// codec\n' '// codec\r\n\r\n' '// changed\n\n' ''; do
    printf '%b' "$data" > stale
    refuse seals request doc wire stale
done
jq 'del(.paths["src/codec.spec.mkt"])' request > one
refuse seals one doc wire
refuse seals request doc wire
printf '// another checkout\n' > changed
"$bin" records request changed codec > resealed
# The variables below belong to jq.
# shellcheck disable=SC2016
for update in '.sources.files=$s.sources' '.interfaces=$s.interfaces' \
              '.sources.files=$s.sources | .interfaces=$s.interfaces'; do
    jq --slurpfile rows resealed ". as \$doc | \$rows[0] as \$s | \$doc | $update" doc > bad
    refuse seals request bad wire codec
done
for edit in 'del(.verdict.reviewed)' '.verdict.reviewed=true' '.verdict.reviewed=0' \
            '.verdict.extra=false' '.verdict.policy="other"' '.verdict.kind="build"' \
            '.verdict.outcome="rejected"' '.verdict.schema="other"' '.arch="x86_64"' '.count=0'; do
    jq "$edit" request > bad
    refuse bind bad doc image wire codec
done
refuse bind request mixed image wire codec
refuse bind request doc changed wire codec

# Bind the digest of each edited Ofuda independently to reach the inner gates.
for edit in '.codegen.target="x86_64-pc-windows-msvc"' '.codegen.evidence_kind="trusted"' \
            '.codegen.reproducible=1' '.codegen.recipe.id="cc-windows-x86_64/1"' \
            '.artifact.digest="other"' '.artifact.size+=1' '.stage="S1"' \
            '.package_policy.verdict="fail"' '.package.kind="lib"' '.package.name="wire"' \
            '.entry_points=[]' '.environment|=reverse' '.toolchain.saniwa_profile="saniwa/0.1"' \
            '.assumptions=[1]' '.obligations=[]' '.obligations[0].status="assumed"' \
            '.obligations[0].axioms=["extra"]' '.summary.open=1' '.summary.proved=true' \
            '.summary.extra=0' '.sources.files|=reverse' '.interfaces|=reverse'; do
    jq -cj "$edit" doc > bad
    pin=$({ printf 'makoto.ofuda.v1\0'; cat bad; } | shasum -a 256 | cut -d' ' -f1)
    jq --arg pin "sha256:$pin" '.verdict.ofuda=$pin' request > updated
    refuse bind updated bad image wire codec
    refuse controls updated bad image wire codec
    grep -Eq 'release target|environment|sealed specifications' log
done
printf '%s' '{"core":"id","status":1}' > run
cat > messages <<'EOF'
{"kind":"status","component":"Makotoc","message":"front end checked package (S0; Core id)"}
{"kind":"run","unknown_checks":0,"exit_status":1}
EOF
test "$("$bin" reference run messages)" = true
for edit in '.[0:1]' '.[1:2]' '.+[.[0]]' '.+[.[1]]' '.+[{kind:"diagnostic"}]' \
            '.[0].message|=sub("id";"other")' '.[1].unknown_checks=1' '.[1].exit_status=2'; do
    jq -sc "($edit)[]" messages > bad
    refuse reference run bad
done
echo 'Checked Windows seal order, exact verdict, release inputs, proof counts and interpreter transcript.'

sh "$here/packets.sh" "$bin"
