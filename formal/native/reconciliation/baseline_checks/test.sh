#!/bin/sh
# Exercise the edit plans without an archived release or installed Lean.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/baseline_checks
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted a change to $reason" >&2
        exit 1
    fi
    grep -Fxq "$reason" "$dir/error"
    test ! -s "$dir/out"
}
golden() {
    expected=$1
    shift
    "$bin" "$@" >out
    test "$(digest out)" = "$expected"
}

cd "$dir"
# Minimal operand shapes exercise all paths, including an intervening
# ghost, nested statements, initial, final and singleton deletions.
tr -d ' \n' >core <<'JSON'
{"types":[
  {"Struct":{"fields":[{"name":"hi"}]}},
  {"Struct":{"fields":[0,0,0,0,{"ty":0}]}},0,
  {"Struct":{"fields":[0,{"ty":0}]}}
],"fns":[0,0,0,0,0,0,
  {"name":{"name":"record_one"},"requires":[],"ensures":[1,2],"body":[
    {"site":25,"kind":{"If":{"cond":0,"then_block":[
      {"site":46,"kind":{"Return":{"value":0}}}
    ],"else_block":[
      {"site":43,"kind":{"Call":{"args":[0,{"Value":0}]}}}
    ]}}},
    {"site":64,"kind":{"Assign":{"place":{"proj":[{"Field":0}]}}}}
  ]},
  {"name":{"name":"record_batch"},"params":[0,{"mode":0}],"locals":[0,{"ty":0}],"body":[
    {"site":36,"kind":{"Let":{"rv":{"Binary":{"rhs":0}}}}},
    {"site":38,"kind":{"While":{"head":[
      {"site":44,"kind":{"Let":{"rv":{"Binary":{"op":0}}}}}
    ],"body":[
      {"site":45,"kind":{"BoundsCheck":{"index":0}}},
      {"site":61,"kind":{"Call":{"callee":0,"args":[0,0,{"Value":0}]}}},
      {"site":70,"kind":{"Switch":{"arms":[{"body":[]},{"body":[
        {"site":80,"kind":{"Let":{"rv":{"Struct":{"fields":[0,0]}}}}}
      ]}]}}}
    ]}}},
    {"site":105,"kind":{"Assign":{"place":{"local":0}}}},
    {"site":118,"kind":{"Let":{"rv":{"Cast":{"arg":0}}}}}
  ]},0,0,0,0,0,
  {"name":{"name":"add_wide"},"ret":0,"body":[
    {"site":4,"kind":{"Let":{"rv":{"Binary":{"op":0}}}}},
    {"site":5,"kind":{"Ghost":0}},
    {"site":21,"kind":{"Let":{"rv":{"Binary":{"rhs":0}}}}}
  ]}
]}
JSON
golden 0e473b3d1bedfef2bcd61fff8d34f08384f8c1be3923b60f45251bb4fcbff664 project core
sed 's/"site":118/"site":105/' core >duplicate
sed 's/"index":0/"other":0/' core >missing
sed 's/"Field":0/"Field":3/' core >noop
for changed in duplicate missing noop; do
    reject 'invalid baseline control inputs' project "$changed"
done
# The interpreter gets its own controls, including the loaded column
# and cast mode erased in the previous minimal shape.
sed -e 's/"callee":0/"callee":{"Fn":6}/' -e 's/"Cast":{"arg":0}/"Cast":{"arg":0,"wrapping":false}/' \
    -e 's/"Binary":{"rhs":0}/"Binary":{"op":"Add","rhs":0}/g' \
    -e 's/{"site":61/{"site":46,"kind":{"Let":{"rv":{"Load":{"local":1}}}}},{"site":61/' \
    core >program
printf '[13,6,7]\n' >ids
golden b2d3d86fc645ffeec8912428e2c4cec9007017a846426355f9c887a81bbc63b9 translate program ids
printf '[13,7,6]\n' >wrong
reject 'invalid baseline control inputs' translate program wrong
reject 'invalid baseline control inputs' translate core ids
cat >expressions <<'JSON'
{"carryBoundary":"a","increment":"b","scheduled":"c","overflow":"d",
"lengthCap":"e","loopGuard":"f","columnOrder":"g","failureStatus":"h"}
JSON
golden 3daade3a05e6342a7f1604f0c32388adc632137684cd372b56c087d085913d93 examples expressions "$here/../CoreControls.lean.in"
sed 's/"carryBoundary"/"increment"/' expressions >missing
reject 'invalid baseline control inputs' examples missing "$here/../CoreControls.lean.in"

# Only the first occurrence changes. Pin canonical bytes, size, the
# reopened status, and both v1 digests of the edited contract.
printf 'if len > 65535\nif len > 65535\n' >module
printf 'pub code: u8, pub code: u8\n' >spec
printf '%s' '{"artifact":{"digest":"","size":0},"core":"","obligations":[{"id":"row#0","status":"proved"}]}' >receipt
golden 8812c008e6b7200df42a62f07da4e03731bc512d6f1962f26546e0bca36c5bfa release module spec core receipt
sed 's/"proved"/"open"/' receipt >open
sed 's/"ensures":\[1,2\]/"ensures":[]/' core >empty
reject 'invalid baseline control inputs' release module spec core open
reject 'invalid baseline control inputs' release module spec empty receipt
reject 'invalid baseline control inputs' release spec module core receipt

# Isolate the image patcher and source emitter. The archival driver
# supplies actual lifted expressions and checks the generated theorems.
dd if=/dev/zero of=image bs=728 count=1 2>/dev/null
golden 3fde3cf1a5ee5598fa307bf49233449aebec5e0abe54b0b2a31fd1622e892354 machine image
mkdir staged
"$bin" machine-stage image staged >plan
test "$(wc -l <plan)" -eq 28
test "$(wc -c <staged/edit-27)" -eq 728
if command -v jq >/dev/null; then
    jq -r 'to_entries[] | [.key,.value[0],.value[1]] | @tsv' out >labels
    cmp labels plan
    jq -r '.[]|.[2]|join(",")' out >expected
    while read -r i _; do
        od -An -v -tu1 "staged/edit-$i" | awk '{for(i=1;i<=NF;++i) {printf "%s%d",s,$i;s=","}} END {print ""}'
    done <plan >actual
    cmp expected actual
fi
reject 'invalid baseline control inputs' machine-stage image staged
dd if=image of=short bs=724 count=1 2>/dev/null
reject 'invalid baseline control inputs' machine short
printf '\376\003\100\371' | dd of=image conv=notrunc 2>/dev/null
reject 'invalid baseline control inputs' machine image
printf '[["start","step"]' >trees
for i in 1 2 3 4 5 6 7 8 9 10; do
    printf ',["start%s","step%s"]' "$i" "$i" >>trees
done
printf ']\n' >>trees
golden ca74fc8bf0449a2feb360da3ced65a312e3b1c326c5fd15b94e2306341a5d7f9 render trees "$here/../Controls.lean.in"
cp out machine-edits
sed 's/"step1"/null/' trees >malformed
reject 'invalid baseline control inputs' render malformed "$here/../Controls.lean.in"
printf '[]\n' >none
reject 'invalid baseline control inputs' render none "$here/../Controls.lean.in"
# The original independent grammar supplies the expected syntax. This
# modeled source receipt uses separate fixture pins and synthetic goals.
if command -v jq >/dev/null; then
    tree=sha256:dffba5e000c2b35f1daf5daa2783f551fdb7e104d195da1662f258d0c668a13d
    identity=sha256:b839fe70d3fb91407b90f9245bf5652258df1eb365cb5267ef0ba8e5e24a1c8a
    syntax=$here/syntax.json
    artifact=package/target/release/niue_fee_reconciliation
    receipt=$artifact.ofuda
    mkdir -p package/src package/target/release
    printf 'manifest' >package/Kamotsu.toml
    printf 'if len > 65535' >package/src/reconciliation.mkt
    printf 'proof' >package/src/reconciliation.proof.mkt
    printf 'pub code: u8' >package/src/reconciliation.spec.mkt
    gzip -dc "$here/../delta_rows/fixtures/scalar.json.gz" >scalar
    jq -cSj '.base' scalar >"$artifact"
    jq -cSj 'def goals($name; $n):
        [range($n) | {id:("reconciliation::"+$name+"#"+tostring),axioms:[],status:"proved"}];
        .obligations = (goals("add_wide";19) + goals("record_one";279)
            + goals("record_batch";276) + goals("other";270))' "$here/fixture.json" >"$receipt"
    test "$("$bin" syntax "$artifact" "$syntax")" = ok
    golden a633c00b74ce5e4199d41dab4e763ce9add1d301ab1cfb59fe9bea11878fda71 syntax-controls "$artifact" "$syntax"
    "$bin" source-tree package "$tree" >inventory
    jq -cSj '.sources' "$receipt" >expected
    cmp inventory expected
    reject 'reconciliation source tree changed' source-tree package "$identity"
    golden a67192ce3c066b891c166d1cd32cbabae6313841b7c8e97885cf3b4b6008efe9 source package "$syntax" "$tree" "$identity"
    reject 'baseline syntax changed' syntax "$artifact" "$here/fixture.json"
    reject 'reconciliation source tree changed' source package "$syntax" "$identity" "$tree"
    reject 'reconciliation Core changed' source package "$syntax" "$tree" "$tree"
    jq -cSj '.fns[7].params[0].local=false' "$artifact" >changed
    reject 'reconciliation record_batch parameters changed' syntax changed "$syntax"
    jq -cSj '.fns[6].body[0].site=.fns[6].body[2].site' "$artifact" >changed
    reject 'invalid baseline control inputs' syntax changed "$syntax"
    cp "$receipt" original
    jq -cSj '.obligations[1].id=.obligations[0].id' original >"$receipt"
    reject 'reconciliation unique goals changed' source package "$syntax" "$tree" "$identity"
    jq -cSj '.obligations[0].id="another#1"' original >"$receipt"
    reject 'reconciliation function goals changed' source package "$syntax" "$tree" "$identity"
    jq -cSj '.obligations[1].axioms=["extra"]' original >"$receipt"
    reject 'reconciliation reconciliation::add_wide#1 changed' source package "$syntax" "$tree" "$identity"
    cp original "$receipt"
    printf '\n' >>"$receipt"
    reject 'noncanonical Ofuda' source package "$syntax" "$tree" "$identity"

    # A postcondition edit must still pass the executable grammar and
    # fail the Core pin even after updating the artifact and Ofuda hashes.
    "$bin" release package/src/reconciliation.mkt package/src/reconciliation.spec.mkt "$artifact" original >changes
    jq -j '.open' changes >"$receipt"
    reject 'reconciliation reconciliation::add_wide#0 changed' source package "$syntax" "$tree" "$identity"
    jq -j '.artifact' changes >"$artifact"
    jq -j '.ofuda' changes >"$receipt"
    test "$("$bin" syntax "$artifact" "$syntax")" = ok
    reject 'reconciliation Core changed' source package "$syntax" "$tree" "$identity"
    for key in module spec; do
        case "$key" in
            module) path=package/src/reconciliation.mkt ;;
            spec) path=package/src/reconciliation.spec.mkt ;;
        esac
        cp "$path" saved
        jq -j ".$key" changes >"$path"
        reject 'reconciliation source tree changed' source package "$syntax" "$tree" "$identity"
        mv saved "$path"
    done
    echo 'Matched 234 statement deletions, 21 declaration and operand edits, and four release edits.'
    # Rebind each changed file in the manifest before testing the evidence
    # addresses. An unchanged manifest alone would only test tree hashing.
    root=$dir/input
    release=package/target/release/niue_fee_reconciliation
    mkdir -p "$root/package/src" "$root/$release.evidence" tools
    for file in main.rs selfcheck.rs oracles.rs timing.rs measure kernel.c kernel.o \
                measurement.log trials.csv package/Kamotsu.toml package/Kamotsu.lock \
                package/src/reconciliation.mkt package/src/reconciliation.proof.mkt \
                package/src/reconciliation.spec.mkt "$release"; do
        printf '%s\n' "$file" >"$root/$file"
    done
    printf 'trusted compiler\n' >tools/kamotsu
    printf 'trusted backend\n' >tools/makotoc
    printf 'makoto.evidence.v1\000witness' >framed
    key=$(digest framed)
    witness=$root/$release.evidence/$key
    printf witness >"$witness"
    printf '{"obligations":[{"evidence":"sha256:%s"}]}' "$key" >"$root/$release.ofuda"
    reindex() {
        (
            cd "$root"
            find . -type f ! -name manifest.json | while IFS= read -r name; do
                printf '%s\t%s\n' "${name#./}" "$(digest "$name")"
            done
        ) >files
        jq -nS --rawfile paths files --arg k "$(digest tools/kamotsu)" --arg m "$(digest tools/makotoc)" \
            '{files: ($paths | split("\n") | map(select(length > 0) | split("\t") | {key:.[0],value:.[1]}) | from_entries),
              format:1, commands:[["clang"],["rustc","thread_cpu"]], platform:"darwin", thread_cpu:true,
              versions:{}, exit:0, samples:120, tools:{kamotsu:$k,makotoc:$m}}' >"$root/manifest.json"
    }
    reindex
    jq -S '{drivers:(.files|with_entries(select(.key|endswith(".rs")))),thread:.commands,plain:[["clang"],["rustc"]]}' \
        "$root/manifest.json" >observer
    "$bin" inputs "$root" tools 1 observer >report
    jq -S . report >formatted
    cmp formatted "$root/manifest.json"
    reject 'unexpected package layout' inputs "$root" tools 2 observer
    printf '\n' >>"$root/manifest.json"
    reject 'noncanonical manifest' inputs "$root" tools 1 observer
    cp formatted "$root/manifest.json"
    printf 'changed' >"$witness"
    reject 'incomplete or changed archive' inputs "$root" tools 1 observer
    reindex
    reject "evidence digest mismatch $key" inputs "$root" tools 1 observer
    printf witness >"$witness"
    printf '{"obligations":[]}' >"$root/$release.ofuda"
    reindex
    reject 'Ofuda evidence inventory mismatch' inputs "$root" tools 1 observer
    echo 'Checked a retained benchmark package and five independent input changes.'
fi
# The carry proof is also the shared prefix of the two comparisons.
# Exercise both report shapes without a retained release or compiler.
root=$(CDPATH='' cd -- "$here/.." && pwd -P)
reason='invalid baseline control inputs'
"$bin" proof-pins "$root" . . >pins
grep -Eq '^sha256:[0-9a-f]{64} sha256:[0-9a-f]{64}$' pins
mkdir controls
awk 'BEGIN{for(i=0;i<17;++i)print i}' >controls/files
head -7 controls/files >controls/images
"$bin" archive-controls . controls >control-summary
grep -Fq '"archive_mutations": 17, "image_mutations": 7' control-summary
sed 's/^16$/0/' controls/files >duplicates
cp duplicates controls/files
reject "$reason" archive-controls . controls
for family in baseline baseline-edits carry mutations compare payment; do
    work=$dir/$family
    output=$work/build
    mkdir "$work" "$output" "$work/shared"
    printf '%s' "$family" >"$work/mode"
    for group in original carry payment; do
        part=$work/$group
        mkdir "$part"
        printf '%s' "$group" >"$part/body"
        hash=$(digest "$part/body")
        printf '{}' >"$part/shape"
        echo '{}' >"$part/manifest.json"
        printf '["start","step",{}]\nlinked %s\n' "$group" >"$part/emit"
        "$bin" proof-machine "$root" "$part" "$part" >"$part/stats"
        printf '{"sha256":"%s"}\nexecution %s\n' "$hash" "$group" >"$part/execution"
        printf '[]\ncontrols\n' >"$part/changes"
        printf 'module %s\n' "$group" >"$part/module"
        if [ "$group" = original ]; then
            cp "$part/module" "$part/first-module"
            cp "$part/linked" "$part/first-linked"
            echo 'adapter' >"$part/Wrapper"
        fi
        echo '{"expression":"test","start":"10"}' >"$part/adapter"
        echo '{"source":"calls","report":{"wrapper":"9"}}' >"$part/driver"
        reject "$reason" proof-driver "$root" . "$part"
        echo '{"source":"calls","report":{"wrapper":"10"}}' >"$part/driver"
        "$bin" proof-driver "$root" . "$part" >"$part/binding"
    done
    if [ "$family" = baseline-edits ]; then
        part=$work/original
        cp machine-edits "$part/machine-edits"
        echo '{}' >"$part/adapter-edits"
        echo '{}' >"$part/core-controls"
        head -17 plan | cut -f2 >"$part/rejected"
    fi
    "$bin" proof-stage "$root" "$work" "$output" >"$work/prior"
    cp "$work/names" "$work/order"
    case $family in
        baseline) count=13 ;;
        baseline-edits) count=14 ;;
        carry) count=11 ;;
        mutations) count=12 ;;
        compare) count=18 ;;
        payment) count=25; cat "$work/later" >>"$work/order" ;;
    esac
    test "$(wc -l <"$work/order")" -eq "$count"
    while IFS= read -r module; do
        test -s "$output/$module.lean"
        echo 'Lean test' >"$work/$module.version"
        printf '["%s"]\n' "$module" >"$work/$module.checked"
    done <"$work/order"
    if [ "$family" = baseline ] || [ "$family" = baseline-edits ]; then
        mkdir "$work/archive"
        for name in archive/manifest.json source timing source-edits time-edits archive-edits; do
            echo '{}' >"$work/$name"
        done
        echo '{"function_sha256":"wrong"}' >"$work/rebuild"
        reject "$reason" proof-report "$root" "$work" "$output"
        printf '{"function_sha256":"%s"}' "$(digest "$work/original/body")" >"$work/rebuild"
    elif [ "$family" != compare ]; then
        echo '{"rebuild":{"function_sha256":"different"}}' >"$work/replay"
        reject "$reason" proof-report "$root" "$work" "$output"
        case $family in payment) body=$work/payment/body ;; *) body=$work/carry/body ;; esac
        printf '{"rebuild":{"function_sha256":"%s"}}' "$(digest "$body")" >"$work/replay"
    fi
    "$bin" proof-report "$root" "$work" "$output" >report
    case $family in
        baseline|baseline-edits|carry|mutations) grep -q '"theorems":' report ;;
        compare|payment) grep -q '"modules":' report ;;
    esac
    echo 'other version' >"$work/Batch.version"
    reject "$reason" proof-report "$root" "$work" "$output"
    echo 'Lean test' >"$work/Batch.version"
    echo 'changed' >>"$output/Batch.lean"
    reject "$reason" proof-report "$root" "$work" "$output"
done
echo 'Checked the 13, 14, 11, 12, 18 and 25-module proofs, and changed adapters, bytes, versions and sources.'
echo 'baseline checks passed'
