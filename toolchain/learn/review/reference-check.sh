#!/bin/sh
# Recompute the review subject and the separate source inventory directly
# from fixture bytes. The only input from makoto-package is the seed lock.
# Usage: reference-check.sh HELPER DIRECTORY_WITH_MAKOTO_TOOLS
set -eu
[ "$#" -eq 2 ] || exit 2
helper=$1
package=$2/makoto-package
tools=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/review-reference.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

# The five digest domains use the same framing. The fixtures need
# no special escaping. jq -cjS gives canonical bytes with no newline.
digest() {
    { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } > "$tmp/hash-input"
    if command -v sha256sum >/dev/null; then hash=$(sha256sum < "$tmp/hash-input")
    elif command -v openssl >/dev/null; then
        hash=$(openssl dgst -sha256 < "$tmp/hash-input")
        hash=${hash##* }
    else hash=$(shasum -a 256 < "$tmp/hash-input")
    fi
    printf 'sha256:%s' "${hash%% *}"
}

# Each fixture declares its interface edges below, in dependency order.
# Do not infer these from the helper's results or from a text search.
interface() {
    mod=$1
    shift
    spec=$(jq -er --arg p "src/$mod.spec.mkt" '.[] | select(.path==$p) | .digest' "$tmp/files")
    : > "$tmp/uses"
    for dep in "$@"; do
        jq -ce --arg m "$dep" 'select(.module==$m) | {module,interface:.digest}' "$tmp/records" >> "$tmp/uses"
    done
    jq -scjS --arg spec "$spec" '{edition:"2027",$spec,uses:sort_by(.module)}' "$tmp/uses" > "$tmp/interface"
    id=$(digest interface "$tmp/interface")
    jq -nc --arg name "$mod" --arg digest "$id" '{module:$name,$digest}' >> "$tmp/records"
}

# Only a dependency's metadata is prefixed. Its module files are linked
# under src/ and the library's synthetic executable entry is absent.
add_package() {
    for file in "$1"/Kamotsu.toml "$1"/Kotowari.toml "$1"/src/*.mkt "$1"/proofs/*/*.proof; do
        if [ ! -f "$file" ]; then continue; fi
        name=${file#"$1"/}
        case $name in
            Kamotsu.toml) role=manifest; name=$2$name ;;
            Kotowari.toml) role=policy; name=$2$name ;;
            *.spec.mkt) role=spec ;;
            *.proof.mkt) role=proof ;;
            *.proof) role=script ;;
            *.mkt) role=module ;;
            *) exit 1 ;;
        esac
        id=$(digest source "$file")
        printf '%s %s %s\n' "$name" "$role" "$id" >> "$tmp/list"
    done
}

reference() {
    : > "$tmp/list"
    add_package "$dir" ''
    if [ "$1" = panel ]; then
        add_package "$tmp/common" 'dependencies/common/'
        for dep in low high; do add_package "${dir%/*}/$dep" "dependencies/$dep/"; done
    fi
    jq -RscjS 'split("\n")[:-1] | map(split(" ") | {path:.[0],role:.[1],digest:.[2]}) | sort_by(.path)' \
        "$tmp/list" > "$tmp/files"
    tree=$(digest source-tree "$tmp/files")
    : > "$tmp/records"
    case $1 in
        learned) interface tone; interface search ;;
        photometry) interface exposure; interface contrast; interface meter; interface calibration ;;
        bigcost) interface cost ;;
        evaluate_cases) interface sample ;;
        evaluate_wide) interface wide ;;
        readings) interface leaf; interface middle leaf; interface entry middle ;;
        panel) interface origin; interface zeta origin; interface alpha origin; interface screen zeta alpha ;;
        private_only) ;;
        *) exit 1 ;;
    esac
    jq -scjS 'sort_by(.module)' "$tmp/records" > "$tmp/interfaces"
    if [ "$3" = sealed ]; then
        # An explicit Kotowari starts from the strict package defaults.
        strict=false
        if [ -f "$dir/Kotowari.toml" ]; then strict=true; fi
        jq -ncjS --argjson n "$positive" --argjson strict "$strict" '{
            policy:1,minimum_stage:"S0",kernels:null,public_contracts_in_spec_files:true,
            positive_examples:$n,negative_examples:1,review_attestations:0,reviewers:null,
            capabilities:(if $strict then ["io"] else null end),rebuild:$strict,families:[],sequential_only:false,
            verified_dependencies:false,verified_codegen:false,empty_ledger:false,
            unproven_assumptions_requested:false
        }' > "$tmp/policy"
        policy=$(digest policy "$tmp/policy")
        jq -ncjS --arg package "$1" --arg language "$2" --arg policy "$policy" \
            --argjson grants "$grants" --argjson dependencies "$dependencies" --slurpfile api "$tmp/interfaces" '{
                schema:"makoto.specification-review.v1",edition:"2027",$language,$package,
                kind:"lib",interfaces:$api[0],$policy,$grants,$dependencies
            }' > "$tmp/subject"
        review=$(digest review "$tmp/subject")
    else
        printf null > "$tmp/subject"
        review=''
    fi
    jq -nS --arg sources "$tree" --slurpfile files "$tmp/files" --slurpfile api "$tmp/interfaces" \
        --arg pin "$review" --slurpfile subject "$tmp/subject" '{
            $sources,files:$files[0],interfaces:$api[0],subject:$subject[0],
            review_digest:(if $pin=="" then null else $pin end)
        }' > "$tmp/reference"
}

check() {
    dir=$1
    shift
    "$package" lock "$dir" > "$tmp/lock"
    reference "$@"
    "$helper" "$dir" "$tmp/lock" > "$tmp/raw"
    jq -sSe 'if length == 1 then .[0] else error("expected one report") end' "$tmp/raw" > "$tmp/result"
    diff -u "$tmp/reference" "$tmp/result"
    jq -r '[.sources[7:], (.review_digest[7:] // "-")] | join(":")' "$tmp/reference" > "$tmp/compact"
    "$helper" "$dir" "$tmp/lock" --identity > "$tmp/actual"
    diff -u "$tmp/compact" "$tmp/actual"
    # Evaluation may report an absent review. A fitting request must
    # match the sealed subject, never just the source inventory.
    if [ -n "$review" ]; then
        "$helper" "$dir" "$tmp/lock" --sealed "$review" > "$tmp/actual"
        diff -u "$tmp/compact" "$tmp/actual"
    else
        reject "$tmp/lock" --sealed
    fi
    reject "$tmp/lock" --sealed "$tree"
}

reject() {
    rc=0
    "$helper" "$dir" "$@" > "$tmp/raw" 2> "$tmp/error" || rc=$?
    if [ "$rc" -ne 1 ] || [ -s "$tmp/raw" ] || [ ! -s "$tmp/error" ]; then
        echo "expected clean refusal for $* (status $rc)" >&2
        exit 1
    fi
}

grants='[]'
dependencies='[]'
positive=1

# Reproduce the two published bodies independently of either learner.
# All four packages have the same sealed API and distinct inventories.
check_pair() {
    check "$dir" learned 0.1.0 sealed
    [ "$tree" = "sha256:$1" ]
    [ "$review" = sha256:592ba5619528dc72c9a71b0e7d5a95f763c5ccf37a0da9c14f7aea25076bc10b ]
}
base=$root/examples/learn
dir=$tmp/learned
mkdir "$dir"
cp -R "$base/src" "$base/Kamotsu.toml" "$dir/"
check_pair ddd43d4413578e629fac534d3fe98a8feb8e09fe42920cb814572e0d0cf6a203
sed 's|exact(x)|(x / 256) as u8|' "$base/src/tone.mkt" > "$dir/src/tone.mkt"
reject "$tmp/lock"
check_pair 19474cfd387417f6220d6a6a1105df639632d89199dcaa6013eee6b97c2fd50d
sed '/^pub fn lookup/,$d' "$base/src/search.mkt" > "$dir/src/search.mkt"
cat >> "$dir/src/search.mkt" <<'MKT'
pub fn lookup(data: &[u32], target: u32) -> Option<usize> {
    let k = (target / 1000) as usize;
    if k < data.len() && data[k] == target {
        // Let the original search choose between duplicates.
        if (k == 0 || data[k - 1] != target) && (k + 1 == data.len() || data[k + 1] != target) {
            return Some(k);
        }
    }
    binary_search(&data, target)
}
MKT
reject "$tmp/lock"
check_pair cb36198e4017c80d5b7d51119a47900963ae1db2907a88a011f395dc0dea386a
cp "$base/src/tone.mkt" "$dir/src/tone.mkt"
check_pair f3bdbb3fd5278bede299163fe13a41bbc294bd8ced2dd5dd36d05ac80dc90d0d

# The lookup pin covers the other module's specification too.
cp "$tmp/result" "$tmp/lookup"
printf '\n// Revised channel specification.\n' >> "$dir/src/tone.spec.mkt"
reject "$tmp/lock"
check "$dir" learned 0.1.0 sealed
jq -e --slurpfile old "$tmp/lookup" '
    .review_digest != $old[0].review_digest and .sources != $old[0].sources and
    .interfaces[0] == $old[0].interfaces[0] and .interfaces[1] != $old[0].interfaces[1]
' "$tmp/result" >/dev/null

check "$root/examples/learn-general" photometry 0.1.0 sealed
default_policy=$policy
cp -R "$root/examples/learn-general" "$tmp/sensor"
mkdir -p "$tmp/sensor/proofs/calibration"
echo '-- example' > "$tmp/sensor/proofs/calibration/@example8.proof"
check "$tmp/sensor" photometry 0.1.0 sealed
echo '-- out of range' > "$dir/proofs/calibration/@example9.proof"
reject "$tmp/lock"
check "$root/examples/learn-bigint" bigcost 0.2.0 sealed
check "$root/toolchain/learn/evaluate/cases/basic" evaluate_cases 0.1.0 sealed
check "$root/toolchain/learn/evaluate/cases/wide" evaluate_wide 0.1.0 sealed

# Declaration order differs from the canonical interface order.
dir="$tmp/chain"
mkdir -p "$dir/src"
cat > "$dir/Kamotsu.toml" <<'TOML'
[package]
name = "readings"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["leaf", "middle", "entry"]
TOML
cat > "$dir/src/leaf.mkt" <<'MKT'
pub fn read(x: u8) -> u8 { x }
MKT
cat > "$dir/src/leaf.spec.mkt" <<'MKT'
// A comment mentioning entry::show(x) cannot close the dependency cycle.
pub spec fn value(x: int) -> int { x }
pub fn read(x: u8) -> u8 ensures result == value(x as int);
MKT
cat > "$dir/src/middle.mkt" <<'MKT'
pub fn copy(x: u8) -> u8 { leaf::read(x) }
MKT
cat > "$dir/src/middle.spec.mkt" <<'MKT'
pub spec fn amount(x: int) -> int { leaf::value(x) }
pub fn copy(x: u8) -> u8 ensures result == amount(x as int);
MKT
cat > "$dir/src/entry.mkt" <<'MKT'
pub fn show(x: u8) -> u8 { middle::copy(x) }
MKT
cat > "$dir/src/entry.spec.mkt" <<'MKT'
pub fn show(x: u8) -> u8
    ensures result == middle::amount(x as int);
MKT

check "$dir" readings 0.1.0 sealed
cp "$tmp/result" "$tmp/baseline"
printf 'makoto-seed/1 sha256:00\n' > "$tmp/short"
reject "$tmp/short"
{ cat "$tmp/lock"; printf '\n'; } > "$tmp/extra"
reject "$tmp/extra"

# Neither a changed body nor a proof belongs to the approved API.
# Either change must invalidate a stale lock and change the inventory.
printf 'pub fn read(x: u8) -> u8 { let y = x; y }\n' > "$dir/src/leaf.mkt"
reject "$tmp/lock"
check "$dir" readings 0.1.0 sealed
jq -e --slurpfile old "$tmp/baseline" '
    .sources != $old[0].sources and .review_digest == $old[0].review_digest
' "$tmp/result" >/dev/null
printf 'lemma identity(x: int)\n    ensures x == x\n{}\n' > "$dir/src/leaf.proof.mkt"
reject "$tmp/lock"
check "$dir" readings 0.1.0 sealed
jq -e --slurpfile old "$tmp/baseline" '
    .review_digest == $old[0].review_digest and any(.files[]; .role=="proof")
' "$tmp/result" >/dev/null

# Script bytes are inventory inputs only. The seed omits them, so the
# helper must exclude orphans even if the existing source lock matches.
cp "$tmp/result" "$tmp/no-scripts"
cp "$tmp/lock" "$tmp/no-scripts-lock"
mkdir -p "$dir/proofs/leaf"
echo '-- script for a function' > "$dir/proofs/leaf/read.proof"
echo '-- script for a lemma' > "$dir/proofs/leaf/identity.proof"
echo 'ignored' > "$dir/proofs/leaf/README"
check "$dir" readings 0.1.0 sealed
cmp "$tmp/no-scripts-lock" "$tmp/lock"
jq -e --slurpfile old "$tmp/no-scripts" '
    .review_digest == $old[0].review_digest and .sources != $old[0].sources and
    ([.files[] | select(.role=="script")] | length) == 2
' "$tmp/result" >/dev/null
for orphan in leaf/missing.proof leaf/@example1.proof leaf/value.PROOF misplaced.proof; do
    echo 'invalid script' > "$dir/proofs/$orphan"
    reject "$tmp/lock"
    rm "$dir/proofs/$orphan"
done
ln -s read.proof "$dir/proofs/leaf/value.proof"
reject "$tmp/lock"
rm "$dir/proofs/leaf/value.proof"
ln -s leaf "$dir/proofs/alias"
reject "$tmp/lock"
rm "$dir/proofs/alias"

# Change only the leaf specification. Every interface in the chain moves.
printf '\n// Revise the leaf specification.\n' >> "$dir/src/leaf.spec.mkt"
reject "$tmp/lock"
check "$dir" readings 0.1.0 sealed
jq -e --slurpfile old "$tmp/baseline" '
    .interfaces as $new | .review_digest != $old[0].review_digest and
    all(range(3); . as $i | $old[0].interfaces[$i].digest != $new[$i].digest)
' "$tmp/result" >/dev/null

# The capability grant affects the review even though no function uses it.
cp "$tmp/result" "$tmp/before-grant"
printf '\n[capabilities]\nio = true\n' >> "$dir/Kamotsu.toml"
grants='["io"]'
reject "$tmp/lock"
check "$dir" readings 0.1.0 sealed
jq -e --slurpfile old "$tmp/before-grant" '
    .review_digest != $old[0].review_digest and .interfaces == $old[0].interfaces
' "$tmp/result" >/dev/null
cp "$tmp/result" "$tmp/granted"
cp "$tmp/lock" "$tmp/granted-lock"

# The seed lock omits Kotowari.toml. Its bytes still change the source
# inventory and its requirement changes the effective policy.
printf '[specification]\npositive_examples = 2\n' > "$dir/Kotowari.toml"
positive=2
check "$dir" readings 0.1.0 sealed
cmp "$tmp/granted-lock" "$tmp/lock"
extra_policy=$policy
jq -e --slurpfile old "$tmp/granted" '
    .sources != $old[0].sources and .review_digest != $old[0].review_digest and
    .interfaces == $old[0].interfaces and .subject.policy != $old[0].subject.policy
' "$tmp/result" >/dev/null

# Keep the source inventory when only some public functions are sealed,
# and when there is no public executable to approve at all.
printf '\npub fn other(x: u8) -> u8 { x }\n' >> "$dir/src/entry.mkt"
check "$dir" readings 0.1.0 unsealed
dir="$tmp/private"
mkdir -p "$dir/src"
sed 's/evaluate_wide/private_only/' "$root/toolchain/learn/evaluate/cases/wide/Kamotsu.toml" > "$dir/Kamotsu.toml"
printf 'fn cost(x: u8) -> u8 { x }\n' > "$dir/src/wide.mkt"
check "$dir" private_only 0.1.0 unsealed

# The diamond has one shared leaf, included once even though both
# direct suppliers import it. Module sets include transitive ownership.
make_lib() {
    mkdir -p "$tmp/$1/src"
    cat > "$tmp/$1/Kamotsu.toml" <<TOML
[package]
name = "$1"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[library]
modules = ["$2"]
TOML
}

make_lib common origin
make_lib low zeta
make_lib high alpha
make_lib panel screen
echo 'pub fn get(x: u8) -> u8 { x }' > "$tmp/common/src/origin.mkt"
cat > "$tmp/common/src/origin.spec.mkt" <<'MKT'
pub spec fn value(x: int) -> int { x }
pub fn get(x: u8) -> u8 ensures result == value(x as int);
MKT
for arm in low/zeta high/alpha; do
    lib=$tmp/${arm%/*}
    printf '[dependencies]\ncommon = { path = "../common" }\n' >> "$lib/Kamotsu.toml"
    echo 'pub fn get(x: u8) -> u8 { origin::get(x) }' > "$lib/src/${arm#*/}.mkt"
    cat > "$lib/src/${arm#*/}.spec.mkt" <<'MKT'
pub spec fn value(x: int) -> int { origin::value(x) }
pub fn get(x: u8) -> u8 ensures result == value(x as int);
MKT
done
printf '[capabilities]\nio = true\n' >> "$tmp/low/Kamotsu.toml"
dir="$tmp/panel"
cat >> "$dir/Kamotsu.toml" <<'TOML'
[dependencies]
low = { path = "../low" }
high = { path = "../high" }
TOML
cat > "$dir/src/screen.mkt" <<'MKT'
pub fn get(x: u8) -> u8 { zeta::get(alpha::get(x)) }
MKT
cat > "$dir/src/screen.spec.mkt" <<'MKT'
pub fn get(x: u8) -> u8
    ensures result == zeta::value(x as int)
    ensures result == alpha::value(x as int);
MKT

grants='[]'
positive=1
dependencies=$(jq -nc --arg policy "$default_policy" '[
    {package:"common", modules:["origin"], $policy, grants:[]},
    {package:"high", modules:["alpha","origin"], $policy, grants:[]},
    {package:"low", modules:["origin","zeta"], $policy, grants:["io"]}
]')
check "$dir" panel 0.1.0 sealed
mkdir -p "$tmp/common/proofs/origin"
echo '-- borrowed script' > "$tmp/common/proofs/origin/get.proof"
check "$dir" panel 0.1.0 sealed
mkdir -p "$dir/proofs/origin"
echo '-- wrong owner' > "$dir/proofs/origin/value.proof"
reject "$tmp/lock"
rm "$dir/proofs/origin/value.proof"
cp "$tmp/result" "$tmp/diamond"
cp "$tmp/lock" "$tmp/diamond-lock"

# Change only the shared leaf's effective policy, then its source.
printf '[specification]\npositive_examples = 2\n' > "$tmp/common/Kotowari.toml"
dependencies=$(printf '%s' "$dependencies" | jq -c --arg pin "$extra_policy" '.[0].policy=$pin')
check "$dir" panel 0.1.0 sealed
cmp "$tmp/diamond-lock" "$tmp/lock"
jq -e --slurpfile old "$tmp/diamond" '
    .sources != $old[0].sources and .review_digest != $old[0].review_digest and
    .interfaces == $old[0].interfaces and .subject.policy == $old[0].subject.policy
' "$tmp/result" >/dev/null
# The diamond also works with each supplier directly below the leaf
# package. Its route to the leaf ends in a parent component.
for dep in low high; do
    cp -R "$tmp/$dep" "$tmp/common/$dep"
    sed 's|"../common"|".."|' "$tmp/$dep/Kamotsu.toml" > "$tmp/common/$dep/Kamotsu.toml"
done
cp -R "$tmp/panel" "$tmp/common/panel"
check "$tmp/common/panel" panel 0.1.0 sealed
MAKOTO_TOOLS="$tools" LEARN_REVIEW_TOOL="$helper" sh "$here/../evaluate/evaluate.sh" "$dir" \
    --item screen::get --message-format json --package-review --input 73 > "$tmp/evaluation"
jq -e --slurpfile ref "$tmp/reference" '
    .original.sources == $ref[0].sources and .original.review_digest == $ref[0].review_digest and
    .rows == [{input:["73"],output:["73"]}]
' "$tmp/evaluation" >/dev/null
printf '\n// Leaf edit.\n' >> "$tmp/common/src/origin.mkt"
reject "$tmp/lock"
echo 'Checked the source inventory, interface dependencies, review identities, unavailable reviews and stale locks.'
