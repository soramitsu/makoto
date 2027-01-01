#!/bin/sh
# Build the Makoto package driver, then let it resolve and compile its own
# package, the seed compiler, and the standalone verification tools.
set -eu
seed=${1:?expected a seed executable}
out=${2:?expected a scratch output directory}
pkg=${3:?expected frozen seed sources}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$out/tool-build
mkdir -p "$tmp"
prepare() {
    root=$tmp/$1
    mkdir "$root" "$root/src"
    cp "$here/tools/$1.mkt" "$root/src/main.mkt"
    cat > "$root/Kamotsu.toml" <<MANIFEST
[package]
name = "seed_$1"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
alloc = true
env = true
fs = true
MANIFEST
    shift
    for name do
        origin=$here/tools
        if [ -f "$pkg/src/$name.mkt" ]; then origin=$pkg/src; fi
        cp "$origin/$name.mkt" "$root/src/"
        if [ -f "$origin/$name.spec.mkt" ]; then cp "$origin/$name.spec.mkt" "$root/src/"; fi
    done
}

prepare_validation() {
    prepare check_frontend lex files
    sh "$here/input.sh" "$root/src" lex files > "$tmp/check_frontend.input"
    "$seed" < "$tmp/check_frontend.input" > "$tmp/check_frontend.c"
    "${CC:-cc}" -std=c11 -O1 -Werror=return-type "$tmp/check_frontend.c" -o "$tmp/check-frontend"

    root=$tmp/validation
    mkdir "$root" "$root/src"
    cp "$pkg/Kamotsu.toml" "$root/"
    for unit in lex tokens number; do
        cp "$pkg/src/$unit.mkt" "$pkg/src/$unit.spec.mkt" "$root/src/"
    done
    for unit in compiler statements expr storage scan modules symbols emit; do
        for ext in mkt spec.mkt; do
            "$tmp/check-frontend" "$pkg/src/$unit.$ext" > "$root/src/check_$unit.$ext"
        done
    done
    sed -e '/^mod / { /^mod lex;/! { /^mod number;/! { /^mod tokens;/!s/^mod /mod check_/; }; }; }' \
        -e 's/^use compiler::compile;/use check_compiler::validate_input;/' \
        -e 's/return compile(/return validate_input(/' \
        "$pkg/src/main.mkt" > "$root/src/main.mkt"
}

prepare_verifier() {
    kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
    [ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
    prepare derive payload proof_frames stream_proof proof_stream renderer resolver standard manifest symbols emit abstracted buffers algebra integers optional receipts intro focused observed projection selection countdown focus component ranges lower branches body declarations examples binding quantified claim logic reduce statement variant witness inventory bundle digest files number tokens lex compiler statements expr storage scan modules
    sed '$d' "$kernel" >> "$root/src/branches.mkt"
    cat "$here/tools/logic_trace.mkt" >> "$root/src/logic.mkt"
    cat "$here/tools/logic_trace.spec.mkt" >> "$root/src/logic.spec.mkt"
    sed '$d' "$kernel" >> "$root/src/focus.mkt"
}

# Project the rules reachable from these public entry points. Build the
# selector from Makoto on every clean assembly. Preparing it in a subshell
# leaves the producer as the active package for the rest of the build.
prepare_record_rules() (
    dest=$root/src
    prepare share files tokens lex
    sh "$here/input.sh" "$root/src" files tokens lex > "$tmp/share.input"
    "$seed" < "$tmp/share.input" > "$tmp/share.c"
    if [ -n "$rule_verifier" ]; then
        "$rule_verifier" source-binary-build-v1 "$root" "$here/source-pinned/share.binary" > "$tmp/verified-share.c"
        cmp "$tmp/verified-share.c" "$tmp/share.c"
    fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/share.c" -o "$tmp/select-rules"
    set -- scalar_projection extended_formula positive_consequences structural_bounds \
        ground_model initial_case wide_check selected_case option_fields_case \
        choice_ground choice_symbolic storage_ranges storage_traces choice_declarations
    rules=$here/tools/abstracted
    "$tmp/select-rules" "$rules.mkt" --implementation "$@" > "$dest/abstracted.mkt"
    "$tmp/select-rules" "$rules.mkt" "$rules.spec.mkt" "$@" > "$dest/abstracted.spec.mkt"
)

# Only the producer needs these search helpers. Its checker receives
# the original statement and the complete serialized evidence.
prepare_producer() {
    kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
    [ "$(tail -n 1 "$kernel")" = 'fn main() {}' ]
    prepare reissue optional examples number tokens lex proof_frames stream_proof proof_stream pruned_candidates search receipts focused observed intro component countdown focus selection projection branches lower ranges binding claim logic reduce statement variant witness bundle digest files
    prepare_record_rules
    sed '$d' "$kernel" >> "$root/src/branches.mkt"
    cat "$here/tools/logic_trace.mkt" >> "$root/src/logic.mkt"
    cat "$here/tools/logic_trace.spec.mkt" >> "$root/src/logic.spec.mkt"
    sed '$d' "$kernel" >> "$root/src/focus.mkt"
    extensions=$here/tools/producer
    cat "$extensions/imports.mkt" "$root/src/focused.mkt" > "$tmp/with-imports"
    mv "$tmp/with-imports" "$root/src/focused.mkt"
    cat "$extensions/prefix-imports.mkt" "$root/src/search.mkt" > "$tmp/with-imports"
    mv "$tmp/with-imports" "$root/src/search.mkt"
    for module in branches focus focused search logic; do
        for suffix in mkt spec.mkt; do
            cat "$extensions/$module.$suffix" >> "$root/src/$module.$suffix"
        done
    done
}

# Recreate individual source packages after the temporary tool-build
# directory has been removed. Preparing the producer builds the rule
# selector with the seed. Validation builds the silent compiler modules.
if [ "${4:-}" = --prepare-validation ] && [ "$#" = 4 ]; then
    prepare_validation
    exit 0
fi
if [ "${4:-}" = --prepare-verifier ] && [ "$#" = 4 ]; then
    prepare_verifier
    exit 0
fi
if [ "${4:-}" = --prepare-release-id ] && [ "$#" = 4 ]; then
    prepare release_id digest files
    exit 0
fi
if [ "${4:-}" = --prepare-producer ]; then
    rule_verifier=
    if [ "$#" = 5 ] && [ -n "$5" ]; then
        rule_verifier=$5
    elif [ "$#" != 4 ]; then
        exit 2
    fi
    prepare_producer
    exit 0
fi
package_only=false
through_checked=false
if [ "$#" = 4 ] && [ "$4" = --prepare-package ]; then
    package_only=true
elif [ "$#" = 4 ] && [ "$4" = --through-checked ]; then
    # Library vector checks need both compilers and the locked package driver.
    through_checked=true
elif [ "$#" != 3 ]; then
    exit 2
fi

host_build() {
    # Match source-release.sh on linkers that retain the C input basename.
    cp "$1" "$tmp/program.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -O2 "$tmp/program.c" -o "$2"
}

# The only manually framed tool is the first package driver. Check its
# independently discovered input and recompile it before installing it.
set -- compiler statements expr storage scan modules symbols tokens number emit lex
prepare package catalog tree resolver standard manifest digest files "$@"
if [ "$package_only" = true ]; then exit 0; fi
"$here/input.sh" "$root/src" catalog tree resolver standard manifest digest files "$@" > "$tmp/initial"
"$seed" < "$tmp/initial" > "$tmp/package.c"
host_build "$tmp/package.c" "$out/makoto-package"
mv "$out/makoto-package" "$tmp/first"
"$tmp/first" freeze "$root" "$out/package.seed.lock"
"$tmp/first" lock "$root" > "$tmp/stdout.lock"
cmp "$tmp/stdout.lock" "$out/package.seed.lock"
"$tmp/first" locked "$root" "$out/package.seed.lock" > "$tmp/resolved"
cmp "$tmp/initial" "$tmp/resolved"
"$tmp/first" build-locked "$root" "$out/package.seed.lock" > "$tmp/again.c"
cmp "$tmp/package.c" "$tmp/again.c"
mv "$tmp/again.c" "$tmp/package.c"
host_build "$tmp/package.c" "$out/makoto-package"
cmp "$tmp/first" "$out/makoto-package"
echo 'The Makoto package driver rebuilt itself byte for byte.'

# Rebuild the actual seed via the manifest and the checked source lock.
driver=$out/makoto-package
"$driver" freeze "$pkg" "$out/compiler.seed.lock"
"$driver" build-locked "$pkg" "$out/compiler.seed.lock" > "$tmp/compiler.c"
cmp "$tmp/compiler.c" "$out/seed.c"
echo 'The locked package build reproduced the seed C.'

build_tool() {
    "$driver" freeze "$root" "$out/$1.seed.lock"
    "$driver" build-locked "$root" "$out/$1.seed.lock" > "$tmp/$1.c"
    host_build "$tmp/$1.c" "$out/makoto-$1"
}
# The strict driver also checks supported companion postconditions.
root=$tmp/checked
mkdir "$root"
cp -R "$pkg/src" "$pkg/Kamotsu.toml" "$root/"
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$pkg/src/main.mkt" > "$root/src/main.mkt"
build_tool checked
if [ "$through_checked" = true ]; then exit 0; fi
prepare_validation
build_tool validate
prepare release_id digest files
build_tool release-id
prepare integrity inventory bundle digest files lex
build_tool integrity
prepare claims binding claim logic reduce statement variant witness inventory bundle digest files lex
build_tool claims
prepare regenerate examples binding claim logic reduce statement variant witness inventory bundle digest files number tokens lex
build_tool examples
prepare_verifier
build_tool derive
rule_verifier=$out/makoto-derive
prepare_producer
build_tool reissue
prepare legacy renderer resolver standard manifest digest files symbols tokens number emit lex
build_tool models
prepare replay witness
sed '$d' "$kernel" >> "$root/src/main.mkt"
build_tool replay
for item in graph direct prove audit source; do
    if [ "$item" = source ]; then
        prepare source execution ordering formula truncation sequence affine goals search branches witness resolver standard manifest digest files "$@"
        # Reuse the silent projection built for validation. The source
        # checker calls its ordinary entry point on the locked bytes.
        cp "$here/tools/source_frontend.mkt" "$root/src/"
        for unit in compiler statements expr storage scan modules symbols emit; do
            for ext in mkt spec.mkt; do
                cp "$tmp/validation/src/check_$unit.$ext" "$root/src/"
            done
        done
    elif [ "$item" = audit ]; then
        prepare audit records search branches binding claim logic reduce statement variant witness inventory bundle digest files lex
    elif [ "$item" = prove ]; then
        prepare prove search branches witness files
    else
        prepare "$item" branches witness
    fi
    if [ "$item" = audit ]; then
        sh "$here/audit-kernel.sh" "$kernel" "$tmp/overlay"
        sed '$d' "$tmp/overlay/kernel.mkt" >> "$root/src/branches.mkt"
    else
        sed '$d' "$kernel" >> "$root/src/branches.mkt"
    fi
    build_tool "$item"
done
