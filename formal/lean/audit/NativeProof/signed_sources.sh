#!/usr/bin/env bash
# Snapshot the signed release, observe one fresh source inventory, then
# check its identity before elaborating the generated Lean modules.
set -euo pipefail
case ${1:-} in
    writers) tool=contextual_receipt.sh ;;
    closed) tool=contextual_closed.sh ;;
    shift) tool=signed_bounds.sh ;;
    quotient) tool=raw_bound_facts.sh ;;
    lengths) tool=length_bounds.sh ;;
    countdown) tool=countdown_domain.sh ;;
    recursive) tool=recursive_domains.sh ;;
    word) tool=scoped_word.sh ;;
    quotients) tool=quotient_core.sh ;;
    recursive-core) tool=recursive_core.sh ;;
    ordinary-core) tool=nonrecursive_core.sh ;;
    *) echo 'Use a signed source audit entry point.' >&2; exit 2 ;;
esac
mode=$1
archive_flag=--archive
case $mode in shift|quotient|lengths|writers|closed) archive_flag=--ofuda ;; esac
shift
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
usage() {
    local extra=
    if [[ $archive_flag == --ofuda ]]; then extra=" [--runner FILE]"; fi
    if [[ $mode == recursive ]]; then extra=' [--inventory FILE]'; fi
    echo "usage: $tool --package PATH $archive_flag FILE [--harness FILE] [--lean-bin DIR] [--lean-path DIR]$extra"
}
destination=
invalid() { usage >&2; exit 2; }
package=
archive=
harness=
runner=
bin=
modules=$formal/.lake/build/lib/lean
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) (( $# >= 2 )) || invalid; key=$1; shift; value=$1 ;;
        *) invalid ;;
    esac
    [[ -n $value && $value != --* ]] || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $key in
        --package) package=$value ;;
        --runner) [[ $archive_flag == --ofuda ]] || invalid; runner=$value ;;
        "$archive_flag") archive=$value ;;
        --harness) harness=$value ;;
        --lean-bin) bin=$value ;;
        --lean-path) modules=$value ;;
        --inventory) [[ $mode == recursive ]] || invalid; destination=$value ;;
        *) invalid ;;
    esac
    shift
done
[[ -n $package && -n $archive ]] || invalid
package=$(CDPATH='' cd "$package" && pwd -P)
modules=$(CDPATH='' cd "$modules" && pwd -P)
if [[ -z $bin ]]; then
    lean=$(cd "$formal" && lake env which lean)
    bin=${lean%/*}
fi
archive=$(realpath "$archive")
stem=$archive
case ${archive##*/} in *.*) stem=${archive%.*} ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-signed.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$archive" "$work/release.ofuda"
if [[ $archive_flag == --archive && $mode != countdown && $mode != recursive ]]; then cp "$stem" "$work/core"; fi
build_reader() {
    mkdir "$work/$1"
    cp -R "$here/$1"/{Kamotsu.toml,src} "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
}
if [[ $mode == countdown || $archive_flag == --ofuda ]]; then
    if [[ -z ${SCALAR_SOURCES:-} ]]; then
        build_reader scalar_sources
        SCALAR_SOURCES=$work/scalar_sources/target/debug/scalar_sources
    fi
else
    if [[ -z ${EMITTED_DOMAINS:-} ]]; then
        build_reader emitted_domains
        EMITTED_DOMAINS=$work/emitted_domains/target/debug/emitted_domains
    fi
fi
if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
    build_reader receipt_identity
    RECEIPT_IDENTITY=$work/receipt_identity/target/debug/receipt_identity
fi
observe() (
    cd "$root"
    export MAKOTO_AUDIT_PACKAGE=$package MAKOTO_AUDIT_TRACE=$inventory
    unset MAKOTO_AUDIT_GOAL MAKOTO_AUDIT_GOALS MAKOTO_AUDIT_SELECTOR
    if [[ $mode == lengths ]]; then
        export MAKOTO_AUDIT_GOALS=$work/targets MAKOTO_AUDIT_SELECTOR=bounds
    elif [[ $mode == writers || $mode == closed ]]; then
        export MAKOTO_AUDIT_GOALS=$work/targets MAKOTO_AUDIT_SELECTOR=contextual
    elif [[ -n $goal ]]; then
        export MAKOTO_AUDIT_GOAL=$goal
    fi
    observer=native_proof::audit::export_identity_inventory
    if [[ -n $harness ]]; then
        "$harness" --exact "$observer" --ignored
    else
        cargo test --locked --offline -p kamotsu --lib "$observer" -- --exact --ignored
    fi
)
inventory=$work/original.json
goal=
identify() {
    rm -f "$inventory"
    observe
    "$RECEIPT_IDENTITY" receipt "$work/release.ofuda" "$inventory" "$formal/Makoto/Prelude.lean" \
        "$stem.evidence" > "$work/identity"
}
verify_module() (
    cd "$work"
    export LEAN_PATH="$work:$modules:$formal/.lake/build/lib/lean"
    local name=$1
    shift
    "$bin/lean" -DwarningAsError=true "$@" -o "$name.olean" "$name.lean"
    "$bin/leanchecker" "$name"
)
if [[ $archive_flag == --ofuda ]]; then
    if [[ -z ${KERNEL_MODEL:-} ]]; then
        build_reader kernel_model
        KERNEL_MODEL=$work/kernel_model/target/debug/kernel_model
    fi
    if [[ -n $harness ]]; then
        cp "$harness" "$work/observer"
        harness=$work/observer
    fi
    if [[ -n $runner ]]; then
        "$runner" --core > "$work/core.raw"
    else
        (cd "$root" && cargo run --locked --offline -p kamotsu --example native_kernel_audit -- --core) > "$work/core.raw"
    fi
    "$KERNEL_MODEL" pinned "$work/core.raw" "$root/crates/kamotsu/src/native_proof/kernel.rs" \
        "$here/kernel_model/Header.lean.in" "$work"
    verify_module Matched
    generate() {
        "$SCALAR_SOURCES" "--$mode" "$work/release.ofuda" "$stem.evidence" \
            "$inventory" "$work/kernel" "$here/scalar_sources" "$1"
    }
    case $mode in
        shift)
            for width in 32 64; do
                prefix=sha2
                if [[ $width == 64 ]]; then prefix=sha512; fi
                for rule in 5 4; do
                    goal="${prefix}::output_byte#d.spec_wf.$rule"
                    module=Shift${width}_$rule
                    identify > "$work/observer.log"
                    generate "$goal" > "$work/$module.lean"
                    verify_module "$module"
                    echo "Checked $goal from the released canonical bytes and rejected the false edit."
                done
            done ;;
        quotient)
            for module in Groups VarBytes; do
                goal=payload::groups#d.spec_wf.2
                if [[ $module == VarBytes ]]; then goal=payload::var_bytes#d.spec_wf.5; fi
                identify > "$work/observer.log"
                generate "$goal" > "$work/$module.lean"
                verify_module "$module"
                echo "Verified the original $goal from its selected source premise and released bounds certificate."
            done ;;
        writers)
            "$SCALAR_SOURCES" --writer-targets "$work/release.ofuda" "$stem.evidence" > "$work/targets"
            identify
            generate "$work" > "$work/report"
            verify_module ContextualWrites
            cat "$work/report" ;;
        closed)
            "$SCALAR_SOURCES" --closed-targets "$work/release.ofuda" "$stem.evidence" > "$work/targets"
            identify
            generate "$work" > "$work/count"
            for edit in changed-definition changed-statement; do
                if "$RECEIPT_IDENTITY" receipt "$work/release.ofuda" "$work/$edit.json" \
                    "$formal/Makoto/Prelude.lean" "$stem.evidence" > "$work/edit.log" 2>&1; then
                    echo "Release identity accepted $edit" >&2
                    exit 1
                fi
                grep -q 'Original statements, release identity or evidence check failed' "$work/edit.log"
            done
            for module in Defs ChangedDefs ClosedData; do
                verify_module "$module" -Dlinter.unusedVariables=false
            done
            read -r total opened < "$work/count"
            [[ $total =~ ^[1-9][0-9]*$ && $opened =~ ^[0-9]+$ ]] || exit 1
            cd "$work"
            export LEAN_PATH="$work:$modules:$formal/.lake/build/lib/lean"
            check_closed() {
                if ! "$bin/lean" -DwarningAsError=true -Dlinter.unusedVariables=false \
                    -o "$1.olean" "$1.lean" > module.log 2>&1; then
                    return 1
                fi
                "$bin/leanchecker" "$1" || exit 1
            }
            residual=0
            for ((start=0; start<total; start+=48)); do
                if ! check_closed "ClosedBatch$start"; then
                    # Isolate a proposition beyond the proof search, preserving other successes.
                    for ((i=start; i<start+48 && i<total; i++)); do
                        if ! check_closed "ClosedSingle$i"; then
                            echo "Unqualified $(cat "ClosedSingle$i.name")"
                            cat module.log
                            residual=$((residual+1))
                        fi
                    done
                fi
            done
            echo "Checked $((total-residual))/$total closed contextual source statements and receipts. Remaining closed cases: $residual. Examples with original hypotheses or binders: $opened."
            (( residual == 0 )) || exit 1 ;;
        lengths)
            "$SCALAR_SOURCES" --targets "$work/release.ofuda" "$stem.evidence" > "$work/targets"
            identify
            generate "$work" > "$work/report"
            # Guarded recursion retains the exact unused source proof binders.
            verify_module SignedDefs -Dlinter.unusedVariables=false
            for module in LengthKernel SignedLengths LengthControls MinimumLengths MinimumControls; do
                verify_module "$module"
            done
            cat "$work/report" ;;
    esac
    exit 0
fi
if [[ $mode == countdown ]]; then goal=payload::groups#d.termination.1; fi
identify
if [[ $mode == countdown ]]; then
    count=$("$SCALAR_SOURCES" "$inventory" "$here/CountdownDomainRelease.lean.in" "$work")
    [[ $count =~ ^[1-9][0-9]*$ ]] || exit 1
elif [[ $mode == recursive ]]; then
    "$EMITTED_DOMAINS" recursive "$inventory" "$work/release.ofuda" "$here/emitted_domains/Section.lean.in" "$work" > "$work/report"
else
    case $mode in
        word) template=ScopedWordRelease; proof=ScopedWordRelease; checks=ScopedWordEdits ;;
        quotients) template=QuotientRelease; proof=QuotientRelease; checks=QuotientEdits ;;
        recursive-core) template=Correspondence; proof=CoreRecursions; checks=CoreRecursionEdits ;;
        ordinary-core) template=Equation; proof=NonrecursiveCore; checks=NonrecursiveChanges ;;
    esac
    "$EMITTED_DOMAINS" "$mode" "$inventory" "$work/release.ofuda" "$here/$template.lean.in" "$work" \
        "$here/$checks.lean.in" "$work/core" "${stem##*/}" "$here/emitted_domains/Section.lean.in" > "$work/report"
fi
cd "$work"
export LEAN_PATH="$work:$modules:$formal/.lake/build/lib/lean"
compile_module() { "$bin/lean" -DwarningAsError=true -o "$1.olean" "$1.lean"; }
reject() {
    if compile_module "$1" > log 2>&1 || ! grep -Fq "$2" log; then
        cat log >&2
        echo "Expected $1 to fail at $2" >&2
        exit 1
    fi
}
if [[ $mode == countdown ]]; then
    compile_module Groups
    "$bin/leanchecker" Groups
    reject Unmoved 'makoto_decreasing could not establish a raw source decrease'
    reject ChangedReturn 'unsolved goals'
    reject ChangedDefault 'unsolved goals'
    echo "Checked $goal for all integers against $count released goals and the emitted declaration. The nondecreasing argument, changed recursive result and changed default were refused."
elif [[ $mode == recursive ]]; then
    mkdir MakotoPkg
    mv Defs.lean MakotoPkg/Defs.lean
    "$bin/lean" -DwarningAsError=true -Dlinter.unusedVariables=false -o MakotoPkg/Defs.olean MakotoPkg/Defs.lean
    "$bin/leanchecker" MakotoPkg.Defs
    compile_module RecursiveCorpus
    "$bin/leanchecker" RecursiveCorpus
    reject WrongOperand 'omega could not prove'
    reject WrongDomain 'omega could not prove'
    reject WrongReturn 'rfl'
    reject WrongDefault 'rfl'
    if [[ -n $destination ]]; then
        [[ ! -d $destination ]] || invalid
        cp inventory.json "$destination"
    fi
    cat report
else
    "$bin/lean" -DwarningAsError=true -Dlinter.unusedVariables=false -o SignedDefs.olean SignedDefs.lean
    "$bin/leanchecker" SignedDefs
    for module in "$proof" "$checks"; do
        compile_module "$module"
        "$bin/leanchecker" "$module"
    done
    cat report
fi
