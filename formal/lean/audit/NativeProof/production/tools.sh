# Production programs for the audit scripts. Sourced by them with $root and a
# private $work directory set. Every program can be supplied in a variable,
# otherwise it is built in $work from this checkout with MAKOTO_SEED
# (target/toolchain/makoto-seed by default).

production_seed() {
    seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
    case $seed in /*) ;; *) seed=$PWD/$seed ;; esac
    [ -x "$seed" ] || { echo "missing Makoto compiler $seed, run toolchain/bootstrap.sh --snapshot" >&2; return 1; }
    printf '%s\n' "$seed"
}

# MAKOTOC: the compiler front end, `emit-core PACKAGE` prints the checked and
# linked program as canonical Core.
production_makotoc() {
    if [ -z "${MAKOTOC:-}" ]; then
        seed=$(production_seed) || return
        KEEP=$work/front sh "$root/toolchain/front/check.sh" "$seed" makotoc >&2 || return
        MAKOTOC=$work/front/makotoc
    fi
    export MAKOTOC
}

# CORE_EMIT_C: the C emitter, `CORE [--release]` prints the translation unit.
production_emitter() {
    if [ -z "${CORE_EMIT_C:-}" ]; then
        seed=$(production_seed) || return
        sh "$root/toolchain/cgen/build.sh" "$seed" "$work/core-emit-c" >&2 || return
        CORE_EMIT_C=$work/core-emit-c
    fi
    export CORE_EMIT_C
}

# production_observer NAME VARIABLE [NAME=PATH ...]: an observer of this
# directory. Replaced modules are for changed copies, which are never reused.
production_observer() {
    observer=$1
    variable=$2
    shift 2
    if eval "[ -z \"\${$variable:-}\" ]"; then
        seed=$(production_seed) || return
        rm -f "$work/observe-$observer"
        MAKOTO_SEED=$seed sh "$root/formal/lean/audit/NativeProof/production/build.sh" \
            "$root/formal/lean/audit/NativeProof/production/$observer.mkt" "$work/observe-$observer" "$@" >&2 || return
        eval "$variable=\$work/observe-\$observer"
    fi
    export "$variable"
}

# production_change FILE BEFORE AFTER: the file with the only occurrence of a
# text in one of its lines replaced.
production_change() {
    BEFORE=$2 AFTER=$3 awk '
        BEGIN { before = ENVIRON["BEFORE"]; after = ENVIRON["AFTER"] }
        {
            at = index($0, before)
            if (at) {
                rest = substr($0, at + length(before))
                found += index(rest, before) ? 2 : 1
                $0 = substr($0, 1, at - 1) after rest
            }
            print
        }
        END { exit found != 1 }' "$1" || {
        echo "missing or ambiguous change site in $1: $2" >&2
        return 1
    }
}

# production_frozen_compiler FILE: print the path of a copy in $work of the
# package compiler with the programs that it starts from libexec. The Lean
# files in share are not copied.
production_frozen_compiler() {
    frozen=$work/installation
    from=$(cd "$(dirname "$1")/.." && pwd -P) || return
    [ -d "$from/libexec/makoto" ] || { echo "$1 is not part of an installation" >&2; return 1; }
    mkdir -p "$frozen/bin" || return
    cp "$1" "$frozen/bin/kamotsu" || return
    cp "$from/bin/makotoc" "$frozen/bin/makotoc" || return
    cp -R "$from/libexec" "$frozen/" || return
    if [ -d "$from/share" ]; then ln -s "$from/share" "$frozen/share" || return; fi
    chmod 555 "$frozen/bin/kamotsu" "$frozen/bin/makotoc" || return
    printf '%s\n' "$frozen/bin/kamotsu"
}

# production_package DIR NAME: the manifest of a small package whose sources
# the caller writes into DIR/src.
production_package() {
    mkdir -p "$1/src"
    cat > "$1/Kamotsu.toml" <<TOML
[package]
name = "$2"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
TOML
}

# production_library DIR: the standard library with the text and collection
# packages as modules of `std`, as the linked store uses them.
production_library() {
    mkdir "$1"
    cp "$root"/std/*.mkt "$root"/std/text/src/*.mkt "$root"/std/collections/src/*.mkt "$1/"
}

# production_lowerers PROGRAM COUNT FRAGMENT ...: a program with COUNT copies
# of np_lower.mkt as its modules, $work/lower_0.mkt and so on, which the
# caller has written. The fragments of production/lower are appended to each,
# as the visitors are private. $work/driver.mkt is the main module.
production_lowerers() {
    program=$1
    count=$2
    shift 2
    parts=
    for fragment do parts="$parts $root/formal/lean/audit/NativeProof/production/lower/$fragment.mkt.in"; done
    set --
    copy=0
    while [ "$copy" -lt "$count" ]; do
        # The paths of a checkout have no spaces, as for build.sh.
        # shellcheck disable=SC2086
        cat $parts >> "$work/lower_$copy.mkt" || return
        set -- "$@" "lower_$copy=$work/lower_$copy"
        copy=$((copy+1))
    done
    seed=$(production_seed) || return
    MAKOTO_SEED=$seed sh "$root/formal/lean/audit/NativeProof/production/build.sh" "$work/driver.mkt" "$program" "$@" >&2
}

# production_visitors PROGRAM COUNT FUNCTION FRAGMENT ...: the same with a
# main module that runs `PROGRAM WHAT TABLE` through FUNCTION of every copy.
# `matrices` belongs to the unchanged copy only.
production_visitors() {
    {
        cat <<'MAKOTO'
use std::file_args::path_argument;
fn run() -> Option<bool> uses env, fs, alloc, io {
    let what = path_argument(1)?;
    let path = path_argument(2)?;
    let table = match std::fs::read(&path,16777216) { Ok(b) => b, Err(_) => { return None; }, };
MAKOTO
        echo "    if std::bytes::equal(&what,b\"matrices\") { let ok = lower_0::$3(&what,&table); return Some(ok); }"
        copy=0
        while [ "$copy" -lt "$2" ]; do
            echo "    if !lower_$copy::$3(&what,&table) { return None; }"
            copy=$((copy+1))
        done
        echo '    Some(true)'
        echo '}'
        production_driver
    } > "$work/driver.mkt"
    program=$1
    count=$2
    shift 3
    production_lowerers "$program" "$count" "$@"
}
production_driver() {
    cat <<'MAKOTO'
fn main() -> u8 uses env, fs, alloc, io {
    let done = run();
    let ok = match done { Some(b) => b, None => false, };
    if ok { 0 } else { 1 }
}
MAKOTO
}

# production_language PACKAGE: its language version, 1 or 2.
production_language() {
    language=$(sed -n 's/^makoto = "0\.\([12]\)\.[0-9]*"$/\1/p' "$1/Kamotsu.toml")
    case $language in 1|2) echo "$language" ;; *) echo "unknown language version of $1" >&2; return 1 ;; esac
}

# production_radix PACKAGE payload|publish NEW_DEFINITIONS [NEW_OBSERVED]
production_radix() {
    language=$(production_language "$1") || return
    production_makotoc || return
    cat "$root/toolchain/nativeproof/np_radix.mkt" \
        "$root/formal/lean/audit/NativeProof/production/radix_forms.mkt.in" > "$work/np_radix.mkt" || return
    production_observer radix RADIX_FORMS "np_radix=$work/np_radix" || return
    "$MAKOTOC" emit-core --std "$root/std" "$1" > "$work/radix.core" || return
    radix_mode=$2
    shift 2
    "$RADIX_FORMS" "$radix_mode" "$language" "$work/radix.core" "$@"
}

# production_kernel_core FILE: the arithmetic checker as checked canonical
# Core. The package name is part of the program and of its reviewed digest.
production_kernel_core() {
    production_makotoc || return
    production_package "$work/arithmetic" native_arithmetic_kernel || return
    cp "$root/crates/kamotsu/src/native_proof/kernel.mkt" "$work/arithmetic/src/main.mkt" || return
    # The standalone front end reads std from the checkout. The installed
    # compiler already includes it. Never retry a refused compilation.
    case $("$MAKOTOC" --help 2>&1 || :) in
        *--std*) "$MAKOTOC" emit-core --std "$root/std" "$work/arithmetic" > "$1" ;;
        *) "$MAKOTOC" emit-core "$work/arithmetic" > "$1" ;;
    esac
}

# production_kernel_runner: $work/kernel_runner. With --core it prints that
# program. Otherwise it answers the requests on standard input, one to a line.
production_kernel_runner() {
    production_kernel_core "$work/arithmetic.core" || return
    production_observer kernel_runner KERNEL_RUNNER || return
    cat > "$work/kernel_runner" <<SH || return
#!/bin/sh
set -eu
if [ "\${1:-}" = --core ]; then exec cat "$work/arithmetic.core"; fi
requests=\$(mktemp "$work/requests.XXXXXXXX")
trap 'rm -f "\$requests"' EXIT
cat > "\$requests"
"$KERNEL_RUNNER" "$work/arithmetic.core" "\$requests" "\$@"
SH
    chmod +x "$work/kernel_runner"
}

# production_proof_observer: PROOF_OBSERVE, the observer of the checker of
# native proofs. production_observe runs it through its wrapper, whose first
# comment lists the arguments. No Lean is in reach of either.
production_proof_observer() {
    production_makotoc || return
    if [ -n "${PROOF_OBSERVE:-}" ]; then return; fi
    seed=$(production_seed) || return
    MAKOTO_SEED=$seed sh "$root/toolchain/nativeproof/observe/build.sh" "$work/proof-observe" >&2 || return
    PROOF_OBSERVE=$work/proof-observe
}
production_observe() {
    PATH=/usr/bin:/bin ELAN_HOME="$work/absent" PROOF_OBSERVE="$PROOF_OBSERVE" MAKOTOC="$MAKOTOC" \
        sh "$root/toolchain/nativeproof/observe/observe.sh" "$@"
}
