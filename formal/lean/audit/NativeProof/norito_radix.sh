#!/bin/sh
# Regenerate the payload equations from Ukehi and locate all five refusals.
set -eu
usage() {
    echo "usage: $0 --package PATH" >&2
    exit "$1"
}
adapter=
case ${1-} in
    --package) [ "$#" -eq 2 ] || usage 2; package=$2 ;;
    --package=*) [ "$#" -eq 1 ] || usage 2; package=${1#*=} ;;
    --build-observer) [ "$#" -eq 2 ] || usage 2; adapter=$(CDPATH='' cd "$2" && pwd -P) ;;
    --help|-h) usage 0 ;;
    *) usage 2 ;;
esac
if [ -z "$adapter" ]; then
    [ -n "$package" ] || usage 2
    package=$(CDPATH='' cd "$package" && pwd -P)
fi
. "$(dirname "$0")/probe.sh"
native=$root/crates/kamotsu/src/native_proof
"$probe" classifier "$native/radix_equations.rs" > "$work/classify.rs"
"$probe" interval "$native/instances.rs" > "$work/interval.rs"
cp "$here/radix_adapter.rs" "$work/main.rs"
cp "$here/radix_publication.rs" "$work/publication.rs"
sh "$here/compile_observer.sh" "$work" "$work/main.rs" radix-adapter
if [ -n "$adapter" ]; then
    cp "$work/radix-adapter" "$adapter/"
    exit 0
fi
mkdir "$work/MakotoPkg"
(cd "$root" && "$work/radix-adapter" "$package" "$work/MakotoPkg/Defs.lean")
cd "$work"
cp MakotoPkg/Defs.lean original
cp "$here/NoritoRadix.lean.inc" Checked.lean
check_lean Checked
i=0
for name in var_bytes groups digits le_value prefix; do
    "$probe" radix-edit original "$i" > MakotoPkg/Defs.lean
    compile_defs
    if "$lean" -DwarningAsError=true -o Checked.olean Checked.lean > log 2>&1 ||
        ! "$probe" radix-error Checked.lean log "$i"; then
        cat log >&2
        echo "expected the $name change to fail in the corresponding theorem" >&2
        exit 1
    fi
    i=$((i+1))
done
digest=$("$probe" digest original)
printf 'Checked Norito radix declarations sha256:%s for arbitrary inputs and rejected all %s changed declarations.\n' "$digest" "$i"
