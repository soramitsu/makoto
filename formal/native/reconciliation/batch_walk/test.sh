#!/bin/sh
# Exercise the decision trees independently of the qualified image pins.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
dir=$(mktemp -d)
dir=$(CDPATH='' cd -- "$dir" && pwd -P)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/batch_walk
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    grep -Fq "$reason" err
}
check() {
    family=$1
    template=$2
    shift 2
    xxd -r -p "$here/fixtures/$family.hex" >"$family"
    "$bin" "emit-$family" "$family" "$here/../$template.lean.in" "$@" >out
    head -1 out | jq -cS . >"$family.header"
    tail -n +2 out >"$family.module"
    "$bin" "$family" "$family" >trees
    case "$family" in
        baseline|carry|payment) jq -cS . trees | cmp - "$family.header" ;;
        *) jq -cS '.[2]' trees >metrics
           jq -cS 'del(.controls,.body_sha256,.instructions,.destinations,.branches,.fast_tree_sha256,.slow_tree_sha256)' \
               "$family.header" | cmp - metrics ;;
    esac
    tail -c +2 "$family" >short
    reject 'function extent' "$family" short
}
check baseline Linked
check carry CarryLinked
check payment PayLinked
check room RoomIteration
check grouped GroupedIteration
check count CountMachine "$here/fixtures/ops.json"
shasum -a 256 -c "$here/fixtures/expected.sha256"

# Substitute one word. Require a structural failure and no partial output.
change() {
    cp "$1" changed
    printf '%s' "$3" | xxd -r -p | dd of=changed bs=4 seek="$2" conv=notrunc 2>/dev/null
    reject "$4" "$1" changed
}
change baseline 0 fe0340f9 'stack read outside frame'
change baseline 1 f27b01a9 'unknown or reserved'
change baseline 7 00000014 'unbounded path'
change carry 0 00000094 'unsupported instruction'
change payment 0 00010054 'stale flags'
change room 68 00000000 'unsupported instruction'
change grouped 69 00000014 'unbounded path'
change count 66 00000000 'unsupported instruction'
reject 'unknown batch layout' other baseline
printf '[]' >ops
reject 'wrong LLVM row count' emit-count count "$here/../CountMachine.lean.in" ops
jq '.[1]=".jump 299"' "$here/fixtures/ops.json" >ops
reject 'bad branch destination' emit-count count "$here/../CountMachine.lean.in" ops
jq '.[0]=".ret\n#eval 1"' "$here/fixtures/ops.json" >ops
reject 'could not lift' emit-count count "$here/../CountMachine.lean.in" ops
printf '@SLOW@ @SLOW@' >bad
reject 'could not lift' emit-room room bad
echo 'Checked six ARM64 lifts, Lean source, branch destinations and structural refusals.'
