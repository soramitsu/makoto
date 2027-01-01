#!/bin/bash
# Check the Darwin ABI for small signed Makoto integers. The compiled
# probes are proved like library entries. The closed-call evaluator then
# has to accept exactly the argument registers a Darwin caller can pass.
set -euo pipefail
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: core_verify.sh --signed-abi [--compiler MAKOTOC]'; }
bad() { printf 'core_verify.sh --signed-abi: %s\n' "$1" >&2; usage >&2; exit 2; }
native=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
compiler=$native/../../target/makoto/bin/makotoc
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --compiler=*) compiler=${1#*=}; shift ;;
        --compiler) [ "$#" -ge 2 ] || bad 'argument --compiler: expected one argument'; compiler=$2; shift 2 ;;
        *) bad "unrecognized argument: $1" ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-signed-abi.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
compiler=$(realpath "$compiler")
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/closed_fixtures/tools.sh
. "$native/closed_fixtures/tools.sh"
probe=$work/probe
mkdir "$probe"
cp -R "$native/signed_abi/probe/Kamotsu.toml" "$native/signed_abi/probe/src" "$probe/"
"$compiler" emit-core "$probe" >"$probe/core.json"
"$compiler" emit-c "$probe" >"$probe/library.c"
samples=${MAKOTO_SIGNED_ABI:-$(literal_build signed_abi)}
checked "$work/samples" "$samples" "$probe/core.json" "$probe/library.c"
head -n 1 "$work/samples" >"$work/probes"
tail -n +2 "$work/samples" >"$probe/probe.c"
( cd "$probe" && sh "$native/linked_library/link.sh" probe.c probe.dylib "$native/linked_library/flags.txt" "$probe" )
closed_start "$probe/probe.dylib" "$probe/core.json"
jq -ce 'map(.name)' "$work/probes" >"$work/names"
export MAKOTO_IMAGE_READER=$reader
bash "$native/core_verify.sh" --probes "$work/names" --core "$work/core" --object "$work/given/image" \
    --output "$work/proofs" >"$work/log" || { cat "$work/log" >&2; exit 1; }
grep '^Checking ' "$work/log"
closed_run "$work/given" arguments plain "$work/names" "$work/probes" >"$work/count"
cases=$(jq '[.[].cases[]]|length' "$work/probes")
[ "$(cat "$work/count")" = "$cases" ]
echo 'Verified real i8/i16 native callees and closed-call argument domains.'
finished=yes
