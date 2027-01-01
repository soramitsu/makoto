#!/bin/sh
# usage: test.sh Z3 [EXECUTABLE]
# Repeat the memory requests, a modeled batch, the real caller and the
# edits of both, and compare every answer with the Python analysis.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 1 ]; then
    echo 'usage: test.sh Z3 [EXECUTABLE]' >&2
    exit 2
fi
z3=$1
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
bin=${2:-$tmp/access_observer}
case $bin in /*) ;; *) bin=$PWD/$bin ;; esac
if [ "$#" = 1 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
fi
for name in "$here"/fixtures/*.gz; do
    base=$(basename "$name" .gz)
    gzip -dc "$name" >"$tmp/$base"
done
cd "$tmp"
observe() { sh "$here/../solver_terms/run.sh" "$z3" "$bin" "$@"; }

echo '[]' >spans
observe safety answers requests.json spans
jq -c . answers >left
jq -c . answers.json >right
cmp left right

# The caller and adapter are the pinned bodies. The batch is a model.
gzip -dc "$here/../isa_checks/fixtures/bodies.gz" | tail -c 1432 >bodies
head -c 308 bodies >adapter
tail -c 1124 bodies >closure
observe access report batch adapter closure edits.json
jq -c '.[0]' report >left
jq -c . report.json >right
cmp left right
jq -c '.[1]' report >left
jq -c '.[4]' "$here/../isa_checks/fixtures/access.json" >right
cmp left right
jq -c '.[2]' report >left
jq -c . refusals.json >right
cmp left right

refuse() {
    code=0
    observe "$@" 2>reason || code=$?
    test "$code" = 1
    test ! -e refused
}
head -c 3955 batch >short
refuse access refused short adapter closure edits.json
printf '[["batch",989,0,0]]' >outside
refuse access refused batch adapter closure outside
printf '[["cut"' >open
refuse safety refused open spans
# Without a verdict no claim may pass.
cat >undecided <<'EOF'
#!/bin/sh
"$REAL_Z3" "$@" | while IFS= read -r line; do
    case $line in sat | unsat) echo unknown ;; *) printf '%s\n' "$line" ;; esac
done
EOF
chmod +x undecided
REAL_Z3=$z3
export REAL_Z3
z3=$tmp/undecided
printf '[["edge",84,0],["cut",84],["at_end"],["backedge",84]]' >claims
observe safety doubts claims spans
test "$(cat doubts)" = '["loop range or progress at word 84 (unknown)",null,null,"loop range or progress at word 84 (unknown)"]'
echo 'access observer: ok'
finished=yes
