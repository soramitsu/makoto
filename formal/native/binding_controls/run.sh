#!/bin/sh
# Give the 27 binding cases to the Core reader, build one staged Windows
# package and request five invalid ones. The Makoto verdict compares the
# answers with cases.json. KAMOTSU builds every program and checks its
# obligations. On a POSIX host without it the self-hosted driver builds them
# (MAKOTO_DRIVER or a new one) and checks nothing.
# CORE_TABLES and BINDING_CONTROLS select existing readers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(CDPATH='' cd -- "$here/../windows" && pwd -P)
. "$win/host/common.sh"
# shellcheck disable=SC2034
usage="usage: $program"
[ "$#" = 0 ] || refuse_usage 'unexpected argument'
if [ -n "${KAMOTSU:-}" ] || $windows; then
    compiler=${KAMOTSU:-kamotsu}
    case $compiler in */*|*\\*) compiler=$(absolute "$compiler") ;; esac
else
    if [ -n "${MAKOTO_DRIVER:-}" ]; then DRIVER=$(absolute "$MAKOTO_DRIVER")
    else
        DRIVER=$work/driver
        sh "$native/toolchain.sh" --prepare snapshot "$DRIVER" >&2 || exit 1
    fi
    echo "$program: the checkers are built without checking their obligations. KAMOTSU (kamotsu build) does both." >&2
    TOOLCHAIN=$native/toolchain.sh
    export DRIVER TOOLCHAIN
    compiler=$work/compiler
    cat >"$compiler" <<'END'
#!/bin/sh
set -eu
test "$#" = 3 && test "$1 $3" = '--package build'
mkdir -p "$2/target/debug"
exec sh "$TOOLCHAIN" "$DRIVER" "$2" "$2/target/debug/${2##*/}"
END
    chmod +x "$compiler"
fi
reader() {
    mkdir "$work/$1"
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$work/$1/"
    "$compiler" --package "$(host_path "$work/$1")" build >&2 || exit 1
    echo "$work/$1/target/debug/$1$exe"
}
if [ -n "${CORE_TABLES:-}" ]; then tables=$(absolute "$CORE_TABLES"); else tables=$(reader core_tables); fi
if [ -n "${BINDING_CONTROLS:-}" ]; then verdict=$(absolute "$BINDING_CONTROLS")
else verdict=$(reader binding_controls); fi
answer() {
    into=$1
    shift
    "$@" >"$into" || exit 1
    [ -s "$into" ] || die "no answer from ${1##*/}"
}
answer "$work/plan" "$verdict" plan "$here/cases.json"

# The producer of the Windows checkers gets a private copy of the package
# and of the library that it names. Record its arguments and keep the copy.
cat >"$work/producer" <<'END'
#!/bin/sh
printf '%s\n' "$@" >"$PRODUCED"
exec "$PRODUCER" "$@"
END
chmod +x "$work/producer"
stage=$work/stage
mkdir "$stage"
( PRODUCED=$work/arguments PRODUCER=$compiler KAMOTSU=$work/producer
  export PRODUCED PRODUCER KAMOTSU
  produce core_sources "$work/core_sources" ) || exit 1
[ -s "$work/core_sources" ] || die 'no staged checker'
private=$stage/formal/native/windows/core_sources
library=$stage/formal/native/core_tree
printf '%s\n' --package "$(host_path "$private")" build >"$work/expected"
yes() { if "$@"; then echo true; else echo false; fi; }
other() { [ ! "$1" -ef "$2" ]; }
jq -cn --arg folder "$(basename "$(dirname "$private")")" --arg name "$(basename "$private")" \
    --argjson built "$(yes cmp -s "$work/arguments" "$work/expected")" \
    --argjson same "$(yes test "$private/../../core_tree" -ef "$library")" \
    --argjson copied "$(yes other "$library" "$native/core_tree")" \
    '[$folder,$name,$built,$same,$copied]' >"$work/staging"

# A package below formal/native/windows has one executable of its own name,
# so the invalid executable names are requested as packages.
jq -r '.packages[] | .[1] // .[0] | @sh' "$work/plan" >"$work/requests"
[ "$(grep -c '' "$work/requests")" = 5 ] || die 'expected five package requests'
while read -r quoted; do
    eval "name=$quoted"
    code=0
    sh "$win/checker.sh" "$name" >"$work/partial" 2>"$work/reason" || code=$?
    [ ! -s "$work/partial" ] && grep -Fq "argument PACKAGE: invalid choice: '$name'" "$work/reason" || code=0
    if [ "$code" = 2 ]; then echo true; else echo false; fi
done <"$work/requests" >"$work/refused"

count=$(jq '.cases | length' "$work/plan")
[ "$count" = 27 ] || die 'expected 27 binding cases'
i=0
while [ "$i" -lt "$count" ]; do
    mode=$(jq -r ".cases[$i][0]" "$work/plan")
    jq -cS ".cases[$i][1]" "$work/plan" >"$work/core"
    jq -cS ".cases[$i][2]" "$work/plan" >"$work/fragment"
    code=0
    "$tables" "$mode" "$work/core" "$work/fragment" >"$work/said" 2>"$work/reason" || code=$?
    case $code in
        0) [ -s "$work/said" ] || die "no answer to binding case $i"
            if [ "$mode" = compare ]; then jq -c '["ok",.]' "$work/said"
            else jq -Rsc '["ok",.]' "$work/said"; fi ;;
        1) [ ! -s "$work/said" ] || die "an answer with the refusal of binding case $i"
            jq -Rsc '["error",rtrimstr("\n")]' "$work/reason" ;;
        *) die "the Core reader ended with status $code in binding case $i" ;;
    esac
    i=$((i+1))
done >"$work/results"
jq -cn --slurpfile staging "$work/staging" --slurpfile refused "$work/refused" --slurpfile results "$work/results" \
    '{staging:$staging[0],refused:$refused,results:$results}' >"$work/observations"
tree=$native/core_tree
answer "$work/report" "$verdict" verify "$here/cases.json" "$work/observations" \
    "$tree/Kamotsu.toml" "$library/Kamotsu.toml" "$tree/src/core_tree.mkt" "$library/src/core_tree.mkt" \
    "$tree/src/core_tree.spec.mkt" "$library/src/core_tree.spec.mkt"
cat "$work/report"
finished=yes
