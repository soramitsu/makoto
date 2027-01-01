#!/bin/sh
# Evidence publication must use exactly the same pins as replay.
set -eu
export LC_ALL=C
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-evidence-lock.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
a=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
b=ffeeddccbbaa99887766554433221100ffeeddccbbaa99887766554433221100
c=abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789
pin=$work/pin
printf 'makoto-seed/1 sha256:%s\n' "$a" > "$work/expected"
reject() {
    expected=$1
    shift
    rc=0
    "$derive" evidence-lock-v1 "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ] || [ -s "$work/out" ]; then
        echo "Expected $expected and no source lock from $*" >&2
        exit 1
    fi
}
check() {
    "$derive" evidence-lock-v1 "$1" "$pin" > "$work/out"
    cmp "$work/expected" "$work/out"
    reject 1 "$2" "$pin"
    for edit in 's/ 17$/ 017/' 's/ 17$/ 0/' 's/ 17$/ /' 's/ 17$/ 18446744073709551616/' \
        's/ sha256:/  sha256:/' 's/sha256:/sha256:A/' 's/01234567/0123456Z/' 's/ffeeddcc/Ffeeddcc/' 'p'; do
        sed "$edit" "$pin" > "$work/changed"
        reject 1 "$1" "$work/changed"
    done
    printf '%s' "$(cat "$pin")" > "$work/short"
    reject 1 "$1" "$work/short"
}
printf 'makoto-source-binary/1 makoto-qualified-statements/2 sha256:%s sha256:%s sha256:%s 17\n' "$a" "$b" "$c" > "$pin"
check binary library
for edit in 's@statements/2@statements/1@' 's/abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789 17$/z 17/'; do
    sed "$edit" "$pin" > "$work/changed"
    reject 1 binary "$work/changed"
done
for rule in '1 151' '2 152' '5 156' '11 162'; do
    set -- $rule
    printf 'makoto-source-archive/%s archive-coverage-v%s sha256:%s sha256:%s 17\n' "$1" "$2" "$a" "$b" > "$pin"
    check library binary
done
sed 's/coverage-v162/coverage-v151/' "$pin" > "$work/changed"
reject 1 library "$work/changed"
sed 's@archive/11 archive-coverage-v162@archive/12 archive-coverage-v163@' "$pin" > "$work/changed"
reject 1 library "$work/changed"
reject 2 groups "$pin"
reject 2 binary "$pin" extra
reject 2
reject 1 library "$work/missing"
echo 'Checked the binary and four library evidence locks and rejected crossed and malformed pins.'
