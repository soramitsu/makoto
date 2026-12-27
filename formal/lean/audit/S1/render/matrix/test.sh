#!/bin/sh
# Supply a compiled drop_matrix.rs observer to include the full drop corpus.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-matrix.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$here/build.sh" "$tmp"
driver="$tmp/target/debug/s1_matrix"

check_digest() {
    if command -v sha256sum >/dev/null; then
        actual=$(sha256sum "$1")
    else
        actual=$(shasum -a 256 "$1")
    fi
    test "${actual%% *}" = "$2"
}
reject() {
    if "$driver" "$@" > "$tmp/out" 2> "$tmp/error"; then
        echo "Expected matrix rejection for $*" >&2
        exit 1
    fi
    grep -q '^invalid S1 matrix or stale observation$' "$tmp/error"
}

"$driver" --loan-sources > "$tmp/sources"
"$driver" --loan-matrix > "$tmp/loans"
check_digest "$tmp/sources" 2e218da582afa66df243264436dbe7c12583985b42bf5ca5003e67e6f6b00ef7
check_digest "$tmp/loans" 2911863321abbae473633e930f16c1c1f262cf5d17ec12e8ff2e1e6e8265eadf
test "$(grep -c '^ok$' "$tmp/sources")" = 402
test "$(grep -c '^E0652$' "$tmp/sources")" = 327

cat > "$tmp/rows" <<'JSON'
["old","new",[2],
 [["one","bounds",["x"],["Int"],"a"],["two","bounds",["y"],["Int"],"b"]],
 [["one","bounds",["x"],["Int"],"a"],["two","bounds",["y"],["Int"],"c"]]]
JSON
"$driver" --compare "$tmp/rows"
for change in 's/"new"/"old"/' 's/\[2\]/[1]/' 's/\[2\]/[2,2]/' '3s/"x"/"z"/' \
    '3s/"bounds"/"pre"/' '3s/"two"/"other"/' '3s/"Int"/"Bool"/' '3s/"c"/"b"/'; do
    sed "$change" "$tmp/rows" > "$tmp/bad"
    if cmp -s "$tmp/rows" "$tmp/bad"; then exit 1; fi
    reject --compare "$tmp/bad"
done
printf 'false 0 0 0 false\n' > "$tmp/incomplete"
reject --drop-matrix "$tmp/incomplete"
if [ "$#" = 1 ]; then
    "$1" > "$tmp/observations"
    "$driver" --drop-matrix "$tmp/observations" > "$tmp/drops"
    check_digest "$tmp/drops" 5db8d046105213a4cf359146bf55649ab2949873e3b070b7e21736db1599f565
    for change in '1s/0 false/0 true/' '1025s/linear/false/' '$d' '1d'; do
        sed "$change" "$tmp/observations" > "$tmp/bad"
        if cmp -s "$tmp/observations" "$tmp/bad"; then exit 1; fi
        reject --drop-matrix "$tmp/bad"
    done
    echo 'S1 drop observations and refusal tests passed.'
fi
echo 'S1 loan matrices and goal comparison tests passed.'
