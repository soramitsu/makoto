#!/bin/sh
# Give the protocol libraries inputs far longer than the 1,024 steps a
# recursive model may take. Regular builds evaluate loop invariants, so
# a model that recurses once a byte ends the process and a quantified
# invariant costs the square of the length. The processor time limit
# makes the second kind fail too.
set -eu
seed=${1:?path to makoto-seed}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
libraries=${3:-"$here/../libraries"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-long-input.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# check NAME LIBRARY/MODULE...: link the named modules with
# long-input/NAME.mkt and compare the output with standard input.
check() {
    name=$1
    dir="$tmp/$name"
    shift
    mkdir -p "$dir/src" "$dir/library/src"
    modules=
    for module; do
        cp "$libraries/${module%/*}/src/${module#*/}".*mkt "$dir/library/src/"
        modules="$modules${modules:+, }\"${module#*/}\""
    done
    printf '%s\n' '[package]' 'name = "library"' 'version = "0.1.0"' 'edition = "2027"' \
        '[toolchain]' 'makoto = "0.2.0"' '[library]' "modules = [$modules]" > "$dir/library/Kamotsu.toml"
    cp "$here/long-input/$name.mkt" "$dir/src/main.mkt"
    printf '%s\n' '[package]' "name = \"long_$name\"" 'version = "0.1.0"' 'edition = "2027"' \
        '[toolchain]' 'makoto = "0.2.0"' '[capabilities]' 'io = true' 'alloc = true' \
        '[dependencies]' 'library = { path = "library" }' > "$dir/Kamotsu.toml"
    "$package" source "$dir" > "$dir/input"
    "$seed" < "$dir/input" > "$dir/program.c"
    "${CC:-cc}" -std=c11 -O1 -Werror=return-type "$dir/program.c" -o "$dir/program"
    cat > "$dir/expected"
    code=0
    ( ulimit -t 10; "$dir/program" < /dev/null > "$dir/actual" 2> "$dir/log" ) || code=$?
    if [ "$code" != 0 ] || ! cmp -s "$dir/expected" "$dir/actual"; then
        echo "Long $name input failed with status $code" >&2
        cat "$dir/actual" "$dir/log" >&2
        exit 1
    fi
    echo "Long $name input passed."
}

check websocket websocket/ws_utf8 websocket/ws_proto websocket/ws_frame websocket/ws_conn <<'OUT'
0
86 74 110
true
0 200003 74
8
OUT

check http1 http1/h1_bytes http1/h1_head http1/h1_fields http1/h1_framing <<'OUT'
0
-2
130998
-2
-100
-100
-5
-4
-6
-2
0
7
-20
-20
7
-1
OUT

check protobuf prost/prost prost/prost_utf8 tonic/tn_status <<'OUT'
truetruefalsefalsefalse
46
66668 75 75 37 52 46
OUT
