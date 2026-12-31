#!/bin/sh
# Check the full manifest lock, then execute the eight source modules
# reached from the original data-model client. Other package declarations
# require features outside this module test.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
package=${3:?supply the package tool}
libraries=${4:?supply a current or ports libraries directory}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-block-wire.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
client="$libraries/iroha_data_model/conformance/block_stream"
"$package" lock "$client" > "$tmp/full.lock"
"$package" source "$client" > "$tmp/full.source"
"$package" locked "$client" "$tmp/full.lock" > "$tmp/full.locked"
cmp "$tmp/full.source" "$tmp/full.locked"
set -- iroha_data_model/src/stream_block norito/src/payload simdutf8/src/simdutf8 norito/src/sha256 \
    sha2/src/sha2 iroha_data_model/src/compact_record iroha_version/src/version_wire norito/src/frame
{
    for m do printf 'mod %s;\n' "${m##*/}"; done
    cat "$client/src/main.mkt"
    for m do
        printf '\n#file %s\n' "${m##*/}"
        cat "$libraries/$m.mkt"
    done
    for m do
        printf '\n#spec %s\n' "${m##*/}"
        cat "$libraries/$m.spec.mkt"
        if [ -f "$libraries/$m.proof.mkt" ]; then
            printf '\n#proof %s\n' "${m##*/}"
            cat "$libraries/$m.proof.mkt"
        fi
    done
} > "$tmp/modules"
[ "$(grep -c '^#proof ' "$tmp/modules")" -eq 2 ]
[ "$(grep -c '^#\[test\]' "$tmp/modules")" -eq 25 ]
[ "$(grep -c '^example ' "$tmp/modules")" -eq 130 ]
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/probe"
}
# Read the two declared companion vectors independently of the compiler.
vector() {
    LC_ALL=C awk -v key="$1:" -v flip="${2:--1}" '
        $1 == "const" && $2 == key { selected = 1; next }
        selected && /^\]/ { selected = 0 }
        selected { for (i = 1; i <= NF; ++i) {
            if ($i !~ /^[0-9]+,$/) exit 2
            b = $i + 0
            if (b > 255) exit 2
            if (n == flip) b += (b % 2 == 0 ? 1 : -1)
            printf "%c", b
            ++n
        } }
        END { if (n != 49) exit 2 }
    ' "$libraries/iroha_data_model/src/stream_block.spec.mkt"
}
vector MESSAGE > "$tmp/message"
vector SIGNED > "$tmp/expected"
[ "$(wc -c < "$tmp/expected")" -eq 49 ]
run=0
for tool in "$regular" "$checked"; do
    run=$((run + 1))
    "$tool" < "$tmp/modules" > "$tmp/client.c"
    [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/client.c")" -eq 25 ]
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 130 ]
    fi
    link -DMAKOTO_TEST
    "$tmp/probe"
    # Keep the original 32 MiB range invariants; optimize their scans.
    link -O2
    "$tmp/probe" "$tmp/message" "$tmp/out-$run"
    cmp "$tmp/out-$run" "$tmp/expected"
    rc=0
    "$tmp/probe" "$tmp/message" "$tmp/out-$run" || rc=$?
    [ "$rc" -eq 2 ]
    cmp "$tmp/out-$run" "$tmp/expected"
    for pos in 0 6 23 31 39 40 48; do
        vector MESSAGE "$pos" > "$tmp/bad"
        if cmp -s "$tmp/message" "$tmp/bad"; then exit 1; fi
        rc=0
        "$tmp/probe" "$tmp/bad" "$tmp/refused" > "$tmp/stdout" || rc=$?
        [ "$rc" -eq 1 ]
        [ ! -e "$tmp/refused" ]
        [ ! -s "$tmp/stdout" ]
    done
done
echo "BlockMessage conversion passed eight original modules, 25 tests, 130 checked proposals and seven wire refusals."

