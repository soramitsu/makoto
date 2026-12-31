#!/bin/sh
# Test 1 of the contract: the existing compiler, built natively, is the
# same compiler. JOBS limits the parallel jobs and WORK keeps the files.
#   sh self.sh snapshot NATIVE [SEED]        it writes the pinned C
#   sh self.sh suites SEED NATIVE TOOLS [PATTERN]
# SEED is the C build of toolchain/src and NATIVE the native one.
#
# `suites` runs the suites that toolchain/bootstrap.sh lists, in its order,
# with a compiler that runs both builds on every input and compares output,
# messages and status. So it passes only if the suite does and the builds
# agree on each program and refusal in it. TOOLS holds makoto-checked,
# makoto-package and the others. `tools` builds them with NATIVE. PATTERN
# is a regular expression for the names of the suites, such as '^wide'.
#   sh self.sh tools SEED NATIVE TOOLS
# TOOLCHAIN names another copy of the directory toolchain to test, such as
# one of a revision.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
self=$(CDPATH='' cd "${TOOLCHAIN:-$here/..}" && pwd -P)
jobs=${JOBS:-4}
usage() { sed -n '2,17s/^# \{0,1\}//p' "$0" >&2; exit 2; }
[ "$#" -ge 2 ] || usage
if [ -n "${WORK:-}" ]; then work=$WORK; mkdir -p "$work"
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-self.XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
    trap 'exit 1' HUP INT TERM
fi
work=$(CDPATH='' cd "$work" && pwd -P)

digest() {
    if command -v sha256sum > /dev/null 2>&1; then sha256sum; else shasum -a 256; fi | sed 's/ .*//'
}

# The compiler that the suites get.
pair() {
    mkdir -p "$work/runs" "$work/different"
    cat > "$work/makoto-seed" <<PAIR
#!/bin/sh
run=\$(mktemp -d '$work/runs/XXXXXXXX')
cat > "\$run/input"
want=0; got=0
'$1' < "\$run/input" > "\$run/want" 2> "\$run/want.error" || want=\$?
'$2' < "\$run/input" > "\$run/got" 2> "\$run/got.error" || got=\$?
echo "\$want" >> '$work/statuses'
if [ "\$want" != "\$got" ] || ! cmp -s "\$run/want" "\$run/got" || ! cmp -s "\$run/want.error" "\$run/got.error"; then
    echo "status \$want \$got" > "\$run/status"
    mv "\$run" '$work/different/'
    echo 'the native compiler differs from the C build' >&2
    exit 120
fi
cat "\$run/got"
cat "\$run/got.error" >&2
rm -rf "\$run"
exit "\$got"
PAIR
    chmod +x "$work/makoto-seed"
}

report() {
    count=$(sort "$work/statuses" 2> /dev/null | uniq -c | awk '{ printf "%s%s with status %s", (NR > 1 ? ", " : ""), $1, $2 }')
    echo "inputs compared: ${count:-none}"
    if [ -n "$(ls "$work/different")" ]; then
        echo "the builds differ on $(ls "$work/different" | wc -l | tr -d ' ') inputs in $work/different" >&2
        return 1
    fi
}

case $1 in
    snapshot)
        [ "$#" = 2 ] || [ "$#" = 3 ] || usage
        gzip -dc "$self/seed.c.gz" > "$work/pinned.c"
        [ "$(digest < "$work/pinned.c")" = "$(cat "$self/seed.sha256")" ] || { echo 'seed.c.gz is not the pinned snapshot' >&2; exit 1; }
        sh "$self/input.sh" "$self/src" compiler statements expr storage scan modules symbols tokens number emit lex > "$work/input"
        # Compare while it writes, to stop at the first wrong byte.
        { status=0; "$2" < "$work/input" 2> "$work/error" || status=$?; echo "$status" > "$work/status"; } |
            cmp - "$work/pinned.c" > "$work/difference" 2>&1 || :
        if [ -s "$work/difference" ] || [ "$(cat "$work/status")" != 0 ] || [ -s "$work/error" ]; then
            echo "the native compiler does not write the pinned snapshot: status $(cat "$work/status"), $(head -c 200 "$work/error") $(sed 's,/[^ ]*/,,g' "$work/difference")" >&2
            if [ "$#" = 3 ] && ! "$3" < "$work/input" 2> /dev/null | cmp -s - "$work/pinned.c"; then
                echo 'the C build does not write it either, so the snapshot is not that of this source' >&2
            fi
            exit 1
        fi
        echo "the native compiler writes the pinned snapshot, $(wc -c < "$work/pinned.c" | tr -d ' ') bytes" ;;
    tools)
        [ "$#" = 4 ] || usage
        pair "$2" "$3"
        mkdir -p "$4" "$work/source"
        cp -R "$self/src" "$self/Kamotsu.toml" "$self/Kotowari.toml" "$work/source/"
        sh "$self/tools.sh" "$work/makoto-seed" "$4" "$work/source"
        cp "$3" "$4/makoto-native"
        report ;;
    suites)
        [ "$#" = 4 ] || [ "$#" = 5 ] || usage
        pair "$2" "$3"
        tools=$(CDPATH='' cd "$4" && pwd -P)
        for tool in "$tools"/makoto-*; do ln -sf "$tool" "$work/$(basename "$tool").tool"; done
        for tool in "$work"/makoto-*.tool; do
            name=$(basename "$tool" .tool)
            if [ "$name" = makoto-seed ]; then rm "$tool"; else mv "$tool" "$work/$name"; fi
        done
        # The commands of bootstrap.sh between the build of its tools and
        # its last checks, as one line per suite.
        awk '/tools\.sh" "\$work\/makoto-seed"/ { on = 1; next }
            /^if \[ "\$1" = --qualify \]/ && on { exit }
            on { print }' "$self/bootstrap.sh" > "$work/list.sh"
        sed -E 's/(^|[ ;])(sh )?"\$here\//\1queue "$here\//g' "$work/list.sh" > "$work/expand.sh"
        (
            here=$self; pkg=$work/source; CHECKED=
            queue() {
                printf 'env -u CHECKED %s sh' "${CHECKED:+CHECKED=$CHECKED}"
                for word do printf " '%s'" "$word"; done
                echo
            }
            . "$work/expand.sh"
        ) > "$work/all"
        # The name of a suite is that of the first file on its line.
        awk -F "'" -v pattern="${5:-.}" '{ name = $2; sub(/.*\//, "", name); sub(/\.sh$/, "", name) }
            name ~ pattern { print name > names; print }' names="$work/names" "$work/all" > "$work/chosen"
        [ -s "$work/chosen" ] || { echo 'no suite has such a name' >&2; exit 2; }
        mkdir -p "$work/logs"
        : > "$work/failed"
        : > "$work/passed"
        cat > "$work/one" <<ONE
#!/bin/sh
line=\$(sed -n "\$1p" '$work/chosen')
name=\$(sed -n "\$1p" '$work/names')
if eval "\$line" > '$work/logs/'"\$1-\$name" 2>&1 < /dev/null; then echo "\$name" >> '$work/passed'
else echo "\$name" >> '$work/failed'; echo "failed: \$name, see $work/logs/\$1-\$name" >&2; fi
ONE
        total=$(wc -l < "$work/chosen" | tr -d ' ')
        awk -v n="$total" 'BEGIN { for (i = 1; i <= n; i++) print i }' | xargs -P "$jobs" -n 1 sh "$work/one"
        echo "$(wc -l < "$work/passed" | tr -d ' ') of $total suites pass"
        report
        [ ! -s "$work/failed" ] ;;
    *) usage ;;
esac
