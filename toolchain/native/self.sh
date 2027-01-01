#!/bin/sh
# Test 1 of the contract: the existing compiler, built natively, is the
# same compiler. JOBS limits the parallel jobs and WORK keeps the files.
#   sh self.sh build PARTS NATIVE            build NATIVE without C
#   sh self.sh snapshot NATIVE [SEED]        it writes the pinned C
#   sh self.sh tools SEED NATIVE TOOLS       build TOOLS with it
#   sh self.sh suites SEED NATIVE TOOLS [PATTERN]
# PARTS comes from `build.sh tools`. NATIVE is the native build of
# toolchain/src and SEED the C build. `build` also makes NATIVE-checked, the
# compiler that refuses unproved clauses, whose C build is
# TOOLS/makoto-checked.
#
# `suites` runs the suites of toolchain/bootstrap.sh that get one of the two
# compilers. Each compiler runs both builds on every input and compares
# output, messages and status. So a suite passes only if its own tests do
# and the builds agree on each program and refusal in it. PATTERN is a
# regular expression for the names of the suites, such as '^wide'.
# TOOLCHAIN names another copy of the directory toolchain to test, such as
# one of a revision.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
self=$(CDPATH='' cd "${TOOLCHAIN:-$here/..}" && pwd -P)
jobs=${JOBS:-4}
usage() { sed -n '2,20s/^# \{0,1\}//p' "$0" >&2; exit 2; }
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

frame() { sh "$self/input.sh" "$1" compiler statements expr storage scan modules symbols tokens number emit lex; }

# pair NAME C_BUILD NATIVE: the compiler that the suites get.
pair() {
    mkdir -p "$work/runs" "$work/different"
    cat > "$work/$1" <<PAIR
#!/bin/sh
run=\$(mktemp -d '$work/runs/XXXXXXXX')
cat > "\$run/input"
want=0; got=0
'$2' < "\$run/input" > "\$run/want" 2> "\$run/want.error" || want=\$?
'$3' < "\$run/input" > "\$run/got" 2> "\$run/got.error" || got=\$?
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
    chmod +x "$work/$1"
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
    build)
        [ "$#" = 3 ] || usage
        cp -R "$self/src" "$work/checked"
        # The same change as in tools.sh.
        sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
            "$self/src/main.mkt" > "$work/checked/main.mkt"
        ! cmp -s "$self/src/main.mkt" "$work/checked/main.mkt" || exit 1
        frame "$self/src" > "$work/input"
        frame "$work/checked" > "$work/checked.input"
        sh "$here/build.sh" program "$2" "$work/input" "$3" & job=$!
        sh "$here/build.sh" program "$2" "$work/checked.input" "$3-checked"
        wait "$job" ;;
    snapshot)
        [ "$#" = 2 ] || [ "$#" = 3 ] || usage
        gzip -dc "$self/seed.c.gz" > "$work/pinned.c"
        [ "$(digest < "$work/pinned.c")" = "$(cat "$self/seed.sha256")" ] || { echo 'seed.c.gz is not the pinned snapshot' >&2; exit 1; }
        frame "$self/src" > "$work/input"
        # Compare while it writes, to stop at the first wrong byte.
        { status=0; "$2" < "$work/input" 2> "$work/error" || status=$?; echo "$status" > "$work/status"; } |
            cmp - "$work/pinned.c" > "$work/difference" 2>&1 || :
        if [ -s "$work/difference" ] || [ "$(cat "$work/status")" != 0 ] || [ -s "$work/error" ]; then
            echo "the native compiler does not write the pinned snapshot: status $(cat "$work/status"), $(head -c 200 "$work/error") $(sed 's,/[^ ]*/,,g' "$work/difference")" >&2
            [ "$#" = 3 ] || exit 1
            # Is it the native build, or is the snapshot not of this source?
            "$3" < "$work/input" > "$work/want.c" 2> /dev/null || :
            if cmp -s "$work/want.c" "$work/pinned.c"; then echo 'the C build does write it' >&2; exit 1; fi
            echo 'the C build does not write it either, so the snapshot is not that of this source' >&2
            if "$2" < "$work/input" 2> /dev/null | cmp -s - "$work/want.c"; then
                echo "both builds write the same $(wc -c < "$work/want.c" | tr -d ' ') bytes" >&2
            else echo 'and the two builds differ' >&2; fi
            exit 1
        fi
        echo "the native compiler writes the pinned snapshot, $(wc -c < "$work/pinned.c" | tr -d ' ') bytes" ;;
    tools)
        [ "$#" = 4 ] || usage
        pair makoto-seed "$2" "$3"
        mkdir -p "$4" "$work/source"
        cp -R "$self/src" "$self/Kamotsu.toml" "$self/Kotowari.toml" "$work/source/"
        # tools.sh compares the C of the package build with this file.
        frame "$self/src" > "$work/input"
        "$work/makoto-seed" < "$work/input" > "$4/seed.c"
        sh "$self/tools.sh" "$work/makoto-seed" "$4" "$work/source"
        report ;;
    suites)
        [ "$#" = 4 ] || [ "$#" = 5 ] || usage
        tools=$(CDPATH='' cd "$4" && pwd -P)
        for tool in "$tools"/makoto-*; do ln -sf "$tool" "$work/$(basename "$tool").tool"; done
        for tool in "$work"/makoto-*.tool; do
            mv "$tool" "$work/$(basename "$tool" .tool)"
        done
        # One suite gets a tool from the directory in which tools.sh works.
        [ "$tools" = "$work" ] || ln -sfn "$tools/tool-build" "$work/tool-build"
        rm -f "$work/makoto-seed" "$work/makoto-checked"
        pair makoto-seed "$2" "$3"
        pair makoto-checked "$tools/makoto-checked" "$3-checked"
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
            !/makoto-(seed|checked)\047/ { next }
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
        echo "$(awk '!/makoto-(seed|checked)\047/' "$work/all" | wc -l | tr -d ' ') suites do not get the compiler and did not run"
        report
        [ ! -s "$work/failed" ] ;;
    *) usage ;;
esac
