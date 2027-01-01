#!/bin/sh
# Check the report of `kamotsu build --explain-performance`.
#   dr_speed_check.sh [COMPILER [PART ...]]    (default target/toolchain/makoto-seed)
# The parts are source, records, problems, native and compiler. Without one
# all run. Source and records run on every host. The other three need macOS
# with Xcode in /Applications, and compiler builds the test program once
# more. Set PROGRAM to a test program that was built before.
#
# dr_speed_cases.tar.gz has the canonical Core and the sources of each
# program, the C of both kinds of build with the two record files that Apple
# clang wrote for it, and the reports of the Rust program of revision
# 48cecfbf, as text and as JSON. `clang` in it names the compiler. Another
# one may decide otherwise, so native then compares only the first part.
set -eu
export LC_ALL=C
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
here=toolchain/driver
compiler=target/toolchain/makoto-seed
if [ "$#" -gt 0 ]; then compiler=$1; shift; fi
[ "$#" -gt 0 ] || set -- source records problems native compiler
tmp=$(mktemp -d "${TMPDIR:-/tmp}/speed-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "dr_speed_check.sh: $*" >&2; exit 1; }

# build NEW_PROGRAM RC_MACOS: the test program with this macOS recipe.
build() {
    modules="toolchain/base/diag"
    add() { # DIRECTORY PREFIX NAME ...
        from=$1 head=$2
        shift 2
        for name do modules="$modules toolchain/$from/$head$name"; done
    }
    add core '' wire declarations execution specs
    add image '' image core_ids core_types
    add certify cert_ number json text names value toml digest semver codes schema report manifest files sources policy lock
    add sources src_ toml object
    add cgen cg_ text files core types memo unit walk profile
    add recipe rc_ target archive base screen units host provider
    modules="$modules $2"
    add recipe rc_ elf linux pe win_services win_provider win_tools windows native kept
    add commands cmd_ lessons report
    add driver dr_ speed
    # The module paths have no blanks.
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" $here/dr_speed_main.mkt "$1" --host \
        --std "binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs
            git_tree hex json json_object json_string json_text json_value little_endian path sha256 unicode utf8" -- $modules
}
program=${PROGRAM:-$tmp/dr_speed}
[ -x "$program" ] || build "$program" toolchain/recipe/rc_macos

mkdir "$tmp/work"
gzip -dc $here/dr_speed_cases.tar.gz | (cd "$tmp" && tar xf -)
cases=$tmp/cases
names=$(cd "$cases" && ls -d */ | tr -d /)
sha() { if command -v sha256sum > /dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
# The digest of generated C, as the certificates define it.
digest() { { printf 'makoto.generated-c.v1\0'; cat; } | sha | sed 's/^/sha256:/'; }
nothing_left() { [ -z "$(ls -A "$tmp/work")" ] || fail "$1: the stage is still there"; }
# The report up to the line that says how the native part went.
first_part() { sed -e '/^Native report unavailable\./,$d' -e '/^Apple Clang diagnostics /,$d'; }

# printed FORM NAME MODE [ARGUMENT ...]: the report, in $tmp/got.
printed() {
    form=$1 name=$2 mode=$3
    shift 3
    package=$(cat "$cases/$name/package")
    "$program" "$form" "$mode" "$package" "$cases/$name/core" "$cases/$name/sources" "$@" > "$tmp/got" 2> "$tmp/err" \
        || fail "$name $mode $form: status $? $(cat "$tmp/err")"
    [ ! -s "$tmp/err" ] || fail "$name $mode $form: words on standard error"
}

# told NAME MODE [ARGUMENT ...]: one report as text and as a record.
told() {
    printed both "$@"
    sed '$d' "$tmp/got" > "$tmp/got.human"
    sed -n '$p' "$tmp/got" > "$tmp/got.json"
}

# The first part, for programs with a native part that cannot be had.
part_source() {
    n=0
    for name in $names; do for mode in checked release; do
        want=$cases/$name/$mode
        if [ -f "$want.c" ]; then
            told "$name" $mode "$want.c" "sha256:0" "$tmp/work"
            if [ "$(uname -sm)" = 'Darwin arm64' ]; then
                first_part < "$tmp/got.human" > "$tmp/part"
            else
                status='This target has no native reporting support. Showing Core sites only.'
                tail -n 1 "$tmp/got.human" | grep -qxF "$status" || fail "$name $mode: another compiler status"
                grep -qF "\"compiler\":null,\"compiler_status\":\"$status\"" "$tmp/got.json" || fail "$name $mode: another compiler record"
                sed '$d' "$tmp/got.human" > "$tmp/part"
            fi
            first_part < "$want.human" | cmp - "$tmp/part" || fail "$name $mode: another first part"
            sed 's/.*,"functions":/"functions":/' "$tmp/got.json" > "$tmp/part"
            sed 's/.*,"functions":/"functions":/' "$want.json" | cmp - "$tmp/part" || fail "$name $mode: other functions"
        else
            for form in human json; do
                printed $form "$name" $mode
                cmp "$want.$form" "$tmp/got" || fail "$name $mode $form: another report"
            done
        fi
        n=$((n+2))
    done; done
    echo "source: $n first parts identical"
}

# What the stored record files of the compiler say.
part_records() {
    n=0
    for name in $names; do for mode in checked release; do
        want=$cases/$name/$mode
        [ -f "$want.c" ] || continue
        "$program" read "$cases/$name/core" "$want.su" "$want.yaml" > "$tmp/got" || fail "$name $mode: status $?"
        sed 's/^{"compiler":\(.*\),"compiler_status":.*/\1/' "$want.json" | cmp - "$tmp/got" || fail "$name $mode: other records"
        n=$((n+1))
    done; done
    # Records that must not count: a missed pass, an analysis, a pass or a
    # name that is not asked for, an unknown symbol, a field that is missing
    # and a document that begins otherwise.
    core=$cases/pond/core
    entry=$(sed -n 's/.*"symbol":"mk_fn\([0-9]*\)","unroll_requests":[0-9]*}\].*/\1/p' "$cases/pond/checked.json")
    [ -n "$entry" ] || fail "no main in the stored record"
    document() { printf -- '--- !%s\nPass:            %s\nName:            %s\nFunction:        %s\nArgs:\n  - Callee:          %s\n...\n' "$@"; }
    f=mk_fn$entry
    {
        document Missed inline Inlined $f $f
        document Analysis inline Inlined $f $f
        document Passed inline NeverInline $f $f
        document Passed licm Hoisted $f $f
        document Passed inline Inlined printf $f
        document Passed inline Inlined $f printf
        document Passed inline Inlined mk_fn999999 $f
        document Passed inline Inlined ${f}x $f
        printf -- '--- !Passed\nPass:            inline\nFunction:        %s\n  - Callee:          %s\n...\n' $f $f
        printf -- '--- !Passed\nPass:            inline\nName:            Inlined\nFunction:        %s\n...\n' $f
        printf 'text\n--- !Passed\nPass: inline\nName: Inlined\nFunction: %s\n  - Callee: %s\n...\n' $f $f
    } > "$tmp/ignored.yaml"
    printf 'program.c:1:1:printf\t16\tstatic\nprogram.c:1:1:%s\tmany\tstatic\nprogram.c:1:1:%s\t16\n%s\n\n' $f $f $f > "$tmp/ignored.su"
    "$program" read "$core" "$tmp/ignored.su" "$tmp/ignored.yaml" > "$tmp/got"
    echo '{"frames":[],"inlined_into":{},"optimizations":{}}' | cmp - "$tmp/got" || fail "a record that must not count"
    # Records that do count: both names of an inline, the three passes, and
    # frames of one size in the order of the compiler.
    { document Passed inline AlwaysInline main $f; document Passed inline Inlined main $f; document Passed slp-vectorizer Stores $f x
      document Passed loop-vectorize Vectorized $f x; document Passed loop-unroll Unrolled $f x; } > "$tmp/counted.yaml"
    printf 'a:%s\t16\tstatic\nmain\t16\tdynamic\nmk_entry\t32\tstatic\n' $f > "$tmp/counted.su"
    "$program" read "$core" "$tmp/counted.su" "$tmp/counted.yaml" > "$tmp/got"
    m=main::main w='main::main [main wrapper]'
    printf '{"frames":[{"bytes":32,"function":"main::main [mk_entry wrapper]","storage":"static","symbol":"mk_entry"},{"bytes":16,"function":"%s","storage":"static","symbol":"%s"},{"bytes":16,"function":"%s","storage":"dynamic","symbol":"main"}],"inlined_into":{"%s":{"%s":2}},"optimizations":{"%s":{"Stores":1,"Unrolled":1,"Vectorized":1}}}\n' \
        "$m" "$f" "$w" "$m" "$w" "$m" | cmp - "$tmp/got" || fail "records that count"
    echo "records: $n compiler parts identical, 2 made by hand"
}

# unavailable WORDS ARGUMENT...: the report is whole and says why the second
# part is missing. The status stays 0, for the build itself succeeded.
unavailable() {
    words=$1
    shift
    told pond checked "$@"
    first_part < "$cases/pond/checked.human" > "$tmp/want"
    printf 'Native report unavailable. %s\n' "$words" >> "$tmp/want"
    sed 's/^   = note: .*//' "$tmp/got.human" | sed '/^$/,$d' | cmp "$tmp/want" - || fail "another report for: $words"
    grep -F '"compiler":null,"compiler_status":"Native report unavailable. '"$words" "$tmp/got.json" > /dev/null || fail "another record for: $words"
    nothing_left "$words"
    problems=$((problems+1))
}

part_problems() {
    [ "$(uname -s)" = Darwin ] && [ -d /Applications/Xcode.app ] || { echo "problems: not on this host"; return 0; }
    problems=0
    c=$cases/pond/checked.c
    own=$(digest < "$c")
    unavailable 'error[C0712]: performance report source differs from the built translation unit' "$c" "$(digest < "$cases/pond/release.c")" "$tmp/work"
    unavailable 'error[C0711]: could not read the generated C of the build' "$tmp/absent.c" "$own" "$tmp/work"
    : > "$tmp/file"
    unavailable 'error[C0711]: could not create artifact directory' "$c" "$own" "$tmp/file"
    { cat "$c"; echo 'int unfinished('; } > "$tmp/bad.c"
    unavailable 'error[C0712]: Apple clang did not compile the generated C' "$tmp/bad.c" "$(digest < "$tmp/bad.c")" "$tmp/work"
    echo "problems: $problems reports say why"
}

clang=/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/bin/clang
part_native() {
    [ "$(uname -s)" = Darwin ] && [ -x $clang ] || { echo "native: not on this host"; return 0; }
    same=0; alike=0
    known=no
    if $clang --version | head -1 | cmp -s - "$cases/clang"; then known=yes; fi
    for name in $names; do for mode in checked release; do
        want=$cases/$name/$mode
        [ -f "$want.c" ] || continue
        set -- "$want.c" "$(digest < "$want.c")" "$tmp/work"
        [ ! -f "$cases/$name/runtime" ] || set -- "$@" runtime
        told "$name" $mode "$@"
        nothing_left "$name $mode"
        for form in human json; do
            if [ $known = yes ]; then cmp "$want.$form" "$tmp/got.$form" || fail "$name $mode $form: another report"; same=$((same+1)); continue; fi
            grep -F 'Apple Clang diagnostics from a separate compile of the same generated C.' "$tmp/got.$form" > /dev/null || fail "$name $mode $form: no native part"
            alike=$((alike+1))
        done
    done; done
    echo "native: $same reports identical, $alike with another compiler"
}

# The compiler has a fixed place. A copy of the recipe looks for it below
# another directory, where it is absent or fails when asked for its records.
part_compiler() {
    [ "$(uname -s)" = Darwin ] && [ -x $clang ] || { echo "compiler: not on this host"; return 0; }
    problems=0
    d=$tmp/developer
    usr=$d/Toolchains/XcodeDefault.xctoolchain/usr
    mkdir -p "$usr/bin"
    from=/Applications/Xcode.app/Contents/Developer
    ln -s $from/Platforms "$d/Platforms"
    ln -s $from/Toolchains/XcodeDefault.xctoolchain/usr/lib "$usr/lib"
    for name in ld dyld_info; do ln -s $from/Toolchains/XcodeDefault.xctoolchain/usr/bin/$name "$usr/bin/$name"; done
    sed "s#^const DEVELOPER: .*#const DEVELOPER: [u8; ${#d}] = b\"$d\";#" toolchain/recipe/rc_macos.mkt > "$tmp/rc_macos.mkt"
    grep -F "$d" "$tmp/rc_macos.mkt" > /dev/null || fail "the recipe has another form"
    program=$tmp/other
    build "$program" "$tmp/rc_macos"
    c=$cases/pond/checked.c
    set -- "$c" "$(digest < "$c")" "$tmp/work"
    unavailable 'error[K0102]: cannot load the native tool environment for recipe cc-macos-arm64/1' "$@"
    cat > "$usr/bin/clang" <<END
#!/bin/sh
case " \$* " in
    *" -print-resource-dir "*) echo "$usr/lib/clang/\$(basename "\$($clang -print-resource-dir)")"; exit 0 ;;
    *" -fstack-usage "*) echo "no records today" >&2; exit 7 ;;
esac
exec $clang "\$@"
END
    chmod 755 "$usr/bin/clang"
    unavailable 'error[C0712]: Apple clang did not compile the generated C' "$@"
    grep -F 'no records today' "$tmp/got" > /dev/null || fail "the compiler's own words are missing"
    echo "compiler: $problems reports say why"
}

for part do
    case $part in
        source|records|problems|native|compiler) "part_$part" ;;
        *) echo "dr_speed_check.sh: unknown part $part" >&2; exit 2 ;;
    esac
done
