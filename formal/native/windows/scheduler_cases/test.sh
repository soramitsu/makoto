#!/bin/sh
# Host process adapter for the Makoto scheduler, COFF and publication tests.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
windows=$(dirname "$here")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

build() {
    if [ -n "${SCHEDULER_BIN_DIR:-}" ] && [ -x "$SCHEDULER_BIN_DIR/$1" ]; then
        printf '%s\n' "$SCHEDULER_BIN_DIR/$1"
        return
    fi
    # Git Bash on a native Windows producer has no POSIX bootstrap runtime.
    if [ "${OS:-}" = Windows_NT ]; then
        mkdir "$work/$1" || return 1
        cp -R "$windows/$1/src" "$windows/$1/Kamotsu.toml" "$work/$1/" || return 1
        "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2 || return 1
        printf '%s\n' "$work/$1/target/debug/$1.exe"
        return
    fi
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$windows/$1" "$work/$1" >&2 || return 1
    printf '%s\n' "$work/$1"
}
if [ "$#" = 0 ]; then
    driver=$(build scheduler_cases)
else
    driver=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
io=$(build io_expectations)
cases=$(build io_cases)
coff=$(build coff_checks)
objects=$(build coff_cases)

refuse() {
    code=0
    "$@" >partial 2>error || code=$?
    if [ "$code" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "Expected rejection from $*" >&2
        exit 1
    fi
}
cd "$work"
printf '{"mode":"histories"}' > h
printf '{"mode":"files"}' > f
printf '{"mode":"check"}' > check
"$io" f >files
"$io" h >histories
{ printf '{"files":'; cat files; printf ',"histories":'; cat histories; printf '}'; } >request
"$cases" request > io.json
"$driver" histories io.json
for wire in valid*; do test "$("$io" check "$wire")" = true; done
for wire in invalid*; do refuse "$io" check "$wire"; done
printf '%s' '{"mode":"walk","base":"C:/Users/tests/一/walk","native":"C:\\Users\\tests\\一\\walk\\real\\雪"}' >request
"$io" request >walk
"$driver" walk walk
jq --slurpfile rows walk '.mode="walk-results" |
    .observed=($rows[0]|map([.[0],100000+((.[1]+125)*256)+.[2]+125]))' request >actual
test "$("$io" actual)" = true
for edit in '.observed[0][1]+=1' '.observed[-1][1]-=256' '.observed|=reverse' \
            '.observed[2][1]=false' '.observed[0][1]=99999' 'del(.observed[-1])'; do
    jq "$edit" actual >changed
    refuse "$io" changed
done
printf '%s\n' 'Matched 59 histories, rejected 924 edits and checked 22 Windows paths.'

# The test host has to measure actual file identity. Reading identical
# bytes cannot distinguish a hard link from a second file with a copy.
"$driver" cuts io.json
i=0
while [ "$i" -lt 50 ]; do
    if test "cut-$i/live" -ef "cut-$i/tmp"; then printf 1; else printf 0; fi
    i=$((i+1))
done >links
"$driver" observe links
group=0
for expected_count in 0 5 1 3 10; do
    i=$((group*10))
    rejected=0
    while [ "$i" -lt $((group*10+10)) ]; do
        rc=0
        "$io" "cut-$i.json" >result 2>error || rc=$?
        if [ "$rc" = 0 ]; then
            test "$(cat result)" = true
        else
            test "$rc" = 1 && test ! -s result && test -s error || exit 1
            rejected=$((rejected+1))
        fi
        i=$((i+1))
    done
    test "$rejected" = "$expected_count"
    group=$((group+1))
done
echo 'Matched ten publication cuts and rejected changed bytes, early visibility, copies and ordinary exits.'

# Compare both service build plans, including the flags after -march.
# A line in a comment cannot supply a missing constant.
cat >flags.mkt <<'EOF'
// const C_FLAGS: [u8; 6] = b"ignore";
const COMMON: [u8; 29] =
    b"--no-default-config -nostdinc";
const C_FLAGS: [u8; 24] = b"-O3 -isystem include-dir";
EOF
recipe=$windows/../../../toolchain/recipe/rc_windows.mkt
for arch in x86_64 aarch64; do
    if [ "$arch" = x86_64 ]; then march=x86-64; else march=armv8-a; fi
    "$driver" recipe flags.mkt "$arch" >actual
    printf '%s' '["--no-default-config","-nostdinc","-target","'"$arch"'-pc-windows-msvc","-march='"$march"'","-O3","-isystem","include-dir","-MD","-MF","services.d","-MT","program.o","-c","services.c","-o","services.obj"]' >expected
    cmp expected actual
    "$driver" recipe "$recipe" "$arch" >production
    grep -Fq '"-target","'"$arch"'-pc-windows-msvc","-march='"$march"'"' production
done
refuse "$driver" recipe flags.mkt unknown
for change in 's/-O3 -isystem/-O3  isystem/' 's/-O3 /\\x33 /' 's/u8; 24/u8; 25/' 's/ include-dir"/ include-dir/' \
    's/b"-O3/flag("-O3/' 's/const C_FLAGS/const OTHER/'; do
    sed "$change" flags.mkt >changed
    if cmp -s flags.mkt changed; then exit 1; fi
    refuse "$driver" recipe changed x86_64
done
cat flags.mkt flags.mkt >changed
refuse "$driver" recipe changed aarch64
echo 'Matched the literal service compiler arguments for both targets.'

# Independent tiny model exercises unpadded hex, high zero bytes and order.
cat > ticks <<'EOF'
  | false, .steady => (1, 0x1)
  | false, .ms => (1, 0x2)
  | false, .seconds => (1, 0x3)
  | true, .steady => (1, 0x5)
  | true, .ms => (1, 0x6)
  | true, .seconds => (1, 0x7)
EOF
printf '  | false => (2, 0x4)\n  | true => (2, 0x8)\n' >yield
"$driver" sections ticks yield >packed
printf '%s' '{"x86_64":["01","02","03","0400"],"aarch64":["05","06","07","0800"]}' >expected
cmp packed expected
sed 's/0x1/0x100/' ticks >overflow
refuse "$driver" sections overflow yield
cp ticks extra
echo '  | true, .extra => (1, 0x0)' >>extra
refuse "$driver" sections extra yield

clock=$windows/ClockMachine.lean
worker=$windows/SchedulerMachine.lean
"$driver" sections "$clock" "$worker" >sections.json
cat "$clock" "$clock" >twice
refuse "$driver" sections twice "$worker"
refuse "$driver" sections "$clock" "$clock"
"$objects" sections.json > coff.json
for arch in x86_64 aarch64; do
    mkdir "$arch"
    (
        cd "$arch"
        "$driver" objects ../sections.json ../coff.json "$arch"
        printf '%s' "$arch" > arch
        printf clocks > clocks
        printf machine > machine
        printf scheduler > scheduler
        if [ "$arch" = x86_64 ]; then
            printf aarch64 >other
            count=102
        else
            printf x86_64 >other
            count=134
        fi
        test "$("$coff" clocks arch clock0 code0 code1 code2)" = 3
        for obj in edit* bad*; do refuse "$coff" clocks arch "$obj" code0 code1 code2; done
        refuse "$coff" clocks other clock0 code0 code1 code2
        test "$("$coff" machine arch worker0 code3)" = "$count"
        for obj in worker[1-5]; do refuse "$coff" scheduler arch "$obj" code3; done
    )
done
echo 'Matched both COFF layouts and rejected 329 clock edits, eight bad inputs and 246 worker edits.'

if [ "${SCHEDULER_LEAN:-auto}" = auto ] && { ! command -v lean >/dev/null || ! command -v leanchecker >/dev/null; }; then
    echo 'Skipping four model checks because Lean or leanchecker is missing.' >&2
    exit 0
fi
cp "$windows/../../lean/lean-toolchain" .
version=$(sed 's/^leanprover\/lean4:v//' lean-toolchain)
case "$(lean --version)" in "Lean (version $version,"*) ;; *) echo "Expected Lean $version" >&2; exit 1;; esac
compile() {
    lean -s 131072 -j2 -o "$1.olean" "$1.lean" >log 2>&1 || { cat log >&2; exit 1; }
    leanchecker "$1"
    cmp expected log
}
for name in FileIO Scheduler; do
    (
        mkdir "$name"
        cd "$name"
        export LEAN_PATH="$PWD"
        cp "$windows/$name.lean" .
        "$driver" source ../io.json "$name" >>"$name.lean"
        "$driver" log ../io.json "${name}Log" >expected
        compile "$name"
    )
done
for name in ClockMachine SchedulerMachine; do
    (
        mkdir "$name"
        cd "$name"
        export LEAN_PATH="$PWD"
        : >expected
        if [ "$name" = ClockMachine ]; then
            set -- Windows Arm64 X86 Raw PE Prefix Entries Packed FieldRules Symbolic ClockContracts
            source_key=clock_lean
            deps='propext, Classical.choice, Quot.sound'
            claims='steady ms seconds'
        else
            set -- Windows Arm64 X86 Raw Scheduler
            source_key=scheduler_lean
            deps='propext, Quot.sound'
            claims='checked permits interleaved'
        fi
        for module do
            cp "$windows/$module.lean" .
            compile "$module"
        done
        cp "$windows/$name.lean" .
        "$driver" source ../coff.json "$source_key" >>"$name.lean"
        for claim in $claims; do
            printf "'Windows.%s.%s' depends on axioms: [%s]\n" "$name" "$claim" "$deps"
        done >expected
        compile "$name"
    )
done
echo 'Replayed FileIO, Scheduler, ClockMachine and SchedulerMachine with Lean and leanchecker.'
