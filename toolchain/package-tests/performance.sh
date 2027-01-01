# `build --explain-performance` reports where a build copies arrays and what
# the C compiler did with each function. The build itself is the same.
. "$here/lib.sh"
pond() { # DIRECTORY MODULE ENTRY
    profile=makoto-linear/4 language=0.2.0
    package "$1" pond "$2"
    file "$1/src/$([ "$2" = - ] && echo main || echo "$2").mkt" "#[inline(always)]
fn first(data: [u8; 16]) -> u8 {
    let copy = data;
    copy[0]
}

fn $3() -> u8 {
    let data = [3u8; 16];
    first(data)
}"
}
# The report of the last step. `report` has a line for each of its scalars.
report() {
    grep '"kind":"performance"' "$log/$step.out" > "$log/performance" || { echo "$0: no report" >&2; exit 1; }
    flat "$log/performance" > report
    grep -v '"kind":"performance"' "$log/$step.out" > "$log/rest"
    mv "$log/rest" "$log/$step.out"
    brief
}
says() { must grep -qxF ".$1" report; } # LINE
number_of() { sed -n "s/^\\.functions\\[\\([0-9]*\\)\\]\\.name \"$1\"\$/\\1/p" report; } # FUNCTION

note 'A library'
pond library pond pick
json --package library build
must test "$status" = 0
must test "$(grep -c '"kind":"performance"' "$log/$step.out")" = 0
brief
json --package library build --explain-performance
must test "$status" = 0
report
says 'mode "checked"'
says 'compiler null'
first=".functions[$(number_of pond::first)]" caller=".functions[$(number_of pond::pick)]"
must grep -qxF "$first.inline_requested true" report
must grep -qxF "$first.array_copies[0].bytes 16" report
must grep -qxF "$first.array_copies[0].location \"src/pond.mkt:3:5\"" report
must grep -qxF "$caller.array_copies[0].operation \"by-value argument\"" report
record 'the report' < report
json --package library plan --explain-performance
must test "$status" = 2

note 'A program'
pond program - main
json --package program build --release --unreviewed
must test "$status" = 0
brief
out=$(released program)
cp "$out/pond.ofuda" certificate
cp "$out/pond" artifact
json --package program build --release --unreviewed --explain-performance
must test "$status" = 0
report
says 'mode "release"'
# Only the Apple Clang recipe supplies stack usage and inlining records.
if [ "$(uname -sm)" = 'Darwin arm64' ]; then
    must grep -qE '^\.compiler\.frames\[0\]' report
    must grep -qE '^\.compiler\.inlined_into\.(main::first|"main::first"|\["main::first"\])' report
else
    says 'compiler null'
    says 'compiler_status "This target has no native reporting support. Showing Core sites only."'
    must test -n "$(number_of main::first)"
    must test -n "$(number_of main::main)"
fi
out=$(released program)
must cmp "$out/pond.ofuda" certificate
must cmp "$out/pond" artifact
note 'the certificate and the program are the same'
