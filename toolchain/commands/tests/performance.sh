# `build --explain-performance`: a program with and without the runtime, a
# library and a workspace, checked and released, in words and as JSON, and
# what never comes to a report. The part of a report that the C compiler makes
# depends on its version. Here it is one line, and
# toolchain/driver/dr_speed_check.sh compares it. With WHOLE=1 it stays, for
# two recordings on one host.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/4 language=0.2.0
rewrite() { sed "$1" "$2" > "$work/rewritten"; cat "$work/rewritten" > "$2"; rm -f "$work/rewritten"; }
explain() {
    run "$@"
    # The context switch, the recipe with a runtime and the approval digest of a
    # build belong to the host. approved.sh compares that digest with the plan.
    for stream in out err; do
        rewrite 's/context-switch-[a-z0-9_]*/context-switch-HOST/
s/\(recipe cc-[A-Za-z0-9_-]*\/2 (sha256:\)[0-9a-f]*)/\1RECIPE)/
s/\(its approval digest is sha256:\)[0-9a-f]*/\1APPROVAL/' "$log/$step.$stream"
    done
    [ -z "${WHOLE:-}" ] || return 0
    rewrite 's/"compiler":{"frames".*,"compiler_status":"Apple Clang diagnostics[^"]*"/"compiler":"(the part of the C compiler)"/
s/"compiler":null,"compiler_status":"This target has no[^"]*"/"compiler":"(the part of the C compiler)"/' "$log/$step.out"
    # In words it goes up to the next report.
    awk '/^Build performance for / { hidden = 0 }
        /^Apple Clang diagnostics from a separate compile/ || /^This target has no native reporting support/ { print "(the part of the C compiler)"; hidden = 1 }
        !hidden' "$log/$step.out" > "$work/rewritten"
    cat "$work/rewritten" > "$log/$step.out"
    rm -f "$work/rewritten"
}
# Each form of the report for the package in this directory.
forms() {
    explain build --explain-performance
    explain --message-format json build --explain-performance
    explain build --release --unreviewed --explain-performance
    explain --message-format json build --release --unreviewed --locked --explain-performance
}

note 'A program without the runtime'
package pond pond -
file pond/src/main.mkt '#[inline(always)]
fn first(data: [u8; 16]) -> u8 {
    let copy = data;
    copy[0]
}
fn sum(x: &[u32]) -> u32 {
    let mut s = 0u32;
    let mut i = 0usize;
    #[unroll]
    while i < x.len() decreases x.len() - i { s = s +% x[i]; i += 1; }
    s
}
fn main() -> u8 {
    let data = [3u8; 16];
    let words = [1u32; 8];
    first(data) +% (sum(&words) as% u8)
}'
cd pond
forms
ended() {
    status=0
    "$1" > ../said || status=$?
    said=$(tr '\n' ' ' < ../said)
    note "$1 ended with $status${said:+ and wrote ${said% }}"
}
ended target/debug/pond
ended target/release/pond
note 'The report changes nothing in a release'
cp target/release/pond.ofuda ../with
run build --release --unreviewed --locked
if cmp -s target/release/pond.ofuda ../with; then note 'the same certificate'; else note 'another certificate'; fi
tree target
cd ..

note 'A library, which has no C of its own'
package lib shapes shapes
file lib/src/shapes.mkt 'pub fn first(data: [u8; 16]) -> u8 {
    let copy = data;
    copy[0]
}'
file lib/src/shapes.spec.mkt 'pub fn first(data: [u8; 16]) -> u8 ensures result == data[0];
example first([3u8; 16]) == 3;
example first([3u8; 16]) != 4;'
cd lib
forms
cd ..

note 'A program with the runtime'
package tasks tasks -
printf '\n[capabilities]\nalloc = true\nio = true\nthread = true\n' >> tasks/Kamotsu.toml
file tasks/src/main.mkt 'use std::task;
fn job(x: u64) -> u64 uses thread { task_yield(); x +% 1 }
fn main() uses io, alloc, thread {
    match task::spawn(move || job(4)) { Ok(t) => { print_uint(task_join(t)); println(); } Err(_) => {} }
}'
cd tasks
forms
ended target/debug/tasks
ended target/release/tasks
cd ..

note 'A workspace, and one member of it'
printf '[workspace]\nmembers = ["pond", "lib"]\n' > Kamotsu.workspace.toml
explain build --workspace --explain-performance
explain --message-format json build --workspace --explain-performance
explain build --workspace --member lib --explain-performance
explain build --workspace --release --unreviewed --explain-performance
rm Kamotsu.workspace.toml

note 'Commands that have no report'
cd pond
for command in check test 'test --native' run prove 'verify a b' review update; do
    # shellcheck disable=SC2086
    run $command --explain-performance
done
run --explain-performance build
run build --native --explain-performance
run build --explain-performance=human
run build --explain-performance word
json check --explain-performance

note 'A build that stops before its report'
run plan
explain build --explain-performance --expect-plan sha256:0000000000000000000000000000000000000000000000000000000000000000
explain build --release --explain-performance
explain --message-format json build --release --explain-performance
edit src/main.mkt 'copy[0]' 'copy[16]'
explain build --explain-performance
explain --message-format json build --explain-performance
explain build --release --unreviewed --explain-performance
edit src/main.mkt 'copy[16]' 'copy'
explain build --explain-performance
rm src/main.mkt
explain build --explain-performance
