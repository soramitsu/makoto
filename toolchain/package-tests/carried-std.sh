# A module of the standard library that one package names is in the graph of
# all. A package needs the grants of the functions that it reaches itself,
# and no others.
. "$here/lib.sh"
# The errors of a check, or that it passed, and how many goals have no proof.
# The digests and the number of all goals change with the standard library.
checked() { # PACKAGE
    json --package "$1" check
    brief
    awk '/^{.*"kind":"witness-cache"/ {
            proved = tried = $0
            sub(/.*"replays":/, "", proved); sub(/.*"searches":/, "", tried)
            print (tried + 0 ? "goals without a proof: " (tried - proved) : "no goal was tried")
            next
        }
        /^{.*"kind":"check"/ { print "the check passed"; next }
        { print }' "$log/$step.out" > "$log/checked"
    mv "$log/checked" "$log/$step.out"
}
# A library of language 0.2, with the tables that its manifest has besides.
member_of() { # NAME TABLES CODE CONTRACT
    rm -rf "${1:?}"
    language=0.2.0 profile=makoto-linear/4
    package "$1" "$1" "$1"
    language='' profile=
    cat >> "$1/Kamotsu.toml" <<END

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"

$2
END
    printf '%s\n' "$3" > "$1/src/$1.mkt"
    printf '%s\n' "$4" > "$1/src/$1.spec.mkt"
}
seven='pub fn seven() -> u8
    ensures result == 7;

example seven() == 7;
example seven() != 6;'
one='pub fn one() -> u8
    ensures result == 1;

example one() == 1;
example one() != 2;'
plain() { member_of plain '' 'pub fn seven() -> u8 { 7 }' "$seven"; }

note 'A contract names a function of std::string'
plain
member_of wire '[capabilities]
alloc = true

[dependencies]
plain = { path = "../plain" }' 'pub fn one() -> u8 { 1 }' "use std::string::utf8_span;

pub fn one() -> u8
    ensures utf8_span(Seq::empty(), 0, 0) ==> result == 1;

example one() == 1;
example one() != 2;"
checked wire
note 'The dependency allocates without a grant'
member_of plain '' 'use std::string::String;

pub fn seven() -> u8 {
    match String::try_from("x") { Ok(s) => 7, Err(e) => 7 }
}' "$(printf '%s\n' "$seven" | sed 's/-> u8$/-> u8\
    uses alloc/')"
checked wire

plain
for carried in string collections env net; do
    note "One of two dependencies uses std::$carried"
    member_of "dep_$carried" '[capabilities]
alloc = true
env = true
net = true' "use std::$carried;

pub fn one() -> u8 { 1 }" "$one"
    rm -rf root
    language=0.2.0 profile=makoto-linear/4
    package root root - "dep_$carried=../dep_$carried" plain=../plain
    language='' profile=
    printf '\n[capabilities]\nio = true\nalloc = true\nenv = true\nnet = true\nrand = true\ntime = true\nthread = true\n' >> root/Kamotsu.toml
    file root/src/main.mkt 'fn main() -> u8 { 0 }'
    checked root
done

note 'A file is written, which needs no memory'
needs='[dependencies]
plain = { path = "../plain" }'
code='use std::fs::write_new;
use std::path;

pub fn save() -> Result<(), i64> { write_new(b"out", b"x") }'
contract='pub fn save() -> Result<(), i64> uses fs
ensures match result { Ok(_) => true, Err(e) => -4095 <= e && e < 0 };
example save() admits Ok(());
example save() forbids Err(0);'
member_of writer "[capabilities]
fs = true

$needs" "$code" "$contract"
if "$makotoc" emit-core writer > "$log/core" 2> "$log/refusal"; then note 'the front end accepts the writer'
else note 'the front end refuses the writer'; fi
note 'The same without the grant'
member_of writer "$needs" "$code" "$contract"
checked writer
# Only what concerns the writer itself. The files of std have errors too, for
# the functions that it reaches there.
{ grep ' at src/writer\.mkt' "$log/$step.out" || :; } > "$log/own"
mv "$log/own" "$log/$step.out"
