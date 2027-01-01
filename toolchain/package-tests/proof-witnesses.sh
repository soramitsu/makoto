# Evidence of other builds is used again only for the same statement over the
# same definitions, and is always replayed. The counters say what was
# searched, what was found and what was replayed: 10 goals with 8 statements,
# then the 2 that reach the changed definition, then none for new names.
. "$here/lib.sh"
export KAMOTSU_EVIDENCE_CACHE="$work/cache" KAMOTSU_WITNESS_CACHE_BYTES=268435456 KAMOTSU_JOBS=1
file word/Kamotsu.toml '[package]
name = "word"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[library]
modules = ["word"]'
sources() { # BODY NAME
    note "offset is $1, and the other function is $2"
    file word/src/word.mkt "pub fn value() -> u8 { 12 }
pub fn $2() -> u8 { 9 }"
    file word/src/word.spec.mkt "spec fn offset(n: int) -> int { $1 }
spec fn mark(n: int) -> int { offset(n) }
pub fn value() -> u8 ensures result == mark(10);
pub fn $2() -> u8 ensures result == 9;
example value() == 12;
example value() != 11;
example $2() == 9;
example $2() != 8;"
}
# The counters of a release, or none for a command that does not search.
work_of() { # COMMAND ...
    json --package word "$@"
    grep '"kind":"witness-cache"' "$log/$step.out" > "$log/counters" || echo 'no counters' > "$log/counters"
    brief
    record 'the counters' < "$log/counters"
}
release() { work_of build --release --unreviewed --native-proofs; }
certificate=word/target/release/word.ofuda
sources 'n + 2' other
release
sources 'n + 1 + 1' other
release
sources 'n + 1 + 1' renamed
release
work_of verify --unreviewed $certificate word/target/release/word
cp $certificate rebound
note 'With an empty store'
rm -rf cache word/target
release
must cmp $certificate rebound
note 'the certificate is the same'
sources 'n + 1 + 2' renamed
release
