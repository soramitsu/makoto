# A stored witness counts for an unchanged goal in a changed program, and an
# object that proves nothing is replaced, even in the place of the witness.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1 KAMOTSU_EVIDENCE_CACHE=$work/store
profile=makoto-linear/4 language=0.2.0
package app app -
cd app
program() { # FUNCTION BODY VALUE
    file src/main.mkt "spec fn add_one(x: int) -> int { $2 }
spec fn outer(x: int) -> int { add_one(x) }
spec fn unrelated() -> int { $3 }
fn $1(x: u8) {
    assert outer(x as int) == (x as int) + 1;
}
fn main() {}"
}
# The objects are in directories that the keys of the goals name.
objects() { find "$work/store" -name evidence | LC_ALL=C sort; }
same() { if cmp -s "$1" "$2"; then note "$3 is $4"; else note "$3 is not $4"; fi; }
program check_value 'x + 1' 4
run prove
objects > ../first
note "Objects: $(wc -l < ../first | tr -d ' ')"
object=$(cat ../first)
cp "$object" ../original

note 'Another name and another definition that the goal does not use'
program renamed 'x + 1' 5
run prove
objects > ../second
same ../first ../second 'The place of the object' 'that of the first program'
same "$object" ../original 'The object' 'as before'
cp Kamotsu.lock ../warm.lock
export KAMOTSU_EVIDENCE_CACHE=off
rm Kamotsu.lock
run prove
same Kamotsu.lock ../warm.lock 'The lock with a search' 'that with the stored witness'

note 'Objects that prove nothing, in the place of the witness'
export KAMOTSU_EVIDENCE_CACHE=$work/other
run prove
cp "$(find "$work/other" -name evidence)" ../cold
export KAMOTSU_EVIDENCE_CACHE=$work/store
for change in 's/$/ /' 's/"weights":\[\[1\]\]/"weights":[]/'; do
    printf '%s' "$(sed "$change" ../original)" > ../changed
    same ../changed ../original 'The changed object' 'the original'
    cat ../changed > "$object"
    run prove
    same "$object" ../cold 'The object' 'that of a search'
done

note 'A definition that the goal reaches through another one'
program renamed 'x + 2' 5
cat ../original > "$object"
run prove
objects > ../third
same ../first ../third 'The list of objects' 'as before'
same "$object" ../original 'The object' 'as before'
