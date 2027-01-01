# `test --bounds`. The registries are those of the Rust bounds tests at
# revision 48cecfbf.
# shellcheck disable=SC2046
. "$tests/lib.sh"
profile=makoto-linear/3
# The next version of a library whose module has its own name.
library() { # NAME VERSION SOURCE SPECIFICATION [DEPENDENCY ...]
    called=$1 number=$2 source=$3 spec=$4
    shift 4
    [ -d "$repos/$called/.git" ] || repository "$called"
    version=$number package "$repos/$called" "$called" "$called" "$@"
    printf '%s' "$source" > "$repos/$called/src/$called.mkt"
    if [ -n "$spec" ]; then printf '%s\n' "$spec" > "$repos/$called/src/$called.spec.mkt"; fi
    commit "$called" "$number"
}
empty() { called=$1 number=$2; shift 2; library "$called" "$number" '' '' "$@"; }
# A program that is edited in place, and one in the registry.
main=
editable() { # DIRECTORY [DEPENDENCY ...]
    dir=$1
    shift
    version=1.0.0 package "$dir" app - "$@"
    [ -z "$main" ] || printf '%s\n' "$main" > "$dir/src/main.mkt"
}
program() { # VERSION [DEPENDENCY ...]
    number=$1
    shift
    [ -d "$repos/app/.git" ] || repository app
    editable "$repos/app" "$@"
    edit "$repos/app/Kamotsu.toml" 'version = "1.0.0"' "version = \"$number\""
    commit app "$number"
}
begin() { cd "$work"; mkdir "$1"; repos=$work/$1/repos pins=$work/$1/pins main=; cd "$1"; note "$2"; }
index=../repos/index.toml
bounds() { run test --bounds $(reviewed "$index") "$@"; }
# The locks of the cases. The name of a run has the toolchain in it, so runs
# that have the same case are in the order of their locks.
locks() {
    for path in target/kamotsu/bounds/v1/*/*/Kamotsu.sources.lock target/kamotsu/bounds/v1/*/one/*/Kamotsu.sources.lock; do
        [ -f "$path" ] || continue
        case "${path%/*/*}" in */one) group=one ;; *) group=joint ;; esac
        printf '%s %s %s %s\n' "$group" "${path#target/kamotsu/bounds/v1/*/}" "$(sha < "$path")" "$path"
    done | LC_ALL=C sort > "$log/locks"
    while read -r _ name _ path; do
        step=$((step+1))
        cp "$path" "$log/$step.out"
        printf 'show %s %s\n' "$step" "$name" >> "$log/index"
    done < "$log/locks"
}

begin floors 'A floor that lacks an item which the root uses'
value() { printf 'pub fn value() -> u8 ensures result == %s;\nexample value() == %s;\nexample value() != 9;' "$1" "$1"; }
library other 1.0.0 'pub fn value() -> u8 { 1 }' "$(value 1)"
library other 1.2.0 'pub fn value() -> u8 { 2 }' "$(value 2)"
one='pub fn identity(x: u8) -> u8 { x }'
of_one='pub fn identity(x: u8) -> u8 ensures result == x;
example identity(1) == 1;
example identity(1) != 2;'
library hash 1.0.0 "$one" "$of_one"
library hash 1.1.0 "$one
pub fn schema(x: u8) -> u8 { x }" "$of_one
pub fn schema(x: u8) -> u8 ensures result == x;
example schema(3) == 3;
example schema(3) != 4;"
main='mod hash;
mod other;
fn main() -> u8 { hash::schema(other::value()) }
#[test]
fn hashes() { let x = hash::schema(other::value()); assert x == x; }'
editable app hash@^1.0 other@^1.0
program 1.0.0 hash@^1.0 other@^1.0
index repos/index.toml hash-1.0.0 hash-1.1.0 other-1.0.0 other-1.2.0 app-1.0.0
index repos/part.toml hash-1.0.0 hash-1.1.0 other-1.0.0 other-1.2.0
cd app
run fetch $(reviewed ../repos/part.toml)
cp Kamotsu.sources.lock ../before
index=../repos/part.toml
bounds
json test --bounds $(reviewed $index)
first=$(member run)
locks
if cmp -s Kamotsu.sources.lock ../before && [ ! -e Kamotsu.lock ]; then note 'Neither lock changed'; fi
note 'The same root elsewhere, and after a change'
mkdir ../moved
cp -R . ../moved/app
cd ../moved/app
index=../../repos/part.toml
json test --bounds $(reviewed $index)
if [ "$(member run)" = "$first" ]; then note 'the same run'; else note 'another run'; fi
edit src/main.mkt 'x == x' 'x >= x'
json test --bounds $(reviewed $index)
if [ "$(member run)" = "$first" ]; then note 'the same run'; else note 'another run'; fi
note 'The same with a pinned root'
mkdir ../../control
cd ../../control
index=../repos/index.toml
run fetch $(reviewed $index) --root app --version '^1'
bounds
locks

begin rows 'Every form of a range'
for pin in caret-1.2.0 caret-1.3.0 tilde-1.4.0 tilde-1.4.5 exact-2.3.0 least-1.1.0 least-3.0.0 wild-1.2.0 wild-1.2.7 \
    bare-1.0.0 bare-1.9.0 both-1.2.0 both-1.5.0 star-1.0.0 upper-1.0.0 strict-1.0.0 strict-1.1.0 apart-1.6.0; do empty "${pin%-*}" "${pin##*-}"; done
editable app 'caret@^1.2' 'tilde@~1.4' 'exact@=2.3' 'least@>=1.1' 'wild@1.2.*' bare@1 'both@>=1.2, <2' 'star@*' 'upper@<2' 'strict@>1.0.0' 'apart@^1.2, >1.5'
(cd pins && printf '%s\n' *-*) > names
index repos/index.toml $(cat names)
cd app
index=../repos/index.toml
run fetch $(reviewed $index)
bounds
json test --bounds $(reviewed $index)

begin missing 'A floor that is not in the index and one that was withdrawn'
empty gone 1.1.0
empty pulled 1.0.0
echo 'yanked = true' >> pins/pulled-1.0.0
empty pulled 1.1.0
empty fine 1.0.0
empty fine 1.0.1
editable app gone@^1.0 pulled@^1.0 fine@^1.0
index repos/index.toml gone-1.1.0 pulled-1.0.0 pulled-1.1.0 fine-1.0.0
index repos/longer.toml gone-1.1.0 pulled-1.0.0 pulled-1.1.0 fine-1.0.0 fine-1.0.1
index repos/other.toml gone-1.1.0 fine-1.0.0
cd app
run test --bounds --index $index
run fetch $(reviewed $index)
bounds
json test --bounds $(reviewed $index)
note 'Another index, a wrong digest and wrong arguments'
run test --bounds $(reviewed ../repos/longer.toml)
json test --bounds --index ../repos/longer.toml
run test --bounds --index ../repos/other.toml
run test --bounds --index $index --expect-index "sha256:$(printf '%064d' 0)"
run test --bounds --index ../repos/absent.toml
run test --bounds
json test --bounds
for words in --native --workspace '--member a' '--replace fine=../elsewhere' '--pin fine=1.0.0' --index '--index --pin' --bounds extra \
    "--expect-index sha256:$(printf '%064d' 0)" "--index $index --expect-index x" "--index $index --index $index" "--index $index --pin" \
    "--index $index --pin fine" "--index $index --pin fine=1" "--index $index --pin Fine=1.0.0" "--index $index --pin fine=1.0.0 --pin fine=1.0.1" \
    "--expect-plan sha256:$(printf '%064d' 0)" --coverage "--index $index --sched-seed 1"; do
    # shellcheck disable=SC2086
    run test --bounds $words
done

begin conflicts 'Floors that do not fit together'
empty leaf 1.0.0
empty leaf 2.0.0
empty left 1.0.0 leaf@^1
empty left 1.1.0 leaf@^2
empty right 1.0.0 leaf@^2
empty right 1.1.0 leaf@^2
empty a 1.0.0 leaf@^1
empty a 1.1.0
empty b 1.0.0 leaf@^2
empty b 1.1.0
index repos/index.toml leaf-1.0.0 leaf-2.0.0 left-1.0.0 left-1.1.0 right-1.0.0 right-1.1.0 a-1.0.0 a-1.1.0 b-1.0.0 b-1.1.0
editable diamond left@^1.0 right@^1.0
editable joint a@^1.0 b@^1.0
for name in diamond joint; do
    cd $name
    run fetch $(reviewed $index)
    bounds
    json test --bounds $(reviewed $index)
    cd ..
done

begin proof 'A floor with a weaker contract'
p='pub fn value() -> u8 { 12 }'
of_p() { printf 'pub fn value() -> u8 ensures %s;\nexample value() == 12;\nexample value() != 11;' "$1"; }
library p 1.0.0 "$p" "$(of_p 'result >= 12')"
library p 1.1.0 "$p" "$(of_p 'result == 12')"
main='mod p;
fn main() -> u8 { let v = p::value(); v + 200 }'
program 1.0.0 p@^1.0
program 1.1.0 p@^1.1
index repos/index.toml p-1.0.0 p-1.1.0 app-1.0.0 app-1.1.0
mkdir control
cd control
run fetch $(reviewed $index) --root app --version '^1' --pin app=1.0.0
bounds
json test --bounds $(reviewed $index)

begin none 'Roots without a direct range'
empty leaf 1.0.0
index repos/index.toml leaf-1.0.0
mkdir lone member
cd lone
main='mod util;
fn main() -> u8 { util::one() }
#[test]
fn one() { let x = util::one(); assert x == 1; }'
editable app util=../util
version=1.0.0 package util util util
file util/src/util.mkt 'pub fn one() -> u8 { 1 }'
file util/src/util.spec.mkt 'pub fn one() -> u8 ensures result == 1;
example one() == 1;
example one() != 2;'
cd app
run test --bounds
json test --bounds
run test --bounds --index ../../repos/index.toml
tree .
note 'A test that fails'
printf '#[test]\nfn wrong() { assert false; }\n' >> src/main.mkt
run test --bounds
cd ../../member
main=
editable app local=../local
version=1.0.0 package local local local leaf@^1
printf '' > local/src/local.mkt
cd app
index=../../repos/index.toml
run fetch $(reviewed $index)
run test --bounds
json test --bounds
locks
index=../repos/index.toml

begin clock 'A test that reads a clock without values'
mkdir -p src
file Kamotsu.toml '[package]
name = "app"
version = "1.0.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
time = true'
file src/main.mkt 'fn main() {}
#[test]
fn late() uses time { let t = os_unix_ms(); assert t == t; }'
run test --bounds
json test --bounds

begin paths 'Path declarations of pinned packages, operator pins and existing locks'
empty helper 1.0.0
empty helper 1.1.0
empty oldhelper 1.0.0
empty util 1.0.0 oldhelper=../oldhelper
empty util 1.1.0 helper=../helper
empty other 1.0.0
empty other 1.2.0
index repos/index.toml helper-1.0.0 helper-1.1.0 oldhelper-1.0.0 util-1.0.0 util-1.1.0 other-1.0.0 other-1.2.0
editable app util@^1.0 other@^1.0
cd app
run fetch $(reviewed $index) --pin helper=1.0.0
bounds
json test --bounds $(reviewed $index)
first=$(member run)
bounds --pin oldhelper=1.0.0 --pin helper=1.1.0
json test --bounds $(reviewed $index) --pin helper=1.1.0 --pin oldhelper=1.0.0
pinned=$(member run)
if [ "$pinned" = "$first" ]; then note 'the same run'; else note 'another run'; fi
bounds --pin other=1.2.0
bounds --pin app=9.0.0
note 'A lock of an earlier run that was changed'
echo >> "target/kamotsu/bounds/v1/$pinned/one/6f74686572/Kamotsu.sources.lock"
bounds --pin oldhelper=1.0.0 --pin helper=1.1.0
json test --bounds $(reviewed $index) --pin oldhelper=1.0.0 --pin helper=1.1.0

begin late 'A path declaration that is found after another release was chosen'
empty c 1.0.0
empty c 1.5.0
empty n 1.0.0 c=../c
empty m 1.0.0 n@^1
empty a 1.0.0 c@^1
index repos/index.toml a-1.0.0 m-1.0.0 n-1.0.0 c-1.0.0 c-1.5.0
editable app a@^1 m@^1
cd app
run fetch $(reviewed $index) --pin c=1.0.0
bounds
json test --bounds $(reviewed $index)
locks
bounds --pin c=1.5.0
locks

begin start 'A release of the starting lock that was withdrawn'
empty helper 1.0.0
empty helper 1.1.0
cp pins/helper-1.0.0 pins/kept
for parent in zparent aparent none; do
    if [ "$parent" = none ]; then parent=zparent; empty zparent 1.0.0; else empty "$parent" 1.0.0 helper=../helper; fi
    empty left 1.0.0 helper@^1 "$parent@^1"
    index repos/index.toml "$parent-1.0.0" left-1.0.0 helper-1.0.0 helper-1.1.0
    editable app left@^1
    cd app
    run fetch $(reviewed $index) --pin helper=1.0.0
    echo 'yanked = true' >> ../pins/helper-1.0.0
    index ../repos/index.toml "$parent-1.0.0" left-1.0.0 helper-1.0.0 helper-1.1.0
    bounds
    json test --bounds $(reviewed $index)
    index ../repos/index.toml "$parent-1.0.0" left-1.0.0 helper-1.0.0
    bounds
    cp ../pins/kept ../pins/helper-1.0.0
    cd ..
    rm -rf "${work:?}/start/app"
done

begin pinned 'Two selections of the same sources'
empty p 1.0.0
empty p 1.1.0
main='fn main() {}'
program 1.0.0 p@^1.0
index repos/index.toml p-1.0.0 p-1.1.0 app-1.0.0
for range in ^1 =1.0.0; do
    mkdir "root$range"
    cd "root$range"
    run fetch $(reviewed $index) --root app --version "$range"
    json test --bounds $(reviewed $index)
    member closure > ../closure"$range"
    member run > ../run"$range"
    cd ..
done
if cmp -s closure^1 closure=1.0.0; then note 'the same closure'; else note 'another closure'; fi
if cmp -s run^1 run=1.0.0; then note 'the same run'; else note 'another run'; fi
note 'The proof lock that a case uses was read with the root'
cd root^1
run prove
json test --bounds $(reviewed $index)
path=target/kamotsu/bounds/v1/$(member run)/one/70/Kamotsu.sources.lock
# A git that exchanges the proof lock, when a case fetches its release. The lock
# was read by then.
mkdir ../tools
git=$(command -v git)
cat > ../tools/git << END
#!/bin/sh
if [ -f "$PWD/Kamotsu.lock" ]; then
    rm "$PWD/Kamotsu.lock"
    mkdir "$PWD/Kamotsu.lock"
fi
exec "$git" "\$@"
END
chmod +x ../tools/git
rm -rf "objects/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/p-1.0.0")"
usual=$PATH
export PATH="$work/pinned/tools:$usual"
bounds
export PATH="$usual"
if [ -d Kamotsu.lock ]; then note 'The proof lock is a directory now'; else note 'The proof lock is a file'; fi
# A deliberate difference: this program reads a lock only from a regular file,
# because a pipe can keep it waiting for ever. See corrections.awk.
note 'A named pipe in the place of the source lock of a case'
rmdir Kamotsu.lock
run prove
cp "$path" ../kept
rm -f "$path"
mkfifo "$path"
cat ../kept > "$path" &
writer=$!
if "$tool" test --bounds $(reviewed $index) > ../pipe 2>&1; then note 'The named pipe is read'
elif grep -q '/one/70/Kamotsu\.sources\.lock: Invalid argument (os error 22)$' ../pipe; then note 'The named pipe is refused: Invalid argument'
else note "Another failure: $(cat ../pipe)"; fi
kill "$writer" 2> /dev/null || :
wait "$writer" || :
