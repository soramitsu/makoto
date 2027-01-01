# Bounds that start from a lock with a release that was withdrawn later, and
# audits of exact pins. The packages are those of two Rust tests at revision
# 48cecfbf,
# a_yanked_starting_release_survives_a_bounds_case_exactly_where_a_path_holds_it
# and auditing_exact_pins_uses_verified_manifest_versions_and_full_pin_identity.
# shellcheck disable=SC2046
. "$tests/lib.sh"
profile=makoto-linear/3 bare=yes
index=../repos/index.toml
begin() { cd "$work"; mkdir "$1"; cd "$1"; repos=$work/$1/repos pins=$work/$1/pins; note "$2"; }
# The program `app` asks for left, and left for helper and PARENT. Its lock
# has helper 1.0.0, which the index that it was last updated with withdrew.
start() { # PARENT 1.0.0 PARENT [DEPENDENCY OF PARENT]
    parent=$1
    publish helper 1.0.0 helper
    publish helper 1.1.0 helper
    publish "$@"
    publish left 1.0.0 left helper@^1 "$parent@^1"
    package app app - left@^1
    offer "$repos/index.toml" helper-1.1.0
    cd app
    run fetch $(reviewed $index) --pin helper=1.0.0
    echo 'yanked = true' >> "$pins/helper-1.0.0"
    offer $index helper-1.1.0
    take
}
offer() { to=$1; shift; index "$to" "$parent-1.0.0" left-1.0.0 helper-1.0.0 "$@"; }
# Take over the new index, which moves no package.
take() {
    run update left $(reviewed $index) --preview
    json update left $(reviewed $index) --preview
    run update left $(reviewed $index) --apply "$(member proposal_digest)"
    cp Kamotsu.sources.lock ../before
}
bounds() {
    run test --bounds $(reviewed $index)
    json test --bounds $(reviewed $index)
    for lock in target/kamotsu/bounds/v1/*/joint/Kamotsu.sources.lock target/kamotsu/bounds/v1/*/one/*/Kamotsu.sources.lock; do
        [ -f "$lock" ] || continue
        note "${lock#target/kamotsu/bounds/v1/*/}: $(sed '1,/^\[registry.versions\]/d' "$lock" | tr '\n' ' ')"
    done
    if cmp -s Kamotsu.sources.lock ../before; then note 'The lock is that of before'; else note 'The lock changed'; fi
}

begin after 'A withdrawn release that a path holds, found before the path'
start zparent 1.0.0 zparent helper=../helper
bounds

begin early 'The same, found after the path'
start aparent 1.0.0 aparent helper=../helper
bounds

begin free 'A withdrawn release that nothing holds'
start zparent 1.0.0 zparent
bounds
note 'The same without another release'
offer $index
rm -rf "${work:?}/free/app/target"
take
bounds

begin exact 'An audit of exact pins'
publish leaf 1.2.3 leaf
publish app 1.0.0 app leaf=../leaf
catalog repos/sources.toml app-1.0.0 leaf-1.2.3
mkdir control
cd control
json fetch --catalog ../repos/sources.toml --root app
cp Kamotsu.sources.lock ../before
# The index knows app from another commit, and leaf with a notice.
object=objects/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/leaf-1.2.3")
sed "s/^revision = .*/revision = \"$(printf '%040d' 0 | tr 0 b)\"/" "$pins/app-1.0.0" > ../other
mv ../other "$pins/app-1.0.0"
printf 'yanked = true\nadvisory = "Use a newer release"\n' >> "$pins/leaf-1.2.3"
index $index app-1.0.0 leaf-1.2.3
json audit $(reviewed $index)
run audit $(reviewed $index)
note 'An object that was changed'
echo '// modified' > "$object/src/leaf.mkt"
json audit $(reviewed $index)
run audit $(reviewed $index)
if cmp -s Kamotsu.sources.lock ../before; then note 'The lock is that of before'; else note 'The lock changed'; fi
