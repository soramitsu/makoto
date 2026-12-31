# `plan --workspace`.
. "$tests/lib.sh"
profile=makoto-linear/3
for pair in 'first left' 'second right'; do
    # shellcheck disable=SC2086
    set -- $pair
    package "$2" words words
    file "$2/src/words.mkt" "// $2"
    package "$1" "$1" "$1" "words=../$2"
done
file second/Kotowari.toml '[specification]
positive_examples = 3'
members() { printf '[workspace]\nmembers = [%s]\n' "$1" > Kamotsu.workspace.toml; }
run plan --workspace
members '"first", "second"'
run plan
run plan --workspace
json plan --workspace
json plan --workspace --release
json plan --workspace --member second
run plan --workspace --member second --member first
run plan --workspace --member first --member first
run plan --workspace --member missing
json plan --workspace --member missing
note 'A member that fails does not stop the others'
file first/src/words.mkt 'text'
rm -f first/src/first.mkt
run plan --workspace
json plan --workspace
note 'Descriptors'
for list in '"missing", "second"' '"second", "./second"' '"second", "../w/second"' '"first/../second"' '""' '"."' '"/absolute"' '' '1' '"second", "left"'; do
    members "$list"
    run plan --workspace
done
members '"missing", "second"'
run plan --workspace --member second
file Kamotsu.workspace.toml 'members = ["second"]'
run plan --workspace
file Kamotsu.workspace.toml '[workspace]
members = ["second"]
other = 1'
run plan --workspace
rm -f Kamotsu.workspace.toml
ln -s other Kamotsu.workspace.toml
run plan --workspace
file other '[workspace]
members = ["second"]'
run plan --workspace
rm -f other
note 'Two roots whose words come from two registries of commits'
rm -f Kamotsu.workspace.toml
publish root 1.0.0 root
catalog repos/sources.toml root-1.0.0
mkdir pinned
run --package pinned fetch --catalog repos/sources.toml --root root
members '"pinned", "second"'
json plan --workspace
tree pinned
