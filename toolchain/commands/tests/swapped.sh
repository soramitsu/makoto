# One proposal in which an editable package becomes a pinned one, a pinned
# one becomes editable and a third is forced to another major version. The
# packages are those of the Rust command tests at revision 48cecfbf. At the
# end eight processes write different records to one name.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/3
# Modules without items, which no specification policy refuses.
released() { publish "$1" "$2" "$1"; file "$repos/$1/src/$1.mkt" "// $1 $2"; commit "$1" "$2"; }
for name in left right leaf; do released $name 1.0.0; done
released leaf 2.0.0
index "$repos/index.toml" leaf-1.0.0 leaf-2.0.0 left-1.0.0 right-1.0.0
file=../repos/index.toml
set_up() { # EDITABLE PINNED MAJOR
    package "app/$1" "$1" "$1"
    package app app app "$1=$1" "$2@^1" "leaf@^$3"
    for path in "app/$1/src/$1" app/src/app; do file "$path.mkt" '// no items'; done
}
same() { if cmp -s Kamotsu.sources.lock ../before; then note 'The lock is that of before'; else note 'The lock is another one'; fi; }
set_up left right 1
cd app
# shellcheck disable=SC2046
run fetch $(reviewed $file)
cp Kamotsu.sources.lock ../before
json update --index $file --preview
cd ..
set_up right left 2
cd app
for name in left right other; do json update $name --index $file --preview; done
json update --index $file --preview
proposal=$(member proposal_digest)
run update --index $file --preview
same
json update --index $file --apply "$proposal"
same
json why leaf
json check
note 'Eight writers of one name'
cd ..
mkdir shared
for number in 1 2 3 4 5 6 7 8; do
    package "own/p$number" "p$number" "p$number"
    "$tool" --package "own/p$number" plan --emit "own/$number.json" --for check > "$log/writer.$number" 2>&1
done
for number in 1 2 3 4 5 6 7 8; do
    "$tool" --package "own/p$number" plan --emit shared/record.json --for check >> "$log/writer.$number" 2>&1 &
done
wait
whole=0
for number in 1 2 3 4 5 6 7 8; do if cmp -s "own/$number.json" shared/record.json; then whole=$((whole+1)); fi; done
note "$whole of the eight records is there, in $(ls -A shared)"
