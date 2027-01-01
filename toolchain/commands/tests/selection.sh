# A valid source lock that is not the lock of its pinned manifests: another
# root, or the pin of a release that asks for something else.
# shellcheck disable=SC2046
. "$tests/lib.sh"
profile=makoto-linear/3
lock=Kamotsu.sources.lock
index=../repos/index.toml
publish leaf 1.0.0 leaf
publish leaf 2.0.0 leaf
publish other 1.0.0 other
publish tree 1.0.0 tree leaf=../leaf
catalog repos/catalog.toml tree-1.0.0 leaf-1.0.0
mkdir control plain
cd control
# Three releases of app with the same version. The store gets each of them.
for asks in 'leaf@^2 other@^1' 'leaf@^1 other@>=1.0' 'leaf@^1 other@^1'; do
    # shellcheck disable=SC2086
    publish app 1.0.0 app $asks
    count=$((${count:-0}+1))
    cp "$pins/app-1.0.0" "$work/pin$count"
    index $index app-1.0.0 leaf-1.0.0 leaf-2.0.0 other-1.0.0
    rm -f $lock
    json fetch $(reviewed $index) --root app --version ^1
done
cp $lock "$work/whole"
stated() {
    run fetch
    run plan
    json plan
}
note 'Another root'
sed 's/^root = "app"$/root = "leaf"/' "$work/whole" > $lock
stated
field() { sed -n "s/^$2 = \"\(.*\)\"$/\1/p" "$1"; }
pinned() { # NUMBER TITLE
    note "$2"
    sed "s/$(field "$work/pin3" revision)/$(field "$work/pin$1" revision)/
        s/$(field "$work/pin3" sha256)/$(field "$work/pin$1" sha256)/" "$work/whole" > $lock
    stated
}
pinned 1 'The pin of a release that asks for another version of leaf'
pinned 2 'The pin of a release that asks for another range of other'
note 'Another root of a lock without a registry'
cd ../plain
run fetch --catalog ../repos/catalog.toml --root tree
cp $lock "$work/whole"
sed 's/^root = "tree"$/root = "leaf"/' "$work/whole" > $lock
stated
