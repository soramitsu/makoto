#!/bin/sh
# Two clients depend on the same leaf and use distinct declarations
# named Cell. The independent inventories visit the leaf once. Its
# position in this archive differs from its dependency traversal order.
set -eu
export LC_ALL=C
d=$1
driver=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-graph.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

refuse() {
    expected=$1
    shift
    status=0
    "$@" > "$work/out" 2> "$work/err" || status=$?
    if [ "$status" != "$expected" ] || [ -s "$work/out" ]; then
        echo "Expected refusal $expected without output from $*" >&2
        exit 1
    fi
}

exercise() {
    home=$work/$1
    pin=$pins/$2
    root=$home/client
    cp -R "$pins/diamond" "$home"
    wire=$work/$1.wire
    if [ "$1" = old ]; then
        for mod in left client; do
            sed 's/makoto = "0.2.0"/makoto = "0.1.0"/' "$pins/diamond/$mod/Kamotsu.toml" > "$home/$mod/Kamotsu.toml"
        done
        candidate=source-archive-candidate-v17
        previous=source-archive-candidate-v16
        issue=issue-selections-v17
        replay=source-selections-v17
        check=source-archive-v17
    else
        candidate=source-model-candidate-v6
        previous=source-model-candidate-v5
        issue=issue-model-selections-v6
        replay=source-model-selections-v6
        check=source-model-v6
    fi
    "$driver" lock "$root" > "$work/lock"
    "$d" "$candidate" "$root" "$work/lock" > "$work/candidate"
    cmp "$pin" "$work/candidate"
    refuse 1 "$d" "$previous" "$root" "$work/lock"
    "$d" "$issue" "$root" "$pin" > "$wire"
    [ "$(wc -l < "$wire")" -eq 12 ]
    awk -F '"' '{print $12}' "$wire" | cmp - "$work/ids"
    for action in build build-checked; do
        "$d" "$replay" "$root" "$pin" "$wire" "--$action" > "$work/verified.c"
        "$driver" "$action-locked" "$root" "$work/lock" > "$work/locked.c"
        cmp "$work/verified.c" "$work/locked.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/verified.c" -o "$work/test"
        "$work/test"
    done
    sed '3p' "$wire" > "$work/duplicate"
    refuse 1 "$d" "$replay" "$root" "$pin" "$work/duplicate" --build

    # Mutating just the shared leaf changes one goal in each version.
    sed 's/{ v }/{ 0 }/' "$pins/diamond/zleaf/src/zleaf.mkt" > "$home/zleaf/src/zleaf.mkt"
    refuse 1 "$d" "$issue" "$root" "$pin"
    refuse 1 "$d" "$candidate" "$root" "$work/lock"
    "$driver" lock "$root" > "$work/fresh"
    refuse 3 "$d" "$candidate" "$root" "$work/fresh"
    IFS= read -r record
    printf '%s\n' "$record" > "$work/bad.pin"
    sed -e "s/\"base\":\"sha256:[0-9a-f]*\"/\"base\":\"$3\"/" \
        -e "3s/\"goal\":\"sha256:[0-9a-f]*\"/\"goal\":\"$4\"/" \
        -e "3s/\"ordinary\":\"sha256:[0-9a-f]*\"/\"ordinary\":\"$4\"/" "$wire" > "$work/rebound"
    rc=0
    "$d" "$check" "$root" "$work/bad.pin" > "$work/report" || rc=$?
    [ "$rc" = 3 ]
    grep '^open ' "$work/report" | cmp - "$work/open"
    refuse 1 "$d" "$issue" "$root" "$work/bad.pin"
    refuse 1 "$d" "$replay" "$root" "$work/bad.pin" "$work/rebound" --build-checked
}
printf '%s\n' 'open zleaf::copy#s0.postcondition.1' > "$work/open"
cat > "$work/ids" <<'IDS'
left::copy#s3.postcondition.1
right::copy#s3.postcondition.1
zleaf::copy#s0.postcondition.1
client::copy#s2.postcondition.1
left::@example1#d.example.1
left::@example1#d.example.2
right::@example1#d.example.1
right::@example1#d.example.2
zleaf::@example1#d.example.1
zleaf::@example1#d.example.2
client::@example1#d.example.1
client::@example1#d.example.2
IDS
exercise old diamond-v17.pin sha256:d0459ae644794e219894f6aaafb753124fb5b17f5ec4c52e93f699aeabf2eaf3 sha256:942e474c6071a06f2407ff55ce35292c1ac5b37a55783fb02cc77e4e25812716 <<'FALSE'
makoto-source-archive/17 archive-coverage-v171 sha256:299277bf34707af12d59af98db557dd0c9fc2fcbbc09e968a211a457ecff65d3 sha256:a0272198aa34d5358e570b8c4eac9918506962ff6787e2eea460da494376fada 12
FALSE
exercise mixed diamond.pin sha256:5788410d8256424c21fa3f23fc623209fae732f78aa67d80d3dc7885ebd766f4 sha256:83eced15a8c2c8d3dba3e0422f0c6ac713a9057298f65e52d9fda6e3fba85385 <<'FALSE'
makoto-source-model/6 archive-coverage-v172 sha256:334d669b1d0e002a866ccd897e930618b747873e96752ea9fa001e5b3cdd30de sha256:a0272198aa34d5358e570b8c4eac9918506962ff6787e2eea460da494376fada sha256:a0272198aa34d5358e570b8c4eac9918506962ff6787e2eea460da494376fada 12
FALSE

# The resolver also enforces version direction, package uniqueness
# and acyclicity on the original source closure.
for fault in version route cycle; do
    target=$work/$fault
    cp -R "$pins/diamond" "$target"
    case $fault in
        version)
            sed 's/makoto = "0.1.0"/makoto = "0.2.0"/' "$pins/diamond/zleaf/Kamotsu.toml" > "$target/zleaf/Kamotsu.toml"
            ;;
        route)
            cp -R "$target/zleaf" "$target/other"
            sed 's@../zleaf@../other@' "$pins/diamond/right/Kamotsu.toml" > "$target/right/Kamotsu.toml"
            ;;
        cycle)
            printf '\n[dependencies]\nright = { path = "../right" }\n' >> "$target/zleaf/Kamotsu.toml"
            ;;
    esac
    refuse 1 "$driver" lock "$target/client"
done
echo 'Replayed both shared dependency graphs and rejected rebound false leaf goals, conflicting routes, version inversions and cycles.'
