# The seven packages under examples/0.2 (kotowari/09 section 4).
. "$here/lib.sh"
export KAMOTSU_EVIDENCE_CACHE="$work/evidence"
# A copy with the packages that it links beside it.
example() { # NAME [DIRECTORY]
    in=${2:-.}
    rm -rf "${in:?}/$1"
    copy "$root/examples/0.2/$1" "$in/$1"
    if [ "$1" = echo ]; then rm -rf "$in/net"; copy "$root/examples/0.2/net" "$in/net"; fi
    chmod -R u+w "$in/$1"
    pkg=$in/$1
}
# Checked, proved, tested, released and verified under the policy beside it,
# with Lean hidden.
whole() { # NAME
    note "$1"
    example "$1"
    accepted "$1"
    json --package "$1" test
    brief
    cd "$1"
    json build --release --unreviewed
    brief
    json verify --unreviewed --policy Kotowari.toml "target/release/$1.ofuda" "target/release/$1"
    brief
    cd ..
}
