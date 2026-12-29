#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/count_projection
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}

cp "$here/../CountTrace.lean" local
awk '{printf "%s\r\n",$0}' local >snapshot
: >empty
expect_error() {
    # shellcheck disable=SC2016 # Literal Lean tactic name.
    printf '{"fileName":"TraceTest.lean","pos":{"line":%s,"column":%s},"severity":"error","data":"Tactic `rfl` failed: a is not definitionally equal to b\\n⊢ %sPath x"}\n' "$@" >diagnostic
}
for i in 0 1 2 3 4 5; do
    "$bin" source "$i" local snapshot >snippet
    mv snippet "$i"
    set -- check "$i" local snapshot "$i"
    case "$i" in
        0)
            "$bin" "$@" 0 empty empty >out
            test ! -s out
            refuse "$@" 1 empty empty
            refuse "$@" 0 local empty
            refuse "$@" 0 empty local
            continue ;;
        1|2|3) expect_error 191 2 entry ;;
        4|5) expect_error 198 17 row ;;
    esac
    "$bin" "$@" 1 diagnostic empty >>actual
    refuse "$@" 0 diagnostic empty
    refuse "$@" 1 diagnostic local
    refuse "$@" 2 diagnostic empty
    refuse "$@" 1 empty empty
    refuse check "$i" local snapshot 0 1 diagnostic empty
done

# Digests of the exact snippets submitted to Lean by the original driver.
shasum -a 256 -c - <<'HASHES'
351c6b02fde119b32b0b4c94e2950dd780a10d60c9101666b6915fd441ed5e8a  0
b26dd7c67122472c39250724e4162a6a2613aeaa84ff867d3192897642addec0  1
9ffad27ede0ad7e2ee3bc8163a34002ff9e07f09a1e73ac114bb6ad791a3cbdb  2
e13c116ecdd1f2336992ae3bfbbcbb42d9feacc71f0df40cbd6fac86d347b8ba  3
b99d91fadae0a01117d167fc896d20af2900448774f127d1dccd12a6551fc376  4
9474ac705a4053ff06074890e41dcddb97354482e4f410844b628f2088eb4161  5
HASHES
cat >expected <<'TRANSCRIPT'
Rejected late writeback in entryProjection
Rejected missed restore in entryProjection
Rejected repeated restore MOV in entryProjection
Rejected skipped count read in rowProjection
Rejected reversed CCMP HS in rowProjection
TRANSCRIPT
"$bin" transcript >predicted
cmp expected predicted
cmp expected actual
for edit in 's/198/197/' 's/17/18/' 's/rowPath/entryPath/' 's/error/warning/' \
        's/is not/is/' 's/TraceTest/Other/' 's/rfl/simp/' 's/17/17,"x":0/'; do
    sed "$edit" diagnostic >bad
    refuse check 5 local snapshot 5 1 bad empty
done
cat diagnostic diagnostic >two
refuse check 5 local snapshot 5 1 two empty
refuse source 1 local empty
refuse source 6 local snapshot
for edit in 's/pc == 284/pc == 0/' 's/^  rfl$/  sorry/' \
            's/pc == 284/pc == 284 || pc == 284/' 's/theorem rowProjection/theorem other/'; do
    sed "$edit" local >stale
    refuse source 1 stale stale
done
echo "Checked both projections, all five mutations and Lean diagnostic controls"
