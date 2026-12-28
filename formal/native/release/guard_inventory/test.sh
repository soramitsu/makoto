#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/guard_inventory
else
    bin=$1
fi

digest() {
    shasum -a 256 | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/errors"; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    test ! -s "$temp/rejected"
}

# The independent inventory generator emitted these Lean declarations
# for sha2::new on the linked Norito release image.
xxd -r -p > "$temp/arm" <<'HEX'
ff0302d1fd7b07a9fdc3019189000090297d42f9290140f9a9831ff800e4006fe00301ade00302ad490000f029012c91200540ade00700ad000500ade00741ad000501ade00742ad000502ad1f3100f9a8835ff889000090297d42f9290140f93f0108eb81000054fd7b47a9ff030291c0035fd6782c0094
HEX
"$bin" scan "$here/scan.json" "$temp/arm" > "$temp/scanned"
test "$(jq -jr .inventory "$temp/scanned" | digest)" = 2c553d6b20f9df639eb82e8e9ed0d1255b6b78e3eb3889b723421421e6d50a1e
test "$(jq -jr .theorem "$temp/scanned" | digest)" = 0e5c27f825797c1f9150f46846073f4da5d1e9e20447bc302673a7556b83be12
jq '.functions[0][1] -= 1' "$here/scan.json" > "$temp/change"
reject scan "$temp/change" "$temp/arm"
jq '.rows[0].site.failure += 4' "$here/scan.json" > "$temp/change"
reject scan "$temp/change" "$temp/arm"

# Reuse the eight guarded observations, one per family. A stream proof
# contributes its own regenerated indexed-store declaration.
jq '{frame:"Frame",units:"UnitFixture",sha_fixtures:"ShaFixture",init:"Initial",
     final:"Finalizer",digest:"Digest",text:"TextEntry",update:"Update"} as $names |
    {rows,groups:[.groups[] | [.[0], $names[.[0]], 1,
         (.[1].entries // [.[1].updates[] | .declarations="indexedGuard"])]]}' \
    "$here/../guard_goals/body-observations.json" > "$temp/claims"
"$bin" claims "$temp/claims" > "$temp/summary"
test "$(jq -jr .theorems "$temp/summary" | digest)" = 6733e4a8f7c4d15a813c83556f8c4ebcc429af38aadd04c9925b7fbad32124ef
for change in '.groups[0][3][0].slot=-104' '.groups[2][3]=[]' '.groups[4][3][0].cases[0].tag=3' \
              '.groups[5][3][0].cases |= .[1:]' '.groups[7][3][0].declarations="x\nx"'; do
    jq "$change" "$temp/claims" > "$temp/change"
    reject claims "$temp/change"
done

"$bin" loans "$here/loans.json" > "$temp/loans"
test "$(jq -jr .source "$temp/loans" | digest)" = 04b1a271acc4036aa9b2b06ab76b6aefc98087e540bdfa4cf6583a299bccad0c
for change in '.[0].expected=2' '.[-1].sites=[]' '.[0].windows[0][0]="bad label"' '.[1]=.[0]'; do
    jq "$change" "$here/loans.json" > "$temp/change"
    reject loans "$temp/change"
done
echo "Release guard inventory and saved return slot claims passed"
