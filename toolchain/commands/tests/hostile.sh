# Two releases of the same sources have the same bytes, wherever they are and
# whatever the environment says. The packages, the environments and what has to
# hold are those of `host_environment_does_not_change_releases` in
# crates/kamotsu/tests/replace_and_approval.rs at revision ffcb95ce7, whose
# plans are in environment.sh. Each release starts with an empty witness store.
. "$tests/lib.sh"
profile=makoto-linear/3
for place in first elsewhere/second; do
    bare=yes
    diamond "$place" -
    bare=
    file "$place/leaf/src/word.mkt" 'pub fn value() -> u8 { 12 }'
    file "$place/leaf/src/word.spec.mkt" 'pub fn value() -> u8 ensures result == 12;
example value() == 12;
example value() != 11;'
done
mkdir fake home-a home-b tmp-b
for name in cc clang ld xcrun git lean lake; do
    printf '#!/bin/sh\necho hostile >&2\nexit 1\n' > "fake/$name"
    chmod +x "fake/$name"
done
unset KAMOTSU_EVIDENCE_CACHE KAMOTSU_JOBS
export ELAN_HOME="$work/no-elan"
note 'As usual'
export PATH=/usr/bin:/bin HOME="$work/home-a" XDG_CACHE_HOME="$work/cache-a" TZ=UTC LANG=C LC_ALL=C
cd first
json --package "$work/first/app" plan --release --resolve-tools
approved=$(approval 'build --release')
run --package "$work/first/app" build --release --unreviewed --expect-plan "$approved"
# This one uses as many workers as the machine has. Their number, the order
# of their answers and which of two equal goals is searched are left out.
grep -v ' producing evidence for \| accepted word::\| native witnesses for ' "$log/$step.err" > "$log/kept"
mv "$log/kept" "$log/$step.err"
note 'Tools that fail, other compiler variables, locale and time zone'
export PATH="$work/fake:/usr/bin:/bin" HOME="$work/home-b" XDG_CACHE_HOME="$work/cache-b" TMPDIR="$work/tmp-b" \
    TZ=Asia/Tokyo LANG=ja_JP.UTF-8 LC_ALL=ja_JP.UTF-8 \
    CC=/usr/bin/false CFLAGS='-DHOSTILE=1 -O0 -g' LDFLAGS=-Wl,-hostile CPATH=/nonexistent/include LIBRARY_PATH=/nonexistent/lib \
    SDKROOT=/nonexistent/SDK DEVELOPER_DIR=/nonexistent/Developer MACOSX_DEPLOYMENT_TARGET=10.4 KAMOTSU_JOBS=1 SOURCE_DATE_EPOCH=1
cd ../elsewhere/second/app/src
json --package .. plan --release --resolve-tools
[ "$approved" != "$(approval 'build --release')" ] || note 'the approval is the same'
run --package .. build --release --unreviewed --expect-plan "$approved"
cd "$work"
export PATH=/usr/bin:/bin LC_ALL=C
unset CC CFLAGS LDFLAGS CPATH LIBRARY_PATH SDKROOT DEVELOPER_DIR MACOSX_DEPLOYMENT_TARGET SOURCE_DATE_EPOCH
note 'Every file of both releases'
note "$(cd first/app/target/release && echo ./* | tr '\n' ' ')with $(find first/app/target/release/app.evidence -type f | wc -l | tr -d ' ') objects"
if diff -r first/app/target/release/ elsewhere/second/app/target/release/ > "$log/diff" 2>&1; then note 'the same names and bytes'; else note "they differ: $(wc -l < "$log/diff") lines"; fi
cmp first/app/target/release/app elsewhere/second/app/target/release/app > "$log/diff" 2>&1 || note 'the programs differ'
cmp first/app/target/release/app.ofuda elsewhere/second/app/target/release/app.ofuda > "$log/diff" 2>&1 || note 'the certificates differ'
cmp first/app/Kamotsu.lock elsewhere/second/app/Kamotsu.lock > "$log/diff" 2>&1 || note 'the locks differ'
for store in cache-a cache-b; do [ -d "$store/kamotsu/witnesses/v2" ] && note "$store has a witness store"; done
