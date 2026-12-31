# A plan depends neither on the environment nor on where the command starts.
# The digests keep their numbers.
. "$tests/lib.sh"
profile=makoto-linear/3
diamond first -
diamond elsewhere/second -
mkdir fake home-b tmp-b home-c
for name in cc clang ld xcrun git lean lake; do
    printf '#!/bin/sh\necho hostile >&2\nexit 1\n' > "fake/$name"
    chmod +x "fake/$name"
done
plans() { # PACKAGE
    json --package "$1" plan
    json --package "$1" plan --release
    run --package "$1" why leaf
}
note 'As usual'
cd first
plans "$work/first/app"
note 'Tools that fail, other compiler variables, locale and time zone'
usual_path=$PATH usual_home=$HOME
export PATH="$work/fake:/usr/bin:/bin" HOME="$work/home-b" TMPDIR="$work/tmp-b" TZ=Asia/Tokyo LANG=ja_JP.UTF-8 LC_ALL=ja_JP.UTF-8 \
    CC=/usr/bin/false CFLAGS='-DHOSTILE=1 -O0 -g' LDFLAGS=-Wl,-hostile CPATH=/nonexistent/include LIBRARY_PATH=/nonexistent/lib \
    SDKROOT=/nonexistent/SDK DEVELOPER_DIR=/nonexistent/Developer MACOSX_DEPLOYMENT_TARGET=10.4 KAMOTSU_JOBS=1 SOURCE_DATE_EPOCH=1
cd ../elsewhere/second/app/src
plans ..
export PATH="$usual_path" LC_ALL=C TZ=UTC
unset CC CFLAGS LDFLAGS CPATH LIBRARY_PATH SDKROOT DEVELOPER_DIR MACOSX_DEPLOYMENT_TARGET SOURCE_DATE_EPOCH
note 'Another home'
export HOME="$work/home-c" LANG=fr_FR.ISO8859-1
cd "$work"
plans first/app
note 'No home'
unset HOME
json --package first/app plan
export HOME="$usual_home"
