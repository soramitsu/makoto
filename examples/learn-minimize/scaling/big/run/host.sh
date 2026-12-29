# shellcheck shell=sh
# Sourced by big.sh and the regression run. Stage the driver and its
# BigInt library together, keeping both locks out of the checkout.
big_build() {
    pkg=$work/examples/learn-minimize/scaling/big/run
    lib=$work/std/bigint
    mkdir -p "$pkg" "$lib"
    cp -R "$here/src" "$here/Kamotsu.toml" "$pkg/"
    cp -R "$here/../../../../../std/bigint/src" "$here/../../../../../std/bigint/Kamotsu.toml" "$lib/"
    "$current" --package "$pkg" build >&2
    driver=$pkg/target/debug/big_run
}

big_fixture() {
    fixture=$work/bigsearch
    mkdir -p "$fixture/src"
    cp "$here/templates/fixture.toml" "$fixture/Kamotsu.toml"
    "$driver" 0 "$here/templates/cost.mkt.in" > "$fixture/src/cost.mkt"
    "$driver" 1 "$here/templates/contracts.mkt.in" > "$fixture/src/cost.spec.mkt"
    "$driver" 2 > "$work/plan"
}

big_measure() {
    solver=$1 side=$2 name=$3 probes=$4 threshold=$5
    set --
    if [ "$threshold" != - ]; then set -- --at-most "$threshold"; fi
    status=0
    LC_ALL=C /usr/bin/time -l "$solver" --message-format json --package "$fixture" \
        learn --item "cost::$name" --minimize --probes "$probes" "$@" \
        < /dev/null > "$work/records" 2> "$work/time" || status=$?
    if ! "$driver" 4 "$name" "$side" "$probes" "$work/records" "$work/time" "$status"; then
        echo "$solver failed for cost::$name (status $status) or returned an invalid report" >&2
        tail -c 2000 "$work/records" >&2
        tail -c 2000 "$work/time" >&2
        return 1
    fi
}
