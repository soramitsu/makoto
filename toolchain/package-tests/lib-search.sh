# `learn --superoptimize` tries changed functions, keeps those with a proof
# for all inputs and times only these. The times differ in each run, so what
# is written down is only what does not depend on them.
# shellcheck shell=sh
# shellcheck disable=SC2154,SC2034
. "$here/lib-state.sh"
timed=yes
command -v cc > /dev/null || skip 'because this host has no C compiler'
# The function to find writes through a helper that is not looked into. The
# placeholder fits each row of the inputs, which never reach the write.
transitions() { # DIRECTORY
    step_package "$1"
    sed 's/lean-loops/transitions/' "$1/Kamotsu.toml" > manifest
    mv manifest "$1/Kamotsu.toml"
    cat > "$1/src/step.mkt" << 'END'
fn advance(x: &mut u8) { x = x +% 1; }

pub fn exact(x: &mut u8, idle: bool, paused: bool) -> u8 {
    if idle { return 0; }
    if paused { return 0; }
    advance(&mut x);
    0
}

pub fn preview(x: &mut u8, idle: bool, paused: bool) -> u8 { 0 }
END
    for made in exact preview; do declared "$1" $made 'x: &mut u8, idle: bool, paused: bool' '7 => 7, true, false'; done
    printf '[[7,1,0],[9,0,1]]' > "$1/inputs.json"
}
# Run in source: a search with these limits.
search() { # DOMAIN MODE SELECTION BUDGET CONFIDENCE ARGUMENT ...
    domain=$1 mode=$2 selection=$3 budget=$4 confidence=$5
    shift 5
    learn source --superoptimize "$domain" "$mode" ../result --opaque-callees --inputs inputs.json --optimize latency \
        --selection "$selection" --search-budget "$budget" --confidence "$confidence" "$@"
}
