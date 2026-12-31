# `learn --equivalence lean-full-state`: Lean checks that two functions give
# the same result and leave the same mutable state, whatever the functions
# reply that both call. Every replay makes the theorem again and checks it.
# shellcheck shell=sh
# shellcheck disable=SC2154
. "$here/lib.sh"
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=1
absent=$work/absent-elan
with_lean() {
    [ -x "$elan/toolchains/leanprover--lean4---v4.30.0/bin/lean" ] || skip 'because the pinned Lean 4.30.0 is not installed'
    export ELAN_HOME="$elan"
}
step_package() { # DIRECTORY
    mkdir -p "$1/src"
    printf '[package]\nname = "lean-loops"\nversion = "0.1.0"\nedition = "2027"\n[toolchain]\nmakoto = "0.2.0"\nproof_profile = "makoto-linear/4"\n[library]\nmodules = ["step"]\n' > "$1/Kamotsu.toml"
    : > "$1/src/step.mkt"
    : > "$1/src/step.spec.mkt"
}
# A public function with a contract and examples that no change to its body
# can break, so that only the comparison finds one.
declared() { # DIRECTORY NAME PARAMETERS EXAMPLE
    printf 'pub fn %s(%s) -> u8 ensures result == 0;\nexample %s(%s) == 0;\nexample %s(%s) != 1;\n' "$2" "$3" "$2" "$4" "$2" "$4" >> "$1/src/step.spec.mkt"
}
defined() { printf 'pub fn %s(%s) -> u8 { %s }\n' "$2" "$3" "$4" >> "$1/src/step.mkt"; } # DIRECTORY NAME PARAMETERS BODY
# Two nested loops that call touch. The second function has INNER there.
loops() { # DIRECTORY INNER
    rm -rf "$1"
    step_package "$1"
    printf '%s\n' 'fn touch(state:&mut u8, x:u8) { state = state +% x; }' 'fn identical(state:&mut u8, x:u8) { state = state +% x; }' > "$1/src/step.mkt"
    for made in exact preview; do
        body='touch(&mut state, j);'
        [ $made = exact ] || body=$2
        declared "$1" $made 'n:u8, m:u8, state:&mut u8' '0, 0, 7 => 7'
        defined "$1" $made 'n:u8, m:u8, state:&mut u8' "
    let mut i = 0u8;
    while i < n invariant i <= n decreases n - i {
        let mut j = 0u8;
        while j < m invariant j <= m decreases m - j {
            $body
            j += 1;
        }
        i += 1;
    }
    0
"
    done
}
# No row of the inputs and no example reaches the write.
switches() { # DIRECTORY
    step_package "$1"
    for made in exact preview; do
        declared "$1" $made 's:&mut u8, idle:bool, paused:bool' '7 => 7, true, false'
        defined "$1" $made 's:&mut u8, idle:bool, paused:bool' '
    if idle { return 0; }
    if paused { return 0; }
    s = s +% 1;
    0
'
    done
    printf '[[7,1,0],[9,0,1]]' > "$1/inputs.json"
}
# The digest of the kernel is that of the Lean of this host.
hosted() {
    sed -E 's/("?kernel_digest"?[: ]+)"sha256:[0-9a-f]{64}"/\1"KERNEL"/' "$log/$step.out" > "$log/hosted"
    mv "$log/hosted" "$log/$step.out"
}
# After `timed=yes` the times of this host choose the function, so the reports
# are left out here, and with a replay also the number of its goals. The part
# looks at the files of the reports.
choices() { # [KIND]
    [ -n "${timed:-}" ] || return 0
    grep -vE "\"kind\":\"(equivalence|latency|synthesis${1:+|$1})\"" "$log/$step.out" > "$log/chosen" || :
    mv "$log/chosen" "$log/$step.out"
}
# Run in PACKAGE: learn ACTION for the inputs of DOMAIN.
learn() { # PACKAGE ACTION DOMAIN MODE OUT ARGUMENT ...
    learn_in=$1 action=$2 domain=$3 mode=$4 out=$5
    shift 5
    cd "$learn_in"
    json learn "$action" --item step::exact --as step::preview --prove-equivalent "$domain" --equivalence "$mode" --out "$out" "$@"
    cd "$work"
    cp "$log/$step.out" said
    choices
    brief
    hosted
}
replay() { # PACKAGE ARGUMENT ...
    cd "$1"
    shift
    json learn --check-equivalence "$@"
    cd "$work"
    cp "$log/$step.out" said
    choices witness-cache
    brief
    hosted
}
native='--inputs inputs.json --optimize latency --selection native'
proved() { must test "$status" = 0; }
refuses() { must test "$status" != 0; must grep -q '"code":"K0603"' said; }
without_lean() { must grep -q W0001 said; }
# The report has these members, given one in a line.
states() { while read -r member; do must grep -qxF ".$member" "$1"; done; }
# A member of a file, and all members below a path without the path.
value() { PLACE=".$2 " awk 'index($0, ENVIRON["PLACE"]) == 1 { print substr($0, length(ENVIRON["PLACE"]) + 1) }' "$1"; }
below() { PLACE=".$2" awk 'index($0, ENVIRON["PLACE"]) == 1 { print substr($0, length(ENVIRON["PLACE"]) + 1) }' "$1"; }
