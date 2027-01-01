# What a release plan names for a program that needs an OpenSSL provider, on a
# host without one, and what a release does with and without the plan. A plan
# reads its needs from the words of the sources, and a build reads them from
# the compiled program, which holds every function of every linked module.
. "$here/lib.sh"
export MAKOTO_UNIX_CRYPTO='' ELAN_HOME="$work/absent" KAMOTSU_JOBS=1
clock() { # NAME_OF_THE_VARIABLE
    printf 'fn main() -> u8\n    uses time\n{\n    let %s: i64 = os_steady_ms();\n    if %s < 0 { 1 } else { 0 }\n}\n' "$1" "$1"
}
app() { # SOURCE [DEPENDENCY]
    rm -rf app
    mkdir -p app/src
    printf '%s\n' "$1" > app/src/main.mkt
    printf '%s\n' '[package]' 'name = "app"' 'version = "0.1.0"' 'edition = "2027"' '' \
        '[toolchain]' 'makoto = "0.2.0"' 'proof_profile = "makoto-linear/4"' '' \
        '[verification]' 'memory_safety = "required"' 'arithmetic_safety = "required"' \
        'functional_correctness = "required"' 'concurrency_safety = "required"' \
        'verified_dependencies = true' 'verified_codegen = false' 'allow_unproven_assumptions = false' '' \
        '[capabilities]' 'io = true' 'alloc = true' 'net = true' 'time = true' 'thread = true' > app/Kamotsu.toml
    [ $# = 1 ] || printf '\n[dependencies]\n%s\n' "$2" >> app/Kamotsu.toml
}
# The steps are not recorded: the reference program is older than the provider,
# and planned these programs with a recipe that builds none of them. So each
# requirement is stated here and noted when it is met.
asked() { # ARGUMENT ...
    step=asked status=0
    "$tool" --message-format json --package app "$@" > "$log/asked.out" 2> "$log/asked.err" || status=$?
}
must_say() { grep -q "\"code\":\"$1\"" "$log/asked.out" || { cat "$log/asked.out" "$log/asked.err" >&2; echo "$0: no $1" >&2; exit 1; }; }
# The recipe of the plan is the one with a provider, and the plan has no
# digest to approve, because the provider is missing.
planned() {
    asked plan --release --resolve-tools
    flat "$log/asked.out" > plan
    must grep -q '^\.recipe\.id "cc-.*/3"$' plan
    recipe=$(sed -n 's,^\.recipe\.id "\(.*\)/3"$,\1,p' plan)
    # One host has one recipe with a provider.
    must test "$recipe" = "${provider:=$recipe}"
    release_class=$(sed -n 's/^\.approvals\[\([0-9]*\)\]\.commands\[[0-9]*\] "build --release"$/\1/p' plan)
    must test -n "$release_class"
    if grep "^\\.approvals\\[$release_class\\]\\.approval_digest \"" plan; then
        echo "$0: the plan can be approved" >&2; exit 1; fi
    asked build --release --unreviewed --expect-plan "sha256:$(printf '%064d' 0)"
    must test "$status" != 0
    must_say K0007
    must test ! -e app/target/release
    note 'planned with the provider, which is missing: no digest, and no release with any digest (K0007)'
}
refused_release() { # CODE
    asked build --release --unreviewed
    must test "$status" != 0
    must_say "$1"
    must test ! -e app/target/release
    note "a release without a plan is refused with $1"
}
