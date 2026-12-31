# The native profiles 1 and 2 in a manifest or a lock select the current one,
# and a locked build says that the identity differs. A partial proof and a
# release that fails leave the lock as it was.
. "$here/lib-profile.sh"
start=$PWD
for profile in makoto-linear/1 makoto-linear/2; do
    note "$profile"
    scaffold "of-${profile#*/}"
    once Kamotsu.toml "$native" "proof_profile = \"$profile\"
"
    json check
    brief
    json prove
    brief
    recorded

    once Kamotsu.toml "proof_profile = \"$profile\"
" "$lean"
    once Kamotsu.lock 'saniwa_profile = "makoto-linear/3"' "saniwa_profile = \"$profile\""
    cp Kamotsu.lock ../before
    json build --release --unreviewed --locked
    brief
    kept ../before
    json prove --item main::main
    brief
    kept ../before
    cp src/main.mkt ../source
    printf 'fn main() { assert false; }\n' > src/main.mkt
    json build --release --unreviewed
    brief
    kept ../before
    cp ../source src/main.mkt
    json prove
    brief
    recorded
    cd "$start"
done
