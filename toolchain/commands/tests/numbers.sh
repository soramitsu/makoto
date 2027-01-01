# Numbers with a fraction or an exponent in the files that a user or another
# program can change: where the format has an integer, and at a key that it
# does not have. No reader may keep such a number, lose its digits or stop.
# This program refuses them before it knows their place, and the earlier one,
# written in Rust, at their place. Where the words differ for that reason, in
# a plan and a history, they are left out. So is the notation of the number
# in a source lock: 1e3 here is as the file has it, and was 1000.0 there.
. "$tests/lib.sh"
profile=makoto-linear/3
release="$tests/../../release/tests/tiny"
package word word word
mkdir given
gunzip -c "$release/tiny.gz" > given/tiny
cp -R "$release/tiny.evidence" given
cd word
json plan --emit ../plan.json --for check
check=$(approval check)
store=target/kamotsu/build-history-v1.json
latest='"root":"word","mode":"build","exit_code":0,"plan":null,"steps":["check"],"compared":false,"changes":[],"lean_attempted":false,"work":null'
history="{\"baselines\":{\"build\":{\"inputs\":{\"files\":null,\"values\":{}},\"store\":null,\"available\":{},\"plan\":$(cat ../plan.json)}},\"latest\":{$latest}}"

# A certificate. Both changes keep the order of the keys.
certificate() { sed "$1" "$release/tiny.ofuda" > ../given/tiny.ofuda; run verify ../given/tiny.ofuda ../given/tiny; }
policy() { file ../policy.toml "$1"; cp "$release/tiny.ofuda" ../given/tiny.ofuda; run verify ../given/tiny.ofuda ../given/tiny --policy ../policy.toml; }
lock() { sed "$1" "$release/Kamotsu.lock" > Kamotsu.lock; run build --release --locked --unreviewed; rm Kamotsu.lock; }
reason() { sed "s|$1|$2|" "$log/$step.err" > "$log/kept"; mv "$log/kept" "$log/$step.err"; }
sources() { file Kamotsu.sources.lock "$1"; run plan; rm Kamotsu.sources.lock; reason 'floating point `[^`]*`' 'floating point (number)'; }
plan() {
    sed "$1" ../plan.json > ../changed.json
    if cmp -s ../plan.json ../changed.json; then note 'the plan did not change'; fi
    run plan --expect-plan "$check" --plan-file ../changed.json
    : > "$log/$step.out"
    reason '\(changed\.json: \).*' '\1(reason)'
}
# A build writes the history, and no other program. A member that it does not
# have was ignored before, whatever its value. Now such a number in it is
# refused like a number elsewhere, and the next build writes a new history.
past() { printf '%s\n' "$history" | sed "$1" > "$store"; }
mkdir -p target/kamotsu
for number in 1.5 1e3 -0.0; do
    note "A certificate with $number"
    certificate "s/\"ofuda\":1,/\"ofuda\":$number,/"
    certificate "s/\"size\":\\([0-9]*\\)/\"size\":$number/"
    certificate "s/}\$/,\"zone\":$number}/"
    certificate "s/\"summary\":{/\"summary\":{\"all\":$number,/"
    note "A policy with $number"
    policy "[specification]
review_attestations = $number"
    policy "[specification]
zone = $number"
    policy "zone = $number"
    note "A proof lock with $number"
    lock "s/^lock = 1\$/lock = $number/"
    lock "s/^ukehi_rules = .*\$/ukehi_rules = $number/"
    lock "s/^lock = 1\$/lock = 1\\
zone = $number/"
    note "A source lock with $number"
    sources "format = $number"
    sources "format = 1
zone = $number"
    note "A plan with $number"
    plan "s/\"locked\":false/\"locked\":$number/"
    plan "s/^{/{\"zone\":$number,/"
    note "A history with $number"
    past "s/\"exit_code\":0/\"exit_code\":$number/"
    run why --rebuild check
    reason '\(history-v1\.json: \).*' '\1(reason)'
    past "s/\"latest\":{/\"latest\":{\"zone\":$number,/"
    status=0
    "$tool" why --rebuild check > "$log/whole" 2>&1 || status=$?
    case "$status" in
        0|1) note 'The history with another member is read or refused' ;;
        *) note "The history with another member ends the program with $status" ;;
    esac
    rm "$store"
done
