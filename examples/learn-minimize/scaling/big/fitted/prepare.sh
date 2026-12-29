# shellcheck shell=sh
# Sourced by the experiment and its fixture test. Start both streams at
# their respective seeds for a given split, family, dimension and case.
for label in fitted rows; do
    printf '%s' "$label $which $family $dim $instance" > "$label.seed"
    openssl dgst -sha512 -binary < "$label.seed" > digest
    cat digest >> "$label.seed"
done
run() {
    mode=$1
    shift
    "$driver" "$mode" "$family" "$dim" "$instance" "$@"
}
cp "$here/templates/fixture.toml" package/Kamotsu.toml
run 1 > package/src/model.mkt
run 2 > package/src/model.spec.mkt
run 3 "$tolerance" > targets
read -r near exact limit < targets
