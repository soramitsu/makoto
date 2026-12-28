# Sourced from listing.sh after running the real datatype consumer.
formal=$root/formal/lean
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-$(cat "$formal/lean-toolchain")}
paths=${LEAN_PATH:-}
if [[ -z $paths ]]; then paths=$(cd "$formal" && lake env printenv LEAN_PATH); fi
export LEAN_PATH="$tmp:$paths"
cp "$here/CarrierFixture.lean.inc" "$here/CarrierServiceFixture.lean.inc" .
declare_file() { "$NATIVE_PROOF_AUDIT" declarations "$1"; }
prepare() {
    declare_file "$1" > prepared
    mv prepared "$2.lean"
}
compile_module() {
    lean -DwarningAsError=true -o "$1.olean" "$1.lean"
}
prepare 0 Instantiated
prepare 1 Services
prepare 2 ServiceCheck
for name in Definitions Instantiated Services ServiceCheck; do
    compile_module "$name"
    leanchecker "$name"
done
cp Definitions.lean Definitions.original
cp Services.lean Services.original
children=$(declare_file 7)
for ((i=3; i<=7+children; ++i)); do
    if (( i == 7 )); then continue; fi
    if (( i <= 4 )); then name=Definitions witness=Instantiated; else name=Services witness=ServiceCheck; fi
    # A malformed declaration cannot count as a rejected witness.
    declare_file "$i" > "$name.lean"
    compile_module "$name"
    if lean -DwarningAsError=true "$witness.lean" > result 2> err ||
            ! grep -Eq "^$witness\\.lean:[0-9]+:[0-9]+: error" result; then
        cat result err >&2
        echo "Expected $witness to reject the changed $name for $i" >&2
        exit 1
    fi
done
echo "Checked nine rules-1 and six rules-2 production ground defaults and emitted Lean instances, including vectors, payload projectors, nested records, big integers, records with one and two recursive links, fresh absent payloads, $((children+4)) well-typed declaration mutations and rejection of an empty enum."
