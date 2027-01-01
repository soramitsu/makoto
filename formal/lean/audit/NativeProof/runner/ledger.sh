# Sourced from listing.sh for `lowering.sh assumption_ledger --compiled`.
# It runs the ledger of toolchain/obligations and the gate of
# toolchain/prove that refuses a package with an entry in it.
. "$here/production/tools.sh"
. "$here/runner/copies.sh"
work=$tmp

# Every place of an assumption, in the module and in its changed copies. The
# changes are the rules of the model and the refusals that a run can see.
cat "$root/toolchain/obligations/ob_ledger.mkt" "$here/production/ledger_walk.mkt.in" > module
compiled_copies ledger observe 22

# The same ledger for packages that the front end has checked. `carried`
# imports a module of the standard library with an assumption in a function
# that nothing calls, so that its effect is not one of the program.
ledger_package() { # NAME CAPABILITIES
    production_package "$tmp/$1" ledger_audit
    printf '\n[capabilities]\n%s' "$2" >> "$tmp/$1/Kamotsu.toml"
}
# The canonical Core has no newline at its end.
ledger_core() { "$MAKOTOC" emit-core --std "${2:-$root/std}" "$tmp/$1" > "$1.raw" && printf '%s' "$(cat "$1.raw")" > "$1.core"; }
production_makotoc
ledger_package clean ''
printf 'fn main() {\n}\n' > clean/src/main.mkt
ledger_package whole ''
printf 'mod audit;\n\nfn main() {\n}\n' > whole/src/main.mkt
{
    # A statement without a proof that nothing uses.
    head -n 1 "$here/assumption_cases/program.mkt.in"
    printf 'pub fn uncalled() {\n    assume false;\n}\n'
} > whole/src/audit.mkt
ledger_package assumed ''
cp whole/src/main.mkt assumed/src/main.mkt
sed 1d whole/src/audit.mkt > assumed/src/audit.mkt
# A pinned model covers this function, and its proof steps are erased there.
ledger_package modeled ''
cp whole/src/main.mkt modeled/src/main.mkt
ledger_model() { printf '#[contract_model("sha256:%s")]\npub fn uncalled() {\n    assume false;\n}\n' "$1" > modeled/src/audit.mkt; }
ledger_model 0000000000000000000000000000000000000000000000000000000000000000
ledger_package records 'io = true
alloc = true
'
cat > records/src/main.mkt <<'SOURCE'
fn main()
    uses io, alloc
{
    print_bigint(0 as BigInt);
    print_biguint(0 as BigUint);
    print_bytes(b"x");
    let _byte = read_byte();
    let mut list: Vec<u8> = vec_new();
    let _room = vec_try_reserve(&mut list, 1);
}
SOURCE
mkdir library
cp -R "$root/std/." library/
cat > library/carried_text.mkt <<'SOURCE'
pub fn quiet(n: u8) -> u8 {
    n
}

#[clear_registers]
pub fn hidden()
    uses alloc
{
    assume false;
}
SOURCE
ledger_package carried ''
printf 'use std::carried_text;\n\nfn main() {\n    let _n = carried_text::quiet(0);\n}\n' > carried/src/main.mkt
ledger_package called ''
printf 'use std::carried_text;\n\nfn main() uses alloc {\n    carried_text::hidden();\n}\n' > called/src/main.mkt
for name in clean whole assumed modeled records; do ledger_core "$name"; done
ledger_core carried library
if ledger_core called library 2> called.log || ! grep -q '^error\[E0701\]: `carried_text::hidden` uses `alloc`' called.log; then
    cat called.log >&2
    echo "The front end did not refuse the effect of a called library function" >&2
    exit 1
fi

# ledger_entries NAME LINE ...: exactly these entries.
ledger_entries() {
    local name=$1
    shift
    "$LEDGER_CASES" entries "$name.core" > "$name.found"
    if (( $# )); then printf '%s\n' "$@"; fi | diff -u - "$name.found" >&2 || {
        echo "Another assumption ledger of $name" >&2
        exit 1
    }
}
production_observer ledger_cases LEDGER_CASES
ledger_entries clean
ledger_entries records
ledger_entries whole 'declared audit::premise' 'assumed audit::uncalled#s0'
ledger_entries assumed 'assumed audit::uncalled#s0'
ledger_entries carried 'assumed carried_text::hidden#s0'
if "$LEDGER_CASES" entries modeled.core > modeled.found 2> modeled.log; then
    echo "A model with another digest was accepted" >&2
    exit 1
fi
pin=$(sed -n 's/.*contract model mismatch for audit::uncalled: expected .*, computed sha256:\([0-9a-f]*\)$/\1/p' modeled.log)
[[ ${#pin} == 64 ]] || { cat modeled.log >&2; exit 1; }
ledger_model "$pin"
ledger_core modeled
ledger_entries modeled 'assumed audit::uncalled#s0'

# The ledger does not look into the records of host operations. So none of
# them may have a body, and the four rules that say so are changed in turn.
[[ $("$LEDGER_CASES" records records.core) == 'records 11' ]] || { echo "Another set of host records" >&2; exit 1; }
changed=0
for part in image/core_types validate/val_records; do
    cp "$root/toolchain/$part.mkt" module
    count=$(production_copy 0)
    for ((i=1; i<=count; ++i)); do
        mkdir -p records$changed
        production_copy "$i" > "records$changed/${part#*/}.mkt"
        LEDGER_CHANGED=
        production_observer ledger_cases LEDGER_CHANGED "${part#*/}=$tmp/records$changed/${part#*/}"
        status=0
        "$LEDGER_CHANGED" records records.core > records.found || status=$?
        if (( status != 1 )) || ! grep -q '^accepted @builtin::.* with a body$' records.found; then
            cat records.found >&2
            echo "Change $i of $part did not let a host record have a body" >&2
            exit 1
        fi
        changed=$((changed+1))
    done
done
[[ $changed == 4 ]] || { echo "$changed changed record rules instead of 4" >&2; exit 1; }

# The proof stage as `kamotsu build` calls it. PROOF_STAGE names one that is
# built from this checkout. The changed one goes past its own gate and is
# refused by the admission of the evidence, without the words of the gate.
printf '%064d\n' 0 > stage.build
ledger_stage() { # PROGRAM NAME STATUS GATE: K0208 or -
    local status=0 entries
    rm -rf stage
    "$1" --rules=2 --compile --package=ledger_audit "--output=$tmp/stage" "--store=$tmp/store" \
        "$here/scalar_sources/fixture/core.json" stage.build "$2.core" > "$2.log" 2>&1 || status=$?
    entries=$(wc -l < "$2.found" | tr -d ' ')
    if (( status != $3 )) || [[ $(grep -c '^error\[K0203\]: assumption ledger: ' "$2.log") != "$entries" ]] ||
            [[ $(grep -c '^error\[K0208\]: compilation refused: the package contains unproven assumptions$' "$2.log") != "$4" ]]; then
        cat "$2.log" >&2
        echo "Another verdict of the proof stage on $2" >&2
        exit 1
    fi
}
seed=$(production_seed)
if [[ -z ${PROOF_STAGE:-} ]]; then
    PROOF_STAGE=$tmp/proof-stage
    sh "$root/toolchain/prove/build.sh" "$seed" "$PROOF_STAGE" >&2
fi
mkdir -p tree/toolchain/prove
# The stage carries sources of these directories for the Lean verifier.
for path in std crates formal; do ln -s "$root/$path" "tree/$path"; done
for path in "$root"/toolchain/*; do [[ ${path##*/} == prove ]] || ln -s "$path" "tree/toolchain/${path##*/}"; done
for path in "$root"/toolchain/prove/*; do [[ ${path##*/} == main.mkt ]] || ln -s "$path" "tree/toolchain/prove/${path##*/}"; done
rm tree/toolchain/prove/build.sh
cp "$root/toolchain/prove/build.sh" tree/toolchain/prove/build.sh
cp "$root/toolchain/prove/main.mkt" module
[[ $(production_copy 0) == 1 ]] || { echo "Another number of changes of the gate" >&2; exit 1; }
production_copy 1 > tree/toolchain/prove/main.mkt
sh tree/toolchain/prove/build.sh "$seed" "$tmp/changed-stage" >&2
ledger_stage "$PROOF_STAGE" clean 0 0
ledger_stage "$tmp/changed-stage" clean 0 0
for name in whole assumed carried modeled; do
    ledger_stage "$PROOF_STAGE" "$name" 1 1
    ledger_stage "$tmp/changed-stage" "$name" 1 0
done
echo "Ran the ledger, the validator and the gate of the toolchain and distinguished 27 changed implementations."
