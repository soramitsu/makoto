# shellcheck shell=bash
# The structured release rehearsal is optional and accepts only the three
# recorded producer binaries. It uses the same frozen copies for every case.
structured_rebuild() (
    local frozen=$job/tools work=$job/production name file expected src out release goal i id key
    mkdir "$frozen" "$work"
    for file in kamotsu observe harness; do
        cp "$tools/$file" "$frozen/$file"
        chmod 0500 "$frozen/$file"
    done
    "$S1_ARCHIVE" attest tools "$frozen" "$s1"
    export KAMOTSU="$frozen/kamotsu"
    for name in $runs FalseCall Stall; do
        src=$bundle/$name
        out=$work/$name
        mkdir "$out"
        cp "$src/main.mkt" "$src/main.spec.mkt" "$out/"
        "$frozen/observe" "$out" "$out" --flow
        for file in core.json definitions.txt inventory.json; do
            cmp "$out/$file" "$src/$file"
        done
        case $name in
            FalseCall|Stall)
                if [[ $name = FalseCall ]]; then
                    goal='main::main#s4.precondition.1'
                else
                    goal='main::main#s1.termination.1'
                fi
                printf '["%s"]' "$goal" >"$out/open"
                cold_jobs=1 bash "$s1/production.sh" verify "$out" "$out/definitions.txt" "$out/open" pure \
                    >"$out/refusal"
                echo "$name refused $goal"
                continue ;;
        esac
        bash "$s1/production.sh" retain "$out" >"$out/verified"
        release=$out/locked/target/release
        for file in Kamotsu.toml Kamotsu.lock; do cmp "$out/locked/$file" "$src/$file"; done
        for file in arith arith.ofuda; do cmp "$release/$file" "$src/$file"; done
        diff -qr "$release/arith.evidence" "$src/arith.evidence"
        if [[ $name = Branch || $name = Loop ]]; then
            while read -r i id key; do
                (cd "$out" && PATH="$work/empty" ELAN_HOME="$work/absent" \
                    KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=1 MAKOTO_AUDIT_PACKAGE="$out/locked" \
                    MAKOTO_AUDIT_GOAL="$id" MAKOTO_AUDIT_EVIDENCE="$release/arith.evidence/$key" \
                    MAKOTO_AUDIT_TRACE="$out/trace$i.json" "$frozen/harness" --ignored \
                    --exact native_proof::audit::export >/dev/null)
                cmp "$out/trace$i.json" "$src/trace$i.json"
            done <"$job/$name/proof/trace-plan"
        fi
        expected=("$release/arith.evidence/"*)
        echo "$name matched ${#expected[@]} receipts"
    done
    "$S1_ARCHIVE" attest tools "$frozen" "$s1"
)
