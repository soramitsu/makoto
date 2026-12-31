# A recursive function whose result has a refined length, proved by induction.
# Evidence without one of the leaves, with the induction as its own premise,
# or without a weight is refused, although its digest, the bundle and the
# certificate fit. A call that skips a value leaves the result open: the
# measure decreases, but at 1 the call is a(-1).
. "$here/lib.sh"
arrays() { # DIRECTORY DECREMENT
    mkdir -p "$1/src"
    printf '[package]\nname = "arrayinduction"\nversion = "0.1.0"\nedition = "2027"\n\n[toolchain]\nmakoto = "0.1.0"\n\n[library]\nmodules = ["arrays"]\n' > "$1/Kamotsu.toml"
    cat > "$1/src/arrays.mkt" << 'END'
pub fn check(n: u32) -> u32 {
    assert a(n as int).len() == 3;
    n
}
END
    cat > "$1/src/arrays.spec.mkt" << END
spec fn a(n: int) -> [u8; 3] requires n >= 0 decreases n {
    if n == 0 { [0u8; 3] } else { a(n - $2).update(0, 0) }
}

pub fn check(n: u32) -> u32 ensures result == n;
example check(1) == 1;
example check(1) != 2;
END
}
arrays one 1
cd one
json build --release --unreviewed --native-proofs
brief
out=$(released .)
certificate=$out/arrayinduction.ofuda
verify() { json verify --unreviewed "$certificate" "$out/arrayinduction"; brief; }
verify
id='arrays::a#d.refinement.1'
cp "$out/arrayinduction.evidence/$(evidence_of "$certificate" "$id")" ../selected
flat ../selected > ../parts
grep -E '^\.(translation|components)' ../parts | record "the evidence of $id"
must grep -qxF '.translation "induction"' ../parts
components=$(grep -c '^\.components\[' ../parts)
must test "$components" -gt 2
weights=$(sed -n 's/^\.weights\[\([0-9]*\)\].*/\1/p' ../parts | sort -n | tail -1)
cp -R "$out" ../release
changed() { # NOTE EDITS
    note "$1"
    rm -rf "$out"
    cp -R ../release "$out"
    cp ../selected ../changed
    graft ../changed "$2"
    present "$certificate" "$id" ../changed
    verify
}
changed 'without the last component' "drop .components[$((components - 1))]"
changed 'with the induction as its first component' 'set .components[0] "induction"'
changed 'without the last weights' "drop .weights[$weights]"
cd ..
arrays two 2
json --package two build --release --unreviewed --native-proofs
brief
unpublished two
