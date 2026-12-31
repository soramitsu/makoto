#!/bin/sh
# Trusted definitions, proof, then independent required conclusions.
# Frame mode passes the same terms and goals to the archive checker.
set -eu
mode=$1
tmp=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
src=$here/native
printf '%s\n' '(check SquareForAll QuadraticReciprocity)' | cmp - "$src/square.goal"
printf '%s\n' '(check EulerForAll EulerIdentity)' '(check EulerEta (Pi n Nat (CbPent n)))' | cmp - "$src/euler.goal"
run() {
    cat "$tmp/statements" > "$tmp/input"
    printf '\000' >> "$tmp/input"
    cat "$tmp/library" >> "$tmp/input"
    printf '\000' >> "$tmp/input"
    # An unterminated line comment must not swallow the next goal.
    for goal do
        cat "$goal" >> "$tmp/input"
        printf '\n' >> "$tmp/input"
    done
    if [ "$mode" != frame ]; then "$tmp/dependent" cert < "$tmp/input"; fi
}
cat "$src/base.proof" > "$tmp/statements"
cat "$src/arithmetic.proof" "$src/bezout.proof" "$src/square.proof" "$src/residue.proof" \
    "$src/transfer.proof" "$src/quadratic.proof" > "$tmp/library"
if [ "$mode" = square ]; then
    run "$src/square.goal"
    echo 'Native quadratic reciprocity verified for every prime'
    exit 0
fi
cat "$src/lattice.proof" >> "$tmp/statements"
cat "$src/degrees.proof" "$src/series.proof" "$src/product.proof" \
    "$src/pentagonal.proof" "$src/eta.proof" >> "$tmp/library"
if [ "$mode" = pentagonal ]; then
    run "$src/euler.goal"
    echo 'Native pentagonal theorem and eta expansion verified for every degree'
    exit 0
fi
cat "$src/cubic.proof" "$src/extension.proof" "$src/eight.proof" "$src/ring.proof" \
    "$src/identities.proof" "$src/discriminant.proof" "$src/splitting.proof" \
    "$src/triples.proof" "$src/cubicfield.proof" "$src/qf.proof" "$src/quadfield.proof" \
    "$src/roots.proof" "$src/inertia.proof" "$src/classmap.proof" \
    "$src/atlasidentities.proof" "$src/atlas.proof" "$src/spectrumidentities.proof" \
    "$src/spectrum.proof" "$src/idealidentities.proof" "$src/ideal.proof" \
    "$src/idealinverseidentities.proof" "$src/idealinverse.proof" \
    "$src/integers.proof" "$src/canonicalidentities.proof" "$src/canonical.proof" \
    "$src/rawclass.proof" "$src/canonicalpackage.proof" "$src/comaximalidentities.proof" \
    "$src/comaximal.proof" "$src/idealpackage.proof" "$src/triringidentities.proof" \
    "$src/trinorm.proof" "$src/triring.proof" "$src/triglobal.proof" \
    "$src/globalpackage.proof" "$src/degreeoneidentities.proof" "$src/degreeone.proof" \
    "$src/degreepackage.proof" "$src/cycleidentities.proof" "$src/cycle.proof" \
    "$src/cyorder.proof" "$src/integralidentities.proof" "$src/integral.proof" \
    "$src/conjugateidentities.proof" "$src/conjugate.proof" \
    "$src/hermiteidentities.proof" "$src/hermite.proof" "$src/fixedden.proof" \
    "$src/bridge.proof" >> "$tmp/library"
case "$mode" in
    frame)
        cat "$src/artin.proof" "$src/unramified.proof" "$src/commring.proof" \
            "$src/application.proof" "$src/frobenius.proof" "$src/standard.proof" \
            "$src/quotient.proof" "$src/infinite.proof" "$src/places.proof" \
            "$src/makering.proof" "$src/rotations.proof" "$src/fixed.proof" \
            "$src/finiteness.proof" "$src/idealclass.proof" "$src/galois.proof" "$src/hom.proof" \
            "$src/classpull.proof" "$src/numberfields.proof" "$src/specialize.proof" \
            "$src/fixedfraction.proof" "$src/integrality.proof" "$src/minimum.proof" "$src/determinant.proof" "$src/box.proof" \
            "$src/coordinates.proof" "$src/classlaws.proof" "$src/conclusion.proof" >> "$tmp/library"
        printf '%s\n' '(check CubicForAll CubicReciprocity)' | cmp - "$src/cubic.goal"
        run "$src/square.goal" "$src/euler.goal" "$src/cubic.goal" "$src/inert.goal" "$src/reductions.goal" "$src/artin.goal"
        cat "$src/imports.proof" "$tmp/input" > "$tmp/joint.input" ;;
    inert) run "$src/inert.goal"; echo 'Native cubic law and one root verified at every inert prime' ;;
    test|dependent)
        run "$src/square.goal" "$src/euler.goal" "$src/inert.goal" "$src/reductions.goal"
        echo 'Native quadratic reciprocity verified for every prime'
        echo 'Native pentagonal theorem and eta expansion verified for every degree'
        echo 'Native reduction lemmas checked. Use native to require both unconditional laws.'
        sh "$here/kernel-test.sh" "$tmp" "$src" ;;
    *) exit 2 ;;
esac
