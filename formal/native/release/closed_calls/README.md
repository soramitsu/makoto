# Closed Unit fixture calls

Run the fixture with a Kamotsu built from this checkout and the repository
Lean toolchain on PATH.

    CLOSED_CALL_CHECK_LEAN=1 sh formal/native/release/closed_calls/test.sh

Run the producer and both independent literal loan controls against a
matching linked library and Core.

    bash formal/native/release/composition.sh --closed \
        --image "$image" --core "$core" --out "$out"

[The observer](../../package_closed.py) captures closed-test execution from the
independent symbolic evaluator. The checker receives the selected names,
entry points, concatenated linked code, and one trace per selected fixture.
Each trace gives the caller, base address, cumulative code length, Core
index, return type, effects, parameters, preconditions, reached and
excluded path counts, total claim, symbolic variables, definitions and
observed calls. Each call carries its instruction word, destination and
the conjunction of its argument conditions.

Makoto checks selection, closed signatures and complete path coverage.
It joins observations to BL instructions, reports unvisited internal calls
separately, and slices the symbolic definitions backwards from each claim.
Only the live binders and definitions enter the Lean source. The [driver](../fixture_progress/check.sh)
compiles the module and runs leanchecker. The linked reader records the
source and image hashes.

The fixture uses the linked 2,810-obligation Norito source built with
Makoto revision 3c40b9a8. It omits unrelated targets and dead variables.
This preserves the complete proof and inventory for all 13 fixtures,
37 reached calls and one unvisited internal call. With trace observations
fixed, the original and native projections rejected 37 one-bit changes,
returned the same projection for 843 and changed the unvisited inventory
for one. With Lean enabled the test also requires rejection of a false
whole-fixture claim.
