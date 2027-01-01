# Closed fixtures

Execute argument-free test routines of a linked library, with a summary
at each call of a callee that has its own certificate. A summary checks
the arguments the caller passes: descriptor lengths, private storage,
alignment, loans of result slots and narrow registers. The execution
uses the [shared model](../core_model/) and never reads the evidence it
is compared with. The [cases](cases.json) name the fixtures.

    bash formal/native/core_closed.sh checked "$image" "$core" \
        "$out" "$callees" "$record"
    bash formal/native/fixture_trace.sh closed "$image" "$core" "$code"

The [closed driver](../core_closed.sh) states that every fixture returns,
and Lean and leanchecker decide. It also changes instructions, loans and
proof identities, and requires a refusal of each change. The
[trace](../fixture_trace.sh) gives the release checks their independent
observations of call sites. Text fixtures cross two other checkers: the
[loan checker](../release/text_loans/) projects each handoff and the
[object checker](../text_object/) resolves imported references.
[core_signed_abi.sh](../core_signed_abi.sh) compiles probe callers for
narrow argument registers.

`bash formal/native/closed_fixtures/test.sh` compares 75 reports and 67
refusals with those of the previous Python programs on two libraries,
including 30 changed instructions and 14 changed Text instructions. It
also refuses a listed name without a function when another listed name
has two, and a function table where a later function takes the address
of the literal formatter. An observer that prints nothing has failed. The
test does not run Lean. `bash formal/native/closed_fixtures/verify.sh`
proves two fixtures with Lean 4.30 and refuses a claim about a moved
stack canary.
