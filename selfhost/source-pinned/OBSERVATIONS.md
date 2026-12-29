# Closed-test observations in source model 10

This revision uses archive coverage 182 and the proof procedures of
coverage 178. A marked test may contain Boolean results and arrays in
the same assertion. The renderer follows the straight-line prefix of
the selected test and calls local implementations on concrete unsigned
arguments. It emits values in declaration order, retaining their current
names from the claim. Earlier assertions supply no values. The added
hypothesis is checked as a weakening. Verification must still prove the
original assertion without that hypothesis.

The projection is limited to a single module per test, 64 recursive
levels, 400,000 evaluation steps per assertion, 2,048 iterations per
loop, 8,192 array elements across calls and 512 per allocation.
Integers fit unsigned 32-bit intermediates, with narrower widths
checked at each operation. Supported outputs are Booleans and arrays
of unsigned integers. Unsupported operations, missing locals and
exhausted bounds refuse the frame.

The small library has seven obligations. The third has distinct
ordinary and published identifiers. Both identities are independently
derived from the source statements, and the published goals match
the complete S0 release. The false source pin negates just the test's
Boolean result. Its simultaneous observation remains the same, but
both statement identities and the frame binding change.

For the pinned module_lattice source, all 111 published statements and
both archive digests match the independent observation. A second
independent export without model annotations gives the ordinary archive.
Nine call-site statements and five observed assertions change. Both
archives use the same ordered IDs, and the checked source retains all
three model annotations. The two arithmetic
obligations and five ordinary assertions listed in module_lattice.open
must remain open under this profile.

Run `sh source-observations-test.sh DERIVE DRIVER KIT` against frozen
executables. The test also checks the unchanged profile-9 refusal,
modified proof bindings and locked code generation in both modes.
