# Canonical native certificate bytes

Run `bash formal/lean/audit/NativeProof/evidence_wire.sh --controls` at
the repository root with `kamotsu` built from this checkout. Add
`--ofuda FILE` for each released archive to inspect. Each archive needs
its adjacent `.evidence` directory. Set `KAMOTSU` to select the compiler,
or `EVIDENCE_SCHEMA` and `EVIDENCE_WIRE` to reuse matching observers.

[The schema observer](../evidence_schema) checks the production source
and reports selector names, step types and preparation profiles. This
reader parses certificate bytes independently, checks type and range
constraints, re-encodes each object in canonical order, and checks its
address and bindings to the supplied archive. [The edits](edits.json)
provide input variations for the native generator, including the cases
shared with the [dispatcher](../evidence_decoder). This audit does not regenerate goals
or replay proofs. Use the release's matching `kamotsu verify` for replay.

The port reproduced all 635 encoding and binding controls over 51
selectors and 18 step tags. The raw inputs, labels, expected verdicts
and traces agreed for 99 cases per profile (`makoto-linear/3` and
`makoto-linear/4`). Separate differential runs checked 886 typed inputs,
281 binding cases and 129 archive cases (62 accepted, 67 rejected).
Three `/4` releases of `evidence_schema`, `linked_text` and `linked_coverage`
contributed 8,311 certificates, including 749 prepared proofs. Under the
frozen compiler all 659 examples agreed with the interpreter. The
verifier replayed 3,175 obligations and a locked rebuild reproduced the
executable and Ofuda byte for byte.
