# Lean backend

These modules make Lean proof terms for the profile `saniwa/0.1` and have the
pinned Lean 4.30.0 check them. [toolchain/prove](../prove) uses them for
packages that select this profile. `saniwa check BASE_DIRECTORY GOAL_ID
EVIDENCE_FILE` replays one evidence object alone. It prints one JSON object and
ends with status 0 for an accepted proof, 1 for a refused one and 2 when the
check could not finish.

```sh
sh toolchain/lean/check.sh target/toolchain/makoto-seed
```

[check.sh](check.sh) describes its forms. Without the pinned Lean only the
tests of the protocol run.

What a replay establishes is in
[chapter 04](../../kotowari/04-verification.md), the evidence format in
[appendix A2](../../kotowari/A2-evidence.md), and the limits of the
sandbox beside each rule in [producer.sb](producer.sb).

## Codes

| Code | Meaning |
| --- | --- |
| `W0001` | no Lean installation of the pinned version |
| `W0002` | the verifier programs could not be prepared |
| `W0003` | a generated module, the base, its receipt or a library artefact is wrong |
| `W0004` | the obligation is unknown |
| `W0005` | the sandbox of the producer could not be set up, so no script ran |
| `W0006` | the producer did not finish cleanly |
| `W0007` | the kernel refused the proof |
| `W0008` | there is no complete verdict |
| `W0009` | a file or a process was not available |
| `W0011` | the installation or a built tool is not the approved one, or changed during the run |
| `W0012` | the watchdog stopped the producer |
| `W0100` to `W0103` | the evidence object itself, see the head of [ln_evidence.mkt](ln_evidence.mkt) |

## Output of a producer

The first 65,536 bytes of each output stream are kept. A goal shows at most 12
messages of at most 4,096 bytes each, and then says how many more there were.

## What the checks of the sandbox cover

`confined` runs scripts that try to write outside their directory, read a
private file, start a process and open a connection, together with a control
that has to succeed. `nested` starts the backend where no second sandbox can be
set up. It has to end with `W0005`, with no script run and no file left. No
case tries signals, Mach services, IOKit or shared memory.
