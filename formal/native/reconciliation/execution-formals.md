# Arm execution signatures in the repaired Sail 0.19 emission

The audit reads the pinned Arm sources and the complete repaired C file. It
checks the call interface between decoder bodies and execution routines. A
call site here is a direct reference in source text. The counts include
paths that may never be taken.

## Reproduction

From `formal/native/reconciliation`, set `packet` to the extracted Sail
qualification directory containing `inputs/new/arm-v9.4-a`, `fixed` to
the repaired `armv9.c`, and `archive` to the execution-formals directory.
Use an absent directory for `out`. Set `KAMOTSU` to a build from this
checkout or put its bin directory on `PATH`.

```sh
python3 -OBS operand_proofs.py --run-formals --packet "$packet" --model "$fixed" --out "$out"
python3 -OBS operand_proofs.py --run-formals --packet "$packet" --model "$fixed" --archive "$archive"
```

Both commands recompute the observations and controls. The second compares
all three files byte for byte. The Python host authenticates the files,
indexes C routines and publishes the archive. The [Makoto signature
checker](execution_abi/README.md) reads the original Sail declarations,
C scopes and ordered calls. It generates the edits and counts the results.
The host uses a separate C token reader to match renamed dimension
temporaries. This audit needs no saved native objects, Lean caches or
previous decoder reports.

Run `sh execution_abi/test.sh` for the standalone cases and the recount
of a reconstructed observation fixture. The fixture does not qualify the
fixed C archive.

| SHA-256 pin | Digest |
|---|---|
| Fixed C | `296a03192944291f21b8619ef83c49e3a71a9bd6b17910c5a5c58c46a4d08b76` |
| `report.json` | `64811e5be7d4bf7a3128be6259d109c0ed8cb5602be21d97a2e714f2c372b743` |
| `signatures.json` | `f3f52f06500eb168b6cc2e31ec5df6b671e513f16dbfb575c6c8eca1dea4f4ea` |
| `sites.json` | `396e50c224e17967749f22e8707eade53c92e7846a85e4d7958f38045c03519d` |

## Definition coverage

The four instruction files contain 2,588 distinct execution definitions.
The checker compares every one of the 2,573 surviving C definitions to its
Sail declaration and pattern. They comprise 471 in `instrs32.sail`, 326
in `instrs64.sail`, 1,221 in `instrs64_sve.sail` and 555 in
`instrs64_sme.sail`. The remaining 15 are unit routines with 30 erased
calls. The audit records these omissions. Their reductions are checked
separately by [the Makoto edge reader](decoder_edges/src/audit.mkt).

The reader derives the expected C argument type from the Sail type and
bounds before checking the C prototype and named definition. It parses
intervals, finite sets, singleton equalities, `is_VL` and the SME dimension
constraints. It checks all 30 enum types and their 157 constructors in
order. Every routine returns unit. The 19 surviving zero-argument routines
use a single unused C `unit` dummy. The other routines have 1 to 15
parameters. Lowercase z doubling affects 2,574 formal names. For 197
patterns ending in `__arg` the reader checks the explicit Sail copy to a
mutable binding as well as the original parameter spelling in C.

| Sail argument class | C carrier | Parameters |
|---|---|---:|
| Integer with finite bounds | `int64_t` | 13,296 |
| Integer without a bound | `sail_int` | 567 |
| Boolean | `bool` | 1,685 |
| Fixed bits up to 64 | `uint64_t` | 252 |
| Dependent bits bounded by 64 | `sbits` | 17 |
| Dependent bits allowing 128 | `lbits` | 2 |
| Enum | Matching named enum | 302 |
| **Total excluding unit dummies** | | **16,121** |

## Call coverage and limits

There are 11,269 direct calls in Sail. Of these, 30 disappear with the
erased routines. Four vector-insertion alternatives use element sizes
128 and 256 beyond the source size guard. The reader checks the guard,
all twelve source alternatives and the eight surviving pairs in order.
The remaining 11,235 C calls come from 3,909 decoder bodies.

For each surviving call the audit checks the destination and unit result
slot, arity and each argument's declared C type in its lexical scope.
These types include decoder parameters, block locals and file-scope
scratch declared for the decoder. Calls are paired by textual order within
each decoder. The audit compares Sail argument identifiers with the
corresponding formal names, accounting for the copies above. It also
checks literal membership in the declared domains.

| C argument form | Slots |
|---|---:|
| Encoded source identifier | 60,589 |
| Encoded identifier with compiler shadow suffix | 1,175 |
| Exact integer literal | 9,483 |
| Computed SME dimension folded to a literal | 30 |
| Computed SME dimension in a temporary | 165 |
| Anonymous temporary | 2,976 |
| `UNIT` | 31 |
| **Total** | **74,449** |

For the 165 dynamic dimensions the checker matches the complete local
sequence that converts operands, calls `ediv_int` twice and `mult_int`
twice, and moves the result into the actual argument slot. This assumes
the usual runtime contracts for those operations. Other anonymous
temporaries appear at 2,545 sites in 1,189 decoder bodies. Of these, 242
sites have several anonymous temporaries with the same C type, accounting
for 574 slots in such groups.

The 42 negative controls exercise signature, scope, actual argument, enum,
pruning and dimension changes. One intentional passing control exchanges
the two `sail_int` temporaries for `m` and `shift_n` in the A32 LDRBT A1
call. The local ABI test accepts both orders. The archived raw vector
distinguishes them. Rechecking a copy with this swap in `sites.json`
rejected the edit.

`signatures.json` indexes the Sail file, declaration, finite domains,
ordered parameters and optional unit dummy by C symbol. Parameter rows
contain the Sail name, C name, Sail type and C carrier. `sites.json`
indexes each decoder's target and ordered calls, with source actuals,
C actuals and classifications in each row. `report.json` records the
coverage, source hashes, erasures, controls and boundary example.

These are static interface checks over the pinned syntax. Equal names
and types leave value provenance, path correspondence, runtime behavior
and execution-body equivalence open. The Python readers and the existing
Sail typecheck are part of the trust boundary.
