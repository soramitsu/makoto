# Execution signatures and direct decoder calls

Run the standalone checks from the repository root.

```sh
sh formal/native/reconciliation/execution_abi/test.sh
```

The script builds a temporary package using `KAMOTSU` or the first
`kamotsu` on the path. It can also take a built checker as its first
argument. It uses `jq`, `shasum`, `gzip` and standard shell utilities.

The [packet replay](../execution-formals.md) uses the same executable.
The [host](../dispatch_audit.sh) authenticates the inputs, indexes the
generated routines with [the C reader](../compiler_views) and passes the
complete files to `audit`. It compares each dimension fragment with its
template through the independent C token correspondence, replays each edit
and writes the three archive files.

## Checks

* `source` reads the four ordered Sail instruction files. It associates
  definitions and declarations, finds decoder calls and records source
  locations. It requires complete coverage and checks target ownership.
  The standalone `sample` entry omits only the aggregate counts.
* `signature` parses each quantified declaration, argument pattern and
  mutable argument copy. It derives finite domains and expected ABI
  carriers from the Sail types. `header` compares both the prototype
  and the ordered C definition. `enums` checks each constructor sequence.
* `scope` reads a C decoder body, its formals and its scratch declarations.
  It resolves each result and actual in lexical scope. `pair` checks the
  target and the four unreachable vector insertion alternatives. `site`
  classifies each paired slot and checks the expected type, name or literal.
* `fragment` instantiates [the dimension expression](Dimension.c.in).
  After the independent token comparison, `dimension` checks the emitted
  result name and scratch declarations.
* `audit FILES.json BASE MODEL SPANS.json` applies all of these checks to
  the complete inventory in one pass. `FILES.json` holds the four ordered
  instruction files, `BASE` the text with the enum declarations and
  `SPANS.json` the byte range of every generated routine. The answer has
  the `signatures`, the `sites` of every decoder with its pruned
  alternatives, the `hidden` and `erased` routines, the `enums`, the
  `dimensions` to compare with the template and one retained case of each
  kind for `controls`.
* `report` recounts the signatures, calls, carrier frequencies, erased
  routines and ambiguous slots. `controls` constructs 42 edits and
  checks the deliberately accepted exchange of two unnamed arguments
  of the same type. [Operand replay](../operand_replay/README.md)
  addresses that separate provenance question.

The small cases in `cases.json` retain the declarations and call shapes
needed to exercise all edits. `verdicts.json` records the original failure
messages and accepted exchange. The shell script checks the four altered
dimension expressions directly against a fixture with fixed names.
The packet replay also checks their failure in the independent token reader.

`counts.json.gz` contains ordered signature and call observations, erased
routines, omissions and enums from a reconstructed C fixture. It tests
the recount without certifying the identity of that C file. Production
reads the authenticated source and C, reconstructs all observations and
checks the original report digest. None of these fixtures replace a
pinned input.

`inventory.awk` writes a synthetic instruction set for `audit`. It has
the complete number of routines and decoders, the pruned vector insertion,
dimension temporaries and literals, copied and shadowed names, shared
unnamed cells, units and enums, and no text of the Arm files. The digests
of the seven parts and the refusals in `edits.json` were recorded with the
Python host that this mode replaced.
