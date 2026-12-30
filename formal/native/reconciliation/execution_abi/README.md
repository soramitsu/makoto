# Execution signatures and direct decoder calls

Run the standalone checks from the repository root.

```sh
sh formal/native/reconciliation/execution_abi/test.sh
```

The script builds a temporary package using `KAMOTSU` or the first
`kamotsu` on the path. It can also take a built checker as its first
argument. It uses `jq`, `shasum`, `gzip` and standard shell utilities.

The [packet replay](../execution-formals.md) uses the same executable.
The [host](../dispatch_audit.py) authenticates the inputs, indexes
generated routines, supplies batches of original text and matches the
returned observations by position. It reads the independent C token
correspondence for renamed temporaries, replays each edit and serializes
the three archive files in their original order.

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
