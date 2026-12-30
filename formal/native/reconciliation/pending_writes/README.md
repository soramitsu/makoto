# Writes while an exception is pending

[The reader](src/main.mkt) derives the call graph from the LLVM listing
and follows incoming calls from functions that set the exception flag.
It removes the five harness functions after computing reachability.
Inside each remaining function, it starts after each raising call or
flag store. It follows the true edge of an exact exception guard and all
edges of other branches. A flag clear ends that path. A shared block is
visited once from its entry, in addition to any distinct starts inside it.

The reader checks local storage, writes through the diagnostic pointer,
cleanup calls, and writes into a hidden result buffer. For a function
that writes such a buffer, all direct callers must supply a typed stack
allocation. This check does not establish ownership of storage released
through a destructor argument.

Run the portable fixture from the checkout with the matching Kamotsu.

```sh
sh formal/native/reconciliation/pending_writes/test.sh
```

An optional first argument selects a frozen reader. The fixture includes
both branches of a guard, shared cleanup, a cycle, a caller buffer and a
catch. It checks two equivalent inputs, all six issued mutation records
and 18 rejected changes. The [complete replay](../semantics_ir.md#reproduce)
uses `semantics_link.py --pending FLOW --ir IR` with the same archive or
fresh-output options as the flow check. The host authenticates the
parent and the decompressed listing before running these commands.

* `inventory MODEL.ll` returns the statistics and per-function records.
  It requires the two structure declarations used by the packet and
  accepts at most 350 MiB of uncompressed LLVM text.
* `controls` rejects the six changed effects and returns their exact lines.

## Comparison

The previous reader and Makoto agreed on 31 accepted listings and 41
refusals. On a local 325,632,671-byte Clang listing they produced identical
statistics and 937,553 bytes of records for 9,412 functions. Both counted
59,946 starts, six result-writing functions and 24 caller buffers.
The local listing (`242398a7759834b7dd5b21dfe2cb159b775956c804561d72abb3a54b68c21252`)
has 48,688 local stores, seven more than the
[issued listing](../semantics_ir.md#writes-and-exception-representation).
The issued listing remains necessary for full archive replay.

Both hosts generated identical evidence for a disposable fixture and
checked its archive. They rejected a different parent, a changed listing,
trailing and truncated gzip data, changes to each of the three evidence
files and an unexpected file. Lean 4.30.0 and leanchecker accepted five
declarations in [SemanticsPending](../SemanticsPending.lean). Lean rejected
the six [false claims](claims.json).

A frozen release closed 3,299 obligations. Independent verification
passed and the locked rebuild reproduced the executable, Ofuda and
evidence. All 638 native tests and examples agreed with the interpreter.
