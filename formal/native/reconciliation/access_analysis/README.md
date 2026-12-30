# Memory access induction

This library follows every path of the batch, the closure and the adapter with symbolic registers and a symbolic private stack. It replaces `isa_memory.py` and `isa_caller.py`.

- `access_state` holds the registers and stack bytes of a path. It proves claims with Z3 and rejects private state in public scalars.
- `access_walk` has the entry state, the three loop invariants, one execution step and the interface at a return. `explore` follows all paths from the entry or one loop head. `survey` does this for all four and prints the report. It requires 989 reached instructions and 60 paths.
- `access_caller` checks the range test of the adapter for arbitrary lengths. It then follows the 16 calls for one million rows to an assertion or the next call.

The program [`access_observer`](../access_observer) answers the memory requests of [`isa_checks`](../isa_checks), prints both reports, and explores edited bodies. Its test uses 398 random requests, a modeled batch with 989 words and 60 paths, the pinned caller and adapter, and 18 edits. All expected answers come from the Python analysis or its recorded report. The modeled batch says nothing about the real one, which needs the pinned image.

```sh
sh formal/native/reconciliation/access_observer/test.sh "$Z3" [EXECUTABLE]
```

A register that a return, a batch call or the end of the range test needs can have no value after an edit. An edit can also leave the closure before its first call. These are refusals. Python stopped there with a `KeyError`, `AttributeError` or `IndexError`.

A refusal for an unrecognized address gives the instruction but not the address term that Python printed. A refusal for several unreadable registers lists them in the order of the instruction, since Python printed a set.
