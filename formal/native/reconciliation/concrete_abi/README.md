# Concrete operand ABI

Run the fixture from the repository root with `KAMOTSU` pointing to a
compiler built from the same checkout. Pass an absolute path to an
already built `concrete_abi` executable as the sole argument to reuse it.

```sh
sh formal/native/reconciliation/concrete_abi/test.sh
```

The [case builder](src/main.mkt) writes the two input banks in target
order, with two copies of each request. The [execution host](../concrete_replay.py)
binds each target to its authenticated formal signature. The supplement
and closure hosts reuse the same request layout. The [width reader](src/widths.mkt)
follows the declared types in the C preamble and the field references in
each helper before the [C generator](src/display.mkt) emits the observer.

The fixture pins bytes from the independent producer and checks malformed
declarations and requests. The [full replay](../concrete.md) also needs the
signed parent archives, model, object and runtime.

## Source and observer checks

The [declaration reader](src/declarations.mkt) recovers the seven tables
from the generated C preamble and the concatenated Sail source. An exact
repeat of a Sail signature is harmless. A conflicting declaration fails.
`bank-schema` selects the fields needed by the [initial register
driver](../initial_bank/README.md).

The `direct`, `direct-fpsr` and `observer` modes take the C model, Sail
source, ordered rows of target symbol, signature and effect program,
and [the C template](../concrete_trace.c). The supplement forces the
FPSR definition before visiting the targets. The observer emits the
decoded helper names, a NUL, then the C program. Its [site check](src/access.mkt)
counts calls from the effect tree and consumes one count per rewritten
C call. A missing or extra site fails. An output pointer is never a
Sail input.

Both schemas and three generated programs matched the original fixture
bytes. Both implementations rejected 30 changed inputs. The test also
checks conflicting signatures and duplicated template markers.

A separate comparison with the reconstructed model and 22 pinned Sail
inputs matched 87,764 globals, 901 structures, 79 enums, 1,391 registers,
32 field tables, 12,103 signatures and 886 widths. The direct driver
matched on all 2,573 signatures with the available effect rows and on
a 483-row supplement sample. The observer matched on 126 of 127 available
scalar programs. The reconstructed model lacked `zPC_read` for the other
program. With an explicit FPSR read added to these partial inputs, Clang
accepted both direct programs and the combined observer. These inputs
have different digests from the issued packet.
