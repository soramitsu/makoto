# Memory and LDPOVERLAP observers

Use Kamotsu built from this checkout and run

```sh
sh formal/native/reconciliation/mops_observer/test.sh
```

The optional first argument selects a frozen binary. This fixture checks
the exact driver and runtime bytes and 50 rejection cases. Its synthetic
model declarations and reset ABI are shared with the scalar tests.

- `driver TEMPLATE ABI MODEL` checks 29 register declarations, six Boolean
  prototypes and the configuration setter as complete lines of MODEL.
  The [reset reader](../thumb_reset.py) supplies the other declarations
  and layouts from the same model. The reader fills each template hole
  once and lists registers 0 through 30 in order. The [memory
  driver](driver.c.in) observes all steps and tag sentinels. The
  [LDPOVERLAP driver](choices.c.in) observes one instruction from reset.
- `instrument access.c.in RTS` requires a unique definition signature
  for each read and write of bytes and tags. The original function bodies
  remain under local names. The appended wrappers record accesses after
  the original operations and preserve return values.

The [host](../integrated_memory.py) checks the object and runtime pins
before linking. It regenerates the instrumented runtime before using it,
compares both executable identities and checks the clean and monitored
architectural streams against one another and the [independent memory
interpreter](../mops_trials/README.md).

The migration check reproduced all 19,971 instrumented bytes for the
pinned Sail runtime. The local C model lacked four MOPS option declarations
and both readers rejected it. A separate fixture added those declarations
to test the real layouts. Both readers emitted identical driver bytes
and Clang accepted all three generated sources. Running the linked
models requires the [qualified builds](../integrated-memory.md).
