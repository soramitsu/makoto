# Descriptor lifetimes

Run the scope controls from `formal/lean/audit/NativeProof` with a pinned
direct-table history and a Kamotsu built from this checkout.

```sh
bash local_controls.sh --scopes --history "$history"
```

The driver stages the C program and caller in a temporary directory and
uses `local_probes` to add the samples. The native reader takes the
instrumented program and caller as two file arguments. Its `branches`
mode emits the branch list inserted into `LocalScope.lean.inc`.

The reader visits the eight covered functions once each. At a call it
saves the currently observed objects for the callee. Leaving a block
expires the objects declared there, while an `else` restores the set
visible before the first arm. A guarded assignment can preserve an
overlap with an object that expired before the destination was sampled.

This is a projection of the pinned C subset. It tracks sites 1 through
41, at most 64 live declarations per function, 32 nested blocks and
variable names up to 16 ASCII bytes. Unknown or repeated observations
cannot introduce a second object at an existing site.

The `controls` mode checks 155 overlap pairs for 33 objects. Extending
the saved vector's lifetime adds three pairs. Moving a sample past the
nested call removes four. Deleting the guarded copy removes one.
Three further edits check missing and repeated declarations and an
incorrect pointer parameter. The frozen native release replayed 1,033
obligations and reproduced both files in a locked rebuild.
