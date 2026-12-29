# Interpreter frames and entry

Use Kamotsu built from this checkout. From the repository root run

```sh
bash formal/lean/audit/NativeProof/runtime_frames.sh
bash formal/lean/audit/NativeProof/runtime_entry.sh
```

The drivers build private packages, read the production Rust files and
compare the generated Lean bytes. Pass `--write` to regenerate the relevant
module after reviewing source changes. Set `RUNTIME_FRAMES` and
`RUNTIME_RVALUES` to reuse previously checked executables.

The frame projection reuses the slot reader. It checks 17 frame edits
and four changes to the closed fold path. It translates the altered
index guard as a second Lean term. The entry projection derives the
step and depth defaults, matches the transfer of limits and rejects 19
changes. A separate generated model preserves the changed step check.

The two checks share the reviewed bodies in `guards.rs.in`. In particular
the initial machine has no comparison observer. The frame check excludes
the borrowed recursion path for the four decoded checker functions
because its first argument requires a struct. These source checks do
not establish correctness for arbitrary interpreter executions.
