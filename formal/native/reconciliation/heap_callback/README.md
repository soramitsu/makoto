# GMP resize observation

The [driver](../sail_heap_gmp.sh) runs the isolated epoch check before
it accepts a callback. Only explicit live mode compiles an observer.
Archive mode reads the recorded heap, epoch and GMP words. The Makoto
reader compares both input digests with the epoch report, binds the
allocation serials and addresses to the two frames, and checks the
144-byte helper digest. It writes `HeapGmpData.lean` from the recorded
words. Lean and leanchecker run on the two fresh modules. The reader
checks their sources and all four dependency reports.

```sh
d=formal/native/reconciliation
sh "$d/heap_callback/test.sh"
sh "$d/sail_heap_gmp.sh" --run "$archive" --output "$new_directory" \
    --lean-bin "$LEAN_BIN" --mutations
```

The portable inputs use the [first-step fixture](../heap_monitor/README.md)
and a constructed 12-word callback. The recorded addresses in
`fixtures/call.bin` refer to that fixture. Supply `MAKOTO_GMP_IMAGE` to the
portable test for the positive source and report comparisons. It reads
36 words at file offset `0x129f4` from a thin Arm64 library without
loading it. The matching Homebrew GMP 6.3.0 Sequoia bottle has SHA-256
`b30bf31c50c294e0981d2a7cb4c149e9c43f50f3cf4f7f552c3dcf9da66b95b5`.
The selected instructions have SHA-256
`9ee9bb05f7d7013a7fd34d48eb96cac481d0c67e6eacb722eb4a14e55ef4e5e8`.

The [theorem](../HeapGmp.lean) interprets one path of 22 instructions
and assumes the callback returns normally. See the
[storage audit](../grouped-arm64.md#indirect-register-storage) for
the capture procedure and remaining assumptions.
