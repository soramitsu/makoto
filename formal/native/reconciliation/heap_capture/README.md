# Sail heap captures

Run `sh formal/native/reconciliation/heap_capture/test.sh` with Kamotsu
from this checkout. This exercises the observer edits without compiling
or running Sail. For the first-instruction archive use

```sh
d=formal/native/reconciliation
sh "$d/sail_heap_epoch.sh" --output "$epoch" --mutations
```

Only supply `--build` and `--request` for a trusted local build and a new
destination, as in the [storage audit](../grouped-arm64.md#indirect-register-storage).
The [Makoto program](src/main.mkt) checks the request, reads 16 bounded
regular files, hashes their individual digests in order and checks the
build identity. The staged copy is private. Adapter, allocator, prefix
and resize observers each require unique source anchors. The bank probe
also checks two sequences of instructions in the fresh executable.

[run.sh](run.sh) invokes the local compiler, links GMP and runs that new
observer. It never compiles files from an archive. The
[reader](../heap_monitor/README.md) checks saved observations separately.
The optional `HEAP_CAPTURE` and `HEAP_MONITOR` variables select prebuilt
local checker executables. Leave both unset to build from this checkout.
