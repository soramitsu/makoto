# Host side of the Sail trials

This program connects a checker with the Sail emulator in
[vector_sail.sh](../vector_sail.sh). It replaces the class `Machine` and
the assertion check of `vector_sail.py`.

* `relay REPORT` passes the length-prefixed requests of a checker to the
  emulator. The checker reads the replies itself. After the zero frame the
  relay ends the emulator and writes the report to a new file.
* `request IMAGE COUNT` builds the call that must fail with the panic
  counter at `COUNT`. `check IMAGE COUNT REPLY` compares the returned
  registers and all returned memory with the expected state.
* `report FILE` puts the counts and the link records together and prints
  them with sorted keys.
* `observe`, `frames`, `values` and `reached` serve the
  [controls](../sail_results/README.md) of the transport and of Unicorn's
  stops.

```sh
MAKOTO_DRIVER=PATH sh formal/native/reconciliation/sail_host/test.sh
```

The requests, verdicts and reasons in the test come from the Python host.
The image and the replies are synthetic. Set `UNICORN_SDK` to repeat the
stop control. A frame size with a sign, a space or a leading zero is
refused here and was accepted by the Python host.
