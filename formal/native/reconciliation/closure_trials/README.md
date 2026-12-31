# Full-register direct trials

Run the portable fixture with a Kamotsu built from this checkout.

```sh
sh formal/native/reconciliation/closure_trials/test.sh
```

Pass a compiled `closure_trials` binary as the optional first argument.
The fixture uses `jq`, `awk`, `dd` and `shasum`. It exercises two families
of direct calls, competing writes to the same byte, a repeated read,
a mixed read and write, the highest unsigned address, a pair of
register snapshots and both observer templates.

## Interfaces

* `plan SYMBOLS DIRECT LOG_A CASES_A RAM_A LOG_B CASES_B RAM_B` reads
  global target names and checked direct ABI requests followed by the
  two archived families. Each family supplies the direct log, paired
  35-word commands and byte traffic. It returns a JSON array containing
  the ordered calls, the program schedule and the sparse image.
* `wire PLAN MODES` encodes the image, ten reset requests and one
  68-word little-endian record per program. The atomic reader supplies
  its own calls, schedule and image using this same format.
  `image PAIRS` writes the corresponding decimal Sail input.
* `reduce CALLS_AND_SCHEDULE MODES KEYS PLAIN` reads full register dumps,
  checks field order, outcomes and call boundaries, and emits the seed
  lines, a NUL separator and the ordered changes. Each endpoint is
  compared to its mode's initial seed. The independent
  [expansion](src/expansion.mkt) reconstructs every original byte.
* `expand CALLS_AND_SCHEDULE MODES KEYS SEEDS BANK` checks the ten
  ordered images of 1,391 registers. It feeds each unchanged range and
  each replacement to the streaming SHA-256 implementation. The output
  contains the recovered digest, ordered outcomes and change counts.
* `controls SEEDS BANK` emits a JSON line of eight expected refusals
  and the augmented input. `verdicts OUTCOMES TEXT` checks the positive
  results and the [reason for each rejection](src/challenges.mkt).
* `memory SCHEDULE_AND_IMAGE LOG` checks [byte traffic](src/traffic.mkt)
  in program order. A second call must observe a changed byte written
  by its predecessor. Omitting the initial image and resetting between
  calls must each yield a stale read. `atomic-memory` checks the independent
  single-call corpus without requiring those controls. Both modes emit
  counter and access tables on separate JSON lines.
* `plugin TEMPLATE STATE` joins the concrete Sail plugin with
  [the state comparison](../closure_state.ml).
  `observe WRAPPED HOOK` changes the [byte recorder](../ram_trials)
  to suppress writes made while installing the initial image.

To choose a writer, the planner considers write-only predecessors in
the same register mode. It maximizes the number of distinct read
addresses covered, then the number of final writes differing from the
initial pattern. The highest ordinal wins a tie. The planner reduces
addresses modulo 255 before multiplying to preserve the mathematical
result at the end of the 64-bit address space.

## Port checks

The previous and Makoto readers agreed on all 5,146 synthetic single
calls and 480 selected pairs, including all 3,067,336 command bytes.
The independent expansion recovered the SHA-256 of the original
179,423,493 register bytes from 292,954 seed bytes and 376,614 bytes
of changes. Both readers reproduced the existing 528 atomic requests
in 293,192 bytes and the corresponding 371-byte initial image.
Three further schedule comparisons exercised tie breaking, changed
writes and different register modes. Both readers rejected 41 changes
to calls, traffic, schedules, register dumps and observer sources.
The local release replayed 6,171 native goals and ran 1,251 native
examples. The locked build reproduced the executable, Ofuda and evidence.

The two implementations produced the same 14,981-byte OCaml plugin
and 19,918-byte C observer. Clang checked the observer with the Sail
and GMP headers. The [host](../closure_execution.sh) was compared with its
predecessor on stand-ins for the model, the Sail tools and most readers. Register generation has
its own [fixture and model limitations](../initial_bank/README.md).
Replaying the measured [full execution](../closure_state.md#reproduction)
still requires the authenticated model, policy object, original direct
logs and the Sail 0.19.0 environment.

The expansion and traffic readers agreed with the previous implementation
on 56 accepted inputs and 56 refusals. The 6,106-execution fixture covered
8,493,446 register comparisons and 480 observing pairs. With modeled host
output and the checked atomic predictor, the complete assemblies reproduced
all ten ordinary files and all seven atomic files for 528 cases. These
checks leave the authenticated Clang and Sail execution outstanding.
