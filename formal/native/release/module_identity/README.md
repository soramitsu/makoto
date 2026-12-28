# Lean proof archive identity

The [Makoto checker](src/main.mkt) reconstructs the import graph from
Lean's own dependency listings. The [host](../../core_binding.py) resolves
filesystem paths, runs `lean --deps` with the original search order,
reads and hashes each requested source and compiled object, and rebuilds
project support modules with Lake's setup when available.

`probe` emits a sorted, duplicate-free set of Lean imports for the seed
objects. Importing the seed names catches a shadowed seed even when no
other project module imports it. `advance` replays the ordered observations
and asks for the next unvisited object or returns the complete archive.
For overlapping artifact roots the nearest enclosing directory supplies
the module name. Only modules under Lean's own library root are omitted.
Project support modules under `.lake/build/lib/lean` use their checked
sources in `formal/lean`.

`compare` checks a nonempty inventory and every complete source and object
record. The host supplies compact JSON with sorted keys for exact comparisons.
`stale` checks the negative control with a substituted real object, keeping
its checked source unchanged. These checks establish the identities of the
files involved in replay. The Lean compiler and checker still establish the
proof terms.

Run the transcript controls with a Kamotsu from this checkout. For a real
archive, use an output directory from the [direct stack stage](../link_marks/README.md)
and the Lean version pinned in `formal/lean`.

```sh
sh formal/native/release/module_identity/test.sh
PYTHONPATH=formal/native python3 -B - "$work/direct" <<'PY'
from pathlib import Path
import sys
from core_binding import objects, stale_archive_control
root = Path(sys.argv[1]).resolve()
print(len(objects(root, [root])), 'compiled modules')
print('Rejected stale object', stale_archive_control(root, [root]))
PY
```

The direct-stack archive for image
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`
contains 25 modules. Starting from `AllLinkedStackWords` reaches 24 of
them. Starting from one batch reaches five. The checker rejects a missing
source, a missing object, a change to either digest, and different compiled
objects resolving to the same name.
