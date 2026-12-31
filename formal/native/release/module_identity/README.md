# Lean proof archive identity

The [Makoto checker](src/main.mkt) reconstructs the import graph from
Lean's own dependency listings. The [process adapter](resolve.sh) resolves
filesystem paths and runs `lean --deps` in the requested search order.
Makoto records the dependencies and hashes each source and compiled
object. The [archive adapter](../string_evidence/objects.sh) also
rebuilds project support modules with Lake's setup when available.

`probe` emits a sorted, duplicate-free set of Lean imports for the seed
objects. Importing the seed names catches a shadowed seed even when no
other project module imports it. `advance` replays the ordered observations
and asks for the next unvisited object or returns the complete archive.
For overlapping artifact roots the nearest enclosing directory supplies
the module name. Only modules under Lean's own library root are omitted.
Project support modules under `.lake/build/lib/lean` use their checked
sources in `formal/lean`.

With `--graph`, the adapter returns the same inventory in `objects`,
the source paths in `sources` and each module's sorted direct imports
in `graph`. This mode requires one source path per module so the
[word replacement audit](../kernel_words/README.md) can rebuild it.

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
MODULE_IDENTITY_CHECK_LEAN=1 sh formal/native/release/module_identity/test.sh
bash formal/native/release/module_identity/resolve.sh -I "$work/direct" \
  -I formal/lean/.lake/build/lib/lean -- "$work/direct"/*.olean
bash -euo pipefail -s "$work/direct" <<'SH'
native=$PWD/formal/native
work=$(mktemp -d)
. "$native/release/literal_tools.sh"
. "$native/release/string_evidence/objects.sh"
formal=$(cd "$formal" && pwd -P)
suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
export MAKOTO_MODULE_IDENTITY=${MAKOTO_MODULE_IDENTITY:-$(literal_build release/module_identity)}
mkdir "$work/cache"
root=$(cd "$1" && pwd -P)
search=("$root")
archive_objects "$root"
echo "$(jq length "$work/objects") compiled modules"
archive_stale "$root"
echo "Rejected stale object $(cat "$work/stale")"
rm -rf "$work"
SH
```

The direct-stack archive for image
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`
contains 25 modules. Starting from `AllLinkedStackWords` reaches 24 of
them. Starting from one batch reaches five. The checker rejects a missing
source, a missing object, a change to either digest, and different compiled
objects resolving to the same name.
