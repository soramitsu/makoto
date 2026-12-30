# PNEXT search and predicate update

The [reader](effect_programs/src/pnext.mkt) checks `zexecute_PNEXT_P_P_P__`, the
only surviving SVE execution body with a `while` loop. Its five calls
occupy zero-based positions 4,749 through 4,753 in the 11,235 ordered
labels. The Sail and repaired C operands have the same order at all
five sites. Each passes a vector length followed by the destination
predicate register, the element size and the source predicate register.
The reader checks the 20 positions against the pinned function and
site tables.

## First hit and loop termination

PNEXT starts one element after the last active element of the old
destination. If that predicate has no active element, the initial
index is zero. The source tests the exclusive bound before probing
the governing mask. A failed probe advances the index by one. A
successful probe stops the search.

The [value projection](effect_flow/src/dataflow.mkt) replaces that loop with a
counted traversal ending at the bound minus one. A probe runs only
when the carried index equals the traversal index. A hit holds the
carried index fixed. Every subsequent iteration skips both the probe
and the test of its reply.

[EffectSearch.lean](EffectSearch.lean) instantiates
[the effect interpreter](EffectProgram.lean) on the actual projected
loop. The reader checks the source and C loop shapes separately and
compares both complete programs. It reconstructs 37 expression
definitions and the two statements for the loop and the full
instruction. Their symbol and action numbers are local to this
instruction.

* `unfold_search` proves termination of the direct search via the
  counted traversal for arbitrary signed starts and bounds, arbitrary
  old scratch values and any fixed predicate.
* `exact_search` proves both directions of the correspondence,
  including the exact sequence of probe indices. `first` and
  `probes` characterize the selected index and the contiguous interval
  visited. A start at or beyond the bound produces no probes.
* `disabled` gives the immediate exceptional result of a denied access
  check. The projection sends no predicate read or write in that case.
* `pnexec` gives the successful register and flag actions. The two
  predicate reads precede the update, so source and destination can
  alias. The active predicate bits use stride `esize / 8`. A hit sets
  exactly its bit in the low predicate, and an exhausted search
  yields zero. N samples the first active result, Z tests for no
  active result, C negates the last active result and V is clear.
* `live_bits` proves that every probe index selects an in-range bit.
  `preserve_bank` proves the low result, the unchanged upper part of
  the destination and preservation of every other predicate.

The packed model uses the retained upper bits allowed by
`Unpredictable_SVEZEROUPPER = false`. Its arithmetic proof covers
vector lengths of at least eight bits and element sizes of 8, 16,
32 or 64 bits. The pinned instruction admits only 128, 256, 512,
1,024 and 2,048 vector bits.

The raw parsers, normalization, expression encoding and binding of the
call metadata to the source remain trusted. The proof assumes
well-formed registers and arguments, stable vector length, successful
runtime operations and primitive calls implementing the specified
reads, probe, predicate tests, writes and access decision. It models
the exceptional request and leaves the architecture's exception entry
open. The ordered metadata check leaves the theorem connecting an
arbitrary reached decoder call to the installed C runtime open.

## Portable checks

From the repository root with Kamotsu built from this checkout, run

```sh
for package in effect_programs predicate_trials vector_tables; do
    sh "formal/native/reconciliation/$package/test.sh"
done
```

The [plan](effect_programs/pnext.json) fixes the original domain, argument
order, loop fragments, primitive numbering, thirteen body edits and seven
false claims. The reader checks the plan digest before consuming its data.
The [Lean comparison](effect_programs/src/search_lean.mkt) binds the
isolated loop, suffix, complete statement and 37 expressions to their
ordered definitions. The [vector reader](vector_tables/src/main.mkt)
compares the two disabled observations and 5,120 expected records,
then repeats the comparison after five individual byte changes.
The [host](effect_vector.py) supplies each changed body to the ordinary
parser and projection reader. Full replay also requires the inputs below.

## Direct trials and reproduction

The [predicate driver](predicate_trials/README.md) invokes the
instruction in the pinned repaired object. It passes one packed state
per legal argument vector, including every pair of register numbers.
All 5,120 enabled trials agree with an independent computation of
the 256-bit destination and NZCV. There are 320 cases with the same
source and destination. The input patterns repeat across four groups
of predicate registers.

| Selected position among active mask elements | Cases |
| --- | ---: |
| First, including the sole active element | 989 |
| Between first and last | 407 |
| Last, with an earlier active element | 284 |
| No eligible element | 3,440 |

A disabled trial matches the standalone access check. The controls
reject 13 edits to the bodies, five edits to native observations and
seven false Lean claims. Lean and `leanchecker` checked two modules
with 31 audited declarations including the shared effect interpreter.

From this directory, use the Sail packet, dispatch packet's `arm64`
directory and inner decoder packet as the three inputs.

```sh
python3.12 -OBS effect_vector.py --run-search --packet "$packet" --arm "$arm" --inner "$inner" \
  --object "$object" --gmp "$gmp" --lean-bin "$leanbin" --out "$search"
```

For offline replay, the command below rebuilds the terms and native
expectations from the immutable inputs. It checks the recorded results,
source files, native driver and declaration reports against the pinned
archive.

```sh
python3.12 -OBS effect_vector.py --run-search --packet "$packet" --arm "$arm" --inner "$inner" \
  --archive "$search"
```
