# ARM decoder formal lists

Run `sh formal/native/reconciliation/dispatch_formals/test.sh` with
`KAMOTSU` pointing to this checkout’s compiler. The regression uses tiny
Sail and C examples. The expected hashes were recorded from the independent
reader before porting it. [Full replay](../dispatch.md) also needs the
authenticated Arm source and the repaired Sail C translation unit.

The Makoto checker keeps the declarations and actual arguments separate
from the independent [dispatch clause](../dispatch_clauses/README.md)
and [C table](../dispatch_decode/README.md) readers. It reads the following inputs.

* `source NAMES FILE...` parses the Sail signatures, formal patterns,
  slice assignments and calls in the named files. Each destination needs
  a unique declaration, definition and site in one file.
* `target MODEL TABLES REGION...` parses the C signatures directly from
  the generated model. Each region corresponds to one table group in input
  order. The reader resolves actual names using local slice assignments
  and checks that unit dummies are unused.
* `bind ROW` checks one tuple containing a group name, both dispatch rows
  and both signature observations. Success returns the ordered parameter
  triples and optional unit dummy. `controls ROWS` selects the first unit,
  singleton, equal-width pair and escaped argument cases, repeats the
  binding check on 22 changes and records the rejection reasons.
* `documents SOURCE GENERATED SAIL C INPUTS` joins the two tables and
  signature maps, checks the full count and tags and reproduces the three
  archive files separated by NUL bytes. The model identity and four source
  digests in `INPUTS` come from the [packet reader](../dispatch_audit.sh).
  The formal list must match the digest used by the
  [binding proofs](../dispatch_links/README.md).

The full run checks 3,939 handlers, 21,597 ordered fields and 33 unit
arguments. Its claim ends at parameter binding. Executing the selected
handler involves a separate set of proof obligations.
