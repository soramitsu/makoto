# Files of a segmented replay

[vector_segmented.sh](../vector_segmented.sh) passes several JSON files
between the programs that predict, prove and check the retail call. This
package selects, joins and formats them. It decides nothing about the
call itself.

* `text` and `member` print one member of an object.
* `sorted`, `ordered`, `pretty` and `shown` print a document on one line or
  indented, with sorted keys or in the given order.
* `merge` adds the members of a second object to a first one.
* `support` drops the digests of the two generated modules, which the
  complete archive binds separately.
* `stops` packs the length and the last address of each segment for
  [the packet reader](../sail_packets/README.md).
* `inventory` and `proved` refuse two objects whose names differ or have
  another order. They guard the sources given to Lean and the modules that
  it returned.
* `proof` counts the theorems of the Lean run, `origin` records how the run
  was made, and `part` takes one of the four documents that
  `segment_replay report` writes.

The inputs are files, and a missing or repeated member is an error. Run

```sh
sh formal/native/reconciliation/segment_files/test.sh
```

with `MAKOTO_DRIVER` set, or pass a finished build. The expected documents
and digests are those of the Python `json` module.
