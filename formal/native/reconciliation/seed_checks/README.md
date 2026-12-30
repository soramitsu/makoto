# Seeded retail controls

Use Kamotsu built from this checkout. Run the portable test with the
small fixture payload and saved observations first.

```sh
d=formal/native/reconciliation
sh "$d/seed_checks/test.sh"
```

Run the [seed project](../seed_project) controls with sh, jq and Kamotsu.

```sh
sh "$d/retail_seed_audit.sh" --controls
```

The [Makoto reader](src/main.mkt) checks the seed cursor and batch
layout during normal qualification. In the control run it requests
the first row and a change to the high byte of each of its eight
columns. It checks the resulting endpoints, archive options and driver
identity errors. For the million-row seed it checks the last state,
ordered module names and digest of the cursor table, all sixteen
generated Lean modules and the certificate.

With `MAKOTO_TEST_RETAIL_LEAN` and `MAKOTO_TEST_LEAN_BIN` set to the
locally built dependency directory and Lean 4.30.0 binaries, the
observer also runs Lean on three claims supplied by Makoto. The first
partial waiver must pass both Lean and leanchecker with the expected
axioms. Changing either the cursor or the credit must cause a kernel
reduction to false.

Set `MAKOTO_SAIL_SEGMENTS` to check both linked programs under
`target/services-02` against a recorded segment directory. The reader
checks the two source projections, page hashes, counts and trace data
module. It swaps two scalar row choices and requires rejection of the
resulting equal-length PC stream as well as a wrong image and three
damaged segment inputs. Only the live run uses the retained inputs.
