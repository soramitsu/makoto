# Reader call domains

Run `sh formal/native/release/reader_ranks/test.sh` from the repository root
with a Kamotsu built from this checkout. Pass the path of a released
`reader_ranks` executable as the first argument to test those exact bytes.
The fixture exercises W3 at 18 prefix calls, a callee-save register, the
UTF-8 handoff, the 142-instruction bound and 19 input mutations.
The composed fixture checks 18 entries, 23 transfers, the cost of two
nested calls and 15 further mutations. Ten more controls check linked
ranges, command options and receipt publication.

For the linked library, use the image, Core and proof directory from the
same library progress run. Write into a fresh directory.

```sh
bash formal/native/release/acyclic_progress.sh --leaf-domains \
  --image "$image" --core "$core" --control "$proofs/bounds" \
  --readers "$proofs/containers/reader-domains" \
  --prefix "$proofs/scalars/payload-get_prefix" --utf8 "$proofs/utf8" \
  --vector "$proofs/utf8/vector" --scalar "$proofs/utf8/scalar" \
  --out "$work/reader-progress-domains"

bash formal/native/release/acyclic_progress.sh \
  --image "$image" --core "$core" --control "$proofs/bounds" \
  --readers "$proofs/containers/reader-domains" --fixtures "$proofs/fixtures" \
  --domains "$work/reader-progress-domains" \
  --library "$proofs/scalars/payload-get_prefix" --library "$proofs/utf8" \
  --library "$proofs/utf8/vector" --library "$proofs/utf8/scalar" \
  --out "$work/reader-progress"
```

Makoto selects the prefix body by its Core ordinal and linked range,
checks each predecessor receipt against the image and reconstructs the
scalar proposition from the independent interpreter’s path terms.
The driver compares the result with `ScalarProgress.lean` before
replaying the 18 prefix handoffs and the UTF validator. It publishes
`acyclic-domains.json` only after Lean, `leanchecker` and independent RUP
replay succeed. The composed return proof consumes the receipt and the compiled
module alongside the closed fixture domains. The native checker matches
each call to its exact domain and uses `std::graph::weighted_costs` to
charge both a returning callee and its continuation. Lean checks these
costs against the linked control flow and tests a redirected tail call,
an undersized budget and a self-loop.
