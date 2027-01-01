# Signed host matrix audit

```sh
bash formal/lean/audit/NativeProof/host_matrix.sh
```

The script lifts the call of `np_kernel::check` into
[the definitions](../HostMatrixSource.lean) of the
[host matrix proof](../HostMatrix.lean) with
[the reader](../host_call/README.md). It then runs the driver with
[a recorder](../production/host/recorder.mkt) in place of the checker.
`KAMOTSU` selects the package compiler, `HOST_MATRIX` and `HOST_CALL`
finished programs, and `MAKOTO_SEED` the compiler of the driver.

[A separate implementation](src/cases.mkt) predicts a rejection, a refusal
for size, or the column count, the selected weights and the cell words in
order. It computes each sign and both 64-bit limbs independently of the
driver. A row with weight zero still counts toward the limit of 65,536
cells. All seven cases run on the driver and on six copies with one
[changed line](changes.tsv). Every copy must differ from the prediction.

The Rust driver also had a case with rows of unequal length, which it
rejected. A branch of `np_rows` has one width for all its rows and cannot
hold such a matrix. The script checks that its input is refused.
