# Cases for the mixed word and GMP helpers

The [test program](../runtime_mixed.c) calls the helpers of `lib/sail.c`
that combine machine words with GMP values. This package makes its input,
predicts its output from [an oracle](src/oracle.mkt) on unbounded integers,
and turns compiled results into the rows of a Lean module.

The oracle does not read the C or Lean definitions. The case generator
repeats the `random.Random` stream of the original script through
`std::mt19937`, so the recorded input digests stay valid.

| Mode | Output |
| --- | --- |
| `valid` | 80,000 cases, 2,000 for each of 40 helpers |
| `expected` | the oracle's output for `valid` |
| `check OUTPUT` | `80000`, or the first wrong case of each helper |
| `noticed OUTPUT` | the number of wrong cases of each helper |
| `outside` | 179 rows with negative values or outside a precondition |
| `table` | 480 small valid cases, then `outside` |
| `lean TEMPLATE TABLE OUTSIDE` | `RuntimeMixedRows` with the compiled results |

`TABLE` is the program's output for `table` and `OUTSIDE` its output for
`outside`. A valid row must agree with the oracle. A row outside the
theorems must be the same in both outputs.

A result is seven hexadecimal numbers: the length, the returned word and
five cells. The reader accepts only the form that the test program prints.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/runtime_mixed/test.sh
```

An executable can be given as the argument. The input digests, the
refusals of twelve changed outputs and the digest of the Lean table come
from the script that this package replaces. It gave no reason for two
malformed outputs, so the test has the reason of this package.
