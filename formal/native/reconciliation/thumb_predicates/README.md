# T16 branch predicates

Run the standalone comparison with a Kamotsu built from this checkout,
`jq`, `gzip` and `shasum`.

```sh
sh formal/native/reconciliation/thumb_predicates/test.sh
```

The script builds a temporary package unless given the path to an
existing checker. Set `KAMOTSU` to select the compiler. The fixture
contains the six Sail definitions, five flattened C procedures and two
85-row tables from the prior reader. It includes the rendered setup terms
and a small example of the two fetch paths. The C observations came from
a reconstructed model. Production always reads the authenticated inputs
described in [the branch audit](../thumb-condition.md).

## Reader boundaries

* [`sail`](src/predicates.mkt) checks the current-condition getter,
  branch, PC update, IT test and condition dispatch. It parses the eight
  match arms and evaluates all 256 combinations of NZCV and condition.
* [`values`](src/machine.mkt) additionally reads five C procedure
  signatures and their flattened programs. The interpreter follows
  reached assignments, calls and branches. Each run starts with fresh
  bindings. It rejects uninitialized reads, writes outside the permitted
  locals and scratch cells, unsupported reached commands and changes
  to external call arguments or order. It compares all 256 C results
  with the Sail table, checks 256 PC updates and exercises 7,168 decisions
  over immediate bytes, encoded conditions and predicate replies.
* `trace` evaluates the C IT predicate for both mode replies and all
  256 byte inputs. It emits the result and every external call with its
  arguments. The [terminal checker](../terminal_group/src/main.mkt)
  compares those traces independently.
* [`dispatch`](src/branches.mkt) takes the ordered observations from
  [dispatch_clauses](../dispatch_clauses/README.md) and
  [dispatch_decode](../dispatch_decode/README.md). It compares the first
  matching clause and argument fields with the expected B T1 operation
  on all 3,584 halfwords in the selected range.
* [`links` and `setup`](src/links.mkt) check the fetch indices and the
  order of the calls that set the condition and start decoding. They
  emit the call indices and the combined Lean setup module, respectively.

The [host](../thumb_condition.py) supplies the source definitions, parsed
programs, lowered trees and rendered terms from the existing wrapper
readers. The test compares the new outputs to independently recorded
values and checks all seven historical controls, nine additional program
edits and three changed fetch paths. These checks leave the syntax
projection, observation harness and bindings from the packet to the Lean
inputs in the trusted base.
