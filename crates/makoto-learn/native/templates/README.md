# Fitting redacted lookup programs

These native Makoto fragments fit a small program using a partial
description extracted from source and a sequence of whole-word labels.
They support an indexed byte read with one or two raw key bytes, followed
by a scalar response with an optional extra byte. Training does not
require a teacher trace or a partition of the keys.

## What crosses the source boundary

[parse.mkt](parse.mkt) builds two register programs in the format from
[ir.mkt](ir.mkt). The first computes a subscript. The second transforms
the selected byte. [mask.mkt](mask.mkt) discards information before either
program can be passed to the learner.

| Retained | Fitted from labels |
| --- | --- |
| Input columns, array span, expression connections and repeated uses of the same operator | Identity of every distinct arithmetic and bitwise operator in the subscript |
| Response arithmetic, branch structure, repeated comparisons | Comparison operators on the response side |
| Fixed routing literals and the sorted set of distinct response literals | Assignment of response literals to the anonymous positions |

In a sketch, opcode `ADD` in a route, `LT` in a response or `LIT` in a
response carries a variable number in `value`. Variable IDs are assigned
at first use. For example, the subscript expressions `x % 16` and
`x / 16` produce the same sketch. The fitted programs use ordinary
resolved operations and immediate values throughout.

## Procedure

1. Include the tokenizer from `guided/readset.mkt`, the codec and
   dependency walker from `paths`, and the static part of
   `traces/analyze.mkt` through `cut`. Include `ir.mkt`, `parse.mkt`
   and `mask.mkt`. Call `compile_pair` on source, encoder and target
   name bytes with two fresh programs. Check the returned cut, layout
   and byte widths. Call `redact` on the programs and a fresh sketch.
2. Supply `FIELDS`, `BASE`, `WIDTH`, `KEY_A`, `KEY_B`, `AUX` and
   `MAX_TRAIN_ROWS` as constants. The sentinel for absent columns is
   `FIELDS`. Bind `training_row(serial)` to a deterministic generator of
   complete records. Bind `fetch_label(row, serial)` to either the local
   final-answer function or a replay of the labels it produced.
3. [fit.mkt](fit.mkt) uses N + 24 rows with all array positions set
   alike. This makes their responses independent of the routing program
   even when key columns are inside the array. It tries pairs from the
   literal inventory as ordinary byte values and fills remaining rows
   from the generator. The next 3N + 24 records use independently drawn
   payloads and, where possible, alternate them with patterns of two
   values that have already given different answers. This is a heuristic
   for distinguishing candidates, especially on rarely active branches.
4. Call `fit` on the sketch, an empty model and an empty ledger. The
   learner tries assignments without replacement to distinct variable
   IDs. It checks the response on the equal-payload rows first. For
   each surviving assignment it checks candidate routes against all
   stored final words. No candidate evaluation calls the teacher.
   Stop at the first complete fit. Export only when status is zero.
5. The frozen program needs the record layout, `ir.mkt`,
   [predict.mkt](predict.mkt) and a resolved model. It calls `predict`
   on ordinary encoded records. The search, sketch, sampler and original
   function can all be left out.

## Scope

Use trusted pure functions on independently writable bytes. The walker
supports immutable aliases, a straight-line index computation, a single
direct read or a forwarding helper and an optional matching bounds
guard. Valid subscripts must stay in the array. The auxiliary byte must
lie outside the payload and be distinct from the key bytes. The response
can have scalar bindings, nested conditional expressions, comparisons,
boolean operators and arithmetic. Arithmetic before the read must have
the platform's 64-bit usize semantics and after it u32 semantics.
Widen raw bytes before arithmetic. The parser is a restricted source
reader and does not infer arbitrary Makoto types.

Capacity is 96 instructions per part, ten distinct response literals,
width 2 through 128, and two million candidate trials. The data bound
is `4N + 48` labels. Search can be factorial in the number of unknowns.
A successful fit is evidence on the supplied examples. Other programs
may agree on those examples and diverge on unseen inputs. The solver
does not claim uniqueness or support an arbitrary black-box permutation.

| Fit status | Meaning |
| ---: | --- |
| 0 | All stored words match |
| 1 | Unsupported width or insufficient row budget |
| 2 | Invalid choice space or binding |
| 3 | Unsupported row layout or byte coverage limit reached |
| 4 | Search limit reached |
| 5 | No consistent assignment |
