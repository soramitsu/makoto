# Packed elements and conversion decoders

Run `sh formal/native/reconciliation/vector_elements/test.sh` with a
Kamotsu from this checkout. To reuse a frozen executable pass its path
as the only argument. The fixtures are inputs to the reader. Their C
fragments are never compiled or executed.

The [packet plans](src/packets.mkt) specify the parent reports, input
modules, source excerpts, negative goals and final report pins. The
[trial driver](../integrated_float_trials.sh) reads authenticated sources, runs
the shared selector and arithmetic checks and passes both translations
to the selected plan. It sends the resulting files and tables to the
independent Lean replay and packet writer.

* `plan elements` and `plan decoders` return the two plans.
* `packed-proof META MODEL POLICY RUNTIME FORMS BUILTINS` checks each
  packed read and write and the three runtime operations. It compares
  the two generated definitions and all loop bindings across builds,
  checks the parent tables, and emits the 96-entry form module.
* `decoder-proof META MODEL POLICY RUNTIME FORMS WORDS INSTRS BASE CONFIG`
  checks 48 inner decoders, 328 argument positions, FP16 enablement,
  rounding, seven runtime operations and the inherited packed proof.
  It checks membership, distinctness and exact cardinality above the two
  register fields before emitting all 108 representatives.
* `elements`, `runtime`, `decoders`, `forms` and `words` expose individual
  checks. [The entry point](src/main.mkt) gives their argument order.

`META` contains local Lean files, parent file contents, selected sites,
word tags, admitted forms, rejected words and the policy model digest.
The packed check also takes both loop binding tables. `MODEL` and
`POLICY` map function names to complete generated C definitions.
`RUNTIME` is the repaired Sail runtime. `FORMS` and `WORDS` are the
digest-checked Lean templates in this directory. The remaining arguments
are Sail sources in plan order.

The regression uses short Sail and runtime excerpts, freshly named C
temporaries, synthetic parent files and the original selector inventory
for the three conversion families. Its generated Lean and binding tables
were compared with the previous independent implementation. It tests
the reader and packet construction. [Full qualification](../concrete-vector.md)
also needs the archived hardware observations, linked objects, execution
formals and Lean audit logs.
