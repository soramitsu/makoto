# Instruction comparison of the grouped code

`grouped_isa` compares the [effects](../grouped_effects) of the 1,949
words of the batch and its scalar fallback with their SLEIGH
[p-code](../grouped_pcode). [vector_isa.sh](../vector_isa.sh) runs it with
the translator, Z3 and the certificate checker. It replaces
`vector_isa.py`.

* `names` and `questions` list the words for `sail_masks` and `translate`.
* `effects` writes the costs of all words and one formula for each of the
  62 jobs of `vector_evidence plan`. A job that divides two different
  pairs of operands is refused.
* `extracts` compares each `EXT` word with the byte order that Sail gives.
* `edited`, `graphs`, `controls` and `bits` answer the requests of
  [vector_trials](../vector_trials).

`effects`, `extracts` and `controls` ask Z3. Run them through
[run.sh](../solver_terms/run.sh). They write a new file, and a refusal is
one JSON string in it.

```sh
sh formal/native/reconciliation/grouped_isa/test.sh "$Z3"
```

The fixture has the linked batch and an unrelated scalar function of the
same size. The digests of the formulas, the costs and the refusals come
from the Python program with Capstone, pypcode and Z3.
