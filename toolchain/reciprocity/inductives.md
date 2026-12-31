# Native replay of inductive declarations

The [graph reader](graph.mkt), [primitive boundary](boundary.mkt) and
[structural checker](indcheck.mkt) operate on local declaration data.
[The standalone driver](inductive.mkt) checks signatures and computation
rule shapes. The [term checker](terms.mkt) supplies the additional typing,
universe and conversion obligations. Run [scope](scope.mkt) and the
statement and closure checks against the same private copy. Structural
acceptance alone does not establish a theorem.

## Reproduction

From the repository root, with the local proof data under
`target/reciprocity/exports/`, run

```sh
PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh export-euler
```

The [mutation script](../../examples/learn-reciprocity/inductive-test.sh)
uses a closed prefix through the first nested family. It first requires
both programs to accept that prefix, then checks rejection status and
diagnostics after changing types, names, universe order, constructor
metadata, recursive arguments, ordinary and nested computation rules,
and the availability of an inhabitant for the literal type. It also
replaces natural addition and multiplication with constant zero in a
separate graph. The recurrence for multiplication then holds relative to
the replacement addition. This must never authorize ordinary numeric
multiplication. The test checks that the altered product of 1 and 1
reduces to 0 and refuses a proposed reflexivity proof that it is 1.

For the standalone structural check, including its synthetic negative
occurrence fixture, use the pinned Makoto seed. These commands read
the exports and do not invoke an external prover.

```sh
set -eu
export PATH=/usr/bin:/bin
d=$(mktemp -d)
src=toolchain/reciprocity
cp "$src/inductive.mkt" "$d/main.mkt"
for name in universe levelread graph indcheck boundary; do
    cp "$src/$name.mkt" "$d/"
done
sh toolchain/input.sh "$d" universe levelread graph indcheck boundary > "$d/input"
target/toolchain/makoto-seed < "$d/input" > "$d/inductive.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$d/inductive.c" -o "$d/tests"
"$d/tests"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$d/inductive.c" -o "$d/inductive"
"$d/inductive" target/reciprocity/exports/euler.ndjson
"$d/inductive" target/reciprocity/exports/norm.ndjson
```

The last command deliberately exits with status 1 when the sole remaining
structural obligation is conversion in block 1382. The standalone run
checked all 455 Euler blocks and 1,539 of 1,540 norm blocks. The integrated
term checker handles code 9 as detailed below. These counts describe
inductive blocks, excluding the proofs of ordinary declarations.

## Input and identity

`graph::read` builds a shared DAG from the canonical export format. The
pinned seed stores record tables as flat vectors, accessed by `term`,
`decl`, `name`, `rule` and `block`. Expression references point strictly
backward. Each constant records its full level argument list using the
[universe table](universe.md). The reader rejects unknown references,
wrong level arity, duplicate declarations, repeated level parameters and
noncanonical decimal literals. The name table compares the full parent
and numeric or UTF-8 string suffix at every hash collision. Strings
preserve canonical JSON escapes. Unsupported escapes, invalid UTF-8,
overlong sequences and unpaired surrogate encodings are rejected.
The identifier `A.B` with two path components cannot be supplied by a
single label containing a dot.

The graph reader enforces a 4,096 byte line limit, 25 million terms,
two million nonzero names, 64 million constant level arguments, four
million parameter and member entries per table, 128 MiB of stored label
and literal bytes, and 512 probes per name bucket. Level limits are
documented with the universe pass. Callers discard all state on failure.
The [scope pass](scope.mkt) separately checks binder depth and free
universe parameters on precisely the same bytes.

## Primitive boundary

Exactly three axioms are permitted. Their entire signatures are checked
against fixed expressions with de Bruijn indices and exact universe
arguments.

* `propext` converts an equivalence of two propositions to their equality.
* `Classical.choice` produces an element from nonemptiness in any universe.
* `Quot.sound` identifies the quotient images of related elements.

The four primitive quotient declarations are `Quot`, `Quot.mk`,
`Quot.lift` and `Quot.ind`. Their kinds, universes, domains, result types,
relation-preservation condition and induction motive are checked.
`Eq`, `Iff`, `Nonempty`, `Nat`, `Bool` and their constructors are checked
by name, declaration kind, type, parameter and field counts, and order.
The remaining inductive and typing checks still apply to these families.

String literals can be treated as opaque constants of type `String`.
Let xs be `List.nil Char` and let b be `List.utf8Encode xs`. The
constructor `ByteArray.IsValidUTF8.intro` with xs and reflexivity on b
gives a proof of validity for b. Applying `String.ofByteArray` supplies
an inhabitant. The boundary checks the signatures needed for this
derivation and rejects literals introduced before completion of that
block. There is no literal-to-constructor reduction or principle stating
that unequal byte sequences denote unequal strings.

## Constructor and recursor reconstruction

For a family F, the common parameter telescope must match each constructor
and the recursor. Constructor results have the form F applied to those
same parameters followed by the declared number of indices. In ordinary
fields, index terms and every negative position, all global references
must precede the block. A recursive field has the form
`Π xs, F params indices`, with no occurrences of F in the domains of xs.
This supports direct and function-valued recursive arguments. Earlier
definitions are required to satisfy the ordinary dependency discipline.

The checker reconstructs and compares all of the following.

1. The motive takes the original indices and a major premise of type
   `F params indices`. Its codomain is Prop or the recursor's additional
   universe parameter.
2. Each minor premise takes the constructor fields and then an induction
   hypothesis for each recursive field in field order. For a field r with
   arguments xs the hypothesis is `Π xs, motive indices (r xs)`. The
   conclusion applies the motive to the constructor result indices and
   the constructor applied to the parameters and fields.
3. The major premise uses the same index telescope under the motives
   and methods. The final result applies the motive to these indices
   and the major premise.
4. Each computation rule must abstract precisely the parameters, motive,
   methods and constructor fields. Its body applies the corresponding
   method to the fields, then passes recursive calls in the same order.
   Each such call uses the full shared prefix and the correct recursive
   field, applied to any extra arguments.

Comparison shifts bound indices under inserted binders, tracking
constructor fields and parameters separately. It ignores display names
and implicitness. Some recursor signatures omit parameter wrappers.
The source may be reduced when a preceding transparent definition is
exactly a sequence of lambdas returning one of their arguments. This is
verified from the definition body. The checker cannot discard arbitrary
extra arguments supplied in a rule annotation.

One additional nested schema handles a parameterless type in Type 0
whose recursive fields include a list or a one-field wrapper of a list.
The earlier type families and constructors must themselves pass
structural checking with the exact polymorphic list and wrapper layouts.
The algorithm reconstructs three motives, the shared methods and all
recursive calls, including calls between the outer and container
recursors. Roles are inferred from the major domains. This covers the
serialized syntax datatype in both archives without recognizing it by
name or trusting its reduction rules.

The ordinary schema supports up to 64 parameters, indices, constructors,
fields per constructor and binders on a recursive field. The nested
schema allows 61 outer constructors and three container methods.
Conversion by this structural pass is limited to depth 384, four
arguments per reducible parameter wrapper and four million counted
visits per block. Unsupported forms and resource exhaustion fail closed.

## Additional obligations

Return value 0 means structural success. Codes 1 through 8 indicate
unsupported shape, metadata, signature, constructor linkage, positivity
or target, method, reduction rule or recursion flags, respectively.
Codes from 10 identify nested-family failures. Code 9 is an open
conversion obligation. It is available only after all other structural
checks succeed for a family eliminating into Prop whose recursor has
no additional universe parameter. The family kind must be definitionally
equal to the parameter telescope followed by the motive's index
telescope ending in Prop. This is needed by `CompClosure`, whose residual
kind is a transparent application. The standalone driver refuses this
code. The integrated checker compares the open domains in order under
the same fresh local variables and checks the final sort.

Independently of this conversion, the term checker must establish that
all signatures are well typed, field universes are admissible and
elimination from propositions into data is justified. For a singleton
proposition it checks that every field outside Prop can be recovered
directly from an index. The final statement and closure checks are
necessary to identify the mathematical proposition being verified.
