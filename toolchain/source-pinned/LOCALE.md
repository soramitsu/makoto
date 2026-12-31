# Locale record updates for language 0.2

The standalone kit uses the independent locale implementation in
`toolchain/maintainer/locale/src`. The `locale` directory here carries
the same implementation with the kit's 0.2 manifest. This qualification
covers the local port. The missing external Niue source remains separate.

`makoto-source-model/5 archive-coverage-v170` adds checked public constants
and file-private record types to model rendering. It retains the three
source and statement digests, exact counts and proof methods of model v4.
Method 211 uses selection number 311 so that earlier supplemental
method 211 keeps its original meaning.

The rule handles a record with four groups of three fields. Each group
contains a Boolean flag and two integers. It checks the declared fields,
the predicate signature, the selector and the conditional assignments
that compute the predicate arguments. The predicate body stays abstract.
The checker follows both short-circuit paths and requires the reached
assignment to each field. The final branch joins the two possible record
values using their original guards. The checker derives each postcondition
from these facts and compares its complete proposition. For a closed
example it checks the same initial and final record, a selector outside
zero through three and the complete conjunction of twelve projections.
A missing required premise, unsupported path or layout, more than 68 hypotheses
or more than 65,536 statement bytes leaves this method unavailable.

The negative pin changes the no-op example from an unrecognized selector
to the wildcard. An empty state must accept the supplied positive weight.
A separate regression changes the implementation to store zero.

~~~sh
PATH=/usr/bin:/bin sh toolchain/source-model-v5-test.sh "$BIN/makoto-derive" "$BIN/makoto-package" full
~~~
