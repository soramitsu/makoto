# Direct C object layouts and replay trees

The [type declarations](types.tsv) describe the pinned Darwin table
fixture. A scalar row (`p`) declares its byte width. Record (`r`) and
union (`u`) rows list member names and types in declaration order.
An alias (`a`) names an earlier declaration, including Clang's two
spellings for each anonymous union or variant. The [name reader](src/names.mkt)
removes the working directory from those spellings and strips complete
`const` and `restrict` qualifiers.

The [layout reader](src/main.mkt) computes the offsets of 97 members
across 67 types and resolves 37 aliases. It rounds field positions and
final widths with checked alignment arithmetic. Array sizes must fit
in 64 bits. The generated C checks cover size, alignment, member offset
and member type. They produce 300 assertions in the plain fixture,
314 with output observation and 328 with submission readback.

The same reader selects the definitions for the interpreter from
Clang's original declarations. The memory-site check supplies reachable
function names. The selector excludes the separately modeled stdio
internals, checks the [six constants](constants.json) and their declaration
IDs, validates member access and object types, and returns source indices.
The driver retains the original declarations, including the original
IDs. The plain tree contains 52 functions and 18 referenced globals.
The observed tree contains 83 functions and 24 referenced globals.

The layout and tree limits apply to this fixture. The reader permits
64 levels of type resolution, 2,048 top-level declarations, 128 selected
functions and 256 nested expressions. A missing binding or exhausted
bound fails the check.

From `formal/lean` with a Kamotsu built from this checkout, run

```sh
a=audit/NativeProof
bash "$a/object_layout/test.sh"
python3 -B "$a/local_c_preservation.py" --history history
python3 -B "$a/local_c_preservation.py" --history history --sanitize --reverse --reuse
```

The first command checks a small declaration fixture and the exact
assertion bytes. The [paired executions](../simulated_streams/README.md)
use the [exported table history](../payload_trace/README.md) and run
Clang against the actual includes before evaluating either tree.
