# Clause and return regression

The ten statements for this package come from the original source under
the 0.2 toolchain. The two facts about a byte pair are separate lemma
postconditions. The selected branch loads the maximum unsigned 16-bit
value, then assigns its shift by eight. The other branch returns early.
Each fact in the surviving branch is guarded by its test. The example
pair checks a permitted zero and a forbidden 256. The false pin changes
only the advertised bound in the specification to 254. The guarded
return actually gives 255.

Model v9 uses coverage v178 and the same checking methods as v176. Like
v8 it requires the narrow slice domain and refuses constant loans. The
two archive digests in each pin agree because no model weakening is
needed. The regression compares all ten ordered goal identities against
the independent release. The altered replay rebinds the source and both
postcondition and example identities before retrying the original
methods. The changed postcondition must stay open.

Run `sh source-clauses-test.sh DERIVE DRIVER` with frozen executables.
