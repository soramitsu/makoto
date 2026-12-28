# Store read audit

The [Makoto checker](src/main.mkt) generates the expected traces for
success and each of the 28 allocation failures. It separately checks
the simulator's reached calls, returns and guards. It reads instruction
words directly from the text section to specialize the
[Lean decoder](../ReadSites.lean.inc). The [host](../verify.py) retains
strict JSON parsing, release verification and the independent simulator.
Use the matching historical verifier for the release. Build the audit
tool with the current Kamotsu and makotoc.

```sh
leanbin=$(cd formal/lean && dirname "$(elan which lean)")
sh formal/native/kvstore/read_audit/test.sh "$leanbin"
```

The [observations](observations.json) group the 29 reference runs by the
nine distinct event traces. The synthetic text section includes the
backwards guard and a negative drop offset. With the Lean binary
directory supplied, the test runs the axiom check and leanchecker on the
generated module. It does not execute the fixture as machine code.
