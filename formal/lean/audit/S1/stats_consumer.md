# Consuming a checked constructor result

Run from `formal/lean/audit/S1` with the pinned Lean tools and the
[service planner prerequisites](real_goals.md#shared-service-replay-driver).
Use a fresh output directory. Supply the proof tree from `data_package.sh`.
The optional `--constructor-run` names the complete
`service.sh stats_constructor` run over Windows releases and the pinned archive.

```sh
sh service.sh stats_consumer --work "$work/consumer" \
  --checked "$work/package" --constructor-run "$work/constructors"
```

A consumer row checks the callee, the call and binding sites, the read
operation and site, and all three constructor labels. A nullary caller
receives the refined value in slot 0 and moves it to slot 1. It can load
either field into slot 2 or move the whole value there with an outward
coercion. The ordinary block generator resumes with the exact numeric or
struct value. Its contract and continuation obligations still require
proofs. Moved and refined slots are unavailable to the symbolic suffix.

`Consumer.correct` proves uniqueness of the decoded program, the exact
constructor guarantee, existence of an interpretation and package
correctness for every interpretation satisfying its equations. The fixture
checks a five-function package, evaluates three callers returning 23, 6
and the complete pair, and rejects 17 changes to proofs, tags or Core.
The clean replay checked 17 modules and audited 1,132 theorem declarations
in 16 proof modules.

The optional comparison checks Core digests against the saved inventory.
Among 74 Windows bodies and 213 archive bodies, only
`echo::records_keep_sent_below_received` matched the constructor call and
binding. Its next statement passes the binding by mutable reference to
`echo::record`. Nine statements remain and this rule accepts no complete
released consumer. Five changed Echo inputs failed. This audit leaves
ordinary `Goal.walk` coverage and the production verifier unchanged.
