# Concrete execution replay

Run the self-contained checks with a Kamotsu built from this checkout.

```sh
sh formal/native/reconciliation/concrete_events/test.sh
```

Pass an executable as the first argument to reuse a build. For a complete
[packet replay](../concrete.md#reproduction), set `CONCRETE_EVENTS` to its
absolute path or let [the launcher](../concrete_replay.sh) build a private
copy. The [host](../concrete_replay.py) still runs the external observers.

* [Selection](src/selection.mkt) derives the 2,090 targets from the joint
  inventory and checks the positional and call-site counts.
* [Suite generation](src/suite.mkt) compares the direct and traced
  endpoints in both banks. [The controls](src/controls.mkt) change one
  observation at a time, including arbitrary-width bit vectors.
* [Answer checking](src/answers.mkt) matches the 4,180 trials, 2,097
  changes and six independent controls. The initial-mode histogram keeps
  numeric key order inside the sorted report.
* [The driver](src/main.mkt) reconstructs the transcript, inventory and
  file digests. It checks the separate typed-call report and RAM proof
  summary. Only the independent proof reader can verify the RAM proof.

The standalone fixture uses modeled observations and pins the resulting
bytes. During the port, separate disposable builds with fixture identities
matched the original twelve primary files and two typed-call files in
fresh and archive modes. Both drivers rejected 40 malformed requests or
archives. A separate comparison at the RAM proof boundary rejected 17
altered inputs. The production identities reject these fixtures. The
historical run still requires the original packet, C object, runtime and
Sail environment.
