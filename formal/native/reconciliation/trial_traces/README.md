# States of the float and vector trials

`trial_traces` prepares the trials of `integrated_float_trials.sh` and compares
the states that two linked Arm models print with the predicted ones. The
predictions come from `float_trials` and `simd_trials`.

| Mode | Purpose |
| --- | --- |
| `driver PLAN MODEL ABI TEMPLATE` | Write the observer. The model must declare every register and layout in `plan.json`. |
| `find PROGRAMS NAME` | Print the position of the first program with this name. |
| `request PROGRAMS CURSOR COUNT` | Write the input of `float_trials predict` for the next programs. |
| `scalar PROGRAMS CURSOR COUNT REPLY [DIR]` | Take the predicted states of these programs apart. |
| `vector PROFILE PAGE plain\|lanes [DIR]` | Do the same for one page of `simd_trials`. |
| `difference INPUT WANT GOT` | Name the first state and up to four slots that differ. |
| `failure TEXT STATUS LIMIT ERRORS` | Describe a failed trial process. |
| `controls PLAN INPUT WANT` | Change one slot of the last state at a time and require each change to be found. |
| `receipt PLAN FORMS RECORDS` | Check the totals of the scalar trials and write their index. |

`scalar` and `vector` print the next position and the number of programs on the
first line. The position is 0 after the last program. With `DIR` they also write
the input and the expected states of each trial there, so that the host can run
several trials at a time.

One state has 111 words of 64 bits. `plan.json` has the report and link digests,
the observed declarations, the expected totals and the claims that Lean must
reject.

Run the test with a built reader, or without an argument to build one.

```sh
sh formal/native/reconciliation/trial_traces/test.sh [BINARY]
```

The fixtures have three programs of the Python host with their predicted states.
Expected records, totals and messages come from its functions.
