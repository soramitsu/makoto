# Single steps of the grouped code

`grouped_steps` checks predicted effects against one Unicorn step at a
time. It reads the program, the states and the effects in the format of
[instruction_trials](../instruction_trials/README.md#protocol), with
sixteen states for every word.

`requests` writes the input of [step.c](step.c), the host adapter for the
Unicorn C library. The adapter executes one instruction from each state
and returns the registers, the data accesses and the data page. It makes
no assertion. `verdict` compares every access byte in order, the page and
all registers, requires both edges of each conditional branch and counts
the words of each region.

```sh
sh formal/native/reconciliation/grouped_steps/test.sh
```

Give the test a built program and the installed Unicorn folder to take
the recorded steps again. [vector_isa.sh](../vector_isa.sh) runs all
31,184 steps of one link.
