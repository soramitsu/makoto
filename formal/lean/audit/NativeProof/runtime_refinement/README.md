# The driver with the audited checker

[cases.sh](cases.sh) runs `np_audited` with the audited program on the five
`contradiction` calls of [kernel_cases](../kernel_cases/README.md). The
expected verdicts and step counts are the replies of the Rust interpreter of
revision 48cecfbf that are stored there. Each call runs with the usual
limits, with exactly its number of steps, with one step less and with one
frame. The last one has a product that needs two nested functions, so it
also runs with two and with three frames. Only three are enough. A call that
ends at a limit gives no verdict.

[changes.tsv](changes.tsv) has seven changes of the driver, one to a line
with the text before and after. Each must give other answers. An interpreter
with changed step and depth tests must differ in the five exact step counts
and in the call with two frames. A program with another digest is refused.

[The reader](../host_call/README.md) compares the source of the driver.
