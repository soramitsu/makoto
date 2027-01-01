# The driver with the audited checker

[cases.sh](cases.sh) runs `np_audited` with the audited program on the five
`contradiction` calls of [kernel_cases](../kernel_cases/README.md). The
expected verdicts and step counts are the replies of the Rust interpreter of
revision 48cecfbf that are stored there. Each call runs with the usual
limits, with exactly its number of steps and with one step less, and the
first also with one frame. A call that ends at a limit gives no verdict.

[changes.tsv](changes.tsv) has seven changes of the driver, one to a line
with the text before and after. Each must give other answers. An interpreter
with changed step and depth tests must differ in the five exact step counts
and in the one frame. A program with another digest is refused.

[The reader](../host_call/README.md) compares the source of the driver.
