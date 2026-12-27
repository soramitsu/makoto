# Saniwa tail-call goals

Run `formal/native/saniwa/tail_goals.sh IMAGE CORE` to emit the four JSON
records consumed by Saniwa. The launcher copies the linked image and uses
jq with exact integer literals to sort the Core keys. The image checker
binds Core indices to retained function pointers and file ranges. The
resulting table has rows `[function_id, address, file_offset, byte_length]`.

The Makoto generator evaluates the forwarded Core arguments and resolves
the callee's address through that table. It independently decodes the
linked wrapper's MOVZ, LDR or CMP/CSINC sequence and final branch. The
proposition relates the target PC, registers, stack pointer and memory.
Saniwa still has to prove and replay each proposition.

The four wrappers have at most eight register arguments. The generator
accepts up to 64 MiB per file, 16-bit function IDs and at most 256 wrapper
statements and local slots. `test.sh` uses the linked wrapper words and a
reduced Core fixture to check exact statements, a changed layout and
eleven rejection cases. The [counterexample generator](../saniwa/counterexamples/README.md) applies
changes to the actual linked image and Core and checks the seven
counterexamples with Lean.
