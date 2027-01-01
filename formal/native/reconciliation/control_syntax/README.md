# Generated C procedures as control rows

[The terminal driver](../terminal_boot.sh) uses this reader for the
barrier, flag and condition checks. The parser is the control-flow
grammar of `std::sail_syntax`, which the wrapper readers use as well.

```sh
sh formal/native/reconciliation/control_syntax/test.sh
```

* `flat TEXTS.json` reads a list of complete C procedures. Each answer is
  the result type, the name, the typed parameters, the statements with
  resolved jump targets, all words and the word after the body.
* `nested TEXTS.json` keeps the statements in their blocks and leaves out
  the words.
* `getter NAME REGISTER FILE` follows the actual return edges of a
  procedure without exceptions. It accepts only a function of one unit
  argument that returns the whole register.
* `zeros FILE` accepts only the complete helper that clears a bit vector
  of a given width.

A refusal prints its reason on stderr and exits 1. `cases.json` contains
small procedures written for this test. Their rows and refusals were
recorded with the previous reader. That reader stopped with an internal
error at a procedure that ends too early, which this one refuses.
