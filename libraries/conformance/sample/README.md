# Sanitizer runs on a sample

A harness reads records and prints one line for each. With AddressSanitizer
and UndefinedBehaviorSanitizer it can take hours for all of them. The
[script](sanitize.sh) runs such a build on some of the records and compares
its lines with the right ones. The `compare.sh`
of a library calls it, for example that of [uuid](../../uuid/NOTES.md):

```sh
SANITIZE=1 SAMPLE=10 sh libraries/uuid/conformance/compare.sh
```

The [sampler](src/main.mkt) takes every Nth record of each kind, starting with
the first, the last and the longest ones of each kind, and every record whose
line contains a given word, such as a refusal. A kind whose records all have
one length has no longest ones. The sampler stops with status 1 if a record is
cut or the number of lines is not the number of records.

To run the script alone:

```sh
sh libraries/conformance/sample/sanitize.sh HARNESS HEAD REFUSAL STEP RECORDS LINES
```

`HARNESS` is the package, `REFUSAL` the word or an empty argument, and `STEP`
the N. `HEAD` is the number of bytes before the text of a record: 1 for its
length, 2 for its kind and length, 3 for its kind and a big-endian length of
two bytes. `BIN` selects the Makoto tools, by default `target/toolchain`.
