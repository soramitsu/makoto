# Proof archives

An archive is a directory with `report.json` and the files whose SHA-256
digests the report lists. This package reads, checks, seals and publishes
such directories. [`proof_host.sh`](../proof_host.sh) adds the Lean replay
and the search for prebuilt readers. The [operand driver](../operand_proofs.sh)
shows the complete sequence.

Run `sh formal/native/reconciliation/proof_archive/test.sh` with `KAMOTSU`
pointing to a compiler built from this checkout, or pass a built executable.
The expected reports come from the serializers of the original host.

* `read FILE LIMIT [SHA256]` prints a regular file. `digest FILE` prints its
  digest. Links and files over the limit are `bad input NAME`.
* `compact FILE` and `pretty FILE` sort the members and escape to ASCII.
* `get`, `text` and `count FILE [POINTER]` select a value, a decoded string
  or a length. `lines FILE` prints an array of strings.
* `array FILE...`, `strings FILE...`, `object NAME FILE...`,
  `named NAME FILE...` and `overlay BASE CHANGES` compose documents.
  `tables FILE POINTER DIRECTORY` stores each member as its own file.
* `pinned DIRECTORY SHA256 DESTINATION` authenticates an archive and copies it.
* `manifest DIRECTORY` lists module digests. `modules DIRECTORY [SUFFIX]`
  maps module names to text. `logs MODULES LOGS DESTINATION` requires one
  recorded log for each module.
* `seal compact|pretty DIRECTORY STATISTICS [NAME FILE]...` writes the report
  and prints its digest. `compact:NAME` and `pretty:NAME` order the decimal
  keys of the statistic NAME as numbers.
* `publish archive|out DESTINATION DIRECTORY SHA256 [partial]` compares an
  issued archive byte for byte, or creates a new one. `partial` allows
  further files in the issued archive.
