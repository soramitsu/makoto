# toml_v1: TOML 1.0 as the Rust crate `toml` 0.8.23 reads it: working notes

Status 2026-12-23, 19:37: DONE for the waiting tools. Nine modules prove (3418
obligations), 183 of 183 examples agree natively, the harness agrees on 11310
documents with both crates' texts, and the real crates agree with the harness's
references. Nothing is running. What is not proved or not compared stands under
"Not verified"; the choices for the owner under "For the owner".

## What this is

A reader for whole TOML 1.0 documents, with the refusals, positions and
message texts of toml 0.8.23, typed access in the terms of `toml::Value`, and
a second set of rules that says what toml 1.1.8 makes of the same bytes, with
that version's error text.

It was written from the crate sources in the local cargo registry. No cargo
was run, but the REAL crates were: two binaries that were already on this Mac
contain them. `kamotsu` parses `Kamotsu.workspace.toml` with toml 0.8.23 /
toml_edit 0.22.27 / winnow 0.7.15 and prints the crate's `Display`; the
existing `niue-fi-core/backend/target/debug/iroha_admin` (2026-12-11) loads
its file with toml 1.1.8 / toml_parser 1.1.5 and prints Iroha's whole error
chain. Two Python transcriptions of the crates were compared with both
programs. `conformance/compare.sh` compares this library with archived answers
of the transcriptions, on far more documents.

## Versions to match (from the lock files, read 2026-12-23)

- First parse (Niue): niue-payments HEAD, `niue-core/Cargo.lock` and
  `niue-fi-core/backend/Cargo.lock`: toml 0.8.23, toml_edit 0.22.27,
  toml_datetime 0.6.11, toml_write 0.1.2, winnow 0.7.15 (no `unbounded`, no
  `preserve_order`).
- Second parse (Iroha): revision `8ad73c5c`, the one `rust-sibling-pins.env`
  pins. Its Cargo.lock: toml 1.1.8+spec-1.1.0, toml_parser 1.1.5,
  toml_datetime 1.1.2, winnow 1.0.4. `crates/iroha_config_base/src/toml.rs`
  there: `MAX_TOML_SOURCE_BYTES` is 1024 * 1024, the file is read again, then
  `raw_string.parse::<Table>()`. (The first brief had read them at db4e1e46;
  confirmed at 8ad73c5c: same versions, same limit.)
- `niue-core/src/client_config.rs` and
  `niue-core/src/bin/publish_space_directory_manifest.rs` did not change
  between d3111b8 and HEAD.
- Not matched, though in the registry too: toml_parser 1.1.7 (its dotted-key
  depth guard differs), toml_edit 0.25.x.

## Why not the catalog library `toml`

`libraries/toml` (its own repository, 5729b2e, module `toml_reader`) reads a
subset of TOML 1.1, not 1.0: it accepts line breaks and a trailing comma in
inline tables and the escapes `\e` and `\xHH`, which 0.8.23 refuses, and it
refuses floats, date-times, multi-line strings and empty or dotted quoted
keys, which 0.8.23 accepts. It gives none of the crate's error texts. It is a
0.1 library on top of `norito`: it does not check as a root under the frozen
0.2 compiler (U0009 in norito) and leaves 84 obligations open when a 0.2
package links it.

## Design

- `tomlv1_scan`: tokens. A scanner returns the offset after the token, or 0
  with the refusal in a `Report` (position, context, cause, and `soft` for
  winnow's backtracking errors). `rules`: `RULES_08` or `RULES_11`.
- `tomlv1_text`: the characters of a token, one at a time: comparing keys
  decoded, decoding strings, quoting a key the way toml_write does.
- `tomlv1_tree`: the node table. `&mut [Node]`, node 0 the root, children
  linked by `first`/`next`, keys and values as spans of the input. Every index
  read from the table is checked; every walk is bounded by its length.
- `tomlv1_doc`: `parse` / `parse_vec`. One recursive function (`value_at`,
  measured by the levels still allowed), everything else loops. Tables are
  updated in place; toml_edit removes and reinserts them, with the same result.
- `tomlv1_error`: `display` / `display_vec`, the `Display` of
  `toml::de::Error`.
- `tomlv1_fault`: the first thing 1.1.8 reports about structure, keys and
  scalars: one loop over the tokens, brackets on an array of 81 bytes.
- `tomlv1_error11`: `fault_of` / `display` / `display_vec`, the text of 1.1.8.
- `tomlv1_read`: typed access. `tomlv1_residual`: the residual predicate.

What the contracts say:
- No read outside the input, termination, no overflow: for every input.
- An accepted document holds only bytes TOML allows (`text_run` over all of
  it): tab, LF, CR, and everything from U+0020 on but U+007F. So a document
  with any other control character is refused, wherever it stands.
- Exact token classes: `ws_end`, `comment_end`, `bare_end` stop at the first
  byte that cannot go on (both directions); the body of a `'` string is
  exactly the bytes up to the next `'`; strings end in the quote they start
  with; accepted tokens lie inside the input.
- Decimal integers: `magnitude` and `token_integer` give exactly the number
  written (`decimal_value`), or refuse.
- Comparing two bare keys is equality of their bytes; `decode` never writes
  more bytes than the token has.
- Bounds: at most 79 (80) levels open; `nodes_needed(data)` is at most
  `data.len() + 1`; `parse` uses at most the nodes given.
What they do not say: that acceptance is exactly the TOML grammar, that the
table rules are the crate's, or that a message is the crate's. The examples
state single cases and the harness tests those three.

## 0.8.23 in short (what a reader of the code needs)

- winnow reports the position where the stream stands when the error reaches
  the top: a literal or character class does not move, `try_map` and `verify`
  go back to their start, `alt` keeps its last branch's error, and `repeat`,
  `separated` and `opt` go back and carry on after a backtracking error.
- So a value that no parser recognises inside an array is reported as
  `invalid array`, expected `]`, at the value; the same after `=` is
  `invalid string`, expected quotes.
- An inline table's duplicate keys are found after all its pairs are read; a
  later syntax error inside the pairs wins. The position is after the `{`.
- `duplicate key` names the table for a key line (`in table ...` or `in
  document root`), quotes the key for a header, and names nothing for a dotted
  key that runs into a finished table.
- Columns count characters, but bytes when the character at the position has
  more than one byte. The carets cover that character's bytes.

## The report of 1.1.8 in short

- The crate recovers from errors and shows the first one it REPORTED. It works
  in passes, so that is not the first in the file: (1) the structure of the
  whole document: brackets, commas, `=`, line ends, comments, lone CR, 80
  levels; (2) keys, scalars and table conflicts, in order; (3) numbers out of
  range, tables visited in the byte order of their keys.
- In pass 2 a refused `[[header]]` is reported when its table ends, before the
  next header's key; an inline pair is stored before the next one is read.
- A dotted key of more than 80 segments gives `recursion limit` alone, without
  the lines that show the position.
- `0x` and `1_a` pass 2 and fail in 3 (`integer number overflowed`).
- `parse(.., RULES_11, ..)` decides acceptance and stops at the first fault in
  the file. `fault_of` then runs `first_fault` (1, and the scalars of 2),
  `parse(.., RULES_TREE, ..)` (the conflicts of 2) and a search (3).

## Residual set, 0.8.23 against 1.1.8

`tomlv1_residual::residual` decides it by running both rule sets.

0.8.23 refuses, 1.1.8 accepts (`RESIDUAL_ONLY_11`):
- line breaks, comments or a trailing comma in an inline table;
- the escapes `\e` and `\xHH`;
- a time without seconds (`07:32`);
- exactly 80 nested arrays and inline tables (0.8.23 stops at 79);
- a key of exactly 80 dotted segments (0.8.23 stops at 79);
- `[a.b.c]`, `[a]`, then `b.d = 2`: a dotted key into a table that a header made.

0.8.23 accepts, 1.1.8 refuses (`RESIDUAL_ONLY_08`):
- a negative float that overflows (`-1e400`: 0.8.23 reads minus infinity);
- `[a.b.c]`, `[a]`, `b.x.y = 1`, `[a.b]`: 1.1.8 marks `b` as dotted.

Both accept, another value (`RESIDUAL_VALUE`):
- CR LF inside a multi-line string: 0.8.23 reads LF, 1.1.8 keeps CR LF.
- (`07:32:00.0` prints with `.0` in 1.1.8 only; it is the same time, and no
  tool reads a time, so it does not count.)

It is not empty for the files the tools load: the keys they read are strings,
but any other line of the file can put it in the set. A consumer that
reproduces the double parse has to ask.

## Deviation, on purpose: serde's marker key

A table whose first key is `$__toml_private_datetime` is read by both crates
as a date-time (or refused with a serde text). This reader refuses any
document that uses that key anywhere, with `STATUS_PRIVATE`. The consumer has
no crate text to print for it.

## For consumers

`data` is the file's bytes. Rust reads it with `read_to_string` first, so
bytes that are not UTF-8 are an I/O error there; `parse` reports `STATUS_UTF8`.

```
let mut nodes: Vec<Node> = vec_new();
let r: Report = tomlv1_doc::parse_vec(&data, tomlv1_scan::RULES_08, &mut nodes);
```

| Rust | here |
| --- | --- |
| `raw.parse::<toml::Value>()` (`client_config.rs:12`, `publish_space_directory_manifest.rs:67`) | `parse_vec(.., RULES_08, ..)`, `r.status == STATUS_OK` |
| `{err}` in `invalid client.toml: {err}` / `failed to parse client config {:?}: {err}` | `tomlv1_error::display_vec(&data, r, &mut text)` for `STATUS_REFUSED`; the text ends with a line feed, as the crate's does |
| `raw.get("account").and_then(\|a\| a.get("domain")).and_then(\|v\| v.as_str())` (`client_config.rs:24`) | `n = tomlv1_read::find(&data, &nodes, b"account.domain")`, then `string_vec(&data, &nodes, n, RULES_08, &mut out)` |
| `account.public_key` as a string (`localnet_seed.rs:203-213`) | the same with `b"account.public_key"` |
| `chain`, `network_id`, `network_id_file`, `torii_api_url`, `torii_url`, `private_key`, `public_key` (`publish_space_directory_manifest.rs:45-97`) | `find` with that name; a wrong type counts as absent, as `as_str()` does |
| Iroha's `raw_string.parse::<Table>()` (`iroha_config_base/src/toml.rs`, near 233) | `r = parse_vec(.., RULES_11, .., &mut nodes)`: `STATUS_OK` or not. Read strings with `RULES_11` too: CR LF differs |
| that parse's error, which the tools print (`ConfigLoadError`'s Display at 8ad73c5c joins the whole chain; seen by running the existing `iroha_admin`) | for `STATUS_REFUSED`: `tomlv1_error11::display_vec(&data, &mut nodes, &mut text)`; `nodes` is the vector that `parse_vec` filled, now scratch space. The text ends with a line feed |
| the 1 MiB limit and the file checks around it | the consumer's |

`is_string_array`, `first`, `next`, `integer`, `boolean`, `is_table` and
`key_vec` cover the rest. Other statuses: `STATUS_ROOM` (memory),
`STATUS_PRIVATE` (above), `STATUS_NODES` (never seen).

serde's typed texts (`invalid type: integer 1, expected a string`) are not
here: no waiting tool deserialises a struct with 0.8.23; both use
`toml::Value`. A float's value is not converted: the node's span is its text.

## Limits

- Looking a key up walks its siblings, so a table of n keys costs n^2 / 2
  comparisons to build. Fine for configuration files; a hostile 1 MiB file of
  short keys would take long. Iroha's limit applies only to the second parse.

## Evidence

Frozen compiler `makoto/target/head-d5d61bd/kamotsu` ($K); this package is $D;
witness store `XDG_CACHE_HOME=$D/target/xdg-cache`; `run.sh` is
`makoto/target/services-build/slot/run.sh`. All on 2026-12-23, on the files as
they are now unless it says otherwise; logs in `target/`.

The library:
- `run.sh $K --package $D check` (check.log): passed, 3418 obligations, 295
  functions, 11 spec functions, 10 lemmas, 183 examples.
- `run.sh $K --package $D test --native` (test.log): interpreter 183 of 183,
  native 183 agree, 0 disagree, 0 not run.
- `run.sh $K --package $D/conformance build` (build.log): passed, 3480
  obligations of library and driver. The sha256 it prints (9e17a711) is not the
  file's (3dc444f8); two builds gave the same pair.
- `BIN=target/toolchain sh libraries/toml_v1/conformance/compare.sh`: 11310
  documents agree (3332 cut, 2212 by hand, 8 of Iroha, 5751 random and 7 that the
  crates never see) in the tree or the whole error text of both versions, the
  residual class and the value at a path. The 7 are 2 with the marker key and 5
  that are not UTF-8. Each residual document has a reason from the list above.
  The lines of 34 transcriptions with one broken rule each are reported.
- With `SANITIZE=1` the script adds AddressSanitizer and
  UndefinedBehaviorSanitizer and leaves out one document, a float of 70 000
  digits. That one takes hours with them, and both crates accept it. The other
  11309 agree in both builds, among them every refusal, and neither sanitizer
  found an error.

The answers in `conformance/cases/` come from `corpus.py`, `crate08_model.py`,
`crate11_model.py` and `compare.py` in `libraries/toml_v1/conformance` at
revision 924fb0a69 (`--random 6000 --seed 4711`). They are transcriptions of
the crate sources and share no code with this library. Python 3.12's `tomllib`
was the second opinion on acceptance. The key values in Iroha's samples are
replaced by zeros. An earlier run also compared 145 files of the Niue
repository. They are not in the archive.

The transcriptions were compared with the real crates by `crates.py` at that
revision. Those runs need the Rust `kamotsu` and the `iroha_admin` of
2026-12-11, so they are a record and not a command to repeat:
- `--only 08 --random 1500` (crates08.log): 6708 documents, 4831 refused, 1877
  accepted; every verdict and whole text agrees.
- `--only 08 --reports` (crates08r.log): 397 documents, 388 texts; all agree.
- `--only values` (values.log): 129 values that serde echoes (2 booleans, 20
  date-times, 29 floats, 15 integers, 53 strings, 10 tables); all agree.
- `--only 11 --random 600` (crates11.log): 4429 documents, 3259 refused, 1170
  accepted; every verdict and whole text agrees.
- `--only 11 --reports` (crates11r.log): 397 documents, 380 texts, one or more
  for every message; all agree.

## Not verified

- No contract says that acceptance is exactly the grammar, that the table rules
  are the crate's, or that a text is the crate's. That rests on the harness.
- The values that the real 1.1.8 reads were not observed, only its verdicts and
  texts. For 0.8.23, serde says only "map" for a table or a date-time.
- The final line feed of a 0.8.23 text: the runs with the real crates compared
  those texts without it, because kamotsu prints its own after them. For 1.1.8 it
  was compared.
- Those runs skipped documents with the word `workspace` for 0.8.23 (kamotsu would
  read them as its own) and with `torii` or `extends` for 1.1.8 (`iroha_admin`
  could open a connection). Those are compared with the transcriptions only.
- No real `client.toml`: the Niue repository tracks none (its hygiene check
  forbids it). The corpus has the shapes that Niue's scripts write and Iroha's 8
  sample files at 8ad73c5c.
- `iroha_admin` is the binary of 2026-12-11, not built from 8ad73c5c; it holds
  the same toml crates. Iroha's words around the text were seen there and read
  at 8ad73c5c, and are the consumer's to write.

## For the owner

- A document that uses serde's marker key is refused (`STATUS_PRIVATE`), where
  the crates read a date-time or fail with a serde text.
- Keys are looked up by walking siblings: quadratic in one table's keys. The
  first parse has no size limit in Rust either.
- A float's value is not converted; no waiting tool reads one.

## Where Python's `tomllib` differs from 0.8.23

tomllib is only a second opinion on acceptance. Each document where it differs
is archived with its reason, and `compare.sh` counts them.
- The crate accepts, tomllib refuses: a byte order mark at the start; second
  60; year 0; a dotted key through a table that only a deeper header made
  (`[a.b.c]`, `[a]`, `b.x.y = 1`; `[[a.b]]`, `[a]`, `b.c.d = 1`).
- The crate refuses, tomllib accepts: integers outside `i64`; positive floats
  that overflow; more than 79 levels or key segments; a dotted key that adds to
  a table a header made (`[a.b.c]`, `[a]`, `b.d = 2`).

## Toolchain note

An example with a `u128` literal above 2^64 passed `check` and the interpreter
and failed in `test --native` (one of 48 in `tomlv1_scan`); the example now uses
18446744073709551615. Numbers of 128 bits are kept as decimal digits instead.
