# Branch source profiles and symbolic execution

Run the fixture from this checkout with its matching Kamotsu on PATH.

```sh
sh formal/native/reconciliation/branch_routes/test.sh
python3.12 -OB formal/native/reconciliation/branch_helpers.py --portable
```

The fixture supplies synthetic source headers and an eight-procedure
program with two possible hint effects. It checks both reset destinations,
the ordered table of 64 address configurations and 36 refusals. The
portable observer also parses Sail and C snippets with the independent
[shared grammars](../decode_syntax.py). It compares the address choices
and parser results with the separate [table checks](../branch_tables/README.md).

## How to reproduce a source comparison

Set `bin` to the built `branch_routes` executable. In the first two commands,
`old` is the directory containing the earlier pinned Sail inputs. For the
later revision use `new` as the first command's mode and point all three
paths at that revision. Use an uncompressed generated model for `model`.

```sh
"$bin" old "$old/v8_base.sail" "$old/stubs.sail" "$old/fetch.sail" > old-inputs.json
"$bin" extract sail "$old/v8_base.sail" "$old/stubs.sail" "$old/fetch.sail" > sail-parts.json
"$bin" profile sail "$old/v8_base.sail"
"$bin" extract c "$model" > c-parts.json
"$bin" profile c "$model"
```

Only `old` and `new` authenticate complete files. The C model and aligned
candidate are authenticated by the [caller](../branch_helpers.py). Extraction
checks the eight headers, reset continuation and every line mentioning
the branch-type register. The profiling digest covers the three reviewed
recording bodies. These summaries assume recording and sampling are disabled.
The host supplies the parsed procedure rows in signature order. `generated`
checks the 75 C declarations of the archived and aligned models. For
`rebound` the [regenerated reader](../regenerated_projection.py) checks
its own declaration digest before calling the interpreter.

The interpreter preserves low slices and signed or unsigned extensions
of a 64-bit symbolic target. Only the bit selected by the current address
configuration is available for inspection. Each configuration checks
five taken transfers and a fallthrough, including ordered recording,
sampling, announcements and writes. Calls are bounded to eight frames,
with a depth limit of 128 and a budget of 8,192 evaluation steps per run.
These bounds reject oversized or recursive inputs. The projected model
does not establish execution of unrestricted C or Sail programs.

During migration the four [pinned profiles](../branch-helpers.md)
matched the former observer on all extracted definitions and parsed
procedures, disabled recording digests, and canonical projection bytes.
All 14 branch mutations agreed, with nine refusals and five changed
answers. Another 30 malformed inputs and source edits were rejected by
both readers. This exercise did not rerun the linked probes, the full
archived trajectory or the separately generated Sail 0.19 model.
