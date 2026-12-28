# Instrument and decode local C samples

With a Kamotsu from this checkout and an
[exported table history](../payload_trace/README.md), run from `formal/lean`.

```sh
bash audit/NativeProof/local_controls.sh --history history
```

The C host prepares the transfer and header observations. Makoto inserts
the [local samples](sites.tsv) into the caller and process. Each row names
the containing function, exact statement, placement, site number, operand
and optional guard. A dash means the sample is unconditional. The two
uses of site 3 occur in different functions.

The installer checks that each selected anchor occurs once. Removing
the hooks must reproduce the original bytes. The controls remove and
duplicate each of 36 statements and the include, then try instrumenting
both sources twice. These 76 altered inputs must fail.

The decoder preserves non-local markers and groups the local records by
call. A sample contains the site, allocator tick, preceding marker count,
address and one or two unsigned 192-bit descriptor values in little-endian
order. The [sample log](samples.txt) and [expected values](expected.json)
exercise both widths, a free between samples and a new row. The controls
also reject 26 changes in field format, byte width, time and row order.

The [branch variants](../branch_variants/README.md) exercise the same
instrumentation on changed C executions.
