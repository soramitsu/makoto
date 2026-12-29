# Retail trace controls

Each line in `suffixes.hex` contains the one-byte kinds at the end of a
batch in the independent million-row seed stream. The first 15 batches
end with 255 scalar rows each. The last has 79. The grouped part uses the
same PC sequence for all kinds. These 3,904 choices determine which of
the two scalar paths was reached.

The portable test expands the choices with the control words from
[the schedule fixture](../../retail_schedule/fixtures/README.md). The
reference report digest covers all 33 recordings, five code pages,
twelve instruction ranges and the generated Lean source. The original
Python report was serialized as sorted compact JSON without a final
newline. The source digest covers the complete file including its last
newline. Only `fixture-report` accepts the control image. The production
`report` command requires the measured image or its pinned rebuild.
