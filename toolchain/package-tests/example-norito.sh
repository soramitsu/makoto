# examples/norito, which decodes a frame that libraries/norito encoded, and
# the tests of that library in the interpreter.
. "$here/lib.sh"
[ -n "${LONG:-}" ] || skip 'because it proves the goals of the library twice; LONG=1 runs it'
mkdir -p examples libraries
copy "$root/examples/norito" examples/norito
for library in norito sha2 simdutf8; do copy "$root/libraries/$library" "libraries/$library"; done
run --package examples/norito run
json --package libraries/norito test
must test "$status" -eq 0
for name in frame::rejects_malformed_frames payload::prefix_canonicality collections::map_entry_boundaries; do
    must grep -q "\"kind\":\"test\".*\"name\":\"$name\".*\"passed\":true" "$log/$step.out"
    note "$name passed"
done
if grep '"kind":"test".*"passed":false' "$log/$step.out" >&2; then exit 1; fi
brief
