# The validator of examples/scalar-text on inputs around its blocks of 16 and
# 64 bytes. Its lines stay as they are. Only the entry gets another name,
# so that the fixture can print what the validator says.
. "$here/lib.sh"
copy "$root/examples/scalar-text" text
chmod -R u+w text
cd text
rm Kamotsu.lock
cp src/main.mkt ../shipped
once src/main.mkt '
fn main() -> u8 {' '
fn sample_main() -> u8 {'
{ echo; cat "$fixtures/scalar-text-boundaries.mkt"; } >> src/main.mkt
json test --coverage
grep -o 'proof replay accepted all [0-9]* obligations ([^)]*)' "$log/$step.out" | record 'the replay'
brief
# The rows of the validator, from its first line to the one before the entry.
# Each has a hit, and no return is without a row.
awk '
    FILENAME != "-" { if (/^fn accepts\(/) from = FNR; if (/^fn main\(\) -> u8 \{/) to = FNR - 1; text[FNR] = $0; next }
    /^SF:/ { here = $0 == "SF:src/main.mkt"; seen += here; next }
    here && /^DA:/ { split(substr($0, 4), row, ","); if (row[1] >= from && row[1] <= to) { hits[row[1]] = row[2]; rows++ } }
    END {
        print "rows of the validator: " rows + 0 ", files: " seen + 0
        for (i = from; i <= to; i++) {
            line = text[i]
            gsub(/^ +| +$/, "", line)
            if (i in hits && hits[i] + 0 == 0) print "MISMATCH: line " i " is not tested"
            if (line == "return false;" || line == "true") {
                returns++
                if (!(i in hits)) print "MISMATCH: no row for the return in line " i
            }
        }
        print "returns with a row: " returns + 0
    }' ../shipped - < target/coverage/lcov.info | record 'the coverage of the validator'
json run
brief_err
