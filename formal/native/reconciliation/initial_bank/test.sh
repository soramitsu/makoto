#!/bin/sh
# Exercise declaration selection and the complete direct observation format.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/initial_bank"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
digest() {
    shasum -a 256 "$1" | cut -c1-64
}
cp "$here/fixtures/"* .
cp "$here/modes.json" .
# Expand the artificial schema past the production lower bound. The
# register printer receives its declarations from the trace host.
jq -c 'reduce range(0;1201) as $i (.;
    .globals["zFlag\($i)"]="bool" | .registers["Flag\($i)"]="bool")' schema.json >full
"$bin" driver preamble.c.in types.c.in device.sail.in full modes.json >result
test "$(digest result)" = 6071a603836c605ed0a2ae0e87be10d757988f1beb2026ee47301ccc21ae1605
head -n 1 result | jq -e 'length==1214 and .Count=="bits(6)" and .Unknown==null' >/dev/null
test "$(grep -c 'run_case(.*0,NULL)' result)" = 10
reject driver preamble.c.in types.c.in device.sail.in schema.json modes.json
for edit in '.registers.Count="bits(65)"' '.transaction.SP="bits(0)"' \
        'del(.enums.zInterruptID)' 'del(.structs.zTMState)' '.widths.Counter=0'; do
    jq -c "$edit" full >bad
    reject driver preamble.c.in types.c.in device.sail.in bad modes.json
done
sed 's/__GIC_Pending/__Other/' device.sail.in >bad
reject driver preamble.c.in types.c.in bad full modes.json
sed 's/enum kind_/enum other_/' types.c.in >bad
reject driver preamble.c.in bad device.sail.in full modes.json
jq '.[3]=.[2]' modes.json >bad
reject driver preamble.c.in types.c.in device.sail.in full bad

xxd -r -p commands.hex >commands
"$bin" requests plain.txt commands >requests
test "$(digest requests)" = 10526980b54688922a85ff1f1a7a051deef8308c49f083afafb6a7174410d975
"$bin" suite plain.txt commands >cases
test "$(digest cases)" = f97cb2300b8deb6679e45f3c2c0b71bd6a44e25302a1afaf1fcec2e6ee5cb6a0
for edit in 's/ bank 0 / bank 2 /' 's/ end / done /' 's/Example 3/Example 2/' \
        's/ r32 / r30 /' 's/ r1 / r2 /' 's/ 32 2048:/ 31 2048:/' \
        's/ 16 256:/ 17 256:/' 's/ 256 2048:/ 255 2048:/' 's/status 0/status 1/'; do
    sed "$edit" plain.txt >bad
    reject requests bad commands
done
head -c 559 commands >bad
reject requests plain.txt bad
for edit in 's/4096 0 4096/4096 0 4097/' 's/e101221/e101220/' 's/end -1/end 1/' \
        's/i32 i2 i1/i32 i2 i2/' 's/4096 0 4096/4097 0 4096/' 's/bits b64:0/bits b64:1/'; do
    sed "$edit" plain.txt >bad
    reject suite bad commands
done

# Complete C register census with all four vector storage classes.
jq -c '
    del(.globals.zUnknown,.registers.Unknown)
    | .targets=1
    | .globals.z__emulator_termination_opcode="struct zoptionzIbzK"
    | .globals.z__GIC_Active="struct zoptionzIEInterruptIDz5zK"
    | .globals.z__GIC_Pending="struct zoptionzIEInterruptIDz5zK"
    | .registers.__emulator_termination_opcode="option(bits(32)) = None()"
    | .registers.Counts="vector(3, Counter)"
    | .registers.Words="vector(8, bits(8))"
    | .registers.Numbers="vector(2, int)"
    | .registers.Flags="vector(7, bool)"
    | .globals.zCounts="zCountsVec"
    | .globals.zWords="zWordsVec"
    | .globals.zNumbers="zNumbersVec"
    | .globals.zFlags="zz5vecz8z5boolz9"
    | .structs.zCountsVec="size_t len; struct zCounter *data;"
    | .structs.zWordsVec="size_t len; uint64_t *data;"
    | .structs.zNumbersVec="size_t len; sail_int *data;"
    | reduce range(0;1371) as $i (.;
        .globals["zFlag\($i)"]="bool" | .registers["Flag\($i)"]="bool")
' schema.json >complete
sed '/register /d' device.sail.in >complete.sail
jq -r '.registers|to_entries[]|"register \(.key) : \(.value)"' complete >>complete.sail
echo 'register __isla_vector_gpr: bool = false' >>complete.sail
cat types.c.in >complete.c
cat >>complete.c <<'TYPES'
enum kind_zoptionzIbzK { Kind_zNonezIbzK };
struct zoptionzIbzK {
  enum kind_zoptionzIbzK kind;
};
struct zCountsVec {size_t len; struct zCounter *data;};
struct zWordsVec {size_t len; uint64_t *data;};
struct zNumbersVec {size_t len; sail_int *data;};
TYPES
jq -r '. as $d | .registers | keys[] |
    "// register \(.)\n\($d.globals["z"+.]) z\(.);"' complete >>complete.c
echo 'unit zexecute_case(unit);' >>complete.c
sed '/unit result;/a\
    observe();\
    if(!have_exception \&\& result!=UNIT) _exit(64);
' preamble.c.in >prefix
"$bin" full prefix complete.c complete.sail complete "$here/../closure_run.c" >result
test "$(digest result)" = 648b20a1471c80c70d40b11e42743ccd10bffc4a54d630fb64960a11624d6846
head -1 result | jq -e 'length==1391 and keys_unsorted[-1]=="__emulator_termination_opcode"' >/dev/null
for edit in 's|// register Count$|// register C|' 's/bool zFlag1;/bool zFlag2;/' \
        's/enum kind_zoptionzIbzK {/enum unknown {/'; do
    sed "$edit" complete.c >bad
    reject full prefix bad complete.sail complete "$here/../closure_run.c"
done
sed 's/__isla_vector_gpr/__other/' complete.sail >bad
reject full prefix complete.c bad complete "$here/../closure_run.c"
for edit in '.registers.__emulator_termination_opcode="option(bits(64)) = None()"' \
        '.structs.zNumbersVec="size_t len; int *data;"' '.structs.zWordsVec="size_t count; uint64_t *data;"' \
        '.registers.Words="vector(8, bits(65))"' '.registers.Numbers="vector(2, bool)"' \
        '.registers.Counts="vector(3, Other)"' '.registers.Words="bits(8)"' '.targets=2'; do
    jq -c "$edit" complete >bad
    reject full prefix complete.c complete.sail bad "$here/../closure_run.c"
done
echo 'Checked 1,214 selected and 1,391 full registers, ten modes, one direct case and six controls.'
