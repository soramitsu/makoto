#!/bin/sh
# Synthetic programs keep the reader tests independent of the Arm archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/sail_arguments
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >output 2>errors || rc=$?
    test "$rc" = 1 && test ! -s output || exit 1
}
# The masks already come from sail_masks. Exercise every group and make
# the argument order deliberately different from the declaration order.
jq -cn '[range(1;1037) as $i |
    [4294901760,0,$i,[["a","0","8"],["b","8","8"]],["opz\($i)"]]]' >masks
jq -r '.[] | .[2] as $i |
    (if $i == 1 then "Reserved" elif $i <= 24 then "DataProcImm"
     elif $i <= 93 then "BranchExcSys" elif $i <= 388 then "LoadStore"
     elif $i <= 461 then "DataProcReg" else "DataProcFPSIMD" end) as $group |
    "function clause __DecodeA64_\($group) if SEE < \($i)) = {\n    SEE = \($i);\n" +
    "    let a = Slice(__opcode, 0, 8);\n    let b = Slice(__opcode, 8, 8);\n" +
    (if $i >= 2 and $i <= 38 then
        "    if [__opcode[1]] != 0b0 then {\n        throw(Error_ConstrainedUnpredictable())\n" +
        "    } else {\n        decode_opz\($i)(b, a)\n    }"
     else "    decode_opz\($i)(b, a)" end) + "\n}"' masks >source
"$bin" source source masks >table
jq -e '.[0].Reserved == [[1,4294901760,0,[[8,8],[0,8]]]] and
    .[1].zdecode_opzz1 == ["Reserved",1] and .[2] == [range(2;39)]' table >/dev/null
for edit in 's/opz1(b, a)/opz1(b, b)/' 's/SEE = 1;/SEE = 2;/' \
        's/decode_opz2(/let a = b; decode_opz2(/' 's/!= 0b0/!= 0b2/'; do
    sed "$edit" source >changed
    reject source changed masks
done
cat >unit.c <<'END'
unit z__DecodeA64_Reserved(sail_int zgsz1, uint64_t zgsz2)
{
  __label__ case_1, case_2, finish_match_1, end_function_1, end_block_exception_1;
  unit zcbz1;
  struct ztuple_z8z5izCz0z5bv32z9 zmergez3var;
  CREATE(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var);
  COPY(sail_int)(&((&zmergez3var)->ztup0), zgsz1);
  zmergez3var.ztup1 = zgsz2;
  /* Case with num_cases: 2 */
  {
    RECREATE(sail_int)(&zghz1);
    COPY(sail_int)(&zghz1, zmergez3var.ztup0);
    uint64_t zword;
    zword = zmergez3var.ztup1;
    uint64_t zgaz1;
    zgaz1 = (safe_rshift(UINT64_MAX, 64 - 16) & (zword >> INT64_C(16)));
    bool zgaz2;
    zgaz2 = (zgaz1 == UINT64_C(0x0000));
    bool zgsz3;
    if (zgaz2) {
      {
        RECREATE(sail_int)(&zghz2);
        CONVERT_OF(sail_int, mach_int)(&zghz2, INT64_C(1));
        zgsz3 = lt(zSEE, zghz2);
      }
    } else {  zgsz3 = false;  }
    bool zgsz4;
    zgsz4 = zgsz3;
    if (!(zgsz4)) {
      goto case_1;
    }
    {
      CONVERT_OF(sail_int, mach_int)(&zSEE, INT64_C(1));
      unit zgsz5;
      zgsz5 = UNIT;
    }
    uint64_t za;
    za = (safe_rshift(UINT64_MAX, 64 - 8) & (zword >> INT64_C(0)));
    uint64_t zb;
    zb = (safe_rshift(UINT64_MAX, 64 - 8) & (zword >> INT64_C(8)));
    zcbz1 = zdecode_opzz1(zb, za);
    goto finish_match_1;
  }
case_1: ;
  {
    struct zexception zgaz3;
    CREATE(zexception)(&zgaz3);
    zError_Undefined(&zgaz3, UNIT);
    COPY(zexception)(current_exception, zgaz3);
    have_exception = true;
    COPY(sail_string)(throw_location, "src/decode_end.sail:1.0-1.1");
    KILL(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var);
    KILL(zexception)(&zgaz3);
    goto end_block_exception_1;
    /* unreachable after throw */
    KILL(zexception)(&zgaz3);
    goto finish_match_1;
  }
case_2: ;
  sail_match_failure("__DecodeA64_Reserved");
finish_match_1: ;
  KILL(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var);
end_function_1: ; return zcbz1;
end_block_exception_1: ; return UNIT;
}
END
# Stamp the six layouts from the one checked clause. Alternate the
# declaration order relative to use and reverse it again for shutdown.
"$bin" groups >sizes
jq -c '.[0]' table >dispatch
jq -nr --rawfile template unit.c --slurpfile sizes sizes '
    ($sizes[0] | to_entries) as $groups |
    def name: "z__DecodeA64_"+.key;
    def slot($i): "zghz3"+($i|tostring);
    def group($base):
        . as $group | name as $name |
        ($template | split("  /* Case with num_cases: 2 */")) as $pieces |
        ($pieces[1] | split("case_1: ;\n")) as $parts |
        [range(0;.value*2) | slot($base+.)] as $slots |
        "\n\n"+([$slots|reverse[]|"sail_int \(.);\n"]|join(""))+
        "\nvoid startup_\($name)(void)\n{\n"+
        ([$slots|reverse[]|"  CREATE(sail_int)(&\(.));\n"]|join(""))+"}\n\n"+
        ($pieces[0]|sub("z__DecodeA64_Reserved";$name)|
            sub("case_1, case_2";[range(1;$group.value+2)|"case_\(.)"]|join(", ")))+
        "  /* Case with num_cases: \(.value+1) */"+
        ([range(0;.value) as $i |
            ($parts[0] | gsub("zghz1";slot($base+2*$i)) | gsub("zghz2";slot($base+2*$i+1)) |
             sub("case_1";"case_\($i+1)"))+"case_\($i+1): ;\n"]|join(""))+
        ($parts[1]|sub("case_2";"case_\($group.value+1)")|sub("__DecodeA64_Reserved";"__DecodeA64_"+$group.key))+
        "\nvoid finish_\($name)(void)\n{\n"+
        ([$slots[]|"  KILL(sail_int)(&\(.));\n"]|join(""))+"}\n";
    ([$groups|to_entries[]|.key as $idx|.value|group(10000+2000*$idx)]|join(""))+
    "\nvoid model_init(void)\n{\n  setup_rts();\n"+
    "  current_exception = sail_new(struct zexception);\n  CREATE(zexception)(current_exception);\n"+
    "  throw_location = sail_new(sail_string);\n  CREATE(sail_string)(throw_location);\n"+
    ([$groups[]|"  startup_\(name)();\n"]|join(""))+
    "  create_letbind_72();\n  done();\n}\n\nvoid model_fini(void)\n{\n"+
    "  kill_letbind_73();\n  kill_letbind_72();\n  KILL(sail_int)(&zOther);\n"+
    ([$groups[]|"  finish_\(name)();\n"]|join(""))+"  cleanup();\n}"' >model.c
"$bin" slots 0 model.c dispatch >bindings
jq -e '[.[]|length]|add == 1036' bindings >/dev/null
jq -e '.Reserved == [[1,"zghz310000","zghz310001"]]' bindings >/dev/null
sed '/Case with num_cases:/d; /sail_match_failure/d' model.c >modern.c
"$bin" slots 1 modern.c dispatch | cmp - bindings
reject slots 1 model.c dispatch
for edit in 's/RECREATE(sail_int)(&zghz310000);/RECREATE(sail_int)(\&zghz310001);/' \
        '/^  CREATE(sail_int)(&zghz310000);/d' '/^  KILL(sail_int)(&zghz310001);/d' \
        's/^sail_int zghz310001;/sail_int zghz310000;/' \
        's/^  startup_z__DecodeA64_Reserved();/  if (0) startup_z__DecodeA64_Reserved();/' \
        '/^  finish_z__DecodeA64_Reserved();/d' '/kill_letbind_72/d' \
        's/zghz310000/zghz312000/g'; do
    sed "$edit" model.c >bad.c
    reject slots 0 bad.c dispatch
done
for extra in '/* embeddedzghz310000x */' 'startup_z__DecodeA64_Reserved();'; do
    { cat model.c; echo "$extra"; } >bad.c
    reject slots 0 bad.c dispatch
done
jq 'del(.Reserved[0])' dispatch >missing
reject slots 0 model.c missing

"$bin" group unit.c Reserved table 0 >rows
"$bin" tests rows >guards
jq -e '. == [[1,5,[[1,1,0,16,16],[2,2,1,0,0],[3,2,0,0,0],[6,3,0,0,0],
    [4,3,0,0,0],[5,4,3,0,0],[7,4,0,0,0]]]]' guards >/dev/null
echo '[[4294901760,0]]' >answers
"$bin" pair Reserved table rows answers >paired
jq -e '.[0][0][3] == [[8,8],[0,8]] and .[1] == [[1,4294901760,0,[[56,8],[56,0]]]]' paired >/dev/null
sed '/Case with num_cases/d;/sail_match_failure/d' unit.c >current.c
"$bin" group current.c Reserved table 1 >current
cmp current rows
reject group current.c Reserved table 0
reject group unit.c Reserved table 1
for edit in 's/goto case_1;/goto case_2;/' 's/zgsz4 = zgsz3/zgsz4 = zgaz2/' \
        's/64 - 16/64 - 016/' 's/uint64_t zgaz1/bool zgaz1/' 's/zb, za/za, za/' \
        's/zError_Undefined/zError_Changed/' 's/return zcbz1/return UNIT/'; do
    sed "$edit" unit.c >changed
    reject group changed Reserved table 0
done
sed 's/zb, za/za, zb/' unit.c >changed
"$bin" group changed Reserved table 0 >swapped
"$bin" pair Reserved table swapped answers >changed-pair
jq -e '.[0][0][3] == [[8,8],[0,8]] and .[1][0][3] == [[56,0],[56,8]]' changed-pair >/dev/null
echo 'Checked Sail argument order, generated temporaries, both exit layouts and independent projections.'
