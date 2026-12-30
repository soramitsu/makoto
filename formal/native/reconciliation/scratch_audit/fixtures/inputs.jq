# A synthetic inventory with the size of the retail one: 62 decoders, 35
# routines, 971 sites and 808 requests. The input is the list of routine
# names in decode_programs. Four definitions have the statements that the
# controls change.
def symbol: "z" + gsub("z"; "zz");
def decoder:
    if . == 18 then "unit zdecode_18(uint64_t zRd, uint64_t zRn)\n{\n  RECREATE(lbits)(&zghz31);
  CONVERT_OF(lbits, fbits)(&zghz31, zRd, UINT64_C(5) , true);\n  RECREATE(sail_int)(&zghz32);
  sail_unsigned(&zghz32, zghz31);\n  RECREATE(lbits)(&zghz33);
  CONVERT_OF(lbits, fbits)(&zghz33, zRn, UINT64_C(5) , true);\n  RECREATE(sail_int)(&zghz34);
  sail_unsigned(&zghz34, zghz33);\n  return UNIT;\n}"
    else "unit zdecode_\(.)(uint64_t zop)\n{\n  RECREATE(sail_int)(&zghz3\(.)00);
  CONVERT_OF(sail_int, mach_int)(&zghz3\(.)00, INT64_C(\(.)));\n  return UNIT;\n}" end;
def body($name):
    if . == 8 then "unit \($name)(int64_t zd)\n{\n  struct ztuple_z8z5bvzCz0z5bv4z9 zgsz37;
  CREATE(ztuple_z8z5bvzCz0z5bv4z9)(&zgsz37);\n  zAddWithCarry(&zgsz37, zd);\n  /* conversions */
  zX_set(zd, zgsz37.ztup0);\n  KILL(ztuple_z8z5bvzCz0z5bv4z9)(&zgsz37);\n  return UNIT;\n}"
    elif . == 24 then "unit \($name)(sail_int zelements, int64_t zn, int64_t zm)\n{
  RECREATE(sail_int)(&zghz351);\n  CONVERT_OF(sail_int, mach_int)(&zghz351, zn);
  zElem_set(&zghz352, zghz352, zghz351, zghz353, zghz354);
  zElem_set(&zghz355, zghz356, zghz351, zghz353, zghz358);
  zElem_set(&zghz355, zghz355, zghz351, zghz353, zghz357);\n  return UNIT;\n}"
    elif . == 6 then "unit \($name)(int64_t zd)\n{\n  struct zFPCRType zghz361;
  zghz361 = zFPCR_read(UNIT);\n  return UNIT;\n}"
    else "unit \($name)(int64_t zd)\n{\n  zX_set(zd, UINT64_C(\(.)));\n  return UNIT;\n}" end;
def tags: [range(62) | if . == 0 then 18 else 100 + 7 * . end];
# A double cannot hold the second value. test.sh replaces A by leading digits,
# which gives numbers on both sides of 2^127.
def arguments: [. % 13 - 6, "A\(5000 + .)"];
. as $names | tags as $tags
| [range(971) | {pc: (4294967296 + 4 * .), tag: $tags[. % 62], request: (. % 808)}] as $sites
| {
    pairs: [[$tags[] | [., ["", decoder]]],
            [range(35) as $i | ($i + 1) | [., ["", body($names[$i] | symbol)]]]],
    sites: [$sites[] | . as $s | [$s.pc, 7 * $s.pc % 65536, $s.tag, [[0, 5], [5, 5]], [$s.pc % 32, 3],
                                  $s.request % 35 + 1, ($s.request | arguments)]],
    traces: [range(808) | if . % 3 == 0 then [[[[false], [0, 1, .]], [[true], [0, 2]]], null]
                          else [[[[], [0, 1, 2]]], null] end]
  }
| .rows = [.pairs[][] | .[1][1]]
| .spans = [.pairs[][] | .[1][1] | split("(")[0] | ltrimstr("unit ")] | .spans |= [to_entries[] | [.value, 100 * .key, 100 * .key + 50]]
| .selected = [.sites[] | .[0:5]]
| .collected = [[], [.sites[] | [.[0], .[1], .[2], .[4], .[5], .[6]]]]
| .layout = ([.spans[][0]] | [to_entries[] | {key: .value, value: (.key as $i |
    [([range(if $i == 0 then 1098 else 1 end) | {key: "i\($i)_\(.)", value: "I"}]
      + [range(if $i == 0 then 393 else 1 end) | {key: "b\($i)_\(.)", value: "B"}] | from_entries),
     (if $i % 12 == 3 then {"zghz361": "zFPCRType"} else {} end)])}] | from_entries)
| .histories = [{functions: 62, counts: {paths: 971}}, {functions: 35, counts: {paths: 1078}}]
| .answers = [.sites[] | [$names[.[5] - 1], .[6], [0, 1, .[0] % 4]]]
| del(.sites, .rows)
