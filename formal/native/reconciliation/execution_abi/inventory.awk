# awk -f inventory.awk writes a synthetic instruction set with the complete
# number of declarations, decoders and calls to the current directory:
# four Sail files (sail.0 to sail.3), their enums (base), the C model
# (model) and the byte range of every generated routine (spans).
function emit(text) { print text >"model"; at += length(text) + 1 }
function define(name, text) { # one C definition with its byte range
    spans = spans (spans == "" ? "" : ",") "\"" name "\":[" at "," (at + length(text)) "]"
    emit(text)
    emit("")
}
function escaped(s) { gsub(/z/, "zz", s); return "z" s }
function sail(file, text) { print text >("sail." file) }

# Select the declaration, the arguments and the local variables of a routine.
function shape(r,    k, i, dim, field, wide) {
    cells = locals = inner = ""
    if (r == 0) {
        name = "aarch64_instrs_vector_transfer_vector_insert"
        type = "forall 'd 'dst_index 'esize 'idxdsize 'n 'src_index,\n  (0 <= 'n & 'n <= 31 & 'idxdsize in {64, 128} & 'esize in {8, 16, 32, 64, 128, 256} & 0 <= 'd & 'd <= 31).\n  (int('d), int('dst_index), int('esize), int('idxdsize), int('n), int('src_index)) -> unit"
        pattern = "(d, dst_index, esize, idxdsize, n, src_index)"
        carriers = "int64_t, sail_int, int64_t, int64_t, int64_t, sail_int"
        formals = "int64_t zd, sail_int zdst_index, int64_t zesizze, int64_t zidxdsizze, int64_t zn, sail_int zsrc_index"
        locals = "  int64_t zd;\n  int64_t zn;\n"
        cells = "zghz31 zghz32"
        return
    }
    if (r == 1 || r == 2) {
        name = "outer_" r
        dim = r == 1 ? "'esize" : "32"
        field = r == 1 ? "dim_dim_esize" : "dim_dim_32"
        type = "forall 'VL 'a " (r == 1 ? "'dim_dim_esize 'esize" : "'dim_dim_32") ",\n  (" (r == 1 ? "'esize == 32 & " : "") "'a in {0, 1, 2, 3} & is_VL('VL) & '" field " == div('VL, " dim ") * (div('VL, " dim ") * " dim ")).\n  (int('VL), int('" field "), int('a)" (r == 1 ? ", int('esize)" : "") ") -> unit"
        pattern = "(VL, " field ", a" (r == 1 ? ", esize" : "") ")"
        carriers = "int64_t, int64_t, int64_t" (r == 1 ? ", int64_t" : "")
        formals = "int64_t zVL, int64_t " escaped(field) ", int64_t za" (r == 1 ? ", int64_t zesizze" : "")
        locals = "  int64_t za;\n" (r == 1 ? "  int64_t zesizze;\n" : "")
        if (r == 1) for (k = 0; k < 5; k++) for (i = 1; i <= 12; i++) cells = cells " zghz3" (100 * k + i)
        return
    }
    if (r >= live) { name = "off_" r; type = "unit -> unit"; pattern = "()"; given = ""; return }
    k = r % 8
    if (k == 0) {
        name = "add_" r; type = "forall 'd ('flag : Bool),\n  (0 <= 'd & 'd <= 15).\n  (int('d), bits(32), bool('flag)) -> unit"
        pattern = "(d, imm, flag)"; carriers = "int64_t, uint64_t, bool"; formals = "int64_t zd, uint64_t zimm, bool zflag"
        given = "d, imm, flag"; actual = "zd, zimm, zflag"; locals = "  int64_t zd;\n  uint64_t zimm;\n  bool zflag;\n"
    } else if (k == 1) {
        name = "fuzz_" r; type = "forall 'd 'n 'shift_n,\n  (0 <= 'n & 'n <= 15 & 0 <= 'd & 'd <= 15).\n  (int('d), int('n), int('shift_n), SRType) -> unit"
        pattern = "(d, n, shift_n, shift_t)"; carriers = "int64_t, int64_t, sail_int, enum zSRType"
        formals = "int64_t zd, int64_t zn, sail_int zshift_n, enum zSRType zshift_t"
        given = "d, n, shift_n, shift_t"; actual = "zd, zn, zghz3" r ", zshift_tshadowz3" r
        locals = "  int64_t zd;\n  int64_t zn;\n  enum zSRType zshift_tshadowz3" r ";\n"; cells = "zghz3" r
    } else if (k == 2) {
        name = "trap_" r; type = "unit -> unit"; pattern = "()"; carriers = "unit"; formals = "unit zgsz3" r
        given = ""; actual = "UNIT"
    } else if (k == 3) {
        name = "copy_" r; inner = "    d : int = d__arg;\n"; type = "forall 'd,\n  (0 <= 'd & 'd <= 31).\n  (int('d), bits(2)) -> unit"
        pattern = "(d__arg, size)"; carriers = "int64_t, uint64_t"; formals = "int64_t zd__arg, uint64_t zsizze"
        given = "d, size"; actual = "zd, zsizze"; locals = "  int64_t zd;\n  uint64_t zsizze;\n"
    } else if (k == 4) {
        name = "swap_" r; type = "forall 'd 'left 'right,\n  (0 <= 'd & 'd <= 31).\n  (int('d), int('left), int('right)) -> unit"
        pattern = "(d, left, right)"; carriers = "int64_t, sail_int, sail_int"; formals = "int64_t zd, sail_int zleft, sail_int zright"
        given = "d, left, right"; actual = "zd, zghz3" r ", zghz39" r; locals = "  int64_t zd;\n"
        cells = "zghz3" r " zghz39" r
    } else if (k == 5) {
        wide = r % 16 == 5
        name = "wide_" r; type = "forall 'd 'datasize,\n  ('datasize in {" (wide ? "64, 128" : "32, 64") "} & 0 <= 'd & 'd <= 31).\n  (int('d), int('datasize), bits('datasize)) -> unit"
        pattern = "(d, datasize, imm)"; carriers = "int64_t, int64_t, " (wide ? "lbits" : "sbits")
        formals = "int64_t zd, int64_t zdatasizze, " (wide ? "lbits" : "sbits") " zimm"
        given = "d, datasize, imm"; actual = "zd, zdatasizze, zimm"
        locals = "  int64_t zd;\n  int64_t zdatasizze;\n  " (wide ? "lbits" : "sbits") " zimm;\n"
    } else if (k == 6) {
        name = "hint_" r; type = "HintOp -> unit"; pattern = "op"; carriers = "enum zHintOp"; formals = "enum zHintOp zop"
        given = "op"; actual = "zop"; locals = "  enum zHintOp zop;\n"
    } else {
        name = "size_" r; type = "forall 'esize 'n,\n  ('esize in {8, 16} & 0 <= 'n & 'n <= 31).\n  (int('esize), int('n)) -> unit"
        pattern = "(esize, n)"; carriers = "int64_t, int64_t"; formals = "int64_t zesizze, int64_t zn"
        given = "16, n"; actual = "INT64_C(16), zn"; locals = "  int64_t zn;\n"
    }
}
function convert(cell, value) {
    return "    RECREATE(sail_int)(&zghz3" cell ");\n    CONVERT_OF(sail_int, mach_int)(&zghz3" cell ", " value ");\n"
}
function binary(op, x, y, out, base) {
    return convert(base + 1, x) convert(base + 2, y) "    RECREATE(sail_int)(&zghz3" (base + 3) ");\n    " op "(&zghz3" (base + 3) ", zghz3" (base + 1) ", zghz3" (base + 2) ");\n    " out " = CONVERT_OF(mach_int, sail_int)(zghz3" (base + 3) ");\n"
}
# The local variable that holds the area of one square of vectors.
function area(k, vector,    c) {
    c = 100 * k
    return "  int64_t zgaz3" (c + 4) ";\n  {\n  int64_t zgaz3" (c + 3) ";\n  {\n    int64_t zgaz3" (c + 1) ";\n  {\n" \
        binary("ediv_int", vector, "zesizze", "zgaz3" (c + 1), c) "    }\n    int64_t zgaz3" (c + 2) ";\n  {\n" \
        binary("ediv_int", vector, "zesizze", "zgaz3" (c + 2), c + 3) "    }\n    {\n" \
        binary("mult_int", "zgaz3" (c + 1), "zgaz3" (c + 2), "zgaz3" (c + 3), c + 6) "    }\n  }\n  {\n" \
        binary("mult_int", "zgaz3" (c + 3), "zesizze", "zgaz3" (c + 4), c + 9) "  }\n  }\n  {\n"
}
# One decoder with its Sail calls in source order. An omitted routine takes
# no arguments and leaves no generated call.
function decoder(title, r, copies,    call, rows, code, body, n, v, w, side) {
    shape(r)
    call = "    execute_" name "("
    rows = body = ""
    if (r == 0) {
        # The C omits the calls with elements of 128 and 256 bits.
        rows = "    if size > 3 then {\n        throw(Error_Undefined())\n    };\n    let 'esize = (8 << size);\n"
        for (v = 8; v <= 256; v *= 2) for (w = 64; w <= 128; w *= 2) {
            rows = rows call "d, dst_index, " v ", " w ", n, src_index)\n"
            if (v <= 64) body = body "  zt = " escaped("execute_" name) "(zd, zghz31, INT64_C(" v "), INT64_C(" w "), zn, zghz32);\n"
        }
    } else if (r < 3) {
        side = r == 1 ? "esize" : "32"
        for (v = 128; v <= 2048; v *= 2) {
            rows = rows call v ", DIV(" v ", " side ") * DIV(" v ", " side ") * " side ", a" (r == 1 ? ", esize" : "") ")\n"
            if (r == 1) body = body area(n, "INT64_C(" v ")")
            body = body "  zt = " escaped("execute_" name) "(INT64_C(" v "), " (r == 1 ? "zgaz3" (100 * n + 4) : "INT64_C(" v * v / 32 ")") ", za" (r == 1 ? ", zesizze);\n  }" : ");") "\n"
            n++
        }
    } else for (n = 0; n < copies; n++) {
        rows = rows call given ")\n"
        if (r < live) body = body "  zt = " escaped("execute_" name) "(" actual ");\n"
    }
    sail(int(r / 647), "function decode_" title " (opcode) = {\n" rows "}\n")
    code = escaped("decode_" title)
    emit("unit " code "(uint64_t);\n")
    n = split(cells, cell, " ")
    if (n) {
        for (v = 1; v <= n; v++) emit("sail_int " cell[v] ";")
        emit("\nvoid startup_" code "(void)\n{")
        for (v = 1; v <= n; v++) emit("  CREATE(sail_int)(&" cell[v] ");")
        emit("}\n")
    }
    define(code, "unit " code "(uint64_t zopcode)\n{\n" locals "  unit zt;\n" body "}")
}
BEGIN {
    # Clear the files. A later print appends to them.
    printf "" >"model"
    live = 2573; hidden = 15
    print "enum SRType = {SRType_LSL, SRType_ROR}\nenum HintOp = {HintOp_YIELD, HintOp_WFE, HintOp_SEV}" >"base"
    emit("enum zSRType { zSRType_LSL, zSRType_ROR };")
    emit("enum zHintOp { zHintOp_YIELD, zHintOp_WFE, zHintOp_SEV };")
    define("zdecode_max_smeveclen", "int64_t zdecode_max_smeveclen(unit zx)\n{\n}")
    define("zdecode_max_sveveclen", "int64_t zdecode_max_sveveclen(unit zx)\n{\n}")
    for (r = 0; r < live + hidden; r++) {
        shape(r)
        sail(int(r / 647), "val execute_" name " : " type "\n\nfunction execute_" name " " pattern " = {\n" inner "    ()\n}\n")
        if (r >= live) continue
        code = escaped("execute_" name)
        emit("unit " code "(" carriers ");")
        define(code, "unit " code "(" formals ")\n{\n  return UNIT;\n}")
    }
    # The first decoders are the special ones. The other 3,906 share 11,217 calls.
    for (r = 0; r < live + hidden; r++) {
        shape(r)
        title = (r ? "" : "ins_advsimd_elt_") name
        decoder(title, r, r >= live ? 1 : r < 3 + 3405 ? 3 : 2)
        if (r >= live) decoder(title "_again", r, 1)
        else if (r >= 3 && r < 3 + 1336) { title = title "_again"; decoder(title, r, ++again <= 3405 - 2570 ? 3 : 2) }
    }
    printf "{%s}", spans >"spans"
}
