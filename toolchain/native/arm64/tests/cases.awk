# Write Flow programs with functions case_<name> of two u64 with a u64
# result, for the comparison of the backend with interpret.c. Set part:
#   memory   loads and stores of every type at offsets around the reach of
#            each instruction form, and large slots, globals and frames
#   blocks   zero and copy with sizes around every way to treat them
#   calls    calls with 0 to 64 parameters of mixed types
#   faults   every class at an exact position, after other positions

function line(s) { body = body s "\n" }

# Write a function. The body starts with block 0, which has a position.
function write(name, parameters, result, registers, slots) {
    printf "func %d %s %d %s\nregs %s\nslots %s\nblock 0\nat 1\n%sendfunc\n", id, name, parameters, result, registers, slots, body
    body = ""
    return id++
}

# A hash of n bytes, and n bytes that depend on a seed.
function helpers() {
    line("const 2 7\nconst 3 0\nconst 4 1\nconst 7 31\njump 1")
    line("block 1\nlt 5 3 1\nbranch 5 2 3")
    line("block 2\nindex 8 0 3 1\nload 6 8 0\ncastw 9 6\nmulw 2 2 7\naddw 2 2 9\naddw 2 2 4\naddw 3 3 4\njump 1")
    line("block 3\nret 2")
    hash = write("hash", 2, "u64", "ptr u64 u64 u64 u64 bool u8 u64 ptr u64", "-")
    line("const 3 0\nconst 4 1\nconst 7 167\njump 1")
    line("block 1\nlt 5 3 1\nbranch 5 2 3")
    line("block 2\nindex 8 0 3 1\nmulw 2 2 7\naddw 2 2 4\ncastw 6 2\nstore 8 0 6\naddw 3 3 4\njump 1")
    line("block 3\nret -")
    fill = write("fill", 3, "void", "ptr u64 u64 u64 u64 bool u8 u64 ptr", "-")
}

# Store and load through an address in the frame, which the backend makes
# part of the instruction, or through a pointer that it does not know.
function access(t, k, known,    size, low) {
    size = t == "bool" ? 1 : t == "ptr" ? 8 : substr(t, 2) / 8
    low = k < 16 ? 0 : k - 16
    line("addr 2 slot 0 " low "\nzero 2 48\naddr 3 slot 0 0")
    if (!known) line("subw 4 0 0\nindex 3 3 4 1")
    if (t == "bool") line("lt 5 0 1"); else if (t == "ptr") line("index 5 3 0 1"); else line("castw 5 0")
    line("store 3 " k " 5\nload 6 3 " k)
    # The bytes around the value, and the value itself. An address depends
    # on the run, so only compare it.
    if (t == "ptr") line("eq 10 5 6\nrt - print_bool 10\nconst 8 0\nconst 9 0\nstore 3 " k " 9")
    else if (t == "bool") line("rt - print_bool 6\nconst 8 1")
    else line("castw 8 6")
    line("const 7 48\ncall 7 " hash " 2 7\naddw 7 7 8\nret 7")
    write("case_" t "_" k "_" (known ? "slot" : "pointer"), 2, "u64", "u64 u64 ptr ptr u64 " t " " t " u64 u64 ptr bool", k + 40)
}

function memory(    i, j, n, m, t, s, list, types) {
    n = split("bool u8 u16 u32 u64 i8 i16 i32 i64 ptr", types, " ")
    for (i = 1; i <= n; i++) {
        t = types[i]
        s = t == "bool" ? 1 : t == "ptr" ? 8 : substr(t, 2) / 8
        m = split("0 1 " s " 254 255 256 257 " 4095 * s - 1 " " 4095 * s " " 4095 * s + 1 " " 4096 * s " 32760 32761 32768 65535 65536 1048576 16777215 16777216 16781313", list, " ")
        split("", seen)
        for (j = 1; j <= m; j++) if (!(list[j] in seen)) { seen[list[j]] = 1; access(t, list[j], 0); access(t, list[j], 1) }
    }
    # Many slots. Write the first and last byte of each from the last slot
    # to the first, read them in order, and keep values over a call.
    m = split("1 15 16 17 4095 4096 4097 65539 1048581 3 8", list, " ")
    line("castw 3 0\nconst 5 13")
    for (i = m; i >= 1; i--) line("addr 2 slot " i - 1 " 0\nstore 2 0 3\naddr 4 slot " i - 1 " " list[i] - 1 "\naddw 3 3 5\nstore 4 0 3\naddw 3 3 5")
    line("const 6 7\nconst 7 31\naddw 9 0 1")
    for (i = 1; i <= m; i++) {
        line("addr 2 slot " i - 1 " 0\nload 3 2 0\ncastw 8 3\nmulw 6 6 7\naddw 6 6 8\nload 3 2 " list[i] - 1 "\ncastw 8 3\nmulw 6 6 7\naddw 6 6 8")
        # The end of a slot is an address, too.
        line("addr 4 slot " i - 1 " " list[i] "\noffset 2 2 " list[i] "\neq 10 2 4\nrt - print_bool 10\nrt - print_uint 9")
    }
    line("addw 6 6 9\nret 6")
    write("case_slots", 2, "u64", "u64 u64 ptr u8 ptr u8 u64 u64 u64 u64 bool", "1 15 16 17 4095 4096 4097 65539 1048581 3 8")
    # Globals start as zeros and keep their values between calls.
    for (i = 0; i < globals; i++) line("addr 2 global " i " 0\nload 3 2 0\ncastw 4 3\naddw 0 0 4\naddr 2 global " i " " global_size[i] - 1 "\nload 3 2 0\ncastw 4 3\naddw 0 0 4")
    line("ret 0")
    n = write("globals", 2, "u64", "u64 u64 ptr u8 u64", "-")
    line("call 2 " n " 0 1\nrt - print_uint 2\nrt - println\ncastw 4 0")
    for (i = globals - 1; i >= 0; i--) line("const 5 " i + 1 "\naddw 4 4 5\naddr 3 global " i " 0\nstore 3 0 4\naddw 4 4 5\naddr 3 global " i " " global_size[i] - 1 "\nstore 3 0 4")
    line("call 2 " n " 0 1")
    for (i = 0; i < globals; i++) line("addr 3 global " i " " global_size[i] "\naddr 6 global " i " 0\noffset 6 6 " global_size[i] "\neq 7 3 6\nrt - print_bool 7")
    line("ret 2")
    write("case_globals", 2, "u64", "u64 u64 u64 ptr u8 u8 ptr bool", "-")
    # Data at every alignment and type.
    for (i = 0; i < 9; i++) for (j = 2; j < n && j <= 9; j++) {
        line("addr 2 data 0 " i "\nload 3 2 0\ncastw 4 3\naddr 5 data 1 3\nload 6 5 " i "\ncastw 7 6\naddw 4 4 7\nret 4")
        write("case_data_" types[j] "_" i, 2, "u64", "u64 u64 ptr " types[j] " u64 ptr " types[j] " u64", "-")
    }
    # The products of index, forwards and backwards.
    m = split("1 2 3 4 7 8 16 24 4095 4096 4097 65535 65536 1073741824 2147483647", list, " ")
    for (i = 1; i <= m; i++) {
        line("addr 2 slot 0 0\nconst 3 1\nindex 4 2 3 " list[i] "\noffset 5 2 " list[i] "\neq 6 4 5\nrt - print_bool 6")
        line("const 3 18446744073709551615\nindex 4 4 3 " list[i] "\neq 6 4 2\nrt - print_bool 6")
        line("const 3 " list[i] "\nmulw 7 0 3\nindex 4 2 0 " list[i] "\nindex 5 2 7 1\neq 6 4 5\nrt - print_bool 6\nret 7")
        write("case_index_" list[i], 2, "u64", "u64 u64 ptr u64 ptr ptr bool u64", "8")
    }
}

function blocks(    i, j, n, size, list, a, b) {
    n = split("70 80 95 96 97 112 127 128 129 143 144 145 159 160 161 191 192 193 223 224 225 239 240 241 254 255 256 257 258 271 272 273 287 288 289 290 303 304 305 319 320 321 511 512 513 1000 4096 5000 20001", list, " ")
    for (i = 1; i <= 68; i++) list[n + i] = i
    for (i = 1; i <= n + 68; i++) {
        size = list[i]
        for (j = 0; j < 3; j++) {
            a = j == 0 ? 0 : j == 1 ? 1 : 15
            b = j == 0 ? 0 : j == 1 ? 7 : 16
            line("addr 2 slot 0 0\naddr 3 slot 1 0\nconst 4 " size + 40 "\ncall - " fill " 2 4 0\ncall - " fill " 3 4 1")
            line("addr 5 slot 0 " a "\naddr 6 slot 1 " b "\ncopy 5 6 " size "\ncall 7 " hash " 2 4\ncall 8 " hash " 3 4\naddw 7 7 8")
            line("zero 6 " size "\ncall 8 " hash " 3 4\naddw 7 7 8\nret 7")
            write("case_" size "_" a "_" b, 2, "u64", "u64 u64 ptr ptr u64 ptr ptr u64 u64", size + 40 " " size + 40)
        }
    }
    # The same block, which copy allows.
    line("addr 2 slot 0 0\nconst 4 1000\ncall - " fill " 2 4 0\ncopy 2 2 1000\ncopy 2 2 33\ncall 5 " hash " 2 4\nret 5")
    write("case_same", 2, "u64", "u64 u64 ptr ptr u64 u64", 1000)
}

function calls(    n, i, k, r, t, types, count, list, order) {
    count = split("i8 u8 i16 u16 i32 u32 i64 u64 bool", types, " ")
    for (n = 0; n <= 64; n++) for (k = 0; k < 3; k++) {
        if (k > 0 && n < 8) continue
        # The callee: mix the parameters from the last to the first. In the
        # second form a call comes between, and in the third it also writes
        # them first.
        r = ""
        for (i = 0; i < n; i++) r = r types[(i + n) % count + 1] " "
        line("const " n " 7\nconst " n + 1 " 31")
        if (k > 0) line("call " n + 2 " " hash " " n + 3 " " n + 2)
        if (k > 1) for (i = 0; i < n; i++) line("not " i " " i)
        if (k > 1) line("const " n + 2 " 9\ncall " n + 2 " " hash " " n + 3 " " n + 2)
        for (i = n - 1; i >= 0; i--) line("castw " n + 2 " " i "\nmulw " n " " n " " n + 1 "\naddw " n " " n " " n + 2)
        line("ret " n)
        if (k > 0) sub(/const [0-9]+ 7\n/, "&const " n + 2 " 5\naddr " n + 3 " data 0 0\n", body)
        callee[k] = write("take_" n "_" k, n, "u64", r "u64 u64 u64 ptr", "-")
        # The caller passes different values, with the sign bit in some.
        list = ""
        r = "u64 u64 u64 u64 u64"
        line("const 2 0\nconst 4 11400714819323198485")
        for (i = 0; i < n; i++) {
            t = types[(i + n) % count + 1]
            r = r " " t
            line("mulw 0 0 4\nxor 0 0 1\n" (t == "bool" ? "gt " i + 5 " 0 1" : "castw " i + 5 " 0"))
            list = list " " i + 5
        }
        line("call 3 " callee[k] list "\naddw 2 2 3\ncall 3 " callee[k] list "\naddw 2 2 3\nret 2")
        write("case_pass_" n "_" k, 2, "u64", r, "-")
    }
    # Pass parameters on in another order, some of them twice.
    n = split("1.0.2.3.4.5.6.7.8.9.10.11 11.10.9.8.7.6.5.4.3.2.1.0 1.2.3.4.5.6.7.8.9.10.11.0 11.0.1.2.3.4.5.6.7.8.9.10 0.0.0.0.0.0.0.0.0.0.0.0 7.7.7.6.6.6.5.5.8.8.7.0 0.1.2.3.4.5.6.7.8.9.10.11 3.3.0.1.9.2.8.7.6.5.4.4", order, " ")
    line("const 12 0\nconst 13 31")
    for (i = 0; i < 12; i++) line("mulw 12 12 13\naddw 12 12 " i)
    line("ret 12")
    t = write("twelve", 12, "u64", "u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64", "-")
    for (k = 1; k <= n; k++) for (i = 0; i < 2; i++) {
        gsub(/\./, " ", order[k])
        line("call 12 " t " " order[k])
        # Once every parameter ends at the call, and once they live on.
        if (i) line("call 13 " t " 0 1 2 3 4 5 6 7 8 9 10 11\nmulw 12 12 13")
        line("ret 12")
        r = write("order", 12, "u64", "u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64", "-")
        line("const 14 3")
        list = ""
        for (m = 2; m < 14; m++) { line((m % 2 ? "addw " : "mulw ") m " " m - 1 " " (m % 3 ? 14 : 0)); list = list " " m }
        line("call 14 " r list "\nret 14")
        write("case_order_" k "_" i, 2, "u64", "u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64 u64", "-")
    }
    # Each parameter as the result, and a narrow result.
    for (i = 0; i < 12; i++) {
        line("ret " i)
        r = write("pick", 12, "i16", "i16 i16 i16 i16 i16 i16 i16 i16 i16 i16 i16 i16", "-")
        line("castw 2 0\ncastw 3 1\ncall 4 " r (i % 2 ? " 2 3 2 3 2 3 2 3 2 3 2 3" : " 3 2 3 2 3 2 3 2 3 2 3 2") "\ncastw 5 4\nret 5")
        write("case_pick_" i, 2, "u64", "u64 u64 i16 i16 i16 u64", "-")
    }
    # A value from a block that is later in the text than the block that
    # runs between. That block must not have a home in common with it.
    line("jump 3")
    line("block 1\naddw 3 0 1\nrt - print_uint 3\naddw 4 0 0\nrt - print_uint 3\nrt - print_uint 4\njump 2")
    line("block 2\nret 2")
    line("block 3\nmulw 2 0 1\njump 1")
    write("case_later", 2, "u64", "u64 u64 u64 u64 u64", "-")
    # A parameter that becomes a constant later still has its first value
    # before that, also in a block where the machine registers are lost.
    line("addw 2 0 1\nrt - print_uint 2\naddw 2 2 0\njump 1")
    line("block 1\nmulw 2 2 0\nconst 0 7\nrt - println\naddw 2 2 0\nret 2")
    write("case_constant_parameter", 2, "u64", "u64 u64 u64", "-")
}

function fault(types, text) {
    line("rt - println\nat 65535\nadd 0 0 1\nat " 70000 + id "\n" text)
    if (text !~ /trap/) line("rt - println\nret 0")
    write("case_fault_" id, 2, "u64", "u64 u64 " types, "-")
}

function faults(    i, n, names) {
    fault("u8 u8", "const 2 255\nconst 3 1\nadd 2 2 3")
    fault("u64", "const 2 0\nsub 2 2 0\nat 5\nconst 2 0\nsub 2 2 1")
    fault("i64 i64", "const 2 4294967296\nconst 3 -4294967296\nmul 2 2 3")
    fault("u64", "const 2 4294967296\nmul 2 2 2")
    fault("u32 u32", "const 2 5\nconst 3 0\ndiv 2 2 3")
    fault("i64 i64", "const 2 -9223372036854775808\nconst 3 -1\ndiv 2 2 3")
    fault("i16 i16", "const 2 5\nconst 3 0\nrem 2 2 3")
    fault("i8 i8", "const 2 -128\nconst 3 -1\nrem 2 2 3")
    fault("u32 u32", "const 2 0\nconst 3 32\nshl 2 2 3")
    fault("i64 u32", "const 2 1\nconst 3 63\nshl 2 2 3")
    fault("u64 u32", "const 2 1\nconst 3 64\nshlw 2 2 3")
    fault("u16 u32", "const 2 1\nconst 3 16\nshr 2 2 3")
    fault("i32", "const 2 -2147483648\nneg 2 2")
    fault("u64 i8", "const 2 18446744073709551615\ncast 3 2")
    fault("i16 u32", "const 2 -1\ncast 3 2")
    fault("u64 u64", "const 2 9\nconst 3 9\nbounds 2 3")
    fault("u64 u64", "const 2 8\nconst 3 9\nbounds 2 3\nat 4294967295\nbounds 3 2")
    n = split("bounds overflow div_zero shift unreachable variant precondition postcondition invariant termination assertion", names, " ")
    for (i = 1; i <= n; i++) {
        fault("bool", "ne 2 0 0\ncheck 2 " names[i])
        fault("bool", "eq 2 0 0\ncheck 2 " names[i] "\nat " 1000 * i "\nne 2 0 0\nat " 1000 * i + 1 "\ncheck 2 " names[i])
        fault("bool", "trap " names[i])
    }
    # Different classes at one position, and one class at two positions.
    line("add 2 0 1\nbounds 0 1\nat 77\nadd 2 0 1\nsub 2 2 1\nmul 2 2 1\ndiv 2 2 1\nbounds 2 1\nret 2")
    write("case_mixed", 2, "u64", "u64 u64 u64", "-")
}

BEGIN {
    print "flow 2"
    print "data 0 00017f80ff8001fe7f3412cdab00ff0180ffffffff7f"
    print "data 1 f1e2d3c4b5a69788796a5b4c3d2e1f00ff7f80"
    globals = split("5 24 1 70000 16 1048577 20971520 3", sizes, " ")
    for (i = 0; i < globals; i++) { global_size[i] = sizes[i + 1]; print "global " i " " global_size[i] }
    helpers()
    if (part == "memory") memory()
    else if (part == "blocks") blocks()
    else if (part == "calls") calls()
    else faults()
    line("ret -")
    write("main", 0, "void", "-", "-")
    print "entry " id - 1 "\nend"
}
