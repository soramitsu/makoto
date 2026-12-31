#!/bin/sh
# Bind checkpoint operations and optional child process calls by exact ABI.
set -eu
if [ "$#" -ne 2 ] && { [ "$#" -ne 3 ] || [ "$3" != --guide ]; }; then
    echo "usage: $0 INPUT.c OUTPUT.c [--guide]" >&2
    exit 2
fi
export LC_ALL=C
set -C
awk -v mode="${3:-}" '
    BEGIN {
        required = "status create link replace remove"
        sig["status"] = "(m_i64 v_dir, m_slice v_name, m_bytes v_data) {"
        sig["create"] = "(m_i64 v_dir, m_slice v_name, m_u64 v_mode) {"
        sig["link"] = sig["replace"] = "(m_i64 v_dir, m_slice v_stage, m_slice v_name) {"
        sig["remove"] = "(m_i64 v_dir, m_slice v_name) {"
        if (mode == "--guide") {
            required = required " childstart childwait childexit childreset"
            sig["childstart"] = "(m_mut v_channel) {"
            sig["childwait"] = "(m_i64 v_pid) {"
            sig["childexit"] = "(m_i64 v_code) {"
            sig["childreset"] = "(void) {"
        }
    }
    # Wide records can put the generated entry point on a pthread.
    # Only fork from the ordinary single-threaded root.
    /^int main\(int argc, char \*\*argv\)/ && /;int code = 0; *$/ { direct++ }
    /^m_i64 f_[0-9]+_[a-z]+\(/ {
        symbol = $2
        sub(/\(.*/, "", symbol)
        name = symbol
        sub(/^f_[0-9]+_/, "", name)
        if (name in sig && $0 == "m_i64 " symbol sig[name]) {
            hooks[name]++
            binding[name] = symbol
            sub(/ f_[0-9]+_[a-z]+\(/, " unbound_posix_" name "(")
        }
    }
    { print }
    END {
        if (mode == "--guide" && direct != 1) {
            print "locked guides require the single-threaded Makoto entry point" > "/dev/stderr"
            exit 1
        }
        count = split(required, names, " ")
        for (i = 1; i <= count; i++) {
            name = names[i]
            if (hooks[name] != 1) {
                print "unexpected POSIX ABI for " name > "/dev/stderr"
                exit 1
            }
            prefix = name ~ /^child/ ? "GUIDE_" : "CHECKPOINT_"
            print "#define " prefix toupper(name) " " binding[name]
        }
        print "#include <posix.h>"
    }
' < "$1" > "$2"
