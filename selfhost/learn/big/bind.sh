#!/bin/sh
# Bind the five fail-closed hooks only when the generated ABI matches.
set -eu
[ "$#" -eq 2 ] || { echo "usage: $0 INPUT.c OUTPUT.c" >&2; exit 2; }
export LC_ALL=C
set -C
awk '
    BEGIN {
        sig["status"] = "(m_i64 v_dir, m_slice v_name, m_bytes v_data) {"
        sig["create"] = "(m_i64 v_dir, m_slice v_name, m_u64 v_mode) {"
        sig["link"] = sig["replace"] = "(m_i64 v_dir, m_slice v_stage, m_slice v_name) {"
        sig["remove"] = "(m_i64 v_dir, m_slice v_name) {"
    }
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
        count = split("status create link replace remove", names, " ")
        for (i = 1; i <= count; i++) {
            name = names[i]
            if (hooks[name] != 1) {
                print "unexpected checkpoint ABI for " name > "/dev/stderr"
                exit 1
            }
            print "#define CHECKPOINT_" toupper(name) " " binding[name]
        }
        print "#include <posix.h>"
    }
' < "$1" > "$2"
