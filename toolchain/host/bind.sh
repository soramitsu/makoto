#!/bin/sh
# Connect the calls in host_calls.mkt to the C functions in host.h.
# usage: bind.sh INPUT.c OUTPUT.c
# A call whose generated signature is not the expected one is refused.
set -eu
if [ "$#" -ne 2 ]; then echo "usage: bind.sh INPUT.c OUTPUT.c" >&2; exit 2; fi
export LC_ALL=C
set -C
awk '
    BEGIN {
        names = "spawn wait stop rewind rename rmdir mkdir create lock share chmod symlink readlink realpath stat folder open_in rename_in unlink_in stat_in mkdir_in rmdir_in move_in link_in hold hold_shared cwd program env process_id exit system processors terminal message embedded"
        sig["spawn"] = "(m_slice v_request, m_i64 v_input, m_i64 v_output, m_i64 v_errors) {"
        sig["wait"] = "(m_i64 v_pid, m_u64 v_timeout_ms) {"
        sig["stop"] = "(m_i64 v_pid) {"
        sig["rewind"] = "(m_i64 v_h) {"
        sig["rename"] = "(m_slice v_src, m_slice v_dst, m_bool v_fresh) {"
        sig["rmdir"] = "(m_slice v_path) {"
        sig["mkdir"] = sig["create"] = "(m_slice v_path, m_u32 v_mode) {"
        sig["lock"] = sig["share"] = "(m_slice v_path, m_bool v_wait) {"
        sig["chmod"] = "(m_i64 v_h, m_u32 v_mode) {"
        sig["symlink"] = "(m_slice v_target, m_slice v_path) {"
        sig["readlink"] = sig["realpath"] = "(m_slice v_path, m_bytes v_out) {"
        sig["stat"] = "(m_slice v_path, m_bool v_follow, m_bytes v_out) {"
        sig["folder"] = "(m_i64 v_parent, m_slice v_name, m_bool v_create) {"
        sig["open_in"] = "(m_i64 v_parent, m_slice v_name, m_u32 v_how, m_u32 v_mode) {"
        sig["rename_in"] = "(m_i64 v_parent, m_slice v_src, m_slice v_dst) {"
        sig["unlink_in"] = "(m_i64 v_parent, m_slice v_name) {"
        sig["stat_in"] = "(m_i64 v_parent, m_slice v_name, m_bytes v_out) {"
        sig["mkdir_in"] = "(m_i64 v_parent, m_slice v_name, m_u32 v_mode) {"
        sig["rmdir_in"] = "(m_i64 v_parent, m_slice v_name) {"
        sig["move_in"] = sig["link_in"] = "(m_i64 v_from, m_slice v_src, m_i64 v_to, m_slice v_dst) {"
        sig["hold"] = sig["hold_shared"] = "(m_i64 v_h, m_bool v_wait) {"
        sig["cwd"] = sig["program"] = "(m_bytes v_out) {"
        sig["env"] = "(m_slice v_name, m_bytes v_out) {"
        sig["process_id"] = sig["processors"] = "(void) {"
        sig["exit"] = "(m_i32 v_status) {"
        sig["system"] = "(m_u32 v_field, m_bytes v_out) {"
        sig["message"] = "(m_i64 v_code, m_bytes v_out) {"
        sig["terminal"] = "(m_u32 v_stream) {"
        sig["embedded"] = "(m_u64 v_at, m_bytes v_out) {"
    }
    /^m_i64 f_[0-9]+_[a-z_]+\(/ {
        symbol = $2
        sub(/\(.*/, "", symbol)
        name = symbol
        if (!sub(/^f_[0-9]+_sys_/, "", name)) name = ""
        if (name in sig && $0 == "m_i64 " symbol sig[name]) {
            hooks[name]++
            binding[name] = symbol
            sub(/ f_[0-9]+_[a-z_]+\(/, " unbound_host_" name "(")
        }
    }
    { print }
    END {
        count = split(names, list, " ")
        for (i = 1; i <= count; i++) {
            name = list[i]
            if (hooks[name] != 1) {
                print "bind.sh: expected one host call named sys_" name ", found " hooks[name]+0 > "/dev/stderr"
                exit 1
            }
            print "#define HOST_" toupper(name) " " binding[name]
        }
        print "#include <host.h>"
    }
' < "$1" > "$2"
