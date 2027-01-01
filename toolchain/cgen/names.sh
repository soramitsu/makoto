#!/bin/sh
# No fixed C identifier that the emitter can write, or that is linked with its
# output, may have a name that a generated family can produce. The 128-bit
# prelude once declared mk_s128, the C name of the struct with Core type 128,
# and the C compiler refused every unit that had both.
#   names.sh [--list] FILE ...
# A .mkt source is scanned inside its string literals, where # stands for a
# part that is filled in. The literal in named(&mut ..,b"..",n) gets a number at
# its end, see cg_text.mkt. Any other file is scanned as C text. --list also
# prints what the scan found.
set -eu
list=0
if [ "${1:-}" = --list ]; then list=1; shift; fi
[ "$#" -gt 0 ] || { echo "usage: names.sh [--list] FILE ..." >&2; exit 2; }
LC_ALL=C awk -v list=$list '
    BEGIN {
        # Families with a number after the prefix, with a word from a fixed
        # list, and with the C name of a type.
        n = split("mk_s mk_e mk_fn mk_reuse_fn mk_project_fn mk_const mk_table mk_task mk_task_entry mk_break_s " \
            "mk_continue_s mk_a mk_bulk_map mk_pending_fault_ mk_pending_copy_ mk_pending_read_ mk_resume mk_device_ " \
            "mk_batch mk_integer mk_limbs", numbered, " ")
        k = split("mk_bulk_", kinds, " ")
        t = split("mk_slice_ mk_opt_ mk_box_ mk_vec_ mk_rc_ mk_shared_ mk_mutex_ mk_atomic_ mk_drop_ mk_dropv_ mk_keep_", typed, " ")
        # Templates over closed lists. Their results are fixed names.
        c = split("mk_ mk_test_ mk_world_ mk_win_", closed, " ")
        for (i = 1; i <= n; i++) known[numbered[i]]
        for (i = 1; i <= k; i++) known[kinds[i]]
        for (i = 1; i <= t; i++) known[typed[i]]
        for (i = 1; i <= c; i++) known[closed[i]]
    }
    # Keep the string literals of a line of Makoto and drop its comment.
    function literals(line,    out, i, ch, quoted) {
        out = ""; quoted = 0
        for (i = 1; i <= length(line); i++) {
            ch = substr(line, i, 1)
            if (quoted) {
                if (ch == "\\") { out = out " "; i++; continue }
                if (ch == "\"") { quoted = 0; out = out " " } else out = out ch
            } else if (ch == "\"") quoted = 1
            else if (ch == "/" && substr(line, i, 2) == "//") break
        }
        if (quoted) { print FILENAME ":" FNR ": a string has no end"; bad = 1 }
        return out
    }
    function type_name(rest) { return rest ~ /^(mk_|__)/ || rest ~ /_t$/ || rest ~ /^(bool|void|char)$/ }
    # A prefix that is given to named() is a template.
    function numbers(line) {
        while (match(line, /named\(&mut [A-Za-z0-9_.]+, *b"mk_[A-Za-z0-9_]*"/)) {
            name = substr(line, RSTART, RLENGTH - 1)
            line = substr(line, RSTART + RLENGTH)
            sub(/^[^"]*"/, "", name)
            template(name)
        }
    }
    function template(name) {
        if (!(name in known) && !(name in unknown)) { unknown[name]; print name "# (" FILENAME ") is a template of no listed family"; bad = 1 }
        templates[name]
    }
    function reach(name, family) { print name " (" FILENAME ") is a " family " name"; bad = 1 }
    {
        if (FILENAME ~ /\.mkt$/) numbers($0)
        text = FILENAME ~ /\.mkt$/ ? literals($0) : $0
        while (match(text, /[A-Za-z0-9_]+/)) {
            name = substr(text, RSTART, RLENGTH)
            after = substr(text, RSTART + RLENGTH, 1)
            text = substr(text, RSTART + RLENGTH)
            if (name !~ /^mk_/) continue
            if (after == "#" && FILENAME ~ /\.mkt$/) {
                for (i = 1; i <= k; i++) if (index(name, kinds[i]) == 1) known[name]
                template(name); continue
            }
            if (name in known || (FILENAME, name) in seen) continue
            seen[FILENAME, name]; fixed[name]
            for (i = 1; i <= n; i++) if (index(name, numbered[i]) == 1 && substr(name, length(numbered[i]) + 1, 1) ~ /[0-9]/) reach(name, numbered[i] "{N}")
            for (i = 1; i <= k; i++) if (index(name, kinds[i]) == 1) reach(name, kinds[i] "{kind}{bits}")
            for (i = 1; i <= t; i++) if (index(name, typed[i]) == 1 && type_name(substr(name, length(typed[i]) + 1))) reach(name, typed[i] "{type}")
        }
    }
    END {
        if (list) {
            for (name in fixed) print "fixed " name
            for (name in templates) print "template " name
        }
        if (bad) exit 1
        for (name in fixed) count++
        for (name in templates) shapes++
        print count + 0 " fixed names, " shapes + 0 " templates, none reachable"
    }' "$@"
