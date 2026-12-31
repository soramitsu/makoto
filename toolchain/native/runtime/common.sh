# Shared by build.sh, link.sh and verify.sh. They set here, and they start
# themselves again without the variables and functions of the caller. The
# argument --clean marks the second start. A shell option cannot, because
# SHELLOPTS sets options. The tools come from the selected Xcode.

# The target of the recipe cc-macos-arm64/1 in kotowari/05-toolchain.md.
target=14.0

clean() { env -i PATH="$PATH" LC_ALL=C "$@"; }

refuse() { printf 'native runtime: %s\n' "$*" >&2; exit 1; }

# symbols FILE NAME LIST [EXPORT]
# Refuse the object FILE unless LIST has every symbol that it leaves
# undefined. With EXPORT, it must define that external symbol and no other.
# Without, it must also use the whole list. NAME stands for it in messages.
symbols() {
    clean nm -P "$1" > "$1.symbols" 2> "$1.log" && [ ! -s "$1.log" ] ||
        { cat "$1.log" >&2; refuse "cannot read the symbols of $2"; }
    wrong=$(awk -v list="$3" -v export="${4:-}" '
        FILENAME == ARGV[1] { listed[$1] = 1; next }
        NF != 4 || $2 !~ /^[A-Za-z]$/ { odd = 1; next }
        $2 ~ /^[Uu]$/ { used[$1] = 1; if (!($1 in listed)) extra = extra " " $1; next }
        $2 ~ /^[A-Z]$/ { if ($1 == export) found = 1; else others = others " " $1 }
        END {
            if (odd) print "has symbols of an unknown form"
            else if (extra) print "imports" extra ", which " list " does not list"
            else if (export && (others || !found)) print "defines the external symbols" (found ? " " export : "") others " instead of only " export
            else if (!export) for (name in listed) if (!(name in used)) { print "does not import " name ", which " list " lists"; exit }
        }' "$here/$3" "$1.symbols")
    [ -z "$wrong" ] || refuse "$2 $wrong"
}

# sections FILE NAME
# Refuse a program object with a section that sections.txt does not list
# with the same flags. The flags hold the type, and the type decides
# whether the linker takes the content for code to run before main.
sections() {
    clean otool -l "$1" > "$1.sections" 2> "$1.log" ||
        { cat "$1.log" >&2; refuse "cannot read the sections of $2"; }
    wrong=$(awk '
        FILENAME == ARGV[1] { listed[$0] = 1; next }
        /^ *sectname / { sub(/^ *sectname /, ""); section = $0; inside = 1; next }
        inside && /^ *segname / { sub(/^ *segname /, ""); section = $0 "," section; next }
        inside && $1 == "flags" { inside = 0; if (!((section " " $2) in listed)) { print section " with flags " $2; exit } }
        END { if (inside) print section }' "$here/sections.txt" "$1.sections")
    [ -z "$wrong" ] || refuse "$2 has the section $wrong, which sections.txt does not list"
}
