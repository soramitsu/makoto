# Shared by build.sh, link.sh and verify.sh for Linux on ARM64. They set
# here and root, the directory that sysroot.sh made, and they start
# themselves again without the variables and functions of the caller, as the
# scripts in ../runtime do. ../runtime/README.md explains that.

# The target of the recipe cc-linux-arm64-musl/1 in kotowari/05-toolchain.md.
target=aarch64-unknown-linux-musl

clean() { env -i PATH="$PATH" LC_ALL=C "$@"; }

refuse() { printf 'native linux: %s\n' "$*" >&2; exit 1; }

# sysroot DIRECTORY: set root and check that it is complete.
sysroot() {
    [ -d "$1" ] || { echo "native linux: no sysroot $1" >&2; exit 2; }
    root=$(CDPATH='' cd -- "$1" && pwd -P)
    for part in bin/clang bin/ld.lld bin/llvm-readelf clang/stddef.h include/stdio.h order; do
        [ -e "$root/$part" ] || { echo "native linux: the sysroot $1 has no $part" >&2; exit 2; }
    done
}

digest() {
    if [ -x /usr/bin/sha256sum ]; then clean sha256sum "$@"; else clean shasum -a 256 "$@"; fi
}

# compile OPTION...: C for the target. Executables have a fixed
# address, as those of the recipe.
compile() {
    clean "$root/bin/clang" --no-default-config -target "$target" -march=armv8-a -nostdinc \
        -isystem "$root/clang" -isystem "$root/include" -std=c11 -fno-pic -fno-pie -fno-addrsig -c "$@"
}

assemble() { clean "$root/bin/clang" --no-default-config -target "$target" -march=armv8-a -c -x assembler "$1" -o "$2"; }

# symbols FILE NAME LIST [EXPORT]
# Refuse the object FILE unless LIST has every symbol that it leaves
# undefined. With EXPORT, it must define that function and no other symbol
# that another object can see. Without, it must also use the whole list.
# NAME stands for it in messages.
symbols() {
    clean "$root/bin/llvm-readelf" --file-header --symbols --wide "$1" > "$1.symbols" 2> "$1.log" && [ ! -s "$1.log" ] ||
        { cat "$1.log" >&2; refuse "cannot read the symbols of $2"; }
    wrong=$(awk -v list="$3" -v export="${4:-}" '
        FILENAME == ARGV[1] { listed[$1] = 1; next }
        $1 == "Type:" { type = $2; next }
        $1 == "Machine:" { machine = $2; next }
        /^Symbol table / { inside = 1; next }
        !inside || NF == 0 || $1 == "Num:" { next }
        $1 == "0:" { next }
        NF != 8 && !(NF == 7 && $4 == "SECTION") { odd = 1; next }
        # A function that is resolved at the start would run before main,
        # and a reference that may stay open would be a call of address 0.
        $4 !~ /^(NOTYPE|FUNC|OBJECT|SECTION|FILE)$/ { odd = 1; next }
        $5 == "LOCAL" { if ($7 == "UND") odd = 1; next }
        $7 == "UND" { used[$8] = 1; if ($5 != "GLOBAL") odd = 1; else if (!($8 in listed)) extra = extra " " $8; next }
        { if ($8 == export && $4 == "FUNC" && $5 == "GLOBAL" && $6 == "DEFAULT" && $7 ~ /^[0-9]+$/) found = 1; else others = others " " $8 }
        END {
            if (type != "REL" || machine != "AArch64") print "is not an object for this processor"
            else if (odd) print "has symbols of an unknown form"
            else if (extra) print "imports" extra ", which " list " does not list"
            else if (export && (others || !found)) print "defines the external symbols" (found ? " " export : "") others " instead of only the function " export
            else if (!export) for (name in listed) if (!(name in used)) { print "does not import " name ", which " list " lists"; exit }
        }' "$here/$3" "$1.symbols")
    [ -z "$wrong" ] || refuse "$2 $wrong"
}

# sections FILE NAME
# Refuse a program object with a section that sections.txt does not list
# with the same type and flags. The type decides whether the linker takes
# the content for addresses of functions to call before main.
sections() {
    clean "$root/bin/llvm-readelf" --sections --wide "$1" > "$1.sections" 2> "$1.log" && [ ! -s "$1.log" ] ||
        { cat "$1.log" >&2; refuse "cannot read the sections of $2"; }
    wrong=$(awk '
        FILENAME == ARGV[1] { listed[$0] = 1; next }
        !/^ *\[ *[0-9]+\]/ { next }
        { n++; sub(/^ *\[ *[0-9]+\] */, "") }
        n == 1 { if ($1 != "NULL") { print "of an unknown form"; exit } next }
        { name = $1 " " $2 " " (NF == 10 ? $7 : NF == 9 ? "-" : "?") }
        !(name in listed) { print name; exit }' "$here/sections.txt" "$1.sections")
    [ -z "$wrong" ] || refuse "$2 has the section $wrong, which sections.txt does not list"
}

# join OUTPUT OBJECT...: link in the order that the sysroot gives. The
# pages of a Linux on arm64 have up to 64 KiB. Without libraries of its own
# choice, an object gets only what the sysroot has.
join() {
    output=$1
    shift
    count=$#
    while read -r name; do
        case $name in
            objects)
                n=0
                for object do
                    n=$((n + 1))
                    [ "$n" -gt "$count" ] || set -- "$@" "$object"
                done ;;
            *) set -- "$@" "$root/lib/$name" ;;
        esac
    done < "$root/order"
    shift "$count"
    clean "$root/bin/ld.lld" -m aarch64linux --static --no-undefined --fatal-warnings --build-id=none \
        --strip-debug --no-dependent-libraries -z noexecstack -z max-page-size=65536 -e _start -o "$output" "$@"
}

# image FILE NAME
# Refuse an executable that needs another program to start, or that has
# memory both to write and to execute.
image() {
    clean "$root/bin/llvm-readelf" --file-header --program-headers --wide "$1" > "$1.image" 2> "$1.log" && [ ! -s "$1.log" ] ||
        { cat "$1.log" >&2; refuse "cannot read the headers of $2"; }
    wrong=$(awk '
        $1 == "Type:" { type = $2 }
        $1 == "Machine:" { machine = $2 }
        $1 == "INTERP" || $1 == "DYNAMIC" { loaded = 1 }
        $1 == "LOAD" { flags = ""; for (i = 7; i < NF; i++) flags = flags $i; if (flags ~ /W/ && flags ~ /E/) both = 1; if (flags ~ /E/) code = 1 }
        $1 == "GNU_STACK" { flags = ""; for (i = 7; i < NF; i++) flags = flags $i; stack = flags }
        END {
            if (type != "EXEC" || machine != "AArch64" || !code) print "is not an executable for this processor"
            else if (loaded) print "needs a dynamic loader"
            else if (both) print "has memory to write and to execute"
            else if (stack != "RW") print "has an executable stack"
        }' "$1.image")
    [ -z "$wrong" ] || refuse "$2 $wrong"
}
