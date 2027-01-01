# For the parts that look at generated C and run it with a driver in C from
# fixtures/c. Source it after lib.sh.
#
# makotoc emits C only for a program whose obligations are proved. A function
# that a driver calls outside of its domain therefore has the precondition
# `false`: every obligation holds, and the C keeps its checks, because the
# emitters do not read contracts here.
#
# A driver calls the function NAME of the program as fn_NAME.
# shellcheck shell=sh
# shellcheck disable=SC2154
text_cc=${TEXT_CC:-cc}
command -v "$text_cc" > /dev/null || skip "there is no C compiler $text_cc"
strict='-std=c11 -Wall -Wextra -Werror'
checks='-fsanitize=address,undefined -fno-sanitize-recover=all'

# A program from the text of standard input.
code() { # NAME [CAPABILITY ...]
    language=0.2.0
    profile=${profile:-makoto-linear/4}
    package "$1" "$1" -
    language=
    cat > "$1/src/main.mkt"
    [ "$#" -gt 1 ] || return 0
    printf '\n[capabilities]\n' >> "$1/Kamotsu.toml"
    named=$1
    shift
    for one do printf '%s = true\n' "$one" >> "$named/Kamotsu.toml"; done
}
# A library from the text of standard input, for the forms that only the C of
# a library has. The function `one` is there for its public contract.
library() { # NAME
    profile=${profile:-makoto-linear/4}
    language=0.2.0
    package "$1" "$1" code
    language=
    awk '$0 != "fn main() {}" { print } END { print "pub fn one() -> u8 { 1 }" }' > "$1/src/code.mkt"
    file "$1/src/code.spec.mkt" 'pub fn one() -> u8 ensures result == 1;
example one() admits 1;
example one() forbids 2;'
}
# The source file of a package that one of the two functions wrote.
source_of() { if [ -f "$1/src/code.mkt" ]; then echo src/code.mkt; else echo src/main.mkt; fi; }
# The C of a program as NAME.checked.c or NAME.release.c, and its functions
# as NAME.names. A refusal is recorded.
emit() { # NAME checked|release [OPTION ...]
    unit=$1 form=$2
    shift 2
    [ ! -f "$unit/src/code.mkt" ] || set -- --library "$@"
    case $form in release) set -- --release "$@" ;; esac
    ( cd "$work" && "$makotoc" emit-c "$@" "$unit" ) > "$unit.$form.c" 2> "$log/emit" || {
        note "makotoc emit-c $* $unit is refused"
        cp "$log/emit" "$unit.refused"
        show "$unit.refused"
        return 0
    }
    "$makotoc" emit-core "$unit" 2> "$log/emit" | tr '{' '\n' | awk '
        /^"module":"[^"]*","name":"[^"]*"},"params":/ { split($0, part, "\""); print "#define fn_" part[8] " mk_fn" n++ }' > "$unit.names"
    [ -s "$unit.names" ] || { echo "$0: no functions in $unit" >&2; exit 1; }
}
both() { emit "$1" checked; emit "$1" release; }
# How often a text is in the C. Each TEXT is a line of the transcript.
count() { # NAME checked|release TEXT ...
    unit=$1 form=$2
    shift 2
    for text do
        note "$unit $form: $(TEXT=$text awk 'BEGIN { text = ENVIRON["TEXT"] }
            { while ((at = index($0, text)) > 0) { n++; $0 = substr($0, at + length(text)) } } END { print n + 0 }' "$unit.$form.c") of $text"
    done
}
# Whether a text is in the C, for a text whose number is of no interest.
has() { # NAME checked|release TEXT ...
    unit=$1 form=$2
    shift 2
    for text do
        if grep -F -e "$text" "$unit.$form.c" > /dev/null; then note "$unit $form has $text"; else note "$unit $form does not have $text"; fi
    done
}
# Compile the C with a driver to NAME.checked or NAME.release. A driver is a
# name in fixtures/c or a path. WORD=TEXT replaces a word of it.
link() { # NAME checked|release DRIVER [WORD=TEXT ...] [-- FLAG ...]
    unit=$1 form=$2 driver=$3
    shift 3
    case $driver in */*) ;; *) driver=$fixtures/c/$driver.c ;; esac
    {
        printf '#define main package_main\n'
        cat "$unit.$form.c"
        printf '#undef main\n'
        cat "$unit.names"
        while [ "$#" -gt 0 ] && [ "$1" != -- ]; do printf '#define %s %s\n' "${1%%=*}" "${1#*=}"; shift; done
        [ "$#" -eq 0 ] || shift
        cat "$driver"
    } > "$unit.$form.unit.c"
    # The two variables hold flags.
    # shellcheck disable=SC2086
    "$text_cc" ${flags:-$strict -O2 $checks} "$@" "$unit.$form.unit.c" -o "$unit.$form" > "$log/cc" 2>&1 || {
        cat "$log/cc" >&2
        echo "$0: the C compiler refuses $unit.$form with $driver.c" >&2
        exit 1
    }
}
# Compile the C of a program as it is, with its own main.
alone() { # NAME checked|release [FLAG ...]
    unit=$1 form=$2
    shift 2
    # shellcheck disable=SC2086
    "$text_cc" ${flags:-$strict -O2 $checks} "$@" "$unit.$form.c" -o "$unit.$form" > "$log/cc" 2>&1 || {
        cat "$log/cc" >&2
        echo "$0: the C compiler refuses $unit.$form" >&2
        exit 1
    }
}
# Run a program, with a time limit. LIMIT is for a busy machine.
execute() { # OUTPUT FILE ARGUMENT ...
    to=$1
    shift
    status=0
    perl -e 'alarm shift; exec @ARGV or exit 127' "${LIMIT:-300}" "$@" > "$to.out" 2> "$to.err" || status=$?
}
# Run a program and record its status and both outputs.
runs() { # FILE ARGUMENT ...
    step=$((step+1))
    execute "$log/$step" "$@"
    printf 'run %s %s %s\n' "$step" "$status" "$*" >> "$log/index"
}
# Run two programs that have to do the same. The first is recorded.
alike() { # FILE OTHER ARGUMENT ...
    first=$1 second=$2
    shift 2
    execute "$log/second" "$second" "$@"
    other_status=$status
    runs "$first" "$@"
    [ "$status" = "$other_status" ] && cmp -s "$log/$step.out" "$log/second.out" && cmp -s "$log/$step.err" "$log/second.err" ||
        note "MISMATCH: $second does something else, with status $other_status"
}
# The last run has to end with the fault of a class at a text of the source,
# the first one or the one with a number.
faulted() { # NAME CLASS TEXT [NUMBER]
    path=$(source_of "$1")
    at=$(TEXT=$3 awk -v number="${4:-1}" 'BEGIN { RS = "\001" } { text = ENVIRON["TEXT"]; from = 0
        while (number-- > 0) { step = index(substr($0, from + 1), text); if (step == 0) exit 1; from += step }
        print from - 1 ".." from - 1 + length(text) }' "$1/$path") ||
        { echo "$0: no $3 in $1" >&2; exit 1; }
    case $(cat "$log/$step.err") in
        *".$2.1 $path:$at") ;;
        *) note "MISMATCH: no $2 fault at $at, which is $3" ;;
    esac
}
# Give a program many cases at once. Its output has to be the expected text.
agrees() { # FILE CASES EXPECTED
    execute "$log/agrees" "$1" < "$2"
    if [ "$status" != 0 ]; then note "MISMATCH: $1 ended with status $status: $(head -3 "$log/agrees.err" | tr '\n' ' ')"
    elif cmp -s "$log/agrees.out" "$3"; then note "$1: $(wc -l < "$3" | tr -d ' ') cases as expected"
    else note "MISMATCH: $1 has another result in line $(cmp "$log/agrees.out" "$3" | sed 's/.* line //')"; fi
}
# The output of a command has to be an expected text, too long to record.
prints() { # EXPECTED WHAT COMMAND ...
    expected=$1 what=$2
    shift 2
    execute "$log/prints" "$@"
    if [ "$status" != 0 ]; then note "MISMATCH: $what ended with status $status: $(head -3 "$log/prints.err" | cut -c1-200 | tr '\n' ' ')"
    elif cmp -s "$log/prints.out" "$expected"; then note "$what: $(wc -l < "$expected" | tr -d ' ') lines as expected"
    else note "MISMATCH: $what has another line $(cmp "$log/prints.out" "$expected" | sed 's/.* line //')"; fi
}
# The C of a program with other text in the place of every TEXT.
swap() { # NAME checked|release NEW_NAME TEXT NEW_TEXT
    FROM=$4 TO=$5 awk 'BEGIN { from = ENVIRON["FROM"]; to = ENVIRON["TO"] }
        { out = ""; while ((at = index($0, from)) > 0) { out = out substr($0, 1, at - 1) to; $0 = substr($0, at + length(from)); n++ } print out $0 }
        END { exit n == 0 }' "$1.$2.c" > swapped || { echo "$0: no $4 in the $2 C of $1" >&2; exit 1; }
    mv swapped "$3.$2.c"
    [ "$1" = "$3" ] || cp "$1.names" "$3.names"
}
# A program from the text of another one, with other text in the place of
# every TEXT. It keeps the name of the package.
variant() { # NAME NEW_NAME TEXT NEW_TEXT
    path=$(source_of "$1")
    if [ "$1" != "$2" ]; then
        mkdir -p "$2/src"
        cp "$1/Kamotsu.toml" "$2/"
        cp "$1"/src/*.mkt "$2/src/"
    fi
    grep -F -e "$3" "$2/$path" > /dev/null || { echo "$0: no $3 in $1" >&2; exit 1; }
    edit "$2/$path" "$3" "$4"
}
# The bytes that the last run wrote, as numbers.
octets() {
    od -An -tu1 "$log/$step.out" | tr -s ' \n' ' ' | sed 's/^ //; s/ $//' > "$log/octets"
    mv "$log/octets" "$log/$step.out"
}
# Replace TEXT where it stands first. It can have line breaks.
first() { # FILE TEXT NEW_TEXT
    FROM=$2 TO=$3 awk 'BEGIN { RS = "\001"; from = ENVIRON["FROM"]; to = ENVIRON["TO"] }
        { at = index($0, from); if (at == 0) exit 1; printf "%s%s%s", substr($0, 1, at - 1), to, substr($0, at + length(from)) }' "$1" > "$log/first" ||
        { echo "$0: the text is not there in $1: $2" >&2; exit 1; }
    cat "$log/first" > "$1"
}
# Source text whose functions get the precondition `false`.
open_domain() {
    awk '/^(pub )?fn / && !/^fn main\(/ { sub(/^pub /, ""); if (/[{}]$/) sub(/ \{/, " requires false {"); else $0 = $0 "\n    requires false" } { print }'
}
# The lines of a file from one that begins with FROM up to one that begins
# with TO, which is not included.
between() { # FILE FROM TO
    FROM=$2 TO=$3 awk 'index($0, ENVIRON["FROM"]) == 1 { on = 1 } on && index($0, ENVIRON["TO"]) == 1 { exit } on { print }' "$1"
}
