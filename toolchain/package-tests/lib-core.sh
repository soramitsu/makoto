# Core of a package without its proofs, for the parts that look at the program
# or its goals, or run programs that have unproved assertions. The programs
# are those of this repository, compiled with $seed: the front end, the
# generator of the obligations and the interpreter.
. "$here/lib.sh"
make_kept front env KEEP="$keep/front.new" sh -c 'sh toolchain/front/check.sh "$1" makotoc && mv "$KEEP" "${KEEP%.new}"' - "$seed"
# The standard library as the package tool carries it, see recipe/archive.sh:
# its packages keep their modules under one flat name.
standard=$log/std
mkdir "$standard"
cp "$root"/std/*.mkt "$root"/std/text/src/*.mkt "$root"/std/collections/src/*.mkt "$root"/std/uint/src/*.mkt "$root"/std/bigint/src/*.mkt "$standard/"
# The Core of a package that the front end accepts.
core() { # PACKAGE FILE
    "$keep/front/makotoc" emit-core --std "$standard" "$1" > "$2" 2> "$log/front" ||
        { cat "$log/front" >&2; echo "$0: the front end refuses $1" >&2; exit 1; }
}
# An obligation of a program, the text of its goals and its definitions.
core_goals() { # CORE FORM ...
    goals_core=$1
    shift
    make_kept obligations env KEEP="$keep/obligations.new" sh -c 'sh toolchain/obligations/check.sh "$1" programs && mv "$KEEP" "${KEEP%.new}"' - "$seed"
    "$keep/obligations/core-obligations" "$@" "$goals_core"
}
# The number of an obligation in the list, and the statement of its goal.
goal_name() { # CORE ID
    core_goals "$1" --digests | ID=$2 awk '$2 == ENVIRON["ID"] { print $1 }'
}
statement() { # CORE ID
    core_goals "$1" --goals | awk -v name="$(goal_name "$1" "$2")" '
        $1 == "def" { on = $2 == name; next }
        $1 == "end" { on = 0 }
        on && $0 != "" { sub(/^  /, ""); print }'
}
# The interpreter: core-run run|test FILE OPTION ...
interpret() {
    make_kept core-run sh toolchain/interp/build.sh "$seed" "$keep/core-run"
    "$keep/core-run" "$@"
}
