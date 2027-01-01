# Shared by the parts of check.sh, which sets tool, work, log and tests.
# Every step is one line in the index. transcript.awk prints them.
# shellcheck shell=sh
set -eu
step=0
: > "$log/index"

note() { printf 'note %s\n' "$*" >> "$log/index"; }

# Run the tool and record its status and both outputs. A difference is a
# failure of the comparison and not of this script.
run() {
    step=$((step+1))
    status=0
    "$tool" "$@" > "$log/$step.out" 2> "$log/$step.err" || status=$?
    printf 'run %s %s %s\n' "$step" "$status" "$*" >> "$log/index"
}
json() { run --message-format json "$@"; }
# Keep the size and the digest of what a step writes to standard output. The
# output itself stays in $log/whole until the next such step.
brief() {
    run "$@"
    cp "$log/$step.out" "$log/whole"
    [ -s "$log/whole" ] || return 0
    printf '(%s lines, %s)\n' "$(wc -l < "$log/whole" | tr -d ' ')" "$(sha < "$log/whole")" > "$log/$step.out"
}
# Whether that output has a text.
has() { if grep -qF -- "$1" "$log/whole"; then note "It has $1"; else note "It has no $1"; fi; }
# Record a file as it is now, or that there is none.
show() {
    step=$((step+1))
    if [ -f "$1" ]; then cp "$1" "$log/$step.out"; printf 'show %s %s\n' "$step" "$1" >> "$log/index"
    else printf 'note no file %s\n' "$1" >> "$log/index"; fi
}
# Record the names of every file below a directory, with links and modes.
tree() {
    step=$((step+1))
    (cd "$1" && find . -name .git -prune -o ! -name . -print | LC_ALL=C sort | while IFS= read -r path; do
        if [ -L "$path" ]; then echo "$path -> $(readlink "$path")"
        elif [ -d "$path" ]; then echo "$path/"
        elif [ -x "$path" ]; then echo "$path*"
        else echo "$path"; fi
    done) > "$log/$step.out"
    printf 'tree %s %s\n' "$step" "$1" >> "$log/index"
}
# The objects in a witness store, and whether a proof report has for each of
# those obligations the digest of its object. The digest names the replay base
# and thus the toolchain, so the report alone does not show an exchange.
witnesses() { # REPORT STORE
    step=$((step+1))
    find "$2" -type f -name evidence | while IFS= read -r path; do
        printf '%s %s\n' "$({ printf 'makoto.evidence.v1\0'; cat "$path"; } | sha)" "$(cat "$path")"
    done | LC_ALL=C sort -t '"' -k 12,12 > "$log/objects"
    awk -F '"' 'NR == FNR {
            if ($2 == "evidence") evidence = $4
            if ($2 == "id") { named[$4] = evidence; if (evidence != "") proved++ }
            next
        }
        {
            split($1, head, " ")
            print substr($0, index($0, "{"))
            if (named[$12] == "sha256:" head[1]) { same++; print "  is the evidence in the report" }
            else print "  is not the evidence in the report"
        }
        END { print same + 0 " of " proved + 0 " proved obligations" }' "$1" "$log/objects" > "$log/$step.out"
    printf 'show %s the evidence of %s\n' "$step" "$1" >> "$log/index"
}
# The value of a text member in the JSON of the last step.
member() { sed -n "s/.*\"$1\":\"\\([^\"]*\\)\".*/\\1/p" "$log/$step.out" | head -1; }
# The approval digest that the last `plan` gave for a command.
approval() {
    sed -n "s/.*\"approvals\":\\[\\([^]]*\\][^]]*\\].*\\)\\],\"edges\".*/\\1/p" "$log/$step.out" |
        awk -v name="\"$1\"" 'BEGIN { RS = "},{" } { split($0, half, "\"commands\":"); if (index(substr(half[2], 1, index(half[2], "]")), name) && match($0, /"approval_digest":"[^"]*/)) print substr($0, RSTART + 19, RLENGTH - 19) }'
}

# Write text to a file and make its directory.
file() { # PATH TEXT
    case "$1" in */*) [ -d "${1%/*}" ] || mkdir -p "${1%/*}" ;; esac
    printf '%s\n' "$2" > "$1"
}
# A package. A module of `-` makes a program. A library has one function, which
# the specification policy refuses in `check`, or with bare=yes no item.
package() { # DIRECTORY NAME MODULE [DEPENDENCY=PATH ...]
    dir=$1 name=$2 module=$3
    shift 3
    mkdir -p "$dir/src"
    {
        printf '[package]\nname = "%s"\nversion = "%s"\nedition = "2027"\n\n' "$name" "${version:-0.1.0}"
        printf '[toolchain]\nmakoto = "%s"\n' "${language:-0.1.0}"
        [ -z "${profile:-}" ] || printf 'proof_profile = "%s"\n' "$profile"
        [ "$module" = - ] || printf '\n[library]\nmodules = ["%s"]\n' "$module"
        [ "$#" -eq 0 ] || printf '\n[dependencies]\n'
        for dep do
            case "$dep" in
                *@*) printf '%s = { registry = "%s", version = "%s" }\n' "${dep%%@*}" "${registry:-example}" "${dep#*@}" ;;
                *) printf '%s = { path = "%s" }\n' "${dep%%=*}" "${dep#*=}" ;;
            esac
        done
    } > "$dir/Kamotsu.toml"
    if [ "$module" = - ]; then printf 'fn main() {}\n' > "$dir/src/main.mkt"
    elif [ -n "${bare:-}" ]; then printf '// %s\n' "$module" > "$dir/src/$module.mkt"
    else printf 'pub fn value() -> u8 { 12 }\n' > "$dir/src/$module.mkt"; fi
}
diamond() { # DIRECTORY MODULE_OF_APP
    package "$1/leaf" leaf word
    package "$1/left" left left leaf=../leaf
    package "$1/right" right right leaf=../leaf
    package "$1/app" app "$2" right=../right left=../left
}

sha() { if command -v sha256sum > /dev/null; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
# The bytes of hexadecimal text.
bytes() {
    # The format is octal escapes.
    # shellcheck disable=SC2059
    printf "$(printf '%s' "$1" | awk '{ d = "0123456789abcdef"
        for (i = 1; i < length($0); i += 2) printf "\\%03o", (index(d, substr($0, i, 1)) - 1) * 16 + index(d, substr($0, i + 1, 1)) - 1 }')"
}
# A generator tool that copies input.txt to src/out.mkt. Its source is
#   (module
#     (import "kamotsu" "read" (func $read (param i32 i32 i32 i32) (result i32)))
#     (import "kamotsu" "write" (func $write (param i32 i32 i32 i32) (result i32)))
#     (memory (export "memory") 1)
#     (data (i32.const 0) "input.txtsrc/out.mkt")
#     (func (export "generate") (local $len i32)
#       (local.set $len (call $read (i32.const 0) (i32.const 9) (i32.const 32) (i32.const 4096)))
#       (if (i32.gt_u (local.get $len) (i32.const 4096)) (then unreachable))
#       (drop (call $write (i32.const 9) (i32.const 11) (i32.const 32) (local.get $len)))))
copier() { # FILE [OUTPUT: 11 BYTES AS HEXADECIMAL TEXT]
    bytes "0061736d01000000010c0260047f7f7f7f017f600000022002076b616d6f74737504726561640000076b616d6f7473750577726974650000030201010503010001071502066d656d6f727902000867656e657261746500020a28012601017f4100410941204180201000210020004180204b0440000b4109410b4120200010011a0b0b1a010041000b14696e7075742e747874${2:-7372632f6f75742e6d6b74}" > "$1"
}
# The table of a generator with one input and one output.
recipe() { # PACKAGE TOOL INPUT OUTPUT
    printf '\n[generator]\ntool = "%s"\ntool_sha256 = "%s"\ninputs = ["%s"]\ninputs_sha256 = "%s"\noutputs = ["%s"]\n' "$2" "$(sha < "$1/$2")" "$3" \
        "$({ printf 'kamotsu.generator.inputs.v1\0%s\0' "$3"; bytes "$(sha < "$1/$3")"; } | sha)" "$4"
}

# Repositories in $repos whose commits are the same in every run. Each commit
# is described in pins/NAME-VERSION, in the form of a catalog entry.
repos=$work/repos
pins=$work/pins
in_git() { git -c user.name=Test -c user.email=test@example.invalid -c commit.gpgsign=false -c gc.auto=0 -c maintenance.auto=false \
    -c core.hooksPath=/dev/null -c core.autocrlf=false -C "$@"; }
# The digest is that of the bytes `MODE PATH`, 0 and the SHA-256 of the file,
# for every tracked file. Few processes are started, because a loaded machine
# takes long for each. No tracked path has a blank.
commit() { # NAME VERSION
    [ -d "$pins" ] || mkdir -p "$pins"
    in_git "$repos/$1" add --all
    GIT_AUTHOR_DATE='1700000000 +0000' GIT_COMMITTER_DATE='1700000000 +0000' in_git "$repos/$1" commit --quiet --allow-empty -m "$2"
    in_git "$repos/$1" ls-files --stage > "$pins/files"
    # shellcheck disable=SC2059
    printf "$(cd "$repos/$1" && awk '{ print $4 }' "$pins/files" | xargs shasum -a 256 | awk '
        FILENAME != "-" { mode[$4] = $1; next }
        { out = mode[$2] " " $2 "\\000"
          for (i = 1; i < 64; i += 2) out = out sprintf("\\%03o", (index(d, substr($1, i, 1)) - 1) * 16 + index(d, substr($1, i + 1, 1)) - 1)
          printf "%s", out }' "$pins/files" d=0123456789abcdef -)" | sha > "$pins/sum"
    read -r _ head < "$repos/$1/.git/HEAD"
    read -r head < "$repos/$1/.git/$head"
    read -r sum < "$pins/sum"
    printf 'url = "https://github.com/example/%s.git"\nrevision = "%s"\nsha256 = "%s"\n' "$1" "$head" "$sum" > "$pins/$1-$2"
}
repository() { # NAME
    mkdir -p "$repos/$1"
    in_git "$repos/$1" init --quiet --object-format=sha1
    in_git "$repos/$1" remote add origin "https://github.com/example/$1.git"
}
# Write a package, or its next version, and commit it.
publish() { # NAME VERSION MODULE [DEPENDENCY ...]
    [ -d "$repos/$1/.git" ] || repository "$1"
    rm -f "${repos:?}/${1:?}/src/"*.mkt
    called=$1 number=$2
    version=$2
    shift 2
    package "$repos/$called" "$called" "$@"
    version=
    file "$repos/$called/README" 'tracked documentation'
    commit "$called" "$number"
}
# The lines of a small file, without a process.
copied() { while IFS= read -r line; do printf '%s\n' "$line"; done < "$1"; }
# A catalog of exact commits, and an index with several versions of a name.
catalog() { # FILE NAME-VERSION ...
    to=$1
    shift
    for pin do printf '[libraries.%s]\n' "${pin%-*}"; copied "$pins/$pin"; printf '\n'; done > "$to"
}
index() { # FILE NAME-VERSION ...
    to=$1
    shift
    {
        printf 'format = 1\nregistry = "example"\n'
        for pin do printf '\n[[packages]]\nname = "%s"\nversion = "%s"\n' "${pin%-*}" "${pin##*-}"; copied "$pins/$pin"; done
    } > "$to"
}
# Replace text in a file. The text to replace has no newline.
edit() { # FILE FROM TO
    FROM=$2 TO=$3 awk 'BEGIN { from = ENVIRON["FROM"]; to = ENVIRON["TO"] }
        { out = ""; while ((at = index($0, from)) > 0) { out = out substr($0, 1, at - 1) to; $0 = substr($0, at + length(from)) } print out $0 }' "$1" > "$work/edited"
    cat "$work/edited" > "$1"
    rm -f "$work/edited"
}
# The arguments for a reviewed index. They hold no blanks.
reviewed() { echo "--index $1 --expect-index $("$tool" registry digest "$1")"; }
