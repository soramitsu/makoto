# Shared by the parts in this directory. check.sh sets the variables.
#   root   the repository       here   this directory
#   tool   kamotsu              makotoc   the compiler driver beside it
#   seed   the compiler for programs in Makoto that a part compares with
#   reader a kamotsu of language 0.1 from KAMOTSU_01, or nothing
#   elan   the installation of Lean, which is hidden from the tool otherwise
#   keep   programs of this repository that several parts use, see lib-core.sh
# Variables of the helpers that a part could use too begin with their name.
# A part starts with `. "$here/lib.sh"` and works in the empty directory $work.
# shellcheck shell=sh
# shellcheck disable=SC2154
. "$tests/lib.sh"
# The time that Lean gets for one goal. A host with much other work needs more
# than the 120 seconds, and a stop by the clock says nothing about the goal.
export SANIWA_PRODUCER_SECONDS="${SANIWA_PRODUCER_SECONDS:-1800}"
case "$tool" in
    *.exe)
        makotoc=${tool%/*}/makotoc.exe
        # Git Bash and the native tools spell the same directories differently.
        case $(uname -s) in MINGW*|MSYS*|CYGWIN*)
            native_work=$(cygpath -m -- "$work")
            native_home=$(cygpath -m -- "$HOME")
            printf 'native\t%s\t%s\n' "$native_work" "$native_home" >> "$log/index" ;;
        esac ;;
    *) makotoc=${tool%/*}/makotoc ;;
esac
fixtures=$here/fixtures

# A note is one line of the index, whatever it quotes.
note() { printf 'note %s\n' "$(printf '%s' "$*" | tr '\n' ' ')" >> "$log/index"; }
# End a part that this host cannot run. It does not count as passed.
skip() { echo "$*" > "$log/skipped"; exit 77; }
# For a part whose programs import a module of the library that has grown since
# the transcripts were recorded, see library.sed.
grown() { : > "$log/grown"; }
# A check of the part itself, for what a transcript cannot show.
must() { "$@" || { echo "$0: failed: $*" >&2; exit 1; }; }

# Link an allocation probe against emitted C. On Windows the runtime opens
# standard streams in text mode. Use the same binary streams as cgen/check.sh.
compile_probe() { # PROGRAM ARGUMENT ...
    probe_name=$1
    shift
    case $(uname -s) in
        MINGW*|MSYS*|CYGWIN*)
            "${WINDOWS_CC:-clang}" -std=c11 -O2 -D_CRT_SECURE_NO_WARNINGS -fuse-ld=lld \
                "$@" "$(cygpath -m -- "$root/crates/makoto-cgen/tests/support/streams.c")" -o "$probe_name.exe" ;;
        *) cc -std=c11 -O2 "$@" -o "$probe_name" ;;
    esac
}

# The digest of a file for a use, as the certificate names it
# (kotowari/05 section 11.5), without its prefix.
digest_of() { # USE FILE
    { printf 'makoto.%s.v1\0' "$1"; cat "$2"; } | sha
}
# Whether a refused release left nothing behind.
unpublished() { must test ! -e "$1/target/release"; }

# Run a command that makes $keep/NAME, unless another part did.
make_kept() { # NAME COMMAND ...
    want=$1
    shift
    until mkdir "$keep/$want.lock" 2> /dev/null; do
        # A part that was stopped leaves its lock behind.
        owner=$(cat "$keep/$want.lock/owner" 2> /dev/null) || owner=
        [ -z "$owner" ] || kill -0 "$owner" 2> /dev/null || rm -rf "$keep/$want.lock"
        sleep 1
    done
    echo $$ > "$keep/$want.lock/owner"
    status=0
    [ -e "$keep/$want" ] || (
        cd "$root" || exit 1
        case $(uname -s) in
            MINGW*|MSYS*|CYGWIN*) export CC="${CC:-$root/toolchain/host/windows/cc}" ;;
        esac
        OPTIMIZE=${OPTIMIZE:--O1} "$@"
    ) > "$log/make" 2>&1 || status=$?
    rm -rf "$keep/$want.lock"
    [ "$status" = 0 ] || { cat "$log/make" >&2; echo "$0: cannot build $want" >&2; exit 1; }
}

# Copy the sources of a package: manifest, policy, lock, src/ and proofs/.
copy() { # FROM TO
    mkdir -p "$2"
    for copy_part in Kamotsu.toml Kotowari.toml Kamotsu.lock src proofs; do
        [ ! -e "$1/$copy_part" ] || cp -R "$1/$copy_part" "$2/"
    done
}
# Replace TEXT, which has to be there exactly once. It can have line breaks.
once() { # FILE TEXT NEW_TEXT
    FROM=$2 TO=$3 awk 'BEGIN { RS = "\001"; from = ENVIRON["FROM"]; to = ENVIRON["TO"] }
        { at = index($0, from)
          if (at == 0 || index(substr($0, at + 1), from) > 0) exit 1
          printf "%s%s%s", substr($0, 1, at - 1), to, substr($0, at + length(from)) }' "$1" > "$log/once" ||
        { echo "$0: the text is not there exactly once in $1: $2" >&2; exit 1; }
    cat "$log/once" > "$1"
}

# Run a program that is not the tool, as a step.
other() { # PROGRAM ARGUMENT ...
    kamotsu=$tool
    tool=$1
    shift
    run "$@"
    tool=$kamotsu
}
# Run a built program and note its status. Its outputs are recorded.
# From here on the tool finds no program by its name.
without_path() { # EMPTY_OR_ABSENT_DIRECTORY
    printf '#!/bin/sh\nPATH=%s\nexport PATH\nexec "%s" "$@"\n' "$1" "$tool" > "$log/bare"
    chmod +x "$log/bare"
    tool=$log/bare
}
program() { # FILE ARGUMENT ...
    note "$*"
    other "$@"
}

# Keep of the JSON records of the last step what a test looks at: a line for
# each diagnostic, each obligation that is not proved, and the counts.
brief() {
    awk -v every="${1:-}" -f "$here/records.awk" "$log/$step.out" > "$log/brief"
    mv "$log/brief" "$log/$step.out"
}
# The same for a run whose records go to standard error.
brief_err() {
    awk -v every="${1:-}" -f "$here/records.awk" "$log/$step.err" > "$log/brief"
    mv "$log/brief" "$log/$step.err"
}
# Every structural character of a JSON file on a line of its own.
split() {
    sed 's/[][{},:"\\]/\
&\
/g' "$1"
}
# Every scalar of a JSON file with its path, see flat.awk.
flat() { split "$1" | awk -f "$here/flat.awk"; }
# Edit a JSON file in place, see graft.awk.
graft() { # FILE EDITS
    split "$1" | OPS=$2 awk -f "$here/graft.awk" > "$log/graft" || { echo "$0: cannot edit $1" >&2; exit 1; }
    cat "$log/graft" > "$1"
}
# Record text that a filter made, under a name. It runs at the end of a pipe
# too, where the count of the steps would be lost, so it has numbers of its own.
record() { # NAME < TEXT
    cat > "$log/record"
    record_step=$((1000000 + $(wc -l < "$log/index")))
    mv "$log/record" "$log/$record_step.out"
    printf 'show %s %s\n' "$record_step" "$1" >> "$log/index"
}
# The directory of the published release, whose name is its generation.
released() { # PACKAGE
    if [ -d "$1/target/release" ]; then (cd "$1/target/release" && pwd -P); return; fi
    # Windows publishes a file. Compare its bytes too, since read can lose
    # NULs and would not tell us about a second line.
    [ -f "$1/target/release" ] || return 1
    IFS= read -r released_id < "$1/target/release" || return 1
    case $released_id in *[!0123456789abcdef]*) return 1 ;; esac
    [ "${#released_id}" = 64 ] || return 1
    printf '%s\n' "$released_id" | cmp -s - "$1/target/release" || return 1
    [ -d "$1/target/releases/$released_id" ] || return 1
    printf '%s\n' "$1/target/releases/$released_id"
}
# Call after each build. Keep using the link where there is one. For a
# pointer, record the exact operands of this generation for transcript.awk.
release_files() { # NAME [library]
    release_tree=$(released .) || { echo "$0: no valid release of $1" >&2; return 1; }
    release_dir=target/release
    release_suffix=
    if [ ! -d target/release ]; then
        release_dir=${release_tree#./}
        [ "${2:-}" = library ] || release_suffix=.exe
    fi
    release_artifact=$release_dir/$1$release_suffix
    release_certificate=$release_dir/$1.ofuda
    release_evidence=$release_dir/$1.evidence
    if [ "$release_dir" != target/release ]; then
        release_pwd=$PWD
        if [ -n "${native_work:-}" ]; then release_pwd=$(cygpath -m -- "$PWD"); fi
        printf 'release %s\t%s\t%s\t%s\t%s\n' "$step" "$release_artifact" "$release_certificate" "$1" "$release_pwd" >> "$log/index"
    fi
}
# Release the package of this directory under verifier-policy.toml, verify it,
# and build it again from the lock alone. Program, certificate, evidence and
# lock have to be the same. The transcript keeps the intrinsics.
release_twice() { # NAME
    json build --release --unreviewed
    brief
    release_files "$1"
    json verify --unreviewed --policy verifier-policy.toml "$release_certificate" "$release_artifact"
    brief
    flat "$release_certificate" | grep -E '^\.(intrinsics\[[0-9]+\]\.name|assumptions)' | record "$release_certificate"
    rm -rf ../first
    mkdir ../first
    cp Kamotsu.lock ../first/
    cp -R "$release_tree/." ../first/release
    rm -rf target
    json build --release --unreviewed --locked
    brief
    release_files "$1"
    must cmp Kamotsu.lock ../first/Kamotsu.lock
    must diff -r "$release_tree" ../first/release
    note 'The rebuilt release and the lock are the same'
}
# A verifier policy that allows some capabilities.
policy() { # FILE CAPABILITY ...
    policy_file=$1
    shift
    policy_list=
    for policy_one do policy_list="$policy_list, \"$policy_one\""; done
    printf '[capabilities]\nallow = [%s]\n' "${policy_list#, }" > "$policy_file"
}

# The place of an obligation in a certificate, and the digest of its evidence.
index_of() { # CERTIFICATE ID
    flat "$1" | ID="\"$2\"" awk 'substr($0, length($1) + 2) == ENVIRON["ID"] && match($1, /^\.obligations\[[0-9]+\]\.id$/) { print substr($1, 14, RLENGTH - 17) }'
}
evidence_of() { # CERTIFICATE ID
    flat "$1" | sed -n "s/^\\.obligations\\[$(index_of "$1" "$2")\\]\\.evidence \"sha256:\\(.*\\)\"\$/\\1/p"
}
# Give an obligation of a certificate other evidence. The bundle beside it
# keeps exactly the objects that the certificate names, and the digests are
# right, so only the content can be refused.
present() { # CERTIFICATE ID EVIDENCE
    before=$(evidence_of "$1" "$2")
    must test -f "${1%.ofuda}.evidence/$before"
    after=$(digest_of evidence "$3")
    must test "$after" != "$before"
    cp "$3" "${1%.ofuda}.evidence/$after"
    graft "$1" "set .obligations[$(index_of "$1" "$2")].evidence \"sha256:$after\""
    flat "$1" | grep -q "^\.obligations\[[0-9]*\]\.evidence \"sha256:$before\"\$" || rm "${1%.ofuda}.evidence/$before"
}

# What a test of the services profile expects of a package. The transcript
# has the outcome, and a note names the line that the source marks with
# `// <- WHAT`.
marked() { # PACKAGE WHAT
    at=$(grep -n "// <- $2" "$1/src/main.mkt" | cut -d: -f1)
    case "$at" in ''|*[!0-9]*) echo "$0: not one mark for $2 in $1" >&2; exit 1 ;; esac
    note "$2 is marked in line $at"
}
# The front end refuses it, and a release does not appear.
refused() { # PACKAGE
    run --package "$1" check
    json --package "$1" build --release --unreviewed
    brief
    unpublished "$1"
}
# `prove` with the goals that stay open, and the refused release.
open_goals() { # PACKAGE
    json --package "$1" prove
    brief
    cite "$1"
    json --package "$1" build --release --unreviewed
    brief
    unpublished "$1"
}
# `check` has nothing to say and every goal is proved.
accepted() { # PACKAGE
    json --package "$1" check
    brief
    json --package "$1" prove
    brief
}
# An edit of the program in $pkg, which the transcript names on one line.
change() { # TEXT NEW_TEXT
    once "$pkg/${changing:-src/main.mkt}" "$1" "$2"
    note "with $(printf '%s' "$2" | tr '\n' ' ' | tr -s ' ')"
}

# The source lines of the goals that the last step left open.
cite() { # PACKAGE
    grep '^open ' "$log/$step.out" | while IFS= read -r goal; do
        at=${goal##* at }
        at=${at%%: *}
        path=${at%%:*} at=${at#*:}
        # An inherited contract can point into the standard library, as
        # with the Ord::cmp postcondition in the sorted package.
        source_file=$1/$path
        case $path in
            src/*.spec.mkt) [ -f "$source_file" ] || source_file=$root/std/${path#src/} ;;
        esac
        must test -f "$source_file"
        echo "$path:${at%%:*} $(sed -n "${at%%:*}p" "$source_file" | sed 's/^ *//')"
    done | record 'the lines of the open goals'
}
# `prove --native-proofs --item` for one item. The outcome says how many goals
# it has.
item() { # PACKAGE ITEM
    json --package "$1" prove --native-proofs --item "$2"
    brief
}

free_port() {
    port=$((20000 + $$ % 20000))
    while netstat -an | grep -Eq "[.:]$port .*LISTEN"; do port=$((port + 1)); done
}
# Use the same host operations on every platform, including half-close.
tcp_peer() {
    language=0.2.0 profile=makoto-linear/4 package "$work/peer" tcp_peer -
    printf '\n[capabilities]\nenv = true\nio = true\nalloc = true\nnet = true\ntime = true\n' >> "$work/peer/Kamotsu.toml"
    cp "$fixtures/tcp_peer.mkt" "$work/peer/src/main.mkt"
    "$tool" --package "$work/peer" build > "$log/peer-build" 2>&1 || { cat "$log/peer-build" >&2; exit 1; }
    tcp=$work/peer/target/debug/tcp_peer
    case "$tool" in *.exe) tcp=$tcp.exe ;; esac
    port=$("$tcp" 0)
}
# Keep one listener for both executions of the same program. Windows
# reserves the address for a while after a connection closes.
listen_peer() { # BYTE_OR_EMPTY ...
    : > "$log/listener"
    "$tcp" "$port" "$@" > "$log/peer" 2> "$log/listener" &
    peer=$!
    trap 'kill "$peer" 2>/dev/null || :' EXIT
    tries=0
    until grep -qx ready "$log/listener"; do
        tries=$((tries + 1))
        [ "$tries" -lt 600 ] && kill -0 "$peer" 2>/dev/null || { cat "$log/listener" >&2; echo "$0: no peer on port $port" >&2; exit 1; }
        sleep 0.1
    done
}
connect() { # PROGRAM ARGUMENT ...
    status=0
    "$@" > "$log/child" 2>&1 || status=$?
    must test ! -s "$log/child"
    note "the program ended with $status"
}
finish_peer() {
    wait "$peer" || { echo "$0: the peer failed" >&2; exit 1; }
    trap - EXIT
    must test ! -s "$log/peer"
}
# The identity and digest of each goal of a package, in the order of the names.
package_goals() { # PACKAGE
    "$makotoc" --message-format json obligations "$1" > "$log/goals" 2>&1 || { echo "$0: no goals of $1" >&2; exit 1; }
    sed -n 's/.*"goal":"\([^"]*\)","id":"\([^"]*\)","kind":"obligation".*/\2 \1/p' "$log/goals" | sort
}
# The same from its lock, with the proof or `-`.
entries() { # PACKAGE
    awk '/^\[\[/ { on = $0 == "[[obligation]]"; if (on) n++ }
        on && $2 == "=" { value[n, $1] = $3; gsub(/"/, "", value[n, $1]) }
        END { for (i = 1; i <= n; i++) print value[i, "id"], value[i, "goal"], ((i, "proof") in value ? value[i, "proof"] : "-") }' "$1/Kamotsu.lock" | sort
}
