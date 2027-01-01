# Packages that the checker in the tool itself proves, with Lean hidden.
. "$here/lib.sh"
export KAMOTSU_JOBS=1
# A library with one module, whose source is standard input.
one_module() { # DIRECTORY NAME [PROFILE]
    mkdir -p "$1/src"
    {
        printf "[package]\nname='%s'\nversion='0.1.0'\nedition='2027'\n[toolchain]\nmakoto='0.2.0'\n" "$2"
        [ -z "${3:-}" ] || printf "proof_profile='%s'\n" "$3"
        printf "[library]\nmodules=['window']\n"
    } > "$1/Kamotsu.toml"
    cat > "$1/src/window.mkt"
}
# Replace every TEXT.
every() { # FILE TEXT NEW_TEXT
    FROM=$2 TO=$3 awk '{ out = ""
        while ((at = index($0, ENVIRON["FROM"])) > 0) { out = out substr($0, 1, at - 1) ENVIRON["TO"]; $0 = substr($0, at + length(ENVIRON["FROM"])); hits++ }
        print out $0 } END { exit !hits }' "$1" > "$log/every" || { echo "$0: the text is not in $1: $2" >&2; exit 1; }
    cat "$log/every" > "$1"
}
# What `proof-coverage` says: the counts, and for each goal its identity,
# class, whether it was replayed, the translation, the profile of its
# evidence and its digest. `rows` keeps the goals for the part.
coverage() { # PACKAGE
    json --package "$1" proof-coverage
    grep '"kind":"proof-coverage"' "$log/$step.out" > "$log/coverage" || { : > rows; brief; return 0; }
    flat "$log/coverage" > "$log/flat"
    awk 'function at(name) { return (i, name) in value ? value[i, name] : "-" }
        /^\.obligations\[[0-9]+\]\./ {
            path = $1; i = path; sub(/^\.obligations\[/, "", i); sub(/\].*/, "", i); sub(/^\.obligations\[[0-9]+\]\./, "", path)
            text = substr($0, length($1) + 2); gsub(/"/, "", text)
            value[i, path] = text; if (i + 1 > n) n = i + 1 }
        END { for (i = 0; i < n; i++) {
            digest = at("goal_digest"); sub(/^sha256:/, "", digest)
            modular = at("modular_goal_digest"); sub(/^sha256:/, "", modular)
            print at("id"), at("class"), (at("replayed") == "true" ? "replayed" : "open"), at("translation"), at("evidence_profile"), digest,
                modular, at("test_reduction.visits"), at("open_reason") } }' "$log/flat" > rows
    {
        grep -v '"kind":"proof-coverage"' "$log/$step.out" | awk -f "$here/records.awk"
        grep -E '^\.(profile|total|open|replayed|definition_admission_error) ' "$log/flat"
        sed 's/\( -\)*$//' rows
    } > "$log/brief"
    mv "$log/brief" "$log/$step.out"
}
total() { sed -n 's/^\.total //p' "$log/$step.out"; }
# The open goals of the last coverage.
open_rows() { awk '$3 == "open" { print $1 }' rows; }

# A release, which sets `out`, `certificate` and `artifact`. It is verified,
# and built again from the lock in the same place with the same bytes.
native_release() { # PACKAGE NAME
    released_from=$1
    json --package "$1" build --release --unreviewed --native-proofs
    brief
    out=$(released "$1") certificate=$out/$2.ofuda artifact=$out/$2
    flat "$certificate" > "$log/flat"
    grep -E '^\.(assumptions|codegen\.(evidence_kind|recipe\.id|target)|toolchain\.(saniwa_profile|ukehi_rules|kernel\.(name|version)))' "$log/flat" |
        sed 's/^\(\.codegen\.target \)".*"$/\1"HOST"/' | record 'the certificate'
    verify_release
    rm -rf "$log/first"
    cp -R "$out" "$log/first"
    cp "$1/Kamotsu.lock" "$log/first.lock"
    json --package "$1" build --release --unreviewed --locked
    brief
    must test "$(released "$1")" = "$out"
    must diff -r "$out" "$log/first"
    must cmp "$1/Kamotsu.lock" "$log/first.lock"
    note 'the locked release has the same bytes'
}
verify_release() {
    json --package "$released_from" verify --unreviewed "$certificate" "$artifact" "$@"
    brief
}
# The verifier looks at changed evidence. Every digest that refers to it is
# right. Afterwards the release is as it was.
with_evidence() { # NOTE ID EDITS
    note "$1"
    rm -rf "$log/whole"
    cp -R "$out" "$log/whole"
    cp "$out/${certificate##*/}" "$log/certificate"
    evidence_file=$log/object
    cp "${certificate%.ofuda}.evidence/$(evidence_of "$certificate" "$2")" "$evidence_file"
    graft "$evidence_file" "$3"
    present "$certificate" "$2" "$evidence_file"
    verify_release
    rm -rf "$out"
    cp -R "$log/whole" "$out"
}
# Look at the evidence of a goal: every line has to be there.
evidence_has() { # ID LINE ...
    flat "${certificate%.ofuda}.evidence/$(evidence_of "$certificate" "$1")" > "$log/evidence"
    evidence_id=$1
    shift
    for evidence_line do must grep -qxF "$evidence_line" "$log/evidence"; done
    note "the evidence of $evidence_id has $*"
}
# With the weights of the first branch zero.
without_weights() { # ID
    flat "${certificate%.ofuda}.evidence/$(evidence_of "$certificate" "$1")" > "$log/evidence"
    must grep -q '^\.weights\[0\]\[[0-9]*\] [1-9]' "$log/evidence"
    with_evidence "$1 with weights of zero" "$1" "$(sed -n 's/^\(\.weights\[0\]\[[0-9]*\]\) .*/set \1 0/p' "$log/evidence")"
}
# The compiler and a release refuse a package for its open goals.
stays_open() { # PACKAGE
    json --package "$1" check
    brief
    json --package "$1" build --release --unreviewed --native-proofs
    brief
    unpublished "$1"
}

# An example without its program is a source library of its other modules.
as_library() { # PACKAGE MODULE ...
    rm "$1/src/main.mkt"
    library_of=$1
    shift
    library_list=
    for library_module do library_list="$library_list, \"$library_module\""; done
    printf '\n[library]\nmodules = [%s]\n' "${library_list#, }" >> "$library_of/Kamotsu.toml"
}
# Every goal of the example is proved as it ships, and its modules are
# released as a library.
example_library() { # EXAMPLE MODULE ...
    copy "$root/examples/$1" "$1"
    coverage "$1"
    json --package "$1" check
    brief
    as_library "$@"
    native_release "$1" "$1"
}
# The example as it ships, released as a program of this host.
example_program() { # EXAMPLE
    note "$1"
    copy "$root/examples/$1" "$1"
    native_release "$1" "$1"
}
# A defect in the example leaves goals open and changes neither the lock nor
# what is published.
example_defect() { # EXAMPLE MODULE TEXT NEW_TEXT
    note "$1 with a defect"
    copy "$root/examples/$1" defect
    once "defect/src/$2.mkt" "$3" "$4"
    cp defect/Kamotsu.lock defect.lock
    stays_open defect
    must cmp defect/Kamotsu.lock defect.lock
}
