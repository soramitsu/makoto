# The whole of libraries/norito as it was released, exported from the pinned
# revisions of three repositories, which are only read.
. "$here/lib-proof.sh"
norito() { # NORITO SHA2 SOURCE_TREE GOALS
    set -- "$3" "$4" "norito $1" "sha2 $2" 'simdutf8 09845600b07faa44e04d6ef9d793fef046bf02f1'
    source_tree=$1 goals=$2
    shift 2
    for pinned do
        git -C "$root/libraries/${pinned% *}" cat-file -e "${pinned#* }^{commit}" 2> /dev/null ||
            skip "because this checkout has no Git object ${pinned#* } of libraries/${pinned% *}"
    done
    [ -n "${LONG:-}" ] || skip "because it proves $goals goals several times; LONG=1 runs it"
    for pinned do
        library=${pinned% *}
        mkdir "$library"
        # The archive is complete before tar reads it.
        git -C "$root/libraries/$library" archive "${pinned#* }" > "$library.tar"
        tar -xf "$library.tar" -C "$library"
        rm "$library.tar"
    done
    json --package norito audit
    must grep -q '"ledger":\[\]' "$log/$step.out"
    brief
    json --package norito proof-coverage
    grep '"kind":"proof-coverage"' "$log/$step.out" > "$log/coverage"
    flat "$log/coverage" > coverage
    grep -E '^\.(source_tree|total|open|replayed|definition_admission_error) ' coverage > "$log/$step.out"
    must grep -qxF ".source_tree \"$source_tree\"" coverage
    must grep -qxF ".total $goals" coverage
    must grep -qxF '.open 0' coverage
    must grep -qxF '.definition_admission_error null' coverage
    json --package norito check
    brief
    native_release norito norito
    verify_release
    without_weights "$(flat "$certificate" | sed -n 's/^\.obligations\[0\]\.id "\(.*\)"$/\1/p')"
    defect frame frame::payload_start 'alignment == 16 { 48 }' 'alignment == 16 { 47 }' 'frame::payload_start#s25.postcondition.2'
    defect text text::write 'copy(&mut out, start,' 'copy(&mut out, at,' 'text::write#s35.postcondition.1'
}
defect() { # MODULE ITEM TEXT NEW_TEXT ID
    note "$3 becomes $4"
    cp "norito/src/$1.mkt" "$1"
    once "norito/src/$1.mkt" "$3" "$4"
    json --package norito prove --native-proofs --item "$2"
    brief
    must grep -qF " $5 at " "$log/$step.out"
    cp "$1" "norito/src/$1.mkt"
}
