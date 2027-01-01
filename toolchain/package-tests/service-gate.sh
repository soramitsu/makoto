# Changes to a certificate of language 0.2 and to the package behind it, each
# refused at its step of the verification (kotowari/09 section 4 and
# kotowari/05 section 11.5). The package has every field that is new in 0.2.
. "$here/lib.sh"
note 'The proof profile of 0.1 is refused before any build step'
copy "$fixtures/services_gate/gate" old
once old/Kamotsu.toml 'proof_profile = "makoto-linear/4"' 'proof_profile = "makoto-linear/3"'
for words in check build 'build --release --unreviewed'; do
    # The words have no blanks.
    # shellcheck disable=SC2086
    run --package old $words
    must test ! -e old/target
done

note 'A release, whose certificate has the fields of 0.2'
copy "$fixtures/services_gate/gate" gate
cd gate
json build --release --unreviewed
brief
release_files gate
certificate=$release_certificate
flat $certificate | grep -E '^\.(toolchain\.(makoto|ukehi_rules)|partial|runtime\.(components\[[0-9]+\]\.id|workers|task_stack_kib|max_handles)|intrinsics\[[0-9]+\]\.name)' | record $certificate
cp $certificate ../certificate
verify() {
    json verify --unreviewed --policy Kotowari.toml "$certificate" "$release_artifact"
    brief
}
verify

changed() { # NOTE EDITS
    note "$1"
    chmod u+w $certificate
    cp ../certificate $certificate
    graft $certificate "$2"
    if cmp -s $certificate ../certificate; then echo "$0: nothing changed" >&2; exit 1; fi
    verify
}
place() { flat ../certificate | sed -n "s/^\\.$1\\[\\([0-9]*\\)\\]$2 \"$3\"\$/\\1/p"; }
other=sha256:1111111111111111111111111111111111111111111111111111111111111111
random=$(place intrinsics '\.name' os_random)
contract=$(flat ../certificate | sed -n "s/^\\.intrinsics\\[$random\\]\\.contract //p")
must test -n "$contract"
changed 'An intrinsic removed' "drop .intrinsics[$random]"
# The list stays in order, so only its content is wrong.
must test -z "$(flat ../certificate | sed -n 's/^\.intrinsics\[[0-9]*\]\.name "\(os_[s-w].*\)"$/\1/p')"
changed 'An intrinsic added' "set .intrinsics[$random] {\"contract\":$contract,\"name\":\"os_random\"},{\"contract\":\"$other\",\"name\":\"os_wipe\"}"
changed 'The digest of a contract' "set .intrinsics[$random].contract \"$other\""
changed 'The digest of a runtime component' "set .runtime.components[0].digest \"$other\""
changed 'A function removed from the partial ones' "drop .partial[$(place partial '' main::draw)]"
cp ../certificate $certificate

note 'The runtime table of the manifest changes after the release'
cp "$release_artifact" ../gate.before
once Kamotsu.toml 'task_stack_kib = 256
' 'task_stack_kib = 512
'
verify
note 'A release with that table, and the program from before'
json build --release --unreviewed
brief
release_files gate
json verify --unreviewed --policy Kotowari.toml "$release_certificate" ../gate.before
brief
# Where the programs differ depends on the C compiler.
sed 's/at offset [0-9][0-9]*/at offset N/' "$log/$step.out" > said
cp said "$log/$step.out"
