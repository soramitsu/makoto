#!/bin/sh
# Check the Windows process hosts with modeled external tools. The Makoto
# checkers and OpenSSL are real. Lean and every Windows program are stand-ins,
# so this proves nothing about a module and nothing about Windows itself.
# CLANG selects a compiler for the checks of the actual service objects.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(dirname "$here")
root=$(CDPATH='' cd -- "$win/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/windows-host.XXXXXXXX")
finished=''
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd -P)
if [ "$#" != 0 ]; then echo "usage: $0" >&2; exit 2; fi
export MAKOTO_WINDOWS_TOOLS="${MAKOTO_WINDOWS_TOOLS:-$tmp/tools}"
build() {
    mkdir -p "$MAKOTO_WINDOWS_TOOLS"
    if [ ! -x "$MAKOTO_WINDOWS_TOOLS/$1" ]; then
        sh "$win/../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
            "$win/$1" "$MAKOTO_WINDOWS_TOOLS/$1" >&2 || return 1
    fi
    printf '%s\n' "$MAKOTO_WINDOWS_TOOLS/$1"
}
cases=${MAKOTO_PE_CASES:-$(build pe_cases)}
histories=${MAKOTO_IO_CASES:-$(build io_cases)}
driver=${MAKOTO_SCHEDULER_CASES:-$(build scheduler_cases)}
MAKOTO_IO_EXPECTATIONS=${MAKOTO_IO_EXPECTATIONS:-$(build io_expectations)}
export MAKOTO_PE_CASES="$cases" MAKOTO_SCHEDULER_CASES="$driver" MAKOTO_IO_EXPECTATIONS
cd "$tmp"

# A host has to refuse the same inputs whichever shell starts it. Bash
# differs from its POSIX mode, which common.sh selects.
shells='sh'
for shell in bash dash; do
    if command -v "$shell" >/dev/null 2>&1; then shells="$shells $shell"; fi
done

# Bash 3.2 would leave with status 0 in the first four cases.
cat >early <<'EOF'
set -eu
win=$1
. "$win/host/common.sh"
unset absent
inner() { echo "$absent"; }
case $2 in
    unset) echo "$absent" ;;
    required) : "${absent:?}" ;;
    syntax) . "$3" ;;
    stop) exit 0 ;;
    prefixed) prefixed 'check failed: ' inner ;;
    worker) jobs=1; pool 1 inner ;;
esac
finished=yes
EOF
echo 'if true; then' >broken
for shell in $shells; do
    for end in unset required syntax stop prefixed worker; do
        if "$shell" ./early "$win" "$end" "$tmp/broken" >partial 2>error; then
            echo "accepted a host command that ended early by $end in $shell" >&2
            exit 1
        fi
    done
    "$shell" ./early "$win" none "$tmp/broken"
done
echo "Refused six early ends of a host command in each of: $shells."

# refuse STATUS LAST-LINE COMMAND... permits earlier lines on stderr.
refuse() {
    wanted=$1 reason=$2 status=0
    shift 2
    "$@" >partial 2>error || status=$?
    if [ "$status" != "$wanted" ] || [ "$(tail -n 1 error)" != "$reason" ]; then
        echo "expected status $wanted and '$reason' from $*, got $status" >&2
        cat error >&2
        exit 1
    fi
}
same() { if [ "$1" != "$2" ]; then echo "expected '$2', got '$1'" >&2; exit 1; fi; }
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }

# A row that jq cannot read must not count as a row without a source.
cat >row <<'EOF'
set -eu
win=$1
. "$win/host/common.sh"
. "$win/host/schedules.sh"
if own_source "$2"; then echo source; else echo checkout; fi
finished=yes
EOF
for shell in $shells; do
    printf '["Model","source",[]]' >job
    same "$("$shell" ./row "$win" job)" source
    printf '["Model",null,[]]' >job
    same "$("$shell" ./row "$win" job)" checkout
    for text in '["Model",null,[]' '["Model",null]' '["Model"]' '["Model",1,[]]' '{"1":null}' '[] []' null ''; do
        printf '%s' "$text" >job
        refuse 1 'invalid JSON in job' "$shell" ./row "$win" job
    done
done
echo 'Refused eight malformed proof rows.'

# A checker consents with the word ok. Its status alone is not an answer.
# A row without a source counts only where the caller allows one.
cat >steps <<'EOF'
set -eu
win=$1
. "$win/host/common.sh"
for part in receipt approval bundles schedules; do . "$win/host/$part.sh"; done
shift
"$@"
finished=yes
EOF
printf '#!/bin/sh\necho no\n' >reluctant
chmod +x reluctant
printf '["Model",null,[]]\n' >rows
printf '{}' >verdict
mkdir -p two exported
: >two/a
: >two/b
# Two members with one name. Both are empty, so that reading them by name
# gives the right bytes twice.
( cd two && zip -q -X ../two.zip a b )
LC_ALL=C tr b a <two.zip >same.zip
nothing=$(shasum -a 256 two/a | cut -d ' ' -f1)
printf '#!/bin/sh\nprintf "%%s" '"'"'[["a",0,"%s"],["a",0,"%s"]]'"'"'\n' "$nothing" "$nothing" >repeating
chmod +x repeating
for shell in $shells; do
    refuse 1 'Windows contributor review differs from the externally approved scope' \
        env MAKOTO_REVIEW_POLICY="$tmp/reluctant" "$shell" ./steps "$win" check_delegation sha256:0
    refuse 2 'compare_targets.sh: error: invalid Windows producer arguments' \
        env MAKOTO_BUILD_IDENTITY="$tmp/reluctant" "$shell" "$win/compare_targets.sh" two
    refuse 1 'Windows archive production failed for two' \
        env MAKOTO_BUNDLE_ZIP="$tmp/reluctant" "$shell" "$win/release_bundle.sh" export exported two two verdict
    "$shell" ./steps "$win" check_sources two rows
    refuse 1 'missing generated proof source for Model' "$shell" ./steps "$win" check_sources two rows every
    printf 0aff >text
    same "$("$shell" ./steps "$win" unhex text | xxd -p)" 0aff
    for text in 0 zz0a 0azz '0a ff' 0A; do
        printf '%s' "$text" >text
        refuse 1 'invalid hexadecimal text' "$shell" ./steps "$win" unhex text
    done
    refuse 1 'mismatched or duplicated Windows ZIP member' \
        env MAKOTO_BUNDLE_READER="$tmp/repeating" "$shell" ./steps "$win" checked_members same.zip "same.$shell"
done
echo 'Refused three silent checkers, a missing source, five wrong hexadecimal texts and a repeated member.'

# checker.sh prints the answer of one checker. The provider scripts use it.
printf '#!/bin/sh\nexit 0\n' >silent
printf '#!/bin/sh\necho partial\necho "wrong input" >&2\nexit 3\n' >failing
printf '#!/bin/sh\nfor value; do printf "<%%s>" "$value"; done\nprintf "\\000\\377"\n' >repeater
chmod +x silent failing repeater
printf '<order><two words><>\000\377' >answer
usage='usage: checker.sh PACKAGE [ARGUMENT...]'
for shell in $shells; do
    host=$win/checker.sh
    env MAKOTO_PROVIDER_CASES="$tmp/repeater" "$shell" "$host" provider_cases order 'two words' '' >partial
    cmp answer partial
    for case in 'silent:invalid Core inputs' 'failing:wrong input'; do
        refuse 1 "${case#*:}" env MAKOTO_PROVIDER_CASES="$tmp/${case%%:*}" "$shell" "$host" provider_cases order
        test ! -s partial
    done
    refuse 2 'checker.sh: error: the following arguments are required: PACKAGE' "$shell" "$host"
    for name in '' unknown host ../image provider_cases/src; do
        refuse 2 "checker.sh: error: argument PACKAGE: invalid choice: '$name'" "$shell" "$host" "$name"
        test "$(head -n 1 error)" = "$usage"
    done
done
echo 'Refused a silent and a failing checker and five names that are no package.'

# The interpreter names the exit status of the program it ran. A stopped
# interpreter differs from that record or leaves none. Octet really returns
# statuses that a shell also uses for signals.
cat >interpreter <<'EOF'
#!/bin/sh
printf '%s\n' '{"kind":"status","component":"Makotoc","message":"front end checked octet (S0; Core id)"}' >&2
printf output
if [ -n "$MODEL_RECORD" ]; then printf '{"kind":"run","unknown_checks":0,"exit_status":%s}\n' "$MODEL_RECORD" >&2; fi
if [ "$MODEL_END" = signal ]; then kill -KILL $$; fi
exit "$MODEL_END"
EOF
chmod +x interpreter
reference() {
    env MODEL_RECORD="$1" MODEL_END="$2" "$shell" "$win/receipt.sh" reference "$tmp/interpreter" "$tmp" id status </dev/null
}
for shell in $shells; do
    for value in 0 1 77 139 255; do
        same "$(reference "$value" "$value")" output
        same "$(cat status)" "$value"
    done
    for end in ':signal' '0:signal' '9:signal' ':0' ':139' '7:0' '0:139' '139:0'; do
        refuse 1 'invalid Windows receipt or interpreter transcript' reference "${end%:*}" "${end#*:}"
    done
done
echo 'Accepted five recorded exit statuses and refused eight stopped or contradicted interpreters.'

# The complete order of Lean calls and every generated source must equal
# the audit issued by the replaced Python host for the same image and Core.
# Compare the staged models with the checkout instead of pinning them here.
mkdir lean
for name in lean leanchecker; do ln -s "$here/lean_model.sh" "lean/$name"; done
export LEAN_MODEL_LOG="$tmp/calls"
echo '{}' >empty
"$cases" empty >images
reader() {
    arch=$1
    shift
    : >calls
    env PATH="$tmp/lean:$PATH" "$@" sh "$win/refine.sh" reader "$arch" --image "image.$arch" \
        --core "$win/projection/example.json" --bound 1 --jobs 1
}
for arch in x86_64 aarch64; do
    jq -j --arg arch "$arch" '.[$arch].imports_0' images | xxd -r -p >"image.$arch"
    reader "$arch" env >report
    printf "$arch checked %s/32 reader batches\n" 8 16 24 32 >expected
    echo "$arch reader translation checked for all byte streams, at most 1 reads, 1 branches, 32 batches" >>expected
    cmp expected report
    while read -r tool first rest; do
        source=${rest% *} source=${source##* }
        case $source in CoreJson.lean) staged=$root/formal/lean/audit/NativeProof/$source ;; *) staged=$win/$source ;; esac
        if [ "$tool" = lean ] && [ -f "$staged" ]; then
            same "${rest##* }" "$(digest "$staged")"
            rest=${rest% *}
        fi
        printf '%s %s %s\n' "$tool" "$first" "$rest"
    done <calls >"log.$arch"
    same "$(grep -c '^lean ' "log.$arch") $(grep -c '^leanchecker ' "log.$arch")" '49 49'
done
same "$(digest log.x86_64)" 88af495199f5abed521ee6ee02892d077e3a071d52035dda499640ca0566e402
same "$(digest log.aarch64)" 8b0ff78e0d1e05aa81f7331b850a7f68a6f0d90ccf1e94ee60aa6074fa035be4
refuse 1 'invalid reader plan or proof inputs' reader x86_64 LEAN_MODEL_OMIT=translation
refuse 1 'Batch3.lean:1:0: error: modeled failure' reader x86_64 LEAN_MODEL_ERROR=Batch3.lean
grep -Fxq 'Batch3 failed Lean checking' error
refuse 1 'leanchecker refused ReaderProof' reader x86_64 LEAN_MODEL_REPLAY=ReaderProof
echo 'Matched 98 modeled Lean calls on each target and refused three failed modules.'

# Verify detached signatures with fresh keys. The policy needs two of the
# three reviewers, and both of the supplied signatures must be valid.
# shellcheck disable=SC1091,SC2154
OPENSSL=$(. "$here/common.sh"; . "$here/approval.sh"; find_openssl; printf '%s' "$ssl"; finished=yes)
export OPENSSL
printf 'reviewed specification' >subject
pin=$({ printf 'makoto.review.v1\0'; cat subject; } | shasum -a 256 | cut -d ' ' -f1)
for name in a b c; do
    "$OPENSSL" genpkey -algorithm ED25519 -out "$name.key"
    "$OPENSSL" pkey -in "$name.key" -pubout -outform DER | tail -c 32 | xxd -p -c 64 >"$name.id"
    "$OPENSSL" pkeyutl -sign -rawin -inkey "$name.key" -in subject -out "$name.sig"
done
printf '[specification]\nreview_attestations = 2\nreviewers = ["ed25519:%s", "ed25519:%s", "ed25519:%s"]\n' \
    "$(cat a.id)" "$(cat b.id)" "$(cat c.id)" >policy.toml
jq -cn --rawfile policy policy.toml \
    '["console","crypto","echo","files","gate","tls"]|map({(.):($policy+"# "+.+"\n")})|add' >policies
signatures() {
    for pair do
        jq -cn --arg pin "$pin" --arg key "$(cat "${pair%:*}.id")" --arg sig "$(xxd -p -c 200 "${pair#*:}.sig")" '{($pin):{($key):$sig}}'
    done | jq -cs 'reduce .[] as $row ({}; .*$row)'
}
approval=$win/approval.sh
record() {
    env MAKOTO_WINDOWS_POLICIES="$(cat policies)" MAKOTO_WINDOWS_SIGNATURES="$1" "$shell" "$approval" record mask subject
}
jq -jr .console policies >console.toml
for shell in $shells; do
    record "$(signatures a:a c:c)" >accepted
    jq -e --arg pin "sha256:$pin" --arg policy "$(digest console.toml)" --rawfile a a.id --rawfile c c.id \
        '.=={subject:$pin,policy_sha256:$policy,required:2,reviewers:([$a,$c]|map(rtrimstr("\n"))|sort)}' accepted >/dev/null
    refuse 1 'invalid signature for trusted reviewer' record "$(signatures a:a c:b)"
    refuse 1 'invalid signature for trusted reviewer' record "$(signatures a:c b:b)"
    refuse 1 'invalid Windows review policy or detached signatures' record "$(signatures a:a)"
    grep -Fxq 'reviewer quorum not met' error
    refuse 1 'production needs independent operator policies and signatures' record ''
done
echo 'Verified two of three Ed25519 reviewers and refused exchanged, foreign and missing signatures.'

# Run the bundle command on one synthetic release in a private checkout,
# whose signature file and policy name the fresh key a. The stand-in for the
# policy reader only shortens the list of archives.
hosts=$tmp/checkout/formal/native/windows reviews=$tmp/checkout/scripts/windows-reviews
mkdir -p "$hosts/host" "$reviews/policies"
cp "$here"/*.sh "$hosts/host/"
cp "$win/release_bundle.sh" "$win/approval.sh" "$hosts/"
cp "$root/scripts/windows-reviews/provider-signatures.json" "$reviews/"
signer=$(cat a.id)
printf '[specification]\nreview_attestations = 1\nreviewers = ["ed25519:%s"]\n' "$signer" >"$reviews/policies/console.toml"
"$OPENSSL" pkey -in a.key -pubout -out "$signer.pem"
# shellcheck disable=SC1091,SC2034
(
    . "$win/review_policy/release.sh"
    work=$tmp ssl=$OPENSSL
    fixture octet 11 1 release
)
MAKOTO_BUNDLE_READER=${MAKOTO_BUNDLE_READER:-$(build bundle_reader)}
policy_reader=${MAKOTO_REVIEW_POLICY:-$(build review_policy)}
export MAKOTO_BUNDLE_READER policy_reader
cat >selected <<'EOF'
#!/bin/sh
if [ "$1" = inventory ]; then printf '["octet"]'; else exec "$policy_reader" "$@"; fi
EOF
chmod +x selected
archive() {
    mkdir "$1"
    ( cd release && zip -q -X "../$1/octet.zip" -@ <names )
}
bundle() { env MAKOTO_REVIEW_POLICY="$tmp/selected" "$shell" "$hosts/release_bundle.sh" aarch64 reviewed --unsigned --inputs "$1"; }
jq -cj .fixture release/request >signatures.json
archive good
# Change one digit in the archive and in the signature file. Both still
# agree, so that only OpenSSL can notice.
signature=$(jq -r .approvals.octet.signature signatures.json)
case $signature in 0*) forged=1${signature#?} ;; *) forged=0${signature#?} ;; esac
printf '%s' "$forged" | xxd -r -p >"release/reviews/$signer.sig"
archive forged
jq -cj --arg forged "$forged" '.approvals.octet.signature=$forged' signatures.json >forged.json
other=$(jq -r .reviewer "$reviews/provider-signatures.json")
sed "s/\"reviewer\":\"$signer\"/&,\"reviewer\":\"$other\"/" signatures.json >hidden.json
sed "s/\"reviewer\":\"$signer\"/\"reviewer\":\"$other\",&/" signatures.json >repeated.json
for file in forged hidden repeated; do
    if cmp -s signatures.json "$file.json"; then echo "unchanged $file signatures" >&2; exit 1; fi
done
own_approval=$approval approval=$hosts/approval.sh
# The policy reader writes the number of reviewers as an integer.
cat >decimal <<'EOF'
#!/bin/sh
"$policy_reader" "$@" >"$0.out" || exit 1
sed 's/"required":2/&.0/' "$0.out"
EOF
chmod +x decimal
for shell in $shells; do
    cp signatures.json "$reviews/signatures.json"
    same "$(bundle good)" 'aarch64 reviewed octet checked 11 witnesses'
    refuse 1 'invalid Windows review policy or detached signatures' bundle forged
    refuse 1 'invalid Windows review policy or detached signatures' record "$(signatures a:a c:c)"
    grep -Fxq 'CI fixture keys cannot authorize a production release' error
    (
        export MAKOTO_REVIEW_POLICY="$tmp/decimal"
        approval=$own_approval
        refuse 1 'invalid review identity or threshold' record "$(signatures a:a c:c)"
    )
    cp forged.json "$reviews/signatures.json"
    refuse 1 'invalid signature for trusted reviewer' bundle forged
    # The last of two equal names is the valid one for the archive. In the
    # other file it would hide a key that no production policy may name.
    cp repeated.json "$reviews/signatures.json"
    refuse 1 'invalid Windows review policy or detached signatures' bundle good
    cp hidden.json "$reviews/signatures.json"
    refuse 1 'invalid Windows review policy or detached signatures' record "$(signatures a:a c:c)"
done
echo "Checked a synthetic archive and refused a forged signature and repeated names in each of: $shells."

# The scope check runs before a compiler exists. Leave it only jq, a hash
# tool and basic utilities. The Makoto policy reader, which the check must
# not use, computes the pin that has to be accepted.
scoped=$tmp/scoped/formal/native/windows files=$tmp/scoped/scripts/windows-reviews
mkdir -p "$scoped" "$tmp/scoped/scripts" basic
cp -R "$hosts/host" "$hosts/approval.sh" "$scoped/"
cp -R "$root/scripts/windows-reviews" "$files"
for name in cat cmp cut dirname jq mkdir mktemp rm sha256sum shasum tr uname; do
    if tool=$(command -v "$name"); then ln -s "$tool" "basic/$name"; fi
done
scope() {
    env -i PATH="$tmp/basic" TMPDIR="$tmp" ${1:+"MAKOTO_WINDOWS_DELEGATED_REVIEW=$1"} \
        "$(command -v "$shell")" "$scoped/approval.sh" scope
}
restore() { cp "$root/scripts/windows-reviews/$1" "$files/$1"; }
differs='Windows contributor review differs from the externally approved scope'
approved=$("$policy_reader" scope "$files")
case $approved in *0) altered=${approved%?}1 ;; *) altered=${approved%?}0 ;; esac
for shell in $shells; do
    same "$(scope "$approved")" ''
    refuse 1 "$differs" scope "$altered"
    refuse 1 'missing MAKOTO_WINDOWS_DELEGATED_REVIEW' scope ''
    for name in console crypto echo files gate tls; do
        # Both readers must agree on escapes, line ends and other scripts.
        printf '# \001\037\177\r\n# "\\\t\303\251\351\233\252\360\237\230\200\r' >>"$files/policies/$name.toml"
        refuse 1 "$differs" scope "$approved"
        scope "$("$policy_reader" scope "$files")"
        restore "policies/$name.toml"
    done
    for name in signatures provider-signatures; do
        file=$files/$name.json
        jq '.approvals|=map_values(.digest|=(if startswith("0") then "1" else "0" end)+.[1:])' "$file" >edited
        cp edited "$file"
        refuse 1 "$differs" scope "$approved"
        scope "$("$policy_reader" scope "$files")"
        restore "$name.json"
        # An ordinary reader would keep the last name and accept the pin.
        jq -c . "$file" | sed 's/"approvals":{/"approvals":{},&/' >edited
        cp edited "$file"
        refuse 1 'duplicate JSON key approvals' scope "$approved"
        jq -c . "$root/scripts/windows-reviews/$name.json" | sed 's/"digest":/"digest":"0",&/' >"$file"
        refuse 1 'duplicate JSON key digest' scope "$approved"
        printf '{' >"$file"
        refuse 1 "invalid JSON in $file" scope "$approved"
        # jq would not see the text after a NUL byte.
        { cat "$root/scripts/windows-reviews/$name.json"; printf '\000text'; } >"$file"
        refuse 1 "invalid JSON in $file" scope "$approved"
        printf '{"reviewer":1}' >"$file"
        refuse 1 "unexpected number or character in $file" scope "$approved"
        restore "$name.json"
    done
    file=$files/policies/tls.toml
    printf '# \377\n' >>"$file"
    refuse 1 "invalid UTF-8 in $file" scope "$approved"
    rm "$file"
    refuse 1 "missing input $file" scope "$approved"
    restore policies/tls.toml
done
echo "Checked the contributor scope without a Makoto program in each of: $shells."

# Run the complete scheduler probe on modeled Windows programs. Check
# their order and refuse each wrong history, file, status and walk result.
printf '{"mode":"files"}' >request
"$MAKOTO_IO_EXPECTATIONS" request >files
printf '{"mode":"histories"}' >request
"$MAKOTO_IO_EXPECTATIONS" request >rows
{ printf '{"files":'; cat files; printf ',"histories":'; cat rows; printf '}'; } >request
"$histories" request >io.json
mkdir -p model/bin
( cd model && "$driver" histories "$tmp/io.json" )
cp files model/files
cp "$here/windows_model.sh" model/bin/model
for name in uname cygpath cmd.exe clang.exe lld-link.exe; do cp model/bin/model "model/bin/$name"; done
export MODEL="$tmp/model"

# The producer builds the checkers on native Windows. Its private copy has
# to hold every package that a checker names, and nothing is written to the
# checkout.
cat >producer <<'EOF'
#!/bin/sh
set -eu
test "$#" = 3
test "$1 $3" = '--package build'
test ! "$2" -ef "$CHECKOUT/${2##*/}"
cd "$2"
name=${PWD##*/}
cmp Kamotsu.toml "$CHECKOUT/$name/Kamotsu.toml"
diff -r src "$CHECKOUT/$name/src"
sed -n 's/.*path = "\([^"]*\)".*/\1/p' Kamotsu.toml >paths
while read -r path; do
    cmp "$path/Kamotsu.toml" "$CHECKOUT/$name/$path/Kamotsu.toml"
    diff -r "$path/src" "$CHECKOUT/$name/$path/src"
done <paths
mkdir -p target/debug
printf '#!/bin/sh\necho %s\n' "$name" >"target/debug/$name$SUFFIX"
chmod +x "target/debug/$name$SUFFIX"
EOF
chmod +x producer
cat >built <<'EOF'
set -eu
win=$1
. "$win/host/common.sh"
shift
for package do check "$work/name" "$package"; cat "$work/name"; done
finished=yes
EOF
packages=$(cd "$win" && for file in */Kamotsu.toml; do echo "${file%/*}"; done)
produced() {
    # shellcheck disable=SC2086
    env $selections PATH="$tmp/model/bin:$PATH" CHECKOUT="$win" SUFFIX=.exe "$@" \
        sh ./built "$win" $packages
}
selections=$(env | sed -n 's/^\(MAKOTO_[A-Z0-9_]*\)=.*/-u \1/p')
same "$(produced KAMOTSU=./producer)" "$packages"
if produced KAMOTSU=false >partial 2>error; then echo 'accepted a failed producer' >&2; exit 1; fi
test ! -s partial
echo "Built $(echo "$packages" | wc -l | tr -d ' ') packages with a modeled Windows producer."

# A POSIX system uses KAMOTSU in the same way. Without it the self-hosted
# driver builds the checker, and the host says that nothing was proved.
here_produced() {
    # shellcheck disable=SC2086
    env $selections CHECKOUT="$win" SUFFIX= "$@"
}
# shellcheck disable=SC2086
same "$(here_produced KAMOTSU=./producer MAKOTO_DRIVER=false sh ./built "$win" $packages 2>error)" "$packages"
if grep -q 'without checking' error; then echo 'KAMOTSU did not build a checker' >&2; exit 1; fi
if here_produced KAMOTSU=false MAKOTO_DRIVER=./driver sh ./built "$win" pe_reader >partial 2>error; then
    echo 'accepted a failed build' >&2
    exit 1
fi
test ! -s partial
cat >driver <<'EOF'
#!/bin/sh
set -eu
case $1 in
    freeze) echo lock >"$3" ;;
    build-locked) printf '#include <stdio.h>\nint main(void) { puts("%s"); return 0; }\n' "${2##*/}" ;;
    *) exit 1 ;;
esac
EOF
chmod +x driver
same "$(here_produced KAMOTSU= MAKOTO_DRIVER=./driver sh ./built "$win" pe_reader 2>error)" pe_reader
same "$(grep -c '^toolchain.sh: pe_reader was built without checking its obligations' error)" 1
echo 'Built the checkers with KAMOTSU on this system and named the one that was not checked.'

probe() {
    arch=$1
    shift
    : >model/log
    env PATH="$tmp/model/bin:$PATH" MODEL_MACHINE=34404 "$@" sh "$win/scheduler.sh" --architecture "$arch" \
        --clang "$tmp/model/bin/clang.exe"
}
probe x86_64 env >report
cat >expected <<'END'
NTFS walk passed 22 paths in both modes
x86_64 Windows scheduler matched eight transfer and four DNS histories, passed directory flush controls
NTFS publication passed eight abrupt termination points and two flush failures
END
cmp expected report
{
    printf 'clang.exe %s\n' 'runtime.c runtime.obj' 'stack.S stack.obj' 'observer.c observer.obj'
    printf 'lld-link.exe /lib %s.lib\n' kernel32 shell32 observer
    echo 'lld-link.exe /machine:x64 observer.exe'
    printf 'clang.exe %s\n' 'runtime.c runtime.obj' 'stack.S stack.obj' 'scheduler.c scheduler.obj'
    printf 'lld-link.exe /lib %s.lib\n' kernel32 services ntdll shell32 advapi32 ws2_32 bcrypt probe
    echo 'lld-link.exe /machine:x64 scheduler.exe'
    echo 'cmd.exe /d /c mklink /J junction real'
} >expected
cmp expected model/log
failed='scheduler check failed:'
refuse 1 "$failed aarch64 is not the native Windows architecture" probe aarch64
refuse 1 "$failed unexpected scheduler history" probe x86_64 MODEL_HISTORY=invalid0
refuse 1 "$failed unexpected Windows I/O observation" probe x86_64 MODEL_WALK=1
refuse 1 "$failed clang did not compile runtime.c" probe x86_64 MODEL_FAILURE=clang.exe
refuse 1 "$failed mklink failed" probe x86_64 MODEL_FAILURE=cmd.exe
refuse 1 "$failed cannot read .more at cut 2" probe x86_64 MODEL_FOLDER=2
for fault in MODEL_COPY=4 MODEL_COPY=9 MODEL_EXTRA=2 MODEL_OFFSET=1; do
    if probe x86_64 "$fault" >partial 2>error; then echo "accepted $fault" >&2; exit 1; fi
    tail -n 1 error | grep -Eq "^$failed unexpected publication at cut [0249] with status 2000[1-9]: "
done
echo 'Matched the modeled probe and refused ten wrong Windows observations.'

if [ -z "${CLANG:-}" ]; then
    echo 'Skipped the service objects. Set CLANG to a Clang that targets Windows to check them.'
    finished=yes
    exit 0
fi
# Compile the real services and the observer. No Windows program runs here.
for arch in x86_64 aarch64; do
    sh "$win/scheduler.sh" clocks --architecture "$arch" --clang "$CLANG"
    sh "$win/scheduler.sh" machine --architecture "$arch" --clang "$CLANG"
    "$CLANG" --no-default-config "--target=$arch-pc-windows-msvc" -nostdinc -ffreestanding -fno-strict-aliasing \
        -O3 -Wall -Wextra -Werror -I "$root/crates/makoto-cgen/src/recipe/windows/include" \
        -I "$root/crates/makoto-cgen/src/recipe/windows" -I "$root/crates/makoto-cgen/src" \
        -c "$here/observer.c" -o "observer.$arch.obj"
done
echo 'Compiled the observer and matched the service objects on both targets.'
finished=yes
