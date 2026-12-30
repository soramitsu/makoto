# Independent check of the detached Windows specification signatures.
# Production trust comes from an external operator policy. Fixture policies
# exercise the compiler and can never grant promotion.
# Loaded after common.sh and receipt.sh.
# shellcheck shell=sh disable=SC2016,SC2034,SC2154
reviews=$root/scripts/windows-reviews

# LibreSSL cannot verify Ed25519 signatures over raw messages.
find_openssl() {
    ssl=${OPENSSL:-}
    if [ -n "$ssl" ]; then return 0; fi
    ssl=openssl
    if [ "$(uname -s)" = Darwin ]; then
        for path in /opt/homebrew/opt/openssl@3/bin/openssl /usr/local/opt/openssl@3/bin/openssl; do
            if [ -x "$path" ]; then ssl=$path; return 0; fi
        done
    fi
}

policy_name() {
    case $1 in gate|files|echo|tls|crypto) echo "$1" ;; *) echo console ;; esac
}
fixture_file() {
    case $1 in tls|crypto) echo "$reviews/provider-signatures.json" ;; *) echo "$reviews/signatures.json" ;; esac
}
# A production policy may name neither key of the checked-in fixtures.
fixture_keys() {
    jq -acs 'map(.reviewer)' "$reviews/signatures.json" "$reviews/provider-signatures.json" >"$1"
}

check_delegation() {
    printf '%s' "$1" >"$work/delegated"
    check "$work/delegated.ok" review_policy delegation "$work/delegated" "$reviews"
}

# check_signatures OUTPUT operator|fixture SUBJECT POLICY SIGNATURES
# writes the review record after verifying each selected signature.
check_signatures() (
    output=$1 role=$2 subject=$3 policy=$4 signatures=$5
    scratch=$(mktemp -d "$work/review.XXXXXXXX")
    case $role in
        operator)
            fixture_keys "$scratch/blocked"
            check "$scratch/record" review_policy record "$policy" "$scratch/blocked" "$signatures" "$subject" ;;
        fixture) check "$scratch/record" review_policy fixture-record "$policy" "$signatures" "$subject" ;;
        *) die "unknown review role $role" ;;
    esac
    jq -e --arg subject "$(digest review "$subject")" --arg policy "$(sha256 "$policy")" '
        .subject==$subject and .policy_sha256==$policy and (.required|type)=="number" and
        .required>=1 and .required<=(.reviewers|length) and (.required|floor)==.required and
        .reviewers==(.reviewers|unique) and all(.reviewers[];test("^[0-9a-f]{64}$"))' \
        "$scratch/record" >/dev/null || die 'invalid review identity or threshold'
    find_openssl
    jq -r '.reviewers[]' "$scratch/record" >"$scratch/keys"
    while IFS= read -r key; do
        # RFC 8410 public key with the 32 bytes from the policy.
        printf '302a300506032b6570032100%s' "$key" | xxd -r -p >"$scratch/key"
        jq -j --arg key "$key" '.[$key]' "$signatures" | xxd -r -p >"$scratch/signature"
        "$ssl" pkeyutl -verify -pubin -keyform DER -inkey "$scratch/key" -rawin -in "$subject" \
            -sigfile "$scratch/signature" >"$scratch/openssl" 2>&1 </dev/null || {
            cat "$scratch/openssl" >&2
            die 'invalid signature for trusted reviewer'
        }
    done <"$scratch/keys"
    mv "$scratch/record" "$output"
    rm -rf "$scratch"
)

# operator_inputs OUTPUT writes [policies, signatures] after checking the
# complete transport from the two operator variables.
operator_inputs() (
    if [ -z "${MAKOTO_WINDOWS_POLICIES:-}" ] || [ -z "${MAKOTO_WINDOWS_SIGNATURES:-}" ]; then
        die 'production needs independent operator policies and signatures'
    fi
    scratch=$(mktemp -d "$work/operator.XXXXXXXX")
    printf '%s' "$MAKOTO_WINDOWS_POLICIES" >"$scratch/policies"
    printf '%s' "$MAKOTO_WINDOWS_SIGNATURES" >"$scratch/signatures"
    fixture_keys "$scratch/blocked"
    check "$1" review_policy inputs "$scratch/policies" "$scratch/blocked" "$scratch/signatures"
    rm -rf "$scratch"
)

# approval_record OUTPUT NAME SUBJECT INPUTS
approval_record() (
    scratch=$(mktemp -d "$work/record.XXXXXXXX")
    pin=$(digest review "$3")
    jq -j --arg name "$(policy_name "$2")" '.[0][$name]' "$4" >"$scratch/policy"
    encode --arg pin "${pin#sha256:}" '.[1][$pin] // {}' "$4" >"$scratch/signatures"
    check_signatures "$1" operator "$3" "$scratch/policy" "$scratch/signatures"
    rm -rf "$scratch"
)
