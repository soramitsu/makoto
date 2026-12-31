# Packages with host operations. Source it after lib.sh.
# shellcheck shell=sh
# shellcheck disable=SC2154
# A package of language 0.1 with the capability `io`. Its text is on the
# standard input.
old_host() { # DIRECTORY
    rm -rf "${1:?}"
    language=0.1.0 profile=''
    package "$1" host -
    language=''
    printf '\n[capabilities]\nio = true\n' >> "$1/Kamotsu.toml"
    cat > "$1/src/main.mkt"
}
# One of language 0.2 with the strict manifest of a service. PARTIAL=1 allows
# partial functions. Its text is on the standard input.
new_host() { # DIRECTORY CAPABILITY ...
    host_directory=${1:?}
    rm -rf "$host_directory"
    shift
    language=0.2.0 profile=makoto-linear/4
    package "$host_directory" host -
    language='' profile=
    cat >> "$host_directory/Kamotsu.toml" <<'END'

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[capabilities]
END
    for host_grant do echo "$host_grant = true"; done >> "$host_directory/Kamotsu.toml"
    policy "$host_directory/Kotowari.toml" "$@"
    [ -z "${PARTIAL:-}" ] || printf '[policy]\nallow_partial = true\n' >> "$host_directory/Kotowari.toml"
    cat > "$host_directory/src/main.mkt"
}
# A program states what it expects of the host with lines `expect CONDITION;`.
# None of it can be proved. The n-th that does not hold ends main with n.
expectations() {
    awk '{ at = index($0, "expect ")
           if (at && substr($0, 1, at - 1) ~ /^ *$/) { condition = substr($0, at + 7); sub(/; *$/, "", condition)
               printf "%sif !(%s) { return %d; }\n", substr($0, 1, at - 1), condition, ++count }
           else print }'
}
# The tools of OpenSSL 3 whose archives a host program links.
with_openssl() {
    ssl=/opt/homebrew/opt/openssl@3
    for host_file in bin/openssl include/openssl/evp.h lib/libssl.a lib/libcrypto.a; do
        [ -f "$ssl/$host_file" ] || skip "because OpenSSL 3 with $host_file is not in $ssl"
    done
}
openssl() { "$ssl/bin/openssl" "$@" 2>> "$log/openssl" || { cat "$log/openssl" >&2; echo "$0: openssl $1 failed" >&2; exit 1; }; }
# A configuration under which OpenSSL has no algorithm, and one with a
# ciphersuite that the server here does not offer. OpenSSL does read both.
configurations() {
    printf 'openssl_conf = init\n[init]\nproviders = provs\n[provs]\nnull = null_sect\n[null_sect]\nactivate = 1\n' > "$work/null.cnf"
    if OPENSSL_CONF=$work/null.cnf "$ssl/bin/openssl" dgst -sha256 "$work/null.cnf" > /dev/null 2>&1; then
        echo "$0: OpenSSL did not read null.cnf" >&2; exit 1
    fi
    printf 'openssl_conf = init\n[init]\nssl_conf = ssl_sect\n[ssl_sect]\nsystem_default = sys\n[sys]\nCiphersuites = TLS_AES_128_CCM_SHA256\n' > "$work/suites.cnf"
    must test "$(OPENSSL_CONF=$work/suites.cnf "$ssl/bin/openssl" ciphers -s -tls1_3)" = TLS_AES_128_CCM_SHA256
}
hostile() { # CONFIGURATION PROGRAM ARGUMENT ...
    host_configuration=$1
    shift
    env OPENSSL_CONF="$work/$host_configuration" OPENSSL_CONF_INCLUDE="$work" OPENSSL_MODULES=/nonexistent/ossl-modules \
        OPENSSL_ENGINES=/nonexistent/engines "$@"
}
# The bytes of the numbers that a program prints, as words of 64 bits.
words() { awk '{ for (i = 1; i <= NF; i++) { word = word sprintf("%02x", $i); if (++n % 8 == 0) { print word; word = "" } } }' |
    while IFS= read -r host_word; do
        reversed=$(echo "$host_word" | sed 's/\(..\)\(..\)\(..\)\(..\)\(..\)\(..\)\(..\)\(..\)/\8\7\6\5\4\3\2\1/')
        printf '%d\n' "0x$reversed"
    done; }
