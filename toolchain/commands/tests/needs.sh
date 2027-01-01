# What host operations need, one operation in each source. language.sh has
# one operation of each kind, also in Makoto 0.1.
# shellcheck disable=SC2046
. "$tests/lib.sh"
note 'The needs of one operation'
language=0.2.0
profile=makoto-linear/5
for words in os_wipe os_read os_random os_tls_peer_der os_tls_server os_tls_server_no_client_auth os_tls_alpn os_chacha_seal; do
    package host host -
    file host/src/main.mkt "fn main() uses io { let now = $words(); }"
    run --package host plan
done
