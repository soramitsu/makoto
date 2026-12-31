# Plans and releases of programs that name an operation of the provider: as a
# variable, in a function that is never called, and one that it does not have.
. "$here/lib-plan.sh"
note 'A variable with the name os_tls_alpn'
app "$(clock os_tls_alpn)"
planned
asked build --release --unreviewed
[ "$status" = 0 ] || { cat "$log/asked.out" "$log/asked.err" >&2; exit 1; }
flat "$(released app)/app.ofuda" | grep -E '\.recipe\.id "' > recipe
must test "$(sed 's/.* //' recipe | sort -u)" = "\"$recipe/2\""
note 'a release without a plan has the recipe of the embedded runtime'
note 'A function that calls os_tls_alpn and is not called'
app "fn alpn(h: i64) -> i64
    uses net
{
    let mut b: [u8; 8] = [0u8; 8];
    let n: i64 = os_tls_alpn(h, &mut b);
    n
}

$(clock t)"
planned
refused_release C0721
note 'A function that signs with BLS, which no provider has'
app "fn sign() -> i64
{
    let key: [u8; 32] = [1u8; 32];
    let message: [u8; 3] = [97u8, 98, 99];
    let mut out: [u8; 96] = [0u8; 96];
    let n: i64 = os_bls_sign(&key, &message, 3, b\"domain\", b\"aug\", &mut out);
    n
}

$(clock t)"
planned
refused_release K0102
