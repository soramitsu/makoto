# What each host operation needs of a checked build, which recipe a release
# takes for it, and which words in a source are no operation. The cases are
# those of four unit tests of the plan at revision 48cecfbf:
#   host_scan_covers_each_operation_in_both_languages
#   host_needs_are_read_from_identifier_tokens
#   the_planned_native_profile_matches_the_language_before_replay
#   a_package_granted_thread_binds_the_runtime_units
# language.sh and needs.sh have whole plans. Here a workspace has a member for
# each case, so that one command plans them all, and each gets one line.
. "$tests/lib.sh"
operations='arg open read read_at write sync close tempfile mkdir link unlink dir_next sleep_ms steady_ms unix_seconds wipe random connect
    tls_verified tls_connect tls_peer_der x25519_public x25519_shared mlkem768_public mlkem768_decap mldsa65_verify chacha_seal chacha_open
    argon2id bls_sign file_snapshot env_get unix_ms sleep_until listen local_port accept recv send shutdown net_close tls_client tls_alpn
    tls_server harden_process file_stat tls_server_no_client_auth tcp_nodelay unix_connect path_stat signal_wait'
first='language=0.1.0 profile=makoto-linear/3' second='language=0.2.0 profile=makoto-linear/5'
begin() { cd "$work"; mkdir "$1"; cd "$1"; names=; note "$2"; }
# A member of the workspace and the text of its program.
program() { package "$1" "$1" -; printf '%s\n' "$2" > "$1/src/main.mkt"; names="$names${names:+, }\"$1\""; }
service() { printf '\n[runtime]\nworkers = 2\ntask_stack_kib = 512\nmax_handles = 256\n\n[capabilities]\nio = true\nnet = true\nthread = true\n' >> "$1/Kamotsu.toml"; }
# One line for each member: what its sources name, and the number of the recipe.
planned() { # ARGUMENT ...
    printf '[workspace]\nmembers = [%s]\n' "$names" > Kamotsu.workspace.toml
    status=0
    "$tool" --message-format json plan --workspace "$@" > "$log/plans" 2> "$log/problems" || status=$?
    note "plan --workspace $* ended with $status"
    awk '
        function part(from, to,    s) { if (!(at = index($0, from))) return "?"; s = substr($0, at + length(from)); return substr(s, 1, index(s, to) - 1) }
        /"kind":"plan"/ {
            needs = index($0, "\"host_libraries\":{\"operations\":[") ? part("\"host_libraries\":{\"operations\":[", "]") : "nothing"
            gsub(/"/, "", needs); gsub(/,/, ", ", needs)
            recipe = part("\"recipe\":{", "}")
            recipe = match(recipe, /\/[0-9]/) ? substr(recipe, RSTART + 1, 1) : "?"
            print part("\"root\":\"", "\"") ": " needs "; recipe " recipe }' "$log/plans" > "$log/lines"
    while IFS= read -r line; do note "  $line"; done < "$log/lines"
}

for words in "$first" "$second"; do
    # The words are assignments of this script.
    eval "$words"
    begin "$language" "One operation in each program of Makoto $language"
    for operation in $operations; do program "os_$operation" "fn main() { os_$operation(); }"; done
    planned
done

# The reference has no recipe for a service that needs TLS or cryptography, so
# its release is planned here without such operations.
begin services 'The same with the host runtime of a service'
others=
for operation in $operations; do
    before=$names
    program "os_$operation" "fn main() { os_$operation(); }"
    service "os_$operation"
    case $operation in tls_*|x25519_*|mlkem768_*|mldsa65_*|chacha_*|argon2id|bls_*) others="$others${others:+, }\"os_$operation\"" names=$before ;; esac
done
usual=$names names="$names, $others"
planned
names=$usual
planned --release

begin grants 'What a manifest needs by itself'
grant() { # NAME CAPABILITY ...
    program "$1" 'fn main() {}'
    shift
    { printf '\n[capabilities]\n'; for capability do echo "$capability = true"; done; } >> "$dir/Kamotsu.toml"
}
grant io io
grant io-alloc io alloc
grant thread alloc thread
program service 'fn main() {}'
service service
program copy 'fn main() { vec_env_copy(); }'
program copy-comment '// vec_env_copy
fn main() {}'
planned
planned --release

begin words 'Words that name an operation, and words that do not'
eval "$first"
grant io io
program copy 'fn main() { vec_env_copy(); }'
program call 'fn main() uses io { os_bls_sign(&k, &m, 3, &d, &a, &mut out); }'
program bound 'fn main() uses io { let n = os_tls_connect(h, &a, 1, &b, 1); }'
program two 'fn main() uses io { os_chacha_seal(&k, &n, &a, 0, &p, 0, &mut c); os_read(h, &mut b, 0, 1); }'
program plain 'fn main() uses io { os_read(h, &mut b, 0, 1); os_random(&mut b, 4); }'
program wipe 'fn main() uses io { os_wipe(&mut b); }'
program comment '// os_bls_sign signs
fn main() -> u8 { 1 }'
program string 'fn main() -> u8 { let text = "os_bls_sign"; 1 }'
program longer 'fn main() -> u8 { os_bls_sign2() }
fn my_os_bls_sign() -> u8 { 1 }'
program variable 'fn main() -> u8 { let os_bls_sign = 1; os_bls_sign }'
program open-string 'fn main() -> u8 { "unterminated os_bls_sign'
program no-text ''
printf '\377 os_bls_sign \376\n' > no-text/src/main.mkt
program later 'fn main() { os_env_get(); }'
planned
