# The recipe that a release takes for TLS and cryptography. Its programs link
# the static OpenSSL provider, and a plan names it without having one.
#
# Revision 48cecfbf has no such recipe and prints 1 for these programs, so
# corrections.awk writes 3 in three lines of the transcript. This is what the
# test the_planned_native_profile_matches_the_language_before_replay asserts at
# revision ffcb95ce7 for one operation of each kind. The number is the last
# digit of the recipe's name, such as cc-macos-arm64/3.
. "$tests/lib.sh"
names=
# A member of the workspace whose program names one operation.
program() { # NAME OPERATION
    package "$1" "$1" -
    printf 'fn main() { os_%s(); }\n' "$2" > "$1/src/main.mkt"
    names="$names${names:+, }\"$1\""
}
runtime() { printf '\n[runtime]\nworkers = 2\ntask_stack_kib = 512\nmax_handles = 256\n\n[capabilities]\nio = true\nnet = true\nthread = true\n' >> "$1/Kamotsu.toml"; }
language=0.2.0 profile=makoto-linear/5
for operation in tls_verified chacha_seal bls_sign read; do
    program "$operation" $operation; runtime $operation
    program "$operation-alone" $operation
done
printf '[workspace]\nmembers = [%s]\n' "$names" > Kamotsu.workspace.toml
# A line for each member with the number of its recipe.
planned() { # ARGUMENT ...
    status=0
    "$tool" --message-format json plan --workspace "$@" > "$log/plans" 2> "$log/problems" || status=$?
    note "plan --workspace $* ended with $status"
    sed -n '/"kind":"plan"/{ s/.*"recipe":{[^}]*"id":"[a-z0-9_-]*\/\([0-9]\)".*"root":"\([^"]*\)".*/  \2: recipe \1/; t show
        s/.*"root":"\([^"]*\)".*"recipe":{[^}]*"id":"[a-z0-9_-]*\/\([0-9]\)".*/  \1: recipe \2/; :show
        p; }' "$log/plans" > "$log/lines"
    while IFS= read -r line; do note "$line"; done < "$log/lines"
}
planned
planned --release
