# Packages of Makoto 0.2, host operations, and a root that asks for
# certified updates.
# shellcheck disable=SC2046
. "$tests/lib.sh"
note 'A 0.2 package with a profile of 0.1'
language=0.2.0
for profile in makoto-linear/3 saniwa/0.1; do
    package old svc -
    run --package old plan
    json --package old plan
    run --package old plan --release
    run --package old why svc
done
note 'Profiles of 0.2'
for profile in '' makoto-linear/4 makoto-linear/5 saniwa/0.2 unknown/1; do
    package new svc -
    run --package new plan
    json --package new plan --release
done
run --package new plan --native-proofs
note 'A 0.1 package with a profile of 0.2'
language=
profile=makoto-linear/5
package mixed svc -
run --package mixed plan
note 'Libraries of either version'
profile=makoto-linear/3
package older older older
language=0.2.0
profile=makoto-linear/5
package newer newer newer older=../older
package app app - newer=../newer older=../older
json --package app plan
run --package app why older --all-paths
language=
profile=makoto-linear/3
package back back - newer=../newer
run --package back plan
json --package back why newer
note 'Settings of 0.2'
language=0.2.0
profile=makoto-linear/5
package served served -
printf '\n[runtime]\nworkers = 2\ntask_stack_kib = 512\nmax_handles = 256\n\n[capabilities]\nio = true\nnet = true\nthread = true\n' >> served/Kamotsu.toml
run --package served plan
json --package served plan --release
edit served/Kamotsu.toml 'thread = true' ''
edit served/Kamotsu.toml '256' '64'
run --package served plan
note 'Host operations'
for language in '' 0.2.0; do
    profile=makoto-linear/3
    [ -z "$language" ] || profile=makoto-linear/5
    for words in os_unix_seconds os_tls_connect os_x25519_shared os_bls_sign os_mkdir os_nothing; do
        package host host -
        file host/src/main.mkt "fn main() uses io { let now = $words(); }"
        run --package host plan
        json --package host plan --release
    done
done
note 'A root that asks for certified updates'
language=
profile=makoto-linear/3
publish leaf 1.0.0 leaf
publish strict 1.0.0 strict leaf=../leaf
file repos/strict/Kotowari.toml '[updates]
require_certified = true'
commit strict 1.0.0
catalog repos/sources.toml strict-1.0.0 leaf-1.0.0
mkdir control
cd control
run fetch --catalog ../repos/sources.toml --root strict
file ../repos/leaf/src/leaf.mkt 'pub struct Added { pub n: u8 }'
commit leaf 1.0.0
catalog ../repos/sources.toml strict-1.0.0 leaf-1.0.0
run update leaf --catalog ../repos/sources.toml --preview
json update leaf --catalog ../repos/sources.toml --preview
proposal=$(member proposal_digest)
run update leaf --catalog ../repos/sources.toml --apply "$proposal"
json update leaf --catalog ../repos/sources.toml --apply "$proposal"
file target/kamotsu/compat/v1 text
run update leaf --catalog ../repos/sources.toml --preview
run update leaf --catalog ../repos/sources.toml --preview --cert-dir ../absent
show Kamotsu.sources.lock
note 'Withdrawn versions'
cd ..
publish leaf 1.1.0 leaf
publish user 1.0.0 user leaf@^1
index repos/index.toml user-1.0.0 leaf-1.0.0 leaf-1.1.0
echo 'yanked = true' >> repos/index.toml
mkdir registry
cd registry
run registry digest ../repos/index.toml
json fetch $(reviewed ../repos/index.toml) --root user --version ^1
rm -f Kamotsu.sources.lock
run fetch $(reviewed ../repos/index.toml) --root leaf --version ^1.1
rm -f Kamotsu.sources.lock
json fetch $(reviewed ../repos/index.toml) --root user --version ^1 --pin leaf=1.1.0
run plan
note 'The root itself moves: both of its releases can ask for certified updates'
cd ..
publish item 1.0.0 item
publish base 1.0.0 base item=../item
policy() { # TEXT
    file repos/base/Kotowari.toml "$1"
    commit base 1.0.0
    catalog repos/moving.toml base-1.0.0 item-1.0.0
}
move() { # DIRECTORY
    cd "$1"
    json update base item --catalog ../repos/moving.toml --preview
    proposal=$(member proposal_digest)
    run update base item --catalog ../repos/moving.toml --apply "$proposal"
    cd ..
}
policy '[policy]'
mkdir open strict
run --package open fetch --catalog repos/moving.toml --root base
policy '[policy]

[updates]
require_certified = true'
run --package strict fetch --catalog repos/moving.toml --root base
file repos/item/README 'other documentation'
commit item 1.0.0
policy '[policy]

[updates]
require_certified = true
# again'
move open
move strict
policy '[policy]
# again'
move strict
for text in '[updates]
future_key = true' '[updates]
require_certified = 1' "[updates]
$(printf '\377') = true"; do
    policy "$text"
    run --package open update base item --catalog repos/moving.toml --preview
done
policy '[policy]
# again'
move open
