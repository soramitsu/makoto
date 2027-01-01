# The echo server of examples/0.2, from `check` to a verified release: under a
# policy without partial functions, built twice, and with a client.
. "$here/lib-package.sh"
whole echo
cp echo/Kamotsu.lock lock
cp -R "$(released echo)" release
note 'A policy without partial functions, beside the package and in it'
sed 's/^allow_partial = true$/allow_partial = false/' echo/Kotowari.toml > strict.toml
must grep -q '^allow_partial = false$' strict.toml
cd echo
json verify --unreviewed --policy ../strict.toml "$release_certificate" "$release_artifact"
brief
cp ../strict.toml Kotowari.toml
json verify --unreviewed --policy ../strict.toml "$release_certificate" "$release_artifact"
brief
cd ..

note 'Two framed lines come back and an unfinished one does not'
tcp_peer
ECHO_PORT=$port ECHO_LIMIT=1 "release/echo$release_suffix" > server 2>&1 &
server=$!
trap 'kill "$server" 2>/dev/null || :' EXIT
"$tcp" "$port" > reply
printf 'one\ntwo\n' > want
must cmp reply want
status=0
wait "$server" || status=$?
trap - EXIT
note "the server ended with $status"

note 'A second build in another place is the same'
example echo elsewhere
json --package elsewhere/echo build --release --unreviewed
brief
must cmp elsewhere/echo/Kamotsu.lock lock
must diff -r "$(released elsewhere/echo)" release
note 'lock, program, certificate and evidence are the same'
