# A program that depends on libraries/tokio and calls none of it. One module
# of tokio has TLS, and a program links every module of its dependencies.
. "$here/lib-plan.sh"
tokio=${TOKIO:-$root/libraries/tokio}
[ -f "$tokio/Kamotsu.toml" ] || skip "because there is no checkout of tokio at $tokio"
copy "$tokio" tokio
app "$(clock t)" 'tokio = { path = "../tokio" }'
planned
refused_release C0721
