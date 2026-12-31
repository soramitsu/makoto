# Two refusals of kotowari/06-bootstrap.md section 4 that come before any
# proof: verified code generation, which there is not, and an effect that the
# package does not grant.
. "$here/lib.sh"
copy "$root/examples/transfer" codegen
once codegen/Kamotsu.toml 'verified_codegen = false' 'verified_codegen = true'
json --package codegen build --release --unreviewed
if grep -q '"component":"Producer"' "$log/$step.out"; then echo "$0: something was proved" >&2; exit 1; fi
unpublished codegen
copy "$root/examples/transfer" no-io
once no-io/Kamotsu.toml '[capabilities]
io = true
' ''
json --package no-io check
brief
