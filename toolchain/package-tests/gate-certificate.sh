# Certificates that were changed: an obligation removed, another spelling,
# unknown fields, and the stage, the entry point and the identities of the
# tools edited.
. "$here/lib-gate.sh"
fresh 'as it was released'
json --package transfer verify --unreviewed $certificate presented/transfer
# A verifier that cannot read the native tools replays the proofs, and that is
# no acceptance.
if [ "$(uname -s)" = Darwin ]; then
    note 'The same without the native tools'
    cat > without-tools << 'END'
#!/bin/sh
exec sandbox-exec -p '(version 1) (allow default)
    (deny file-read* process-exec (subpath "/Applications/Xcode.app") (subpath "/Library/Developer"))' "$KAMOTSU" "$@"
END
    chmod +x without-tools
    export KAMOTSU="$tool"
    other ./without-tools --message-format json --package transfer verify --unreviewed $certificate presented/transfer
    brief
else
    note 'Not run: hiding the native tools needs sandbox-exec of macOS'
fi
fresh 'an obligation removed'
graft $certificate 'drop .obligations[3]'
verify transfer
fresh 'a line break at the end'
echo >> $certificate
verify transfer
fresh 'the edition before the artifact'
must grep -q '^{"artifact"' $certificate
once $certificate '"edition":"2027",' ''
awk 'NR == 1 { $0 = "{\"edition\":\"2027\"," substr($0, 2) } { printf "%s", $0 }' $certificate > other
cat other > $certificate
verify transfer
fresh 'an unknown field'
graft $certificate 'ahead .core "comment":"an unknown field"'
verify transfer
# Each identity has the form of a digest of the kind.
tool_digest() { printf %s "$1" > text; digest_of tool text; }
fresh 'another stage'
graft $certificate 'set .stage "S1"'
verify transfer
fresh 'another entry point'
graft $certificate 'set .entry_points ["main::start"]'
verify transfer
fresh 'another kernel'
graft $certificate "set .toolchain.kernel.build \"sha256:$(tool_digest 'another kernel')\""
verify transfer
fresh 'another toolchain'
graft $certificate "set .toolchain.build \"sha256:$(tool_digest 'another toolchain')\""
verify transfer
fresh 'another C compiler'
graft $certificate 'set .codegen.tools.cc.version "Apple clang version 99.0.0"'
json --package transfer verify --unreviewed $certificate presented/transfer
# The other one is that of this host.
once "$log/$step.out" "$(cc --version | sed 1q)" 'the compiler of this host'
brief
