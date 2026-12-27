#!/bin/sh
# Run the portable and hardware CRC-16 proof audits. Rust and Ukehi source
# correspondence can be checked independently or together.
set -eu
usage() {
    echo "usage: $0 [--iroha DIRECTORY] [--package NORITO_DIRECTORY]"
    exit "$1"
}
iroha='' norito=''
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage 0 ;;
        --iroha) iroha=${2:?missing Iroha directory} ;;
        --package) norito=${2:?missing Norito package} ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
. "$root/formal/lean/audit/Norito/checksum/run.sh"
if [ -n "$iroha" ]; then
    checksum_build
    checksum_read rust "$iroha/crates/norito/src/literal.rs"
fi

if [ -n "$norito" ]; then
    checksum_prepare Makoto.SourceAudit Makoto.Proof.Termination
else
    checksum_prepare Makoto.SourceAudit
fi
for module in Crc16 Crc16Fold Crc16Machine ProofPolicy; do
    checksum_module "$module"
done
checksum_lean audit/Norito/Crc16Source.lean
checksum_lean audit/Norito/NativePolicy.lean
checksum_replay Crc16Fold
checksum_replay Crc16Machine
echo 'Checked portable and hardware CRC-16 proofs and native source correspondence.'

if [ -n "$norito" ]; then
    checksum_definitions "$norito"
    checksum_module Crc16Contract
    checksum_lean audit/Norito/ContractPolicy.lean
    checksum_replay Crc16Contract
    echo "Both CRC-16 kernels satisfy Norito's generated Ukehi contract."
fi
