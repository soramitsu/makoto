#!/usr/bin/env bash
# Exercise every host contract, including BLS, using the system glibc and
# static OpenSSL archives. linux-musl.sh checks the static scheduler separately.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$(mktemp -d)}
mkdir -p "$out"
out=$(cd "$out" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cc=${CC:-clang}

case "$(uname -s)-$(uname -m)" in
    Linux-aarch64|Linux-x86_64) ;;
    *) echo "requires Linux ARM64 or x86-64" >&2; exit 2 ;;
esac

# The ML-KEM and ML-DSA tests require OpenSSL 3.5 or newer. Reuse the
# provider pins when requested or when the distribution lacks the needed
# implementation. An explicit installation prefix takes precedence.
providers=(blst)
if [ -z "${MAKOTO_OPENSSL_PREFIX:-}" ] &&
        { [ -n "${MAKOTO_OPENSSL_ARCHIVE:-}" ] || ! pkg-config --atleast-version=3.5 openssl; }; then
    providers+=(openssl)
fi
python3 -B - "$here/../../src/recipe/windows/providers.json" "$work" "${providers[@]}" <<'PY'
import hashlib
import json
import os
from pathlib import Path
import sys

lock = json.loads(Path(sys.argv[1]).read_bytes())
work = Path(sys.argv[2])
for provider in sys.argv[3:]:
    local = os.environ.get(f"MAKOTO_{provider.upper()}_ARCHIVE")
    if local:
        archive = Path(local).read_bytes()
    else:
        from urllib.request import urlopen
        with urlopen(lock[provider]["url"], timeout=60) as response:
            archive = response.read()
    if hashlib.sha256(archive).hexdigest() != lock[provider]["sha256"]:
        raise SystemExit(f"{provider} archive checksum mismatch")
    (work / f"{provider}.tar.gz").write_bytes(archive)
PY
if [ -f "$work/openssl.tar.gz" ]; then
    export MAKOTO_OPENSSL_PREFIX="$work/ssl"
    mkdir "$work/openssl"
    tar -xzf "$work/openssl.tar.gz" -C "$work/openssl" --strip-components=1
    (
        cd "$work/openssl"
        CC="$cc" ./Configure no-shared no-tests no-docs no-apps no-module \
            --prefix="$MAKOTO_OPENSSL_PREFIX" --libdir=lib
        make -j2 build_sw
        make install_sw
    )
fi
tar -xzf "$work/blst.tar.gz" -C "$work" --strip-components=1
mkdir -p "$work/prefix/include" "$work/prefix/lib"
cp "$work"/blst/bindings/blst{,_aux}.h "$work/prefix/include/"
for source in src/server.c build/assembly.S; do
    "$cc" -O2 -fno-builtin -fPIC -D__BLST_PORTABLE__ -c "$work/blst/$source" -o "$work/${source##*/}.o"
done
ar rcs "$work/prefix/lib/libblst.a" "$work/server.c.o" "$work/assembly.S.o"
export MAKOTO_BLST_PREFIX="$work/prefix"
bash "$here/run.sh" "$out"
