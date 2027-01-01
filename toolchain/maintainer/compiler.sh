#!/bin/sh
# Copy an installed kamotsu to a new directory, with the programs that it
# starts from libexec beside its directory. An older one has none.
set -eu
if [ "$#" != 2 ]; then
    echo "usage: $0 INSTALLED_KAMOTSU NEW_DIRECTORY" >&2
    exit 2
fi
installed=$1
mkdir -p "$2/bin"
cp -pL "$installed" "$2/bin/kamotsu"
while [ -L "$installed" ]; do
    next=$(readlink "$installed")
    case $next in /*) installed=$next ;; *) installed=$(dirname "$installed")/$next ;; esac
done
home=$(CDPATH='' cd "$(dirname "$installed")/.." && pwd -P)
if [ -d "$home/libexec/makoto" ]; then
    mkdir "$2/libexec"
    cp -R "$home/libexec/makoto" "$2/libexec/"
fi
