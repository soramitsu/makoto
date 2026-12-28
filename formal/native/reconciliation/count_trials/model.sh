#!/bin/sh
# Declaration-only fixture for the generated C comparison.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
sed 's/^extern //' "$here/ABI.c.in"
awk 'BEGIN {for(i=0;i<=30;i++) printf "uint64_t zR%d;\n",i}'
cat <<'DECL'
uint64_t zSP_EL0;
struct zexception *current_exception = NULL;
sail_string *throw_location = NULL;
uint64_t zSP_EL3;
enum kind_zexception { Fault };
static void CREATE(zexception)
DECL
jq -r '.[0][] | "unit "+.target+"("+([.parameters[][3]]|join(", "))+");"' "$1"
