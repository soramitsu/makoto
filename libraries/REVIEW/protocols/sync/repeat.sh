#!/bin/sh
# Repeat the tokio sync stress binary R times on the loaded machine; any run with
# failed_checks != 0, a non-zero exit, or a run past 120 s (a hang) is reported.
#   sh repeat.sh [R]
B=/Users/takemiyamakoto/soramitsudev/makoto/libraries/tokio/conformance/sync/target/debug/tokio_sync_conformance
R=${1:-30}
bad=0
i=1
while [ $i -le $R ]; do
  out=$(perl -e 'alarm 120; exec @ARGV' "$B" 2>&1); code=$?
  fc=$(printf '%s\n' "$out" | sed -n 's/^failed_checks //p')
  flight=$(printf '%s\n' "$out" | grep '^flight')
  if [ "$code" != 0 ] || [ "$fc" != 0 ]; then
    bad=$((bad+1)); echo "run $i: exit $code failed_checks '$fc'"; printf '%s\n' "$out" | tail -8
  else
    echo "run $i: ok ($flight)"
  fi
  i=$((i+1))
done
echo "$bad of $R runs failed"
