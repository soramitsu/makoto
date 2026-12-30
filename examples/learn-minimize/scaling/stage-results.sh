#!/bin/sh
# Keep the scorer and decimal writer with a restored historical solver.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
dest=$1
lib=$dest/../../../libraries/serde_json
mkdir -p "$dest/results" "$lib/src"
cp "$here/build-results.sh" "$here/paired.sh" "$here/reconsider_trials.sh" "$dest/"
cp -R "$here/results/src" "$here/results/Kamotsu.toml" "$here/results/studies.txt" "$dest/results/"
cp "$here/../../../libraries/serde_json/Kamotsu.toml" "$lib/"
cp "$here"/../../../libraries/serde_json/src/json_float*.mkt "$lib/src/"
cp -R "$here/target_time.sh" "$here/timing" "$dest/"
cp "$here/overhead.sh" "$dest/"

# Historical runs restore only solver sources. Stage the same drivers,
# portable Makoto modules and foreign library host beside every variant.
mkdir -p "$dest/recovery"
cp "$here/bridge.rs" "$here/benchmark.sh" "$here/compare.sh" "$here/study.sh" \
   "$here/historical.sh" "$here/reconsider_paths.sh" "$here/screen_corner.sh" "$here/screen.sh" \
   "$here/diagnose.sh" "$here/bend8_isolate.sh" "$here/ridge6_layout.sh" "$dest/"
cp "$here/recovery/bridge.rs" "$dest/recovery/"
for package in bench coco trace studies summary compare; do
    mkdir -p "$dest/$package"
    cp -R "$here/$package/src" "$here/$package/Kamotsu.toml" "$dest/$package/"
done
cp "$here"/coco/*.cc "$here"/coco/*.hpp "$here"/coco/*.sh "$dest/coco/"
cp -R "$here/coco/history" "$dest/coco/"
cp "$here"/trace/*.sh "$dest/trace/"
cp "$here"/studies/*.sh "$here"/studies/*.txt "$here"/studies/*.c "$dest/studies/"
cp "$here"/compare/*.sh "$dest/compare/"
# Path replay, paired and isolated timings resolve the self-hosted compiler and
# the named Makoto policies through the original scaling directory.
if [ ! -d "$dest/archives" ] && [ ! "$here" -ef "$dest" ]; then
    ln -s "$here" "$dest/archives"
fi
