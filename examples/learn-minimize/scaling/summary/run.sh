# shellcheck shell=sh
# Common host operations for ranges.sh and summarize.sh.
tmp=$(mktemp -d "${TMPDIR:-/tmp}/trials.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $file in
    -) cat > "$tmp/input.csv"; file=$tmp/input.csv ;;
    *.gz) gzip -cd < "$file" > "$tmp/input.csv"; file=$tmp/input.csv ;;
esac
cp -R "$here/$package/src" "$here/$package/Kamotsu.toml" "$tmp/"
if ! "$kamotsu" --package "$tmp" build > "$tmp/build.log" 2>&1; then
    tail -50 "$tmp/build.log" >&2
    exit 1
fi
"$tmp/target/debug/$program" "$file" "$@"
