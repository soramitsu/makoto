# Shared by the build scripts here and in the directory above.

# for_linux ROOT: change a root module that writes objects for macOS into
# the one for Linux. The name of the target occurs once in it.
for_linux() {
    [ "$(grep -c 'backend::MACOS' "$1")" -eq 1 ] || { echo "build.sh: $1 does not name its target once" >&2; exit 1; }
    sed 's/backend::MACOS/backend::LINUX/' "$1" > "$1.new"
    mv "$1.new" "$1"
}
