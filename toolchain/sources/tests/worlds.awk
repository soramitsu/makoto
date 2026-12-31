# Write the repositories and the indexes of the worlds in worlds.txt.
#   awk -v dir=DIRECTORY -f worlds.awk worlds.txt
# For each world: DIRECTORY/WORLD/PACKAGE.stream for git fast-import,
# index.toml, and the questions, one in a line. worlds.txt has the notation.
function flush(    i) {
    for (i = 1; i <= packages; i++) close(world "/" order[i] ".stream")
    if (world) { close(world "/index.toml"); close(world "/questions") }
    packages = 0
    split("", seen)
}
function put(path, text) { stream = stream "M 100644 inline " path "\ndata " length(text) "\n" text "\n" }
function package(    name, version, called, says, tool, library, extra, mods, n, i, t, at, key, value, registry, deps, yanked, file, list) {
    name = $1; version = $2; called = name; tool = "0.1.0"; library = 1; extra = ""; deps = ""; yanked = ""
    if (sub(/!$/, "", version)) yanked = "yanked = true\n"
    says = version
    n = 1; mods[1] = name; gsub(/-/, "_", mods[1])
    for (i = 5; i <= NF; i++) {
        t = $i
        if (t ~ /^\+/) {
            at = index(t, "="); key = at ? substr(t, 2, at - 2) : substr(t, 2); value = substr(t, at + 1)
            if (key == "bin") library = 0
            if (key == "mod") mods[++n] = value
            if (key == "tool") tool = value
            if (key == "says") says = value
            if (key == "called") called = value
            if (key == "src") extra = value
        } else if (t ~ /^[a-z0-9_-]+:/) {
            at = index(t, ":")
            deps = deps substr(t, 1, at - 1) " = { path = \"" substr(t, at + 1) "\" }\n"
        } else {
            at = index(t, "="); key = substr(t, 1, at - 1); value = substr(t, at + 1); registry = "examples"
            if (at = index(key, "@")) { registry = substr(key, at + 1); key = substr(key, 1, at - 1) }
            deps = deps key " = { registry = \"" registry "\", version = \"" value "\" }\n"
        }
    }
    text = "[package]\nname = \"" called "\"\nversion = \"" says "\"\nedition = \"2027\"\n\n[toolchain]\nmakoto = \"" tool "\"\n"
    if (library) {
        list = "\"" mods[1] "\""
        for (i = 2; i <= n; i++) list = list ", \"" mods[i] "\""
        text = text "\n[library]\nmodules = [" list "]\n"
    }
    if (deps) text = text "\n[dependencies]\n" deps
    if (!(name in seen)) { order[++packages] = name; seen[name] = 0 }
    stream = "commit refs/heads/v" seen[name]++ "\ncommitter t <t@example.invalid> 0 +0000\ndata 0\n"
    put("Kamotsu.toml", text)
    if (!library) put("src/main.mkt", "fn main() { }\n")
    for (i = library ? 1 : 2; i <= n; i++) put("src/" mods[i] ".mkt", "pub fn one() -> u32 { 1 }\n")
    if (extra) put("src/" extra ".mkt", "pub fn two() -> u32 { 2 }\n")
    printf "%s", stream > (world "/" name ".stream")
    printf "\n[[packages]]\nname = \"%s\"\nversion = \"%s\"\nurl = \"https://github.com/example/%s\"\nrevision = \"%s\"\nsha256 = \"%s\"\n%s", \
        name, version, name, $3, $4, yanked > (world "/index.toml")
}
/^#/ || !NF { next }
/^=== / {
    flush()
    world = dir "/" $2
    system("mkdir '" world "' '" world "/store'")
    printf "format = 1\nregistry = \"examples\"\n" > (world "/index.toml")
    next
}
/^\? / { print substr($0, 3) > (world "/questions"); next }
/^[<>] / { next }
{ package() }
END { flush() }
