# Packages of `kamotsu new`, and which proof profile is used for them.
. "$here/lib.sh"
native='proof_profile = "makoto-linear/3"
'
lean='proof_profile = "saniwa/0.1"
'
scaffold() { # DIRECTORY
    mkdir "$1"
    json --package "$1" new hello
    brief
    cd "$1/hello"
}
# What the lock says about the profile.
recorded() { grep -E '^(portfolio|saniwa_profile) =|^version = |^name = "(lean4|makoto)' Kamotsu.lock | record Kamotsu.lock; }
# The lock stays as it was, and nothing is published.
kept() { # FILE
    must cmp Kamotsu.lock "$1"
    unpublished .
}
