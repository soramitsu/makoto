# All packages of a graph share one standard library. A package needs the
# grants of the functions of it that it reaches (D-207).
. "$here/lib.sh"
# The errors of a check, or that it passed, and how many goals have no proof.
# The digests and the number of all goals change with the standard library.
checked() { # PACKAGE
    json --package "$1" check
    brief
    awk '/^{.*"kind":"witness-cache"/ {
            proved = tried = $0
            sub(/.*"replays":/, "", proved); sub(/.*"searches":/, "", tried)
            print (tried + 0 ? "goals without a proof: " (tried - proved) : "no goal was tried")
            next
        }
        /^{.*"kind":"check"/ { print "the check passed"; next }
        { print }' "$log/$step.out" > "$log/checked"
    mv "$log/checked" "$log/$step.out"
}
member_of() { # NAME MODULE CODE CONTRACT [DEPENDENCY ...]
    rm -rf "${1:?}"
    name_of=$1 module_of=$2 code_of=$3 contract_of=$4
    shift 4
    language=0.2.0 profile=makoto-linear/4
    package "$name_of" "$name_of" "$module_of" "$@"
    language='' profile=
    cat >> "$name_of/Kamotsu.toml" <<'END'

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
END
    [ "$module_of" != - ] || module_of=main
    printf '%s\n' "$code_of" > "$name_of/src/$module_of.mkt"
    [ -z "$contract_of" ] || printf '%s\n' "$contract_of" > "$name_of/src/$module_of.spec.mkt"
}
contract='pub fn seven() -> u8 ensures result == 7;
example seven() == 7;
example seven() != 6;'
member_of quiet quiet 'pub fn seven() -> u8 { 7 }' "$contract"
member_of texty texty 'use std::string::String;

pub fn nine() -> u8 { let s = String::new(); if s.byte_len() == 0 { 9 } else { 9 } }' 'pub fn nine() -> u8 ensures result == 9;
example nine() == 9;
example nine() != 8;'
member_of app - 'fn main() -> u8 { quiet::seven() + texty::nine() }' '' quiet=../quiet texty=../texty
checked app
note 'The quiet package makes a String, and has no grant'
member_of quiet quiet 'use std::string::String;

pub fn seven() -> u8 {
    match String::try_from("x") { Ok(s) => 7, Err(e) => 7 }
}' "$(printf '%s\n' "$contract" | sed 's/-> u8 ensures/-> u8 uses alloc ensures/')"
checked app
