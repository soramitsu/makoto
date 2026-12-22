/* Focused Sail 0.19 C backend regression. */
default Order dec
$include <prelude.sail>

val eq_enum = pure {interpreter: "eq_anything", c: "eq_anything"} :
  forall ('a : Type). ('a, 'a) -> bool
overload operator == = {eq_enum}

enum __InstrEnc = {__A64, __A32, __T16, __T32}
register __ThisInstrEnc : __InstrEnc
register after : bool

val ThisInstrLength : unit -> int
function ThisInstrLength () = {
    return(if __ThisInstrEnc == __T16 then 16 else 32)
}

val width : __InstrEnc -> int
function width(enc) = {
    __ThisInstrEnc = enc;
    ThisInstrLength()
}

union exception = {Seen : unit, Other : unit}

val inner : __InstrEnc -> unit
function inner(enc) = {
    match enc {
        __T16 => throw(Other(())),
        __T32 => throw(Seen(())),
        _ => ()
    }
}

val outer : __InstrEnc -> unit
function outer(enc) = {
    after = false;
    try {inner(enc)} catch {Seen(_) => ()};
    after = true
}

val main : unit -> unit
function main() = {
    let _ = width(__T16);
    outer(__T16)
}
