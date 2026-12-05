"""Lift division, shift, bit-mask, aggregate, and Boolean Rust interpreter arms."""

import argparse
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from runtime_arithmetic import block
from runtime_frames import compact

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def paths(value, types, exec_source):
    value = re.sub(r"//[^\n]*", "", value)

    def arm(signature, pattern, src=value):
        found = re.fullmatch(
            pattern, compact(block(src, signature)[len(signature) : -1])
        )
        if not found:
            raise ValueError(f"unsupported source operation {signature}")
        return found.groups()

    (operator,) = arm(
        "BinOp::Div | BinOp::Rem => {",
        r"ifb==0\|\|\(t\.signed\(\)&&a==t\.min\(\)&&b==-1\)\{returnErr\(FaultClass::DivZero\);\}Ok\(ifop==BinOp::Div\{a([/%])b\}else\{a%b\}\)",
    )
    (limit, direction) = arm(
        "BinOp::Shr => {",
        r"ifb<0\|\|b(>=|>)t\.bits\(\)asi128\{returnErr\(FaultClass::Shift\);\}Ok\(a(>>|<<)b\)",
    )
    # These exact branches implement the two casts, low-width masks and
    # conversion of the result back to a nonnegative target machine word.
    arm(
        "fn bits_of(t: IntTy, v: i128) -> u128 {",
        r"letmask=ift\.bits\(\)==128\{u128::MAX\}else\{\(1u128<<t\.bits\(\)\)-1\};\(vasu128\)&mask",
    )
    arm(
        "fn from_bits(t: IntTy, b: u128) -> i128 {",
        r"letmask=\(1u128<<t\.bits\(\)\)-1;t\.wrap\(\(b&mask\)asi128\)",
    )
    arm(
        "pub fn wrap(self, v: i128) -> i128 {",
        r"letm=1i128<<self\.bits\(\);letr=v\.rem_euclid\(m\);ifself\.signed\(\)&&r>self\.max\(\)\{r-m\}else\{r\}",
        types,
    )
    masks = re.findall(
        r"BinOp::BitAnd=>Ok\(from_bits\(t,bits_of\(t,a\)([&|^])bits_of\(t,b\)\)\),",
        compact(value),
    )
    if len(masks) != 1:
        raise ValueError("unsupported mask dispatch")
    checked = {
        "Rvalue::Array(xs) => {": "letmutvs=Vec::with_capacity(xs.len());foroinxs{vs.push(self.operand(fr,o)?);}Ok(Value::Array(vs))",
        "Rvalue::Repeat { elem, len } => {": "letv=self.operand(fr,elem)?;Ok(Value::Array(vec![v;*lenasusize]))",
    }
    for sig, body in checked.items():
        if compact(block(exec_source, sig)) != compact(sig) + body + "}":
            raise ValueError(f"unsupported collection evaluation {sig}")
    for arm_source in (
        "Rvalue::Load(pl) => Self::read_place(fr,pl),",
        "Rvalue::Len(pl) => Ok(Value::Int(Self::array_len(fr,pl)? as i128, IntTy::Usize)),",
        "Rvalue::Use(o) => self.operand(fr,o),",
        'UnOp::Not => match v {Value::Bool(b)=>Ok(Value::Bool(!b)),_=>internal("`!` of a non-bool"),},',
    ):
        if compact(arm_source) not in compact(exec_source):
            raise ValueError("unsupported scalar or place dispatch")
    return {
        "div": {"/": "Int.tdiv", "%": "Int.tmod"}[operator],
        "bound": {">=": "≥", ">": ">"}[limit],
        "shift": {">>": ">>>", "<<": "<<<"}[direction],
        "mask": {"&": "&&&", "|": "|||", "^": "^^^"}[masks[0]],
    }


def main():
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--write", action="store_true")
    args = opts.parse_args()
    val = (ROOT / "crates/makoto-interp/src/value.rs").read_text()
    ty = (ROOT / "crates/makoto-core/src/ty.rs").read_text()
    machine = (ROOT / "crates/makoto-interp/src/exec.rs").read_text()
    source = paths(val, ty, machine)
    changed = paths(val.replace("Ok(a >> b)", "Ok(a << b)"), ty, machine)
    if source == changed:
        raise ValueError("missing direction mutant")
    text = """-- Generated from the Rust interpreter by runtime_rvalues.py.
namespace NativeProof.RuntimeBits

def divide (a b : Int) : Option Int := if b = 0 then none else some (DIV a b)
def shift (a b : Int) : Option Int :=
  if b < 0 ∨ b BOUND 64 then none else some (a SHIFT b.toNat)
def wrongShift (a b : Int) : Option Int :=
  if b < 0 ∨ b BOUND 64 then none else some (a WRONG b.toNat)

/-- Unsigned extraction through the as-u128 cast and the low target mask. -/
def bits (a : Int) : Nat := (a % (2^128 : Int)).toNat &&& (2^64-1)

/-- Unsigned-to-signed widening, followed by target rem_euclid as in wrap. -/
def fromBits (x : Nat) : Int :=
  let y : Nat := x &&& (2^64-1)
  let signed : Int := if y < 2^127 then (y : Int) else (y : Int) - 2^128
  signed % 2^64

def mask (a b : Int) : Int := fromBits (bits a MASK bits b)
end NativeProof.RuntimeBits
"""
    for name, word in [
        ("DIV", source["div"]),
        ("BOUND", source["bound"]),
        ("SHIFT", source["shift"]),
        ("WRONG", changed["shift"]),
        ("MASK", source["mask"]),
    ]:
        text = text.replace(name, word)
    dest = HERE / "RuntimeBitsSource.lean"
    if args.write:
        dest.write_text(text)
    elif dest.read_text() != text:
        raise SystemExit(
            "runtime division, shift or mask changed; regenerate and verify the proof"
        )
    print(
        "Matched source division, signed shift, mask and aggregate arms; lifted a reversed shift control."
    )


if __name__ == "__main__":
    main()
