"""Lift division, shift, bit-mask, aggregate, and Boolean Rust interpreter arms."""

import argparse
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
from runtime_arithmetic import BIG_BINARY, BIG_SHIFT, block
from runtime_frames import compact

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RVALUE_SIGNATURE = "fn rvalue(&mut self, fr: &mut Frame<'p>, s: &Stmt, dst: LocalId, rv: &Rvalue) -> X<Slot<'p>> {"
# The end of Rvalue::Coerce for an arbitrary-precision destination.
BIG_COERCE = """
    if to.is_big() {
        let n = match v {
            Value::BigInt(n, _) => n,
            v => Box::new(Self::big_of(&v)?.0),
        };
        if *to == Ty::BigUint && n.is_negative() {
            return Err(Self::fault(fr, s, FaultClass::Overflow));
        }
        return Ok(Slot::Val(Value::BigInt(n, *to == Ty::BigUint)));
    }
"""


def check_slot_transfers(value, exec_source):
    # TypeErasure.TOp observes copies and constants as values. Sharing preserves
    # that model when reads see the same payload and writes first detach it.
    # Borrowed slots can be copied without copying the payload. Both a move
    # out of the slot and a projected write must materialize an owned value.
    value = re.sub(r"//[^\n]*", "", value)
    machine = re.sub(r"//[^\n]*", "", exec_source)
    rules = [
        (machine, "fn operand_slot(&mut self, fr: &mut Frame<'p>, o: &Operand) -> X<Slot<'p>> {", """
            let (Operand::Copy(l) | Operand::Move(l)) = o else {
                return self.operand(fr, o).map(Slot::Val);
            };
            let Some(slot) = fr.slots.get_mut(l.index()).filter(|slot| slot.value().is_some()) else {
                return internal(format!("{}: local #{} has no executable value", fr.f.name, l.0));
            };
            Ok(if matches!(o, Operand::Move(_)) {
                std::mem::replace(slot, Slot::Uninit)
            } else {
                slot.snapshot()
            })
        """),
        (value, "#[derive(Clone, Debug, PartialEq)]\npub(crate) enum Slot<'p> {", """
            Uninit, Val(Value), Shared(Arc<Value>), Borrowed(&'p Value), Ghost(SpecValue), GhostUnknown(String),
        """),
        (value, "pub fn value(&self) -> Option<&Value> {", """
            match self { Self::Val(v) => Some(v), Self::Shared(v) => Some(v), Self::Borrowed(v) => Some(v), _ => None, }
        """),
        (value, "pub fn take_value(&mut self) -> Option<Value> {", """
            self.value()?;
            match std::mem::replace(self, Self::Uninit) {
                Self::Val(v) => Some(v),
                Self::Shared(v) => Some(Arc::unwrap_or_clone(v)),
                Self::Borrowed(v) => Some(v.clone()),
                _ => unreachable!("checked executable slot"),
            }
        """),
        (value, "pub fn value_mut(&mut self) -> Option<&mut Value> {", """
            if let Self::Borrowed(v) = self {
                *self = Self::Val((*v).clone());
            }
            match self { Self::Val(v) => Some(v), Self::Shared(v) => Some(Arc::make_mut(v)), _ => None, }
        """),
        (value, "pub fn snapshot(&mut self) -> Self {", """
            if let Self::Val(v @ (Value::Array(_) | Value::Struct(..) | Value::Variant(..) | Value::Vec(..) | Value::Box(_))) = self {
                let value = std::mem::replace(v, Value::Unit);
                *self = Self::Shared(Arc::new(value));
            }
            self.clone()
        """),
    ]
    for source, sig, body in rules:
        if compact(block(source, sig)) != compact(sig + body + "}"):
            raise ValueError(f"unsupported executable slot representation or transfer: {sig}")

    sig = RVALUE_SIGNATURE
    function = block(machine, sig)
    dispatch = block(function, "match rv {")
    use = "Rvalue::Use(o) => return self.operand_slot(fr, o),"
    # The arbitrary-precision arms return early, always a Slot::Val value or an
    # error. Match each in full. Every other result, including every machine
    # word, must still leave through the common wrapper.
    machine_arms = compact(dispatch)
    for arm in (BIG_COERCE, BIG_BINARY, BIG_SHIFT):
        if machine_arms.count(compact(arm)) != 1:
            raise ValueError("unsupported arbitrary-precision rvalue arm")
        machine_arms = machine_arms.replace(compact(arm), "")
    if (compact(function) != compact(sig + dispatch + ".map(Slot::Val)}")
            or not machine_arms.startswith(compact("match rv {" + use))
            or machine_arms.count("return") != 1):
        raise ValueError("unsupported rvalue slot wrapping or operand dispatch")


def paths(value, types, exec_source):
    check_slot_transfers(value, exec_source)
    value = re.sub(r"//[^\n]*", "", value)

    def arm(signature, pattern, src=value):
        found = re.fullmatch(
            pattern, compact(block(src, signature)[len(signature) : -1])
        )
        if not found:
            raise ValueError(f"unsupported source operation {signature}")
        return found.groups()

    # BIG_COERCE must not be entered for a machine destination.
    arm("pub fn is_big(&self) -> bool {", r"matches!\(self,Ty::BigInt\|Ty::BigUint\)", re.sub(r"//[^\n]*", "", types))
    arith = block(value, "pub fn arith(op: BinOp, t: IntTy, a: i128, b: i128) -> Result<i128, FaultClass> {")
    (operator,) = arm(
        "BinOp::Div | BinOp::Rem => {",
        r"ifb==0\|\|\(t\.signed\(\)&&a==t\.min\(\)&&b==-1\)\{returnErr\(FaultClass::DivZero\);\}Ok\(ifop==BinOp::Div\{a([/%])b\}else\{a%b\}\)",
        arith,
    )
    (limit, direction) = arm(
        "BinOp::Shr => {",
        r"ifb<0\|\|b(>=|>)t\.bits\(\)asi128\{returnErr\(FaultClass::Shift\);\}Ok\(a(>>|<<)b\)",
        arith,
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
        r'matchself\{IntTy::I128=>v,IntTy::U128=>\{assert!\(v>=0,"u128reductionofanegativevalueisnotrepresentableasi128"\);v\}'
        r"_=>\{letm=1i128<<self\.bits\(\);letr=v\.rem_euclid\(m\);ifself\.signed\(\)&&r>self\.max\(\)\{r-m\}else\{r\}\}\}",
        re.sub(r"//[^\n]*", "", types),
    )
    masks = re.findall(
        r"BinOp::BitAnd=>Ok\(from_bits\(t,bits_of\(t,a\)([&|^])bits_of\(t,b\)\)\),",
        compact(arith),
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
    # Exercise each storage path and the common rvalue wrapper independently.
    mutants = [
        ("matches!(o, Operand::Move(_))", "matches!(o, Operand::Copy(_))", True),
        ("Self::Shared(Arc::new(value))", "Self::Shared(Arc::new(Value::Unit))", False),
        ("Self::Borrowed(v) => Some(v),", "Self::Borrowed(_) => None,", False),
        ("Self::Borrowed(v) => Some(v.clone()),", "Self::Borrowed(_) => Some(Value::Unit),", False),
        ("std::mem::replace(self, Self::Uninit)", "self.clone()", False),
        ("*self = Self::Val((*v).clone());", "*self = Self::Val(Value::Unit);", False),
        ("Rvalue::None => Ok(Value::Option(None)),", "Rvalue::None => return Ok(Slot::Uninit),", True),
        ("if to.is_big() {", "if to.is_big() || matches!(to, Ty::Int(_)) {", True),
        ("return Ok(Slot::Val(Value::Bool(compare_big(*op, x, y))))", "return Ok(Slot::Uninit)", True),
    ]
    for original, wrong, in_machine in mutants:
        candidate = machine if in_machine else val
        if candidate.count(original) != 1:
            raise ValueError(f"expected unique slot mutant target: {original}")
        mutant = candidate.replace(original, wrong)
        mutant_inputs = (val, mutant) if in_machine else (mutant, machine)
        try:
            check_slot_transfers(*mutant_inputs)
        except ValueError:
            continue
        raise ValueError(f"accepted slot transfer mutant: {wrong}")
    carrier = "matches!(self, Ty::BigInt | Ty::BigUint)"
    if ty.count(carrier) != 1:
        raise ValueError("expected unique arbitrary-precision carrier test")
    try:
        paths(val, ty.replace(carrier, "matches!(self, Ty::BigInt | Ty::BigUint | Ty::Int(_))"), machine)
    except ValueError:
        pass
    else:
        raise ValueError("accepted a machine integer as an arbitrary-precision carrier")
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
        f"Matched arithmetic, aggregates and whole-slot transfers. Lifted a reversed shift and rejected {len(mutants)} slot mutants "
        "and one carrier mutant. Arbitrary-precision arms are matched as text outside the lifted word operations."
    )


if __name__ == "__main__":
    main()
