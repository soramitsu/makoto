"""Read the implicit well-formedness rules from the Core and Ukehi sources."""
import argparse
import math
import re
from pathlib import Path

from goal_connectives import body, parse
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
CRATES = HERE.parents[3] / 'crates'
OUTPUT = HERE / 'WellFormedSource.lean'


def variants(arm):
    return [entry.strip().removeprefix('IntTy::').lower() for entry in arm.split('|')]


def limits(source):
    (decl,) = re.search(r'pub enum IntTy \{([^{}]+)\}', source).groups()
    words = [w.lower() for w in re.findall(r'(\w+)\s*,', decl)]
    widths = {}
    branches, = parse(r'matchself\{(.*)\}', body(source, 'bits'))
    for branch in branches.rstrip(',').split(','):
        names, val = parse(r'((?:IntTy::\w+\|?)+)=>(\d+)', branch)
        for word in variants(names):
            if word in widths:
                raise ValueError(f'duplicate integer width for {word}')
            widths[word] = int(val)
    signed, = parse(r'matches!\(self,((?:IntTy::\w+\|?)+)\)', body(source, 'signed'))
    if set(widths) != set(words) or not set(variants(signed)) <= set(words):
        raise ValueError('integer width and sign tables do not cover the Core machine integers')
    parse(re.escape('ifself.signed(){i128::MIN>>(128-self.bits())}else{0}'),body(source, 'min'))
    parse(r'matchself\{IntTy::U128=>panic!\("[^"]*"\),_ifself.signed\(\)=>i128::MAX>>\(128-self.bits\(\)\),'
          r'_=>\(1i128<<self.bits\(\)\)-1,\}',body(source, 'max'))
    parse(re.escape('BigInt::from(self.min())'),body(source, 'min_big'))
    parse(re.escape('matchself{IntTy::U128=>BigInt::from(u128::MAX),_=>BigInt::from(self.max()),}'),
          body(source, 'max_big'))
    lines = []
    for word in words:
        w = widths[word]
        if word in variants(signed):
            lo, hi = -(2**127) >> (128-w), (2**127-1) >> (128-w)
        else:
            lo, hi = 0, 2**w-1
        if word == 'u128':
            hi = 2**128-1
        lines.append(f'  | .{word} => ({lo}, {hi})')
    return '\n'.join(lines)


def read_cases(source):
    visit = body(source,'wf')
    (arms,) = parse(r'letw=\|\|Bv::new\(format!\("w\{depth\}"\)\);Ok\(matcht\{(.*)\}\)',visit)
    # Split at top-level type cases only. A nested Ty::Int test selects the slice bound.
    # BigInt has the case of MathInt and BigUint the case of MathNat.
    keys = ['Unit|Ty::Bool|Ty::BigInt|Ty::MathInt','Enum(id)','Int(it)','MathNat|Ty::BigUint','Refined(id)','Array(el,n)',
            'Slice(el)','Seq(el)','Option(el)','Struct(id)','Box(el)|Ty::Shared(el)',
            'Mutex(_)|Ty::Atomic(_)|Ty::Task(_)','Vec(el)','MathMap(kt,vt)','MathSet(el)']
    parts = re.split(r'Ty::('+'|'.join(map(re.escape,keys))+r')=>',arms)
    if parts[0] or parts[1::2] != keys:
        raise ValueError('unexpected set of Ukehi type cases')
    return {k.split('(')[0].split('|')[0]:v.rstrip(',') for k,v in zip(parts[1::2],parts[2::2])}


def extract(source):
    source = re.sub(r'^[ \t]*//[^\n]*', '', source, flags=re.M)
    cases = read_cases(source)
    identity, = parse(r'Term::(True|False)', cases['Unit'])
    parse(re.escape('Term::True'), cases['Mutex'])
    parse(re.escape('wf(p,el,e,depth,span)?'), cases['Box'])
    parse(re.escape('{letk=w();letv=Bv::new(format!("v{depth}"));'
          'letlookup=app(Term::Const("Makoto.V2.Map.get"),vec![e.clone(),k.var()]);'
          'letpresent=eq(lookup,app1("some",v.var()));'
          'letentry=conj(vec![wf(p,kt,&k.var(),depth+1,span)?,wf(p,vt,&v.var(),depth+1,span)?]);'
          'letvalues=quant_guarded(v,carrier(p,vt,span)?,vec![present],entry);'
          'letentries=quant_guarded(k,carrier(p,kt,span)?,vec![],values);'
          'conj(vec![app1("Makoto.V2.Set.finite",app1("Makoto.V2.Map.dom",e.clone())),entries])}'), cases['MathMap'])
    flag, = parse(re.escape('{letx=w();letmember=eq(app(Term::Const("Makoto.V2.Set.contains"),'
          'vec![e.clone(),x.var()]),Term::B') + '(True|False)' +
          re.escape(');letbody=wf(p,el,&x.var(),depth+1,span)?;'
          'letentries=quant_guarded(x,carrier(p,el,span)?,vec![member],body);'
          'conj(vec![app1("Makoto.V2.Set.finite",e.clone()),entries])}'), cases['MathSet'])
    enum_op, = parse(
        re.escape('{guarded(Expanding::Wf,*id,span,||{leted=enum_def(p,*id,span)?;letmutarms=Vec::new();'
                  'forkin0..ed.variants.len()asu32{letmutparts=Vec::new();for(i,fty)ined.payload(k).iter().enumerate(){'
                  'let(v,_)=payload_of(p,t,e.clone(),k,iasu32,span)?;parts.push(wf(p,fty,&v,depth,span)?);}'
                  'letbody=conj(parts);if!body.is_true(){arms.push(') + '(imp|and)' +
        re.escape('(has_variant(p,t,e.clone(),k,span)?,body));}}Ok(conj(arms))})?}'), cases['Enum'])
    guard = {'imp': '→', 'and': '∧'}[enum_op]
    parse(re.escape('conj(vec![le(int(it.min_big()),e.clone()),le(e.clone(),int(it.max_big()))])'),cases['Int'])
    lower, = parse(r'le\(int\((\d+)\),e.clone\(\)\)',cases['MathNat'])
    parse(re.escape('{letr=refine_def(p,*id,span)?;conj(vec![wf(p,&r.base,e,depth,span)?,pred_claim(p,Pred::Named(*id),e,span)?])}'),cases['Refined'])
    intro = re.escape('{letb=w();letbody=wf(p,el,&seq_get(e.clone(),b.var()),depth+1,span)?;')
    def guards(stop):
        return (r'quant_guarded\(b.clone\(\),Carrier::Int,vec!\[le\(int\((\d+)\),b.var\(\)\),(lt|le)\(b.var\(\),'
                +re.escape(stop)+r'\)\],body\)')
    array_lo, array_op = parse(intro+'letq='+guards('int(*n)')+re.escape(';conj(vec![eq(seq_len(e.clone()),int(*n)),q])}'), cases['Array'])
    slice_lo, slice_op, wide_bits, byteword, cap = parse(intro+'letq='+guards('seq_len(e.clone())')+
        r';letlimit:BigInt=ifwide_slices\(p\)\{BigInt::from\(u(32|64)::MAX\)\}else'+
        r'if\*\*el==Ty::Int\(IntTy::(U8|U16)\)\{MAX_SCRATCH_BYTES\.into\(\)\}else\{(\d+)\.into\(\)\}'+
        re.escape(';conj(vec![le(int(0),seq_len(e.clone())),le(seq_len(e.clone()),int(limit)),q])}'),cases['Slice'])
    parse(re.escape('ifmatches!(ty.base(p),Ty::Vec(_)){Term::Proj(Box::new(value),"elems".into())}else{value}'),
          body(source, 'elements'))
    vec_lo, vec_op, vec_bits = parse(
        re.escape('{letelems=elements(p,t,e.clone());letcap=app1("Makoto.V2.cap",e.clone());letb=w();'
                  'letbody=wf(p,el,&seq_get(elems.clone(),b.var()),depth+1,span)?;letlen=seq_len(elems);letq=')
        +guards('len.clone()')+r';conj\(vec!\[le\(len,cap.clone\(\)\),le\(cap,int\(u(32|64)::MAX\)\),q\]\)\}',cases['Vec'])
    seq_lo, seq_op = parse(intro+guards('seq_len(e.clone())')+r'\}',cases['Seq'])
    parse(re.escape('{letb=w();letbody=wf(p,el,&b.var(),depth+1,span)?;quant_guarded(b.clone(),carrier(p,el,span)?,vec![eq(e.clone(),app1("some",b.var()))],body)}'),cases['Option'])
    # The ordinary shape below describes fields outside a recursive link.
    # RecursiveField.resolved_domain requires the child's full equation.
    parse(re.escape('guarded(Expanding::Wf,*id,span,||{lets=struct_def(p,*id,span)?;'
                    'ifletSome(tail)=recursive::tail(p,*id,s)?{returnrecursive::struct_wf(p,s,tail,e,depth,span);}'
                    'letmutparts=Vec::new();'
                    'for(i,f)ins.fields.iter().enumerate(){letfname=format!("f_{}",names::field_component(s,i,span)?);'
                    'parts.push(wf(p,&f.ty,&Term::Proj(Box::new(e.clone()),fname),depth,span)?);}Ok(conj(parts))})?'),cases['Struct'])
    limit, = re.search(r'pub const MAX_SCRATCH_BYTES: u32 = ([\d \t*]+);',source).groups()
    factors = [int(n.strip()) for n in limit.split('*')]
    cmp = {'lt':'<','le':'≤'}
    return f'''-- Generated by well_formed_types.py from Ukehi wf and the Core word limits.
import audit.NativeProof.WellFormedTypes

namespace NativeProof.WellFormedSource
open WellFormedTypes Makoto.Seq

def bounds : Word → Int × Int
{limits(source)}

-- The result of Ukehi's wide_slices(p) is an explicit input.
def implicitDomain (wide : Bool) : {{α : Type}} → Shape α → α → Prop
  | _, .unrestricted _, _ => {identity}
  | _, .natural, x => {lower} ≤ x
  | _, .machine w, x => (bounds w).1 ≤ x ∧ x ≤ (bounds w).2
  | _, .refined base p, x => implicitDomain wide base x ∧ p x
  | _, @Shape.array _ _ elem n, xs => len xs = n ∧ ∀ i : Int, {array_lo} ≤ i → i {cmp[array_op]} (n : Int) → implicitDomain wide elem (get xs i)
  | _, @Shape.slice _ _ elem, xs => 0 ≤ len xs ∧
      len xs ≤ (if wide then {2**int(wide_bits)-1} else if isWord elem .{byteword.lower()} then {math.prod(factors)} else {cap} : Nat) ∧
      ∀ i : Int, {slice_lo} ≤ i → i {cmp[slice_op]} len xs → implicitDomain wide elem (get xs i)
  | _, @Shape.seq _ _ elem, xs => ∀ i : Int, {seq_lo} ≤ i → i {cmp[seq_op]} len xs → implicitDomain wide elem (get xs i)
  | _, .map key value, m => Makoto.V2.Set.finite (Makoto.V2.Map.dom m) ∧
      ∀ k v, Makoto.V2.Map.get m k = some v → implicitDomain wide key k ∧ implicitDomain wide value v
  | _, .set elem, s => Makoto.V2.Set.finite s ∧
      ∀ x, Makoto.V2.Set.contains s x = {flag.lower()} → implicitDomain wide elem x
  | _, .option elem, x => ∀ y, x = some y → implicitDomain wide elem y
  | _, .field project elem rest, x => implicitDomain wide elem (project x) ∧ implicitDomain wide rest x
  | _, .erased elem, x => implicitDomain wide elem x
  | _, @Shape.vector _ _ elem, v => len v.elems ≤ Makoto.V2.cap v ∧ Makoto.V2.cap v ≤ {2**int(vec_bits)-1} ∧
      ∀ i : Int, {vec_lo} ≤ i → i {cmp[vec_op]} len v.elems → implicitDomain wide elem (get v.elems i)
  | _, .payload active project elem rest, x =>
      (active x {guard} implicitDomain wide elem (project x)) ∧ implicitDomain wide rest x

end NativeProof.WellFormedSource
'''


MUTATIONS = [
    ('vec![e.clone(), x.var()]), Term::BTrue', 'vec![e.clone(), x.var()]), Term::BFalse'),
    ('Ty::MathNat | Ty::BigUint => le(int(0), e.clone())', 'Ty::MathNat | Ty::BigUint => le(int(1), e.clone())'),
    ('lt(b.var(), int(*n))], body);', 'le(b.var(), int(*n))], body);'),
    ('else if **el == Ty::Int(IntTy::U8) {', 'else if **el == Ty::Int(IntTy::U16) {'),
    ('65535.into()', '65534.into()'),
    ('BigInt::from(u64::MAX)', 'BigInt::from(u32::MAX)'),
    ('le(cap, int(u64::MAX))', 'le(cap, int(u32::MAX))'),
    ('arms.push(imp(has_variant(', 'arms.push(and(has_variant('),
    ('IntTy::U64 | IntTy::I64 | IntTy::Usize => 64,', 'IntTy::U64 | IntTy::I64 | IntTy::Usize => 63,'),
    ('IntTy::U128 | IntTy::I128 => 128,', 'IntTy::U128 | IntTy::I128 => 127,'),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--mutations', action='store_true')
    args = parser.parse_args()
    source = '\n'.join((CRATES/name).read_text() for name in ['ukehi/src/render.rs','makoto-core/src/ty.rs','makoto-core/src/exec.rs'])
    generated = extract(source)
    if args.write:
        OUTPUT.write_text(generated)
    elif OUTPUT.read_text() != generated:
        raise ValueError('Ukehi type rules changed; regenerate and review')
    if args.mutations:
        for old, new in [
            ('return recursive::struct_wf(p, s, tail, e, depth, span);', 'return Ok(Term::True);'),
            ('recursive::tail(p, *id, s)?', 'None'),
            ('Ty::MathNat | Ty::BigUint => le(', 'Ty::BigUint => Term::True,\n        Ty::MathNat => le('),
            ('Ty::Unit | Ty::Bool | Ty::BigInt | Ty::MathInt => Term::True,',
             'Ty::BigInt => le(e.clone(), int(IntTy::I128.max_big())),\n        Ty::Unit | Ty::Bool | Ty::MathInt => Term::True,'),
        ]:
            if source.count(old) != 1:
                raise ValueError(f'missing unique type dispatch site: {old}')
            try:
                extract(source.replace(old, new))
            except ValueError:
                print(f'Type dispatch mutation refused: {old} -> {new}')
            else:
                raise ValueError(f'type dispatch mutation accepted: {new}')
        proof = 'WellFormedDomain'
        check_mutations(source,extract,OUTPUT.name,[OUTPUT.stem,proof],[(a,b,proof) for a,b in MUTATIONS])


if __name__ == '__main__':
    main()
