"""Prove the public callers' rejection guards execute no writes or effectful calls."""
from pathlib import Path
import re
from core_expr import Terms,boolean,typename,num
from frame_write import PathProof,Sample,bind
from macho import require


def native(image,core,mode):
    names,ids=bind(image,core); t=Terms(); selected=[]
    for s in [Sample(),Sample(length=40),Sample(length=0),Sample(length=120),Sample(cap=20),
              Sample(length=125829120,cap=134217728,src=134217728),Sample(schema=9),Sample(src=3),
              Sample(length=80,src=100),Sample(align=3),Sample(align=3,length=100000000)]:
        st=PathProof(image,ids,t,mode,s);cond,holds=st.result(names[mode]); word=t.resize(st.reg[0].term,8)
        path=(cond,holds,word,boolean(bool(st.events)),st.reg[1].term if st.events else num(0,64))
        if path not in selected:selected.append(path)
    coverage=boolean(False); claims=boolean(True); calls=boolean(False);tag=num(0,8);used=num(0,64)
    for guard,holds,value,changes,count in selected:
        claims=t.both(claims,t.either(t.no(guard),holds))
        used=t.select(guard,count,used);tag=t.select(guard,value,tag);coverage=t.either(coverage,guard);calls=t.select(guard,changes,calls)
    coverage=t.both(coverage,claims)
    domain=st.conjunction(w.term for w in st.domain)
    def expression(name,ty,params):
        live=set(v.name for v in params);parts=[]
        for term,expr in reversed(t.lines):
            if term.name in live:
                parts.append(f'  let {term.name} : {typename(term.width)} := {expr}');live.update(re.findall(r'\b\w+\b',expr))
        variables=[v for v in t.vars if v in live];require(set(variables)<={'layout','align','cap','out','schema','src','schemaLen','srcLen','n'},'unexpected writer projection input')
        return '\n'.join([f'def {name} '+' '.join(f'({a} : BitVec 64)' for a in variables)+f' : {ty} :=',*reversed(parts),
                          '  '+('('+','.join(' '+v.name for v in params)+')' if len(params)>1 else params[0].name)]), ' '.join(variables)
    obs,args=expression('observed','Bool × BitVec 8 × Bool',[coverage,tag,calls]);dom,dargs=expression('valid','Bool',[domain]); ns='SealWriterRefusal' if mode=='seal_frame' else 'CopyWriterRefusal'
    ret,rargs=expression('returned','BitVec 64',[used])
    parameters='(layout align cap out schema src schemaLen srcLen n : BitVec 64)'; names='layout align cap out schema src schemaLen srcLen n'
    accepted='sealOK' if mode=='seal_frame' else 'writeOK'
    condition='schemaLen = 16 ∧ 40 ≤ s ∧ s ≤ n ∧ n ≤ cap ∧ n-s ≤ 67108864' if mode=='seal_frame' else 'n ≤ srcLen ∧ schemaLen = 16 ∧ 40 ≤ s ∧ s ≤ cap ∧ n ≤ cap-s ∧ n ≤ 67108864'
    length='n' if mode=='seal_frame' else '(offsetValue (layout.setWidth 32) align + n)'
    code=(f'import FramePrimitiveProjection\nimport Std.Tactic.BVDecide\nset_option linter.unusedVariables false\nset_option maxRecDepth 65536\n'
          f'set_option maxHeartbeats 4000000\nnamespace {ns}\nopen Norito.Release.FramePrimitives\n{obs}\n{ret}\n{dom}\n'
          f'def {accepted} (layout align cap schemaLen srcLen n : BitVec 64) :=\n  let s := offsetValue (layout.setWidth 32) align\n  decide ({condition})\n'
          f'theorem outcome {parameters} (h : valid {dargs} = true) :\n'
          f'    ((observed {args}).1 && ((observed {args}).2.1 == (if {accepted} layout align cap schemaLen srcLen n then 1 else 0)) &&\n'
          f'     ((observed {args}).2.2 == {accepted} layout align cap schemaLen srcLen n) &&\n'
          f'     (returned {rargs} == (if {accepted} layout align cap schemaLen srcLen n then {length} else 0))) = true := by\n'
          f'  unfold valid at h\n  unfold observed returned {accepted} offsetValue\n  bv_decide (config := {{binaryProofs := false,trimProofs := false,timeout := 300}})\n'
          f'end {ns}\nnamespace {ns}.Audit\n'+(Path(__file__).resolve().parents[1]/'core_axioms.lean.inc').read_text()+f'\nrun_cmd checkCoreAxioms `{ns}.outcome true\nend {ns}.Audit\n')
    return ns,code,args,dargs
