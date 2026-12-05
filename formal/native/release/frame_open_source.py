"""Bind open_frame's indirect Option result to its signed source predicate."""
import argparse
import json
import re
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from core_expr import Terms,boolean,num,typename
from frame_read import Reader,bind
from macho import require
from release.checksum_domains import cases
from release.header_writer import sat_module


def native(image,core):
    symbols,ids=bind(image,core)
    entry=symbols['open_frame']
    address,body=image.symbol(entry)
    terms=Terms()
    outputs=[num(0,64)]*3
    coverage,checks=boolean(False),boolean(True)
    traces,visited={},set()
    for sample in cases('open_frame'):
        run=Reader(image,ids,terms,'open_frame',sample)
        guard,claims,_=run.result(entry)
        visited.update(run.seen)
        stores=tuple(run.result_bytes[i].term for i in range(24))
        if guard in traces:
            require(traces[guard]==(claims,stores),'ambiguous native reader branch')
            continue
        traces[guard]=claims,stores
        coverage=terms.either(coverage,guard)
        checks=terms.both(checks,terms.either(terms.no(guard),claims))
        for index in range(3):
            value=num(0,64)
            for j in range(8):
                byte=terms.resize(stores[8*index+j],64)
                value=terms.op(value,'|||',terms.op(byte,'<<<',num(8*j,64)))
            outputs[index]=terms.select(guard,value,outputs[index])
    require(visited=={(entry,i) for i in range(len(body)//4)},'open_frame misses release instructions')
    checked=terms.both(coverage,checks)
    live={v.name for v in [checked,*outputs]}
    lets=[]
    for v,expr in reversed(terms.lines):
        if v.name in live:
            live.update(re.findall(r'\b\w+\b',expr))
            lets.append(f'  let {v.name} : {typename(v.width)} := {expr}')
    names='result input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC'
    require(set(terms.vars)&live <= set(names.split()),'unbound native reader input: '+str((set(terms.vars)&live)-set(names.split())))
    packed=' ++ '.join(v.name for v in outputs)
    src=f'''import FrameSuccessLink
import Std.Tactic.BVDecide
namespace Norito.Release.FrameOpen
open Norito.Release.FramePrimitives Norito.Release.HeaderContract
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
def observed ({names} : Word) : Bool × BitVec 192 :=
{chr(10).join(reversed(lets))}
  ({checked.name},{packed})
def validABI (input schema capacity schemaLen tag layout pad : Word) : Bool :=
  decide (input ≤ (18446744073709551615 : Word)-capacity ∧ schema ≤ (18446744073709551615 : Word)-schemaLen ∧
    tag ≤ 1 ∧ layout ≤ 2 ∧ pad ≤ 1 ∧ (capacity=0 ∨ input≠0))
def accept (cap used align tag layout size check pad crc : Word) : Bool :=
  let s := offsetValue (layout.setWidth 32) align
  decide (40 ≤ used ∧ used ≤ cap ∧ tag = 1 ∧ 40 ≤ s ∧ s ≤ used ∧ used-s = size ∧
    (s = 40 ∨ pad = 1) ∧ check = (if used=s then 0 else crc))
def reply (s l : Word) : BitVec 192 := (1 : Word) ++ s ++ l
theorem linked ({names} : Word) (abi : validABI input schema capacity schemaLen tag layout allPaddingZero = true) :
    let o := observed {names}
    o.1 && (o.2 == (if accept capacity used align tag layout size checksum allPaddingZero actualCRC then
      reply (offsetValue (layout.setWidth 32) align) layout else 0)) = true := by
  unfold validABI at abi
  unfold observed accept reply offsetValue
  bv_decide (config := {{binaryProofs := false,trimProofs := false,timeout := 480}})
end Norito.Release.FrameOpen
namespace FrameOpenAudit
'''+(HERE.parent/'core_axioms.lean.inc').read_text()+'''
run_cmd checkCoreAxioms `Norito.Release.FrameOpen.linked true
end FrameOpenAudit
'''
    return re.sub(r'\bWord\b','BitVec 64',src),dict(address=address,instructions=len(body)//4,paths=len(traces))
