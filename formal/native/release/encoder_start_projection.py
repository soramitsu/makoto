"""Lift all forty bytes of encoder::start's indirect result, including its padding."""
import re
from core_arm import run as machine
from core_expr import Terms, typename
from core_memory import StructReturn
from core_source import inputs
from macho import require


class CompleteSlot(StructReturn):
    def slot(self, terms, registers):
        return self.join(terms,list(reversed(registers[-2])))


def projection(image, core, fid, entry):
    pc,code=entry
    terms=Terms()
    function=core['fns'][fid]
    _,registers,domain=inputs(core,function,terms)
    result=CompleteSlot(core,function['ret'])
    require(result.fields==[(0,4,32),(8,8,64),(16,8,64),(24,1,1),(25,1,1),(32,8,64)] and result.size==40,
            'unexpected Darwin Writer layout')
    result.start(terms,registers)
    visited=set()
    paths,refused=machine(code,registers,terms,domain,320,False,pc,image,result,
                          record_return=lambda _,counts:visited.update(counts))
    require(paths and not refused and visited==set(range(len(code)//4)),'partial encoder initializer')
    cover,raw=terms.outcomes(paths,320)
    live={cover.name,raw.name}
    lines=[]
    for t,expr in reversed(terms.lines):
        if t.name in live:
            lines.append(f'  let {t.name} : {typename(t.width)} := {expr}')
            live.update(re.findall(r'\b\w+\b',expr))
    require(terms.vars.keys() & live <= {'a0','a1'}, 'Writer initialization reads dirty output or scratch registers')
    return '\n'.join(['def native (a0 a1 : BitVec 64) : Bool × BitVec 320 :=',*reversed(lines),
                      f'  ({cover.name},{raw.name})'])
