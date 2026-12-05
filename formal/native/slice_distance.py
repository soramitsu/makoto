"""Compose the checked unsigned pointer-distance lemma with an ARM64 copy branch."""
from crc16 import signed
from macho import require
from prepared_frame import lit


def branch(state,symbol,pc,code,src,dest,size,cap,off,src_len,eq_guard):
    """Prove the taken disjoint path and project out dead flag/scratch values.

    Xs=source, Xd=destination and Xn=count are authenticated by the caller's
    symbolic trace. The matched SUB/SUBS/CSEL form the absolute unsigned
    distance. The immutable/mutable loan domain supplies disjoint whole slices.
    """
    i=pc
    if eq_guard:
        eq,b=code[i:i+2]
        require(eq&0xffe0fc1f==0xeb00001f and b&0xff00001f==0x54000000,"invalid prior CMP;B.EQ")
        i+=2
    sub,subs,mux,cmp_,bhi=code[i:i+5]
    rs,rd=(sub>>5)&31,(sub>>16)&31
    diff,neg=sub&31,subs&31
    length=(cmp_>>16)&31
    require(rs!=rd and diff!=neg and diff<18 and neg<18 and sub&0xffe0fc00==0xcb000000 and
            subs==(0xeb000000+(rs<<16)+(rd<<5)+neg) and
            mux==(0x9a808000+(diff<<16)+(neg<<5)+diff) and
            cmp_==(0xeb00001f+(length<<16)+(diff<<5)) and bhi&0xff00001f==0x54000002,
            "malformed disjoint-copy distance branch")
    if eq_guard:
        require(eq==(0xeb00001f+(rs<<16)+(rd<<5)),"equality shortcut uses the wrong pointers")
    require(diff not in (rs,rd,length) and neg not in (rs,rd,length),"scratch-register alias")
    state.eq(state.reg[rs],src)
    state.eq(state.reg[rd],dest)
    state.eq(state.reg[length],size)
    for pred in (state.op(size,"!=",lit(0)),state.op(off,"<=",cap),
                 state.op(size,"<=",state.op(cap,"-",off)),state.op(size,"<=",src_len)):
        state.goals.append(pred.term)
    for r in (diff,neg):
        state.reg.pop(r,None)
    state.c=state.z=None
    state.seen.update((symbol,j) for j in range(pc,i+5))
    return i+4+signed((bhi>>5)&0x7ffff,19)
