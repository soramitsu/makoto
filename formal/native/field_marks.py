"""Check nested field reservation, overlapping backpatch and encoder sealing."""
from core_binding import binding_digest
from itertools import product
import os
from pathlib import Path
import subprocess

from collection_calls import State, Ptr, bytes_of
from crc16 import require
from flow import linkage
from text_object import call
from utf8 import Routine

HERE=Path(__file__).resolve().parent


def reservation(r,writer):
    if writer:
        # Return the old cursor and parent in X0/X1 on every path, including
        # an already failed writer. Output descriptor is accessed for len only.
        r.fixed(0,[0xaa0103e9,0xaa0003e8,0xf9400800,0xf9401101,0x3940610a,0x3400004a,0xd65f03c0,
                   0xf940052a,0xb9400109,0x340001c9,0xeb00015f,0x540001e9,0x5280002a,0xab00014a,0x54000262])
        # On success store pos+reserved. CCMP with NZCV=0 if layout==Compact
        # followed by CSET NE produces oldCompact || layout==Compact.
        r.fixed(0x3c,[0xf900090a,0x3940650a,0x7100053f,0x7a401940,0x1a9f07e9,0x39006509,0xf9001100,
                      0xd65f03c0,0xeb00014a,0xfa482940,0x540000a2])
        # A failed reservation sets failed and still records newly opened mark,
        # exactly as the source assignment after advance. No output data writes.
        r.fixed(0x68,[0x52800029,0x39006109,0xf9001100,0xd65f03c0,0x5280010a,0xab00014a,0x54fffde3])
    else:
        # Fixed uses subs/ccmp-HS; compact/dense take len>pos. The final
        # checked ADD is covered by reservation_bounds below in both cases.
        r.fixed(0,[0xf9400408,0x34000102,0xeb01011f,0x54000129,0x52800028,0xab010101,0x54000182,0x52800020,
                   0xd65f03c0,0xeb010108,0xfa482900,0x54000082,0xd2800000,0xd2800001,0xd65f03c0,0x52800108,
                   0xab010101,0x54fffec3])
    return len(r.seen)


def patch(r,prefix,imports):
    # X19=len. ANDS X13,X3,#0xffffffff checks the Layout discriminant. CSINC
    # gives reserved=8 for Fixed and 1 otherwise. X12=len-child survives the
    # first check; failing returns None before touching caller data.
    r.fixed(0,[0xd10183ff,0xa90167fa,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf9400413,
               0xf2407c6d,0x52800109,0x9a9f052b,0xeb02026c,0x54000182,0xd2800009,0xd280000a,
               0xaa0903e0,0xaa0a03e1,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0xa94167fa,0x910183ff,
               0xd65f03c0])
    # X8=childEnd, X10=at+reserved, X3=size, W2=(layout != Fixed).
    # SUBS/B.LO and CMP/B.HI exclude the two invalid prefix spans.
    r.fixed(0x60,[0xaa0203e8,0xd2800009,0xd280000a,0xeb01004e,0x54fffe63,0xeb0e017f,0x54fffe28,
                  0xab01016a,0x54000ce2,0xeb0a0103,0x54000de3,0xf10001bf,0x1a9f07e2,0xb40001ad])
    # The checked LengthWrite width recurrence uses the same 128 threshold
    # and both shift immediates; X13=width, X20=extra=width-reserved.
    r.fixed(0x98,[0x5280002d,0xf102007f,0x540000c3,0xaa0303e9,0xd34efd2e,0xd347fd29,0x910005ad,
                  0xb5ffffae,0xcb0b01b4,0xeb0c029f,0x54fffba8,0x14000005,
                  0x5280010d,0xcb0b01b4,0xeb0c029f,0x54fffb08])
    # extra==0 jumps straight to writing the prefix, as does an empty
    # child. Otherwise room for extra implies len-extra>=child. Pointers are
    # in the same buffer, destination=source+extra>source. The absolute
    # address difference selected by CSEL is extra. Width<=10 and size>=128
    # imply extra<size, hence memcpy and the scalar fallback are unreachable.
    r.fixed(0xd8,[0xf9400016,0xeb0b01bf,0xaa0803f5,0x54000360,0xeb0a011f,0x54000329,0xeb140269,
                  0x54000183,0xeb09011f,0x54000148,0x8b0a02c9,0x8b140120,0xcb0d016b,0xeb09001f,
                  0x9a8b828b,0xeb03017f,0x540002e2,0xeb09001f,0x54000382])
    # X0=&out/start; X1=at; W2=compact; X3=size. Retained ABI calls are
    # all to the very same independently verified native prefix writer.
    r.fixed(0x150,[0xa9004ff6,0x910003e0])
    require(call(r,0x158)==prefix,"wrong no-shift prefix producer")
    r.fixed(0x15c,[0xf2401c1f,0x54fff6a0,0xab15028a,0x54000822,0x52800029,0x17ffffb3])
    # Preserve at, layout and child size in X23/X24/X25 around memmove;
    # X0 is destination, X1=old child start and X2=size. Rebuild the
    # descriptor and restore prefix arguments, then return child+extra.
    r.fixed(0x190,[0xaa0103f7,0xaa0903e1,0xaa0203f8,0xaa0303e2,0xaa0303f9])
    require(imports.get(call(r,0x1a4))=="_memmove","overlapping move is not real libc memmove")
    r.fixed(0x1a8,[0xaa1803e2,0xaa1903e3,0xaa1703e1,0xa9004ff6,0x910003e0])
    require(call(r,0x1bc)==prefix,"wrong backpatch prefix producer")
    r.fixed(0x1c0,[0xf2401c1f,0x54fffd01,0x17ffff9b])
    return len(r.seen)


class Marker(State):
    def __init__(self,name,layout,failed,marked,matching,ok):
        super().__init__(name,layout,False,ok,0,0,0,0,0)
        self.failed,self.marked,self.match=failed,marked,matching
        self.sizes.update({"state":40,"schemaDesc":16})
        self.init("schemaDesc",bytes_of("schema",8)+bytes_of("schemaLen",8))
        self.original=(bytes_of(layout,8)+bytes_of("alignment",8)+bytes_of("pos",8)+[failed,marked]
                       +[("padding",i) for i in range(6)]+bytes_of("open",8))
        self.init("state",self.original)
        self.x.update({0:Ptr("state"),1:Ptr("desc"),2:Ptr("schemaDesc") if name=="seal" else "markAt",3:"parent"})

    def order(self,a,b):
        if (a,b)==("open","markAt"):
            return 0 if self.match else -1
        return super().order(a,b)

    def extra(self,w):
        if w==0xb100051f:  # CMN X8,#1, used only for Z when open == usize::MAX
            require(self.kind=="seal" and self.x[8]=="open","invalid sentinel test")
            self.cmp=0 if self.match else 1
        elif w==0xf2401c1f:  # TST X0,#255
            self.cmp=self.x[0]
        else:
            return False
        return True

    def store(self,p,bs):
        if isinstance(p,Ptr) and p.area=="state":
            require(self.kind=="finish_field" and (p.off,len(bs)) in ((16,8),(24,1),(25,1),(32,8)),
                    "write through readonly Writer or outside its fields")
            self.range(p,len(bs))
            for j,b in enumerate(bs):
                self.mem[p.area,p.off+j]=b
        else:
            super().store(p,bs)

    def callee(self):
        x=self.x
        require(self.read(x[0],16)==self.read(Ptr("desc"),16),"wrong archive descriptor")
        if self.kind=="seal":
            layout=0 if self.layout==1 and not self.marked else self.layout
            require(self.read(x[1],16)==self.read(Ptr("schemaDesc"),16)
                    and (x[2],x[3],x[4])==(layout,"alignment","pos"),"wrong native frame arguments")
        else:
            require((x[1],x[2],x[3])==("markAt","pos",self.layout),"wrong nested backpatch")
        self.count+=1
        self.x={i:v for i,v in x.items() if 19<=i<=29 or i==31}
        self.x.update({0:self.ok,1:"rawResult",30:"continuation"})
        self.cmp=None
        self.q={}

    def verify(self):
        calls=not self.failed and self.match
        state=self.original.copy()
        if self.kind=="seal":
            require((self.x[0],self.x[1])==((self.ok,"rawResult") if calls else (0,0)),"wrong forwarded frame result")
        else:
            if not self.failed:
                if not calls or not self.ok:
                    state[24]=1
                if calls:
                    state[32:40]=bytes_of("parent",8)
                    if self.ok:
                        state[16:24]=bytes_of("rawResult",8)
                        if self.layout==1:
                            state[25]=1
            require(self.x[0]==0,"wrong Unit return")
        require(self.count==calls and self.read(Ptr("state"),40)==state,"wrong Writer post-state or call")
        return self.count + 2*state[24] + 4*state[25]


def bind(core):
    fns=[f for f in core["fns"] if f["name"]["module"] in ("payload","encoder") and
         f["name"]["name"] in ("begin_field","finish_field","seal")]
    types=[t for t in core["types"] if any(t.get(k,{}).get("name",{}).get("name") in
                                            ("Writer","Mark","Layout","Option") for k in ("Struct","Enum"))]
    require(binding_digest(core, [fns, types]) == "23c570adfa634f0383a958ff78b4d7ee9a1162fb379e4ffe3dabcf17165e42d6",
            "Core field methods or data types changed")


def wrappers(routine, pp):
    res={}
    kernels=[]
    for name in ("finish_field","seal"):
        r=routine("encoder",name)
        target=pp.base if name=="finish_field" else routine("frame","seal_frame").base
        rows=[]
        for args in product(range(3),range(2),range(2),range(2),range(2)):
            state=Marker(name,*args)
            state.exec(r,target)
            rows.append(state.verify())
        res["encoder::"+name]=len(r.seen)
        require(len(r.seen)==len(r.words),"uninterpreted finalization wrapper")
        kernels.append(f"""def {name}States : Array Nat := #{rows}
theorem {name}_fields : ∀ (l : Fin 3) (failed marked match_ ok : Bool),
    {name}States[(((l.val*2+failed.toNat)*2+marked.toNat)*2+match_.toNat)*2+ok.toNat]! =
      fields {str(name=="seal").lower()} (l.val==1) failed marked match_ ok := by decide +kernel
""")
    return res,kernels


def prove(out,kernels):
    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    formal=HERE.parent/"lean"
    file=out/"FieldMarksCandidate.lean"
    file.write_text((HERE/"FieldMarks.lean.inc").read_text()+"\n"+"\n".join(kernels))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(formal/".lake/build/lib/lean")]))
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-R",str(out),"-o",str(file.with_suffix(".olean")),
                    str(file)],cwd=formal,env=env,check=True)
    subprocess.run(["lake","env","leanchecker","FieldMarksCandidate"],cwd=formal,env=env,check=True)


def run(img,core,out):
    bind(core)
    entries=img.core_entries(core)
    ids={(f["name"]["module"],f["name"]["name"]):i for i,f in enumerate(core["fns"])}
    def routine(m,n): return Routine(*entries[ids[m,n]])
    pp=routine("payload","finish_field")
    imports,_=linkage(img)
    res={"payload::begin_field":reservation(routine("payload","begin_field"),False),
         "encoder::begin_field":reservation(routine("encoder","begin_field"),True),
         "payload::finish_field":patch(pp,routine("payload","put_prefix").base,imports)}
    rows,kernels=wrappers(routine,pp)
    res.update(rows)
    prove(out,kernels)
    return res
