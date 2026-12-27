"""Extract returned ABI fields, indirect writes, and calls from the six linked tagged bodies."""
from itertools import product
import struct
from collection_calls import Ptr, value_of
from macho import require
from norito import sha
from release.container_tags import ReleaseTagged
from span_calls import Caller
from utf8 import Routine, VerificationError

READ = ('get_tagged', 'read_option', 'read_result')
WRITE = ('put_tagged', 'write_option', 'write_result')


def consistent(rows, key, value):
    require(rows.setdefault(key,value) == value, 'merged tag paths produce different observations')


class Writer(Caller):
    def store(self, p, bs):
        require(p.area=='stack', 'unaccounted store in tagged writer')
        super().store(p,bs)


def read_case(r, target, name, layout, opt, first, bound, tag, pr, order):
    ok = int(pr and order<=0)
    args = (name,layout,opt,first,bound,tag,ok)
    state = ReleaseTagged(args,pr,order)
    state.exec(r,target)
    state.verify()
    data = state.read(Ptr('out'),32)
    ret,t,start,end = [value_of(data[i:i+8]) for i in range(0,32,8)]
    if ret:
        require(t==tag and (start,end) in (('afterTag','afterTag'),('fieldStart','fieldEnd')),
                'unexpected tagged ABI result')
        action = 1 if start=='afterTag' else 2
    else:
        require((t,start,end)==(0,0,0), 'uninitialized tagged failure')
        action=0
    return action+4*state.count+8*state.reads


def read_rows(name, entry, target, exhaustive=True):
    r=Routine(*entry)
    table={}
    options=range(2) if name=='get_tagged' else [int(name=='read_option')]
    # On an admitted octet >1, no prefix call occurs and every subsequent input is dead.
    for layout,opt,first,bound,tag,pr,order in product(range(3),options,(-1,0,1),(-1,0,1),range(3),range(2),(-1,0,1)):
        row=read_case(r,target,name,layout,opt,first,bound,tag,pr,order)
        consistent(table,(int(first<0 and bound<=0),opt,tag,pr,int(order<=0)),row)
    if exhaustive:
        for opt,layout,bound,tag in product(options,range(3),(-1,0),range(3,256)):
            row=read_case(r,target,name,layout,opt,-1,bound,tag,0,0)
            require(row==table[1,opt,2,0,1], 'high tag follows another path')
    require(len(r.words)==len(r.seen),'uninterpreted instruction in '+name)
    return table


def write_rows(name, entry, targets):
    r=Routine(*entry)
    table={}
    for layout,flag,room,empty,ok in product(range(3),range(2),(-1,0,1),range(2),range(2)):
        state=Writer('payload',name,layout,flag,room,empty,ok,0,0,0)
        state.exec(r,targets)
        state.verify()
        returned,cursor=state.x[0],state.x[1]
        action={0:0,'afterTag':1,'final':2}[cursor]
        require(returned==int(action>0), 'wrong Option discriminant')
        stored=int(('tag',flag) in state.events)
        call=int('span' in state.events)
        consistent(table,(int(room<0),int(name=='write_option' and not flag),empty,ok),action+4*call+8*stored)
    require(len(r.words)==len(r.seen),'uninterpreted instruction in '+name)
    return table


def lifted(image,core):
    ids={f['name']['name']:i for i,f in enumerate(core['fns']) if f['name']['module']=='payload'}
    entries=image.core_entries(core)
    get=entries[ids['get_prefix']][0]
    targets=dict(put=entries[ids['put_span']][0],get=get,utf=-1)
    read,write,checks={}, {}, {}
    for name in READ+WRITE:
        entry=entries[ids[name]]
        rows=read_rows(name,entry,get) if name in READ else write_rows(name,entry,targets)
        common=read if name in READ else write
        for key,value in rows.items():
            consistent(common,key,value)
        checks[name]=dict(address=entry[0],machine_sha256=sha(entry[1]),instruction_words=len(entry[1])//4,
                          normalized_rows=len(rows))
    read_keys=list(product(range(2),range(2),range(3),range(2),range(2)))
    write_keys=list(product(*[range(2)]*4))
    require(set(read_keys)==read.keys() and set(write_keys)==write.keys(), 'incomplete tagged partitions')
    # Each changed instruction must alter the observed output or be refused by the interpreter.
    controls=[]
    for name in READ+WRITE:
        base,code=entries[ids[name]]
        candidates={}
        for i,(word,) in enumerate(struct.iter_unpack('<I',code)):
            if word>>26==0b100101: candidates.setdefault('call target',(i,1))
            if word & 0xffe0fc00==0x38206800: candidates.setdefault('tag store register',(i,1))
            if word & 0xffe0fc00==0x38606800: candidates.setdefault('tag load index',(i,1<<16))
        require(len(candidates)==2, 'missing tagged mutation sites')
        for label,(i,mask) in candidates.items():
            changed=bytearray(code)
            old,=struct.unpack_from('<I',code,i*4)
            struct.pack_into('<I',changed,i*4,old^mask)
            try:
                rows=read_rows(name,(base,changed),get,False) if name in READ else write_rows(name,(base,changed),targets)
            except (ValueError,VerificationError,KeyError,TypeError):
                pass
            else:
                common = read if name in READ else write
                require(any(common[k]!=v for k,v in rows.items()), 'accepted tagged mutation at '+str(base+4*i))
            controls.append(dict(entry=name,property=label,pc=base+i*4,old=old,new=old^mask))
    return [read[k] for k in read_keys],[write[k] for k in write_keys],checks,controls
