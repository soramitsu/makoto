"""Translate the signed header writer's scalar assignments and counted slice stores."""
from macho import require


def scalar(term):
    value,=term.items(); return value


def add(a,b):
    if a=='0': return b
    if b=='0': return a
    return f'({a} + {b})'


class HeaderBody:
    """SSA locals carry pure terms. Each accepted store updates an arbitrary observed byte."""

    def __init__(self,core,fn,word):
        self.core,self.fn,self.word=core,fn,word
        self.values={2:'layout',3:'start',4:'size'}
        self.stores=[]

    def arg(self,arg):
        op,v=scalar(arg)
        if op=='Copy': return self.values[v]
        require(op=='Const', 'unmodeled Core operand')
        n=int(v['Int']['value']);require(n>=0,'negative unsigned value');return str(n)

    def rv(self,rv):
        op,v=scalar(rv)
        if op=='Use':return self.arg(v)
        if op=='Variant':return str(v['index'])
        if op=='Binary':
            a,b=self.arg(v['lhs']),self.arg(v['rhs'])
            infix={'Add':'+','Mul':'*','Eq':'=','Lt':'<','Shr':'>>>'}[v['op']]
            return add(a,b) if infix=='+' else f'({a} {infix} {b})'
        if op=='Cast':
            a=self.arg(v['arg']);to,wrap=v['to'],v['wrapping']
            if (to,wrap)==('U8',True):return f'({a}).setWidth 8'
            require((to,wrap) in [('U32',False),('U64',False)],'unexpected Core cast')
            return a
        if op=='Load':
            loc,fields=v['local'],v['proj']
            if not fields:return self.values[loc]
            require(loc==1 and len(fields)==1,'unsupported public slice read')
            ix=self.values[fields[0]['Index']];require(ix[0]=='checkedSchema','unbounded schema read')
            return f'(schema {ix[1]})'
        raise ValueError('unsupported header Core expression '+op)

    def block(self,body,loop=False):
        for stm in body:
            op,v=scalar(stm['kind'])
            if op=='BoundsCheck':
                p=v['place'];require(not p['proj'] and p['local'] in (0,1),'invalid slice bounds check')
                self.values[v['dst']]=(('checkedOut','checkedSchema')[p['local']],self.arg(v['index']))
            elif op=='Let':self.values[v['dst']]=self.rv(v['rv'])
            elif op=='Assign':
                loc,fields=v['place']['local'],v['place']['proj'];src=self.arg(v['src'])
                if fields:
                    ix=self.values[fields[0]['Index']]
                    require(loc==0 and len(fields)==1 and ix[0]=='checkedOut','unsupported slice store')
                    self.stores.append(('single',ix[1],src))
                else:self.values[loc]=src
            elif op=='If':
                cond=self.arg(v['cond']); arms=[branch[0]['kind']['Let'] for branch in (v['then_block'],v['else_block']) if len(branch)==1];require(len(arms)==2 and arms[0]['dst']==arms[1]['dst'],'unexpected conditional stores')
                self.values[arms[0]['dst']]=f'(if {cond} then {self.rv(arms[0]["rv"])} else {self.rv(arms[1]["rv"])})'
            elif op=='While' and not loop:self.loop(v)
            elif op=='Call' and not loop:
                require(v['callee']=={'Fn':self.word} and v['dst'] is None and not v['ghost_args'] and v['args'][0]=={'Mut':{'local':0,'proj':[]}},'unexpected header callee')
                save=self.values; self.values={1:self.arg(v['args'][1]['Value']),2:self.arg(v['args'][2]['Value'])}
                self.block(self.core['fns'][self.word]['body']); self.values=save
            elif op=='Return':require(v=={'value':None} and stm is body[-1],'unexpected header return')
            else:raise ValueError('unsupported header Core statement '+op)

    def loop(self,v):
        head,=v['head'];test=head['kind']['Let'];cmp=test['rv']['Binary']; idx=cmp['lhs']['Copy']
        require(cmp['op']=='Lt' and v['cond']=={'Copy':test['dst']},'unrecognized counted Core loop')
        lower,upper=self.values[idx],self.arg(cmp['rhs']); self.values[idx]='i'; begin=len(self.stores)
        self.block(v['body'],True)
        require(self.values[idx]=='(i + 1)' and len(self.stores)==begin+1,'Core loop fails single-byte progress')
        _,index,value=self.stores.pop();
        if index=='i':offset='0'
        else:
            require(index.startswith('(') and index.endswith(' + i)') and (index[1:-5].isdigit() or index[1:-5]=='off'),'unexpected write iterator')
            offset=index[1:-5]
        self.stores.append(('loop',lower,upper,offset,value));self.values[idx]=upper

    def translate(self):
        self.block(self.fn['body']); parts=[];previous='old'
        for j,event in enumerate(self.stores):
            if event[0]=='single':
                _,index,value=event; expr=f'if j = {index} then {value} else {previous}'
            else:
                _,lo,hi,delta,value=event;expr=f'writeLoop {lo} ({hi} - {lo}) {delta} j (fun i => {value}) {previous}'
            dest=f'b{j}';parts.append(f'  let {dest} : BitVec 8 := {expr}');previous=dest
        return '\n'.join(["def coreByte (layout start : Nat) (size : BitVec 64) (schema : Nat → BitVec 8) (j : Nat) (old : BitVec 8) :=",*parts,'  '+previous])


def signed_clauses(core,word_only=False,public_some=False,span=False,owned_text=False,span_wrapper=None):
    """Render the signed clauses in Ukehi's List Int and mathematical integer representation."""
    functions={f['name']['name']:f for f in core['fns'] if f['name']['module']=='frame'}
    def expression(term,ids):
        op,value=scalar(term['kind'])
        sub=lambda e:expression(e,ids)
        if op=='Local':return ids[value]
        if op=='Old':
            require(value['kind']=={'Local':0},'unexpected old operand')
            return 'before'
        if op in ('View','Lift'):return sub(value)
        if op=='Int':
            require(value.isdigit(),'invalid literal')
            return '('+value+' : Int)'
        if op=='Bound':return 'b'+str(value)
        if op=='Not':return '(¬ '+sub(value)+')'
        if op=='Binary':
            operator,left,right=value
            if operator=='Ne':return f'(decide ({sub(left)} ≠ {sub(right)}))'
            infix={'Lt':'<','And':'∧','Or':'∨','Eq':'=','Gt':'>','Le':'≤','Add':'+','Mul':'*','Sub':'-'}[operator]
            return f'({sub(left)} {infix} {sub(right)})'
        if op=='Call':
            fid,args=value;name=core['spec_fns'][fid]['name'];require(name['module'] in ('frame','payload'),'unexpected writer predicate')
            return '(MakotoPkg.m_'+name['module']+'.sf_'+name['name']+' '+' '.join(map(sub,args))+')'
        if op=='Let':
            binding,rhs,body=value
            return f"(let b{binding['id']} : Int := {sub(rhs)}; {sub(body)})"
        if op=='SeqLen':return '(Makoto.Seq.len '+sub(value)+')'
        if op=='SeqSubrange':return '(Makoto.Seq.subrange '+' '.join(map(sub,value))+')'
        if op=='Field':
            base,index=value
            require(owned_text and base['kind']=={'Local':3},'unexpected Text field access')
            fields=core['types'][base['ty']['Struct']]['Struct']
            require(fields['name']=={'module':'text','name':'Text'},'different text object')
            name=fields['fields'][index]['name']
            require(name in ('used','bytes'),'unexpected signed Text field')
            return f'value.f_{name}'
        if op=='Variant':
            tid,index=value
            enum=core['types'][tid]['Enum']
            require(enum['name']=={'module':'payload','name':'Layout'} and enum['variants']==['Fixed','Compact','Dense'],'different layout')
            return 'MakotoPkg.m_payload.T_Layout.v_'+enum['variants'][index]
        if op=='If':
            test,yes,no=map(sub,value)
            return f'(if {test} then {yes} else {no})'
        if op=='SeqIndex':return '(Makoto.Seq.get '+' '.join(map(sub,value))+')'
        if op=='Machine':
            k,ty,vals=value;args=list(map(sub,vals))
            if k=='Cast' and ty in ('U64','U32'):return args[0]
            if k=='CastWrap' and ty=='U8':return '('+args[0]+' % (256 : Int))'
            require(k=='Shr' and ty=='U64','unsupported writer word operator')
            return '('+args[0]+' / Makoto.pow2 '+args[1]+')'
        if op=='Forall':
            vars_,body=value;b,=vars_;lo,hi=map(sub,b['range']);i='b'+str(b['id'])
            require(b['ty']=='MathInt','non-mathematical index')
            return f'(∀ {i} : Int, {lo} ≤ {i} ∧ {i} < {hi} → {sub(body)})'
        raise ValueError('unsupported signed writer contract '+op)
    if public_some:
        lines=[]
        for name,title in [('seal_frame','sealSome'),('write_frame','copySome')]:
            ids={0:'out',1:'schema',2:'l',3:'alignment',4:'n'} if name=='seal_frame' else {0:'out',1:'schema',2:'l',3:'alignment',4:'src',5:'n'}
            predicates=[]
            for clause in functions[name]['ensures']:
                res,arms=clause['prop']['kind']['Match']
                require(res['kind']=='Result' and 'Some' in arms[0]['pattern'],'changed public Some contract')
                binder=arms[0]['pattern']['Some'];require(binder['ty']=={'Int':'Usize'},'unexpected Some payload')
                predicates.append(f"(let b{binder['id']} : Int := returned; "+expression(arms[0]['body'],ids)+')')
            src='src ' if name=='write_frame' else ''
            lines+=['',f'def {title} (before out schema {src}: List Int) (l : MakotoPkg.m_payload.T_Layout) (alignment n returned : Int) : Prop :=','  '+' ∧\n  '.join(predicates)]
        return '\n'.join(lines)
    if span_wrapper is not None:
        require(span_wrapper in ('write_bytes','write_field'), 'unexpected signed span wrapper')
        fn, = (f for f in core['fns'] if f['name']=={'module':'payload','name':span_wrapper})
        clause, = fn['ensures']
        result, (some,none) = clause['prop']['kind']['Match']
        require(result['kind']=='Result' and none['pattern']=='None' and
                some['pattern']['Some']['ty']=={'Int':'Usize'}, 'unexpected signed span writer result')
        bound = some['pattern']['Some']['id']
        ids = {0:'out',1:'off',2:'layout',3:'bytes'}
        return (f'def {span_wrapper} (before out bytes : List Int) (off b{bound} : Int) '
                '(layout : MakotoPkg.m_payload.T_Layout) (ok : Bool) : Prop :=\n'
                f'  if ok then {expression(some["body"],ids)} else {expression(none["body"],ids)}')
    if span or owned_text:
        name = {'module':'text','name':'write'} if owned_text else {'module':'payload','name':'put_span'}
        fn, = (f for f in core['fns'] if f['name']==name)
        clause, = fn['ensures']
        result, (success, failure) = clause['prop']['kind']['Match']
        require(result['kind'] == 'Result' and failure['pattern'] == 'None' and
                set(success['pattern']) == {'Some'}, 'different signed span result')
        bound = success['pattern']['Some']['id']
        ids = {0:'out',1:'off',2:'layout',3:'value'} if owned_text else {0:'out',1:'off',2:'compact',3:'bytes'}
        params = (f'(before out : List Int) (off b{bound} : Int) (layout : MakotoPkg.m_payload.T_Layout) '
                  '(value : MakotoPkg.m_text.T_Text) (ok : Bool)' if owned_text else
                  f'(before out bytes : List Int) (off b{bound} : Int) (compact ok : Bool)')
        return (f'def signedPost {params} : Prop :=\n'
                f'  if ok then {expression(success["body"],ids)} else {expression(failure["body"],ids)}')
    if word_only:
        clauses=[expression(e['prop'],{0:'out',1:'off',2:'n'}) for e in functions['write_word']['ensures']]
        return 'def wordPost (before out : List Int) (off n : Int) : Prop :=\n  '+' ∧\n  '.join(clauses)
    header=functions['write_header']
    ids={0:'out',1:'schema',2:'l',3:'s',4:'n'}
    clauses=[expression(e['prop'],ids) for e in header['ensures']]
    lines=['def privatePost (before out schema : List Int) (l : MakotoPkg.m_payload.T_Layout) (s n : Int) : Prop :=',
           '  '+' ∧\n  '.join(clauses)]
    for name,title,ids,extra in [('seal_frame','seal',ids,''),('write_frame','copy',ids|{4:'src',5:'n'},'(src : List Int) ')]:
        local=ids|{3:'alignment'};clause,*extra_clauses=functions[name]['ensures'];res,arms=clause['prop']['kind']['Match']
        for also in extra_clauses:
            _,branches=also['prop']['kind']['Match'];require(branches[1]['pattern']=='None' and branches[1]['body']['kind']=={'Bool':True},'unexpected additional rejection clause')
        require(res['kind']=='Result' and arms[1]['pattern']=='None','unexpected Option contract')
        body=expression(arms[1]['body'],local)
        lines+=['',f'def {title}None (before out schema : List Int) {extra}(l : MakotoPkg.m_payload.T_Layout) (alignment n : Int) : Prop :=','  '+body]
    return '\n'.join(lines)
