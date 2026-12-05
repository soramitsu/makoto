"""Render the signed encoder seal conditions from typed Core."""
from macho import require


def clauses(core, fid):
    fn = core['fns'][fid]
    writer_id = fn['locals'][0]['ty']['Struct']
    writer = core['types'][writer_id]['Struct']
    require(writer['name']=={'module':'encoder','name':'Writer'}, 'unexpected encoder receiver')
    def expr(term):
        kind = term['kind']
        if kind=='Result': return 'answer'
        if kind=='None': return '(none : Option Int)'
        op,v = next(iter(kind.items()))
        if op=='Bound': return 'b'+str(v)
        if op=='Local':
            require(v==1,'unrecognized seal argument')
            return 'out'
        if op in ('View','Lift'): return expr(v)
        if op=='Old':
            require(v['kind']=={'Local':1},'unrecognized original seal output')
            return 'before'
        if op=='Int':
            require(v.isdigit(),'unrecognized seal literal')
            return f'({v} : Int)'
        if op=='IntMax':
            require(v=='Usize','unexpected seal sentinel type')
            return '(2^64-1 : Int)'
        if op=='SeqLen': return f'(Makoto.Seq.len {expr(v)})'
        if op=='Field':
            obj,index=v
            require(obj['kind']=={'Local':0},'unrecognized seal receiver field')
            field=writer['fields'][index]['name']
            require(field in ('pos','open','failed'),'unexpected signed seal field')
            return 's.f_'+field
        if op=='Binary':
            key,x,y=v
            relation={'Eq':'=','Ne':'≠','Or':'∨','And':'∧','Implies':'→','Le':'≤'}[key]
            return f'({expr(x)} {relation} {expr(y)})'
        if op=='Let':
            b,rhs,body=v
            return f'(let b{b["id"]} : Int := {expr(rhs)}; {expr(body)})'
        if op=='Match':
            result,(yes,no)=v
            require(result['kind']=='Result' and no['pattern']=='None','unexpected signed seal option')
            binder=yes['pattern']['Some']
            require(binder['ty']=={'Int':'Usize'},'unexpected seal size')
            return f'(match answer with | some b{binder["id"]} => {expr(yes["body"])} | none => {expr(no["body"])})'
        raise ValueError('unsupported signed seal operand '+op)
    checks=[expr(clause['prop']) for clause in fn['ensures']]
    require(len(checks)==2,'missing signed seal condition')
    return 'def signedPost (s : MakotoPkg.m_encoder.T_Writer) (before out : List Int) (answer : Option Int) : Prop :=\n  '+' ∧\n  '.join(checks)
