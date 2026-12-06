"""Render the three signed payload matches in Ukehi's sequence/integer representation."""
from macho import require


def clauses(core, *, length_readers=False, span_readers=False):
    def lookup(name):
        item, = (f for f in core['fns'] if f['name']=={'module':'payload','name':name})
        clause,=item['ensures']
        scrutinee,(some,none)=clause['prop']['kind']['Match']
        require(scrutinee['kind']=='Result' and none['pattern']=='None' and some['pattern']['Some']['id']==0,
                'unexpected signed string Option arms')
        return some['body'],none['body']

    def term(node,ids,fields):
        op,args=next(iter(node['kind'].items()))
        sub=lambda e:term(e,ids,fields)
        if op=='Local':return ids[args]
        if op in ('Lift','View'):return sub(args)
        if op=='Int':
            require(args.isdigit(),'non-integer contract literal')
            return f'({args} : Int)'
        if op=='Bool':return str(args).lower()
        if op=='Bound':return 'b'+str(args)
        if op=='Old':
            require(args['kind']=={'Local':0},'unbound old value')
            return 'before'
        if op=='Call':
            index,params=args
            name=core['spec_fns'][index]['name']
            require(name['module'] in ('payload','simdutf8'),'unexpected specification module')
            return '(MakotoPkg.m_'+name['module']+'.sf_'+name['name']+' '+' '.join(map(sub,params))+')'
        if op=='Not':return '(¬ '+sub(args)+')'
        if op=='SeqLen':return '(Makoto.Seq.len '+sub(args)+')'
        if op=='Field':
            bound,id_=args
            require(bound['kind']=={'Bound':0},'unexpected result aggregate')
            return fields[id_]
        if op=='Binary':
            operator,a,b=args
            if (length_readers or span_readers) and operator in ('Eq', 'Ne') and 'Variant' in b['kind']:
                index, variant = b['kind']['Variant']
                enum = core['types'][index]['Enum']
                require(sub(a) == 'layout' and enum['name'] == {'module':'payload','name':'Layout'} and
                        enum['variants'] == ['Fixed','Compact','Dense'] and 0 <= variant < 3,
                        'unexpected layout comparison in public prefix reader')
                relation = '=' if operator == 'Eq' else '≠'
                return f'(decide (layout.val {relation} {variant}))'
            if operator=='Ne':
                require(sub(a)=='mode' and 'Variant' in b['kind'],'unexpected layout predicate')
                index,v=b['kind']['Variant']
                enum=core['types'][index]['Enum']
                require(enum['name']=={'module':'payload','name':'Layout'} and v==0 and
                        enum['variants']==['Fixed','Compact','Dense'],'unexpected layout ABI')
                return 'mode'  # Actual callers pass the decoded discriminant != Fixed.
            infix={'Lt':'<','Gt':'>','Le':'≤','And':'∧','Or':'∨','Eq':'=','Sub':'-','Add':'+'}[operator]
            return '('+sub(a)+' '+infix+' '+sub(b)+')'
        if op=='Let':
            binder,rhs,body=args
            return '(let b'+str(binder['id'])+' : Int := '+sub(rhs)+'; '+sub(body)+')'
        if op=='Exists':
            binders,body=args
            binder,=binders
            require(binder['ty']=='MathInt','unexpected existential binder')
            lo,hi=map(sub,binder['range'])
            x='b'+str(binder['id'])
            return f'(∃ {x} : Int, ({lo}≤{x} ∧ {x}<{hi}) ∧ {sub(body)})'
        raise ValueError('unsupported signed string expression '+op)

    if length_readers or span_readers:
        namespace = 'SpanReadSigned' if span_readers else 'LengthSigned'
        source = ['import Utf8Pack', 'namespace Norito.Release.' + namespace]
        readers = ([('read_field','fieldPost'), ('read_bytes','bytesPost'), ('get_span','spanPost')] if span_readers else
                   [('read_length','lengthPost'), ('read_count','countPost')])
        for name, symbol in readers:
            some, none = lookup(name)
            private = name=='get_span'
            ids = ['data', 'p', 'e', 'mode' if private else 'layout']
            fields = ['first', 'second']
            mode = '(mode : Bool)' if private else '(layout : Fin 3)'
            source += [f'def {symbol} (data : List Int) (p e first second : Int) {mode} (ok : Bool) : Prop :=',
                       '  if ok then '+term(some,ids,fields)+' else '+term(none,ids,fields)]
        return '\n'.join(source+['end Norito.Release.'+namespace,''])
    source=['import Utf8Pack','namespace Norito.Release.StringSigned']
    for name,symbol in [('get_prefix','prefixPost'),('read_string','readPost'),('write_string','writePost')]:
        some,none=lookup(name)
        if name=='write_string':
            ids=['out','p','mode','input']
            head='(before out input : List Int) (p b0 : Int) (mode ok : Bool)'
            fields=[]
        else:
            ids=['data','p','e','mode']
            head='(data : List Int) (p e first second : Int) (mode ok : Bool)'
            fields=['first','second']
        source += [f'def {symbol} {head} : Prop :=','  if ok then '+term(some,ids,fields)+' else '+term(none,ids,fields)]
    return '\n'.join(source+['end Norito.Release.StringSigned',''])
