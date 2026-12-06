"""Translate the signed tagged Option matches, preserving their source branch conditions."""
from macho import require

READ = ('get_tagged', 'read_option', 'read_result')
WRITE = ('put_tagged', 'write_option', 'write_result')


def declarations(core):
    def term(node, reader):
        mapping = ['xs','p','e','mode','opt'] if reader else ['out','p','mode','flag','input']
        kind, value = next(iter(node['kind'].items()))
        def sub(expr):
            return term(expr, reader)
        if kind == 'Local':
            return mapping[value]
        if kind == 'Old':
            require(not reader and value['kind'] == {'Local':0}, 'unexpected old slice')
            return 'before'
        if kind in ('View','Lift'):
            return sub(value)
        if kind == 'Bound':
            return 'b'+str(value)
        if kind == 'Field':
            base, fid = value
            require(reader and base['kind'] == {'Bound':0}, 'unexpected tagged result access')
            typedef = core['types'][base['ty']['Struct']]['Struct']
            require(typedef['name'] == {'module':'payload','name':'TaggedSpan'}, 'unexpected tagged result type')
            return {'tag':'tag','start':'q','end':'r'}[typedef['fields'][fid]['name']]
        if kind == 'Int':
            require(value.isdigit(), 'invalid integer in tagged contract')
            return '('+value+' : Int)'
        if kind == 'Bool':
            return str(value).lower()
        if kind == 'Call':
            fid, args = value
            n = core['spec_fns'][fid]['name']
            require(n['module'] == 'payload', 'unexpected tagged specification call')
            return '(MakotoPkg.m_payload.sf_'+n['name']+' '+' '.join(map(sub,args))+')'
        if kind in ('SeqLen','Not'):
            return '('+('Makoto.Seq.len ' if kind=='SeqLen' else '¬ ')+sub(value)+')'
        if kind == 'SeqIndex':
            return '(Makoto.Seq.get '+' '.join(map(sub,value))+')'
        if kind == 'Binary':
            op,x,y = value
            if 'Variant' in y['kind']:
                typ, idx = y['kind']['Variant']
                enum = core['types'][typ]['Enum']
                require(op=='Ne' and sub(x)=='mode' and idx==0 and enum['name']=={'module':'payload','name':'Layout'}
                        and enum['variants']==['Fixed','Compact','Dense'], 'different layout discriminant')
                return 'mode'
            infix = {'Lt':'<','Le':'≤','Ge':'≥','Gt':'>','Eq':'=','Ne':'≠','And':'∧','Or':'∨','Add':'+','Sub':'-'}[op]
            return '('+sub(x)+' '+infix+' '+sub(y)+')'
        if kind == 'If':
            c,x,y=map(sub,value)
            return f'(if {c} then {x} else {y})'
        if kind == 'Let':
            binder,rhs,body=value
            return '(let b'+str(binder['id'])+' : Int := '+sub(rhs)+'; '+sub(body)+')'
        raise ValueError('unsupported signed tagged term '+kind)

    lines = ['import Utf8Pack','namespace Norito.Release.TaggedSigned','set_option linter.unusedVariables false']
    functions = {f['name']['name']:f for f in core['fns'] if f['name']['module']=='payload'}
    for name in READ + WRITE:
        reader = name in READ
        clause, = functions[name]['ensures']
        scrutinee, (some,none) = clause['prop']['kind']['Match']
        require(scrutinee['kind']=='Result' and some['pattern']['Some']['id']==0 and none['pattern']=='None',
                'unexpected signed tagged arms')
        head = '(xs : List Int) (p e tag q r : Int) (mode opt ok : Bool)' if reader else (
            '(before out input : List Int) (p b0 : Int) (mode flag ok : Bool)')
        lines += [f'def {name} {head} : Prop :=',
                  '  if ok then '+term(some['body'],reader)+' else '+term(none['body'],reader)]
    return '\n'.join(lines+['end Norito.Release.TaggedSigned',''])
