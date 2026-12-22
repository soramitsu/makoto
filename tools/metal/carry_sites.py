"""Index explicit unsigned carry tests in Makoto's straight-line uint SSA."""
import re

if __package__:
    from .extract_pressure import _ELEMENT
else:
    from extract_pressure import _ELEMENT

_ID = r"mk_value\d+"
_DEF = re.compile(rf"^        const uint ({_ID}) = (.+);$",re.M)
_ADD = re.compile(rf"({_ID}) \+ ({_ID})")
_CARRY = re.compile(rf"uint\(({_ID}) < ({_ID})\)")
_USE = re.compile(rf"\b{_ID}\b")


def validate(selected):
    for item in selected:
        if (not isinstance(item,tuple) or len(item)!=2 or type(item[0]) is not int
                or item[0]<0 or not isinstance(item[1],str) or not re.fullmatch(_ID,item[1])):
            raise ValueError("expected a nonnegative element and an SSA name")


def sites(body):
    """Associate a carry with the wrapped sum and its two operands in this scope."""
    names = {}
    for m in _DEF.finditer(body):
        key,expr=m.groups()
        if key in names:
            raise ValueError("reused SSA name")
        if any(name not in names for name in _USE.findall(expr)):
            raise ValueError("undefined or forward SSA use")
        names[key]=expr
        test=_CARRY.fullmatch(expr)
        if test:
            low,operand=test.groups()
            add=_ADD.fullmatch(names.get(low,""))
            if not add or operand not in add.groups() or any(n not in names for n in add.groups()):
                raise ValueError("unverified carry operands")
            other=add[2] if operand==add[1] else add[1]
            yield m,low,operand,other


def enumerate_sites(source):
    for lane,block in enumerate(_ELEMENT.finditer(source)):
        for m,_,_,_ in sites(block[0]):
            yield lane,m[1]


def flip(source, selected):
    """Compare the wrapped sum with the opposite input. In either case it tests overflow."""
    selected=tuple(selected)
    validate(selected)
    wanted=set(selected)
    result=[]
    start=0
    for lane,block in enumerate(_ELEMENT.finditer(source)):
        for m,low,_,other in sites(block[0]):
            key=lane,m[1]
            if key in wanted:
                wanted.remove(key)
                result.extend((source[start:block.start()+m.start(2)],f"uint({low} < {other})"))
                start=block.start()+m.end(2)
    if wanted:
        raise ValueError("missing carry sites")
    return "".join([*result,source[start:]])
