"""Recover fixed-width bit-vector operands from the declared Sail helper types."""
import re

from open_operands import check


def argument_width(schema,k,j):
    """Map C helper k and zero-based input j, excluding any output pointer."""
    from concrete_trace import name
    helper = name(k)
    if helper.startswith("Mk_"):
        check(j==0,"bitfield constructor slot")
        width = schema.width(helper[3:])
    elif helper=="_update_FPSCR_Type_QC":
        # Sail generates accessors for bitfields without separate val declarations.
        check(j==1,"FPSCR QC setter slot")
        (size,body), = re.findall(r"^bitfield FPSCR_Type : bits\((\d+)\) =\s*\{([^{}]+)\}",
                               schema.source,re.M)
        hi_lo, = re.findall(r"\bQC\s*:\s*(\d+)\.\.(\d+)\b",body)
        hi,lo = map(int,hi_lo)
        check(0<=lo<=hi<int(size)==schema.width("FPSCR_Type"),"QC field interval")
        width = hi-lo+1
    else:
        # Only the input domain matters. A forall prefix can itself contain
        # commas, including finite sets and constraints.
        domain,result = schema.vals[helper].split("->")
        check(result.strip(),"missing helper result")
        domain = domain.strip()
        if domain.startswith("forall "):
            _,domain = domain.split(". ")
        if domain.startswith("("):
            check(domain.endswith(")"),"helper domain")
            params = domain[1:-1].split(", ")
        else:
            params = [domain]
        check(0<=j<len(params),"helper argument position")
        width = schema.width(params[j])
    check(1<=width<=64,"wrong fixed ABI width")
    return width
