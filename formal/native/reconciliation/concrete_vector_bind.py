"""Match the complete generated conversion loops up to local names."""
import re

from concrete_vector_select import CONVERTERS
from open_operands import abi,check,read
from operand_proofs import digest


INITIAL = """
  sbits zelement;
  {
    int64_t @width64;
    {
      RECREATE(sail_int)(&@width);
      CONVERT_OF(sail_int, mach_int)(&@width, zesizze);
      RECREATE(sail_int)(&@ident);
      z__id(&@ident, @width);
      @width64 = CONVERT_OF(mach_int, sail_int)(@ident);
    }
    {
      RECREATE(sail_int)(&@initialWidth);
      CONVERT_OF(sail_int, mach_int)(&@initialWidth, @width64);
      RECREATE(lbits)(&@initial);
      UNDEFINED(lbits)(&@initial, @initialWidth);
      zelement = CONVERT_OF(sbits, lbits)(@initial, true);
    }
  }
"""

LOOP = """
{
  __label__ @return, @exception;

  unit @ret;
  {
    unit @checked;
    {
      @checked = zCheckFPAdvSIMDEnabled64(UNIT);
      if (have_exception) {  goto @exception;  }
    }
  }
  RECREATE(lbits)(&@source);
  {
    RECREATE(sail_int)(&@n);
    CONVERT_OF(sail_int, mach_int)(&@n, zn);
    zV_read(&@source, @n, zdatasizze);
  }
#INIT1
  struct zFPCRType @control;
  @control = zFPCR_read(UNIT);
  bool zmerge;
  {
    bool @single;
    {
      RECREATE(sail_int)(&@one);
      CONVERT_OF(sail_int, mach_int)(&@one, INT64_C(1));
      @single = eq_int(zelements, @one);
    }
    bool @merge;
    if (@single) {  @merge = zIsMerging(@control);  } else {  @merge = false;  }
    zmerge = @merge;
  }
  RECREATE(lbits)(&@result);
  if (zmerge) {
    {
      RECREATE(sail_int)(&@oldD);
      CONVERT_OF(sail_int, mach_int)(&@oldD, zd);
      zV_read(&@result, @oldD, INT64_C(128));
    }
  } else {
    RECREATE(lbits)(&@zero);
    CONVERT_OF(lbits, fbits)(&@zero, UINT64_C(0), UINT64_C(0) , true);
    append_64(&@zero, @zero, UINT64_C(0x0000000000000000));
    append_64(&@zero, @zero, UINT64_C(0x0000000000000000));
    COPY(lbits)(&@result, @zero);
  }
#INIT2
  {
    int64_t @first;
    {    @first = INT64_C(0);
    }
    int64_t @bound;
    {
      {
        RECREATE(sail_int)(&@delta);
        CONVERT_OF(sail_int, mach_int)(&@delta, INT64_C(1));
        RECREATE(sail_int)(&@last);
        sub_int(&@last, zelements, @delta);
        @bound = CONVERT_OF(mach_int, sail_int)(@last);
      }
    }
    int64_t @step;
    {    @step = INT64_C(1);
    }
    {
      __label__ @test, @stop;

      int64_t ze;
      ze = @first;
      unit @written;
    @test: ;
      {
        if ((ze > @bound)) goto @stop;
        {
          {
            RECREATE(sail_int)(&@indexIn);
            CONVERT_OF(sail_int, mach_int)(&@indexIn, ze);
            RECREATE(sail_int)(&@sizeIn);
            CONVERT_OF(sail_int, mach_int)(&@sizeIn, zesizze);
            RECREATE(lbits)(&@input);
            zElem_read(&@input, @source, @indexIn, @sizeIn);
            zelement = CONVERT_OF(sbits, lbits)(@input, true);
          }
          unit @readDone;
          @readDone = UNIT;
        }
        sbits @converted;
        {
          RECREATE(sail_int)(&@fraction);
          CONVERT_OF(sail_int, mach_int)(&@fraction, INT64_C(0));
          @converted = #CONVERT(zelement, @fraction, zis_unsigned, @control, zrounding, zesizze);
          if (have_exception) {  goto @exception;  }
        }
        {
          RECREATE(sail_int)(&@indexOut);
          CONVERT_OF(sail_int, mach_int)(&@indexOut, ze);
          RECREATE(sail_int)(&@sizeOut);
          CONVERT_OF(sail_int, mach_int)(&@sizeOut, zesizze);
          RECREATE(lbits)(&@output);
          CONVERT_OF(lbits, sbits)(&@output, @converted, true);
          zElem_set(&@result, @result, @indexOut, @sizeOut, @output);
        }
        @written = UNIT;
        ze = (ze + @step);
        goto @test;
      }
    @stop: ;
    }
    unit @completed;
    @completed = UNIT;
  }
  {
    RECREATE(sail_int)(&@dest);
    CONVERT_OF(sail_int, mach_int)(&@dest, zd);
    @ret = zV_set(@dest, INT64_C(128), @result);
  }
@return: ;
  return @ret;
@exception: ;

  return UNIT;
}
"""

LOCAL = re.compile(r"(?:z(?:g[sha]|cb)z3|end_function_|end_block_exception_|for_start_|for_end_)\d+")


def emitted(name,body):
    into = name==CONVERTERS[2]
    signature = "unit "+name+"(int64_t zd, int64_t zdatasizze, sail_int zelements, int64_t zesizze, int64_t zn, "
    signature += ("" if into else "enum zFPRounding zrounding, ")+"bool zis_unsigned)"
    action = "zFixedToFP" if into else "zFPToFixed"
    fpcr = "enum zFPRounding zrounding; zrounding = zFPRoundingMode(@control);\n"
    template = signature+LOOP.replace("#INIT1","" if into else INITIAL)
    template = template.replace("#INIT2",fpcr+INITIAL if into else "").replace("#CONVERT",action)
    roles = {}
    chunks = re.split(r"(@\w+)",template)
    regex = []
    for token in chunks:
        if not token.startswith("@"):
            regex.append(re.escape("".join(token.split())))
        elif token in roles:
            regex.append("(?P="+token[1:]+")")
        else:
            roles[token] = len(roles)
            regex.append("(?P<"+token[1:]+">"+LOCAL.pattern+")")
    match = re.fullmatch("".join(regex),"".join(body.split()))
    check(match and len(set(match.groups()))==len(roles),"unrecognized generated conversion "+name)
    return match.groupdict()


def sail(name,body):
    into = name==CONVERTERS[2]
    element = "element : bits('esize) = undefined;"
    controls = """let fpcr : FPCRType = FPCR_read();
    let merge : bool = elements == 1 & IsMerging(fpcr);
    result : bits(128) = if merge then V_read(d, 128) else Zeros(128);"""
    if into:
        controls += "\n    let rounding : FPRounding = FPRoundingMode(fpcr);\n    "+element
    else:
        controls = element+"\n    "+controls
    args = "d, datasize, elements, esize, n, "+("" if into else "rounding, ")+"is_unsigned"
    action = "FixedToFP" if into else "FPToFixed"
    expected = f"""function {name[1:]} ({args}) = {{
    CheckFPAdvSIMDEnabled64();
    let operand : bits('datasize) = V_read(n, datasize);
    {controls}
    foreach (e from 0 to (elements - 1) by 1 in inc) {{
        element = Elem_read(operand, e, esize);
        result = Elem_set(result, e, esize, {action}(element, 0, is_unsigned, fpcr, rounding, esize))
    }};
    V_set(d, 128) = result
}}"""
    check(expected==body,"unrecognized Sail conversion "+name)


def bind(packet,model,sites):
    base = packet/"inputs/new/arm-v9.4-a"
    pin = dict(abi.source.pin.arm(base,"new")[0]["inputs"])["src/instrs64.sail"]
    text = read(base/"src/instrs64.sail",12<<20,pin).decode()
    def definition(name):
        pos = text.index("function "+name[1:].replace("zz","z")+" ")
        return text[pos:text.index("\n}",pos)+2]
    spans = abi.census.index(model)
    records = []
    for name in CONVERTERS:
        src = definition(name)
        body = model[spans[name]].decode()
        sail(name,src)
        roles = emitted(name,body)
        records.append(dict(target=name,source=digest(src.encode()),generated=digest(body.encode()),roles=roles))
    selector = {r["tag"]:r for r in sites}
    aliases = {83:(31,1,0,19,10,480,10,2,1),84:(31,1,0,19,11,1504,10,2,1),
               85:(31,1,0,19,11,480,10,3,5),406:(31,1,0,19,10,480,10,6,61)}
    for tag,fields in aliases.items():
        row = selector[tag]
        args = list(zip(*[iter(fields)]*3))
        check(row["mask"]==sum(((1<<w)-1)<<lo for lo,w,v in args) and
              row["base"]==sum(v<<lo for lo,w,v in args),"unexpected immediate mask")
    earlier = selector[83]["inner"]
    check("Error_See" not in definition(earlier) and b"zError_See(" not in model[spans[earlier]],
          "priority exit changed")
    fallback = selector[339]["inner"]
    check('if immh == 0b0000 then {\n        throw(Error_See("asimdimm"))' in definition(fallback),
          "different immediate retry")
    return records
