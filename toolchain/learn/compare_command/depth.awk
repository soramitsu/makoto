# Two functions of DEPTH nested loops with one trip each. The innermost body
# calls a function that may change the state, and then `right` has what MORE
# names: nothing, `add` for a write that changes nothing or `zero` for one
# that is right only for what the function does here. STEP is what the
# innermost counter grows by. The front end has lower limits for its own
# recursion, so this is Core, as in crates/kamotsu/tests/semantic_depth.rs.
#   awk -v depth=32 -v more=add -v step=1 -f depth.awk
function s(kind) { return "{\"kind\":" kind ",\"site\":0," span "}" }
function byte(n) { return "{\"Const\":{\"Int\":{\"ty\":\"U8\",\"value\":\"" n "\"}}}" }
function copy(n) { return "{\"Copy\":" n "}" }
function put(dst,rv) { return s("{\"Let\":{\"dst\":" dst ",\"rv\":" rv "}}") }
function binary(dst,op,l,r) { return put(dst,"{\"Binary\":{\"lhs\":" l ",\"op\":\"" op "\",\"rhs\":" r "}}") }
function assign(n,src) { return s("{\"Assign\":{\"place\":{\"local\":" n ",\"proj\":[]},\"src\":" src "}}") }
function locals(n,  i,out) {
    for (i = 0; i < n; i++) out = out (i ? "," : "") "{\"ghost\":false,\"mutable\":false,\"origin\":{\"Source\":{\"name\":\"x" i "\",\"shadow\":0}}," span ",\"ty\":" (i%4 == 2 && i < n-1 ? "\"Bool\"" : "{\"Int\":\"U8\"}") "}"
    return out
}
function definition(name,ret,n,body) {
    return "{\"body\":[" body "],\"decreases\":[],\"effects\":[],\"ensures\":[],\"intrinsic\":null,\"locals\":[" locals(n) "],\"name\":{\"module\":\"test\",\"name\":\"" name "\"},\"params\":[{\"local\":0,\"mode\":\"RefMut\"}],\"public\":false,\"requires\":[],\"ret\":" ret "," span ",\"test\":false}"
}
function nest(extra,  i,at,code) {
    code = s("{\"Call\":{\"args\":[{\"Mut\":{\"local\":0,\"proj\":[]}}],\"callee\":{\"Fn\":2},\"dst\":null,\"ghost_args\":[]}}") extra
    for (i = depth-1; i >= 0; i--) {
        at = 1+4*i
        code = code "," put(at+2,"{\"Load\":{\"local\":" at ",\"proj\":[]}}") "," binary(at+3,"Add",copy(at+2),byte(i == depth-1 ? step : 1)) "," assign(at,copy(at+3))
        code = put(at,"{\"Use\":" byte(0) "}") "," s("{\"While\":{\"body\":[" code "],\"cond\":" copy(at+1) ",\"decreases\":[],\"head\":[" binary(at+1,"Lt",copy(at),byte(1)) "],\"invariants\":[]}}")
    }
    return code "," s("{\"Return\":{\"value\":" byte(0) "}}")
}
BEGIN {
    span = "\"span\":{\"file\":4294967295,\"hi\":0,\"lo\":0}"
    last = 1+4*depth
    extra = ""
    if (more == "add") extra = "," binary(last,"AddWrap",copy(0),byte(0)) "," assign(0,copy(last))
    if (more == "zero") extra = "," assign(0,byte(0))
    printf "{\"consts\":[],\"entry\":null,\"examples\":[],\"files\":[],\"fns\":[%s,%s,%s],\"lemmas\":[],\"package\":\"test\",\"spec_fns\":[],\"types\":[]}", \
        definition("left","{\"Int\":\"U8\"}",last+1,nest("")), definition("right","{\"Int\":\"U8\"}",last+1,nest(extra)), \
        definition("visit","\"Unit\"",1,assign(0,byte(0)) "," s("{\"Return\":{\"value\":null}}"))
}
