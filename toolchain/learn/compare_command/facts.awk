# One fact about the report of a proof, which is one line of JSON.
#   awk -v want=FACT -f facts.awk REPORT
#   !KEY        there is no member KEY
#   KEY>=N      the number KEY is at least N
#   most:KEY=N  the largest KEY of the candidate is N
#   bits:N      the strict witness sets at least one bit, and only bits of input N
#   bit:N,FROM  it sets a bit of input N at position FROM or above
#   inputs:A,B  these inputs of the strict witness are above zero
# The status is 1 if the fact does not hold or the report has no such member.
function after(key,  at) { at = index(report,"\"" key "\":"); return at ? substr(report,at+length(key)+3) : "" }
function witness(key,  text) {
    text = after("strict_witness"); if (substr(text,1,1) != "{") return ""
    report = text; return after(key)
}
{ report = report $0 }
END {
    held = 0
    if (want ~ /^!/) held = report ~ /^\{/ && after(substr(want,2)) == ""
    else if (want ~ />=/) {
        split(want,part,">="); text = after(part[1])
        held = text ~ /^[0-9]/ && text+0 >= part[2]+0
    } else if (want ~ /^most:/) {
        split(substr(want,6),part,"="); text = after("candidate_maximum")
        if (substr(text,1,1) == "{") {
            report = substr(text,1,index(text,"}")); text = after(part[1])
            held = text ~ /^[0-9]/ && text+0 == part[2]+0
        }
    } else if (want ~ /^bits?:/) {
        split(substr(want,index(want,":")+1),part,","); text = witness("set_bits")
        every = 1; any = 0; count = 0
        if (substr(text,1,2) == "[[") {
            text = substr(text,3); text = substr(text,1,index(text,"]]")-1)
            count = split(text,pairs,/\],\[/)
            for (i = 1; i <= count; i++) {
                if (split(pairs[i],bit,",") != 2) exit 1
                if (bit[1]+0 != part[1]+0) every = 0
                else if (bit[2]+0 >= part[2]+0) any = 1
            }
        }
        held = count > 0 && (want ~ /^bits:/ ? every : any)
    } else if (want ~ /^inputs:/) {
        number = split(substr(want,8),part,","); text = witness("inputs")
        if (substr(text,1,1) == "[") {
            count = split(substr(text,2),value,",")
            held = 1
            for (i = 1; i <= number; i++) if (part[i]+1 > count || value[part[i]+1] !~ /^[1-9]/) held = 0
        }
    }
    exit !held
}
