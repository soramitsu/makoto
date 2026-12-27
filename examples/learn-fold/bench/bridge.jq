# Only attach bench.c after identifying a unique checked node type and
# both entry points with the expected return carrier.
def unique_entry:
    if length == 1 then .[0] else error("ambiguous tree ABI") end;

. as $core |
[.types | to_entries[] |
    select(.value.Struct.name == {module:"tree",name:"Tree"})] | unique_entry as $entry |
$entry.key as $id | {Option:{Box:{Struct:$id}}} as $link |
{Int:"U8"} as $byte | {Array:[$byte,2]} as $pair |
(if $kind == 13 then [["weight",$byte],["next",$link]]
 else (if $kind == 1 then [["value",$byte]] else [["supply",$byte],["demand",$byte]] end)
    + [["left",$link],["right",$link]]
 end) as $layout |
if ($entry.value.Struct.fields | map([.name,.ty])) != $layout then error("unexpected tree layout") else . end |
(if $kind <= 2 then $byte elif $kind == 3 then $pair
 elif $kind == 4 or $kind == 13 then {Vec:$byte} else {Vec:$pair} end) as $ret |
def symbol($name):
    [$core.fns | to_entries[] | select(.value.name == {module:"tree",name:$name} and .value.ret == $ret)]
    | unique_entry.key;
(if $kind == 8 then ["STREAM_REFERENCE","STREAM_FITTED"]
 elif $kind >= 9 and $kind <= 12 then ["STOP_REFERENCE","STOP_FITTED"]
 else ["TEACHER","PREVIEW"] end) as $entries |
"#define KIND \($kind)",
"#define TREE mk_s\($id)",
"#define \($entries[0]) mk_fn\(symbol($item))",
"#define \($entries[1]) mk_fn\(symbol($target))",
(if $kind >= 2 and $kind <= 5 then
    "#define " + ["TWO_READINGS","ROOT_PAIR","NODE_BYTES","NODE_PAIRS"][$kind - 2]
 else empty end)
