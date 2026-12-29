$coverage[0] as $data |
if $kind == 12 and
    any($workloads[].contexts[]; . as $ctx | $data.training_contexts | index($ctx) != null)
then error("a timed tree has a training context") else
    {host:$host,compiler:$compiler,flags:["-std=c11","-O3","-pthread","-fPIC","-D_POSIX_C_SOURCE=200809L","-D_DARWIN_C_SOURCE"],
     workloads:$workloads}
    + (if ($fits | length) > 1 then {
         fits:[$fits[].fit],learn_command_ns:($fits|map({key:.target,value:.learn_command_ns})|from_entries)}
       else ($fits[0]|del(.target)) end)
    + (if $kind == 13 then {}
       else {small_stack:({depth:262144,stack_bytes:65536} +
           (if $kind <= 2 then {expected:137} else {} end))} end)
    + $data + $extra[0]
end
