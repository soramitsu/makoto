# A projection report and the inventory of a small synthetic model.
def names($group; $n): [range($n) | "z\($group)\(.)"];
def class: (explode | add % 4) as $k | ["identical", "lexical", "other", "renumbered"][$k];
def totals: reduce .[] as $c ({}; .[$c] += 1);
("ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748") as $model |
("0bcef248adc9b1daf7756e856cb67db60ce5f0a137efd4608c65691a41712474") as $profile |
["zBRBEBranch", "zSPEBranch", "zSPEBranch__1", "zAddWithCarry", "zIsZero", "zinteger_subrange",
 "zConditionHolds"] as $bound |
{tables: names("table"; 6), decoders: names("decoder"; 62), instructions: names("instruction"; 35),
 profiles: names("profile"; 11), helpers: ($bound + names("helper"; 23)), system: names("system"; 3)} as $groups |
($groups | map(.[]) | map({(.): class}) | add) as $selected |
($selected + (names("other"; 9) | map({(.): "identical"}) | add)) as $all |
($groups | map_values(map($all[.]) | totals)) as $compared |
{selections: ([range(32)] | map([])), contexts: ([range(80)] | map([]))} as $context |
[{groups: $groups, definitions: $selected, compared: $compared, new_sha256: $model, old_sha256: "archive",
  before: "f7e11ae2622b099bfe5211aa7c37e38b9a653afb", after: "329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8",
  observation_sha256: "e363125ebbc8d00dc4c035ea59af7eb546c1833448d442ffc655198365b9b5de",
  bindings: {execution: ($groups.instructions | to_entries | map({("\(.key)"): [.value, "s", "a", "b"]}) | add),
    decoder: ($groups.decoders | to_entries | map({("\(.key)"): [.value, "s", "a", "b"]}) | add)},
  recording: {reference: "ce8399dbdc6adb85e4df2b611af7b87b1d47066ed9067a74420af10d7f93b802",
    locations: {"15": 28, "39": 2, "40": 25},
    binding: {archive: "archive", current: $model, definitions: ($bound | map({(.): {}}) | add)}},
  profiles: [$profile, $profile], sail: {hint: true, reset: true}, generated: {hint: true, reset: true},
  prior: {hint: false, reset: false},
  context: {sail: $context, generated: $context, controls: [range(12)],
    bodies: (["TranslationRegime", "AArch64_GetS1TLBContext", "AArch64_TLBContextEL3", "AArch64_TLBContextEL2",
      "AArch64_TLBContextEL20", "AArch64_TLBContextEL10", "AArch64_GetTranslationStartInfo"]
      | map({(.): ""}) | add)},
  address: {current: [1], output: [1], earlier: [2], snapshot: [2]},
  recorder: {}, protocol: {}, profile_paths: [], profile_guards: [], registers: {}},
 {definitions: $all, removed: ["zgone"], added: ["znew", "znewer"], old: (($all | length) + 1),
  fresh: (($all | length) + 2), totals: ($all | totals), groups: $compared}]
