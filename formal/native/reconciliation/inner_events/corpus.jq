# One decoder with two fields and a pruned suffix. One parameterless
# instruction also checks the C UNIT argument convention.
($config[0][0]) as $insert |
"    if (match reg {\n          [bitzero, bitzero, bitzero, _] => true,\n          0b0101 => true,\n          [bitzero, bitone, bitone, _] => true,\n          0b1000 => true,\n          _ => false\n        }) : bool then {\n        throw(Error_Undefined())\n    };\n    let imm : bits('esize) = if i1 == 0b0 then Zeros(esize) else {\n        assert(constraint('esize in {16, 32, 64}));\n        FPOne(0b0, esize)\n    };\n    execute_x(x, reg)\n    execute_x(y, reg)\n" as $body |
"unit \($insert)(uint64_t zx, uint64_t zreg)\n{\n__label__ case_70768, case_70767, end_function_3;\ncase_70768: ;\ncase_70767: ;\nzError_Undefined(&ze, UNIT);\nzt = sail_assert(zok, \"src/v8.sail:5.0-5.1\");\nzu = zexecute_x(zx, zreg);\n}" as $code |
[
  [
    [$insert,"zexecute_x",[[["x","reg"],["zx","zreg"],0]],[["y","reg"]],
     "zexecute_x",[["x","reg"],["y","reg"]],"(x, reg)","(x, reg)",["zx","zreg"],
     [[5,3],[2,0]],[[5,3],[2,0]],"uint64_t zx, uint64_t zreg",
     [["zu","zexecute_x","zx, zreg"]],$body,$code],
    ["zdecode_y","zexecute_y",[[[],[],1]],[],"zexecute_y",[[]],"()","()",[],[],[],"unit zarg",
     [["zu","zexecute_y","UNIT"]],"    execute_y()\n",
     "unit zdecode_y(unit zarg)\n{\nzu = zexecute_y(UNIT);\n}"]
  ],
  [[$insert,0,"zexecute_x"],["zdecode_y",0,"zexecute_y"]]
]
