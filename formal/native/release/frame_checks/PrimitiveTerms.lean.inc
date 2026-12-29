def offsetNative (a0 a1 : BitVec 64) : Bool × BitVec 64 :=
  let v0 : BitVec 32 := BitVec.setWidth 32 a0
  let v1 : Bool := decide (v0 < (3 : BitVec 32))
  let v6 : BitVec 64 := a1 - (1 : BitVec 64)
  let v7 : BitVec 64 := a1 ^^^ v6
  let v10 : Bool := a1 == (32 : BitVec 64)
  let v21 : BitVec 64 := if v10 then (64 : BitVec 64) else a1
  let v24 : Bool := a1 == (16 : BitVec 64)
  let v34 : BitVec 64 := if v24 then (48 : BitVec 64) else v21
  let v38 : Bool := decide (a1 >= (9 : BitVec 64))
  let v47 : Bool := !v38
  let v48 : BitVec 64 := if v47 then (40 : BitVec 64) else v34
  let v51 : Bool := v0 == (2 : BitVec 32)
  let v62 : BitVec 64 := if v51 then (40 : BitVec 64) else v48
  let v65 : Bool := v7 == v6
  let v66 : Bool := decide (v7 >= v6)
  let v72 : Bool := !v65
  let v73 : Bool := v66 && v72
  let v76 : Bool := !v73
  let v77 : BitVec 64 := if v76 then (0 : BitVec 64) else v62
  let v78 : BitVec 64 := if v1 then v77 else (0 : BitVec 64)
  (v1,v78)

def crcNative (a0 a1 : BitVec 64) : Bool × BitVec 64 :=
  let v0 : BitVec 8 := BitVec.setWidth 8 a1
  let v1 : BitVec 32 := BitVec.setWidth 32 a1
  let v2 : BitVec 32 := BitVec.setWidth 32 v0
  let v3 : Bool := v1 == v2
  let v8 : BitVec 64 := BitVec.setWidth 64 v1
  let v9 : BitVec 64 := a0 ^^^ v8
  let v10 : BitVec 64 := ~~~v8
  let v11 : BitVec 64 := a0 ^^^ v10
  let v12 : BitVec 64 := ~~~v9
  let v13 : BitVec 64 := (15 : BitVec 64) &&& v12
  let v14 : Bool := decide (v13 < (16 : BitVec 64))
  let v15 : Bool := v3 && v14
  let v16 : Bool := v13 == (1 : BitVec 64)
  let v17 : BitVec 64 := if v16 then (9051005139383707209 : BitVec 64) else (0 : BitVec 64)
  let v18 : Bool := v13 == (2 : BitVec 64)
  let v19 : BitVec 64 := if v18 then (18102010278767414418 : BitVec 64) else v17
  let v20 : Bool := v13 == (3 : BitVec 64)
  let v21 : BitVec 64 := if v20 then (9704381199536204507 : BitVec 64) else v19
  let v22 : Bool := v13 == (4 : BitVec 64)
  let v23 : BitVec 64 := if v22 then (7257036000092981153 : BitVec 64) else v21
  let v24 : Bool := v13 == (5 : BitVec 64)
  let v25 : BitVec 64 := if v24 then (1814259000023245288 : BitVec 64) else v23
  let v26 : Bool := v13 == (6 : BitVec 64)
  let v27 : BitVec 64 := if v26 then (11493583972846619443 : BitVec 64) else v25
  let v28 : Bool := v13 == (7 : BitVec 64)
  let v29 : BitVec 64 := if v28 then (16292555063049989498 : BitVec 64) else v27
  let v30 : Bool := v13 == (8 : BitVec 64)
  let v31 : BitVec 64 := if v30 then (14514072000185962306 : BitVec 64) else v29
  let v32 : Bool := v13 == (9 : BitVec 64)
  let v33 : BitVec 64 := if v32 then (13040162471224305931 : BitVec 64) else v31
  let v34 : Bool := v13 == (10 : BitVec 64)
  let v35 : BitVec 64 := if v34 then (3628518000046490576 : BitVec 64) else v33
  let v36 : Bool := v13 == (11 : BitVec 64)
  let v37 : BitVec 64 := if v36 then (5746791986423309721 : BitVec 64) else v35
  let v38 : Bool := v13 == (12 : BitVec 64)
  let v39 : BitVec 64 := if v38 then (12527462061959317731 : BitVec 64) else v37
  let v40 : Bool := v13 == (13 : BitVec 64)
  let v41 : BitVec 64 := if v40 then (15006518869663149738 : BitVec 64) else v39
  let v42 : Bool := v13 == (14 : BitVec 64)
  let v43 : BitVec 64 := if v42 then (6263731030979658865 : BitVec 64) else v41
  let v44 : Bool := v13 == (15 : BitVec 64)
  let v45 : BitVec 64 := if v44 then (3131865515489829432 : BitVec 64) else v43
  let v46 : BitVec 64 := v11 >>> (4 : BitVec 64)
  let v47 : BitVec 64 := v45 ^^^ v46
  let v48 : BitVec 64 := v47 &&& (15 : BitVec 64)
  let v49 : Bool := decide (v48 < (16 : BitVec 64))
  let v50 : Bool := v15 && v49
  let v51 : Bool := v48 == (1 : BitVec 64)
  let v52 : BitVec 64 := if v51 then (9051005139383707209 : BitVec 64) else (0 : BitVec 64)
  let v53 : Bool := v48 == (2 : BitVec 64)
  let v54 : BitVec 64 := if v53 then (18102010278767414418 : BitVec 64) else v52
  let v55 : Bool := v48 == (3 : BitVec 64)
  let v56 : BitVec 64 := if v55 then (9704381199536204507 : BitVec 64) else v54
  let v57 : Bool := v48 == (4 : BitVec 64)
  let v58 : BitVec 64 := if v57 then (7257036000092981153 : BitVec 64) else v56
  let v59 : Bool := v48 == (5 : BitVec 64)
  let v60 : BitVec 64 := if v59 then (1814259000023245288 : BitVec 64) else v58
  let v61 : Bool := v48 == (6 : BitVec 64)
  let v62 : BitVec 64 := if v61 then (11493583972846619443 : BitVec 64) else v60
  let v63 : Bool := v48 == (7 : BitVec 64)
  let v64 : BitVec 64 := if v63 then (16292555063049989498 : BitVec 64) else v62
  let v65 : Bool := v48 == (8 : BitVec 64)
  let v66 : BitVec 64 := if v65 then (14514072000185962306 : BitVec 64) else v64
  let v67 : Bool := v48 == (9 : BitVec 64)
  let v68 : BitVec 64 := if v67 then (13040162471224305931 : BitVec 64) else v66
  let v69 : Bool := v48 == (10 : BitVec 64)
  let v70 : BitVec 64 := if v69 then (3628518000046490576 : BitVec 64) else v68
  let v71 : Bool := v48 == (11 : BitVec 64)
  let v72 : BitVec 64 := if v71 then (5746791986423309721 : BitVec 64) else v70
  let v73 : Bool := v48 == (12 : BitVec 64)
  let v74 : BitVec 64 := if v73 then (12527462061959317731 : BitVec 64) else v72
  let v75 : Bool := v48 == (13 : BitVec 64)
  let v76 : BitVec 64 := if v75 then (15006518869663149738 : BitVec 64) else v74
  let v77 : Bool := v48 == (14 : BitVec 64)
  let v78 : BitVec 64 := if v77 then (6263731030979658865 : BitVec 64) else v76
  let v79 : Bool := v48 == (15 : BitVec 64)
  let v80 : BitVec 64 := if v79 then (3131865515489829432 : BitVec 64) else v78
  let v81 : BitVec 64 := v47 >>> (4 : BitVec 64)
  let v82 : BitVec 64 := ~~~v81
  let v83 : BitVec 64 := v80 ^^^ v82
  let v84 : BitVec 64 := if v50 then v83 else (0 : BitVec 64)
  (v50,v84)