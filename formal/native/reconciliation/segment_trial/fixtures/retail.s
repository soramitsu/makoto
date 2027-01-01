.text
.org 0x3628
    mov x21,x30
    ldr x20,[x0]
    sub sp,sp,#368
    mov x22,#0
    mov x23,#0
    add x0,sp,#160
    mov x9,#0
start:
    str xzr,[x0,x9]
    add x9,x9,#8
    cmp x9,#96
    b.ne start
next:
    mov x24,#65535
    cmp x22,#15
    b.ne setup
    mov x24,#16975
setup:
    add x0,sp,#160
    add x1,sp,#16
    add x2,x1,#16
    add x3,x1,#32
    add x4,x1,#48
    add x5,x1,#64
    add x6,x1,#80
    add x7,x1,#96
    add x9,x1,#112
    str x9,[sp]
    ldr x10,[x20,#8]
    add x10,x10,x23
    stp x10,x24,[x1,#0]
    ldr x10,[x20,#32]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#16]
    ldr x10,[x20,#56]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#32]
    ldr x10,[x20,#80]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#48]
    ldr x10,[x20,#104]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#64]
    ldr x10,[x20,#128]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#80]
    ldr x10,[x20,#152]
    add x10,x10,x23,lsl #3
    stp x10,x24,[x1,#96]
    ldr x10,[x20,#176]
    add x10,x10,x23
    stp x10,x24,[x1,#112]
    b invoke
.org 0x10aa8
invoke:
    bl batch
    add x23,x23,x0
    add x22,x22,#1
    cmp x22,#16
    b.ne next
    add x9,sp,#160
    ldr x10,[x9,#16]
    str x10,[x8,#0]
    ldr x10,[x9,#8]
    str x10,[x8,#8]
    ldr x10,[x9,#32]
    str x10,[x8,#16]
    ldr x10,[x9,#24]
    str x10,[x8,#24]
    ldr x10,[x9,#48]
    str x10,[x8,#32]
    ldr x10,[x9,#40]
    str x10,[x8,#40]
    ldr x10,[x9,#72]
    str x10,[x8,#48]
    ldr x10,[x9,#64]
    str x10,[x8,#56]
    ldr x10,[x9,#0]
    str x10,[x8,#64]
    ldr x10,[x9,#56]
    str x10,[x8,#72]
    ldr x10,[x9,#88]
    str x10,[x8,#80]
    ldr x10,[x9,#80]
    str x10,[x8,#88]
    add sp,sp,#368
    br x21
.org 0x449d0
batch:
    sub sp,sp,#64
    stp x22,x24,[sp]
    str q8,[sp,#32]
    ldp x10,x11,[x1]
    ldr q0,[x10]
    add x12,x10,x11
    ldrb w13,[x12,#-1]
    ldrb w13,[x10,#40]
    ldp x10,x11,[x2]
    ldr q0,[x10]
    add x12,x10,x11,lsl #3
    ldur x13,[x12,#-8]
    ldrh w13,[x10,#34]
    ldp x10,x11,[x3]
    ldr q0,[x10]
    add x12,x10,x11,lsl #3
    ldur x13,[x12,#-8]
    ldrh w13,[x10,#34]
    ldp x10,x11,[x4]
    ldr q0,[x10]
    add x12,x10,x11,lsl #3
    ldur x13,[x12,#-8]
    ldrh w13,[x10,#34]
    ldp x10,x11,[x5]
    ldr q0,[x10]
    add x12,x10,x11,lsl #3
    ldur x13,[x12,#-8]
    ldrh w13,[x10,#34]
    ldp x10,x11,[x6]
    ldr q0,[x10]
    add x12,x10,x11,lsl #3
    ldur x13,[x12,#-8]
    ldrh w13,[x10,#34]
    ldp x10,x11,[x7]
    ldr q0,[x10]
    add x12,x10,x11,lsl #3
    ldur x13,[x12,#-8]
    ldrh w13,[x10,#34]
    ldr x9,[sp,#64]
    ldp x10,x11,[x9]
    ldr q0,[x10]
    add x12,x10,x11
    ldrb w13,[x12,#-1]
    ldrb w13,[x10,#40]
    adr x9,table
    add x9,x9,x22,lsl #2
    br x9
table:
    b call0
    b call1
    b call2
    b call3
    b call4
    b call5
    b call6
    b call7
    b call8
    b call9
    b call10
    b call11
    b call12
    b call13
    b call14
    b call15
call0:
    movz x11,#13026
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#35276
    movk x11,#84,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#13911
    movk x11,#80,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#21365
    movk x11,#4,lsl #16
    movz x12,#52509
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#39584
    movk x12,#1,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#46000
    movk x12,#10,lsl #16
    stp x11,x12,[x0,#80]
    b done
call1:
    movz x11,#26238
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#30616
    movk x11,#169,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#51741
    movk x11,#160,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#44411
    movk x11,#8,lsl #16
    movz x12,#39296
    movk x12,#1,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#12843
    movk x12,#3,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#21964
    movk x12,#21,lsl #16
    stp x11,x12,[x0,#80]
    b done
call2:
    movz x11,#39376
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#46528
    movk x11,#252,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#51296
    movk x11,#239,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#60768
    movk x11,#12,lsl #16
    movz x12,#26157
    movk x12,#2,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#51961
    movk x12,#4,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#65084
    movk x12,#31,lsl #16
    stp x11,x12,[x0,#80]
    b done
call3:
    movz x11,#52567
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#64904
    movk x11,#336,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#64919
    movk x11,#319,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#65521
    movk x11,#16,lsl #16
    movz x12,#12965
    movk x12,#3,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#25577
    movk x12,#6,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#42678
    movk x12,#42,lsl #16
    stp x11,x12,[x0,#80]
    b done
call4:
    movz x11,#156
    movk x11,#1,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#52580
    movk x11,#420,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#50569
    movk x11,#399,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#2011
    movk x11,#21,lsl #16
    movz x12,#65375
    movk x12,#3,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#64710
    movk x12,#7,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#22932
    movk x12,#53,lsl #16
    stp x11,x12,[x0,#80]
    b done
call5:
    movz x11,#13093
    movk x11,#1,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#60492
    movk x11,#503,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#57194
    movk x11,#478,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#3298
    movk x11,#25,lsl #16
    movz x12,#52437
    movk x12,#4,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#38589
    movk x12,#9,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#2016
    movk x12,#64,lsl #16
    stp x11,x12,[x0,#80]
    b done
call6:
    movz x11,#26333
    movk x11,#1,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#18632
    movk x11,#588,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#63327
    movk x11,#558,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#20841
    movk x11,#29,lsl #16
    movz x12,#39196
    movk x12,#5,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#12372
    movk x12,#11,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#50826
    movk x12,#74,lsl #16
    stp x11,x12,[x0,#80]
    b done
call7:
    movz x11,#39443
    movk x11,#1,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#2844
    movk x11,#671,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#52588
    movk x11,#637,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#15792
    movk x11,#33,lsl #16
    movz x12,#26085
    movk x12,#6,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#51893
    movk x12,#12,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#33100
    movk x12,#85,lsl #16
    stp x11,x12,[x0,#80]
    b done
call8:
    movz x11,#52348
    movk x11,#1,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#26692
    movk x11,#753,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#64189
    movk x11,#715,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#28039
    movk x11,#37,lsl #16
    movz x12,#13179
    movk x12,#7,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#25938
    movk x12,#14,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#14334
    movk x12,#96,lsl #16
    stp x11,x12,[x0,#80]
    b done
call9:
    movz x11,#65433
    movk x11,#1,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#3168
    movk x11,#837,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#47696
    movk x11,#795,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#21008
    movk x11,#41,lsl #16
    movz x12,#93
    movk x12,#8,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#65399
    movk x12,#15,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#59054
    movk x12,#106,lsl #16
    stp x11,x12,[x0,#80]
    b done
call10:
    movz x11,#13071
    movk x11,#2,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#49708
    movk x11,#922,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#64037
    movk x11,#876,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#51207
    movk x11,#45,lsl #16
    movz x12,#52454
    movk x12,#8,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#39071
    movk x12,#17,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#37508
    movk x12,#117,lsl #16
    stp x11,x12,[x0,#80]
    b done
call11:
    movz x11,#26190
    movk x11,#2,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#50484
    movk x11,#1006,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#60659
    movk x11,#956,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#55361
    movk x11,#49,lsl #16
    movz x12,#39334
    movk x12,#9,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#12896
    movk x12,#19,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#17212
    movk x12,#128,lsl #16
    stp x11,x12,[x0,#80]
    b done
call12:
    movz x11,#39091
    movk x11,#2,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#50932
    movk x11,#1088,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#47364
    movk x11,#1034,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#3568
    movk x11,#54,lsl #16
    movz x12,#26432
    movk x12,#10,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#52483
    movk x12,#20,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#64202
    movk x12,#138,lsl #16
    stp x11,x12,[x0,#80]
    b done
call13:
    movz x11,#52098
    movk x11,#2,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#5008
    movk x11,#1172,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#63063
    movk x11,#1113,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#7481
    movk x11,#58,lsl #16
    movz x12,#13424
    movk x12,#11,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#26291
    movk x12,#22,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#41756
    movk x12,#149,lsl #16
    stp x11,x12,[x0,#80]
    b done
call14:
    movz x11,#65253
    movk x11,#2,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#41184
    movk x11,#1256,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#26996
    movk x11,#1194,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#14188
    movk x11,#62,lsl #16
    movz x12,#268
    movk x12,#12,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#65486
    movk x12,#23,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#21960
    movk x12,#160,lsl #16
    stp x11,x12,[x0,#80]
    b done
call15:
    movz x11,#3174
    movk x11,#3,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#0]
    movz x11,#45592
    movk x11,#1278,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#16]
    movz x11,#25603
    movk x11,#1215,lsl #16
    movz x12,#0
    stp x11,x12,[x0,#32]
    movz x11,#19989
    movk x11,#63,lsl #16
    movz x12,#13786
    movk x12,#12,lsl #16
    stp x11,x12,[x0,#48]
    movz x11,#0
    movz x12,#27001
    movk x12,#24,lsl #16
    stp x11,x12,[x0,#64]
    movz x11,#0
    movz x12,#7682
    movk x12,#163,lsl #16
    stp x11,x12,[x0,#80]
    b done
done:
    ldr q8,[sp,#32]
    ldp x22,x24,[sp]
    add sp,sp,#64
    mov x0,x24
    mov x1,#0
    ret
