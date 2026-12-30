%struct.sbits = type { i64, i64 }
%struct.ztuple_z8z5boolzCz0z5sbv64z9 = type { i8, %struct.sbits }
%struct.Result = type { i8, i64 }

define void @raise(ptr dead_on_unwind noalias writable sret(%struct.Result) align 8 %0, i32 %1) {
  %3 = getelementptr inbounds nuw %struct.Result, ptr %0, i32 0, i32 1
  %4 = getelementptr i8, ptr %0, i64 1
  %5 = alloca i64, align 8
  %6 = load ptr, ptr @throw_location, align 8
  store i8 1, ptr @have_exception, align 1
  store i64 0, ptr %3, align 8
  call void @llvm.memset.p0.i64(ptr align 1 %4, i8 0, i64 7, i1 false)
  call void @copy_sail_string(ptr noundef %6, ptr noundef @.str)
  call void @kill_lbits(ptr noundef %5)
  ret void
}

define void @chain() {
  %1 = alloca %struct.Result, align 8
  %2 = alloca i64, align 8
  call void @raise(ptr dead_on_unwind writable sret(%struct.Result) align 8 %1, i32 1)
  %3 = load i8, ptr @have_exception, align 1
  %4 = trunc i8 %3 to i1
  br i1 %4, label %5, label %6

5:
  store i64 9, ptr %2, align 8
  br i1 true, label %7, label %8

6:
  store i64 9, ptr @global, align 8
  ret void

7:
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %2, ptr align 8 %1, i64 8, i1 false)
  br label %9

8:
  call void @llvm.memset.p0.i64(ptr align 1 %2, i8 0, i64 7, i1 false)
  br label %9

9:
  store i64 7, ptr %2, align 8
  store i8 0, ptr @have_exception, align 1
  store i64 5, ptr @global, align 8
  ret void
}

define void @outer() {
  call void @chain()
  br label %1
1:
  %2 = call %struct.sbits @undefined_sbits()
  br i1 false, label %1, label %3
3:
  ret void
}

define void @model_main() {
  call void @chain()
  store i64 9, ptr @global, align 8
  ret void
}
