; c=2s+6k, k=m(t-1-4s). The inverse 12m=1+np solves the last slope.
CnSolve - + * 2 + * 2 s * 6 * m - t + 1 * 4 s 1 t = * - * m 12 1 - t + 1 * 4 s
CnAdjust * * n p x = * p * n x
CnStrip - + x 1 1 = x
CnZero + * 2 0 * 6 0 = 0
CnOne - + * 2 0 1 0 = * 1 1
; From a=2x, a+sb=3y, 2a+b-tb=pz extract divisibilities of d=a-bc.
CnSix - a * b + * 2 s * 6 k = - - * 3 a * 2 + a * s b * 6 * b k
CnSixFactor - - * 3 * 2 x * 2 * 3 y * 6 * b k = * 6 - - x y * b k
CnTwice * 2 - a * b c = - - + * 2 a b * t b * - + * 2 c 1 t b
CnTwiceFactor - * p z * * p v b = * p - z * v b
CnBezout * - * m 12 * n p d = - * 6 * m * 2 d * * n p d
CnBezoutOne * - + * n p 1 * n p d = d
CnGather - * 6 * m * p x * * n p * 6 y = * - * m x * n y * 6 p
; The converse substitutions into each congruence.
CnFirst + * u * 6 p * b + * 2 s * 6 k = * 2 + * 3 * u p * b + s * 3 k
CnSecond + + * u * 6 p * b + * 2 s * 6 k * s b = * 3 + * 2 * u p * b + s * 2 k
CnThird - + * 2 + * u * 6 p * b c b * t b = + * 12 * u p * b - + * 2 c 1 t
CnPack + * 12 * u p * b * p v = * p + * 12 u * b v
; Coordinates, determinant and unit basis.
CnLast + * u 0 * b 1 = b
CnDet - * d 1 * 0 c = d
