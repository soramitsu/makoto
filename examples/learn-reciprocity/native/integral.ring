; Cube the Bezout relation d=m(ud)-l(vd). A multiple of d^3 u^2
; plus a multiple of p(vd)^2-(ud)^2 k remains.
CiBezout * p * * - * m * u d * l * v d - * m * u d * l * v d - * m * u d * l * v d = + * * * d d d * * u u + * * p * m m - * m u * 3 * l v * * k * l l - * 3 * m u * l v * * * d * l l - * 3 * m u * l v - * p * * v d * v d * * * u d * u d k
CiZeroTerm + x * y - z z = x
CiShift - + a b b = a
CiNegMul * a ~ b = ~ * a b
CiCancelDiff * a - b c = - * a b * a c
CiDiffZero - a a = 0
CiZeroPlus + 0 a = a
CiResolve + - a b b = a
CiProductFlip * a b = * b a
CiNegNeg * ~ a ~ b = * a b
CiSwitch * * d m d = * * d d m
; 4N(x)-Tr(x)^2 = 23b^2. 2N(x)-Tr(x)b-11b^2 = 2a^2.
CiTraceB * 23 * b b = - * 4 + + * a a * a b * 6 * b b * + * 2 a b + * 2 a b
CiTraceA * 2 * a a = - - * 2 + + * a a * a b * 6 * b b * + * 2 a b b * 11 * b b
CiTraceFactorB - * 4 * * n n m * * n x * n x = * * n n - * 4 m * x x
CiTraceFactorA - - * 2 * * n n m * * n x * n y * 11 * * n y * n y = * * n n - - * 2 m * x y * 11 * y y
CiScale0 - * n a * 6 * 0 b = * n a
CiScale1 + + * n b * 0 a * 0 b = * n b
; Clear the denominator of x/y by multiplying by the conjugate of y.
CiBarBar0 + + a b ~ b = a
CiBarBar1 ~ ~ b = b
CiNorm0 - * a + a b * 6 * b ~ b = + + * a a * a b * 6 * b b
CiNorm1 + + * a ~ b * b + a b * b ~ b = 0
CiNormProduct + + * - * a + c d * 6 * b ~ d - * a + c d * 6 * b ~ d * - * a + c d * 6 * b ~ d + + * a ~ d * b + c d * b ~ d * 6 * + + * a ~ d * b + c d * b ~ d + + * a ~ d * b + c d * b ~ d = * + + * a a * a b * 6 * b b + + * c c * c d * 6 * d d
CiFold * * a b c = * b * a c
