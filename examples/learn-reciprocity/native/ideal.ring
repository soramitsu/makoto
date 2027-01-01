; Change of basis for spans. u and v are coefficients.
IdFirst + * 1 a * 0 c = a
IdSwapCoord + * u a * v c = + * v c * u a
IdFlipTo + * u a * v c = + * u a * ~ v ~ c
IdFlipFrom + * u a * v ~ c = + * u a * ~ v c
IdSubTo + * u a * v c = + * + u v a * v - c a
IdSubFrom + * u a * v - c a = + * - u v a * v c
IdBarRe + + * u a * v c + * u b * v d = + * u + a b * v + c d
IdBarIm ~ + * u b * v d = + * u ~ b * v ~ d
IdBarTwice + + a b ~ b = a
; Area and positivity.
IdArea - * a + + * 0 b * 1 a * 1 b * b - * 0 a * 6 * 1 b = + + * a a * a b * 6 * b b
IdAreaLin - * a + * u b * v d * b + * u a * v c = * - * a d * b c v
IdFlipArea * ~ n v = * n ~ v
IdCollapse + * 4 * n k * 4 * n ~ k = 0
IdZeroLeft * 0 y = 0
IdZeroRight * x 0 = 0
; Multiplying a span by a fixed element.
IdScaleSpanRe - * r + * u a * v c * 6 * s + * u b * v d = + * u - * r a * 6 * s b * v - * r c * 6 * s d
IdScaleSpanIm + + * r + * u b * v d * s + * u a * v c * s + * u b * v d = + * u + + * r b * s a * s b * v + + * r d * s c * s d
IdNegZero ~ 0 = 0
