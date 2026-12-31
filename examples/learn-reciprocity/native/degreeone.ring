; Canonical difference-of-naturals coordinates in a residue field.
RdShared - + a t + b t = - a b
RdSum - + a c + b d = + - a b - c d
RdProduct - + * a c * b d + * a d * b c = * - a b - c d
RdOpp - b a = ~ - a b
RdMinusZero - x 0 = x
RdZeroRight + 0 x = x
RdScalarZero * 0 x = 0
RdProductZero * x 0 = 0
RdOne * 1 x = x
RdZeroZero + 0 0 = 0
; Evaluation in the quadratic order.
RdEvalAdd + + a c * w + b d = + + a * w b + c * w d
RdEvalMul + - * a c * 6 * b d * w + + * a d * b c * b d = - * + a * w b + c * w d * + - * w w w 6 * b d
RdW - * 2 + a * w b * + - * 2 w 1 t b = - + * 2 a b * t b
RdDiscriminant * * 2 2 + - * w w w 6 = + * - * 2 w 1 - * 2 w 1 23
RdTwice * 2 * v - 1 t = * * 2 v - 1 t
RdUnify + - - 1 t 1 t = 0
RdOppUnit - - 1 t 1 = ~ t
; The integer vector (-w,1) complements (p,0).
RdBasisFirst + * u p * b ~ w = - * p u * w b
RdBasisRecover + - * p u * w b * w b = * p u
RdRightZero x = + x 0
RdRootZero + - * 0 0 0 6 = 6
RdDrop + x * 0 y = x
