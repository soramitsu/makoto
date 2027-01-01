; Cofactors are quadratic and the determinant is cubic.
TrCofScale0 - * + * t a * t c + * t a * t c * * t b + * t b * t c = * * t t - * + a c + a c * b + b c
TrCofScale1 - * * t c + * t b * t c * * t b + * t a * t c = * * t t - * c + b c * b + a c
TrCofScale2 - * * t b * t b * * t c + * t a * t c = * * t t - * b b * c + a c
TrCoalesce + + * * t a * * t t d * * t c * * t t e * * t b * * t t f = * * * t t t + + * a d * c e * b f
TrDoubleLaw + a a = * 2 a
; Multiplication and the adjugate for the basis 1,X,X^2 with X^3=X+1.
TrOne0 + + * a 1 * c 0 * b 0 = a
TrOne1 + + * b 1 * + a c 0 * + b c 0 = b
TrOne2 + + * c 1 * b 0 * + a c 0 = c
TrComm0 + + * a d * c e * b f = + + * d a * f b * e c
TrComm1 + + * b d * + a c e * + b c f = + + * e a * + d f b * + e f c
TrComm2 + + * c d * b e * + a c f = + + * f a * e b * + d f c
TrAssoc0 + + * + + * a d * c e * b f g * + + * c d * b e * + a c f h * + + * b d * + a c e * + b c f i = + + * a + + * d g * f h * e i * c + + * e g * + d f h * + e f i * b + + * f g * e h * + d f i
TrAssoc1 + + * + + * b d * + a c e * + b c f g * + + + * a d * c e * b f + + * c d * b e * + a c f h * + + + * b d * + a c e * + b c f + + * c d * b e * + a c f i = + + * b + + * d g * f h * e i * + a c + + * e g * + d f h * + e f i * + b c + + * f g * e h * + d f i
TrAssoc2 + + * + + * c d * b e * + a c f g * + + * b d * + a c e * + b c f h * + + + * a d * c e * b f + + * c d * b e * + a c f i = + + * c + + * d g * f h * e i * b + + * e g * + d f h * + e f i * + a c + + * f g * e h * + d f i
TrDist0 + + * a + d g * c + e h * b + f i = + + + * a d * c e * b f + + * a g * c h * b i
TrDist1 + + * b + d g * + a c + e h * + b c + f i = + + + * b d * + a c e * + b c f + + * b g * + a c h * + b c i
TrDist2 + + * c + d g * b + e h * + a c + f i = + + + * c d * b e * + a c f + + * c g * b h * + a c i
TrAdjugate1 + + * b - * + a c + a c * b + b c * + a c - * c + b c * b + a c * + b c - * b b * c + a c = 0
TrAdjugate2 + + * c - * + a c + a c * b + b c * b - * c + b c * b + a c * + a c - * b b * c + a c = 0
TrScalar0 + + * t a * 0 b * 0 c = * t a
TrScalar1 + + * 0 a * + t 0 b * + 0 0 c = * t b
TrScalar2 + + * 0 a * 0 b * + t 0 c = * t c
TrExpansion0 + + a + + * b 0 * 0 1 * 0 0 + + * c + + * 0 0 * 0 1 * 1 0 * 0 + + * 1 0 * + 0 0 1 * + 1 0 0 * 0 + + * 0 0 * 1 1 * + 0 0 0 = a
TrExpansion1 + + 0 + + * 0 0 * + b 0 1 * + 0 0 0 + + * 0 + + * 0 0 * 0 1 * 1 0 * + c 0 + + * 1 0 * + 0 0 1 * + 1 0 0 * + 0 0 + + * 0 0 * 1 1 * + 0 0 0 = b
TrExpansion2 + + 0 + + * 0 0 * 0 1 * + b 0 0 + + * 0 + + * 0 0 * 0 1 * 1 0 * 0 + + * 1 0 * + 0 0 1 * + 1 0 0 * + c 0 + + * 0 0 * 1 1 * + 0 0 0 = c
; A square has square norm, via the quadratic adjugate.
TrAdj0 - * + + + * a a * c b * b c + + * c a * b b * + a c c + + + * a a * c b * b c + + * c a * b b * + a c c * + + * b a * + a c b * + b c c + + + * b a * + a c b * + b c c + + * c a * b b * + a c c = + + * - * + a c + a c * b + b c - * + a c + a c * b + b c * - * b b * c + a c - * c + b c * b + a c * - * c + b c * b + a c - * b b * c + a c
TrAdj1 - * + + * c a * b b * + a c c + + + * b a * + a c b * + b c c + + * c a * b b * + a c c * + + * b a * + a c b * + b c c + + + * a a * c b * b c + + * c a * b b * + a c c = + + * - * c + b c * b + a c - * + a c + a c * b + b c * + - * + a c + a c * b + b c - * b b * c + a c - * c + b c * b + a c * + - * c + b c * b + a c - * b b * c + a c - * b b * c + a c
TrAdj2 - * + + * b a * + a c b * + b c c + + * b a * + a c b * + b c c * + + * c a * b b * + a c c + + + * a a * c b * b c + + * c a * b b * + a c c = + + * - * b b * c + a c - * + a c + a c * b + b c * - * c + b c * b + a c - * c + b c * b + a c * + - * + a c + a c * b + b c - * b b * c + a c - * b b * c + a c
; Completing the quadratic determinant to a square.
TrSwitch * * x x * y y = * * x y * x y
TrComplete * * r - * 2 a * x b * r - * 2 a * x b = + * * * r r - 4 * 3 * x x * b b * * 4 * r r - * a + a * b ~ x * * b b - 1 * x x
TrLast + x * * 4 * r r 0 = x
TrNegCube * * * ~ x ~ x ~ x * b b = ~ * * * x x x * b b
TrMinusSq * ~ a ~ a = * a a
