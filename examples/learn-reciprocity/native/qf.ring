; For Y^2=q+rY, pairs (a,b) denote a+bY.
QfOneA + * a 1 * * b 0 q = a
QfOneB + + * a 0 * b 1 * * b 0 r = b
QfCommA + * a c * * b d q = + * c a * * d b q
QfCommB + + * a d * b c * * b d r = + + * c b * d a * * d b r
QfAssocA + * + * a c * * b d q e * * + + * a d * b c * * b d r f q = + * a + * c e * * d f q * * b + + * c f * d e * * d f r q
QfAssocB + + * + * a c * * b d q f * + + * a d * b c * * b d r e * * + + * a d * b c * * b d r f r = + + * a + + * c f * d e * * d f r * b + * c e * * d f q * * b + + * c f * d e * * d f r r
QfDistA + * a + c e * * b + d f q = + + * a c * * b d q + * a e * * b f q
QfDistB + + * a + d f * b + c e * * b + d f r = + + + * a d * b c * * b d r + + * a f * b e * * b f r
QfLiftA + * a c * * 0 0 q = * a c
QfLiftB + + * a 0 * 0 c * * 0 0 r = 0
; The two adjugate equations and their zero right sides.
QfDetA - * + a * b r + * a c * * b d q * * b q + + * a d * b c * * b d r = * - * a + a * b r * * b b q c
QfDetB - * a + + * a d * b c * * b d r * b + * a c * * b d q = * - * a + a * b r * * b b q d
QfKillA - * + a * b r 0 * * b q 0 = 0
QfKillB - * a 0 * b 0 = 0
QfDiagonal - * a + a * 0 r * * 0 0 q = * a a
; For q=1-x^2, r=-x, determinant zero gives a root -a/b.
QfNorm * - * a + a * b ~ x * * b b - 1 * x x * n n = + + * ~ * a n ~ * a n * * x ~ * a n * b n * - * x x 1 * * b n * b n
QfUnscale + + * y y * * x y 1 * - * x x 1 * 1 1 = - + + * x x * x y * y y 1
QfSubZero + - a b b = a
QfZeroLeft * 0 x = 0
QfZeroRight + 0 x = x
; The adjoined element satisfies Y^2+xY+x^2=1.
QfRootA + + + * x x * * 0 0 - 1 * x x + * x 0 * * 0 1 - 1 * x x + * 0 0 * * 1 1 - 1 * x x = 1
QfRootB + + + + * x 0 * 0 x * * 0 0 ~ x + + * x 1 * 0 0 * * 0 1 ~ x + + * 0 1 * 1 0 * * 1 1 ~ x = 0
