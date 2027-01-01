; Multiplication of triples modulo t^3-t-1. Coordinates are in order 1, t, t^2.
; C0 = ad + bf + ce. C1 = ae + bd + bf + ce + cf. C2 = af + be + cd + cf.
CuAssoc0 + + * + + * a d * b f * c e g * + + + + * a e * b d * b f * c e * c f i * + + + * a f * b e * c d * c f h = + + * a + + * d g * e i * f h * b + + + * d i * e h * f g * f i * c + + + + * d h * e g * e i * f h * f i
CuAssoc1 + + + + * + + * a d * b f * c e h * + + + + * a e * b d * b f * c e * c f g * + + + + * a e * b d * b f * c e * c f i * + + + * a f * b e * c d * c f h * + + + * a f * b e * c d * c f i = + + + + * a + + + + * d h * e g * e i * f h * f i * b + + * d g * e i * f h * b + + + * d i * e h * f g * f i * c + + + + * d h * e g * e i * f h * f i * c + + + * d i * e h * f g * f i
CuAssoc2 + + + * + + * a d * b f * c e i * + + + + * a e * b d * b f * c e * c f h * + + + * a f * b e * c d * c f g * + + + * a f * b e * c d * c f i = + + + * a + + + * d i * e h * f g * f i * b + + + + * d h * e g * e i * f h * f i * c + + * d g * e i * f h * c + + + * d i * e h * f g * f i
CuComm0 + + * a d * b f * c e = + + * d a * e c * f b
CuComm1 + + + + * a e * b d * b f * c e * c f = + + + + * d b * e a * e c * f b * f c
CuComm2 + + + * a f * b e * c d * c f = + + + * d c * e b * f a * f c
CuDist0 + + * a + d g * b + f i * c + e h = + + + * a d * b f * c e + + * a g * b i * c h
CuDist1 + + + + * a + e h * b + d g * b + f i * c + e h * c + f i = + + + + + * a e * b d * b f * c e * c f + + + + * a h * b g * b i * c h * c i
CuDist2 + + + * a + f i * b + e h * c + d g * c + f i = + + + + * a f * b e * c d * c f + + + * a i * b h * c g * c i
CuScale0 + + * a d * b 0 * c 0 = * a d
CuScale1 + + + + * a 0 * b d * b 0 * c 0 * c 0 = * b d
CuScale2 + + + * a 0 * b 0 * c d * c 0 = * c d
; A monic linear element a+t times its cofactor has constant value -P(-a).
CuLinear0 + + * a - * a a 1 * 1 1 * 0 ~ a = - + ~ a 1 * * ~ a ~ a ~ a
CuLinear1 + + + + * a ~ a * 1 - * a a 1 * 1 1 * 0 ~ a * 0 1 = 0
CuLinear2 + + + * a 1 * 1 ~ a * 0 - * a a 1 * 0 1 = 0
; Multiplication of a+b*t+t^2 by t-b lowers the degree.
CuQuad0 + + * a ~ b * b 0 * 1 1 = - 1 * a b
CuQuad1 + + + + * a 1 * b ~ b * b 0 * 1 1 * 1 0 = - + a 1 * b b
CuQuad2 + + + * a 0 * b 1 * 1 ~ b * 1 0 = 0
CuEliminate - * * b b b + b 1 = ~ + - 1 * a b * b - + a 1 * b b
; Cubic equation of the residue class of t.
CuT0 + + * 0 0 * 1 0 * 0 1 = 0
CuT1 + + + + * 0 1 * 1 0 * 1 0 * 0 1 * 0 0 = 0
CuT2 + + + * 0 0 * 1 1 * 0 0 * 0 0 = 1
CuU0 + + * 0 0 * 0 0 * 1 1 = + 0 1
CuU1 + + + + * 0 1 * 0 0 * 0 0 * 1 1 * 1 0 = + 1 0
CuU2 + + + * 0 0 * 0 1 * 1 0 * 1 0 = + 0 0
; The negative derivative is -Q(x,x), where Q is the divided difference.
CuDerivative - 1 * 3 * x x = ~ - + + * x x * x x * x x 1
