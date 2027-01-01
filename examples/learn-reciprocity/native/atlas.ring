; Lattice coordinates are written in the basis 1,w with w^2=w-6.
; x=(a,b), y=(c,d), z=(e,f). Q=x*bar x, L=Tr(bar x*y), D=det(x,y).
AtSwapMid + + + * 2 * a c * a d * b c * 12 * b d = + + + * 2 * c a * c b * d a * 12 * d b
AtNegNorm + + * ~ a ~ a * ~ a ~ b * 6 * ~ b ~ b = + + * a a * a b * 6 * b b
AtNegMid + + + * 2 * a ~ c * a ~ d * b ~ c * 12 * b ~ d = ~ + + + * 2 * a c * a d * b c * 12 * b d
AtPolar + + + * - c a - c a * - c a - d b * 6 * - d b - d b + + + * 2 * a c * a d * b c * 12 * b d = + + + * c c * c d * 6 * d d + + * a a * a b * 6 * b b
AtGram * * + + * a a * a b * 6 * b b + + * c c * c d * 6 * d d 4 = + * 23 * - * a d * b c - * a d * b c * + + + * 2 * a c * a d * b c * 12 * b d + + + * 2 * a c * a d * b c * 12 * b d
AtGramLeft * * * n a * n c 4 = * * n n * * a c 4
AtGramRight + * 23 * n n * * n b * n b = * * n n + 23 * b b
AtGramSign * ~ n ~ n = * n n
AtBarNorm + + * + a b + a b * + a b ~ b * 6 * ~ b ~ b = + + * a a * a b * 6 * b b
AtBarMid + + + * 2 * + a b + c d * + a b ~ d * ~ b + c d * 12 * ~ b ~ d = + + + * 2 * a c * a d * b c * 12 * b d
AtBarDet - * + a b ~ d * ~ b + c d = ~ - * a d * b c
; Multiplication of coordinates (a,b)*(c,d)=(ac-6bd,ad+bc+bd).
AtCommRe - * a c * 6 * b d = - * c a * 6 * d b
AtCommIm + + * a d * b c * b d = + + * c b * d a * d b
AtAssocRe - * - * a c * 6 * b d e * 6 * + + * a d * b c * b d f = - * a - * c e * 6 * d f * 6 * b + + * c f * d e * d f
AtAssocIm + + * - * a c * 6 * b d f * + + * a d * b c * b d e * + + * a d * b c * b d f = + + * a + + * c f * d e * d f * b - * c e * 6 * d f * b + + * c f * d e * d f
AtScaleRe - * * n a c * 6 * * n b d = * n - * a c * 6 * b d
AtScaleIm + + * * n a d * * n b c * * n b d = * n + + * a d * b c * b d
; The scalar n cancels from twice the quotient of the basis elements.
AtLinearRe - * - + + + * 2 * a c * a d * b c * 12 * b d - * a d * b c a * 6 * * 2 - * a d * b c b = * * 2 + + * a a * a b * 6 * b b c
AtLinearIm + + * - + + + * 2 * a c * a d * b c * 12 * b d - * a d * b c b * * 2 - * a d * b c a * * 2 - * a d * b c b = * * 2 + + * a a * a b * 6 * b b d
AtScaleDiff - * n b * n s = * n - b s
AtScaleTwo * 2 * n s = * n * 2 s
AtScaleSign * n ~ 1 = ~ n
; Standard ideal bases (1,w) and (2,w).
AtQ1 + + * 1 1 * 1 0 * 6 * 0 0 = * 1 1
AtL1 + + + * 2 * 1 0 * 1 1 * 0 0 * 12 * 0 1 = * 1 1
AtW1 + + * 0 0 * 0 1 * 6 * 1 1 = * 1 6
AtQ2 + + * 2 2 * 2 0 * 6 * 0 0 = * 2 2
AtL2 + + + * 2 * 2 0 * 2 1 * 0 0 * 12 * 0 1 = * 2 1
AtW2 + + * 0 0 * 0 1 * 6 * 1 1 = * 2 3
