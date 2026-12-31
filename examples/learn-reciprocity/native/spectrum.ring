; Arithmetic of signed representatives.
SpShift + - x y y = x
SpUnshift - + x y y = x
SpOpposite ~ - x y = - y x
SpMinusProduct ~ * n ~ k = * n k
SpSubtract - + * n a r + * n b r = * n - a b
SpNegSum - ~ x y = ~ - + x y 0
SpNegSlope - ~ x * r ~ y = ~ - x * r y
SpNegDiv ~ * n k = * n ~ k
SpNegSquare * ~ x ~ x = * x x
SpNegNeg ~ ~ x = x
SpAbsCross * b * ~ x y = ~ * b * x y
SpNegMixed + + * a * ~ x ~ x * c * ~ y ~ y * b * ~ x ~ y = + + * a * x x * c * y y * b * x y
; The intersection of the primes at 2 and 3 is the indicated slope
; modulo 12. In the converse take a=6k+2sb.
SpCRT0 - + * 2 a b * 1 b = - * 6 a * 4 + a * 0 b
SpCRT1 - + * 2 a b * 5 b = - * 6 a * 4 + a * 1 b
SpCRT - * 6 * 2 x * 4 * 3 y = * 12 - x y
SpMake0 + * 2 + * 6 k * 2 * 0 b b = + * 12 k * 1 b
SpMake1 + * 2 + * 6 k * 2 * 1 b b = + * 12 k * 5 b
SpAtTwo + * 6 k * 2 * s b = * 2 + * 3 k * s b
SpAtThree + + * 6 k * 2 * s b * s b = * 3 + * 2 k * s b
; Norm equation in the two coordinate systems.
SpFourQ * 4 + + * a a * a b * 6 * b b = + * + * 2 a b + * 2 a b * 23 * b b
SpFourIndex * 4 * * 6 p m = * m * 24 p
; Norm of a product, norm on a span and change of representative.
SpNormTimes + + * - * a c * 6 * b d - * a c * 6 * b d * - * a c * 6 * b d + + * a d * b c * b d * 6 * + + * a d * b c * b d + + * a d * b c * b d = * + + * a a * a b * 6 * b b + + * c c * c d * 6 * d d
SpNormLin + + * + * u a * v c + * u a * v c * + * u a * v c + * u b * v d * 6 * + * u b * v d + * u b * v d = + + * + + * a a * a b * 6 * b b * u u * + + * c c * c d * 6 * d d * v v * + + + * 2 * a c * a d * b c * 12 * b d * u v
SpNormFactor + + * * n a * u u * * n c * v v * * n b * u v = * n + + * a * u u * c * v v * b * u v
SpAssoc * h * n x = * * h n x
