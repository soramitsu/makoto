; Native ring equalities for the cubic discriminant.
; P(x)=x^3-(x+1). Q(x,y)=x^2+xy+y^2-1.
DrCube * - x y - + + * x x * x y * y y 1 = - - * * x x x + x 1 - * * y y y + y 1
DrDifference * - x z + + x y z = - - + + * x x * x y * y y 1 - + + * y y * y z * z z 1
DrFirst * - x y - x y = + - 4 * 3 * z z - * 4 - + + * x x * x y * y y 1 * 3 * + + x y z - + x y z
DrSecond * - y z - z x = + - 1 * 3 * z z - + - + + * y y * y z * z z 1 - + + * z z * z x * x x 1 - + + * x x * x y * y y 1
DrPairSq * * a b * a b = * * a a * b b
DrDiscriminant + * - 4 * 3 * z z * - 1 * 3 * z z - 1 * 3 * z z 23 = * - * * z z z + z 1 * ~ 27 + - * * z z z z 1
DrCycle * - y z * - z x - x y = * - x y * - y z - z x
DrSwap * - x z * - z y - y x = ~ * - x y * - y z - z x
DrSquares * - x y + x y = - * x x * y y
DrDouble - x ~ x = * 2 x
