# C. How many distinct coordinate magnitudes?

**No fixed bound holds for every global extremiser.** For any dimension
D and any t > 1 take q = (t−1)/t and normalise (1,q,…,q^(D−1)) to
Euclidean length one. Its coordinates are positive and strictly decreasing.
Normalisation can only reduce the sum, which is strictly below
1/(1−q) = t. The section is empty and the slab contains the whole cube.
These are a global section minimum and slab maximum. For instance t = 3/2
is within the offset range in every dimension D ≥ 3.

[Structure.lean](Structure.lean) proves this for the actual measures in
`distinct_extremiser`. Signed permutations preserve all D magnitudes.
An axis also attains both optima. The example leaves open whether **some**
simple direction always attains each optimum, and whether positive sections
or unsaturated slabs admit such a bound on every optimiser.

## One vertex beyond the cutting plane

Take a positive unit normal x with D coordinates, let s = ∑ xᵢ − t
and assume 0 < s < 2 min xᵢ. Measured from the positive corner the cap
is a simplex with intercepts s/(2xᵢ). Its volume is proportional to
s^D / ∏ xᵢ. Differentiating in the offset gives a section proportional to
s^(D−1) / ∏ xᵢ. The centred slab omits two equal caps.
Thus, for either exponent p, logarithmic differentiation on the sphere
gives the stationary equations

    p/s − 1/xᵢ = m xᵢ

for a common multiplier m. Each coordinate solves the same quadratic.
If two values u and v differ, elimination gives p u v = s(u+v).
Since s < 2u and s < 2v, this forces p < 4.

Lean proves the algebraic implications `reciprocal_two_levels` and
`reciprocal_constant`. In this open chamber only the diagonal can be
stationary for sections in D ≥ 5 and slabs in D ≥ 4. The simplex formula
and the variational step here are paper arguments. Other chambers, walls
and changing support require separate analysis.

This calculation is local. For related global results see
[Pournin, Shallow sections of the hypercube](https://arxiv.org/abs/2104.08484).
[Pournin, Local extrema for hypercube sections](https://arxiv.org/abs/2203.15054)
studies diagonal and sub-diagonal directions. Both use physical distance,
equal to t/2 here. No priority claim is made.
