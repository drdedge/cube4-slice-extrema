# A three-coordinate exclusion for sections

[SectionCritical.lean](SectionCritical.lean) gives a test for local extrema
that may survive a first derivative screen. Write the four coordinates as
x, y, z, w in any order, and put s = x+y+z, q = x²+y²+z² and p = xyz.
Suppose a cleared comparison has the form

    C(s,q,w) + k p ≤ F w p

with equality at a sphere point, k nonzero and C smooth along rescalings
of the triple. Then x,y,z cannot be three distinct positive numbers
at a local maximum. Reversing all signs gives the minimum test.

Indeed, at three distinct coordinates the old reflection lemma supplies
a nearby smaller product at fixed s and q. Reflecting the complementary
triple (1−z,1−y,1−x) and complementing back gives a larger product.
When w varies, multiply each triple by the same factor
r = √((1−w²)/q). The two cleared comparisons become

    h(w) + p g(w) ≤ 0,    g(w) = r³(k−Fw),

where p is the original product for each perturbed triple. The two
products straddle the attaining one. Affinity forces g = 0 and both
comparisons attain zero. Their derivatives must vanish there, forcing
g′ = 0 as well. But g = 0 gives k = Fw, and then g′ = −F ≠ 0.

The Lean theorem `triple_exclusion` implements this argument.
`chamber_levels` applies it to the smooth Chamber 14 upper comparison
`LocalCap`, with k = 24, for every offset. It leaves only the diagonal,
3+1, 2+2 and 1+3 patterns for sorted coordinates. It needs no lower
competitor. At a sweep wall a bound on the actual positive-part formula
does not automatically give a bound on the extended polynomial.

The same algebra also applies on paper to two more open chambers.
For the signed cubic numerator of [the indexed formulas](../../../verify_formulas.py),
take w to be the largest coordinate and the other three as the triple.

| Chamber | k | C(s,q,w) |
| --- | ---: | --- |
| 7 | 24 | 2(t−w)³ + 6(w−t)s² − 12(w−t)q |
| 10 | 48 | (w−s−t)³ |

These expansions follow by collecting the signed cubes. The chamber
identifications for these two rows are outside Lean. This test excludes
local extrema with three distinct entries in the indicated triple.
It does not exclude saddle points or compare the surviving families.
