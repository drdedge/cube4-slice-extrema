# D. Crossings and tilted directions

Two fixed five-dimensional directions exchange order at least twice.
[Transitions.lean](Transitions.lean) proves this for the diagonal and
the normal (6,6,6,6,5)/13. The latter gives the following exact values.

| Doubled distance t | Section volume | Comparison with diagonal |
| --- | --- | --- |
| 0 | 12337/9216 | smaller |
| 1 | 5707/17280 | larger |
| 2 | 13/30720 | smaller |

The theorem `Transitions.crossings` uses the signed fourth-power formula
and continuity. It gives a tie in each of (0,1) and (1,2). The geometric
interpretation follows from [hausdorff5](../extensions/Section5.lean).
These are pairwise crossings. At t = 1 even the winning member of this
pair loses to the axis, whose section is a whole facet of volume one.

## A test for an interior branch

Let f be the continuous section profile of a fixed unit normal u in
dimension n, in the same doubled-distance convention. For 0 < b < 1
set r = √(1−b²). Conditioning on the final cube coordinate z/2 gives
the section profile of (r u,b) at t as

    T(b) = ∫_{−1}^1 f((t−bz)/r) dz / (2r)
         = ∫_{(t−b)/r}^{(t+b)/r} f(s) ds / (2b).

The factor 1/r is the graph area multiplier √(1+(b/r)²).
For a diagonal u this parametrises the family with one exceptional
coordinate. The Lean theorem `Transitions.balance` starts from the
second integral and proves that any interior local extremum satisfies

    (1+bt) f((t+b)/r) + (1−bt) f((t−b)/r) = 2r³ T(b).

The geometric conditioning step in arbitrary dimension remains on paper.
For f twice continuously differentiable near t, Taylor expansion of
the first integral, uniform for |z| ≤ 1, gives

    T(b) = f(t) + b² [3f(t)+3t f′(t)+f″(t)]/6 + o(b²).

This last calculation is analytic. A positive coefficient means a small new
coordinate improves the value along this path. A negative one gives a
loss. If the coefficient vanishes, the test is inconclusive. Neither test controls
directions that split the repeated coordinates. Counting global phase
changes still requires comparison with all competing families.

## Relation to earlier work

Lionel Pournin's [Local extrema for hypercube sections](https://arxiv.org/abs/2203.15054)
studies local optimality at diagonals and sub-diagonals.
[Deep sections of the hypercube](https://arxiv.org/abs/2407.04637)
also compares diagonal volumes across dimensions. Their distance
parameter is t/2 here. The tests above make no priority claim.

## A global restriction at 0.27

[FullSupport.lean](FullSupport.lean) proves that every five-dimensional
maximising unit normal at t = 27/100 has five nonzero coordinates.
Sorting reduces a zero coordinate to the final position. Integrating it
out leaves a four-dimensional section, and the certified bracket for
the four-dimensional optimum gives a strict upper bound of 1.21.
The direction (6,6,6,6,5)/13 exceeds 1.21 by exact arithmetic. This
exclusion uses no grid computations. It does not assert existence or
identify the maximiser.
