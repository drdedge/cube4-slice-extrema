# What transfers to slabs and five dimensions?

These are analytic deductions and proposals for formalisation. The Lean
theorems in this directory concern four-dimensional sections. None of the
finite searches proves an optimum over all normals.

Write Fₙ(x,t) for section volume at x·y = t/2 and Wₙ(x,t) for the
volume of |x·y| ≤ t/2 in the centred unit n-cube, with x a unit normal.
Fubini in orthonormal coordinates with first axis x and central symmetry give

    Wₙ(x,t) = ∫₀ᵗ Fₙ(x,s) ds     (t ≥ 0).

The factor 1/2 from the offset cancels the two symmetric halves. A Lean
proof could also integrate the graph chart in the largest coordinate.

## Four-dimensional slabs

The [3,516,220 comparisons](slabs/README.md) concern both extrema.
By the section minimum classification, W₄ ≥ t for 0 < t ≤ √2−1,
with equality exactly on the axes. Every non-axis gives a strict inequality
throughout the open integration interval, even when the equal pair ties
at its right endpoint. At zero every slab has volume zero. Integrating a
section upper envelope need not be sharp since the winning normal can vary.

For a normal (a,b,0,0) with a ≥ b ≥ 0 and 0 < t < 1, put s = a+b.
The trapezoidal density gives t/a for t ≤ a−b and otherwise

    W₄ = 1 − (s−t)² / (2(s²−1)).

The first expression increases with s. The derivative of the second is
(s−t)(1−st)/(s²−1)². Hence among normals of support at most two the
minimum is min(t,√2 t−t²/2). The maximum is √2 t−t²/2 up to 1/√2,
then (1+t²)/2 at s = 1/t.

### Near the two-coordinate family

The [4,056 extra tests](slabs/README.md) include directions close to
vanishing coordinates. For a sorted nonnegative unit normal (a,b,c,d)
with b > 0 put s = a+b and q = c²+d². When

    a−b+c+d ≤ t ≤ a+b−c−d,

condition on Z = cU+dV for independent uniforms on [−1,1]. Both shifted
thresholds t±Z are on the triangular tails of the two-coordinate density.
Averaging the quadratic tails with E[Z²] = q/3 gives

    W₄ = 1 − ((s−t)² + q/3)/(4ab),
    4ab ((1+t²)/2 − W₄) = (st−1)² + q(t²−2/3).

Thus for √(2/3) < t < 1 throughout this chamber, the moving pair beats
every direction with q > 0. Equality requires q = 0 and st = 1.
On the separate plateau 0 ≤ t ≤ a−b−c−d the same conditioning gives
W₄ = t/a. These arguments leave other chambers open.

## Five-dimensional minima near zero

The [6,278,688 cases per objective](higher/README.md) compare sampled
directions. A different argument extends the four-dimensional lower
bound to 0 ≤ t ≤ 1/10 in five dimensions.

Take d to be the smallest absolute coordinate. If d = 0, integrate
out that coordinate and apply the four-dimensional theorem. Otherwise
write x = (r u,d) up to symmetry, where r = √(1−d²), u is a nonnegative
unit four-vector and L = r ∑ uᵢ. Slicing in the last coordinate gives

    F₅(x,t) = (1/r) average_{s ∈ [t−d,t+d]} F₄(u,s/r).

The graph over the last coordinate and three orthogonal directions in
the four-space has volume factor √(1+(d/r)²) = 1/r.
Set h = (√2−1)r. For |s| ≤ h the integrand is at least one. For
h ≤ |s| ≤ L, interpolating the section at h with the support vertex
at L gives a copy scaled by (L−|s|)/(L−h), using symmetry for s < 0.
The volume scales as its cube. Thus the shortfall below one is at most
3(|s|−h)₊/(L−h), also valid beyond support. Its average is at most

    3 ((d+t−h)₊² + (d−t−h)₊²) / (4d(L−h)).

Here t < h. The numerator increases with t by convexity and symmetry.
Use t = 0.1, where the second term vanishes since d ≤ 1/√5 < 0.448
and h > 0.37. Also L−h ≥ (2−√2)L ≥ 2d since L ≥ r and L ≥ 4d.

* For d ≤ 0.27 there is no loss.
* For 0.27 < d ≤ 0.35, the overshoot is at most 0.23d, so the loss
  is at most 3(0.23)²/8 < (0.27)²/2.
* For 0.35 < d < 0.448, it is at most 0.4d, giving loss at most
  0.06 < (0.35)²/2.

In each case the loss is strictly less than d²/2 ≤ 1−r.
Consequently F₅ > 1 for full support. The axis alone up to symmetry
minimises sections on this interval and slabs for 0 < t ≤ 0.1.
This does not reach 0.27. Formalisation needs the dimension reduction,
the interpolation bound for section measure and the slab integral.

## Rational enclosures at 0.27

The [42,484 integer tuples](higher/README.md) give 40,212 distinct
primitive rays after division by the common divisor. Normalised entries
can be irrational. A finite Lean verification could bound the length
of v between k/10¹² and (k+1)/10¹² by squaring, bound each signed
fourth and fifth power with the appropriate sign, and compare by integer
cross multiplication. Separating cuts for the section and slab are
1.21655 and 0.35039 respectively, above every tested non-diagonal value
and below the diagonal. A proof would need exhaustive enumeration,
the interval rule and the five-dimensional geometric formula. Even
then, arbitrary real directions would remain outside that finite check.
The explicit (5,6,6,6,6)/13 comparison in the experiment already
excludes every zero-coordinate section maximiser at 0.27 on paper.
