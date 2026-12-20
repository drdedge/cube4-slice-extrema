# B. A dimension-independent minimum?

Use the doubled offset t, so the Euclidean distance is |t|/2. The target is
section volume at least one through t = √2−1. This endpoint cannot increase.
The equal pair, padded by zeros, gives √2−t by elementary line length and
the unit volume of the remaining factors.

## What is checked

[DimMin.lean](DimMin.lean) works in every dimension n+1. Write a for the
positive first coordinate of a unit normal and b for the remaining vector.
Whenever |t| + ‖b‖₁ ≤ a, including equality, the section is a graph over
the entire base cube. Its Gram matrix is I + vvᵀ with v = b/a, so the
volume factor is 1/a. The proof computes the normalised Hausdorff measure
directly. The resulting bound is sharp only for b = 0. The corresponding
slab has volume t/a for nonnegative t. The location of the pivot can be
changed by signed permutation.

## Beyond the plateau, on paper

In every dimension the lower bound is strict for **4/5 ≤ a < 1** throughout
the proposed interval, with no restriction on ‖b‖₁. Here is a proof to
formalise next. Let Y be the sum of the remaining coefficients times
independent uniforms on [−1,1]. Conditioning on them, the graph gives
section volume P(|t−Y| ≤ a)/a. Its density is symmetric and non-increasing
on the positive half-line. This follows inductively since convolution with
a centred uniform averages over a sliding interval, whose integral cannot
increase as its centre moves right.

By layer cake this density is a probability mixture of centred uniform
densities. More explicitly, a superlevel interval of radius r at level u
contributes weight 2r du. For a uniform on [−r,r] the one-sided probability
above s > 0 is at most 2r²/(27s²), since the maximum of z²(1−z)/2 on
[0,1] is 2/27. Averaging, the mean squared radius is three times the
variance of Y, hence 1−a². The discarded probability divided by 1−a is at most

    (2/27)(1+a) ((a−t)⁻² + (a+t)⁻²).

This increases with t ≥ 0 and decreases with a because each derivative in a
has numerator −2−a±t. At a = 4/5 and t = √2−1 < 29/70 it is bounded by
(2/15)((70/27)² + (14/17)²) < 1. This leaves normals with all absolute
coordinates below 4/5 as the difficult case outside the verified regions.

## Literature and priority

* [König and Rudelson](https://arxiv.org/abs/1908.09358) prove a positive
  dimension-independent bound at distance at most 1/2 in fixed codimension.
  The constant in that general estimate is below one. Their introduction
  recalls Vaaler's sharp central theorem.
* [Pournin, Local extrema for hypercube sections](https://arxiv.org/abs/2203.15054)
  treats local behaviour at diagonal and subdiagonal directions.
  [Deep sections of the hypercube](https://arxiv.org/abs/2407.04637)
  includes comparisons across dimensions for diagonal sections. These
  comparisons alone cannot rule out other normals.
* [Brandenburg, De Loera, Luo and Meroni](https://arxiv.org/abs/2603.25643)
  give the four-dimensional conjecture that motivates this endpoint.

A targeted search for non-central cube section minima and sharp density
bounds did not establish either a proof or priority for this precise
all-dimensional question. No novelty claim is made here.
