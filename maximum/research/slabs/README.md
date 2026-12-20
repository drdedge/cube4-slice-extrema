# Centred four-dimensional slab search

Run `python -B search.py` from this directory. The recorded run used NumPy
2.5.5 and SciPy 1.18.1. No Lean build or network access is needed.
The script tests both extrema in [Conjecture 4](https://arxiv.org/pdf/2603.25643#page=4)
using the convention |a·x| ≤ t/2 in the centred unit cube, for a unit vector a.

For k positive coordinates, the script evaluates one minus twice the upper
tail by inclusion–exclusion on the k-dimensional box. The denominator is
2^(k−1) k! times the product of the positive coordinates. Exact zero
coordinates are omitted. The transition points are solved from neighbouring
branches, including the short interval from 0.82842712 to 0.82890906.

## Recorded run

| Test | Final points compared with both bounds |
| --- | ---: |
| Scrambled Sobol samples, k = 1 to 4, seven offset intervals | 1,835,008 |
| Two distinct coordinate blocks, including ties | 1,437,696 |
| Sign walls and offsets shifted by ±0.0000001 | 172,032 |
| Local search starting samples | 70,656 |
| L-BFGS-B final points | 828 |

There were 3,516,220 comparisons of points against both envelopes, including
repeats. The 828 local searches used a further 11,413 objective evaluations.
No counterexample was found. Both apparent violations exceeding 1e−10 were
at t = 0 close to a coordinate axis. Exact arithmetic confirmed zero gap.

For each flagged point the script treats its binary floating-point direction
and offset as exact rationals, normalises by an enclosed square root, and
bounds each remaining radical using integer square roots with denominator
10^60. It checks the resulting volume interval against the minimum and
maximum over the valid candidate directions to avoid relying on rounded
transition points. The controls check that moving either bound inward by
1e−12 at known candidate points gives a detectable discrepancy.

This is a numerical search. Unflagged points have no rigorous enclosure.
In particular, a smaller gap, a thin region missed by the samples or a
positive coordinate ratio below 0.002 could escape detection. Exact zeros
are searched separately. Optimisation results may depend on library versions.

## Near-degenerate follow-up

Run `python -B tiny.py` for an additional 4,056 comparisons, including
ratios as small as 2⁻³². The script checks both envelopes using rational
enclosures at every sampled point, including offsets near each transition.
All 8,112 inequalities passed. These samples address part of the region
below the numerical search cutoff. They do not cover it exhaustively.
