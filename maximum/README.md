# A fixed-offset maximum for four-dimensional cube slices

Candidate computer-assisted proof for review, at t = 27/100 only.
The plane is a·x = t/2 in the centred unit cube, with a unit normal.
Maximum.lean contains twelve kernel-checked lemmas using Std 4.36.0.
Replay.lean is an executable exact-integer calculation. Its correctness and
the geometric and calculus arguments below require human review. There is
no end-to-end Lean theorem about real slice volume in this package.

## Reproduction

From this directory in PowerShell, with Lean 4.36.0 available through elan:

    lean -DwarningAsError=true -o Maximum.olean Maximum.lean
    $env:LEAN_PATH='.'
    lean Tamper.lean
    lake build replay
    .lake/build/bin/replay.exe
    .lake/build/bin/replay.exe --tamper
    python -IBS crosscheck.py

Tamper.lean must fail twice with false propositions (exit 1).
Normal replay must report 2535 cones, 61823 nodes, depth 28 (exit 0).
The lowered bound 1.20770 must give an unresolved subdivision (exit 1).
An unresolved calculation alone does not disprove a bound.
The Python check constructs coefficients by polynomial convolution.
Lean uses fourth finite differences. Both share the same subdivision method.

## Proposed proof

Order the absolute coordinates a ≥ b ≥ c ≥ d ≥ 0. The volume is continuous
on the unit sphere here. To see this, integrate out a largest coordinate.
The resulting indicator on a three-cube converges almost everywhere under
perturbation, since its boundary consists of null hyperplanes unless all
other coordinates vanish. In that case t differs from 1 and the indicator
is locally constant. Hence a maximum exists. At coordinates equal to zero
the bounds below extend by continuity, since strict Chamber 14 requires
a+b-c-d < t < -a+b+c+d and its closure at d=0 requires a=b=c
and t=a, impossible here.

### Exclusion outside Chamber 14

Homogenise by writing T = (27/100) ||(a,b,c,d)|| and
H = 10000 T² - 729(a²+b²+c²+d²).
Let N be the signed sum of positive cubes from the Irwin–Hall formula.
The volume is 100 T N / (27·48abcd). Thus it suffices to show

    P = 48·27·120778 abcd - 10000000 T N ≥ 0

on H=0 outside the open chamber. The five starting rays generate the sorted
nonnegative cone with T ≥ 0 by successive differences. A wall having values
of opposite signs on two rays cuts their edge. Replacing either endpoint
by the intersection ray gives two cones covering the original cone.
Iterate until each signed linear form has constant weak sign. Discard zero
volume cones and the chamber with exactly the all-positive and four
single-negative signs active. Its relevant boundary is covered by neighbouring
cones, since T can be moved either way and both walls are positive at a
candidate point. This decomposition precedes imposing H=0.

Scale rays to a common first coordinate. For each homogeneous quartic use
the symmetric four-linear polar form multiplied by 24. Its entries on the
70 unordered ray quadruples are fourth finite differences at zero, or
equivalently monomial coefficients times the product of multiplicity
factorials. Nonnegative entries imply nonnegativity throughout the cone
by multilinearity. Strictly one-signed entries for Ha² exclude H=0.
Otherwise test P or yP-xHcd with integers x,y and y>0. The latter
has the required sign on H=0 by the multiplier lemma. Bisect unresolved
cones along a longest edge. Both children use doubled rays with the
replaced ray equal to the endpoint sum. Multilinearity gives the binomial
update in Replay.lean. No unresolved leaves remain at the proposed bound.

The original rational witness gives 369114732629/305613000000 > 1.20778.
Consequently the maximum lies strictly inside Chamber 14.

### Symmetry

The third_coordinate lemma gives c > 83/200. Hold one of the largest
three coordinates d₀ fixed and vary the other triple A ≥ B ≥ C at fixed
sum and sum of squares. Its numerator is K + 24ABC with K constant
(fixed_triple). If A > B, decrease A slightly to X in (B,A).
The remaining two coordinates Y,Z have sum A+B+C-X and squared sum
A²+B²+C²-X². The discriminant lemma gives a positive discriminant.
Taking the ordered quadratic roots makes Y,Z tend to B,C, including
when B=C. The perturbation stays positive and within the chamber by
openness and permutation symmetry. By product_drop, XYZ < ABC.
By improves, the new volume strictly increases, a contradiction.
If a>b hold c fixed. If b>c hold a fixed. Therefore a=b=c.

### One variable

Write u=d/a, r=3+u², s=0.27√r. The volume is
√r ((3+u-s)³-(3-u-s)³-3(1+u-s)³)/(48u).
The chamber condition is 1-u < s < 1+u, a connected interval ending at
u=1. Differentiation gives (1-u)Q(u,s)/(16u²√r), with the cleared
numerator verified by derivative_numerator. Reduction and elimination give
poly(u)=10000(A(u)-s B(u))(A(u)+s B(u)).
A and B are positive on (0,1), since 3+3u-6u² ≥ 0 and 9-3u² > 0.
Thus poly and Q have the same sign there.

Set u=z/(1+z) and multiply by (1+z)^8. The transform lemma gives two
sign changes. Descartes' rule and the two opposite-sign brackets in
bracket prove exactly two roots, both simple. Both brackets lie in
the chamber. The first root is a local maximum and the second a local
minimum. The endpoint u=1 gives 1.207216333… below the witness.
The other endpoint is excluded by the competing-chamber bound.
Hence the first root in (0.53567753,0.53567754) gives the unique ordered
maximiser. The remaining maximisers follow by symmetry.

The approximate volume 1.20778937074135 is descriptive. The algebraic
root and the volume formula specify the proposed exact answer.

