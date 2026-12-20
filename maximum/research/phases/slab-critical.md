# The closed four-sign chamber

This covers 12 of the 28 initially unresolved full-support slab strata
in [the angular screen](../programme/A.md), including ties and walls.
Use bit weights 1, 2, 4, 8 for negative signs on a, b, c, d. The active
set must be contained in {0,4,8,12} and must contain those four masks
after zero signs are included. Equivalently, for sorted positive
coordinates,

    a−b+c+d ≤ t ≤ a+b−c−d.

There are four possible adjacent tie patterns (a=b or a>b, c=d or c>d),
each with the lower wall, upper wall or neither in the unresolved list.

## Verified reduction

[SlabCritical.lean](SlabCritical.lean) proves that replacing c,d by
r=√(c²+d²),0 preserves the norm, ordering and both volumes. The section
formula is (s−t)/(2p), with s=a+b and p=ab. The slab formula is

    W = 5/6 − F(s)/(12p),     F(s)=2s²−6ts+3t²+1.

The theorem `pair_stationary` gives the two alternatives for a critical
point of F(s)/p obtained by varying each argument separately. Its
hypotheses are local extrema in the two one-variable problems.

## Exclusion of global extrema on paper

For c,d positive, r<c+d. Thus after merging, both chamber inequalities
are strict and 0<r<b. We can vary a,b independently near the merged
point, replacing r by √(1−a²−b²) and sorting a,b if needed. Global
extremality would force local extremality of the displayed formula on
this open neighbourhood.

For the section, differentiating gives a=b and s=2t. Along a=b the
value 2(s−t)/s² has a strict maximum at s=2t, whereas splitting the pair
at fixed s increases it. This is a saddle.

For the slab the two alternatives are as follows.

* If 3t²=2 and 2s=3t then F(s)=0, so W=5/6. The axis gives t<5/6,
  while the diagonal gives (8t+1)/9>5/6.
* Otherwise a=b and s=t+1/(3t). Along a=b the volume is
  1/6+2t/s−(3t²+1)/(3s²), a strictly concave quadratic in 1/s
  attaining its maximum at this point. Thus a minimum is impossible.
  If t≥1, the axis gives one whereas W<1 by the strict chamber
  inequalities. For t<1 the strict inequalities r<t and r<s−t, with
  r²=1−s²/2, imply (9t²−1)(3t²−1)>0 and (3t²−1)(t²−1)>0.
  Hence t<1/3. Also s<√2 gives t>29/100 since t+1/(3t)
  decreases up to 1/√3 and exceeds √2 at 29/100.

  At the stationary point W=1/6+3t²/(3t²+1). Write G for the
  diagonal slab value t(16−8t²+3t³)/12, obtained by subtracting
  the two caps. Put P=12(3t²+1)(G−W). Substituting
  t=(29/100+x/3)/(1+x) gives

      81000000000000 (1+x)^6 P =
        (200x+213)(40000000000x^5+188300000000x^4+
        348468000000x^3+315120660000x²+138037320000x+23085031293).

  This is positive for x≥0. Thus the diagonal rules out a maximum.

These final neighbourhood, saddle and competitor comparisons are written
arguments. They do not yet form a Lean exclusion theorem.
