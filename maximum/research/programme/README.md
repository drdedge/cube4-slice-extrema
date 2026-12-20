# Research beyond the paper

The five briefs separate checked results from open problems. All offsets
are twice the Euclidean distance. No priority claim is intended.

| Question | Progress | Remaining question |
| --- | --- | --- |
| [A. Four-cube phases](A.md) | Small and deep extrema, first slab minimum transition, full slabs and empty sections | Compare all branches and wall strata on the gaps in the table |
| [B. Dimension-independent minimum](B.md) | Dominant-coordinate formula in Lean and an analytic estimate for a largest coordinate at least 4/5 | Prove or disprove the sharp lower bound for the remaining normals |
| [C. Distinct magnitudes](C.md) | No uniform bound for every extremiser in the saturated regime | Classify positive sections and unsaturated slabs |
| [D. Phase changes](D.md) | Two rigorous crossings for a fixed pair of five-dimensional normals and a stationarity condition | Identify changes of the global envelope |
| [E. Reusable certificates](E.md) | Checker with explicit unresolved cells and a rank criterion, tested on a simplex | Construct effective local rules and termination bounds for other objectives |

## Do section volume and higher moments select the same directions?

They can distinguish normals that tie for largest volume. Use the
[power-sum convention on page 2](https://arxiv.org/pdf/2603.25643#page=2),
integrating ∑ᵢ xᵢᵐ over the section. For m = 4 this differs from the
fourth power of Euclidean length. At t = 1/√13 the two volume maxima
in [MaxOrbit](../equality/MaxOrbit.lean) give the following results.
Entries are moments **divided by √13**.

| m | (3,2,0,0)/√13 | (2,2,2,1)/√13 | Difference |
| --- | ---: | ---: | ---: |
| 2 | 17/162 | 49/480 | 37/12960 |
| 4 | 19/1215 | 33/2240 | 493/544320 |

Consequently the second normal cannot maximise either moment. This does
not show that the first normal wins globally.

For the pair solve 3x+2y = 1/2. All y in [−1/2,1/2] are admissible.
The two unconstrained coordinates each contribute 2⁻ᵐ/(m+1), and the
area factor after division by √13 is 1/3. For the other normal put
h = (1/2−w)/2, so x+y+z = h and the corresponding factor is 1/2.
For fixed x and w the admissible y interval has length 1−|h−x|.
Its integral in x is 3/4−h². Multiplying by xᵐ and integrating on
either side of h gives the repeated term in [Moments.lean](Moments.lean).
Lean proves both differences for the reduced integrals. This reduction
from geometric moments is on paper.

For a separate check run `python -IBS research/programme/moments.py`
from maximum. For a ray with k positive entries aᵢ and a cap cut at
height H, substitute uᵢ = aᵢ(1/2−xᵢ). Inclusion–exclusion for uᵢ ≤ aᵢ
gives a signed simplex for each sign vector σ. Write
h = max(0, σ·a/2−H). After translation expand (σᵢ/2−uᵢ/aᵢ)ᵐ.
The integral of uᵢʲ over the positive simplex of sum at most h is
j! h^(k+j)/(k+j)!. Divide by ∏aᵢ. For a section, differentiating
the cap with respect to −H replaces k by k−1 in that integral and
gives the moment divided by the ray length. For a slab subtract both
caps from the whole-cube moment. Zero coordinates factor out directly.
The two examples use H = 1/2.
