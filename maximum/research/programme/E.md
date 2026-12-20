# E. A reusable checker for finite covers

[CoverAudit.lean](CoverAudit.lean) separates an executable binary search
from the mathematics of each cell. It has no dependency on the cube
proofs. For an objective f, domain D and proposed maximiser a, set
`good x` to the implication x ∈ D → f(x) ≤ f(a). Check a ∈ D and prove
the initial cell covers D. The same interface handles lower bounds and
equality classifications by changing the predicate.

## What is certified

A rule closes a cell, returns a witness or splits the cell. For each
possible input, its validity proof must show respectively that every
point in the cell satisfies the claim, the decoded witness violates the
claim, or the two children cover the parent. Children can overlap, so a
shared chamber wall need not be assigned to just one side. A witness
must violate the original claim, even when the search uses outer bounds.

`Problem.run_sound` proves that any returned witness refutes the claim.
Otherwise every violation in the starting cell belongs to at least one
cell on the returned list. An empty list proves the claim throughout
the starting cell by `Problem.certified`. A nonempty list describes where
work remains, without asserting that any violation exists there.

The evaluator always terminates for finite depth. The stronger theorem
`complete` guarantees a witness or an empty list if every split decreases
a natural number rank on both children and the initial depth is at least
the initial rank. For an explicit finite decomposition tree, subtree height
is such a rank provided every leaf has a valid terminal rule. A numerical
search which repeatedly subdivides around a tie may have no such rank.

## Exact example on a simplex

On x,y ≥ 0 with x+y ≤ 4, maximise xy. A cell stores integer endpoints
of an interval of possible x values. The bound xy ≤ x(4−x) increases
up to x = 2 and decreases thereafter. The rule checks the appropriate
endpoint on each side and tests the sloping edge at an integer midpoint
if it cannot close the cell. Lean proves validity over real points.

* With bound 4 and depth zero the checker returns the full interval [0,4].
* With bound 4 and depth one it closes [0,2] and [2,4].
  `Triangle.optimum` also verifies attainment at (2,2).
* With bound 3 it returns 2, which decodes to (2,2).
  `Triangle.counterexample` proves that this point violates the bound.

The tests run by kernel reduction. No real-valued comparison is executed.

## Scope

For a chamber application the cell type could hold a cone, a signed
polynomial and a local certificate. Each terminal certificate still needs
a correctness theorem for the objective. A real application must cover
lower-dimensional faces and tie loci too. This interface does not discover
candidate branches, generate polynomial multipliers or decide whether a
given subdivision strategy will terminate. The existing cube certificates
remain independently checked and have not been migrated to this interface.
