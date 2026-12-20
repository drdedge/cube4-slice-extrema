"""Near-degenerate slab search. Run python -B tiny.py beside search.py.

For each of 6 transitions sample the binary64 centre and shifts of both
signs at 2^-36, 2^-24 and 2^-12. Add 17 dyadic offsets from 0 to 2.
At each offset and each of 6 scales, use 11 directions with 2 to 4
active coordinates, including perturbed axes, diagonals and uneven pairs.
The extra pair follows the two-coordinate slab maximiser where it exists.
Every direction has a positive ratio no greater than 2^-10 < 0.002.

The 58 distinct offsets (the centre 1 occurs twice) give 3,828 base
tests and 228 extra tests, 4,056 points in all. All tests use exact rational bounds for the actual binary64 inputs. No
floating-point prefilter is used. The transition approximations only
select points. Each comparison uses the envelope of valid candidates
via margins_exact, including rational enclosures of radicals. A zero
interval endpoint is allowed. An interval straddling zero is unresolved.
This finite search cannot establish the conjecture between samples.
"""
import math
import sys
from collections import Counter

sys.dont_write_bytecode = True
from search import T, margins_exact


def directions(t, e):
    yield [1, e]
    yield [1, e, e]
    yield [1, e, e/4]
    yield [1, e, e, e]
    yield [1, e, e/2, e/4]
    yield [1, 1, e]
    yield [1, 1-e, e]
    yield [1, 1, e, e]
    yield [1, 1-e, e, e/4]
    yield [1, 1, 1, e]
    yield [1, 1-e, 1-2*e, e]
    if .5 <= t*t < 1:
        h = math.sqrt(2*t*t-1)
        ratio = (1-h)/(1+h)
        yield [1, ratio, e]
        yield [1, ratio, e, e/2]


def main():
    offsets = {i/8 for i in range(17)}
    for t in T[1:-1]:
        offsets.add(t)
        offsets.update(t+s*2.**-p for s in (-1, 1) for p in (36, 24, 12))
    counts = Counter()
    for t in sorted(offsets):
        for p in (10, 12, 16, 20, 24, 30):
            for x in directions(t, 2.**-p):
                assert 0 < min(x) <= 2.**-10
                counts["points"] += 1
                for side, (lo, hi) in zip(("lower", "upper"), margins_exact(x, t)):
                    assert lo <= hi
                    if hi < 0:
                        counts["violations"] += 1
                        print("CERTIFIED", side, x, t, lo, hi, flush=True)
                    elif lo < 0:
                        counts["unresolved"] += 1
                        print("UNRESOLVED", side, x, t, flush=True)
                    else:
                        counts[side] += 1
    print(len(offsets), "offsets", counts)


if __name__ == "__main__":
    main()
