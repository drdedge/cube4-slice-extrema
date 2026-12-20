"""Check the line order of the published four-dimensional moment lists.

Use Python 3.10+ and SymPy (tested with 1.14.0). Use an offline checkout of
https://github.com/RainCamel/slab_of_the_poly_norms at commit
1b86554c6ba6a3e30e3124aeb7e0006065f01fbd. Run

    python -B c4moment_audit.py PATH_TO_CHECKOUT

Each permutation maps slab line i to slice line j (both one-based).
This checks formal derivative identities, not the domains or the integrals.
No files are downloaded or modified. No Sage code is executed.
"""
import argparse
import ast
import operator
from pathlib import Path
import sys

import sympy as sp

SYMBOLS = dict(zip(("a1", "a2", "a3", "a4", "t"), sp.symbols("a1:5 t")))
OPS = {ast.Add: operator.add, ast.Sub: operator.sub,
       ast.Mult: operator.mul, ast.Div: operator.truediv}
EXPECTED = {
    0: (1, 2, 4, 6, 5, 9, 8, 7, 10, 3, 13, 11, 12, 14),
    2: (1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11, 12, 13, 14),
    4: (1, 2, 3, 4, 5, 8, 7, 6, 9, 11, 10, 12, 14, 13),
}


def expression(node):
    """Accept only the arithmetic in the Sage text files."""
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return sp.Integer(node.value)
    if isinstance(node, ast.Name) and node.id in SYMBOLS:
        return SYMBOLS[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -expression(node.operand)
    if isinstance(node, ast.BinOp):
        if type(node.op) in OPS:
            return OPS[type(node.op)](expression(node.left), expression(node.right))
        if (isinstance(node.op, ast.Pow) and isinstance(node.right, ast.Constant)
                and type(node.right.value) is int and 0 <= node.right.value <= 16):
            return expression(node.left) ** node.right.value
    raise ValueError("Unexpected formula syntax")


def rows(root, kind, m):
    path = root / "formulas" / f"moments_{kind}4d" / f"moment_{m}.txt"
    lines = path.read_text(encoding="utf8").splitlines()
    if len(lines) != 14 or not all(line.strip() for line in lines):
        raise ValueError(f"Expected 14 formula lines in {path}")
    return [expression(ast.parse(line.strip().replace("^", "**"), mode="eval").body)
            for line in lines]


def main(root):
    # Some input lines have several hundred consecutive additions.
    sys.setrecursionlimit(max(10000, sys.getrecursionlimit()))
    for m, expected in EXPECTED.items():
        slices = [sp.expand(f) for f in rows(root, "slice", m)]
        result = []
        for i, slab in enumerate(rows(root, "slab", m), start=1):
            derivative = sp.expand(sp.diff(slab, SYMBOLS["t"]))
            matches = [j for j, f in enumerate(slices, start=1) if derivative == f]
            if len(matches) != 1:
                raise ValueError(f"Moment {m}, slab line {i}: matches {matches}")
            result.append(matches[0])
        if tuple(result) != expected:
            raise ValueError(f"Unexpected moment {m} permutation: {result}")
        print(f"Moment {m}: 14/14 unique matches", *result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    main(parser.parse_args().checkout)
