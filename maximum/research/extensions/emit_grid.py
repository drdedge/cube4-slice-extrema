"""Generate square-root witnesses. Lean checks the witnesses and their coverage."""

from concurrent.futures import ThreadPoolExecutor
from itertools import combinations_with_replacement
from math import isqrt
import os
from pathlib import Path
import subprocess
import sys


def witnesses(a, b):
    for c, d, e in combinations_with_replacement(range(b, 21), 3):
        yield isqrt((a*a + b*b + c*c + d*d + e*e) * 10**24)


def generate(out):
    # Group the shorter suffix lists to limit module overhead.
    names, body, size = [], [], 0
    for b in range(1, 21):
        for a in range(1, b + 1):
            roots = list(witnesses(a, b))
            body.append(f'theorem batch{a}_{b} : batch {a} {b} {roots} = true := by decide +kernel')
            size += len(roots)
            if size >= 850 or a == b == 20:
                name = f'GridPart{len(names):02}'
                names.append(name)
                (out / f'{name}.lean').write_text('\n'.join([
                    'import GridCover', 'namespace Cube4Maximum.Grid',
                    'set_option maxHeartbeats 500000000', 'set_option maxRecDepth 65536',
                    *body, 'end Cube4Maximum.Grid', '']))
                body, size = [], 0
    (out / 'GridBatches.lean').write_text(''.join(f'import {n}\n' for n in names))
    return names


def main(out):
    def check(name):
        subprocess.run(['lean', '-DwarningAsError=true', '-R', out, '-o',
                        out / f'{name}.olean', out / f'{name}.lean'], check=True)
        print('PASS', name, flush=True)

    with ThreadPoolExecutor(int(os.getenv('GRID_JOBS', '2'))) as pool:
        list(pool.map(check, generate(out)))
    check('GridBatches')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve())
