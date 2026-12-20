"""Build the geometric theorem against a completed Std kernel cover."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
build, mathlib = map(Path.resolve, map(Path, sys.argv[1:]))
pin = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
if subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=mathlib, text=True).strip() != pin:
    raise SystemExit('Expected Mathlib v4.36.0 at ' + pin)
if not (build / 'batches/Partition.olean').is_file():
    raise SystemExit('Use the build directory printed by check.ps1 -KernelCover')
env = os.environ.copy()
env.pop('LEAN_PATH', None)
paths = subprocess.check_output(
    ['lake', 'env', sys.executable, '-IBS', '-c', 'import os; print(os.environ["LEAN_PATH"])'],
    cwd=mathlib, env=env, text=True).strip()
out = Path(tempfile.mkdtemp(prefix='analysis-', dir=build))
env['LEAN_PATH'] = os.pathsep.join(map(str, [
    out, build / 'batches', build / '.lake/build/lib/lean',
    *(mathlib / p for p in paths.split(os.pathsep) if p)]))
modules = """RealBranch Derivative Monotone Peak Compact Ratio Exclusion Sorted
Width Ramp Graph ContinuousGraph Limit Chart Volume Scaling Degenerate
Order Isometry Plane Global""".split()
if set(modules) != {p.stem for p in (here / 'analysis').glob('*.lean')}:
    raise SystemExit('Update the analysis module list')
for name in modules:
    print('Checking', name, flush=True)
    result = subprocess.run(['lean', '-DwarningAsError=true', '-R', 'analysis',
                             '-o', str(out / (name + '.olean')), 'analysis/' + name + '.lean'],
                            cwd=here, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.buffer.write(result.stdout)
    sys.stdout.flush()
    result.check_returncode()
expected = b"'Cube4Maximum.global_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]"
if expected not in result.stdout:
    raise SystemExit('Unexpected final axiom report')
print('PASS global_maximum', out)
