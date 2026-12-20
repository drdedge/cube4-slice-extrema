"""Check variable-offset results using the output directory from check_analysis.py."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
analysis, mathlib = [Path(p).resolve() for p in sys.argv[1:]]
build = analysis.parent
if not (analysis/'Global.olean').is_file() or not (build/'batches/Partition.olean').is_file():
    raise SystemExit('Pass the directory printed by check_analysis.py and the Mathlib checkout')
pin = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
if subprocess.check_output(['git','rev-parse','HEAD'],cwd=mathlib,text=True).strip() != pin:
    raise SystemExit('Expected Mathlib v4.36.0')
env = os.environ.copy()
env.pop('LEAN_PATH', None)
paths = subprocess.check_output(
    ['lake','env',sys.executable,'-IBS','-c','import os; print(os.environ["LEAN_PATH"])'],
    cwd=mathlib, env=env, text=True).strip()
out = Path(tempfile.mkdtemp(prefix='variable-',dir=build))
print(out,flush=True)
env['LEAN_PATH'] = os.pathsep.join(map(str,[
    out, analysis, build/'batches', build/'.lake/build/lib/lean',
    *(mathlib/p for p in paths.split(os.pathsep) if p)]))

audit = {
    'Minimum': ['minimum_first_interval'],
    'VariableMaximum': ['IntervalA.variable_maximum', 'IntervalA.upper_tie'],
    'Hausdorff': ['hausdorff_section', 'hausdorff_fixed'],
    'Extrema': ['hausdorff_maximum', 'hausdorff_minimum', 'hausdorff_branch'],
}

def check(folder, names):
    for name in names.split():
        print('Checking',name,flush=True)
        result = subprocess.run(['lean','-DwarningAsError=true','-R',str(here/folder),
            '-o',str(out/(name+'.olean')),str(here/folder/(name+'.lean'))],
            cwd=here.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        sys.stdout.buffer.write(result.stdout)
        sys.stdout.flush()
        result.check_returncode()
        if b'sorryAx' in result.stdout:
            raise SystemExit('Unexpected axiom')
        for theorem in audit.get(name, []):
            expected = f"'Cube4Maximum.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected.encode() not in result.stdout:
                raise SystemExit('Unexpected axiom report for ' + theorem)

check('.', 'Offset Geometry Formula')
check('interval', 'Joint')
check('continuity','Sliding')
check('minimum','GeneralMin Traps')
subprocess.run([sys.executable,'-IBS',str(here/'minimum/emit_min.py'),str(out)],
               cwd=here.parent,env=env,check=True)
check('minimum','Minimum')
check('interval','Concentrate IntervalA ParamRatio SymParam Tied Near Tail Trial')
check('interval','Plateau Gap GapLow Bracket Cross Envelope Phase Transition Upper Tie')
check('barrier','Poly Check')
subprocess.run([sys.executable,'-IBS',str(here/'barrier/emit_barrier.py'),str(out)],
               cwd=here.parent,env=env,check=True)
check('barrier','Exterior')
check('interval','Reduce VariableMaximum')
check('measure','Domain Gram Pack3 Fubini3 Hausdorff Extrema')
print('PASS',out)
