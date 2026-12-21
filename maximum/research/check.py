"""Check variable-offset results using the output directory from check_analysis.py."""
import argparse
from pathlib import Path
import os
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('analysis', type=Path, help='directory printed by check_analysis.py')
parser.add_argument('mathlib', type=Path, help='Mathlib v4.36.0 checkout with compiled dependencies')
parser.add_argument('--paper-only', action='store_true',
                    help='legacy v2.0 core only, omits the full phase classification')
args = parser.parse_args()
for key in ('BARRIER_JOBS', 'STRICT_JOBS', 'LOW_JOBS', 'GRID_JOBS'):
    value = os.environ.get(key, '2')
    if not value.isdecimal() or int(value) < 1:
        parser.error(f'{key} must be a positive integer')
analysis, mathlib = args.analysis.resolve(), args.mathlib.resolve()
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
    'PeakCheck': ['Subdivision.peakTested'],
    'BridgeBound': ['bridge_gap','bridge_closed'],
    'BridgeFinal': ['Early.bridge','Early.first_transition'],
    'EarlyCompare': ['Early.crossing','Early.candidates','Early.maximum','Early.phase'],
    'PeakEnd': ['hausdorff_peak_max'],
    'Late': ['late_max'],
    'FloorMin': ['floor_slab_min', 'floor_slab_attained'],
    'MidMinFinal': ['hausdorff_mid_min','hausdorff_mid_min_extended'],
    'CrestFinal': ['crest_max'],
    'OuterMaximum': ['peak_equal_iff','hausdorff_outer_max'],
    'HandoffBound': ['handoff_bound'],
    'HandoffCross': ['handoff_pair','handoff_cross'],
    'HandoffFinal': ['handoff_max','handoff_phase'],
    'RangeFinal': ['range_max','range_phase'],
    'SlabCross': ['SlabPeak.early_cross','SlabPeak.late_cross'],
    'EnvelopeCheck': ['Subdivision.envTested'],
    'EnvelopeEstimates': ['SlabPeak.estimate','SlabPeak.pair_chamber'],
    'SlabEnvelope': ['slab_envelope'],
    'SlabWinners': ['SlabPeak.early_max','SlabPeak.late_max'],
    'SlabMaximum': ['SlabPeak.maximum'],
    'DiagSlabFinal': ['diagonal_slab_max','diagonal_slab_attained'],
    'FloorFinal': ['mid_floor_min','mid_floor_attained'],
    'RestCross': ['RestMin.pair_cross','RestMin.triple_cross'],
    'RestPhase': ['RestMin.phase'],
    'SwitchCross': ['Switch.pair_cross','Switch.triple_cross'],
    'SwitchCandidates': ['Switch.triple_value','Switch.triple_attained'],
    'SwitchBound': ['Switch.corrected'],
    'SwitchLower': ['Switch.lower'],
    'SwitchPair': ['Switch.pair_lower','Switch.pair_value','Switch.diag_value'],
    'SwitchFinal': ['Switch.phase'],
    'SlabMinimum': ['Switch.slab_minimum'],
    'RestFinal': ['RestMin.minimum'],
    'HighSlab': ['high_slab_max'],
    'TailIntegral': ['tail_integral'],
    'Residual': ['residual_strict','residual_bound'],
    'NearAxis': ['near_axis_max'],
    'FirstSlab': ['first_slab_min', 'first_slab_attained'],
    'MinLink': ['min_strict'],
    'MinFinal': ['slab_min_from_endpoint'],
    'Angular': ['angular_signed'],
    'PairSection': ['PairSection.low', 'PairSection.high', 'PairSection.beyond',
                    'PairSection.low_attained', 'PairSection.high_attained'],
    'Deep': ['deep_max'],
    'DeepSlab': ['deep_slab_min', 'deep_slab_attained'],
    'SectionCritical': ['chamber_levels', 'triple_exclusion'],
    'SlabCritical': ['merge_tail', 'slab_cost', 'pair_stationary'],
    'TripleSection': ['TripleSection.three_caps', 'TripleSection.graph_three',
                      'TripleSection.transverse', 'TripleSection.longitudinal'],
    'TripleSlab': ['TripleSlab.pair', 'TripleSlab.flat_value', 'TripleSlab.bracket'],
    'SlabFormula': ['slab_total'],
    'LowMax': ['hausdorff_low_max'],
    'SmallSlab': ['small_slab_max', 'small_slab_attained', 'wider_slab_max', 'wider_slab_attained'],
    'FullSupport': ['full_support'],
    'Support': ['section_zero_iff'],
    'Moments': ['Moments.gaps'],
    'Phase4': ['slab_max_high', 'section_min_high', 'end_four', 'slab_full'],
    'DimMin': ['section_plateau', 'plateau_minimum', 'slab_plateau_dim'],
    'Structure': ['distinct_extremiser', 'reciprocal_two_levels', 'reciprocal_constant'],
    'Transitions': ['Transitions.balance', 'Transitions.crossings'],
    'CoverAudit': ['complete', 'Triangle.optimum'],
    'Coarea': ['slab_coarea'],
    'SlabVolume': ['volume_slab4', 'volume_slab_zero', 'slab4_min'],
    'SlabNear': ['slab_plateau', 'slab_pair_bound'],
    'Pair': ['Pair.envelope', 'Pair.minimum_attained', 'Pair.maximum_attained'],
    'Section5': ['hausdorff5'],
    'Extrema5': ['volume_slab5', 'hausdorff5_min', 'slab5_min'],
    'GridResult': ['Grid.grid_comparison'],
    'MinOrbit': ['minimum_iff', 'hausdorff_minimum_iff'],
    'MaxOrbit': ['upper_iff', 'hausdorff_upper_iff'],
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
            ns = 'CoverAudit' if name == 'CoverAudit' else 'Cube4Maximum'
            expected = f"'{ns}.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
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
check('equality','MinClass MinOrbit EndTail Inside')
check('equality/strict','StrictCheck')
subprocess.run([sys.executable,'-IBS',str(here/'equality/strict/emit_strict.py'),str(out)],
               cwd=here.parent,env=env,check=True)
check('equality','Positive MaxZero MaxOrbit')
# The four-cube results are independent of the five-dimensional supplement.
check('extensions', 'Rotate Coarea SlabMin SlabVolume SlabInt SlabNear Pair')
# Mutate copies of three accepted tests. Require a false proposition, not
# a parser error, timeout or missing import.
def reject(module, test):
    run = subprocess.run(['lean','-DwarningAsError=true','--stdin'],input=test.encode(),
                         env=env,cwd=here.parent,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if run.returncode != 1 or run.stdout.count(b'error:') != 1 or b'is false' not in run.stdout:
        sys.stdout.buffer.write(run.stdout)
        raise SystemExit('Unexpected control result for ' + module)
    print('PASS rejected mutation of',module)

for module, old, new in [
    ('StrictBatch00', None, ' [] []'),
    ('MinBatch00', '] 0 (row (row', '] (-1) (row (row'),
    ('BarrierBatch00', '),73423944189180)', '),-73423944189180)'),
]:
    header, facts = (out/(module+'.lean')).read_text().split('theorem ',1)
    original = facts.splitlines()[0]
    if old is None:
        # Remove both quadratic multipliers from the first endpoint test.
        old = original[original.index(' [(('):original.index(' = true')]
    if original.count(old) != 1:
        raise SystemExit('Control no longer matches ' + module)
    test = header+'theorem '+original.replace(old,new)+'\nend Cube4Maximum.Subdivision\n'
    reject(module, test)

if args.paper_only:
    print('PASS', out)
    raise SystemExit

check('extensions', 'GraphBox Interpolate Five FiveBound FiveLoss FiveAvg')
check('extensions', 'Gram5 Fubini5 Section5 Sort5 Extrema5')
check('extensions', 'FiveFormula FiveSlab Grid GridCover GridReal')
subprocess.run([sys.executable, '-IBS', str(here/'extensions/emit_grid.py'), str(out)],
               cwd=here.parent, env=env, check=True)
check('extensions', 'GridResult')

check('programme', 'Phase4 Support DimMin Structure Transitions FullSupport CoverAudit Moments')

check('phases', 'Angular PairSection Deep DeepSlab SectionCritical SlabCritical')
check('phases', 'TripleSection TripleSlab SlabFormula SlabRaw SlabWalls LowCheck SlabCheck WiderCheck')
check('phases', 'LateProduct Tiny Late Floor FloorRaw FloorMin')
subprocess.run([sys.executable, '-IBS', str(here/'phases/emit_low.py'), str(out)],
               cwd=here.parent, env=env, check=True)
check('phases', 'LowPositive LowBound LowMax SmallPositive WiderPositive SmallSlab')

check('phases', 'SlabMinCheck MinNear MinFinal')
subprocess.run([sys.executable, '-IBS', str(here/'phases/emit_min.py'), str(out)],
               cwd=here.parent, env=env, check=True)
check('phases', 'MinLink FirstSlab TailIntegral Residual NearAxis')

def partition(checker, generator, results, *args):
    check('phases', checker)
    subprocess.run([sys.executable, '-IBS', str(here/'phases'/generator), str(out), *args],
                   cwd=here.parent, env=env, check=True)
    check('phases', results)

partition('MidMinCheck', 'mid_min.py', 'MidMinPositive MidMinFinal')
partition('HighCheck', 'emit_high.py', 'HighLink HighSlab')

partition('PeakCheck', 'emit_peak.py', 'PeakEnd')
partition('EarlyCheck', 'early.py', 'EarlyPositive EarlyBound EarlyCompare')
partition('BridgeCheck', 'emit_peak.py', 'BridgeBound BridgePositive BridgeFinal', '--bridge')

partition('CrestCheck', 'emit_crest.py', 'CrestCompare CrestBound CrestFinal')
partition('RangeCheck', 'emit_crest.py', 'LateTriple RangeBound RangeFinal', '--range')
partition('HandoffCheck', 'emit_crest.py', 'HandoffBound HandoffCross HandoffFinal OuterMaximum', '--handoff')
partition('DiagSlabCheck', 'emit_diag_slab.py', 'SlabChord DiagChord DiagSlabPositive')
partition('', 'emit_diag_slab.py', 'DiagTailPositive DiagSlabFinal', '--tail')
partition('EnvelopeCheck SlabCross EnvelopeEstimates', 'emit_diag_slab.py',
          'SlabEnvelope SlabWinners SlabMaximum', '--envelope')
partition('FloorBase FloorBound FloorCheck', 'emit_floor.py', 'FloorLimit FloorFinal')
partition('RestCheck', 'emit_rest.py', 'RestBound RestPositive RestFinal RestCross RestPhase')

partition('SwitchCheck', 'emit_floor.py',
          'SwitchCross SwitchCandidates SwitchBound SwitchLimit SwitchLower SwitchPair '
          'SwitchFinal SlabMinimum', '--switch')

# Corrupt one leaf in each additional partition.
for module, old, new in [
    ('EnvEarlyBatch00', '] 0 0 10000000000 []', '] 0 0 0 []'),
    ('EnvMidBatch00', '] 1 0 1 [] []', '] 1 0 0 [] []'),
    ('EnvLateBatch00', '] 2 0 1 [] []', '] 2 0 0 [] []'),
    ('DiagSlabBatch00', '(row 141 141 0 0 0)', '(row 142 142 0 0 0)'),
    ('DiagTailBatch00', '(row 180 87 0 0 0)', '(row 181 87 0 0 0)'),
    *((name+'Batch00', ' 0 [((0,0,0,0,0),1)] []', ' 0 [] []')
      for name in ('Crest','Range','HandoffLow','HandoffHigh','Floor','Rest','SwitchPair','SwitchMixed')),
    ('BridgeBatch00', '] 0 16 = true', '] 0 15 = true'),
    ('PeakBatch00', '] 1 [] [] = true', '] 0 [] [] = true'),
    ('EarlyBatch00', '] 0 = true', '] 1 = true'),
    ('HighBatch00', '] 1 [] [] [] = true', '] 0 [] [] [] = true'),
    ('WiderBatch00', '] false = true', '] true = true'),
    ('MidMinBatch00', ' 0 [] [((0,0,0,0,0),1)]', ' 0 [] []'),
    ('SlabMinBatch00', ' 0 [] [((0,0,0,0,0),1)]', ' 0 [] []'),
    ('LowBatch00', '] false = true', '] true = true'),
    ('SlabBatch00', 'row 7 0 0 0 1', 'row 8 0 0 0 1'),
]:
    header, facts = (out/(module+'.lean')).read_text().split('theorem ',1)
    first = facts.splitlines()[0]
    if first.count(old) != 1:
        raise SystemExit('Control no longer matches ' + module)
    reject(module, header+'theorem '+first.replace(old,new)+'\nend Cube4Maximum.Subdivision\n')

# Move the square-root witness up one unit at scale 10^12.
reject('GridCover', """import GridCover
open Cube4Maximum.Grid
example : batch 20 20 [44721359549996] = true := by decide +kernel
""")
print('PASS',out)
