"""Check generated Lean statements in separate processes to bound peak memory."""
from pathlib import Path
import subprocess,sys
from concurrent.futures import ThreadPoolExecutor

here=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
subprocess.run([sys.executable,'-IBS',str(here/'emit.py'),str(out)],check=True)
def run(i):
    f=out/f'Batch{i:02}.lean'
    result=subprocess.run(['lean','-DwarningAsError=true',str(f)],capture_output=True)
    if result.returncode:
        print(result.stdout.decode(errors='replace')[:1200],result.stderr.decode(errors='replace')[:400],flush=True)
        raise RuntimeError(f)
    return f.name
with ThreadPoolExecutor(max_workers=2) as pool:
    for name in pool.map(run,range(41)):
        print('PASS',name,flush=True)
print('PASS all 406 integer coefficient tests in the Lean kernel')
