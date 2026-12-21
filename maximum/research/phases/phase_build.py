"""Compile independent leaf batches before their partition theorem."""

import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from functools import partial


def write_module(dest, footer, name, imports, body):
    lines = ["import " + module for module in imports] + body + [footer]
    (dest / (name + ".lean")).write_bytes(("\n".join(lines) + "\n").encode())


def compile_module(out, name):
    env = os.environ.copy()
    paths = env.get("LEAN_PATH", "").split(os.pathsep)
    if paths[0] != str(out):
        env["LEAN_PATH"] = os.pathsep.join([str(out), *filter(None, paths)])
    subprocess.run(
        ["lean", "-DwarningAsError=true", "-R", out, "-o",
         out / (name + ".olean"), out / (name + ".lean")],
        env=env, check=True,
    )
    print("PASS", name, flush=True)


def check_partition(out, batches, top):
    jobs = int(os.environ.get("LOW_JOBS", "2"))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(partial(compile_module, out), batches))
    compile_module(out, top)
