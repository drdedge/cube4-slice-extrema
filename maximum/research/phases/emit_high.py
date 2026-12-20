"""Generate and kernel-check the high-offset slab partition."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from emit_min import run

if __name__ == "__main__":
    run(high=True)
