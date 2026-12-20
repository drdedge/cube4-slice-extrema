#!/usr/bin/env bash
set -euo pipefail

PAPER_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$PAPER_DIR/.." && pwd)"
cd "$ROOT_DIR"

echo "=== [1/5] Exact formula & counterexample verification (python3 -IBS) ==="
python3 -IBS "$ROOT_DIR/verify_formulas.py"

echo "=== [2/5] Python negative controls (expected assertion and rc=1) ==="
check_control() {
  local ctl=$1 expected=$2 output rc=0
  output="$(python3 -IBS "$ROOT_DIR/verify_formulas.py" --control="$ctl" 2>&1)" || rc=$?
  if [[ $rc != 1 ]] || ! grep -Fq "AssertionError: $expected" <<< "$output"; then
    echo "FAIL: unexpected result for --control=$ctl (rc=$rc)"
    echo "$output"
    exit 1
  fi
  echo "[CTL-PASS] verify_formulas.py --control=$ctl -> rc=$rc"
}
check_control bad-g-label "Control bad-g-label rejected:"
check_control flipped-wall "Control flipped-wall rejected:"
check_control tightened-opt "Strict comparison failed: gap_e1234 = -1/10000"
check_control gap-zero "Strict comparison failed: gap_e1234 = 0"
check_control dropped-wall "Chamber mismatch at"

echo "=== [3/5] Lean 4 3-layer certificate & tamper test ==="
LEAN_BIN="$(command -v lean || true)"
if [ -z "$LEAN_BIN" ] && [ -x "$HOME/.elan/bin/lean" ]; then
  LEAN_BIN="$HOME/.elan/bin/lean"
fi
if [ -n "$LEAN_BIN" ]; then
  version="$("$LEAN_BIN" --version)"
  if [[ $version != "Lean (version 4.36.0,"* ]]; then
    echo "FAIL: expected Lean 4.36.0, found $version" >&2
    exit 1
  fi
  BUILD_DIR="$(mktemp -d /tmp/cube4-lean.XXXXXXXX)"
  trap 'rm -rf -- "$BUILD_DIR"' EXIT
  export LEAN_PATH="$BUILD_DIR"
  for module in Spec Cert Bridge Cube4Cert; do
    "$LEAN_BIN" -DwarningAsError=true -o "$BUILD_DIR/$module.olean" "$ROOT_DIR/lean/$module.lean"
  done
  cat > "$BUILD_DIR/CheckAxioms.lean" <<'EOF'
import Spec
import Cert
import Bridge
import Cube4Cert
#print axioms Cube4.Bridge.conj3_disproved
#print axioms Cube4.Bridge.conj3_witness_cert
#print axioms Cube4.Bridge.conj3_exact_gap
#print axioms Cube4.Bridge.witness_ih_eq_closed_form
#print axioms Cube4.Cert.cert_tie_point_algebraic
#print axioms Cube4Cert.conjecture3_disproved
EOF
  AXIOM_OUT="$("$LEAN_BIN" -DwarningAsError=true "$BUILD_DIR/CheckAxioms.lean")"
  echo "$AXIOM_OUT"
  if [[ $(grep -c "does not depend on any axioms" <<< "$AXIOM_OUT") != 6 ]] || grep -qv "does not depend on any axioms" <<< "$AXIOM_OUT"; then
    echo "FAIL: unexpected axiom dependency in Lean certificate"
    exit 1
  fi
  trc=0
  tamper="$("$LEAN_BIN" "$ROOT_DIR/lean/TamperTest.lean" 2>&1)" || trc=$?
  if [[ $trc != 1 || $(grep -c 'error:' <<< "$tamper") != 4 ||
        $(grep -Fc 'error: Tactic `decide` proved that the proposition' <<< "$tamper") != 4 ]]; then
    echo "FAIL: expected four rejected propositions in TamperTest.lean (rc=1)"
    echo "$tamper"
    exit 1
  fi
  echo "[PASS] Lean 4 Spec/Cert/Bridge/Cube4Cert clean (0 axioms), TamperTest rc=$trc"
else
  echo "FAIL: Lean 4.36.0 is required" >&2
  exit 1
fi

echo "=== [4/5] Hygiene & forbidden-token audit ==="
python3 - "$ROOT_DIR/lean/Spec.lean" "$ROOT_DIR/lean/Cert.lean" "$ROOT_DIR/lean/Bridge.lean" "$ROOT_DIR/lean/Cube4Cert.lean" <<'PY'
import re, sys
bad = re.compile(r'\b(sorry|admit|axiom|unsafe|implemented_by|extern|partial|native_decide)\b')
for path in sys.argv[1:]:
    txt = open(path, encoding="utf-8").read()
    # Strip block comments /- ... -/ and line comments -- ...
    txt = re.sub(r'/-.*?-/', '', txt, flags=re.S)
    txt = re.sub(r'--[^\n]*', '', txt)
    m = bad.search(txt)
    if m:
        print(f"FAIL: forbidden Lean token {m.group(0)!r} in {path}")
        sys.exit(1)
PY
if grep -rniE '[c]laude|[a]nthropic|[g]emini|[o]penai|[c]hat[g]pt|[g]pt-4|[g]pt-5|[c]odex|[c]opilot|[a]ntigravity|@[a-z0-9.-]+\.(com|org|edu|net|io)|[a]gy/|[c]laude/|[c]odex/' \
  "$PAPER_DIR"/*.tex "$PAPER_DIR/ZENODO_METADATA.json" "$PAPER_DIR/Makefile"; then
  echo "FAIL: forbidden assistant/email/branch token detected in paper/"
  exit 1
fi
# Ensure no build artifacts are committed inside cube4/
if find "$ROOT_DIR" -maxdepth 4 \( -name '*.pdf' -o -name '*.aux' -o -name '*.log' -o -name '*.olean' -o -name '.lake' -o -name 'target' -o -name '__pycache__' -o -name '*.pyc' \) \
  ! -name 'bnb_results.log' ! -name 'controls.log' | grep -q .; then
  echo "FAIL: unexpected build artifact inside $ROOT_DIR"
  find "$ROOT_DIR" -maxdepth 4 \( -name '*.pdf' -o -name '*.aux' -o -name '*.log' -o -name '*.olean' -o -name '.lake' -o -name 'target' -o -name '__pycache__' -o -name '*.pyc' \) \
    ! -name 'bnb_results.log' ! -name 'controls.log'
  exit 1
fi
echo "[PASS] Hygiene & artifact checks clean"

python3 -IBS "$PAPER_DIR/validate_metadata.py"

echo "=== [5/5] SHA256SUMS integrity check ==="
(cd "$ROOT_DIR" && sha256sum -c SHA256SUMS)

echo "=== ALL PAPER CHECKS PASSED ==="
