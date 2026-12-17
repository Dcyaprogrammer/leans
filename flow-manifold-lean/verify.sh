#!/usr/bin/env bash
# Run from the root of this package after obtaining mathlib.
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != "--inside" ]]; then
  exec lake env bash verify.sh --inside
fi
# Only mathlib and its dependencies are imported from the caller's Lean path.
# All project modules are regenerated in an empty directory for each run.
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/FlowProof"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for module in Profile Features Euler Certificate Derivative Gains Trajectory Control Geometry Rollout Stability Comparison Scalar; do
  echo "Checking FlowProof/$module.lean"
  lean -j 3 -DwarningAsError=true -o "$out/FlowProof/$module.olean" "FlowProof/$module.lean"
done
echo "Checking FlowProof.lean"
lean -j 3 -DwarningAsError=true -o "$out/FlowProof.olean" FlowProof.lean
echo "Checking Audit.lean"
lean -j 3 -DwarningAsError=true Audit.lean | tee "$out/axioms.txt"
python3 - "$out/axioms.txt" <<'PY'
from pathlib import Path
import re,sys
audit=Path("Audit.lean").read_text()
names=re.findall(r'^#print axioms (\S+)',audit,re.M)
raw=Path(sys.argv[1]).read_text()
found=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw))
for name in re.findall(r"'([^']+)' does not depend on any axioms",raw):
    found[name]=""
allowed={"propext","Classical.choice","Quot.sound"}
if set(names)!=set(found) or not names:
    sys.exit("Incomplete audit: "+str(set(names)^set(found)))
for name,body in found.items():
    unexpected={s.strip() for s in body.split(",") if s.strip()}-allowed
    if unexpected:
        sys.exit(f"Unexpected dependencies in {name}: {unexpected}")
print(f"PASS. All {len(found)} public theorems checked. Only standard Lean axioms used.")
PY
