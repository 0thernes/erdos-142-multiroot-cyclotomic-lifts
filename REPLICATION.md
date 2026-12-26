# Clean-Room Replication Instructions

## Prerequisites
- `elan` with Lean toolchain `leanprover/lean4:v4.36.0` (automatically selected via `lean-toolchain`)
- Python 3.10+ (standard library only; zero third-party packages)
- `tectonic` (optional, for recompiling `paper/main.pdf`)

## Steps

```bash
# 1. Build entire zero-Mathlib Lean 4.36.0 library & Palomar Comparator targets
lake build MultiRootLifts Challenge Solution VerifyAxioms

# 2. Audit axioms (must show only propext, Classical.choice, Quot.sound)
lake env lean VerifyAxioms.lean

# 3. Independent fresh kernel replay
lake env leanchecker --fresh MultiRootLifts
lake env leanchecker --fresh Challenge
lake env leanchecker --fresh Solution
lake env leanchecker --fresh VerifyAxioms

# 4. Run AST-audited zero-float Python 3 oracle (all 7 suites + 12 negative controls)
python3 scripts/verify_multiroot_lifts.py

# 5. Recompile AMS-LaTeX monograph (optional)
tectonic paper/main.tex
```
