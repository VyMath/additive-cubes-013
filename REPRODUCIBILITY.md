# Reproducibility Guide

## 1. Clean-Room Lean 4 Verification (~5 min on 2 CPU cores)
```bash
git clone https://github.com/VyMath/additive-cubes-013.git
cd additive-cubes-013/lean
lake exe cache get
lake build MathProof.AdditiveCubes013
lake env lean --stdin << 'LEAN'
import MathProof.AdditiveCubes013
#check @additive_cubes_avoidable_013
#check @additive_cubes_avoidable_023
#print axioms additive_cubes_avoidable_013
#print axioms additive_cubes_avoidable_023
LEAN
```

## 2. Independent 50-Digit Interval-Arithmetic Verification (~30s)
```bash
cd ../scripts
python3 verify.py
```

## 3. Checksum Verification
```bash
cd ..
sha256sum -c SHA256SUMS
```
