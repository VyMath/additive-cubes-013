# Independent Verification Record

## Clean-Room Lean 4 Verification (Cloned from Public `v1.0.0` Commit `7874d9adda`)
- **Toolchain:** `leanprover/lean4:v4.37.1` (Lake `5.0.0`)
- **Mathlib4 revision:** pinned in `lean/lake-manifest.json` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Isolated build:** Cloned fresh from `https://github.com/Vvynot/additive-cubes-013` and rebuilt `MathProof.AdditiveCubes013` from scratch with zero precompiled `MathProof/*.olean` files (301s, `Build completed successfully (3358 jobs)`). Full log archived in [`verification/cleanroom_lean_build.log`](verification/cleanroom_lean_build.log).
- **Forbidden-token scan:** Zero occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, or `implemented_by` in executable code (only descriptive comments).
- **Definition fidelity (`set_option pp.all true` audit):** Confirmed exact universal quantification over all `i : ℕ` and all `k > 0`, exact arbitrary-precision `Int` sums via `Finset.sum (Finset.range k)`, explicit alphabet membership `0 ∨ 1 ∨ 3` (and `0 ∨ 2 ∨ 3`), and complete proof bridges for both single-block and multi-block cases.

### `#print axioms` Output
- `additive_cubes_avoidable_013`: `[propext, Classical.choice, Quot.sound]`
- `additive_cubes_avoidable_023`: `[propext, Classical.choice, Quot.sound]`

## Independent Interval-Arithmetic Cross-Check
- Executed `scripts/verify.py` (log in [`verification/verify_py.log`](verification/verify_py.log)): 50-digit `mpmath.iv` certification + 6 positive/negative controls + 100,000-letter empirical scan (`ALL RIGOROUS CHECKS PASSED 100%!`).
