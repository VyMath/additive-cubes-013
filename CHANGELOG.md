# Changelog

Git history and `v1.0.0` are preserved unmodified. All corrections are disclosed via new commits and versioned releases.

## [1.2.0] - 2026-12-30
- Corrected the compression-ratio statistical accounting across `README.md`, `RESULTS.md`, `CITATION.cff`, and `.zenodo.json`: replaced unqualified `"100× (102,519 → 998)"` wording with exact unified metrics (**13.97×** total certificate states `102,519 → 7,339`, **21.6×** total BST keys `22,328 → 1,032`, **332×** vs. Lean's decoupled product `2,438,723 → 7,339`, and **102.7×** on 2D `rbTree` alone only when paired with `6,341` required 1D states).
- Updated `AUTHORS.md` and metadata to transparently state AI-agent proof/formalization/auditing under human project organization and maintenance (`Haotian Wang`), with no external human mathematician peer review. No changes to `AdditiveCubes013.lean`.

## [1.1.1] - 2026-12-30
- Transferred repository from `Vvynot/additive-cubes-013` to `VyMath/additive-cubes-013` (GitHub permanently redirects the original URL; full commit and prior release history preserved unchanged).
- Added `.zenodo.json` (`upload_type: "software"`, MIT license, scope boundaries, provenance, and AI-role disclosure) and updated `CITATION.cff` / `README.md` / `REPRODUCIBILITY.md` to canonical `VyMath` URLs for permanent Zenodo DOI archival.
- Regenerated `SHA256SUMS`. No changes to Lean 4 proofs, C++ provers/verifiers, or mathematical theorems.

## [1.1.0] - 2026-12-29
### Prior-Art Attribution & Documentation Corrections
- **Formally credited Yuxuan Jiang (2026-12-24)** (`LeBronzeAge/additive-cube-avoidance`, `doi:10.5281/zenodo.25592797`, `hexagon:2612.07100`) for mathematical priority on the existence of an additive-cube-free infinite word over $\{0, 1, 3\}$ and $\{0, 2, 3\}$ and the general non-AP ternary corollary.
- **Reframed repository scope accurately:** Positioned as an independent morphism witness and the **first self-contained pure-kernel Lean 4 formal proof** via 100× backward-invariant compression (`102,519 → 998` states). Explicitly noted that the general ternary corollary relies externally on Jamet (`arXiv:2611.27519`) and is not formalized in Lean, and that $\{0, 1, 2\}$ remains open.
- Removed stale `scripts/RESULT.md` (which described an obsolete pre-formalization plan) and superseded `paper/main.tex` draft (preserved in `v1.0.0` git history).
- Added standardized archival evidence suite (`RESULTS.md`, `PRIOR_ART.md`, `VERIFICATION.md`, `REPRODUCIBILITY.md`, `AUTHORS.md`, `CHANGELOG.md`, `SHA256SUMS`), clean-room Lean build log (`verification/cleanroom_lean_build.log`), and GitHub Actions CI workflow (`.github/workflows/verify.yml`).
- Note: `lean/MathProof/AdditiveCubes013.lean` itself required **zero** changes (identical SHA-256 to `v1.0.0`).

## [1.0.0] - 2026-12-29 (Historical Initial Release)
- Commit: `7874d9adda289532e7126a9572d3c4aea067e912` (GitHub release published `2026-12-29T14:43:51Z`).
- Known erratum in v1.0.0 (corrected in v1.1.0): omitted prior-art citation to Yuxuan Jiang (2026-12-24) for the mathematical existence theorem over $\{0, 1, 3\}$.
