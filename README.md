# Pure-Kernel Lean 4 Formal Proof of Additive-Cube Avoidance over `{0, 1, 3}` and `{0, 2, 3}`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25777475.svg)](https://doi.org/10.5281/zenodo.25777475)

This repository contains an independent non-uniform morphism witness and **the first self-contained, pure-kernel Lean 4 formal proof** (`lean/MathProof/AdditiveCubes013.lean`, **2,850 lines**, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`) that additive cubes are avoidable over $\{0, 1, 3\}$ and $\{0, 2, 3\}$, verified via a **13.97× total-state (102.7× 2D-table-only) 1D-forward / 2D-backward automaton invariant compression** (`102,519 → 998` states) without external floating-point or interval arithmetic in the trusted computing base.

## Important Prior-Art Attribution (Added in v1.1.0)
- **Mathematical priority for existence over $\{0, 1, 3\}$ and $\{0, 2, 3\}$ (and the non-AP ternary corollary) belongs to Yuxuan Jiang (University of Manchester), published 2026-12-24** — 5 days prior to our `v1.0.0` release (`2026-12-29`):
  - GitHub: https://github.com/LeBronzeAge/additive-cube-avoidance (created `2026-12-24T05:01:03Z`)
  - Zenodo: https://doi.org/10.5281/zenodo.25592797 (`2026-12-24T07:57:53Z`)
  - Preprint: https://hexagonmath.org/2612.07100 (OpenAlex `W7254306348`)
- Jiang's proof uses a different non-uniform morphism $\tau_J$ of total length 32 verified in Python scaled-integer interval arithmetic (no Lean/Coq/Isabelle formalization).
- **Our actual contributions:** (1) an independent distinct morphism witness $\tau_W$ (total length 34, smaller spectral box $|U|=569$), (2) **the first self-contained pure-kernel Lean 4 formal proof** of additive-cube avoidance over $\{0, 1, 3\}$ and $\{0, 2, 3\}$, and (3) a reusable **13.97× total-state (102.7× 2D-table-only) 1D-forward / 2D-backward invariant compression method** enabling pure-kernel `rfl` certification in Lean 4 without `native_decide`.
- **Important scope note:** The arithmetic-progression alphabet $\{0, 1, 2\}$ remains **OPEN** and is **not** solved here. Combining $\{0, 1, 3\}$ / $\{0, 2, 3\}$ with Jamet (`arXiv:2611.27519`) resolves all non-arithmetic-progression ternary integer sets, but Jamet's $b \ge 4$ theorem is external (unformalized C++ floating-point verification) and is **not** formalized in this Lean file.

## Key Documents
- [`RESULTS.md`](RESULTS.md) — Exact Lean theorems, construction, compression method, and strict scope boundaries.
- [`PRIOR_ART.md`](PRIOR_ART.md) — Multi-channel prior-art audit (including full credit to Yuxuan Jiang, Jamet, Rosenfeld, CCSS).
- [`VERIFICATION.md`](VERIFICATION.md) — Clean-room Lean 4 verification log, `pp.all` definition audit, and `#print axioms`.
- [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) — Clean-room reproduction commands.
- [`CHANGELOG.md`](CHANGELOG.md) — Version history and v1.0.0 prior-art erratum.
- [`AUTHORS.md`](AUTHORS.md) — Authorship and AI-assistance disclosure.
- [`SHA256SUMS`](SHA256SUMS) — Cryptographic digests of all files.

## Quick Verification
```bash
cd lean && lake exe cache get && lake build MathProof.AdditiveCubes013
cd ../scripts && python3 verify.py
```
