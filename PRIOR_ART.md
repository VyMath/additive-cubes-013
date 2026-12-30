# Prior-Art Audit and Originality Record

Audit date: **2026-12-29 UTC**.

## Originality Classification Table

| Claim / Artifact | Category | Closest Prior Work | Source URL & Earliest Verifiable Date | Our Actual Incremental Contribution | Remaining Priority Risk |
|---|---|---|---|---|---|
| Existence of additive-cube-free infinite word over $\{0, 1, 3\}$ and $\{0, 2, 3\}$ | **C** (Independent rediscovery — **PRIOR ART EXISTS, 5 days earlier**) | **Yuxuan Jiang** (Univ. of Manchester, ORCID `0009-0009-5481-5882`), *"An Additive-Cube-Free Infinite Word over {0,1,3}"* (length-32 morphism $\tau_J$, Python interval arithmetic; independently audited & verified sound) | https://github.com/LeBronzeAge/additive-cube-avoidance (`2026-12-24T05:01:03Z`); https://doi.org/10.5281/zenodo.25592797 (`2026-12-24T07:57:53Z`); https://hexagonmath.org/2612.07100 | Distinct morphism witness $\tau_W$ (total len 34, smaller spectral box $|U|=569$ vs $2{,}211$); **no priority claimed on existence** | N/A — prior art credited explicitly |
| Corollary: all non-AP ternary integer alphabets avoid additive cubes (via Jamet `2611.27519`) | **C** (Already stated & proved in Jiang Cor. 1.2; external to Lean) | Yuxuan Jiang Corollary 1.2 (`2026-12-24`) + D. Jamet (`arXiv:2611.27519`, `2026-11-20`) | https://arxiv.org/abs/2611.27519 (`2026-11-20`); https://doi.org/10.5281/zenodo.25592797 (`2026-12-24`) | None beyond Lean formalization of the $\{0,1,3\}$ / $\{0,2,3\}$ case; explicitly NOT formalized for $b \ge 4$ | N/A |
| **First self-contained, pure-kernel Lean 4 formal proof of additive-cube avoidance (`AdditiveCubes013.lean`)** | **D** (First machine-checked formalization) | None found (neither CCSS 2014, JR26, Jamet26, nor Jiang26 provides a proof-assistant formalization) | N/A (earliest Lean 4 formalization found: this repo `v1.0.0`, `2026-12-29T14:43:51Z`) | First complete pure-kernel Lean 4 proof (`0 sorry`, `0 native_decide`, standard axioms only, exact `ℤ` quantification over all `i : ℕ, k > 0`) | Low residual risk of unindexed private formalization |
| **13.97× total-state (102.7× 2D-table-only) 1D-forward + 2D-backward invariant compression (`102,519 → 998` states) + self-contained Mathlib IVT spectral proof** | **D / B** (Formal-verification compression technique) | Forward 2D BFS (`78,340–149,010` states) in JR26 / Jamet26 / Jiang26 | Same as above | Reusable certificate-compression architecture allowing pure-kernel `rfl` checking without `native_decide` or external interval arithmetic | Low |

## Search Coverage
Checked: arXiv API & verbatim TeX (`2611.17999v1`, `2611.27519v1`), OpenAlex (`W7254306348` + Hexagon scan), Zenodo API (`25592798`), Crossref API, zbMATH Open API, GitHub global repo/code search, `the-omega-institute/trureturing` (all 55,196 file paths), `lefttosolve.com`, Mathlib, Lean Zulip, OEIS, MathOverflow, and author homepages (Jamet, Rosenfeld, Shallit, Currie, Mol, Rampersad).
