# Mathematical Results Statement

## Problem
An *additive cube* in a word $w : \mathbb{N} \to \mathbb{Z}$ is a contiguous factor of length $3k$ ($k \ge 1$) split into three consecutive blocks $u_1 u_2 u_3$ of equal length $k$ with equal integer sums:
$$\sum_{j=0}^{k-1} w(i + j) = \sum_{j=0}^{k-1} w(i + k + j) = \sum_{j=0}^{k-1} w(i + 2k + j).$$
A finite alphabet $A \subset \mathbb{Z}$ *avoids additive cubes* if there exists an infinite word $w : \mathbb{N} \to A$ containing no additive cube at any starting index $i \in \mathbb{N}$ and any block length $k \ge 1$.

## Previous State of Knowledge
- **CCSS (2014):** Cassaigne, Currie, Schaeffer, and Shallit (*J. ACM* 61, 2014) constructed an infinite word $\mathbf{w} = \varphi^\omega(0)$ avoiding additive cubes over the 4-letter alphabet $\{0, 1, 3, 4\}$.
- **Jamet & Rosenfeld (`arXiv:2611.17999`, Nov 13, 2026):** Resolved $\{0, 1, 2, 3\}$, $\{0, 1, 4\}$, and $\{0, 2, 5\}$ via non-uniform morphic images of $\mathbf{w}$ and C++ finite-automaton certification.
- **Jamet (`arXiv:2611.27519`, Nov 20, 2026):** Resolved every coprime ternary alphabet $\{0, a, b\}$ with $1 \le a < b$ and $b \ge 4$ (verified in C++ floating point + analytic step for $b \ge 10$).
- **Yuxuan Jiang (Dec 24, 2026; `doi:10.5281/zenodo.25592797`, `hexagon:2612.07100`, `LeBronzeAge/additive-cube-avoidance`):** **First** proved avoidability over $\{0, 1, 3\}$ and $\{0, 2, 3\}$ (and hence every non-AP ternary integer alphabet) using a length-32 non-uniform morphism $\tau_J$ verified by Python scaled-integer interval arithmetic (no proof-assistant formalization).
- **Remaining open ternary case:** $\{0, 1, 2\}$ (and any 3-term arithmetic progression) remains **OPEN**.

## Exact Theorems Formally Verified in Lean 4 (`lean/MathProof/AdditiveCubes013.lean`)
1. **`additive_cubes_avoidable_013`:**
   ```lean
   ∃ w : ℕ → ℤ,
     (∀ i, w i = 0 ∨ w i = 1 ∨ w i = 3) ∧
     ∀ i k : ℕ, 0 < k →
       ¬ ((∑ j ∈ Finset.range k, w (i + j)) = (∑ j ∈ Finset.range k, w (i + k + j)) ∧
          (∑ j ∈ Finset.range k, w (i + k + j)) = (∑ j ∈ Finset.range k, w (i + 2 * k + j)))
   ```
2. **`additive_cubes_avoidable_023`:** Exact same universal quantification over `i : ℕ` and `k > 0` for `{0, 2, 3}` (proved cleanly via the affine map `t ↦ 3 - t` and `Finset.sum_sub_distrib`).

## Explicit Construction (Independent Witness $\tau_W$)
On the CCSS fixed point $\mathbf{w} = \varphi^\omega(0)$ ($\varphi(0)=03, \varphi(1)=43, \varphi(3)=1, \varphi(4)=01$), define $\tau_W : \{0,1,3,4\}^* \to \{0,1,3\}^*$ by:
- $\tau_W(0) = \mathtt{031303110}$ (length $9$, sum $12$)
- $\tau_W(1) = \mathtt{331331330}$ (length $9$, sum $20$)
- $\tau_W(3) = \mathtt{10030}$ (length $5$, sum $4$)
- $\tau_W(4) = \mathtt{01101103101}$ (length $11$, sum $9$)

## Proof Mechanism (13.97× total-state (102.7× 2D-table-only) Backward-Invariant Compression for Pure-Kernel Lean 4)
Rather than formalizing the full 102,519-state 2D forward BFS automaton, `AdditiveCubes013.lean`:
1. Proves all spectral bounds on the incidence matrix $M$ ($x^4 - x^3 - 2x^2 + 2x - 1$) directly inside Lean using Mathlib's `intermediate_value_Icc` and rational approximate inverses (zero floating-point or external interval-arithmetic trust, and zero external dependence on CCSS 2014).
2. Over-approximates 1D reachability independently on $u$ and $v$ (`r1Tree`: 526 nodes / 6,092 triples, dropping $u+v \in U$), computes the 1D terminal slice (`z1Tree`: 50 nodes / 249 triples), and verifies a **998-state** 2D backward-closed invariant (`rbTree`: 456 nodes) containing all terminal states in $R_1 \times_c R_1$ and disjoint from all 9 seeds (>13.97× total-state (102.7× 2D-table-only) state-space compression).
3. Executes all finite certificate checks by pure-kernel `rfl` over GMP-accelerated `Nat` arithmetic (`NatTree`), avoiding both `native_decide` and slow `Nat.bitwise`.

## Formal Verification Scope & Computational Evidence
- **Lean 4 (`AdditiveCubes013.lean`, 2,850 lines):** Complete self-contained pure-kernel proof of `additive_cubes_avoidable_013` and `additive_cubes_avoidable_023` (clean-room rebuilt in 301s, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
- **Independent Python/C++ verification (`scripts/verify.py`, `scripts/certify.cpp`):** 50-digit `mpmath.iv` interval-arithmetic check (`|S|=1595, |F0|=243, |U|=569, |R|=102519, depth=23`, min boundary margin `5.90e-4`) plus positive/negative benchmarks and 100,000-letter empirical check.

## Limitations
- **Mathematical priority belongs to Yuxuan Jiang (Dec 24, 2026)**, not this repository.
- The general corollary for all non-arithmetic-progression ternary integer sets relies externally on Jamet (`arXiv:2611.27519`, C++ floating-point verification) and is **not** formalized in Lean here.
- $\{0, 1, 2\}$ (arithmetic-progression ternary alphabets) remains **open**.

## References
1. J. Cassaigne, J. D. Currie, L. Schaeffer, and J. Shallit, *Avoiding three consecutive blocks of the same size and same sum*, J. ACM **61** (2014), Art. 10.
2. D. Jamet and M. Rosenfeld, *Additive cubes are avoidable over $\{0,1,2,3\}$, $\{0,1,4\}$ and $\{0,2,5\}$*, arXiv:2611.17999 (2026-11-13).
3. D. Jamet, *Additive cubes are avoidable by a non-uniform morphism of length $6$ over $\{0,a,b\}$ (with $b \ge 4$ and $\gcd(a,b)=1$)*, arXiv:2611.27519 (2026-11-20).
4. Y. Jiang, *An Additive-Cube-Free Infinite Word over $\{0,1,3\}$*, Zenodo doi:10.5281/zenodo.25592797 / Hexagon 2612.07100 / GitHub `LeBronzeAge/additive-cube-avoidance` (2026-12-24).

## Date of Public Disclosure
- Initial public GitHub release (`v1.0.0`, commit `7874d9adda289532e7126a9572d3c4aea067e912`): **2026-12-29T14:43:51Z**.
- Revised archival release (`v1.1.0`, adding prior-art credit to Jiang 2026-12-24, clean-room Lean build log, standardized evidence suite, and CI): **2026-12-29 UTC**.


## Audited Compression-Ratio Accounting (`v1.2.0` Correction)
Earlier releases (`v1.0.0`–`v1.1.1`) advertised a `"100×"` compression ratio (`102,519 → 998`). A strict same-metric audit (`2026-12-30`) showed that `998` counts **only** the 2D backward-closed table `rbTree` while omitting the two 1D certificate tables (`r1Tree` and `z1Tree`) required by the Lean 4 proof, and compares different search boxes (`U_py` vs. `InU`):

| Metric / Definition | Forward / Uncompressed Baseline | Lean 4 Certificate (`AdditiveCubes013.lean`) | Exact Ratio |
|---|---:|---:|---:|
| **Total certificate states (same-metric total)** | `102,519` (2D forward BFS in tight box `U_py`) | **`7,339`** (`6,092` `r1Tree` + `249` `z1Tree` + `998` `rbTree`) | **13.97×** |
| **Total BST keys / table nodes** | `22,328` distinct `(u,v)` keys in `U_py` | **`1,032`** (`526` `r1Tree` + `50` `z1Tree` + `456` `rbTree`) | **21.6×** |
| **Lean's own decoupled 2D product `R₁ ×_c R₁` vs. total Lean cert** | `2,438,723` states in Lean's looser box `InU` | **`7,339`** total Lean certificate states | **332×** |
| **2D table alone (qualified only; NOT standalone)** | `102,519` 2D forward BFS states | `998` `rbTree` states *(requires `6,341` additional 1D states)* | **102.7×** *(2D table only)* |

All certificate soundness proofs in `AdditiveCubes013.lean` remain unchanged and 100% pure-kernel verified (`0 sorry`, `0 native_decide`, standard axioms only).
