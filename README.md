# Additive Cubes Are Avoidable over {0, 1, 3} and {0, 2, 3}

This repository provides a complete, self-contained, **pure-kernel Lean 4 formal proof** (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and an independent 50-digit rigorous interval-arithmetic verifier showing that **additive cubes are avoidable over $\{0, 1, 3\}$ and $\{0, 2, 3\}$**.

Combined with D. Jamet (*arXiv:2611.27519*, Nov 2026) and D. Jamet & M. Rosenfeld (*arXiv:2611.17999*, Nov 2026), this completes the avoidability classification of additive cubes for **every ternary integer alphabet not affinely equivalent to $\{0, 1, 2\}$**.

## Main Construction
Let $\varphi : \{0, 1, 3, 4\}^* \to \{0, 1, 3, 4\}^*$ be the Cassaigne–Currie–Schaeffer–Shallit morphism
$$\varphi(0) = 03,\quad \varphi(1) = 43,\quad \varphi(3) = 1,\quad \varphi(4) = 01,$$
with fixed point $w = \varphi^\omega(0)$, and define $\tau : \{0, 1, 3, 4\}^* \to \{0, 1, 3\}^*$ by
$$\tau(0) = \texttt{031303110},\quad \tau(1) = \texttt{331331330},\quad \tau(3) = \texttt{10030},\quad \tau(4) = \texttt{01101103101}.$$
Then $\tau(w) \in \{0, 1, 3\}^{\mathbb{N}}$ contains no additive cube (three consecutive blocks of equal length and equal sum). Under $t \mapsto 3 - t$, the complementary morphism avoids additive cubes over $\{0, 2, 3\}$.

## Independent Verification
### 1. Lean 4 Pure-Kernel Proof (Lean `v4.37.1` + Mathlib `v4.37.1`)
```bash
cd lean
lake exe cache get
lake build MathProof.AdditiveCubes013
```
Top-level verified theorems (`lean/MathProof/AdditiveCubes013.lean`, 2,850 lines):
- `additive_cubes_avoidable_013`
- `additive_cubes_avoidable_023`

Check axioms:
```bash
lake env lean --stdin <<< "import MathProof.AdditiveCubes013
#print axioms additive_cubes_avoidable_013
#print axioms additive_cubes_avoidable_023"
```

### 2. Independent 50-Digit Rigorous Interval-Arithmetic Verifier
```bash
python3 scripts/verify.py
```
