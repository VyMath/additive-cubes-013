# Avoidability of Additive Cubes over $\{0, 1, 3\}$

## Main Theorem

**Theorem.** *Additive cubes are avoidable over $\{0, 1, 3\}$ (and hence over $\{0, 2, 3\}$ and every ternary integer alphabet affinely equivalent to $\{0, 1, 3\}$).*

Specifically, let $\Sigma = \{0, 1, 3, 4\}$, let $\varphi : \Sigma^* \to \Sigma^*$ be the Cassaigne–Currie–Schaeffer–Shallit (2014) morphism
$$
\varphi(0) = 03, \qquad \varphi(1) = 43, \qquad \varphi(3) = 1, \qquad \varphi(4) = 01,
$$
and let $w = \varphi^\omega(0) \in \Sigma^\mathbb{N}$ be its unique infinite fixed point beginning with $0$. Define the non-uniform morphism $\tau : \Sigma^* \to \{0, 1, 3\}^*$ by:

| $c \in \Sigma$ | $\tau(c)$ | Length $|\tau(c)|$ | Sum $\sum \tau(c)$ |
| :---: | :--- | :---: | :---: |
| $0$ | `031303110` | $9$ | $12$ |
| $1$ | `331331330` | $9$ | $20$ |
| $3$ | `10030` | $5$ | $4$ |
| $4$ | `01101103101` | $11$ | $9$ |

Then the infinite word $\tau(w) \in \{0, 1, 3\}^\mathbb{N}$ contains **no additive cube** (no three consecutive non-empty factors of equal length and equal sum).

### Corollary (Complete Classification of Non-$\{0,1,2\}$ Ternary Alphabets)

Every ternary integer alphabet $\{x < y < z\} \subset \mathbb{Z}$ is affinely equivalent (via $t \mapsto (t - x)/\gcd(y - x, z - x)$) to $\{0, a, b\}$ with $0 < a < b$ and $\gcd(a, b) = 1$.
- For $b \ge 4$, Damien Jamet (Nov 2026, `arXiv:2611.27519`) proved that additive cubes are avoidable over $\{0, a, b\}$.
- For $b = 3$, the only two coprime alphabets are $\{0, 1, 3\}$ and $\{0, 2, 3\} = 3 - \{0, 1, 3\}$, which are affinely equivalent. Applying $t \mapsto 3 - t$ to $\tau$ yields the explicit complementary morphism over $\{0, 2, 3\}$:
  $$
  \bar{\tau}(0) = \texttt{302030223}, \quad \bar{\tau}(1) = \texttt{002002003}, \quad \bar{\tau}(3) = \texttt{23303}, \quad \bar{\tau}(4) = \texttt{32232230232}.
  $$
- Therefore, **additive cubes are avoidable over every ternary integer alphabet not affinely equivalent to $\{0, 1, 2\}$**, leaving $\{0, 1, 2\}$ as the sole remaining open ternary alphabet.

---

## Complete Self-Contained Proof Outline

The proof follows the spectral + finite-automaton reduction framework of Cassaigne–Currie–Schaeffer–Shallit (2014) and Jamet–Rosenfeld (`arXiv:2611.17999`, `arXiv:2611.27519`), and is completely self-contained (it does not even require invoking the theorem that $w$ itself avoids additive cubes).

### 1. Incidence Matrix and Spectral Decomposition
Index $\Sigma = (0, 1, 3, 4)$ by $(0, 1, 2, 3)$. Let $\psi : \Sigma^* \to \mathbb{Z}^4$ be the Parikh map. For every $u \in \Sigma^*$, $\psi(\varphi(u)) = M \psi(u)$, where
$$
M = \begin{pmatrix}
1 & 0 & 0 & 1 \\
0 & 0 & 1 & 1 \\
1 & 1 & 0 & 0 \\
0 & 1 & 0 & 0
\end{pmatrix}, \qquad \chi_M(x) = x^4 - x^3 - 2x^2 + 2x - 1.
$$
By the Intermediate Value Theorem and Vieta's formulas (rigorously enclosed in 50-digit interval arithmetic in `verify.py`), $M$ has four simple eigenvalues:
- $\lambda_1 \in [1.69028449461661357, 1.69028449461661358]$ ($|\lambda_1| > 1$),
- $\lambda_2 \in [-1.50506841362147219, -1.50506841362147218]$ ($|\lambda_2| > 1$),
- $\lambda_3, \overline{\lambda_3} \in \mathbb{C} \setminus \mathbb{R}$ with $|\lambda_3| \in [0.626963091852826557, 0.626963091852826558] < 1$.

Let $Q = [v_1, v_2, v_3, \overline{v_3}]$ be the eigenvector matrix with $v(\lambda) = (1,\ \lambda(\lambda-1),\ \lambda - 1 + \lambda^{-1},\ \lambda - 1)^T$, and let $\theta_1, \theta_2, \theta_3, \overline{\theta_3}$ be the rows of $Q^{-1}$. Then $\theta_k(Mz) = \lambda_k \theta_k(z)$ for all $z \in \mathbb{Z}^4$, and every $z \in \mathbb{Z}^4$ satisfies the coordinate reconstruction bound
$$
|z_j| \le |Q_{j,0}|\,|\theta_1(z)| + |Q_{j,1}|\,|\theta_2(z)| + 2 |Q_{j,2}|\,|\theta_3(z)| \qquad (j \in \{0,1,2,3\}).
$$

### 2. Prefix-Suffix Automaton and Backward Ancestry
Let $Q$ be the prefix automaton of $\varphi$ with vertex set $\Sigma$ and labeled edges $c \xrightarrow{a} d$ whenever $\varphi(c) = a \cdot d \cdot b$:
- $0 \xrightarrow{\varepsilon} 0$, $0 \xrightarrow{0} 3$;
- $1 \xrightarrow{\varepsilon} 4$, $1 \xrightarrow{4} 3$;
- $3 \xrightarrow{\varepsilon} 1$;
- $4 \xrightarrow{\varepsilon} 0$, $4 \xrightarrow{0} 1$.

Let $A = \{0, e_0, e_4\} \subset \mathbb{Z}^4$ be the set of Parikh vectors of edge labels. Since $w = \varphi(w)$ and $w_0 = 0$ has $|\varphi(0)| = 2$ while $|\varphi(c)| \ge 1$ for all $c$, every position $p \in \mathbb{N}$ in $w$ has a unique parent $\pi(p) \in \mathbb{N}$ such that $w[0..p-1] = \varphi(w[0..\pi(p)-1]) \cdot a$ with edge $w_{\pi(p)} \xrightarrow{a} w_p$ in $Q$, satisfying:
- $\psi(w[0..p-1]) = M \psi(w[0..\pi(p)-1]) + \psi(a)$,
- $\pi(0) = 0$ and $\pi(p) < p$ for every $p \ge 1$,
- $p \le p' \implies \pi(p) \le \pi(p')$.

Suppose for contradiction that $\tau(w)$ contains an additive cube with boundary positions $0 \le i_0 < i_1 < i_2 < i_3$ (so $i_0 - 2 i_1 + i_2 = 0$, $i_1 - 2 i_2 + i_3 = 0$, and the prefix sums $H$ of $\tau(w)$ satisfy $H(i_0) - 2 H(i_1) + H(i_2) = 0$ and $H(i_1) - 2 H(i_2) + H(i_3) = 0$). Write each $i_j$ uniquely as $i_j = |\tau(w[0..p_j-1])| + r_j$ with $0 \le r_j < |\tau(w_{p_j})|$. Then $0 \le p_0 \le p_1 \le p_2 \le p_3$.

- **Case 1 ($p_0 = p_3$):** The entire additive cube lies inside a single image $\tau(w_{p_0})$. This is ruled out by condition **(H0)**: none of $\tau(0), \tau(1), \tau(3), \tau(4)$ contains an additive cube.
- **Case 2 ($p_0 < p_3$):** Iterating $\pi$ simultaneously on $(p_0, p_1, p_2, p_3)$ terminates at $(0, 0, 0, 0)$. Hence there is a unique $T \ge 0$ such that $p_j^{(t)} := \pi^{T-t}(p_j)$ ($0 \le t \le T$) are not all equal at $t = 0$, yet share a common parent $q = \pi(p_j^{(0)})$. Since $|\varphi(w_q)| \le 2$, we have $w_q \in \{0, 1, 4\}$, and $(w_{p_0^{(0)}}, w_{p_1^{(0)}}, w_{p_2^{(0)}}, w_{p_3^{(0)}})$ is one of the 3 non-constant monotone splits $(x,x,x,y)$, $(x,x,y,y)$, or $(x,y,y,y)$ of $\varphi(w_q) = xy$.

Define at every step $t \in \{0, \dots, T\}$, writing $P(p) := \psi(w[0..p-1])$:
$$
u_t := P(p_0^{(t)}) - 2 P(p_1^{(t)}) + P(p_2^{(t)}), \qquad v_t := P(p_1^{(t)}) - 2 P(p_2^{(t)}) + P(p_3^{(t)}).
$$
Then:
1. At $t = 0$, $(c_0^{(0)}, c_1^{(0)}, c_2^{(0)}, c_3^{(0)}, u_0, v_0)$ is one of the **9 seed states**: for $(x, y, p_x) \in \{(0,3,e_0), (4,3,e_4), (0,1,e_0)\}$, the three states $(x,x,x,y, 0, p_x)$, $(x,x,y,y, p_x, -p_x)$, $(x,y,y,y, -p_x, 0)$.
2. For each $0 \le t < T$, with edges $c_j^{(t)} \xrightarrow{a_{j,t}} c_j^{(t+1)}$ in $Q$:
   $$
   u_{t+1} = M u_t + (a_{0,t} - 2 a_{1,t} + a_{2,t}), \qquad v_{t+1} = M v_t + (a_{1,t} - 2 a_{2,t} + a_{3,t}).
   $$
   All three increments for $u_t$, $v_t$, and $u_t + v_t$ lie in $E := (A - A) - (A - A)$.
3. At $t = T$, letting $\ell = (9, 9, 5, 11)$, $s = (12, 20, 4, 9)$, $\Gamma(z) = (\ell \cdot z, s \cdot z)$, and $h(c, r) = \sum_{m=0}^{r-1} \tau(c)[m]$, the additive cube equations yield $(c_0^{(T)}, c_1^{(T)}, c_2^{(T)}, c_3^{(T)}, u_T, v_T) \in Z_\tau$, i.e., there exist $0 \le r_j < |\tau(c_j^{(T)})|$ with:
   $$
   \Gamma(u_T) = (2 r_1 - r_0 - r_2,\ 2 h(c_1^{(T)}, r_1) - h(c_0^{(T)}, r_0) - h(c_2^{(T)}, r_2)),
   $$
   $$
   \Gamma(v_T) = (2 r_2 - r_1 - r_3,\ 2 h(c_2^{(T)}, r_2) - h(c_1^{(T)}, r_1) - h(c_3^{(T)}, r_3)).
   $$

### 3. Contracting and Expanding Spectral Bounds
- **Contracting direction ($\theta_3$, $|\lambda_3| < 1$):** Padding paths in $Q$ with $0 \xrightarrow{\varepsilon} 0$, any $P(p)$ decomposes into its last 9 steps $s(p) \in D_9$ plus $\sum_{k \ge 9} M^k a_k$. Hence for any $p, q$,
  $$
  |\theta_3(P(p) - P(q))| \le \max_{s, s' \in D_9} |\theta_3(s) - \theta_3(s')| + \frac{|\lambda_3|^9}{1 - |\lambda_3|} \max_{a, b \in A} |\theta_3(a - b)|.
  $$
  Since each of $u_t$, $v_t$, and $u_t + v_t$ is a difference of two terms $P(p) - P(q)$, every $z \in \{u_t, v_t, u_t + v_t\}$ ($0 \le t \le T$) satisfies $|\theta_3(z)| \le C_3$, where
  $$
  C_3 := 2\left(\max_{s, s' \in D_9} |\theta_3(s) - \theta_3(s')| + \frac{|\lambda_3|^9}{1 - |\lambda_3|} \max_{a, b \in A} |\theta_3(a - b)|\right),
  $$
  with rigorous upper bound $C_3^{\mathrm{up}} = 1.36415594434798$ (in the unnormalized $v_0 = 1$ basis).
- **Terminal finiteness condition (T):** Let $P_\tau = \{(r, h(c, r)) : c \in \Sigma,\ 0 \le r < |\tau(c)|\}$, $S_1 = \{2 p_1 - p_0 - p_2 : p_j \in P_\tau\}$, and $S = S_1 \cup \{p_1 + p_2 - p_0 - p_3 : p_j \in P_\tau\}$ ($|S| = 1595$). At $t = T$, each $z \in \{u_T, v_T, u_T + v_T\}$ satisfies $\Gamma(z) \in S$ and $|\theta_3(z)| \le C_3$. Since the $4 \times 4$ real matrix $\Phi = [\ell;\ s;\ \operatorname{Re}\theta_3;\ \operatorname{Im}\theta_3]$ is nonsingular ($\det \Phi \approx 39.945390$ in the $v_0 = 1$ basis, rigorously bounded away from $0$), the set
  $$
  F_0 := \{z \in \mathbb{Z}^4 : \Gamma(z) \in S \text{ and } |\theta_3(z)| \le C_3\}
  $$
  is finite, with $|F_0| = 243$.
- **Expanding directions ($\theta_1, \theta_2$, $|\lambda_1|, |\lambda_2| > 1$):** Letting $\kappa_k := \max_{\rho \in E} |\theta_k(\rho)|$ and
  $$
  C_k := \max\!\left(\max_{z \in F_0} |\theta_k(z)|,\ \frac{\kappa_k}{|\lambda_k| - 1}\right) \qquad (k = 1, 2),
  $$
  backward induction from $t = T$ to $t = 0$ via $|\lambda_k| |\theta_k(z_t)| \le |\theta_k(z_{t+1})| + \kappa_k \le C_k + (|\lambda_k| - 1) C_k = |\lambda_k| C_k$ proves that for every $t \in \{0, \dots, T\}$, all three vectors $u_t, v_t, u_t + v_t$ lie in the finite set
  $$
  U := \{z \in \mathbb{Z}^4 : |\theta_1(z)| \le C_1,\ |\theta_2(z)| \le C_2,\ |\theta_3(z)| \le C_3\}.
  $$
  For our morphism $\tau$, $C_1^{\mathrm{up}} \approx 0.899059$, $C_2^{\mathrm{up}} \approx 0.604084$, and $|U| = 569$.

### 4. Finite Reachability Certificate
Starting from the 9 seed states (all 9 of which lie in $U$), breadth-first search of all states $(c_0, c_1, c_2, c_3, u, v)$ reachable via transitions of $Q^4$ keeping $u, v, u+v \in U$ terminates at depth $23$ after visiting exactly
$$
|R| = 102{,}519 \text{ states},
$$
and **every state in $R$ is strictly disjoint from $Z_\tau$** ($R \cap Z_\tau = \emptyset$). Consequently, Case 2 is impossible, so $\tau(w)$ contains no additive cube. $\blacksquare$

---

## Independent Verification Results

Two completely independent implementations verify the certificate:

1. **50-Digit Rigorous Interval-Arithmetic Verifier (`verify.py`, Python + `mpmath.iv` with `iv.dps = 50`):**
   - Encloses $\lambda_1, \lambda_2$ by Intermediate Value Theorem sign changes; derives $\lambda_3, \overline{\lambda_3}$ via exact Vieta factorization and checks all 4 elementary symmetric polynomials and eigenvector equations $M v_j = \lambda_j v_j$ in interval arithmetic.
   - Uses conservative superset inclusion (`lower_endpoint <= upper_bound`) for both $F_0$ and $U$, ensuring no lattice point near a boundary can ever be missed.
   - Verifies all 9 distinct seed states enter $U$.
   - **Boundary separation margins:**
     - Nearest lattice point to $\partial F_0$: gap $= 5.90 \times 10^{-4}$ (vs. $10^{-45}$ interval width).
     - Nearest excluded lattice point to $\partial U$: gap $= 1.36 \times 10^{-3}$.
   - **Results across all verification targets and controls:**
     - `NEW_{0,1,3}_CERTIFIED` ($\tau$ above): **CERTIFIED (`True`)**, `|S|=1595`, `|F0|=243`, `|U|=569`, `|R|=102519`, `depth=23`.
     - `COMPLEMENT_{0,2,3}_CERTIFIED` ($\bar{\tau} = 3 - \tau$): **CERTIFIED (`True`)**, identical counts.
     - `NEGATIVE_CONTROL_ENERGY2_{0,1,3}` (`03311030 331331330 10030 100113100`): **REJECTED (`False`)** at depth 10 (matching real cubes found empirically in $\tau'(w)$ at $i = 1623, k = 306$ and $i = 5084, k = 667$).
     - `BENCHMARK_JR26_tau1_{0,1,2,3}` (Jamet–Rosenfeld `arXiv:2611.17999`): **CERTIFIED (`True`)**, `|U|=497`, `|R|=78340`, `depth=22`.
     - `BENCHMARK_Jamet26_bar_tau_1_4_{0,1,4}` (Jamet `arXiv:2611.27519`): **CERTIFIED (`True`)**, `|U|=549`, `|R|=96616`, `depth=23`.
     - `NEGATIVE_CONTROL_Jamet26_tau_1_4_FAIL` (known failing morphism from `arXiv:2611.27519`): **REJECTED (`False`)** at depth 9.
   - **Direct empirical check:** Verified directly over the first $n = 100{,}000$ letters of $\tau(w) \in \{0, 1, 3\}^*$ that **zero** additive cubes occur.
2. **Independent C++ Verifier (`certify.cpp`):**
   - Independently reproduces the exact same integer counts `|S|=1595`, `|F0|=243`, `|U|=569`, `|R|=102519`, `depth=23`, `CERTIFIED=YES`.

---

## Readiness for Lean 4 Formalization

**Status: READY FOR LEAN 4 FORMALIZATION.**

Every component of the proof translates cleanly to Lean 4 + Mathlib without any external dependencies (not even CCSS 2014):

1. **Definitions & Combinatorics (~150 LOC):**
   - Define `phi : Fin 4 -> List (Fin 4)`, `w : Nat -> Fin 4` (via iterated `phi`), the parent function `pi : Nat -> Nat` with `pi 0 = 0`, `p > 0 -> pi p < p`, monotonicity, and `parikh (w_pref p) = M * parikh (w_pref (pi p)) + label_vec`.
   - Prove the unique split lemma (from $p_0 \le p_1 \le p_2 \le p_3$, $p_0 < p_3$ to one of the 9 seeds) by strong induction on $p_3$.
2. **Spectral Bounds via Rational Enclosures (~250 LOC):**
   - Because the boundary margins are huge (`min_F0_gap = 5.90e-4`, `min_excl_gap = 1.36e-3`), rational enclosures of $\lambda_1, \lambda_2, \operatorname{Re}\lambda_3, \operatorname{Im}\lambda_3, Q, Q^{-1}, \Phi^{-1}$ with precision $10^{-6}$ (e.g., denominator $2^{24}$) suffice to prove EVERY inequality in `ℚ` / `ℝ` via Mathlib's `intermediate_value_Icc` + `norm_num` / `nlinarith` — zero need for symbolic Galois theory or radical expressions.
   - All 569 elements of $U$ and 243 elements of $F_0$ are certified by exact rational inequalities.
3. **Finite Invariant Certificate for $R$ (~100 LOC + ~400 KB certificate data):**
   - Instead of formalizing BFS termination/completeness, export the closed set $R$ of $102{,}519$ states as a sorted array / bitset and check three decidable finite properties (via `native_decide` or kernel-checked `ByteArray` lookup):
     1. All 9 seeds belong to $R$,
     2. $R$ is closed under all transitions of $Q^4$ that keep $u, v, u+v \in U$,
     3. No state of $R$ belongs to $Z_\tau$.
   - Combined with **(H0)** (decidable check on the 4 words of lengths 9, 9, 5, 11), this yields a 100% kernel-verified proof of `∀ i k, k > 0 -> ¬ IsAdditiveCube (tau_w) i k`.
