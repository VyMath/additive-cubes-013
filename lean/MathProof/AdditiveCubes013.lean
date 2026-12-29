import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Avoidability of Additive Cubes over `{0, 1, 3}` and `{0, 2, 3}`

This file gives a complete, self-contained, pure-kernel formal proof (zero `sorry`,
zero `native_decide`, standard axioms only) that additive cubes are avoidable over
`{0, 1, 3}` and over the affinely equivalent alphabet `{0, 2, 3}`.

## Proof Architecture
1. **Combinatorics of `φ`, `w = φ^ω(0)`, `τ`, and `τ(w)`**:
   We construct the Cassaigne–Currie–Schaeffer–Shallit (2014) fixed point `w` over `Fin 4`
   (`0 ↦ 03, 1 ↦ 43, 3 ↦ 1, 4 ↦ 01`) and its non-uniform morphic image `τ(w)` over `{0, 1, 3}`:
   - `τ(0) = 031303110` (length 9, sum 12)
   - `τ(1) = 331331330` (length 9, sum 20)
   - `τ(3) = 10030` (length 5, sum 4)
   - `τ(4) = 01101103101` (length 11, sum 9)
   Any additive cube in `τ(w)` either lies inside a single image `τ(c)` (ruled out by `H0`)
   or descends via the parent map `π` to one of 9 seed states with a valid path in `Q⁴`.
2. **Elementary Real-Analysis Spectral Bounds**:
   Using `intermediate_value_Icc` on `x⁴ - x³ - 2x² + 2x - 1`, we obtain the real eigenvalues
   `lam1 ≈ 1.6902845`, `lam2 ≈ -1.5050684`, and the complex-conjugate pair `α ± iβ` with
   `α² + β² ≤ (627/1000)² < 1`, together with explicit polynomial left eigenvectors
   `θ₁, θ₂, θ₃r, θ₃i`. A 0-step contracting induction bounds `|θ₃| ≤ 27/5`; rational
   approximate inverses bound `|θ₁| ≤ 19/5` and `|θ₂| ≤ 25` at the terminal cube position;
   backward induction propagates those bounds to all ancestors and into a purely integer
   ellipsoid predicate `inU`.
3. **Pure-Kernel Compact Automaton Certificate**:
   Instead of enumerating all 102,519 forward-reachable states, we factor the certificate into:
   - a 1D forward invariant `r1Tree` (526 integer vectors `u`, 64-bit masks),
   - its terminal slice `z1Tree` (50 vectors `u`), and
   - a 2D backward invariant `rbTree` (456 pairs `(u, v)`, 256-bit masks, 998 states total).
   All closure and separation checks are verified in Lean 4's pure kernel via `rfl`
   using native GMP `Nat` arithmetic (zero `Nat.bitwise`, zero `native_decide`).
4. **Main Theorems**:
   `additive_cubes_avoidable_013` and `additive_cubes_avoidable_023`.
-/

namespace AdditiveCubes013

/-! ## Section 1: Vectors, Morphism `φ`, Fixed Point `w`, and Parent Map `π` -/

structure Vec where
  z0 : ℤ
  z1 : ℤ
  z2 : ℤ
  z3 : ℤ
  deriving DecidableEq

namespace Vec

def zero : Vec := ⟨0, 0, 0, 0⟩
def add (u v : Vec) : Vec := ⟨u.z0 + v.z0, u.z1 + v.z1, u.z2 + v.z2, u.z3 + v.z3⟩
def sub (u v : Vec) : Vec := ⟨u.z0 - v.z0, u.z1 - v.z1, u.z2 - v.z2, u.z3 - v.z3⟩
def neg (u : Vec) : Vec := ⟨-u.z0, -u.z1, -u.z2, -u.z3⟩

instance : Zero Vec := ⟨zero⟩
instance : Add Vec := ⟨add⟩
instance : Sub Vec := ⟨sub⟩
instance : Neg Vec := ⟨neg⟩

@[simp] lemma zero_z0 : (0 : Vec).z0 = 0 := rfl
@[simp] lemma zero_z1 : (0 : Vec).z1 = 0 := rfl
@[simp] lemma zero_z2 : (0 : Vec).z2 = 0 := rfl
@[simp] lemma zero_z3 : (0 : Vec).z3 = 0 := rfl
@[simp] lemma add_z0 (u v : Vec) : (u + v).z0 = u.z0 + v.z0 := rfl
@[simp] lemma add_z1 (u v : Vec) : (u + v).z1 = u.z1 + v.z1 := rfl
@[simp] lemma add_z2 (u v : Vec) : (u + v).z2 = u.z2 + v.z2 := rfl
@[simp] lemma add_z3 (u v : Vec) : (u + v).z3 = u.z3 + v.z3 := rfl
@[simp] lemma sub_z0 (u v : Vec) : (u - v).z0 = u.z0 - v.z0 := rfl
@[simp] lemma sub_z1 (u v : Vec) : (u - v).z1 = u.z1 - v.z1 := rfl
@[simp] lemma sub_z2 (u v : Vec) : (u - v).z2 = u.z2 - v.z2 := rfl
@[simp] lemma sub_z3 (u v : Vec) : (u - v).z3 = u.z3 - v.z3 := rfl
@[simp] lemma neg_z0 (u : Vec) : (-u).z0 = -u.z0 := rfl
@[simp] lemma neg_z1 (u : Vec) : (-u).z1 = -u.z1 := rfl
@[simp] lemma neg_z2 (u : Vec) : (-u).z2 = -u.z2 := rfl
@[simp] lemma neg_z3 (u : Vec) : (-u).z3 = -u.z3 := rfl

lemma ext_iff (u v : Vec) : u = v ↔ u.z0 = v.z0 ∧ u.z1 = v.z1 ∧ u.z2 = v.z2 ∧ u.z3 = v.z3 := by
  cases u; cases v; simp

def matMul (v : Vec) : Vec :=
  ⟨v.z0 + v.z3, v.z2 + v.z3, v.z0 + v.z1, v.z1⟩

lemma matMul_add (u v : Vec) : matMul (u + v) = matMul u + matMul v := by
  rw [ext_iff]; dsimp [matMul]; omega

lemma matMul_sub (u v : Vec) : matMul (u - v) = matMul u - matMul v := by
  rw [ext_iff]; dsimp [matMul]; omega

def unitVec : Fin 4 → Vec
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩

def labelVec : ℕ → Vec
  | 0 => ⟨0, 0, 0, 0⟩
  | 1 => ⟨1, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 1⟩

def stepVec (u : Vec) (l0 l1 l2 : ℕ) : Vec :=
  let mu := matMul u
  let a0 := labelVec l0
  let a1 := labelVec l1
  let a2 := labelVec l2
  ⟨mu.z0 + a0.z0 - 2 * a1.z0 + a2.z0,
   mu.z1 + a0.z1 - 2 * a1.z1 + a2.z1,
   mu.z2 + a0.z2 - 2 * a1.z2 + a2.z2,
   mu.z3 + a0.z3 - 2 * a1.z3 + a2.z3⟩

def gamma0 (v : Vec) : ℤ := 9 * v.z0 + 9 * v.z1 + 5 * v.z2 + 11 * v.z3
def gamma1 (v : Vec) : ℤ := 12 * v.z0 + 20 * v.z1 + 4 * v.z2 + 9 * v.z3

lemma gamma0_add (u v : Vec) : gamma0 (u + v) = gamma0 u + gamma0 v := by
  dsimp [gamma0]; ring

lemma gamma1_add (u v : Vec) : gamma1 (u + v) = gamma1 u + gamma1 v := by
  dsimp [gamma1]; ring

lemma gamma0_sub (u v : Vec) : gamma0 (u - v) = gamma0 u - gamma0 v := by
  dsimp [gamma0]; ring

lemma gamma1_sub (u v : Vec) : gamma1 (u - v) = gamma1 u - gamma1 v := by
  dsimp [gamma1]; ring

end Vec

open Vec

/-- The CCSS morphism `φ` on `Fin 4` (`0↦0, 1↦1, 2↦3, 3↦4`). -/
def phi : Fin 4 → List (Fin 4)
  | 0 => [0, 2]
  | 1 => [3, 2]
  | 2 => [1]
  | 3 => [0, 1]

def phiWord (u : List (Fin 4)) : List (Fin 4) := u.flatMap phi

def iterPhi : ℕ → List (Fin 4)
  | 0 => [0]
  | n + 1 => phiWord (iterPhi n)

lemma phi_length_pos (c : Fin 4) : 1 ≤ (phi c).length := by
  fin_cases c <;> decide

lemma phi_length_le_two (c : Fin 4) : (phi c).length ≤ 2 := by
  fin_cases c <;> decide

lemma phiWord_append (u v : List (Fin 4)) :
    phiWord (u ++ v) = phiWord u ++ phiWord v :=
  List.flatMap_append

lemma phiWord_length_ge (u : List (Fin 4)) : u.length ≤ (phiWord u).length := by
  induction u with
  | nil => simp [phiWord]
  | cons a t ih =>
    simp only [phiWord, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have := phi_length_pos a
    omega

lemma iterPhi_head (n : ℕ) : ∃ rest, iterPhi n = 0 :: rest := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    rcases ih with ⟨rest, hr⟩
    refine ⟨2 :: phiWord rest, ?_⟩
    simp [iterPhi, hr, phiWord, phi]

lemma iterPhi_prefix (n : ℕ) : iterPhi n <+: iterPhi (n + 1) := by
  induction n with
  | zero => exact ⟨[2], rfl⟩
  | succ n ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨phiWord r, ?_⟩
    change phiWord (iterPhi n) ++ phiWord r = phiWord (iterPhi (n + 1))
    rw [← phiWord_append, hr]

lemma iterPhi_prefix_le {m n : ℕ} (h : m ≤ n) : iterPhi m <+: iterPhi n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (iterPhi_prefix _)

lemma iterPhi_length_strict (n : ℕ) : (iterPhi n).length + 1 ≤ (iterPhi (n + 1)).length := by
  rcases iterPhi_head n with ⟨rest, hr⟩
  have hge := phiWord_length_ge rest
  change (iterPhi n).length + 1 ≤ (phiWord (iterPhi n)).length
  rw [hr]
  simp only [phiWord, List.flatMap_cons, phi, List.length_append, List.length_cons, List.length_nil] at hge ⊢
  omega

lemma iterPhi_length_ge (n : ℕ) : n + 1 ≤ (iterPhi n).length := by
  induction n with
  | zero => simp [iterPhi]
  | succ n ih =>
    have := iterPhi_length_strict n
    omega

/-- The infinite fixed point `w = φ^ω(0)`. -/
def w (p : ℕ) : Fin 4 :=
  (iterPhi p)[p]'(by have := iterPhi_length_ge p; omega)

lemma iterPhi_getElem {n p : ℕ} (hp : p < (iterPhi n).length) :
    (iterPhi n)[p]'hp = w p := by
  unfold w
  by_cases h : p ≤ n
  · have hpre := iterPhi_prefix_le h
    exact (List.IsPrefix.getElem hpre (by have := iterPhi_length_ge p; omega)).symm
  · have hle : n ≤ p := by omega
    have hpre := iterPhi_prefix_le hle
    exact List.IsPrefix.getElem hpre hp

lemma w_zero : w 0 = 0 := rfl

def wPref (p : ℕ) : List (Fin 4) := (iterPhi p).take p

lemma wPref_length (p : ℕ) : (wPref p).length = p := by
  unfold wPref
  rw [List.length_take]
  have := iterPhi_length_ge p
  omega

lemma wPref_getElem {p k : ℕ} (hk : k < p) :
    (wPref p)[k]'(by rw [wPref_length]; exact hk) = w k := by
  unfold wPref
  rw [List.getElem_take]
  exact iterPhi_getElem _

lemma wPref_succ (p : ℕ) : wPref (p + 1) = wPref p ++ [w p] := by
  apply List.ext_getElem
  · simp [wPref_length]
  · intro i hi1 hi2
    rw [wPref_getElem (by rw [wPref_length] at hi1; exact hi1)]
    by_cases h : i < p
    · rw [List.getElem_append_left (by rw [wPref_length]; exact h)]
      exact (wPref_getElem h).symm
    · have hip : i = p := by rw [wPref_length] at hi1; omega
      subst hip
      rw [List.getElem_append_right (by rw [wPref_length])]
      simp [wPref_length]

lemma wPref_eq_take_iterPhi {p n : ℕ} (h : p ≤ (iterPhi n).length) :
    wPref p = (iterPhi n).take p := by
  apply List.ext_getElem
  · simp [wPref_length, List.length_take, h]
  · intro i hi1 _
    have hip : i < p := by rw [wPref_length] at hi1; exact hi1
    rw [wPref_getElem hip, List.getElem_take]
    exact (iterPhi_getElem _).symm

def phiLen (q : ℕ) : ℕ := (phiWord (wPref q)).length

lemma phiWord_wPref_prefix (q : ℕ) : phiWord (wPref q) <+: iterPhi (q + 1) := by
  have htake : wPref q <+: iterPhi q := List.take_prefix q (iterPhi q)
  rcases htake with ⟨r, hr⟩
  refine ⟨phiWord r, ?_⟩
  change phiWord (wPref q) ++ phiWord r = phiWord (iterPhi q)
  rw [← phiWord_append, hr]

lemma wPref_phiLen (q : ℕ) : wPref (phiLen q) = phiWord (wPref q) := by
  have hpre := phiWord_wPref_prefix q
  have hlen : phiLen q ≤ (iterPhi (q + 1)).length := hpre.length_le
  rw [wPref_eq_take_iterPhi hlen]
  rcases hpre with ⟨r, hr⟩
  rw [← hr]
  simp [phiLen]

lemma phiLen_zero : phiLen 0 = 0 := rfl

lemma phiLen_succ (q : ℕ) : phiLen (q + 1) = phiLen q + (phi (w q)).length := by
  unfold phiLen
  rw [wPref_succ, phiWord_append, List.length_append]
  simp [phiWord]

lemma phiLen_one : phiLen 1 = 2 := by
  rw [phiLen_succ, phiLen_zero, w_zero]; rfl

lemma phiLen_strictMono : StrictMono phiLen := by
  refine strictMono_nat_of_lt_succ fun q => ?_
  rw [phiLen_succ]
  have := phi_length_pos (w q)
  omega

lemma phiLen_ge_succ {q : ℕ} (hq : 1 ≤ q) : q + 1 ≤ phiLen q := by
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; rw [phiLen_one]
    · have := ih (by omega)
      rw [phiLen_succ]
      have := phi_length_pos (w k)
      omega

lemma exists_phiLen_gt (p : ℕ) : ∃ q : ℕ, p < phiLen (q + 1) := by
  refine ⟨p, ?_⟩
  have := phiLen_ge_succ (q := p + 1) (by omega)
  omega

noncomputable def parent (p : ℕ) : ℕ := Nat.find (exists_phiLen_gt p)

lemma lt_phiLen_parent_succ (p : ℕ) : p < phiLen (parent p + 1) :=
  Nat.find_spec (exists_phiLen_gt p)

lemma phiLen_parent_le (p : ℕ) : phiLen (parent p) ≤ p := by
  cases h : parent p with
  | zero => simp [phiLen_zero]
  | succ q =>
    have hmin := Nat.find_min (exists_phiLen_gt p) (show q < parent p by omega)
    omega

lemma parent_zero : parent 0 = 0 := by
  have hle := phiLen_parent_le 0
  by_contra hne
  have := phiLen_ge_succ (q := parent 0) (by omega)
  omega

lemma parent_lt {p : ℕ} (hp : 0 < p) : parent p < p := by
  by_cases h0 : parent p = 0
  · omega
  · have h1 := phiLen_ge_succ (q := parent p) (by omega)
    have h2 := phiLen_parent_le p
    omega

lemma parent_mono {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) : parent p₁ ≤ parent p₂ := by
  by_contra hlt
  push Not at hlt
  have h1 : parent p₂ + 1 ≤ parent p₁ := by omega
  have h2 : phiLen (parent p₂ + 1) ≤ phiLen (parent p₁) := phiLen_strictMono.monotone h1
  have h3 := lt_phiLen_parent_succ p₂
  have h4 := phiLen_parent_le p₁
  omega

noncomputable def phiRem (p : ℕ) : ℕ := p - phiLen (parent p)

lemma phiRem_lt (p : ℕ) : phiRem p < (phi (w (parent p))).length := by
  unfold phiRem
  have h1 := phiLen_parent_le p
  have h2 := lt_phiLen_parent_succ p
  rw [phiLen_succ] at h2
  omega

lemma wPref_parent_split (p : ℕ) :
    wPref (phiLen (parent p + 1)) = phiWord (wPref (parent p)) ++ phi (w (parent p)) := by
  rw [wPref_phiLen, wPref_succ, phiWord_append]
  simp [phiWord]

lemma w_eq_phi_parent (p : ℕ) :
    w p = (phi (w (parent p)))[phiRem p]'(phiRem_lt p) := by
  have hlt := lt_phiLen_parent_succ p
  have h1 := wPref_getElem hlt
  have h2 := wPref_parent_split p
  have hlen : (phiWord (wPref (parent p))).length = phiLen (parent p) := rfl
  have hge := phiLen_parent_le p
  have hget : (wPref (phiLen (parent p + 1)))[p]'(by rw [wPref_length]; exact hlt) =
      (phiWord (wPref (parent p)) ++ phi (w (parent p)))[p]'(by
        rw [← h2, wPref_length]; exact hlt) := by
    congr 1
  rw [h1] at hget
  rw [hget, List.getElem_append_right (by rw [hlen]; exact hge)]
  simp [hlen, phiRem]

lemma wPref_eq_parent (p : ℕ) :
    wPref p = phiWord (wPref (parent p)) ++ (phi (w (parent p))).take (phiRem p) := by
  have hlt := lt_phiLen_parent_succ p
  have hge := phiLen_parent_le p
  have hsplit := wPref_parent_split p
  have htake : wPref p = (wPref (phiLen (parent p + 1))).take p := by
    apply List.ext_getElem
    · simp [wPref_length, List.length_take, Nat.le_of_lt hlt]
    · intro i hi1 _
      have hip : i < p := by rw [wPref_length] at hi1; exact hi1
      rw [wPref_getElem hip, List.getElem_take, wPref_getElem (lt_trans hip hlt)]
  rw [htake, hsplit, List.take_append]
  have hlen : (phiWord (wPref (parent p))).length = phiLen (parent p) := rfl
  rw [List.take_of_length_le (by rw [hlen]; exact hge), hlen]
  rfl

/-- Parikh vector of a word over `Fin 4`. -/
def parikh : List (Fin 4) → Vec
  | [] => 0
  | c :: rest => unitVec c + parikh rest

lemma parikh_append (u v : List (Fin 4)) : parikh (u ++ v) = parikh u + parikh v := by
  induction u with
  | nil => rw [List.nil_append, parikh]; rw [Vec.ext_iff]; simp
  | cons a t ih =>
    simp only [List.cons_append, parikh, ih]
    rw [Vec.ext_iff]; simp; omega

lemma parikh_phi (c : Fin 4) : parikh (phi c) = matMul (unitVec c) := by
  fin_cases c <;> rfl

lemma parikh_phiWord (u : List (Fin 4)) : parikh (phiWord u) = matMul (parikh u) := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [phiWord, List.flatMap_cons, parikh_append, parikh, parikh_phi, matMul_add] at ih ⊢
    rw [ih]

def P (p : ℕ) : Vec := parikh (wPref p)

lemma P_zero : P 0 = 0 := rfl

lemma P_succ (p : ℕ) : P (p + 1) = P p + unitVec (w p) := by
  unfold P
  rw [wPref_succ, parikh_append]
  simp only [parikh]
  rw [Vec.ext_iff]; simp

/-- Prefix automaton `Q` edge relation `c --l--> t`. -/
def QEdge (c t : Fin 4) (l : ℕ) : Prop :=
  (l = 0 ∧ ((c = 0 ∧ t = 0) ∨ (c = 1 ∧ t = 3) ∨ (c = 2 ∧ t = 1) ∨ (c = 3 ∧ t = 0))) ∨
  (l = 1 ∧ ((c = 0 ∧ t = 2) ∨ (c = 3 ∧ t = 1))) ∨
  (l = 2 ∧ (c = 1 ∧ t = 2))

lemma parent_edge (p : ℕ) :
    ∃ l : ℕ, l < 3 ∧ QEdge (w (parent p)) (w p) l ∧
      P p = matMul (P (parent p)) + labelVec l := by
  have hw := w_eq_phi_parent p
  have hpref := wPref_eq_parent p
  have hrem := phiRem_lt p
  have hP : P p = matMul (P (parent p)) + parikh ((phi (w (parent p))).take (phiRem p)) := by
    unfold P
    rw [hpref, parikh_append, parikh_phiWord]
  have hstep : ∀ (c : Fin 4) (r : ℕ) (hrc : r < (phi c).length),
      w p = (phi c)[r]'hrc →
      P p = matMul (P (parent p)) + parikh ((phi c).take r) →
      ∃ l : ℕ, l < 3 ∧ QEdge c (w p) l ∧ P p = matMul (P (parent p)) + labelVec l := by
    intro c r hrem hw hP
    fin_cases c
    · have hr2 : r = 0 ∨ r = 1 := by simp [phi] at hrem; omega
      rcases hr2 with rfl | rfl
      · refine ⟨0, by omega, Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩, ?_⟩
        · simpa [phi] using hw
        · simpa [phi, parikh, labelVec, Vec.ext_iff] using hP
      · refine ⟨1, by omega, Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩), ?_⟩
        · simpa [phi] using hw
        · simpa [phi, parikh, labelVec, unitVec, Vec.ext_iff] using hP
    · have hr2 : r = 0 ∨ r = 1 := by simp [phi] at hrem; omega
      rcases hr2 with rfl | rfl
      · refine ⟨0, by omega, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩, ?_⟩
        · simpa [phi] using hw
        · simpa [phi, parikh, labelVec, Vec.ext_iff] using hP
      · refine ⟨2, by omega, Or.inr (Or.inr ⟨rfl, rfl, ?_⟩), ?_⟩
        · simpa [phi] using hw
        · simpa [phi, parikh, labelVec, unitVec, Vec.ext_iff] using hP
    · have hr0 : r = 0 := by simp [phi] at hrem; omega
      subst hr0
      refine ⟨0, by omega, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩, ?_⟩
      · simpa [phi] using hw
      · simpa [phi, parikh, labelVec, Vec.ext_iff] using hP
    · have hr2 : r = 0 ∨ r = 1 := by simp [phi] at hrem; omega
      rcases hr2 with rfl | rfl
      · refine ⟨0, by omega, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))⟩, ?_⟩
        · simpa [phi] using hw
        · simpa [phi, parikh, labelVec, Vec.ext_iff] using hP
      · refine ⟨1, by omega, Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩), ?_⟩
        · simpa [phi] using hw
        · simpa [phi, parikh, labelVec, unitVec, Vec.ext_iff] using hP
  exact hstep (w (parent p)) (phiRem p) hrem hw hP
/-- The 9 seed states at the splitting step `t = 0`. -/
def IsSeed (c0 c1 c2 c3 : Fin 4) (u v : Vec) : Prop :=
  ∃ x y : Fin 4, ∃ px : Vec,
    ((x = 0 ∧ y = 2 ∧ px = unitVec 0) ∨
     (x = 3 ∧ y = 2 ∧ px = unitVec 3) ∨
     (x = 0 ∧ y = 1 ∧ px = unitVec 0)) ∧
    ((c0 = x ∧ c1 = x ∧ c2 = x ∧ c3 = y ∧ u = 0 ∧ v = px) ∨
     (c0 = x ∧ c1 = x ∧ c2 = y ∧ c3 = y ∧ u = px ∧ v = -px) ∨
     (c0 = x ∧ c1 = y ∧ c2 = y ∧ c3 = y ∧ u = -px ∧ v = 0))

/-- Second difference `P a - 2*P b + P c`. -/
def diff2 (a b c : ℕ) : Vec := (P a - P b) - (P b - P c)

lemma diff2_step (a b c : ℕ) :
    ∃ l0 l1 l2 : ℕ, l0 < 3 ∧ l1 < 3 ∧ l2 < 3 ∧
      QEdge (w (parent a)) (w a) l0 ∧
      QEdge (w (parent b)) (w b) l1 ∧
      QEdge (w (parent c)) (w c) l2 ∧
      diff2 a b c = stepVec (diff2 (parent a) (parent b) (parent c)) l0 l1 l2 := by
  rcases parent_edge a with ⟨l0, hl0, he0, hPa⟩
  rcases parent_edge b with ⟨l1, hl1, he1, hPb⟩
  rcases parent_edge c with ⟨l2, hl2, he2, hPc⟩
  refine ⟨l0, l1, l2, hl0, hl1, hl2, he0, he1, he2, ?_⟩
  unfold diff2 stepVec
  rw [hPa, hPb, hPc, Vec.ext_iff]
  dsimp [matMul]
  omega

/-- Strong induction on `p3` producing the ancestry sequence from one of the 9 seeds. -/
lemma exists_ancestry (p0 p1 p2 p3 : ℕ)
    (h01 : p0 ≤ p1) (h12 : p1 ≤ p2) (h23 : p2 ≤ p3) (h03 : p0 < p3) :
    ∃ (T : ℕ) (f0 f1 f2 f3 : ℕ → ℕ),
      f0 T = p0 ∧ f1 T = p1 ∧ f2 T = p2 ∧ f3 T = p3 ∧
      (∀ t < T, f0 t = parent (f0 (t + 1)) ∧ f1 t = parent (f1 (t + 1)) ∧
                f2 t = parent (f2 (t + 1)) ∧ f3 t = parent (f3 (t + 1))) ∧
      IsSeed (w (f0 0)) (w (f1 0)) (w (f2 0)) (w (f3 0))
             (diff2 (f0 0) (f1 0) (f2 0)) (diff2 (f1 0) (f2 0) (f3 0)) := by
  induction p3 using Nat.strong_induction_on generalizing p0 p1 p2 with
  | ind p3 ih =>
    have hq01 : parent p0 ≤ parent p1 := parent_mono h01
    have hq12 : parent p1 ≤ parent p2 := parent_mono h12
    have hq23 : parent p2 ≤ parent p3 := parent_mono h23
    by_cases hsame : parent p0 = parent p3
    · have hq1 : parent p1 = parent p0 := by omega
      have hq2 : parent p2 = parent p0 := by omega
      have hq3 : parent p3 = parent p0 := hsame.symm
      set q := parent p0
      have hr0_lt : phiRem p0 < (phi (w q)).length := by simpa [q] using phiRem_lt p0
      have hr1_lt : phiRem p1 < (phi (w q)).length := by simpa [hq1, q] using phiRem_lt p1
      have hr2_lt : phiRem p2 < (phi (w q)).length := by simpa [hq2, q] using phiRem_lt p2
      have hr3_lt : phiRem p3 < (phi (w q)).length := by simpa [hq3, q] using phiRem_lt p3
      have hlen2 := phi_length_le_two (w q)
      have hp0_eq : p0 = phiLen q + phiRem p0 := by
        unfold phiRem; have := phiLen_parent_le p0; dsimp [q] at *; omega
      have hp1_eq : p1 = phiLen q + phiRem p1 := by
        unfold phiRem; have := phiLen_parent_le p1; rw [hq1] at *; omega
      have hp2_eq : p2 = phiLen q + phiRem p2 := by
        unfold phiRem; have := phiLen_parent_le p2; rw [hq2] at *; omega
      have hp3_eq : p3 = phiLen q + phiRem p3 := by
        unfold phiRem; have := phiLen_parent_le p3; rw [hq3] at *; omega
      have hr0_0 : phiRem p0 = 0 := by omega
      have hr3_1 : phiRem p3 = 1 := by omega
      have hphi_len : (phi (w q)).length = 2 := by omega
      have hr12 : (phiRem p1 = 0 ∧ phiRem p2 = 0) ∨ (phiRem p1 = 0 ∧ phiRem p2 = 1) ∨
                  (phiRem p1 = 1 ∧ phiRem p2 = 1) := by omega
      have hP_of : ∀ j, parent j = q →
          P j = matMul (P q) + parikh ((phi (w q)).take (phiRem j)) := by
        intro j hj
        unfold P
        rw [wPref_eq_parent j, hj, parikh_append, parikh_phiWord]
      have hP0 := hP_of p0 rfl
      have hP1 := hP_of p1 hq1
      have hP2 := hP_of p2 hq2
      have hP3 := hP_of p3 hq3
      have hw0 := w_eq_phi_parent p0
      have hw1 := w_eq_phi_parent p1
      have hw2 := w_eq_phi_parent p2
      have hw3 := w_eq_phi_parent p3
      refine ⟨0, fun _ => p0, fun _ => p1, fun _ => p2, fun _ => p3,
              rfl, rfl, rfl, rfl, fun t ht => by omega, ?_⟩
      generalize hcq : w q = cq at hphi_len hP0 hP1 hP2 hP3
      have hwc0 : w p0 = (phi cq)[0]'(by omega) := by simpa [q, hcq, hr0_0] using hw0
      have hwc3 : w p3 = (phi cq)[1]'(by omega) := by simpa [hq3, q, hcq, hr3_1] using hw3
      have hwc1 : ∀ r, phiRem p1 = r → (hr : r < (phi cq).length) → w p1 = (phi cq)[r]'hr := by
        intro r hrr _; simpa [hq1, q, hcq, hrr] using hw1
      have hwc2 : ∀ r, phiRem p2 = r → (hr : r < (phi cq).length) → w p2 = (phi cq)[r]'hr := by
        intro r hrr _; simpa [hq2, q, hcq, hrr] using hw2
      fin_cases cq
      · refine ⟨0, 2, unitVec 0, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
        rcases hr12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨by simpa [phi] using hwc0, by simpa [phi] using hwc1 0 h1 (by omega),
                  by simpa [phi] using hwc2 0 h2 (by omega), by simpa [phi] using hwc3, ?_, ?_⟩
          · unfold diff2; rw [hP0, hP1, hP2, hr0_0, h1, h2, Vec.ext_iff]; simp [phi, parikh]
          · unfold diff2; rw [hP1, hP2, hP3, h1, h2, hr3_1, Vec.ext_iff]; simp [phi, parikh, unitVec]
        · right; left
          refine ⟨by simpa [phi] using hwc0, by simpa [phi] using hwc1 0 h1 (by omega),
                  by simpa [phi] using hwc2 1 h2 (by omega), by simpa [phi] using hwc3, ?_, ?_⟩
          · unfold diff2; rw [hP0, hP1, hP2, hr0_0, h1, h2, Vec.ext_iff]; simp [phi, parikh, unitVec]
          · unfold diff2; rw [hP1, hP2, hP3, h1, h2, hr3_1, Vec.ext_iff]; simp [phi, parikh, unitVec]
        · right; right
          refine ⟨by simpa [phi] using hwc0, by simpa [phi] using hwc1 1 h1 (by omega),
                  by simpa [phi] using hwc2 1 h2 (by omega), by simpa [phi] using hwc3, ?_, ?_⟩
          · unfold diff2; rw [hP0, hP1, hP2, hr0_0, h1, h2, Vec.ext_iff]; simp [phi, parikh, unitVec]
          · unfold diff2; rw [hP1, hP2, hP3, h1, h2, hr3_1, Vec.ext_iff]; simp [phi, parikh, unitVec]
      · refine ⟨3, 2, unitVec 3, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), ?_⟩
        rcases hr12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨by simpa [phi] using hwc0, by simpa [phi] using hwc1 0 h1 (by omega),
                  by simpa [phi] using hwc2 0 h2 (by omega), by simpa [phi] using hwc3, ?_, ?_⟩
          · unfold diff2; rw [hP0, hP1, hP2, hr0_0, h1, h2, Vec.ext_iff]; simp [phi, parikh]
          · unfold diff2; rw [hP1, hP2, hP3, h1, h2, hr3_1, Vec.ext_iff]; simp [phi, parikh, unitVec]
        · right; left
          refine ⟨by simpa [phi] using hwc0, by simpa [phi] using hwc1 0 h1 (by omega),
                  by simpa [phi] using hwc2 1 h2 (by omega), by simpa [phi] using hwc3, ?_, ?_⟩
          · unfold diff2; rw [hP0, hP1, hP2, hr0_0, h1, h2, Vec.ext_iff]; simp [phi, parikh, unitVec]
          · unfold diff2; rw [hP1, hP2, hP3, h1, h2, hr3_1, Vec.ext_iff]; simp [phi, parikh, unitVec]
        · right; right
          refine ⟨by simpa [phi] using hwc0, by simpa [phi] using hwc1 1 h1 (by omega),
                  by simpa [phi] using hwc2 1 h2 (by omega), by simpa [phi] using hwc3, ?_, ?_⟩
          · unfold diff2; rw [hP0, hP1, hP2, hr0_0, h1, h2, Vec.ext_iff]; simp [phi, parikh, unitVec]
          · unfold diff2; rw [hP1, hP2, hP3, h1, h2, hr3_1, Vec.ext_iff]; simp [phi, parikh, unitVec]
      · simp [phi] at hphi_len
      · refine ⟨0, 1, unitVec 0, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), ?_⟩
        rcases hr12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨by simpa [phi] using hwc0, by simpa [phi] using hwc1 0 h1 (by omega),
                  by simpa [phi] using hwc2 0 h2 (by omega), by simpa [phi] using hwc3, ?_, ?_⟩
          · unfold diff2; rw [hP0, hP1, hP2, hr0_0, h1, h2, Vec.ext_iff]; simp [phi, parikh]
          · unfold diff2; rw [hP1, hP2, hP3, h1, h2, hr3_1, Vec.ext_iff]; simp [phi, parikh, unitVec]
        · right; left
          refine ⟨by simpa [phi] using hwc0, by simpa [phi] using hwc1 0 h1 (by omega),
                  by simpa [phi] using hwc2 1 h2 (by omega), by simpa [phi] using hwc3, ?_, ?_⟩
          · unfold diff2; rw [hP0, hP1, hP2, hr0_0, h1, h2, Vec.ext_iff]; simp [phi, parikh, unitVec]
          · unfold diff2; rw [hP1, hP2, hP3, h1, h2, hr3_1, Vec.ext_iff]; simp [phi, parikh, unitVec]
        · right; right
          refine ⟨by simpa [phi] using hwc0, by simpa [phi] using hwc1 1 h1 (by omega),
                  by simpa [phi] using hwc2 1 h2 (by omega), by simpa [phi] using hwc3, ?_, ?_⟩
          · unfold diff2; rw [hP0, hP1, hP2, hr0_0, h1, h2, Vec.ext_iff]; simp [phi, parikh, unitVec]
          · unfold diff2; rw [hP1, hP2, hP3, h1, h2, hr3_1, Vec.ext_iff]; simp [phi, parikh, unitVec]
    · have hq03 : parent p0 < parent p3 := by omega
      have hlt : parent p3 < p3 := parent_lt (by omega)
      rcases ih (parent p3) hlt (parent p0) (parent p1) (parent p2) hq01 hq12 hq23 hq03 with
        ⟨T', g0, g1, g2, g3, hg0, hg1, hg2, hg3, hstep, hseed⟩
      refine ⟨T' + 1,
        fun t => if t ≤ T' then g0 t else p0,
        fun t => if t ≤ T' then g1 t else p1,
        fun t => if t ≤ T' then g2 t else p2,
        fun t => if t ≤ T' then g3 t else p3,
        by simp, by simp, by simp, by simp, ?_, ?_⟩
      · intro t ht
        by_cases hlt' : t < T'
        · have h1 : t ≤ T' := by omega
          have h2 : t + 1 ≤ T' := by omega
          simp only [h1, h2, ↓reduceIte]
          exact hstep t hlt'
        · have heq : t = T' := by omega
          rw [heq]
          simp only [le_refl, ↓reduceIte, show ¬ (T' + 1 ≤ T') by omega]
          exact ⟨hg0, hg1, hg2, hg3⟩
      · simpa using hseed

/-! ## Section 2: Morphism `τ`, Word `τ(w)`, and Prefix Sums -/

def tau : Fin 4 → List ℤ
  | 0 => [0, 3, 1, 3, 0, 3, 1, 1, 0]
  | 1 => [3, 3, 1, 3, 3, 1, 3, 3, 0]
  | 2 => [1, 0, 0, 3, 0]
  | 3 => [0, 1, 1, 0, 1, 1, 0, 3, 1, 0, 1]

@[inline] def tauLenC : ℕ → ℕ
  | 0 => 9 | 1 => 9 | 2 => 5 | _ => 11

@[inline] def tauPrefN : ℕ → ℕ → ℕ
  | 0, r => match r with
    | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 4 | 4 => 7 | 5 => 7 | 6 => 10 | 7 => 11 | 8 => 12 | _ => 12
  | 1, r => match r with
    | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 7 | 4 => 10 | 5 => 13 | 6 => 14 | 7 => 17 | 8 => 20 | _ => 20
  | 2, r => match r with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 4 | _ => 4
  | _, r => match r with
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 4 | 7 => 4 | 8 => 7 | 9 => 8 | 10 => 8 | _ => 9

lemma tau_length_eq (c : Fin 4) : (tau c).length = tauLenC c.val := by
  fin_cases c <;> rfl

lemma tau_length_pos (c : Fin 4) : 1 ≤ (tau c).length := by
  fin_cases c <;> decide

lemma tau_alphabet (c : Fin 4) (r : ℕ) (hr : r < (tau c).length) :
    (tau c)[r]'hr = 0 ∨ (tau c)[r]'hr = 1 ∨ (tau c)[r]'hr = 3 := by
  fin_cases c <;> (simp only [tau, List.length_cons, List.length_nil] at hr; interval_cases r <;> simp [tau])

lemma tau_take_sum (c : Fin 4) (r : ℕ) (hr : r ≤ (tau c).length) :
    ((tau c).take r).sum = (tauPrefN c.val r : ℤ) := by
  fin_cases c <;> (simp only [tau, List.length_cons, List.length_nil] at hr; interval_cases r <;> rfl)

lemma tau_sum_eq (c : Fin 4) : (tau c).sum = gamma1 (unitVec c) := by
  fin_cases c <;> rfl

lemma tau_len_eq_gamma0 (c : Fin 4) : ((tau c).length : ℤ) = gamma0 (unitVec c) := by
  fin_cases c <;> rfl

def tauLen (p : ℕ) : ℕ := ∑ j ∈ Finset.range p, (tau (w j)).length

lemma tauLen_zero : tauLen 0 = 0 := rfl

lemma tauLen_succ (p : ℕ) : tauLen (p + 1) = tauLen p + (tau (w p)).length := by
  unfold tauLen; rw [Finset.sum_range_succ]

lemma tauLen_strictMono : StrictMono tauLen := by
  refine strictMono_nat_of_lt_succ fun p => ?_
  rw [tauLen_succ]
  have := tau_length_pos (w p)
  omega

lemma tauLen_ge (p : ℕ) : p ≤ tauLen p := by
  induction p with
  | zero => simp [tauLen_zero]
  | succ p ih =>
    rw [tauLen_succ]
    have := tau_length_pos (w p)
    omega

lemma exists_tauLen_gt (i : ℕ) : ∃ p : ℕ, i < tauLen (p + 1) := by
  refine ⟨i, ?_⟩
  have := tauLen_ge (i + 1)
  omega

noncomputable def tauPos (i : ℕ) : ℕ := Nat.find (exists_tauLen_gt i)

lemma lt_tauLen_tauPos_succ (i : ℕ) : i < tauLen (tauPos i + 1) :=
  Nat.find_spec (exists_tauLen_gt i)

lemma tauLen_tauPos_le (i : ℕ) : tauLen (tauPos i) ≤ i := by
  cases h : tauPos i with
  | zero => simp [tauLen_zero]
  | succ p =>
    have hmin := Nat.find_min (exists_tauLen_gt i) (show p < tauPos i by omega)
    omega

lemma tauPos_mono {i j : ℕ} (h : i ≤ j) : tauPos i ≤ tauPos j := by
  by_contra hlt
  push Not at hlt
  have h1 : tauPos j + 1 ≤ tauPos i := by omega
  have h2 := tauLen_strictMono.monotone h1
  have h3 := lt_tauLen_tauPos_succ j
  have h4 := tauLen_tauPos_le i
  omega

lemma tauPos_unique {i p : ℕ} (h1 : tauLen p ≤ i) (h2 : i < tauLen (p + 1)) :
    tauPos i = p := by
  have hle : tauPos i ≤ p := Nat.find_min' (exists_tauLen_gt i) h2
  by_contra hne
  have hlt : tauPos i + 1 ≤ p := by omega
  have := tauLen_strictMono.monotone hlt
  have := lt_tauLen_tauPos_succ i
  omega

lemma tauRem_lt (i : ℕ) : i - tauLen (tauPos i) < (tau (w (tauPos i))).length := by
  have h1 := tauLen_tauPos_le i
  have h2 := lt_tauLen_tauPos_succ i
  rw [tauLen_succ] at h2
  omega

/-- The infinite word `τ(w) : ℕ → ℤ` over `{0, 1, 3}`. -/
noncomputable def tauW (i : ℕ) : ℤ :=
  (tau (w (tauPos i)))[i - tauLen (tauPos i)]'(tauRem_lt i)

lemma tauW_alphabet (i : ℕ) : tauW i = 0 ∨ tauW i = 1 ∨ tauW i = 3 :=
  tau_alphabet _ _ _

lemma tauW_at (p r : ℕ) (hr : r < (tau (w p)).length) :
    tauW (tauLen p + r) = (tau (w p))[r]'hr := by
  have hpos : tauPos (tauLen p + r) = p :=
    tauPos_unique (by omega) (by rw [tauLen_succ]; omega)
  unfold tauW
  simp [hpos]

noncomputable def H (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, tauW j

lemma H_range_sub (a k : ℕ) :
    (∑ j ∈ Finset.range k, tauW (a + j)) = H (a + k) - H a := by
  unfold H
  rw [Finset.sum_range_add]
  ring

lemma tauLen_eq_gamma0 (p : ℕ) : (tauLen p : ℤ) = gamma0 (P p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [tauLen_succ, Nat.cast_add, ih, P_succ, gamma0_add, tau_len_eq_gamma0]

lemma H_tauLen_add (p r : ℕ) (hr : r ≤ (tau (w p)).length) :
    H (tauLen p + r) = H (tauLen p) + (tauPrefN (w p).val r : ℤ) := by
  induction r with
  | zero =>
    have h0 : tauPrefN (w p).val 0 = 0 := by
      have : ∀ c : Fin 4, tauPrefN c.val 0 = 0 := fun c => by fin_cases c <;> rfl
      exact this (w p)
    simp [h0]
  | succ r ih =>
    have hr' : r < (tau (w p)).length := by omega
    have hstep : H (tauLen p + (r + 1)) = H (tauLen p + r) + tauW (tauLen p + r) := by
      unfold H
      rw [show tauLen p + (r + 1) = (tauLen p + r) + 1 by omega, Finset.sum_range_succ]
    rw [hstep, ih (by omega), tauW_at p r hr']
    have hpref_succ : (tauPrefN (w p).val (r + 1) : ℤ) =
        (tauPrefN (w p).val r : ℤ) + (tau (w p))[r]'hr' := by
      rw [← tau_take_sum (w p) (r + 1) hr, ← tau_take_sum (w p) r (by omega),
          List.take_succ_eq_append_getElem hr', List.sum_append, List.sum_singleton]
    linarith

lemma H_tauLen (p : ℕ) : H (tauLen p) = gamma1 (P p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [tauLen_succ, H_tauLen_add p (tau (w p)).length le_rfl, ih, P_succ, gamma1_add,
        ← tau_take_sum (w p) _ le_rfl, List.take_length, tau_sum_eq]

lemma H_decomp (i : ℕ) :
    H i = gamma1 (P (tauPos i)) + (tauPrefN (w (tauPos i)).val (i - tauLen (tauPos i)) : ℤ) := by
  have hle := tauLen_tauPos_le i
  have hlt := tauRem_lt i
  have := H_tauLen_add (tauPos i) (i - tauLen (tauPos i)) (Nat.le_of_lt hlt)
  rw [Nat.add_sub_of_le hle, H_tauLen] at this
  exact this

/-- Condition (H0): none of the four words `τ(c)` contains an additive cube. -/
def checkH0 : Bool :=
  [0, 1, 2, 3].all fun c =>
    let L := tauLenC c
    (List.range L).all fun r0 =>
      (List.range 4).all fun k =>
        if k == 0 || r0 + 3 * k ≥ L then true
        else
          let h0 := tauPrefN c r0
          let h1 := tauPrefN c (r0 + k)
          let h2 := tauPrefN c (r0 + 2 * k)
          let h3 := tauPrefN c (r0 + 3 * k)
          !(h1 - h0 == h2 - h1 && h2 - h1 == h3 - h2)

lemma cert_H0 : checkH0 = true := rfl

lemma tauPrefN_mono (c : Fin 4) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ tauLenC c.val) :
    tauPrefN c.val a ≤ tauPrefN c.val b := by
  fin_cases c <;> (simp only [tauLenC] at hb; interval_cases b <;> interval_cases a <;> decide)

lemma no_cube_in_single_tau (c : Fin 4) (r0 k : ℕ) (hk : 0 < k) (hb : r0 + 3 * k < tauLenC c.val) :
    ¬ ((tauPrefN c.val (r0 + k) : ℤ) - (tauPrefN c.val r0 : ℤ) =
         (tauPrefN c.val (r0 + 2 * k) : ℤ) - (tauPrefN c.val (r0 + k) : ℤ) ∧
       (tauPrefN c.val (r0 + 2 * k) : ℤ) - (tauPrefN c.val (r0 + k) : ℤ) =
         (tauPrefN c.val (r0 + 3 * k) : ℤ) - (tauPrefN c.val (r0 + 2 * k) : ℤ)) := by
  have hk4 : k < 4 := by
    have : tauLenC c.val ≤ 11 := by fin_cases c <;> decide
    omega
  have hc_mem : c.val ∈ ([0, 1, 2, 3] : List ℕ) := by fin_cases c <;> simp
  have hr0_mem : r0 ∈ List.range (tauLenC c.val) := List.mem_range.mpr (by omega)
  have hk_mem : k ∈ List.range 4 := List.mem_range.mpr hk4
  have hcheck := cert_H0
  simp only [checkH0, List.all_eq_true] at hcheck
  have h1 := hcheck c.val hc_mem r0 hr0_mem k hk_mem
  have hcond : (k == 0 || r0 + 3 * k ≥ tauLenC c.val) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  rw [hcond] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne] at h1
  have hm1 := tauPrefN_mono c (show r0 ≤ r0 + k by omega) (by omega)
  have hm2 := tauPrefN_mono c (show r0 + k ≤ r0 + 2 * k by omega) (by omega)
  have hm3 := tauPrefN_mono c (show r0 + 2 * k ≤ r0 + 3 * k by omega) (by omega)
  intro ⟨he1, he2⟩
  rcases h1 with hne | hne <;> omega

/-! ## Section 3: Elementary Real-Analysis Spectral Bounds -/

def P_poly (x : ℝ) : ℝ := x ^ 4 - x ^ 3 - 2 * x ^ 2 + 2 * x - 1

lemma exists_lam1 : ∃ lam1 : ℝ, (1690284 / 1000000 : ℝ) ≤ lam1 ∧ lam1 ≤ 1690285 / 1000000 ∧
    P_poly lam1 = 0 := by
  have hcont : ContinuousOn P_poly (Set.Icc (1690284 / 1000000 : ℝ) (1690285 / 1000000)) := by
    unfold P_poly; fun_prop
  have hle : (1690284 / 1000000 : ℝ) ≤ 1690285 / 1000000 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (P_poly (1690284 / 1000000)) (P_poly (1690285 / 1000000)) := by
    unfold P_poly; constructor <;> norm_num
  rcases intermediate_value_Icc hle hcont h0 with ⟨lam1, hmem, hroot⟩
  exact ⟨lam1, hmem.1, hmem.2, hroot⟩

lemma exists_lam2 : ∃ lam2 : ℝ, (-1505069 / 1000000 : ℝ) ≤ lam2 ∧ lam2 ≤ -1505068 / 1000000 ∧
    P_poly lam2 = 0 := by
  have hcont : ContinuousOn P_poly (Set.Icc (-1505069 / 1000000 : ℝ) (-1505068 / 1000000)) := by
    unfold P_poly; fun_prop
  have hle : (-1505069 / 1000000 : ℝ) ≤ -1505068 / 1000000 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (P_poly (-1505068 / 1000000)) (P_poly (-1505069 / 1000000)) := by
    unfold P_poly; constructor <;> norm_num
  rcases intermediate_value_Icc' hle hcont h0 with ⟨lam2, hmem, hroot⟩
  exact ⟨lam2, hmem.1, hmem.2, hroot⟩

structure SpectralParams where
  lam1 : ℝ
  lam2 : ℝ
  α : ℝ
  β : ℝ
  hlam1_lo : (1690284 / 1000000 : ℝ) ≤ lam1
  hlam1_hi : lam1 ≤ 1690285 / 1000000
  hlam2_lo : (-1505069 / 1000000 : ℝ) ≤ lam2
  hlam2_hi : lam2 ≤ -1505068 / 1000000
  hα_lo : (407391 / 1000000 : ℝ) ≤ α
  hα_hi : α ≤ 407393 / 1000000
  hβ_lo : (47655 / 100000 : ℝ) ≤ β
  hβ_hi : β ≤ 47658 / 100000
  hP1 : P_poly lam1 = 0
  hP2 : P_poly lam2 = 0
  hP3r : α ^ 4 - 6 * α ^ 2 * β ^ 2 + β ^ 4 - (α ^ 3 - 3 * α * β ^ 2) -
         2 * (α ^ 2 - β ^ 2) + 2 * α - 1 = 0
  hP3i : 4 * α ^ 3 * β - 4 * α * β ^ 3 - (3 * α ^ 2 * β - β ^ 3) -
         4 * α * β + 2 * β = 0
  hc_le : α ^ 2 + β ^ 2 ≤ (627 / 1000 : ℝ) ^ 2

lemma exists_spectralParams : Nonempty SpectralParams := by
  rcases exists_lam1 with ⟨lam1, h1lo, h1hi, hP1⟩
  rcases exists_lam2 with ⟨lam2, h2lo, h2hi, hP2⟩
  set b : ℝ := lam1 + lam2 - 1
  set c : ℝ := lam1 ^ 2 + lam1 * lam2 + lam2 ^ 2 - lam1 - lam2 - 2
  set α : ℝ := -b / 2
  have hb_lo : (-814785 / 1000000 : ℝ) ≤ b := by dsimp [b]; linarith
  have hb_hi : b ≤ -814783 / 1000000 := by dsimp [b]; linarith
  have hα_lo : (407391 / 1000000 : ℝ) ≤ α := by dsimp [α]; linarith
  have hα_hi : α ≤ 407393 / 1000000 := by dsimp [α]; linarith
  have hc_lo : (393077 / 1000000 : ℝ) ≤ c := by dsimp [c]; nlinarith
  have hc_hi : c ≤ 393089 / 1000000 := by dsimp [c]; nlinarith
  have hdisc_lo : (47655 / 100000 : ℝ) ^ 2 ≤ c - α ^ 2 := by nlinarith
  have hdisc_hi : c - α ^ 2 ≤ (47658 / 100000 : ℝ) ^ 2 := by nlinarith
  have hdisc_nn : 0 ≤ c - α ^ 2 := by nlinarith
  set β : ℝ := Real.sqrt (c - α ^ 2)
  have hβ_sq : β ^ 2 = c - α ^ 2 := Real.sq_sqrt hdisc_nn
  have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
  have hβ_lo : (47655 / 100000 : ℝ) ≤ β := by nlinarith
  have hβ_hi : β ≤ 47658 / 100000 := by nlinarith
  have hdiff_ne : lam1 - lam2 ≠ 0 := by linarith
  have hvieta1 : lam1 * lam2 * b - (lam1 + lam2) * c = 2 := by
    have hmul : (lam1 - lam2) * (lam1 * lam2 * b - (lam1 + lam2) * c - 2) = 0 := by
      have : P_poly lam1 - P_poly lam2 = 0 := by rw [hP1, hP2]; ring
      dsimp [P_poly, b, c] at this ⊢
      linear_combination -this
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hdiff_ne
    · linarith
  have hvieta0 : lam1 * lam2 * c = -1 := by
    have : P_poly lam1 = (lam1 - lam1) * (lam1 - lam2) * (lam1 ^ 2 + b * lam1 + c) +
        (2 - (lam1 * lam2 * b - (lam1 + lam2) * c)) * lam1 + (-1 - lam1 * lam2 * c) := by
      dsimp [P_poly, b, c]; ring
    rw [hP1, hvieta1] at this
    linarith
  have hq_r : α ^ 2 - β ^ 2 + b * α + c = 0 := by dsimp [α] at *; nlinarith
  have hq_i : 2 * α * β + b * β = 0 := by dsimp [α]; ring
  have hP3r : α ^ 4 - 6 * α ^ 2 * β ^ 2 + β ^ 4 - (α ^ 3 - 3 * α * β ^ 2) -
      2 * (α ^ 2 - β ^ 2) + 2 * α - 1 = 0 := by
    have hid : α ^ 4 - 6 * α ^ 2 * β ^ 2 + β ^ 4 - (α ^ 3 - 3 * α * β ^ 2) -
        2 * (α ^ 2 - β ^ 2) + 2 * α - 1 =
        ((α - lam1) * (α - lam2) - β ^ 2) * (α ^ 2 - β ^ 2 + b * α + c) -
        ((2 * α - lam1 - lam2) * β) * (2 * α * β + b * β) +
        (2 - (lam1 * lam2 * b - (lam1 + lam2) * c)) * α + (-1 - lam1 * lam2 * c) := by
      dsimp [b, c]; ring
    rw [hid, hq_r, hq_i, hvieta1, hvieta0]; ring
  have hP3i : 4 * α ^ 3 * β - 4 * α * β ^ 3 - (3 * α ^ 2 * β - β ^ 3) -
      4 * α * β + 2 * β = 0 := by
    have hid : 4 * α ^ 3 * β - 4 * α * β ^ 3 - (3 * α ^ 2 * β - β ^ 3) -
        4 * α * β + 2 * β =
        ((2 * α - lam1 - lam2) * β) * (α ^ 2 - β ^ 2 + b * α + c) +
        ((α - lam1) * (α - lam2) - β ^ 2) * (2 * α * β + b * β) +
        (2 - (lam1 * lam2 * b - (lam1 + lam2) * c)) * β := by
      dsimp [b, c]; ring
    rw [hid, hq_r, hq_i, hvieta1]; ring
  have hc_le : α ^ 2 + β ^ 2 ≤ (627 / 1000 : ℝ) ^ 2 := by nlinarith
  exact ⟨⟨lam1, lam2, α, β, h1lo, h1hi, h2lo, h2hi, hα_lo, hα_hi, hβ_lo, hβ_hi,
          hP1, hP2, hP3r, hP3i, hc_le⟩⟩

section SpectralBounds
variable (sp : SpectralParams)

def c11 : ℝ := sp.lam1 ^ 2 - sp.lam1
def c12 : ℝ := sp.lam1 - 1
def c13 : ℝ := sp.lam1 ^ 3 - sp.lam1 ^ 2 - sp.lam1 + 1
def c21 : ℝ := sp.lam2 ^ 2 - sp.lam2
def c22 : ℝ := sp.lam2 - 1
def c23 : ℝ := sp.lam2 ^ 3 - sp.lam2 ^ 2 - sp.lam2 + 1
def c3r1 : ℝ := sp.α ^ 2 - sp.β ^ 2 - sp.α
def c3r2 : ℝ := sp.α - 1
def c3r3 : ℝ := sp.α ^ 3 - 3 * sp.α * sp.β ^ 2 - (sp.α ^ 2 - sp.β ^ 2) - sp.α + 1
def c3i1 : ℝ := 2 * sp.α * sp.β - sp.β
def c3i2 : ℝ := sp.β
def c3i3 : ℝ := 3 * sp.α ^ 2 * sp.β - sp.β ^ 3 - 2 * sp.α * sp.β - sp.β

def th1 (v : Vec) : ℝ :=
  (v.z0 : ℝ) + c11 sp * (v.z1 : ℝ) + c12 sp * (v.z2 : ℝ) + c13 sp * (v.z3 : ℝ)

def th2 (v : Vec) : ℝ :=
  (v.z0 : ℝ) + c21 sp * (v.z1 : ℝ) + c22 sp * (v.z2 : ℝ) + c23 sp * (v.z3 : ℝ)

def th3r (v : Vec) : ℝ :=
  (v.z0 : ℝ) + c3r1 sp * (v.z1 : ℝ) + c3r2 sp * (v.z2 : ℝ) + c3r3 sp * (v.z3 : ℝ)

def th3i (v : Vec) : ℝ :=
  c3i1 sp * (v.z1 : ℝ) + c3i2 sp * (v.z2 : ℝ) + c3i3 sp * (v.z3 : ℝ)

def th3NormSq (v : Vec) : ℝ := (th3r sp v) ^ 2 + (th3i sp v) ^ 2
noncomputable def th3Norm (v : Vec) : ℝ := Real.sqrt (th3NormSq sp v)

lemma th1_add (u v : Vec) : th1 sp (u + v) = th1 sp u + th1 sp v := by
  dsimp [th1]; push_cast; ring
lemma th2_add (u v : Vec) : th2 sp (u + v) = th2 sp u + th2 sp v := by
  dsimp [th2]; push_cast; ring
lemma th3r_add (u v : Vec) : th3r sp (u + v) = th3r sp u + th3r sp v := by
  dsimp [th3r]; push_cast; ring
lemma th3i_add (u v : Vec) : th3i sp (u + v) = th3i sp u + th3i sp v := by
  dsimp [th3i]; push_cast; ring

lemma th1_matMul (v : Vec) : th1 sp (matMul v) = sp.lam1 * th1 sp v := by
  have h := sp.hP1; dsimp [P_poly] at h; dsimp [th1, c11, c12, c13, matMul]; push_cast
  linear_combination -(v.z3 : ℝ) * h

lemma th2_matMul (v : Vec) : th2 sp (matMul v) = sp.lam2 * th2 sp v := by
  have h := sp.hP2; dsimp [P_poly] at h; dsimp [th2, c21, c22, c23, matMul]; push_cast
  linear_combination -(v.z3 : ℝ) * h

lemma th3r_matMul (v : Vec) :
    th3r sp (matMul v) = sp.α * th3r sp v - sp.β * th3i sp v := by
  have h := sp.hP3r; dsimp [th3r, th3i, c3r1, c3r2, c3r3, c3i1, c3i2, c3i3, matMul]; push_cast
  linear_combination -(v.z3 : ℝ) * h

lemma th3i_matMul (v : Vec) :
    th3i sp (matMul v) = sp.β * th3r sp v + sp.α * th3i sp v := by
  have h := sp.hP3i; dsimp [th3r, th3i, c3r1, c3r2, c3r3, c3i1, c3i2, c3i3, matMul]; push_cast
  linear_combination -(v.z3 : ℝ) * h

lemma th3NormSq_nonneg (v : Vec) : 0 ≤ th3NormSq sp v := by dsimp [th3NormSq]; positivity
lemma th3Norm_nonneg (v : Vec) : 0 ≤ th3Norm sp v := Real.sqrt_nonneg _
lemma th3Norm_sq (v : Vec) : (th3Norm sp v) ^ 2 = th3NormSq sp v :=
  Real.sq_sqrt (th3NormSq_nonneg sp v)

lemma th3Norm_le_iff (v : Vec) {r : ℝ} (hr : 0 ≤ r) :
    th3Norm sp v ≤ r ↔ th3NormSq sp v ≤ r ^ 2 := by
  have hnn := th3Norm_nonneg sp v
  have hsq := th3Norm_sq sp v
  constructor <;> intro h <;> nlinarith

lemma th3Norm_add (u v : Vec) : th3Norm sp (u + v) ≤ th3Norm sp u + th3Norm sp v := by
  have hu := th3Norm_nonneg sp u; have hv := th3Norm_nonneg sp v
  rw [th3Norm_le_iff sp (u + v) (by linarith)]
  dsimp [th3NormSq]; rw [th3r_add, th3i_add]
  have hsu := th3Norm_sq sp u; have hsv := th3Norm_sq sp v
  dsimp [th3NormSq] at hsu hsv
  have hcs : th3r sp u * th3r sp v + th3i sp u * th3i sp v ≤ th3Norm sp u * th3Norm sp v := by
    have h1 : (th3r sp u * th3r sp v + th3i sp u * th3i sp v) ^ 2 ≤
        (th3Norm sp u * th3Norm sp v) ^ 2 := by
      have : (th3Norm sp u * th3Norm sp v) ^ 2 -
          (th3r sp u * th3r sp v + th3i sp u * th3i sp v) ^ 2 =
          (th3r sp u * th3i sp v - th3i sp u * th3r sp v) ^ 2 := by
        calc (th3Norm sp u * th3Norm sp v) ^ 2 -
              (th3r sp u * th3r sp v + th3i sp u * th3i sp v) ^ 2
            = (th3Norm sp u) ^ 2 * (th3Norm sp v) ^ 2 -
              (th3r sp u * th3r sp v + th3i sp u * th3i sp v) ^ 2 := by ring
          _ = ((th3r sp u) ^ 2 + (th3i sp u) ^ 2) * ((th3r sp v) ^ 2 + (th3i sp v) ^ 2) -
              (th3r sp u * th3r sp v + th3i sp u * th3i sp v) ^ 2 := by rw [hsu, hsv]
          _ = (th3r sp u * th3i sp v - th3i sp u * th3r sp v) ^ 2 := by ring
      nlinarith
    nlinarith [mul_nonneg hu hv]
  nlinarith

lemma th3Norm_sub (u v : Vec) : th3Norm sp (u - v) ≤ th3Norm sp u + th3Norm sp v := by
  have hneg : th3NormSq sp (-v) = th3NormSq sp v := by
    dsimp [th3NormSq, th3r, th3i]; push_cast; ring
  have hsub : u - v = u + (-v) := by rw [Vec.ext_iff]; simp; omega
  rw [hsub]
  calc th3Norm sp (u + -v) ≤ th3Norm sp u + th3Norm sp (-v) := th3Norm_add sp u (-v)
    _ = th3Norm sp u + th3Norm sp v := by unfold th3Norm; rw [hneg]

lemma th3Norm_matMul_le (v : Vec) : th3Norm sp (matMul v) ≤ (627 / 1000 : ℝ) * th3Norm sp v := by
  have hv := th3Norm_nonneg sp v
  rw [th3Norm_le_iff sp (matMul v) (by positivity)]
  have hmul : th3NormSq sp (matMul v) = (sp.α ^ 2 + sp.β ^ 2) * th3NormSq sp v := by
    dsimp [th3NormSq]; rw [th3r_matMul, th3i_matMul]; ring
  rw [hmul, mul_pow, th3Norm_sq]
  have hnn := th3NormSq_nonneg sp v
  have hcle := sp.hc_le
  nlinarith

lemma c11_bounds : (11667 / 10000 : ℝ) ≤ c11 sp ∧ c11 sp ≤ 11669 / 10000 := by
  have h1 := sp.hlam1_lo; have h2 := sp.hlam1_hi; unfold c11; constructor <;> nlinarith
lemma c12_bounds : (6902 / 10000 : ℝ) ≤ c12 sp ∧ c12 sp ≤ 6904 / 10000 := by
  have h1 := sp.hlam1_lo; have h2 := sp.hlam1_hi; unfold c12; constructor <;> linarith
lemma c13_bounds : (12817 / 10000 : ℝ) ≤ c13 sp ∧ c13 sp ≤ 12821 / 10000 := by
  have h1 := sp.hlam1_lo; have h2 := sp.hlam1_hi
  have hs1 : (1690284 / 1000000 : ℝ) ^ 2 ≤ sp.lam1 ^ 2 := by nlinarith
  have hs2 : sp.lam1 ^ 2 ≤ (1690285 / 1000000 : ℝ) ^ 2 := by nlinarith
  unfold c13; constructor <;> nlinarith
lemma c21_bounds : (37701 / 10000 : ℝ) ≤ c21 sp ∧ c21 sp ≤ 37705 / 10000 := by
  have h1 := sp.hlam2_lo; have h2 := sp.hlam2_hi; unfold c21; constructor <;> nlinarith
lemma c22_bounds : (-25052 / 10000 : ℝ) ≤ c22 sp ∧ c22 sp ≤ -25050 / 10000 := by
  have h1 := sp.hlam2_lo; have h2 := sp.hlam2_hi; unfold c22; constructor <;> linarith
lemma c23_bounds : (-31698 / 10000 : ℝ) ≤ c23 sp ∧ c23 sp ≤ -31692 / 10000 := by
  have h1 := sp.hlam2_lo; have h2 := sp.hlam2_hi
  have hs1 : (1505068 / 1000000 : ℝ) ^ 2 ≤ sp.lam2 ^ 2 := by nlinarith
  have hs2 : sp.lam2 ^ 2 ≤ (1505069 / 1000000 : ℝ) ^ 2 := by nlinarith
  unfold c23; constructor <;> nlinarith
lemma c3r1_bounds : (-4687 / 10000 : ℝ) ≤ c3r1 sp ∧ c3r1 sp ≤ -4684 / 10000 := by
  have h1 := sp.hα_lo; have h2 := sp.hα_hi; have h3 := sp.hβ_lo; have h4 := sp.hβ_hi
  unfold c3r1; constructor <;> nlinarith
lemma c3r2_bounds : (-5927 / 10000 : ℝ) ≤ c3r2 sp ∧ c3r2 sp ≤ -5925 / 10000 := by
  have h1 := sp.hα_lo; have h2 := sp.hα_hi; unfold c3r2; constructor <;> linarith
lemma c3r3_bounds : (4436 / 10000 : ℝ) ≤ c3r3 sp ∧ c3r3 sp ≤ 4440 / 10000 := by
  have h1 := sp.hα_lo; have h2 := sp.hα_hi; have h3 := sp.hβ_lo; have h4 := sp.hβ_hi
  have ha1 : (407391 / 1000000 : ℝ) ^ 2 ≤ sp.α ^ 2 := by nlinarith
  have ha2 : sp.α ^ 2 ≤ (407393 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hb1 : (47655 / 100000 : ℝ) ^ 2 ≤ sp.β ^ 2 := by nlinarith
  have hb2 : sp.β ^ 2 ≤ (47658 / 100000 : ℝ) ^ 2 := by nlinarith
  unfold c3r3; constructor <;> nlinarith
lemma c3i1_bounds : (-885 / 10000 : ℝ) ≤ c3i1 sp ∧ c3i1 sp ≤ -880 / 10000 := by
  have h1 := sp.hα_lo; have h2 := sp.hα_hi; have h3 := sp.hβ_lo; have h4 := sp.hβ_hi
  unfold c3i1; constructor <;> nlinarith
lemma c3i2_bounds : (4765 / 10000 : ℝ) ≤ c3i2 sp ∧ c3i2 sp ≤ 4766 / 10000 := by
  have h3 := sp.hβ_lo; have h4 := sp.hβ_hi; unfold c3i2; constructor <;> linarith
lemma c3i3_bounds : (-7361 / 10000 : ℝ) ≤ c3i3 sp ∧ c3i3 sp ≤ -7355 / 10000 := by
  have h1 := sp.hα_lo; have h2 := sp.hα_hi; have h3 := sp.hβ_lo; have h4 := sp.hβ_hi
  have ha1 : (407391 / 1000000 : ℝ) ^ 2 ≤ sp.α ^ 2 := by nlinarith
  have ha2 : sp.α ^ 2 ≤ (407393 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hb1 : (47655 / 100000 : ℝ) ^ 2 ≤ sp.β ^ 2 := by nlinarith
  have hb2 : sp.β ^ 2 ≤ (47658 / 100000 : ℝ) ^ 2 := by nlinarith
  unfold c3i3; constructor <;> nlinarith

lemma th3Norm_label_sub (l1 l2 : ℕ) (h1 : l1 < 3) (h2 : l2 < 3) :
    th3Norm sp (labelVec l1 - labelVec l2) ≤ 1 := by
  have hr3 := c3r3_bounds sp; have hi3 := c3i3_bounds sp
  rw [th3Norm_le_iff sp _ (by norm_num)]
  dsimp [th3NormSq, th3r, th3i]
  interval_cases l1 <;> interval_cases l2 <;> dsimp [labelVec] <;> push_cast <;> nlinarith

/-- 0-step contracting bound on `P p - P q`. -/
lemma th3Norm_P_sub (p q : ℕ) : th3Norm sp (P p - P q) ≤ 27 / 10 := by
  suffices h : ∀ m p q, max p q ≤ m → th3Norm sp (P p - P q) ≤ 27 / 10 from h (max p q) p q le_rfl
  intro m
  induction m with
  | zero =>
    intro p q hm
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    rw [th3Norm_le_iff sp _ (by norm_num)]
    dsimp [th3NormSq, th3r, th3i, P, wPref, parikh]; norm_num
  | succ m ih =>
    intro p q hm
    by_cases h0 : p = 0 ∧ q = 0
    · rcases h0 with ⟨rfl, rfl⟩
      rw [th3Norm_le_iff sp _ (by norm_num)]
      dsimp [th3NormSq, th3r, th3i, P, wPref, parikh]; norm_num
    · have hp' : parent p ≤ m := by
        by_cases hp0 : p = 0
        · rw [hp0, parent_zero]; omega
        · have := parent_lt (show 0 < p by omega); omega
      have hq' : parent q ≤ m := by
        by_cases hq0 : q = 0
        · rw [hq0, parent_zero]; omega
        · have := parent_lt (show 0 < q by omega); omega
      have hih := ih (parent p) (parent q) (by omega)
      rcases parent_edge p with ⟨lp, hlp, _, hPp⟩
      rcases parent_edge q with ⟨lq, hlq, _, hPq⟩
      have hsplit : P p - P q = matMul (P (parent p) - P (parent q)) +
          (labelVec lp - labelVec lq) := by
        rw [hPp, hPq, matMul_sub, Vec.ext_iff]; simp; omega
      rw [hsplit]
      have h1 := th3Norm_add sp (matMul (P (parent p) - P (parent q))) (labelVec lp - labelVec lq)
      have h2 := th3Norm_matMul_le sp (P (parent p) - P (parent q))
      have h3 := th3Norm_label_sub sp lp lq hlp hlq
      linarith

lemma th3Norm_diff2 (a b c : ℕ) : th3Norm sp (diff2 a b c) ≤ 27 / 5 := by
  unfold diff2
  have h1 := th3Norm_sub sp (P a - P b) (P b - P c)
  have h2 := th3Norm_P_sub sp a b
  have h3 := th3Norm_P_sub sp b c
  linarith

lemma th3_coords_le (v : Vec) {r : ℝ} (hr : 0 ≤ r) (h : th3Norm sp v ≤ r) :
    |th3r sp v| ≤ r ∧ |th3i sp v| ≤ r := by
  have hsq := (th3Norm_le_iff sp v hr).mp h
  dsimp [th3NormSq] at hsq
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

lemma tau_span_bounds (c : Fin 4) (r : ℕ) (hr : r < tauLenC c.val) :
    r ≤ 10 ∧ tauPrefN c.val r ≤ 20 ∧
    (0 : ℤ) ≤ 1218 * r + 11 * tauPrefN c.val r ∧
    (1218 : ℤ) * r + 11 * tauPrefN c.val r ≤ 12268 ∧
    (-34910 : ℤ) ≤ -8199 * r + 5885 * tauPrefN c.val r ∧
    (-8199 : ℤ) * r + 5885 * tauPrefN c.val r ≤ 52108 := by
  fin_cases c <;> (simp only [tauLenC] at hr; interval_cases r <;> decide)

/-- Helper: bound `|a0*x0 + a1*x1 + a2*x2 + a3*x3| ≤ b` from `|a_j| ≤ eps` and `|x_j| ≤ M`. -/
lemma cauchy_schwarz_2d (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

lemma abs_lin4_le (e0 e1 e2 e3 : ℝ) {x0 x1 x2 x3 eps M : ℝ}
    (he0 : |e0| ≤ eps) (he1 : |e1| ≤ eps) (he2 : |e2| ≤ eps) (he3 : |e3| ≤ eps)
    (hx0 : |x0| ≤ M) (hx1 : |x1| ≤ M) (hx2 : |x2| ≤ M) (hx3 : |x3| ≤ M) :
    |e0 * x0 + e1 * x1 + e2 * x2 + e3 * x3| ≤ 4 * eps * M := by
  have h0 : |e0 * x0| ≤ eps * M := by rw [abs_mul]; exact mul_le_mul he0 hx0 (abs_nonneg _) (le_trans (abs_nonneg _) he0)
  have h1 : |e1 * x1| ≤ eps * M := by rw [abs_mul]; exact mul_le_mul he1 hx1 (abs_nonneg _) (le_trans (abs_nonneg _) he1)
  have h2 : |e2 * x2| ≤ eps * M := by rw [abs_mul]; exact mul_le_mul he2 hx2 (abs_nonneg _) (le_trans (abs_nonneg _) he2)
  have h3 : |e3 * x3| ≤ eps * M := by rw [abs_mul]; exact mul_le_mul he3 hx3 (abs_nonneg _) (le_trans (abs_nonneg _) he3)
  have := abs_le.mp h0; have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
  rw [abs_le]; constructor <;> linarith

lemma terminal_th1_th2_bounds (z : Vec)
    (h3 : th3Norm sp z ≤ 27 / 5)
    (c0 c1 c2 : Fin 4) (r0 r1 r2 : ℕ)
    (hr0 : r0 < tauLenC c0.val) (hr1 : r1 < tauLenC c1.val) (hr2 : r2 < tauLenC c2.val)
    (hg0 : gamma0 z = 2 * (r1 : ℤ) - (r0 : ℤ) - (r2 : ℤ))
    (hg1 : gamma1 z = 2 * (tauPrefN c1.val r1 : ℤ) - (tauPrefN c0.val r0 : ℤ) - (tauPrefN c2.val r2 : ℤ)) :
    |th1 sp z| ≤ 19 / 5 ∧ |th2 sp z| ≤ 25 := by
  have hc11 := c11_bounds sp; have hc12 := c12_bounds sp; have hc13 := c13_bounds sp
  have hc21 := c21_bounds sp; have hc22 := c22_bounds sp; have hc23 := c23_bounds sp
  have hr1b := c3r1_bounds sp; have hr2b := c3r2_bounds sp; have hr3b := c3r3_bounds sp
  have hi1b := c3i1_bounds sp; have hi2b := c3i2_bounds sp; have hi3b := c3i3_bounds sp
  rcases th3_coords_le sp z (by norm_num) h3 with ⟨h3r, h3i⟩
  have h3r' := abs_le.mp h3r; have h3i' := abs_le.mp h3i
  have hb0 := tau_span_bounds c0 r0 hr0
  have hb1 := tau_span_bounds c1 r1 hr1
  have hb2 := tau_span_bounds c2 r2 hr2
  have hg0_abs : |(gamma0 z : ℝ)| ≤ 20 := by
    rw [hg0]; push_cast; rw [abs_le]
    have : (r0 : ℝ) ≤ 10 := by exact_mod_cast hb0.1
    have : (r1 : ℝ) ≤ 10 := by exact_mod_cast hb1.1
    have : (r2 : ℝ) ≤ 10 := by exact_mod_cast hb2.1
    constructor <;> linarith
  have hg1_abs : |(gamma1 z : ℝ)| ≤ 40 := by
    rw [hg1]; push_cast; rw [abs_le]
    have : (tauPrefN c0.val r0 : ℝ) ≤ 20 := by exact_mod_cast hb0.2.1
    have : (tauPrefN c1.val r1 : ℝ) ≤ 20 := by exact_mod_cast hb1.2.1
    have : (tauPrefN c2.val r2 : ℝ) ≤ 20 := by exact_mod_cast hb2.2.1
    constructor <;> linarith
  have hg0' := abs_le.mp hg0_abs; have hg1' := abs_le.mp hg1_abs
  set M : ℝ := max |(z.z0 : ℝ)| (max |(z.z1 : ℝ)| (max |(z.z2 : ℝ)| |(z.z3 : ℝ)|))
  have hM0 : |(z.z0 : ℝ)| ≤ M := le_max_left _ _
  have hM1 : |(z.z1 : ℝ)| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2 : |(z.z2 : ℝ)| ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM3 : |(z.z3 : ℝ)| ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hrow0 : |(z.z0 : ℝ)| ≤ 9 + (4 / 100 : ℝ) * M := by
    set e0 := (1 : ℝ) - (3 * 9 + 19 * 12 + 742 * 1) / 1000
    set e1 := -(3 * 9 + 19 * 20 + 742 * c3r1 sp + 729 * c3i1 sp) / 1000
    set e2 := -(3 * 5 + 19 * 4 + 742 * c3r2 sp + 729 * c3i2 sp) / 1000
    set e3 := -(3 * 11 + 19 * 9 + 742 * c3r3 sp + 729 * c3i3 sp) / 1000
    have hid : (z.z0 : ℝ) = (3 / 1000) * (gamma0 z : ℝ) + (19 / 1000) * (gamma1 z : ℝ) +
        (742 / 1000) * th3r sp z + (729 / 1000) * th3i sp z +
        (e0 * z.z0 + e1 * z.z1 + e2 * z.z2 + e3 * z.z3) := by
      dsimp [e0, e1, e2, e3, gamma0, gamma1, th3r, th3i]; push_cast; ring
    have herr := abs_lin4_le e0 e1 e2 e3 (eps := 1 / 100) (M := M)
      (by dsimp [e0]; norm_num)
      (by dsimp [e1]; rw [abs_le]; constructor <;> linarith only [hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [e2]; rw [abs_le]; constructor <;> linarith only [hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [e3]; rw [abs_le]; constructor <;> linarith only [hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hM0 hM1 hM2 hM3
    rw [hid, abs_le]; have := abs_le.mp herr
    constructor <;> linarith only [hg0'.1, hg0'.2, hg1'.1, hg1'.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, this.1, this.2]
  have hrow1 : |(z.z1 : ℝ)| ≤ 9 + (4 / 100 : ℝ) * M := by
    set e0 : ℝ := -((-65 : ℝ) * 9 + 72 * 12 - 275 * 1) / 1000
    set e1 := (1 : ℝ) - (-65 * 9 + 72 * 20 - 275 * c3r1 sp - 261 * c3i1 sp) / 1000
    set e2 := -(-65 * 5 + 72 * 4 - 275 * c3r2 sp - 261 * c3i2 sp) / 1000
    set e3 := -(-65 * 11 + 72 * 9 - 275 * c3r3 sp - 261 * c3i3 sp) / 1000
    have hid : (z.z1 : ℝ) = (-65 / 1000) * (gamma0 z : ℝ) + (72 / 1000) * (gamma1 z : ℝ) +
        (-275 / 1000) * th3r sp z + (-261 / 1000) * th3i sp z +
        (e0 * z.z0 + e1 * z.z1 + e2 * z.z2 + e3 * z.z3) := by
      dsimp [e0, e1, e2, e3, gamma0, gamma1, th3r, th3i]; push_cast; ring
    have herr := abs_lin4_le e0 e1 e2 e3 (eps := 1 / 100) (M := M)
      (by dsimp [e0]; norm_num)
      (by dsimp [e1]; rw [abs_le]; constructor <;> linarith only [hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [e2]; rw [abs_le]; constructor <;> linarith only [hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [e3]; rw [abs_le]; constructor <;> linarith only [hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hM0 hM1 hM2 hM3
    rw [hid, abs_le]; have := abs_le.mp herr
    constructor <;> linarith only [hg0'.1, hg0'.2, hg1'.1, hg1'.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, this.1, this.2]
  have hrow2 : |(z.z2 : ℝ)| ≤ 12 + (6 / 100 : ℝ) * M := by
    set e0 : ℝ := -((121 : ℝ) * 9 - 60 * 12 - 376 * 1) / 1000
    set e1 := -(121 * 9 - 60 * 20 - 376 * c3r1 sp + 858 * c3i1 sp) / 1000
    set e2 := (1 : ℝ) - (121 * 5 - 60 * 4 - 376 * c3r2 sp + 858 * c3i2 sp) / 1000
    set e3 := -(121 * 11 - 60 * 9 - 376 * c3r3 sp + 858 * c3i3 sp) / 1000
    have hid : (z.z2 : ℝ) = (121 / 1000) * (gamma0 z : ℝ) + (-60 / 1000) * (gamma1 z : ℝ) +
        (-376 / 1000) * th3r sp z + (858 / 1000) * th3i sp z +
        (e0 * z.z0 + e1 * z.z1 + e2 * z.z2 + e3 * z.z3) := by
      dsimp [e0, e1, e2, e3, gamma0, gamma1, th3r, th3i]; push_cast; ring
    have herr := abs_lin4_le e0 e1 e2 e3 (eps := 15 / 1000) (M := M)
      (by dsimp [e0]; norm_num)
      (by dsimp [e1]; rw [abs_le]; constructor <;> linarith only [hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [e2]; rw [abs_le]; constructor <;> linarith only [hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [e3]; rw [abs_le]; constructor <;> linarith only [hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hM0 hM1 hM2 hM3
    rw [hid, abs_le]; have := abs_le.mp herr
    constructor <;> linarith only [hg0'.1, hg0'.2, hg1'.1, hg1'.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, this.1, this.2]
  have hrow3 : |(z.z3 : ℝ)| ≤ 10 + (4 / 100 : ℝ) * M := by
    set e0 : ℝ := -((86 : ℝ) * 9 - 47 * 12 - 211 * 1) / 1000
    set e1 := -(86 * 9 - 47 * 20 - 211 * c3r1 sp - 772 * c3i1 sp) / 1000
    set e2 := -(86 * 5 - 47 * 4 - 211 * c3r2 sp - 772 * c3i2 sp) / 1000
    set e3 := (1 : ℝ) - (86 * 11 - 47 * 9 - 211 * c3r3 sp - 772 * c3i3 sp) / 1000
    have hid : (z.z3 : ℝ) = (86 / 1000) * (gamma0 z : ℝ) + (-47 / 1000) * (gamma1 z : ℝ) +
        (-211 / 1000) * th3r sp z + (-772 / 1000) * th3i sp z +
        (e0 * z.z0 + e1 * z.z1 + e2 * z.z2 + e3 * z.z3) := by
      dsimp [e0, e1, e2, e3, gamma0, gamma1, th3r, th3i]; push_cast; ring
    have herr := abs_lin4_le e0 e1 e2 e3 (eps := 1 / 100) (M := M)
      (by dsimp [e0]; norm_num)
      (by dsimp [e1]; rw [abs_le]; constructor <;> linarith only [hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [e2]; rw [abs_le]; constructor <;> linarith only [hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [e3]; rw [abs_le]; constructor <;> linarith only [hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hM0 hM1 hM2 hM3
    rw [hid, abs_le]; have := abs_le.mp herr
    constructor <;> linarith only [hg0'.1, hg0'.2, hg1'.1, hg1'.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, this.1, this.2]
  have hM_le : M ≤ 15 := by
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) hM0
    have : M ≤ 12 + (6 / 100 : ℝ) * M := by
      dsimp [M]; exact max_le (by linarith only [hrow0, hM_nn]) (max_le (by linarith only [hrow1, hM_nn]) (max_le hrow2 (by linarith only [hrow3, hM_nn])))
    linarith only [this]
  have hz0 : |(z.z0 : ℝ)| ≤ 15 := le_trans hM0 hM_le
  have hz1 : |(z.z1 : ℝ)| ≤ 15 := le_trans hM1 hM_le
  have hz2 : |(z.z2 : ℝ)| ≤ 15 := le_trans hM2 hM_le
  have hz3 : |(z.z3 : ℝ)| ≤ 15 := le_trans hM3 hM_le
  have hlin1 : |((1218 : ℝ) * gamma0 z + 11 * gamma1 z)| ≤ 24536 := by
    have heq : (1218 : ℤ) * gamma0 z + 11 * gamma1 z =
        2 * (1218 * r1 + 11 * tauPrefN c1.val r1) -
        (1218 * r0 + 11 * tauPrefN c0.val r0) -
        (1218 * r2 + 11 * tauPrefN c2.val r2) := by rw [hg0, hg1]; ring
    have heqR : (1218 : ℝ) * gamma0 z + 11 * gamma1 z =
        2 * ((1218 : ℝ) * r1 + 11 * tauPrefN c1.val r1) -
        ((1218 : ℝ) * r0 + 11 * tauPrefN c0.val r0) -
        ((1218 : ℝ) * r2 + 11 * tauPrefN c2.val r2) := by exact_mod_cast heq
    rw [heqR, abs_le]
    have h0a : (0 : ℝ) ≤ 1218 * r0 + 11 * tauPrefN c0.val r0 := by exact_mod_cast hb0.2.2.1
    have h0b : (1218 : ℝ) * r0 + 11 * tauPrefN c0.val r0 ≤ 12268 := by exact_mod_cast hb0.2.2.2.1
    have h1a : (0 : ℝ) ≤ 1218 * r1 + 11 * tauPrefN c1.val r1 := by exact_mod_cast hb1.2.2.1
    have h1b : (1218 : ℝ) * r1 + 11 * tauPrefN c1.val r1 ≤ 12268 := by exact_mod_cast hb1.2.2.2.1
    have h2a : (0 : ℝ) ≤ 1218 * r2 + 11 * tauPrefN c2.val r2 := by exact_mod_cast hb2.2.2.1
    have h2b : (1218 : ℝ) * r2 + 11 * tauPrefN c2.val r2 ≤ 12268 := by exact_mod_cast hb2.2.2.2.1
    constructor <;> linarith only [h0a, h0b, h1a, h1b, h2a, h2b]
  have hlin2 : |((-8199 : ℝ) * gamma0 z + 5885 * gamma1 z)| ≤ 174036 := by
    have heq : (-8199 : ℤ) * gamma0 z + 5885 * gamma1 z =
        2 * (-8199 * r1 + 5885 * tauPrefN c1.val r1) -
        (-8199 * r0 + 5885 * tauPrefN c0.val r0) -
        (-8199 * r2 + 5885 * tauPrefN c2.val r2) := by rw [hg0, hg1]; ring
    have heqR : (-8199 : ℝ) * gamma0 z + 5885 * gamma1 z =
        2 * ((-8199 : ℝ) * r1 + 5885 * tauPrefN c1.val r1) -
        ((-8199 : ℝ) * r0 + 5885 * tauPrefN c0.val r0) -
        ((-8199 : ℝ) * r2 + 5885 * tauPrefN c2.val r2) := by exact_mod_cast heq
    rw [heqR, abs_le]
    have h0a : (-34910 : ℝ) ≤ -8199 * r0 + 5885 * tauPrefN c0.val r0 := by exact_mod_cast hb0.2.2.2.2.1
    have h0b : (-8199 : ℝ) * r0 + 5885 * tauPrefN c0.val r0 ≤ 52108 := by exact_mod_cast hb0.2.2.2.2.2
    have h1a : (-34910 : ℝ) ≤ -8199 * r1 + 5885 * tauPrefN c1.val r1 := by exact_mod_cast hb1.2.2.2.2.1
    have h1b : (-8199 : ℝ) * r1 + 5885 * tauPrefN c1.val r1 ≤ 52108 := by exact_mod_cast hb1.2.2.2.2.2
    have h2a : (-34910 : ℝ) ≤ -8199 * r2 + 5885 * tauPrefN c2.val r2 := by exact_mod_cast hb2.2.2.2.2.1
    have h2b : (-8199 : ℝ) * r2 + 5885 * tauPrefN c2.val r2 ≤ 52108 := by exact_mod_cast hb2.2.2.2.2.2
    constructor <;> linarith only [h0a, h0b, h1a, h1b, h2a, h2b]
  constructor
  · set d0 := (1 : ℝ) - (1218 * 9 + 11 * 12 - 1091 * 1) / 10000
    set d1 := c11 sp - (1218 * 9 + 11 * 20 - 1091 * c3r1 sp + 259 * c3i1 sp) / 10000
    set d2 := c12 sp - (1218 * 5 + 11 * 4 - 1091 * c3r2 sp + 259 * c3i2 sp) / 10000
    set d3 := c13 sp - (1218 * 11 + 11 * 9 - 1091 * c3r3 sp + 259 * c3i3 sp) / 10000
    have hid : th1 sp z = ((1218 : ℝ) * gamma0 z + 11 * gamma1 z) / 10000 -
        (1091 / 10000) * th3r sp z + (259 / 10000) * th3i sp z +
        (d0 * z.z0 + d1 * z.z1 + d2 * z.z2 + d3 * z.z3) := by
      dsimp [d0, d1, d2, d3, th1, gamma0, gamma1, th3r, th3i]; push_cast; ring
    have herr := abs_lin4_le d0 d1 d2 d3 (eps := 1 / 1000) (M := 15)
      (by dsimp [d0]; norm_num)
      (by dsimp [d1]; rw [abs_le]; constructor <;> linarith only [hc11.1, hc11.2, hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [d2]; rw [abs_le]; constructor <;> linarith only [hc12.1, hc12.2, hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [d3]; rw [abs_le]; constructor <;> linarith only [hc13.1, hc13.2, hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hz0 hz1 hz2 hz3
    rw [hid, abs_le]; have hl1 := abs_le.mp hlin1; have he := abs_le.mp herr
    constructor <;> linarith only [hl1.1, hl1.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, he.1, he.2]
  · set d0 := (1 : ℝ) - (-8199 * 9 + 5885 * 12 + 13168 * 1) / 10000
    set d1 := c21 sp - (-8199 * 9 + 5885 * 20 + 13168 * c3r1 sp + 433 * c3i1 sp) / 10000
    set d2 := c22 sp - (-8199 * 5 + 5885 * 4 + 13168 * c3r2 sp + 433 * c3i2 sp) / 10000
    set d3 := c23 sp - (-8199 * 11 + 5885 * 9 + 13168 * c3r3 sp + 433 * c3i3 sp) / 10000
    have hid : th2 sp z = ((-8199 : ℝ) * gamma0 z + 5885 * gamma1 z) / 10000 +
        (13168 / 10000) * th3r sp z + (433 / 10000) * th3i sp z +
        (d0 * z.z0 + d1 * z.z1 + d2 * z.z2 + d3 * z.z3) := by
      dsimp [d0, d1, d2, d3, th2, gamma0, gamma1, th3r, th3i]; push_cast; ring
    have herr := abs_lin4_le d0 d1 d2 d3 (eps := 1 / 1000) (M := 15)
      (by dsimp [d0]; norm_num)
      (by dsimp [d1]; rw [abs_le]; constructor <;> linarith only [hc21.1, hc21.2, hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [d2]; rw [abs_le]; constructor <;> linarith only [hc22.1, hc22.2, hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [d3]; rw [abs_le]; constructor <;> linarith only [hc23.1, hc23.2, hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hz0 hz1 hz2 hz3
    rw [hid, abs_le]; have hl2 := abs_le.mp hlin2; have he := abs_le.mp herr
    constructor <;> linarith only [hl2.1, hl2.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, he.1, he.2]

/-- Backward step for expanding directions `θ₁, θ₂`. -/
lemma step_bwd_th1_th2 (u : Vec) (l0 l1 l2 : ℕ) (h0 : l0 < 3) (h1 : l1 < 3) (h2 : l2 < 3)
    (hb1 : |th1 sp (stepVec u l0 l1 l2)| ≤ 19 / 5)
    (hb2 : |th2 sp (stepVec u l0 l1 l2)| ≤ 25) :
    |th1 sp u| ≤ 19 / 5 ∧ |th2 sp u| ≤ 25 := by
  have hc13 := c13_bounds sp
  have hc23 := c23_bounds sp
  have h1lo := sp.hlam1_lo
  have h2hi := sp.hlam2_hi
  set ρ : Vec := ⟨(labelVec l0).z0 - 2 * (labelVec l1).z0 + (labelVec l2).z0,
                  (labelVec l0).z1 - 2 * (labelVec l1).z1 + (labelVec l2).z1,
                  (labelVec l0).z2 - 2 * (labelVec l1).z2 + (labelVec l2).z2,
                  (labelVec l0).z3 - 2 * (labelVec l1).z3 + (labelVec l2).z3⟩
  have hstep_eq : stepVec u l0 l1 l2 = matMul u + ρ := by
    rw [Vec.ext_iff]; dsimp [stepVec, ρ]; omega
  have hρ1 : |th1 sp ρ| ≤ 26 / 10 := by
    dsimp [ρ, th1]
    interval_cases l0 <;> interval_cases l1 <;> interval_cases l2 <;>
      dsimp [labelVec] <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith only [hc13.1, hc13.2]
  have hρ2 : |th2 sp ρ| ≤ 84 / 10 := by
    dsimp [ρ, th2]
    interval_cases l0 <;> interval_cases l1 <;> interval_cases l2 <;>
      dsimp [labelVec] <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith only [hc23.1, hc23.2]
  rw [hstep_eq, th1_add, th1_matMul] at hb1
  rw [hstep_eq, th2_add, th2_matMul] at hb2
  have hm1 : |sp.lam1 * th1 sp u| ≤ 64 / 10 := by
    have a := abs_le.mp hb1; have b := abs_le.mp hρ1
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
  have hm2 : |sp.lam2 * th2 sp u| ≤ 334 / 10 := by
    have a := abs_le.mp hb2; have b := abs_le.mp hρ2
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
  rw [abs_mul, abs_of_pos (by linarith only [h1lo])] at hm1
  rw [abs_mul, abs_of_neg (by linarith only [h2hi])] at hm2
  constructor
  · nlinarith [abs_nonneg (th1 sp u), h1lo, hm1]
  · nlinarith [abs_nonneg (th2 sp u), h2hi, hm2]

/-- Pure integer ellipsoid predicate `InU z`. -/
def InU (v : Vec) : Prop :=
  |v.z0| ≤ 11 ∧ |v.z1| ≤ 11 ∧ |v.z2| ≤ 11 ∧ |v.z3| ≤ 11 ∧
  |100 * v.z0 + 117 * v.z1 + 69 * v.z2 + 128 * v.z3| ≤ 388 ∧
  |100 * v.z0 + 377 * v.z1 - 251 * v.z2 - 317 * v.z3| ≤ 2509 ∧
  (100 * v.z0 - 47 * v.z1 - 59 * v.z2 + 44 * v.z3) ^ 2 +
    (-9 * v.z1 + 48 * v.z2 - 74 * v.z3) ^ 2 ≤ 309136

/-- Bridge from spectral bounds `|θ₁|≤19/5, |θ₂|≤25, |θ₃|≤27/5` to `InU z`. -/
lemma spectral_implies_InU (z : Vec)
    (h1 : |th1 sp z| ≤ 19 / 5) (h2 : |th2 sp z| ≤ 25) (h3 : th3Norm sp z ≤ 27 / 5) :
    InU z := by
  have hc11 := c11_bounds sp; have hc12 := c12_bounds sp; have hc13 := c13_bounds sp
  have hc21 := c21_bounds sp; have hc22 := c22_bounds sp; have hc23 := c23_bounds sp
  have hr1b := c3r1_bounds sp; have hr2b := c3r2_bounds sp; have hr3b := c3r3_bounds sp
  have hi1b := c3i1_bounds sp; have hi2b := c3i2_bounds sp; have hi3b := c3i3_bounds sp
  rcases th3_coords_le sp z (by norm_num) h3 with ⟨h3r, h3i⟩
  have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
  have h3r' := abs_le.mp h3r; have h3i' := abs_le.mp h3i
  set M : ℝ := max |(z.z0 : ℝ)| (max |(z.z1 : ℝ)| (max |(z.z2 : ℝ)| |(z.z3 : ℝ)|))
  have hM0 : |(z.z0 : ℝ)| ≤ M := le_max_left _ _
  have hM1 : |(z.z1 : ℝ)| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2 : |(z.z2 : ℝ)| ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM3 : |(z.z3 : ℝ)| ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hrow0 : |(z.z0 : ℝ)| ≤ 10 + (1 / 100 : ℝ) * M := by
    set e0 := (1 : ℝ) - (242 + 32 + 726) / 1000
    set e1 := -(242 * c11 sp + 32 * c21 sp + 726 * c3r1 sp + 721 * c3i1 sp) / 1000
    set e2 := -(242 * c12 sp + 32 * c22 sp + 726 * c3r2 sp + 721 * c3i2 sp) / 1000
    set e3 := -(242 * c13 sp + 32 * c23 sp + 726 * c3r3 sp + 721 * c3i3 sp) / 1000
    have hid : (z.z0 : ℝ) = (242 / 1000) * th1 sp z + (32 / 1000) * th2 sp z +
        (726 / 1000) * th3r sp z + (721 / 1000) * th3i sp z +
        (e0 * z.z0 + e1 * z.z1 + e2 * z.z2 + e3 * z.z3) := by
      dsimp [e0, e1, e2, e3, th1, th2, th3r, th3i]; ring
    have herr := abs_lin4_le e0 e1 e2 e3 (eps := 25 / 10000) (M := M)
      (by dsimp [e0]; norm_num)
      (by dsimp [e1]; rw [abs_le]; constructor <;> linarith only [hc11.1, hc11.2, hc21.1, hc21.2, hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [e2]; rw [abs_le]; constructor <;> linarith only [hc12.1, hc12.2, hc22.1, hc22.2, hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [e3]; rw [abs_le]; constructor <;> linarith only [hc13.1, hc13.2, hc23.1, hc23.2, hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hM0 hM1 hM2 hM3
    rw [hid, abs_le]; have he := abs_le.mp herr
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, he.1, he.2]
  have hrow1 : |(z.z1 : ℝ)| ≤ 10 + (1 / 100 : ℝ) * M := by
    set e0 : ℝ := -((282 : ℝ) + 121 - 404) / 1000
    set e1 := (1 : ℝ) - (282 * c11 sp + 121 * c21 sp - 404 * c3r1 sp - 274 * c3i1 sp) / 1000
    set e2 := -(282 * c12 sp + 121 * c22 sp - 404 * c3r2 sp - 274 * c3i2 sp) / 1000
    set e3 := -(282 * c13 sp + 121 * c23 sp - 404 * c3r3 sp - 274 * c3i3 sp) / 1000
    have hid : (z.z1 : ℝ) = (282 / 1000) * th1 sp z + (121 / 1000) * th2 sp z +
        (-404 / 1000) * th3r sp z + (-274 / 1000) * th3i sp z +
        (e0 * z.z0 + e1 * z.z1 + e2 * z.z2 + e3 * z.z3) := by
      dsimp [e0, e1, e2, e3, th1, th2, th3r, th3i]; ring
    have herr := abs_lin4_le e0 e1 e2 e3 (eps := 25 / 10000) (M := M)
      (by dsimp [e0]; norm_num)
      (by dsimp [e1]; rw [abs_le]; constructor <;> linarith only [hc11.1, hc11.2, hc21.1, hc21.2, hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [e2]; rw [abs_le]; constructor <;> linarith only [hc12.1, hc12.2, hc22.1, hc22.2, hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [e3]; rw [abs_le]; constructor <;> linarith only [hc13.1, hc13.2, hc23.1, hc23.2, hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hM0 hM1 hM2 hM3
    rw [hid, abs_le]; have he := abs_le.mp herr
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, he.1, he.2]
  have hrow2 : |(z.z2 : ℝ)| ≤ 10 + (1 / 100 : ℝ) * M := by
    set e0 : ℝ := -((310 : ℝ) - 102 - 208) / 1000
    set e1 := -(310 * c11 sp - 102 * c21 sp - 208 * c3r1 sp + 854 * c3i1 sp) / 1000
    set e2 := (1 : ℝ) - (310 * c12 sp - 102 * c22 sp - 208 * c3r2 sp + 854 * c3i2 sp) / 1000
    set e3 := -(310 * c13 sp - 102 * c23 sp - 208 * c3r3 sp + 854 * c3i3 sp) / 1000
    have hid : (z.z2 : ℝ) = (310 / 1000) * th1 sp z + (-102 / 1000) * th2 sp z +
        (-208 / 1000) * th3r sp z + (854 / 1000) * th3i sp z +
        (e0 * z.z0 + e1 * z.z1 + e2 * z.z2 + e3 * z.z3) := by
      dsimp [e0, e1, e2, e3, th1, th2, th3r, th3i]; ring
    have herr := abs_lin4_le e0 e1 e2 e3 (eps := 25 / 10000) (M := M)
      (by dsimp [e0]; norm_num)
      (by dsimp [e1]; rw [abs_le]; constructor <;> linarith only [hc11.1, hc11.2, hc21.1, hc21.2, hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [e2]; rw [abs_le]; constructor <;> linarith only [hc12.1, hc12.2, hc22.1, hc22.2, hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [e3]; rw [abs_le]; constructor <;> linarith only [hc13.1, hc13.2, hc23.1, hc23.2, hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hM0 hM1 hM2 hM3
    rw [hid, abs_le]; have he := abs_le.mp herr
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, he.1, he.2]
  have hrow3 : |(z.z3 : ℝ)| ≤ 10 + (1 / 100 : ℝ) * M := by
    set e0 : ℝ := -((167 : ℝ) - 81 - 87) / 1000
    set e1 := -(167 * c11 sp - 81 * c21 sp - 87 * c3r1 sp - 773 * c3i1 sp) / 1000
    set e2 := -(167 * c12 sp - 81 * c22 sp - 87 * c3r2 sp - 773 * c3i2 sp) / 1000
    set e3 := (1 : ℝ) - (167 * c13 sp - 81 * c23 sp - 87 * c3r3 sp - 773 * c3i3 sp) / 1000
    have hid : (z.z3 : ℝ) = (167 / 1000) * th1 sp z + (-81 / 1000) * th2 sp z +
        (-87 / 1000) * th3r sp z + (-773 / 1000) * th3i sp z +
        (e0 * z.z0 + e1 * z.z1 + e2 * z.z2 + e3 * z.z3) := by
      dsimp [e0, e1, e2, e3, th1, th2, th3r, th3i]; ring
    have herr := abs_lin4_le e0 e1 e2 e3 (eps := 25 / 10000) (M := M)
      (by dsimp [e0]; norm_num)
      (by dsimp [e1]; rw [abs_le]; constructor <;> linarith only [hc11.1, hc11.2, hc21.1, hc21.2, hr1b.1, hr1b.2, hi1b.1, hi1b.2])
      (by dsimp [e2]; rw [abs_le]; constructor <;> linarith only [hc12.1, hc12.2, hc22.1, hc22.2, hr2b.1, hr2b.2, hi2b.1, hi2b.2])
      (by dsimp [e3]; rw [abs_le]; constructor <;> linarith only [hc13.1, hc13.2, hc23.1, hc23.2, hr3b.1, hr3b.2, hi3b.1, hi3b.2])
      hM0 hM1 hM2 hM3
    rw [hid, abs_le]; have he := abs_le.mp herr
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, h3r'.1, h3r'.2, h3i'.1, h3i'.2, he.1, he.2]
  have hM_le : M ≤ 11 := by
    have : M ≤ 10 + (1 / 100 : ℝ) * M := by
      dsimp [M]; exact max_le hrow0 (max_le hrow1 (max_le hrow2 hrow3))
    linarith only [this]
  have hz0R : |(z.z0 : ℝ)| ≤ 11 := le_trans hM0 hM_le
  have hz1R : |(z.z1 : ℝ)| ≤ 11 := le_trans hM1 hM_le
  have hz2R : |(z.z2 : ℝ)| ≤ 11 := le_trans hM2 hM_le
  have hz3R : |(z.z3 : ℝ)| ≤ 11 := le_trans hM3 hM_le
  have hz0 : |z.z0| ≤ 11 := by exact_mod_cast hz0R
  have hz1 : |z.z1| ≤ 11 := by exact_mod_cast hz1R
  have hz2 : |z.z2| ≤ 11 := by exact_mod_cast hz2R
  have hz3 : |z.z3| ≤ 11 := by exact_mod_cast hz3R
  have hL1R : |(100 * (z.z0 : ℝ) + 117 * z.z1 + 69 * z.z2 + 128 * z.z3)| ≤ 388 := by
    set d1 := (117 : ℝ) - 100 * c11 sp
    set d2 := (69 : ℝ) - 100 * c12 sp
    set d3 := (128 : ℝ) - 100 * c13 sp
    have hid : (100 * (z.z0 : ℝ) + 117 * z.z1 + 69 * z.z2 + 128 * z.z3) =
        100 * th1 sp z + (d1 * z.z1 + d2 * z.z2 + d3 * z.z3) := by
      dsimp [d1, d2, d3, th1]; ring
    have hd1 : |d1| ≤ 34 / 100 := by dsimp [d1]; rw [abs_le]; constructor <;> linarith only [hc11.1, hc11.2]
    have hd2 : |d2| ≤ 4 / 100 := by dsimp [d2]; rw [abs_le]; constructor <;> linarith only [hc12.1, hc12.2]
    have hd3 : |d3| ≤ 22 / 100 := by dsimp [d3]; rw [abs_le]; constructor <;> linarith only [hc13.1, hc13.2]
    have hm1 : |d1 * (z.z1 : ℝ)| ≤ (34 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd1 hz1R (abs_nonneg _) (by norm_num)
    have hm2 : |d2 * (z.z2 : ℝ)| ≤ (4 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd2 hz2R (abs_nonneg _) (by norm_num)
    have hm3 : |d3 * (z.z3 : ℝ)| ≤ (22 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd3 hz3R (abs_nonneg _) (by norm_num)
    rw [hid, abs_le]; have a1 := abs_le.mp hm1; have a2 := abs_le.mp hm2; have a3 := abs_le.mp hm3
    constructor <;> linarith only [h1'.1, h1'.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hL2R : |(100 * (z.z0 : ℝ) + 377 * z.z1 - 251 * z.z2 - 317 * z.z3)| ≤ 2509 := by
    set d1 := (377 : ℝ) - 100 * c21 sp
    set d2 := (-251 : ℝ) - 100 * c22 sp
    set d3 := (-317 : ℝ) - 100 * c23 sp
    have hid : (100 * (z.z0 : ℝ) + 377 * z.z1 - 251 * z.z2 - 317 * z.z3) =
        100 * th2 sp z + (d1 * z.z1 + d2 * z.z2 + d3 * z.z3) := by
      dsimp [d1, d2, d3, th2]; ring
    have hd1 : |d1| ≤ 6 / 100 := by dsimp [d1]; rw [abs_le]; constructor <;> linarith only [hc21.1, hc21.2]
    have hd2 : |d2| ≤ 52 / 100 := by dsimp [d2]; rw [abs_le]; constructor <;> linarith only [hc22.1, hc22.2]
    have hd3 : |d3| ≤ 9 / 100 := by dsimp [d3]; rw [abs_le]; constructor <;> linarith only [hc23.1, hc23.2]
    have hm1 : |d1 * (z.z1 : ℝ)| ≤ (6 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd1 hz1R (abs_nonneg _) (by norm_num)
    have hm2 : |d2 * (z.z2 : ℝ)| ≤ (52 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd2 hz2R (abs_nonneg _) (by norm_num)
    have hm3 : |d3 * (z.z3 : ℝ)| ≤ (9 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd3 hz3R (abs_nonneg _) (by norm_num)
    rw [hid, abs_le]; have a1 := abs_le.mp hm1; have a2 := abs_le.mp hm2; have a3 := abs_le.mp hm3
    constructor <;> linarith only [h2'.1, h2'.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hL3R : ((100 * (z.z0 : ℝ) - 47 * z.z1 - 59 * z.z2 + 44 * z.z3) ^ 2 +
      (-9 * (z.z1 : ℝ) + 48 * z.z2 - 74 * z.z3) ^ 2) ≤ 309136 := by
    set x3 := 100 * (z.z0 : ℝ) - 47 * z.z1 - 59 * z.z2 + 44 * z.z3
    set y3 := -9 * (z.z1 : ℝ) + 48 * z.z2 - 74 * z.z3
    set ex := x3 - 100 * th3r sp z
    set ey := y3 - 100 * th3i sp z
    have hex_le : |ex| ≤ 96 / 10 := by
      set d1 := (-47 : ℝ) - 100 * c3r1 sp
      set d2 := (-59 : ℝ) - 100 * c3r2 sp
      set d3 := (44 : ℝ) - 100 * c3r3 sp
      have hid : ex = d1 * z.z1 + d2 * z.z2 + d3 * z.z3 := by
        dsimp [ex, x3, d1, d2, d3, th3r]; ring
      have hd1 : |d1| ≤ 18 / 100 := by dsimp [d1]; rw [abs_le]; constructor <;> linarith only [hr1b.1, hr1b.2]
      have hd2 : |d2| ≤ 28 / 100 := by dsimp [d2]; rw [abs_le]; constructor <;> linarith only [hr2b.1, hr2b.2]
      have hd3 : |d3| ≤ 41 / 100 := by dsimp [d3]; rw [abs_le]; constructor <;> linarith only [hr3b.1, hr3b.2]
      have hm1 : |d1 * (z.z1 : ℝ)| ≤ (18 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd1 hz1R (abs_nonneg _) (by norm_num)
      have hm2 : |d2 * (z.z2 : ℝ)| ≤ (28 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd2 hz2R (abs_nonneg _) (by norm_num)
      have hm3 : |d3 * (z.z3 : ℝ)| ≤ (41 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd3 hz3R (abs_nonneg _) (by norm_num)
      rw [hid, abs_le]; have a1 := abs_le.mp hm1; have a2 := abs_le.mp hm2; have a3 := abs_le.mp hm3
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    have hey_le : |ey| ≤ 114 / 10 := by
      set d1 := (-9 : ℝ) - 100 * c3i1 sp
      set d2 := (48 : ℝ) - 100 * c3i2 sp
      set d3 := (-74 : ℝ) - 100 * c3i3 sp
      have hid : ey = d1 * z.z1 + d2 * z.z2 + d3 * z.z3 := by
        dsimp [ey, y3, d1, d2, d3, th3i]; ring
      have hd1 : |d1| ≤ 21 / 100 := by dsimp [d1]; rw [abs_le]; constructor <;> linarith only [hi1b.1, hi1b.2]
      have hd2 : |d2| ≤ 36 / 100 := by dsimp [d2]; rw [abs_le]; constructor <;> linarith only [hi2b.1, hi2b.2]
      have hd3 : |d3| ≤ 46 / 100 := by dsimp [d3]; rw [abs_le]; constructor <;> linarith only [hi3b.1, hi3b.2]
      have hm1 : |d1 * (z.z1 : ℝ)| ≤ (21 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd1 hz1R (abs_nonneg _) (by norm_num)
      have hm2 : |d2 * (z.z2 : ℝ)| ≤ (36 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd2 hz2R (abs_nonneg _) (by norm_num)
      have hm3 : |d3 * (z.z3 : ℝ)| ≤ (46 / 100) * 11 := by rw [abs_mul]; exact mul_le_mul hd3 hz3R (abs_nonneg _) (by norm_num)
      rw [hid, abs_le]; have a1 := abs_le.mp hm1; have a2 := abs_le.mp hm2; have a3 := abs_le.mp hm3
      constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    have hsq := (th3Norm_le_iff sp z (by norm_num)).mp h3
    dsimp [th3NormSq] at hsq
    have hx_eq : x3 = 100 * th3r sp z + ex := by dsimp [ex]; ring
    have hy_eq : y3 = 100 * th3i sp z + ey := by dsimp [ey]; ring
    have hex' := abs_le.mp hex_le; have hey' := abs_le.mp hey_le
    rw [hx_eq, hy_eq]
    have h2 : (100 * th3r sp z) ^ 2 + (100 * th3i sp z) ^ 2 ≤ 540 ^ 2 := by nlinarith only [hsq]
    have h3e : ex ^ 2 + ey ^ 2 ≤ 15 ^ 2 := by nlinarith only [hex'.1, hex'.2, hey'.1, hey'.2]
    have hcs_sq : ((100 * th3r sp z) * ex + (100 * th3i sp z) * ey) ^ 2 ≤ (540 * 15) ^ 2 := by
      have h1 := cauchy_schwarz_2d (100 * th3r sp z) (100 * th3i sp z) ex ey
      have ha_nn : 0 ≤ (100 * th3r sp z) ^ 2 + (100 * th3i sp z) ^ 2 := by positivity
      have hb_nn : 0 ≤ ex ^ 2 + ey ^ 2 := by positivity
      have hprod : ((100 * th3r sp z) ^ 2 + (100 * th3i sp z) ^ 2) * (ex ^ 2 + ey ^ 2) ≤ 540 ^ 2 * 15 ^ 2 :=
        mul_le_mul h2 h3e hb_nn (by norm_num)
      linarith only [h1, hprod]
    have hcs : (100 * th3r sp z) * ex + (100 * th3i sp z) * ey ≤ 540 * 15 := by nlinarith only [hcs_sq]
    nlinarith only [h2, h3e, hcs]
  exact ⟨hz0, hz1, hz2, hz3, by exact_mod_cast hL1R, by exact_mod_cast hL2R, by exact_mod_cast hL3R⟩

end SpectralBounds

/-! ## Section 4: Pure-Kernel Compact Automaton Certificate (`r1Tree`, `z1Tree`, `rbTree`) -/

inductive NatTree where
  | leaf : NatTree
  | node : ℕ → ℕ → NatTree → NatTree → NatTree

abbrev L := NatTree.leaf
abbrev N := NatTree.node

def NatTree.lookup : NatTree → ℕ → ℕ
  | .leaf, _ => 0
  | .node k v l r, key =>
    if Nat.beq key k then v
    else if Nat.blt key k then l.lookup key
    else r.lookup key

def NatTree.allNodes (p : ℕ → ℕ → Bool) : NatTree → Bool
  | .leaf => true
  | .node k v l r => p k v && l.allNodes p && r.allNodes p

lemma NatTree.lookup_satisfies (t : NatTree) (p : ℕ → ℕ → Bool)
    (hall : t.allNodes p = true) (key : ℕ) (hne : t.lookup key ≠ 0) :
    p key (t.lookup key) = true := by
  induction t with
  | leaf => simp [NatTree.lookup] at hne
  | node k v l r ihl ihr =>
    simp only [NatTree.allNodes, Bool.and_eq_true] at hall
    rcases hall with ⟨⟨hpk, hl⟩, hr⟩
    simp only [NatTree.lookup] at hne ⊢
    by_cases heq : Nat.beq key k = true
    · rw [heq]; simp only [↓reduceIte]
      have : key = k := Nat.eq_of_beq_eq_true heq
      subst this; exact hpk
    · rw [Bool.eq_false_iff.mpr heq]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : Nat.blt key k = true
      · rw [hlt]; simp only [↓reduceIte]
        exact ihl hl (by simpa [heq, hlt] using hne)
      · rw [Bool.eq_false_iff.mpr hlt]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ihr hr (by simpa [heq, hlt] using hne)

@[inline] def bit (m k : ℕ) : Bool :=
  Nat.beq ((m / (2 ^ k)) % 2) 1

lemma bit_zero_eq_false (k : ℕ) : bit 0 k = false := by
  unfold bit; simp; rfl

lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true h') h

lemma nat_blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases h' : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.blt_eq.mp h') h

lemma ne_zero_of_bit {m k : ℕ} (h : bit m k = true) : m ≠ 0 := by
  intro hm; subst hm; simp [bit] at h

lemma bit_slice (m a b k : ℕ) (hkb : k < b) :
    bit ((m / 2 ^ a) % 2 ^ b) k = bit m (a + k) := by
  unfold bit
  obtain ⟨d, rfl⟩ : ∃ d, b = k + 1 + d := ⟨b - k - 1, by omega⟩
  have hpow : 2 ^ (k + 1 + d) = 2 ^ k * (2 * 2 ^ d) := by rw [pow_add, pow_add]; ring
  rw [hpow, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]
  have hmod : ∀ x, (x % (2 * 2 ^ d)) % 2 = x % 2 := fun x =>
    Nat.mod_mod_of_dvd x (dvd_mul_right 2 (2 ^ d))
  rw [hmod]

@[inline] def inUNat (x0 x1 x2 x3 : ℕ) : Bool :=
  Nat.ble 5 x0 && Nat.ble x0 27 &&
  Nat.ble 5 x1 && Nat.ble x1 27 &&
  Nat.ble 5 x2 && Nat.ble x2 27 &&
  Nat.ble 5 x3 && Nat.ble x3 27 &&
  let s1 := 100 * x0 + 117 * x1 + 69 * x2 + 128 * x3
  Nat.ble 6236 s1 && Nat.ble s1 7012 &&
  let p2 := 100 * x0 + 377 * x1 + 1456
  let q2 := 251 * x2 + 317 * x3
  Nat.ble p2 (q2 + 2509) && Nat.ble q2 (p2 + 2509) &&
  let p3 := 100 * x0 + 44 * x3
  let q3 := 47 * x1 + 59 * x2 + 608
  let dx := (p3 - q3) + (q3 - p3)
  let p4 := 48 * x2 + 560
  let q4 := 9 * x1 + 74 * x3
  let dy := (p4 - q4) + (q4 - p4)
  Nat.ble (dx * dx + dy * dy) 309136

@[inline] def pack4 (x0 x1 x2 x3 : ℕ) : ℕ :=
  x0 + 32 * (x1 + 32 * (x2 + 32 * x3))

def packVec (v : Vec) : ℕ :=
  pack4 (v.z0 + 16).toNat (v.z1 + 16).toNat (v.z2 + 16).toNat (v.z3 + 16).toNat

def packPair (u v : Vec) : ℕ :=
  packVec u + 1048576 * packVec v

@[inline] def labelDelta0 (l0 l1 l2 : ℕ) : ℕ × ℕ :=
  let p := (if Nat.beq l0 1 then 1 else 0) + (if Nat.beq l2 1 then 1 else 0)
  let n := if Nat.beq l1 1 then 2 else 0
  (p, n)

@[inline] def labelDelta3 (l0 l1 l2 : ℕ) : ℕ × ℕ :=
  let p := (if Nat.beq l0 2 then 1 else 0) + (if Nat.beq l2 2 then 1 else 0)
  let n := if Nat.beq l1 2 then 2 else 0
  (p, n)

def r1Tree : NatTree :=
  (N 541202 0x600060000 (N 507409 0x2006002ba06f0006 (N 475697 0xf0009000b000e00 (N 473649 0xa00f0609a42b000e (N 442994 0xa00000008000000 (N 441904 0x900000000000900 (N 440912 0xb0000000b000b00 (N 439888 0x6b00b000fb006a0 (N 439858 0x20000 (N 439857 0xe0608042b0002 L L) L) (N 440881 0x6080e000e000000 L L)) (N 440914 0xa0600060a0000 (N 440913 0x6200b000f800600 L L) (N 441873 0x20000000a000000 L L))) (N 441938 0x20002000e000000 (N 441906 0x2000000 (N 441905 0xe0008000b000200 L L) (N 441937 0xb0000000b000a00 L L)) (N 442929 0x800000000000000 (N 441969 0xb00000009000b00 L L) (N 442962 0x2000000 L L)))) (N 472655 0x4f00bb005f006f0 (N 472593 0x620060000 (N 471632 0x6044b0e9f0616006 (N 471601 0x600660060000 L L) (N 471633 0x600660060000 L L)) (N 472625 0x6006a00fe00f0006 (N 472624 0xf06f96a9b4e9e00f L L) (N 472626 0x600040000 L L))) (N 472687 0x4f00990009005e0 (N 472657 0x6006a06bf06f2006 (N 472656 0xb06106f0b4f0b069 L L) (N 472658 0x620060000 L L)) (N 473647 0xfb009000bb00fb0 (N 473617 0x6000a000e0000 L L) (N 473648 0x94a10f0006b08429 L L))))) (N 474703 0x900000000000900 (N 473714 0x600ea42be06f0006 (N 473682 0x6000a000e0000 (N 473680 0x6f00b800eb004a0 (N 473679 0xbb0000009900ba0 (N 473650 0x4000a00060000 L L) L) (N 473681 0xa06b06a0a4e9000a L L)) (N 473712 0x6b00b000fb006b0 (N 473711 0x110000000000990 L L) (N 473713 0xb4e10f9096b0a469 L L))) (N 474671 0xb00000009000b00 (N 474640 0x6800b000f000600 (N 474609 0x2020006080000 L L) (N 474641 0xa0600060a0000 L L)) (N 474673 0x40b0f000709060a (N 474672 0x70009000b000f00 L L) (N 474674 0x20600040a0000 L L)))) (N 474739 0x6040a000e0000 (N 474707 0x20000 (N 474705 0x6a90b000fa00609 (N 474704 0xb8000000b000b00 L L) (N 474706 0xa0600040b0002 L L)) (N 474737 0x7b00b000f900fa0 (N 474736 0xb00000009000b00 L L) (N 474738 0xa42b0f0086a9040a L L))) (N 475633 0x20002000e000000 (N 474769 0xfb009000ba00f80 (N 474768 0x900000000000900 L L) (N 475632 0xf0009000b000e00 L L)) (N 475665 0x6000a000e000000 (N 475664 0xb00000009000a00 L L) (N 475696 0x900000000000900 L L)))))) (N 505455 0x4004f000401050 (N 504367 0x4000f06140404004 (N 476689 0xa0000000a000000 (N 475762 0x6000b000f000600 (N 475730 0x6000a000e000000 (N 475729 0xb0000000b000a00 (N 475698 0x4000a0006000000 L L) L) (N 475761 0xb00000009000b00 L L)) (N 476656 0x900000000000800 (N 475793 0x900000000000900 L L) (N 476657 0x200000008000000 L L))) (N 476754 0xa0000000b000200 (N 476722 0x20000000a000000 (N 476721 0xb00000009000a00 L L) (N 476753 0x100000000000900 L L)) (N 476786 0xb00000009000a00 (N 476755 0x2000000 L L) (N 503375 0x404000000000 L L)))) (N 505361 0x400000000 (N 504400 0x604440000000 (N 504398 0x4000000000 (N 504368 0x600440000000 L L) (N 504399 0x4000907000404040 L L)) (N 504432 0x706040404000 (N 504431 0x105000004040 L L) (N 505360 0x606760440004 L L))) (N 505422 0x1000000040 (N 505392 0x4004f06f70646004 (N 505391 0xb04014f09070f061 L L) (N 505393 0x600640040000 L L)) (N 505424 0x4000b07170606044 (N 505423 0x104004f000509070 L L) (N 505425 0x604660040000 L L))))) (N 506448 0xb07006f094f0b0e1 (N 506385 0x4200e60060000 (N 506352 0x6006a06fe06f0006 (N 505458 0x400600040000 (N 505457 0x4004f06f60444004 (N 505456 0x404090f010707060 L L) L) (N 505487 0x1000000040 L L)) (N 506383 0xb0f006f094f0b0e1 (N 506353 0x600060000 L L) (N 506384 0x6067b0ebf0ef600e L L))) (N 506417 0x6006e06fe06f0006 (N 506415 0x94f00fb004f094f0 (N 506414 0x100110001005f0 L L) (N 506416 0xf06194f1b0f1e06f L L)) (N 506446 0x10 (N 506418 0x600060000 L L) (N 506447 0x4700bb004f004f0 L L)))) (N 506511 0x10 (N 506480 0x90f006b004f090f0 (N 506450 0x600660060000 (N 506449 0x6046b0ebf06f6006 L L) (N 506479 0x100110001004f0 L L)) (N 506482 0x4004e06f60670006 (N 506481 0xf061b4f1f0f1e06f L L) (N 506483 0x600040000 L L))) (N 507376 0xa04f06a9a46b000e (N 506513 0xb06016f094f0f061 (N 506512 0x5007b0047004f0 L L) (N 507345 0x200060000 L L)) (N 507407 0x6f00bb00ff006f0 (N 507377 0x6000e000e0000 L L) (N 507408 0xb06906b096f1a06b L L))))))) (N 537135 0x400000000000 (N 508466 0x6040a002f0002 (N 507537 0x94f00fb007f096f0 (N 507473 0xb06d06b9b6f1a06f (N 507441 0xe00f842bb06f200e (N 507439 0xfb00b100fb00ff0 (N 507438 0x110 (N 507410 0x600060000 L L) L) (N 507440 0x94e00fb006f09461 L L)) (N 507471 0x590090001100fb0 (N 507442 0x4000e20060000 L L) (N 507472 0x4f00bb007f006f0 L L))) (N 507504 0x4a00b1007b00670 (N 507475 0x600060000 (N 507474 0x2006206be04f0006 L L) (N 507503 0x110 L L)) (N 507506 0x600ea46bf06f2006 (N 507505 0xb0e007b096f0b461 L L) (N 507536 0x4900900011007b0 L L)))) (N 508430 0x100 (N 508399 0xfb009000b800f80 (N 508368 0x2b0600068b000a (N 507568 0x110 L L) (N 508369 0x20000000a0000 L L)) (N 508401 0xe0608040b0002 (N 508400 0x4290f0007a1060b L L) (N 508402 0x20000 L L))) (N 508434 0x6000a000e0000 (N 508432 0x6b00b000fb006a1 (N 508431 0xbb000000b800b80 L L) (N 508433 0x2b060006ab000a L L)) (N 508464 0x6b00b000fb007b0 (N 508463 0x910000001000b80 L L) (N 508465 0x84290f0006b1042b L L))))) (N 509488 0xb00000008000900 (N 509392 0x6000a000f000200 (N 508498 0x6f06a924eb000e (N 508496 0xfb009000bb00fb0 (N 508495 0x100000000000900 (N 508467 0x20000 L L) L) (N 508497 0x6b10b000fb006a9 L L)) (N 508529 0x6b00b000fb007b0 (N 508528 0xb90000009100bb0 L L) (N 508560 0x100000000000910 L L))) (N 509425 0x6080e000e000000 (N 509423 0x900000000000900 (N 509393 0x2000000 L L) (N 509424 0xf0009000b000e00 L L)) (N 509457 0x6000b000f000600 (N 509456 0xb00000009000b00 L L) (N 509458 0x2020006080000 L L)))) (N 510448 0x900000000000800 (N 509521 0xb0001000b000f00 (N 509490 0x40a0e0006080000 (N 509489 0xf000b000f000e00 L L) (N 509520 0x900000000000800 L L)) (N 510384 0xa0000000a000000 (N 509522 0x6290b000f800608 L L) (N 510416 0xa00000008000000 L L))) (N 510513 0x900000001000a00 (N 510481 0xb00000009000a00 (N 510449 0xe0008000a000000 L L) (N 510482 0x20000000a000000 L L)) (N 510545 0x100 (N 510514 0x6000a000e000000 L L) (N 511473 0x800000000000000 L L)))))) (N 540143 0xf06196f1b4f0f06d (N 539151 0x6040b0f0f0406040 (N 538224 0x404000000000 (N 538160 0x400400000000 (N 538158 0x4000000000 (N 538127 0x604040000000 (N 537167 0x400000000000 L L) L) (N 538159 0x4000b04040004000 L L)) (N 538192 0x400000000000 (N 538191 0x104000004000 L L) (N 538223 0x4000000000 L L))) (N 539088 0x400600040000 (N 538256 0x4000000000 (N 538225 0x400400000000 L L) (N 538257 0x400000000000 L L)) (N 539120 0x600640040000 (N 539119 0x6004b06df0406004 L L) (N 539150 0x47000401050 L L)))) (N 539216 0x4000b07040404040 (N 539183 0x504094f01040f040 (N 539153 0x400000000 (N 539152 0x606740440004 L L) (N 539182 0x1000000040 L L)) (N 539185 0x600640040000 (N 539184 0x4000f06140404004 L L) (N 539215 0x47000401040 L L))) (N 539249 0x4000f06140404004 (N 539247 0x1000000040 (N 539217 0x604640040000 L L) (N 539248 0x404090f000404040 L L)) (N 540112 0x6600e600e0000 (N 539280 0x5000000040 L L) (N 540142 0x14f00fb004f094f0 L L))))) (N 540272 0x105004b0005090f0 (N 540208 0x706194f0b0f0f069 (N 540176 0x6067b0e9f0e9600e (N 540174 0x700190009004e0 (N 540145 0x200660060000 (N 540144 0x6006b06ff06f6006 L L) L) (N 540175 0xb0f006f094f0b0e0 L L)) (N 540206 0x10000000000090 (N 540177 0x4600e60060000 L L) (N 540207 0x14500fb0047094f0 L L))) (N 540240 0xb07004f090d0b0e0 (N 540210 0x600640040000 (N 540209 0x4004f06f70676006 L L) (N 540239 0x40059000100470 L L)) (N 540242 0x600640040000 (N 540241 0x6044b0edf0616006 L L) (N 540271 0x10 L L)))) (N 541167 0x96f00fb00ff096e1 (N 541135 0xb0e106b096f0a069 (N 541104 0x2006000ba00f0006 (N 540273 0x7040b0f0f070f061 L L) (N 541105 0x200040000 L L)) (N 541137 0x600060000 (N 541136 0x6006a02be06f0006 L L) (N 541166 0x5b0090001900fa0 L L))) (N 541198 0x10000000000190 (N 541169 0x2006200fe00f0006 (N 541168 0xf06f96a9b4e9e00f L L) (N 541170 0x200040000 L L)) (N 541200 0xb06106b094f0a069 (N 541199 0x6700bb00ff006f0 L L) (N 541201 0x6006a06be06f0006 L L)))))))) (N 574992 0xb06006f094f0b061 (N 571886 0x104000004000 (N 543152 0x6000b000f000600 (N 542191 0xfb009000ba00f90 (N 542127 0x6a90b000fa00609 (N 541263 0x10010000000590 (N 541233 0xf06f94a9b0e9e00f (N 541232 0x94f00fb004f094e0 (N 541231 0x5b0091001900fe0 L L) L) (N 541234 0x4006a00f600e0004 L L)) (N 541265 0xb06106f1b4f0a06d (N 541264 0x4f00fb004f004f0 L L) (N 541296 0x4f00b90049004e0 L L))) (N 542159 0x6b00b000f9006a0 (N 542129 0x20000 (N 542128 0xa0600040b0002 L L) (N 542158 0xb90000009000b80 L L)) (N 542161 0x6000a000e0000 (N 542160 0xa02b060086a9000a L L) (N 542190 0x900000000000900 L L)))) (N 542255 0x190000000000990 (N 542223 0xbb0000009900ba0 (N 542193 0x200e0609842b0006 (N 542192 0x94a90f0006b08429 L L) (N 542194 0x200060000 L L)) (N 542225 0xa06b06a0a4e9000a (N 542224 0x6b00b000fb006a0 L L) (N 542226 0x6000a000e0000 L L))) (N 542287 0x100 (N 542257 0xb4690f9096b0a469 (N 542256 0x6b00b000fb006b0 L L) (N 542258 0x200e042ba06f0006 L L)) (N 543120 0x20006000000 (N 542288 0xfb0090009900fa0 L L) (N 543151 0xb0000000b000b00 L L))))) (N 544144 0x20000000a000000 (N 543247 0x100000000000800 (N 543215 0xb00000009000b00 (N 543184 0x6000b000f000600 (N 543183 0xb0000000b000b00 (N 543153 0x20004000000 L L) L) (N 543185 0xa0600060a0000 L L)) (N 543217 0x60b0f000f09060a (N 543216 0x70009000b000f00 L L) (N 543218 0x20200040a0000 L L))) (N 543280 0xb00000009000b00 (N 543249 0x6a10b000f800608 (N 543248 0xb0000000b000b00 L L) (N 543250 0xa0600060a0000 L L)) (N 543312 0x900000000000900 (N 543281 0x79009000b000f80 L L) (N 544143 0xb00000009000a00 L L)))) (N 544242 0x20006000000 (N 544208 0xb00000009000a00 (N 544176 0xa0000000b000200 (N 544175 0x900000000000900 L L) (N 544177 0x2000000 L L)) (N 544240 0x900000000000900 (N 544209 0x6000a000e000000 L L) (N 544241 0xe0009000b000600 L L))) (N 545266 0x20000000a000000 (N 545233 0x20000000a000000 (N 544273 0xb0000000b000a00 L L) (N 545265 0xb00000009000a00 L L)) (N 570927 0x400000000000 (N 545297 0x100000000000800 L L) (N 571855 0x400000000 L L)))))) (N 573935 0xf06096f094f0f061 (N 572945 0x400000000 (N 572880 0x600040000 (N 571984 0x400000000000 (N 571951 0x504000004000 (N 571919 0x604040000000 (N 571887 0x600440000000 L L) L) (N 571952 0x400000000000 L L)) (N 572878 0x4040b0f050406040 (N 572016 0x404000000000 L L) (N 572879 0x4606f40440004 L L))) (N 572912 0x600640040000 (N 572910 0x4014f000405040 (N 572909 0x1000000040 L L) (N 572911 0x4000f06150406004 L L)) (N 572943 0x4040b0f050406040 (N 572942 0x7000400040 L L) (N 572944 0x606740440004 L L)))) (N 573871 0x6006b06bf06d6006 (N 572977 0x400400000000 (N 572975 0x145000005040 (N 572974 0x1000000040 L L) (N 572976 0x706140404004 L L)) (N 573008 0x4000b07040404040 (N 573007 0x4000000000 L L) (N 573840 0x600060000 L L))) (N 573904 0x4606f60670006 (N 573902 0x90f006f014f0b0f0 (N 573872 0x600660060000 L L) (N 573903 0x6061b0f1f0f1606f L L)) (N 573933 0x10 (N 573905 0x600040000 L L) (N 573934 0x5005b0007014f0 L L))))) (N 574894 0x4f00bb007f006f0 (N 573999 0x4005b000401450 (N 573968 0x6040b0f1f0716067 (N 573966 0x1000100070 (N 573937 0x600640040000 (N 573936 0x4004f06f70676006 L L) L) (N 573967 0x101006701450b0f0 L L)) (N 573970 0x400000000 (N 573969 0x606760440004 L L) (N 573998 0x10 L L))) (N 574032 0x104004f01050b070 (N 574001 0x4004f06f60444004 (N 574000 0x604094f090707061 L L) (N 574031 0x1000000040 L L)) (N 574863 0xe00f846bb06f200e (N 574832 0x600060000 L L) (N 574864 0x4000e20060000 L L)))) (N 574929 0x620060000 (N 574925 0x110 (N 574896 0x6006a06be04f0006 (N 574895 0xb06d06b9b4f1a06f L L) (N 574897 0x600060000 L L)) (N 574927 0xb0e006f094f0b061 (N 574926 0x4600b9005b00670 L L) (N 574928 0x6006a06bf06f2006 L L))) (N 574961 0x6006e04fe00f0006 (N 574959 0x94f00fb005f096f0 (N 574958 0x4900900001005b0 L L) (N 574960 0xf06d96f9b4e1e04f L L)) (N 574990 0x10 (N 574962 0x600040000 L L) (N 574991 0x4700bb005f006f0 L L))))))) (N 606704 0x400400000000 (N 576975 0xb8000000b000b00 (N 575954 0x200060000 (N 575918 0xfb009000bb00fb0 (N 575887 0x84690f8006b1042b (N 575024 0x90f007b004f094e0 (N 575023 0x500190001005f0 (N 574993 0x6006b06bf06f6006 L L) L) (N 575055 0x10 L L)) (N 575889 0x200060000 (N 575888 0x6040b002f0006 L L) (N 575917 0x100000000000900 L L))) (N 575950 0xb90000009100bb0 (N 575920 0xa04f06a9a46b000e (N 575919 0x6b10b000fb006a9 L L) (N 575921 0x6000a000e0000 L L)) (N 575952 0xa06b06b086f9006b (N 575951 0x6f00b800fb006b0 L L) (N 575953 0x6002b006f0006 L L)))) (N 576017 0xb06906b196f1a06f (N 575985 0xe00f862ba46f000e (N 575983 0xfb00b000fb00fb0 (N 575982 0x100000000000910 L L) (N 575984 0x94e10fb006f08469 L L)) (N 576015 0x190010001100fb0 (N 575986 0x4000e00060000 L L) (N 576016 0x6f00bb00ff006f0 L L))) (N 576942 0x900000000000800 (N 576048 0x6f00b900fb006f0 (N 576047 0x10000000000190 L L) (N 576913 0x20000 L L)) (N 576944 0x6290b000fa00608 (N 576943 0xf0009000b000f00 L L) (N 576945 0xa0600060a0000 L L))))) (N 605614 0x400000000000 (N 577968 0xf0009000b000e00 (N 577008 0x7b009000ba00f80 (N 576978 0x20000 (N 576977 0xa0600062b0002 (N 576976 0x6a00b000f900620 L L) L) (N 577007 0xb00000009000b00 L L)) (N 577039 0x100000000000900 (N 577009 0x842b0f0007a9060a L L) (N 577040 0xba000000b900b20 L L))) (N 578002 0x2000000 (N 578000 0xb00000009000b00 (N 577969 0x6000a000e000000 L L) (N 578001 0x6000a000f000200 L L)) (N 578033 0xf000b000f000e00 (N 578032 0x900000000000900 L L) (N 579025 0xa0000000a000000 L L)))) (N 606638 0x4000b06040404000 (N 605678 0x4000000000 (N 605646 0x404000000000 (N 605645 0x4000000000 L L) (N 605647 0x400000000 L L)) (N 605711 0x404000000000 (N 605679 0x400000000000 L L) (N 606607 0x400600040000 L L))) (N 606671 0x606140400004 (N 606669 0x1000000040 (N 606639 0x600640040000 L L) (N 606670 0x404090f000404040 L L)) (N 606702 0x5000000040 (N 606672 0x400000000 L L) (N 606703 0x4000f06040404000 L L)))))) (N 608752 0x706194f1b0f0f06d (N 607727 0x504094f01070f060 (N 607663 0x6004b06df0616006 (N 607631 0x4004f06f60674006 (N 606767 0x4000000000 (N 606736 0x604040000000 (N 606735 0x101000004040 L L) L) (N 606768 0x604040000000 L L)) (N 607661 0x40059000100470 (N 607632 0x400600040000 L L) (N 607662 0xb06004f090d0b060 L L))) (N 607695 0x6040b0f0f0706061 (N 607693 0x10 (N 607664 0x600640040000 L L) (N 607694 0x10100470005090f0 L L)) (N 607697 0x400000000 (N 607696 0x606760440004 L L) (N 607726 0x40049000000050 L L)))) (N 608688 0x6006b06ff06f6006 (N 607760 0x4000b07070406040 (N 607729 0x600640040000 (N 607728 0x4004f06d60404004 L L) (N 607759 0x47000501070 L L)) (N 608686 0x4f00fb004f014f0 (N 607791 0x5000000050 L L) (N 608687 0xb06106f1b4f0b06d L L))) (N 608720 0x6046b0ebf06d6006 (N 608718 0x4600b9004900460 (N 608689 0x200640060000 L L) (N 608719 0xb0f006f094f0b0e0 L L)) (N 608750 0x10010000000490 (N 608721 0x600660060000 L L) (N 608751 0x94f00fb004f094f0 L L))))) (N 639438 0x404000000000 (N 609774 0x100 (N 609742 0x190000001000b90 (N 608783 0x60019000900470 (N 608753 0x6006f06ff06f6006 L L) (N 609713 0x6000e200e0000 L L)) (N 609744 0xb0e906b096f1a06b (N 609743 0x6f00b900fb006f0 L L) (N 609745 0x6006a02be06f0006 L L))) (N 610767 0xbb0000009800b80 (N 609776 0x94f00fb006f094e1 (N 609775 0x5b00b0007900eb0 L L) (N 609807 0x90010001000790 L L)) (N 610799 0x980000001000b00 (N 610768 0x6b00b000f9006a0 L L) (N 639406 0x400000000000 L L)))) (N 641486 0x46000401010 (N 640463 0x604040000000 (N 640431 0x600440000000 (N 639471 0x400000000000 L L) (N 640462 0x101000004040 L L)) (N 640495 0x504000004000 (N 640494 0x4000000000 L L) (N 640496 0x400400000000 L L))) (N 641519 0x404094f000405040 (N 641488 0x604640040000 (N 641487 0x4040b0f050406040 L L) (N 641518 0x1000000040 L L)) (N 642542 0x10 (N 642512 0x6044b0e9f0616006 L L) (N 642543 0x105005b0007094f0 L L)))))))))

def z1Tree : NatTree :=
  (N 541168 0x2022000090892002 (N 509458 0x2000000080000 (N 508434 0x2000000080000 (N 508401 0x2000000080000 (N 507409 0x4000800000000 (N 506449 0x40008000000000 L L) (N 507472 0x80000000000000 L L)) (N 508433 0x2b000000880008 (N 508432 0x4b0080000800080 L L) L)) (N 508496 0x10000000000080 (N 508465 0x20000000900020 (N 508464 0x30000000800080 L L) L) (N 509456 0xb00000008000800 (N 509425 0x20002000c000000 L L) L))) (N 540176 0x606790898088400c (N 540144 0x2002000080080000 (N 539183 0x40008000000000 (N 539153 0x400000000 L L) (N 539216 0x5000000040 L L)) (N 540175 0x1030000000808080 (N 540145 0x200040000 L L) L)) (N 540208 0x6100f000d00068 (N 540207 0x50008000000080 (N 540206 0x10000000000080 L L) L) (N 540240 0x30003000d000e0 (N 540239 0x40009000000040 L L) L)))) (N 572911 0x10002000 (N 542193 0x2000000080000000 (N 541201 0x2000000090002 (N 541199 0x2100110080004d0 (N 541169 0x20002000e0030002 L L) (N 541200 0xb06106b094f0a069 L L)) (N 542192 0x20004000000 (N 541231 0x300010009000e0 L L) L)) (N 543184 0x2000000 (N 542224 0x20003000d000600 (N 542223 0x320000009900b20 L L) L) (N 571951 0x4000000000 (N 543215 0x1000200 L L) L))) (N 573937 0x200040000000 (N 572974 0x1000000040 (N 572943 0x302050406000 (N 572912 0x200040000000 L L) L) (N 573936 0x10002000 (N 573935 0x10002000 L L) L)) (N 574929 0x20000000 (N 573968 0x6000900080004000 (N 573967 0x100002001400b000 L L) L) (N 574992 0x300000009000b000 (N 574960 0x20000000b0002000 L L) L)))))

def rbTree : NatTree :=
  (N 567488823793 0x20000000 (N 566415049265 0x900000000000000000000000000000000000000000000000000000 (N 533163721231 0x10000000000000000000000000000000000000000000000000000000 (N 533130167824 0x10000000000000000000000000000000000000000000000090000000 (N 533097660944 0x40000000000000000000 (N 532123503087 0x1000000000000000000000000000000000000000000000000000000 (N 532089980369 0x20000000000000000000000000000000000000000000000000000000 (N 532089947633 0x80000000000000000000000000000000000000000000000000000000 (N 531050809808 0x2000000000000000000000000000000000000000000000000000000 L L) (N 532089979377 0x40000000000000000000000000000000000000000000000000000000 L L)) (N 532123502064 0x4000000000000000000000000000000000000000000000000000000 (N 532089980400 0x10000000000000000000000000000000000000000000000000000000 L L) (N 532123503056 0x2000000000000000000000000000000000000000000000000000000 L L))) (N 532123534832 0xb000000000000000000000000000000000000000 (N 532123534801 0x2000000000000000000000000000000000000000 (N 532123533808 0x10000000000000000000000000000000000000000000000000000000 L L) (N 532123534831 0x1000000000000000000000000000000000000000000000000000000 L L)) (N 533097628208 0xa0000000000000000000000000000000000000000000000000 (N 533097628176 0x20000000000000000000000000000000000000000000000000 L L) L))) (N 533130134033 0x90000000000000000000000000000000000000000000000000000 (N 533130133040 0x400000000000000000000000000000000000000000000000000000 (N 533130101266 0x80000000000000000000000000000000000000000000000000000 (N 533130101265 0x80000000000000000000000000000000000000000000000000000 L L) (N 533130102290 0x80000000000000000000000000000000000000000000000000000 L L)) (N 533130134032 0x80200000000000000000000000000000000000000000000000000000 (N 533130134001 0x20000000000000000000000000000000000000000000000000000000 L L) L)) (N 533130165806 0x1000000000000000000000000000000000000000000000000000000000 (N 533130135025 0x20000000000000000000000000000000000000000000000000000000000 (N 533130134063 0x900000000000000000000000000000000000000000000000000000 L L) (N 533130165775 0x2000000000000000000000000000000000000000000000000000000000 L L)) (N 533130166800 0x200000000000000000000000000000000000c0000000 (N 533130166799 0x20010000000000000000000000000000000000000000000000000000000 L L) L)))) (N 533131216368 0x200000000000000000002000 (N 533131182607 0x100010000000000000000000000000000000000000000000000000 (N 533131181584 0x800000000000000000000000000000000000000000000000000000 (N 533131149841 0x800008000000000000000000000000000000000000000000000000 (N 533131149840 0x80000000000000000000000000000000000000000000000000 L L) (N 533131149872 0x800000000000000000000000000000000000000000000000000000 L L)) (N 533131182576 0x200000000000000000000000000000000000000000000000000000 (N 533131181616 0x400000000000000000000000000000000000000000000000000000 L L) (N 533131182577 0x2000000000000000000000000000000000000000000000000 L L))) (N 533131215344 0x2000000000000000000000000000000000000000000000002000 (N 533131182639 0x900000000000000000000000000000000000000000000000000000 (N 533131182608 0xf00001000000000000000000000000000000000000000000000000 L L) (N 533131183601 0x800000000000000000000000 L L)) (N 533131215375 0x2000000000000000000000000000000000000000000000008000 (N 533131215345 0x400000000000000000000000 L L) L))) (N 533163688433 0x800b0000000000000000000000000000000000000000000080000000 (N 533163655697 0x800000000000000000000000000000000000000000000000000000 (N 533132231183 0x10000000000000000000000000000000000000000000000000 (N 533132198416 0x80000000000000000000000000000000000000000000000000 L L) (N 533132233199 0x200000000000000000000000000000000000000000000000000 L L)) (N 533163687472 0x400000000000000000000000000000000000000000000000000000 (N 533163655728 0x800000000000000000000000000000000000000000000000000000 L L) L)) (N 533163720207 0x10000000000000000000000000000000000000000000000000000000 (N 533163688495 0x100000000000000000000000000000000000000000000000000000 (N 533163688464 0x600000000000000000000000000000000000000000000000000000 L L) (N 533163689457 0x80000000000000000000000000000000800000000000000080000000 L L)) (N 533163721201 0x40000000000000000000000000000000400000000000000040000000 (N 533163720208 0x40000000000000000000000000000000000000000000000000000 L L) L))))) (N 534203875856 0xb00000000000000000000000000000000000000000000000b000000000 (N 534171370000 0x20000000000000000000000000000006b0000000000000000000000000 (N 533164738063 0x900000000000000000000000000000000000000000000000900000 (N 533164737008 0x200000000000000000000000000000000000000000000000000000 (N 533163722224 0x10000000000000000000000000000000b00000000000000030000000 (N 533163722193 0x20000000000000000000000000000000200000000000000020000000 L L) (N 533164736015 0x800000000000000000000000000000000000000000000000800000 L L)) (N 533164737039 0x400000000000000000000000000000000000000000000000000000 (N 533164737009 0x100000000000000000000 L L) (N 533164737040 0xf00000 L L))) (N 534171368976 0x8080000000000000000000000000 (N 533164769776 0x100000000000000000000000 (N 533164768783 0x400000 L L) (N 534171338225 0x200000000000000000000000000 L L)) (N 534171369969 0x2000000000000000000000000000 (N 534171369008 0xf000000000000000900000000000000080000000000000000000000000 L L) L))) (N 534171402767 0x200000000000000000000000000 (N 534171401743 0x1000000000000000000000000000 (N 534171370032 0xb000000000000000b000000000000000b0000000000000000000000000 (N 534171370031 0x1000000000000000000000000000000010000000000000000000000000 L L) (N 534171370992 0x200000000000000000000000000 L L)) (N 534171402737 0x2000000000000000000000000000 (N 534171401744 0x2000000000000000000000000000 L L) L)) (N 534203875825 0x200200000000000000000000000000000000000000000000200200000000 (N 534203874801 0x200200000000000000000000000000000000000000000000000000000000 (N 534171402768 0xb000000000000000000000000000 L L) (N 534203874832 0x8000000000000000000000000000000000000000000000008000000000 L L)) (N 534203875855 0x2000000000000000000000000000000000000000000000000000000000 (N 534203875826 0x200000000000000000000000000000002000000000000000200000000 L L) L)))) (N 535245143598 0x10000000000000000000000000 (N 534205973007 0x10000000000000000000000000000000000000000000000000 (N 534203907630 0x1000000000000000000000000000000000000000000000001000000000 (N 534203907599 0x202000000000000000000000000000000000000000000000202000000000 (N 534203875887 0x1000000000000000000000000000000000000000000000001000000000 L L) (N 534203907600 0x100000000000000000000000000000001000000000000000100000000 L L)) (N 534205940240 0x80000000000000000000000000000000000000000000000000 (N 534203908593 0x2000000000000000000000000000 L L) L)) (N 535245111825 0xa0000000000000000000000000000000a000000000000000000000000000 (N 535245110832 0xd000000000000000000000000000000090000000000000000000000000 (N 535245110800 0x8000000000000000000000000000 L L) (N 535245111793 0x2000000000000000000000000000 L L)) (N 535245143567 0x2000000000000000000000000000 (N 535245111855 0x10000000000000000000000000 L L) L))) (N 566382576176 0x20000000000020000000000000000000000000000000000000000000000000 (N 565409499631 0x100000000000000000000000000000000000000 (N 565409498608 0x400000000000000000000000000000000000000 (N 565343438351 0x80000000000000000000000000000000000 L L) (N 565409499600 0x200000000000000000000000000000002000000 L L)) (N 566382575184 0x10000000000000000000000000000000000000000000000000000000000000 (N 565409531375 0x100000000000000000000000000000000000000 L L) L)) (N 566383624751 0x1000000000000000000000000000000000000000000000 (N 566383592976 0x8000000000008000000000000000000 (N 566382576207 0x10000000000090000000000000000000000000000000000000000000000000 L L) (N 566383624720 0x2000000000002000000000000000000000000000000000 L L)) (N 566383625744 0x6000000000006000000000000000000 (N 566383624752 0xb00000000000a000000000000000000000000000000000 L L) L)))))) (N 566449717745 0x4000000000000000400000000000000000000000 (N 566448636401 0xb0000000000000000000000000000000000000000000000000000 (N 566416130608 0x400000000000000000000000000000000000000000000000000000 (N 566416129552 0x4000000080000c000000008000000800000000000000000000000000000000 (N 566416097809 0x800000000000000000000000000000000000000000000000000000 (N 566415114768 0x800000000000000090000000 (N 566415082001 0x90000000000000000000000000000000000000000000000000000 L L) (N 566415115792 0xb0000000900000000000000000000000 L L)) (N 566416098832 0x9000000000000000000000000000000000000000000000000000000 (N 566416098801 0x200000002000000000000000000000000000000000000000000000000000000 L L) (N 566416099825 0x200000000000000000000000000000000000000000000000000000000000000 L L))) (N 566416130575 0x10000000000010000000000000000000000000000000000000000000000000 (N 566416130544 0x20000000000002000000000000000000000000000000000000000000000000 (N 566416129584 0x800000000000000000000000000000000000000000000000000000 L L) (N 566416130545 0x2000000000000000000000000000000000000000000000000 L L)) (N 566416130607 0x9000c0000000000000000000000000000000000000000000000000 (N 566416130576 0x20000000b00029000000000000000000000000000000000000000000000000 L L) L))) (N 566416163313 0x400000000000000000000000 (N 566416162319 0x1000200000000000000000000000000000000000 (N 566416131599 0x200000000000200000000000000000000000000000000000000000000000000 (N 566416131569 0x200000000000000000000000800000000000000000000000 L L) (N 566416131600 0x1000000000000000000000000000000000000000000000000000000 L L)) (N 566416163312 0x200000000000000000000000000000002000 (N 566416162320 0x4000000000000000000000000000000000000000000000000 L L) L)) (N 566416164367 0x1000000000000000000000000000000010000000000000000000000 (N 566416163344 0x200000000000200040000000400040000000000000004000 (N 566416163343 0x200000000000000080000000000000000000 L L) (N 566416164336 0x2000 L L)) (N 566447619600 0x40000000000000000000000000000000000000000000000000000 (N 566417180175 0xb00000000000000000000000000000000000000000000000000 L L) L)))) (N 566449684016 0x40000000000000000000000000000000000000 (N 566448670192 0x20000000 (N 566448668176 0x40000000000000000000000000000000000000000000000000000 (N 566448636431 0x8000000000000000000000000000000000000000000000000000000 (N 566448636402 0x40000000000000000000000000000000000000000000000000000 L L) (N 566448637425 0x80000000 L L)) (N 566448669200 0x40000000 (N 566448669169 0x40000000 L L) L)) (N 566449653233 0xe00000000000000080000000000000008000000000000000c000000 (N 566449652241 0x80000000000000000000000000000000000000 (N 566449652240 0x80000000000000000000000000000000000000 L L) (N 566449652272 0x80000000000000000000000000000000000000 L L)) (N 566449683984 0x800000000000000000000000000000000000000000000000000000 (N 566449654257 0xa00000000000000080000000000000000000000000000000a000000 L L) L))) (N 566449686001 0x8000000000000000800000000000000000000000 (N 566449685008 0xf00000000000000020000000000000000000000000000000200000 (N 566449684977 0x8009000000000000800100000000000000000000 (N 566449684976 0x200000000000000000000000000000000000000000000000000000 L L) (N 566449685007 0x900000000000000000000000000000000000000000000000000000 L L)) (N 566449686000 0x2000000000000000000000000000000040000000000000002000000 (N 566449685039 0x90000000000000000000000000000000000000 L L) L)) (N 566449716751 0x400000000000001000000000000000000000000000000000400000 (N 566449686992 0x20000000000000000000000 (N 566449686031 0x900000000000000000000000000000000000000 L L) (N 566449687023 0x10000000000000000000000 L L)) (N 566449717744 0x100000000000000000000000 (N 566449716752 0x4000000000000000000000000000000000000 L L) L))))) (N 567457334769 0x2000000000000000000000000000000 (N 566483239408 0x90800000 (N 566482191857 0x8000000000000000000000000000000000000000 (N 566450733583 0x40000000000000000000000000000000000000 (N 566449718768 0x2000 (N 566449717775 0x4000000000000001400000000000000040000000000000004000000 L L) (N 566450733552 0x20000000000000000000000000000000000000 L L)) (N 566482190833 0x1000000000000000000000000000000000000 (N 566450734576 0x200000000000000020000000000000000000000 L L) (N 566482191856 0x6000000000000000000000000000000000000000000000004000000 L L))) (N 566482223631 0x1000000000000000000000000000000000000000 (N 566482192879 0x1000000000000000000000000000000000000000000000001000000 (N 566482192848 0x2000000000000000000000000000000000000000000000002000000 L L) (N 566482223600 0x1000000000000000000000000000000000000000 L L)) (N 566483238384 0x80000000 (N 566482224624 0x2000000000000000000000000000000000000000 L L) L))) (N 567456317008 0x10000000100000000000000000000000000000000000000010000000000000 (N 567456316944 0x800000080000000000000000 (N 567456285201 0x8000000000000000000000 (N 566483271151 0x10000000 L L) (N 567456285233 0x8000000000000000000000 L L)) (N 567456316977 0x4000000000000000000000 (N 567456316976 0x8000000000000000000000 L L) L)) (N 567457333777 0x80000000000000000 (N 567456349711 0x100020000000000000000000 (N 567456317999 0x800000008000000000000000000000 L L) (N 567457333776 0x800000000000000000000000000000 L L)) (N 567457333809 0x20 (N 567457333808 0x90000000000080000000000000000000000000000000800000000000000080 L L) L)))) (N 567457398318 0x400000000000000000 (N 567457366513 0x20000000000000020000000000000000 (N 567457365551 0x80000000000000000000000000000000800000000000000080 (N 567457335793 0x2000000000000000000000000000000 (N 567457334800 0x9000000000009000000000000000000 L L) (N 567457365520 0x80000000000000000 L L)) (N 567457365583 0x40 (N 567457365552 0x60000000000040000000000000000000000000000000000000000000000060 L L) L)) (N 567457367537 0x20000000000000000000000000000000 (N 567457366544 0x90000000000080090000000000000000 (N 567457366543 0x100000000000000000000000000000 L L) (N 567457366575 0x20000000000020002000000000002000000000000000c00000000000000060 L L)) (N 567457398288 0x40000000000000000 (N 567457367567 0x1000000000000000000000000000000 L L) L))) (N 567488791089 0x80000000000000000000000000000000000000 (N 567458415119 0x2000000000000000000 (N 567458383376 0xb000000000000000000 (N 567457399311 0x10000000000000000000000000000000 L L) (N 567458414127 0x8000000000000000000000000000000000 L L)) (N 567488791058 0x80000 (N 567488791057 0x880000 L L) L)) (N 567488822831 0x8000000000000000000000000000000000000000000000000000000000 (N 567488792082 0x80000 (N 567488792080 0x80000000000000000000000 L L) (N 567488822800 0x80080000 L L)) (N 567488822833 0x40000000000000000000000000000000000000 (N 567488822832 0x800000000000000000000000000000000000000000000000800000 L L) L))))))) (N 568563644943 0x20000000000000000000000000000000000000000000 (N 567522378255 0x100000000000000000000000000000000000000000000008800000 (N 567489872431 0x90000000000000009000000000000000000000 (N 567488856592 0xb000000000000000000000000000 (N 567488855567 0x2000000000000000000000000000000000000000000000002010000000 (N 567488823855 0x1000100000000000000000000000000000000000000000000000800000 (N 567488823824 0x2000200000000000000000000000000400040000000000000080000000 (N 567488823794 0x2000000000000000000000000 L L) (N 567488823825 0x400000000000000010000 L L)) (N 567488824817 0x200000000000000000000000000 (N 567488823856 0xb000f0000000000000000000000000000000000000 L L) (N 567488854575 0x4000000000000000000000000000000000000000000000000000000000 L L))) (N 567488855600 0x10000000000000001000000000000000000000000 (N 567488855598 0x1000000000000000000000000000000000000000000000001000000000 (N 567488855568 0x2003000000000000000000000000 L L) (N 567488855599 0x1000000000000000000000000000000000000000000000001000000000 L L)) (N 567488856591 0x200000000000000000010000000 (N 567488856561 0x2000000000000000000000000000 L L) L))) (N 567489840656 0x9000000000000000000000000000000090000000000000009000000 (N 567489839664 0x80000000000000008000000000000000000000 (N 567489839632 0x80000000000000000000000000000000000000008000000000000000000000 (N 567489839601 0x800000000000000000000 L L) (N 567489839633 0x800000000000000080000000000000008000000000000000800008 L L)) (N 567489840625 0x20000000000020000000000000002000a0000000000000002000000 (N 567489839665 0x100000000000000010000000000000001000000000000000100000 L L) L)) (N 567489872369 0x2002000000000002000000000000000000000000000000002000000000000002 (N 567489871376 0x800008000000000000000000000000808800000000000000800008 (N 567489871345 0x400400000000000000000000 L L) (N 567489871408 0x80000000000000008000000000000000d000000000000000800000 L L)) (N 567489872400 0xb061000004f00009000006b090f00000b001060094f00000b060000004f0a009 (N 567489872399 0x10000000000000000002200000000000000000088000000000000000000000 L L) L)))) (N 567490952687 0x20000000000000000000 (N 567489905167 0x1000000000000000000002000000000000000200000000000000000000002000 (N 567489904143 0x200000000000000000504000000000000000002000 (N 567489873393 0x2000000000000000000000000000000020000000000000002000000000000000 (N 567489873392 0x2000000000000000000000000000000000000000000 L L) (N 567489873423 0x90000000000000000000000 L L)) (N 567489904174 0x100000000000000000000000000000000000000000 (N 567489904144 0x4000000000000000000000000000000000000000000000004 L L) L)) (N 567490919951 0x80000000000000000000000000000000000000000000000080 (N 567490888208 0x80000000000000000000000000000000000000000000000080 (N 567489905168 0x60000000000000000000000000000000 L L) (N 567490890225 0xa0000000000000000000000000000000a000000000000000000000000000000 L L)) (N 567490921007 0xe0000000000000000000000000000000000000000000000040 (N 567490920975 0x2000000000000000000000000000000010 L L) L))) (N 567522346512 0x9000000 (N 567522345489 0x800000000000000000000000000000000000000000000000800000 (N 567490952750 0x4000000000000000000000000000000040 (N 567490952719 0x200000000000000020000000000000000000 L L) (N 567522345488 0x800000000000000000000000000000000000000000000000800000 L L)) (N 567522346481 0xa000000 (N 567522345520 0x800000 L L) L)) (N 567522377264 0x400000000000000000000000000000000000000000000000400000 (N 567522377201 0x40000000 (N 567522347505 0x2000000 L L) (N 567522377232 0x880000000000000008000000000000000000000000000000800000 L L)) (N 567522378225 0x20000000000000003000000000000c00d00000000000000000000 (N 567522378224 0x20200000000000000000000000000000000000000000000000000000 L L) L))))) (N 568530060784 0x200000000000000000000000000 (N 567523426831 0x4400000000000000040000000000000044000000000000004400000 (N 567522410992 0x100000000000000000000000 (N 567522379248 0x2000000 (N 567522378257 0x80000000000000009000000000000000800000000000000000000 (N 567522378256 0x600000000000000000000000000000000000000000000000600000 L L) (N 567522378287 0x900000000000000000000000000000000000000000000000900000 L L)) (N 567522409999 0x400000000000000050400000 (N 567522379279 0x9000000 L L) (N 567522410000 0x40000000000000004000000000000000400000000000000000000 L L))) (N 567523425776 0x800800000000000000000000 (N 567523394033 0x80000000000000000000000000000000800000000000000000000 (N 567522411023 0x100000000000000010000000 L L) (N 567523395057 0xe0000000000000000000000000000000e000000000000000e000000 L L)) (N 567523425808 0x80000000000000000000000000000000000000 (N 567523425777 0x40040000000000000000000000000000400400000000000040000000 L L) L))) (N 568530028017 0x200000000000000000000000000 (N 567555964431 0x40000000 (N 567523458575 0x10000000000000001000000000000000100000000000000010000000 (N 567523458574 0x4000000000000000000000 L L) (N 567555931632 0x80000000000000000000000000000000000000000000080080000 L L)) (N 568530026064 0x800000000000000000000000000000000000000000 (N 567555965455 0x10000000 L L) L)) (N 568530058831 0x900000000000000080000000000000000000000000 (N 568530058800 0x200000000000000090000000000000000000000000 (N 568530057808 0x400000000000000000000000000000000000000000 L L) (N 568530058801 0x60000000000000000000000000 L L)) (N 568530059823 0x10000000000000000000000000 (N 568530059792 0x400000000000000000000000000 L L) L)))) (N 568531141135 0x10000000000000000000000000000000 (N 568531107375 0x10000000000000000000000000000000000000000000000000000000000000 (N 568531075601 0x20000000000000000000000000000000000000000000000000000000000000 (N 568531074608 0x80000000000000000000000000000000000000000000000000000000000000 (N 568530091566 0x10000000000000000000000000 L L) (N 568531075600 0x800000000000000000000000000 L L)) (N 568531107344 0x20000000000000000000000000000040000000000000000000000000000000 (N 568531075632 0xb0000000000000000000000000000000000000000000000000000000000000 L L) L)) (N 568531108367 0x200000000000000000000000000 (N 568531107407 0x40000000000000000000000000000000000000000000000000000000000000 (N 568531107376 0x60000000000000000000000000000000000000000000000000000000000000 L L) (N 568531108337 0x20000000000000000000000000000000 L L)) (N 568531109361 0x20000000000000000000000000000000 (N 568531108368 0xb0000000000000000000000000000000 L L) L))) (N 568562565648 0x2000000000000000000000000000000000000000000000002000000000 (N 568562564625 0x800000000000000000000000000000008000000000000000800000000 (N 568562563601 0x400000000000000000000000000000000000000000000000000000000 (N 568562532913 0x900000000000000000000000000000000000000000000000900000 L L) (N 568562564624 0x8008000000000000000000000000 L L)) (N 568562565617 0x200000000000 (N 568562564656 0x4000000000000000000000000000000000000000000000004000000000 L L) L)) (N 568562597422 0x1000000000 (N 568562597391 0x2000400000000000202000000000 (N 568562565679 0x1000000000000000000000000000000000000000000000001000000000 L L) (N 568562597392 0x200000000000000000000000000002002000000000000000200000000 L L)) (N 568563613200 0x8000000000 (N 568563613169 0x20020000000000002002000000000000000000000000 L L) L)))))) (N 600807357968 0x4000000000000000000000000000000000000 (N 600774820399 0x3000000010000000000000000000000010000000000000 (N 600741265937 0x20000000000000000000000000000 (N 569602720274 0x8000000000000000000000000 (N 569570245200 0x50000000000000000000000000 (N 569570212433 0x80000000000000000000000000 (N 568563645998 0x1000000000000000100000000000000010000000000000001000000000 L L) (N 569570213456 0x80000000000000000000000000 L L)) (N 569570246223 0x90000000000000000000000000 (N 569570246192 0x20000000000000000000000000 L L) (N 569602719312 0x8000000000 L L))) (N 599701079568 0x4000000000000000000000000000000 (N 569602752048 0x2000000000 (N 569602751056 0x4000000000 L L) (N 569602752079 0x9000000000 L L)) (N 600741264976 0x10000000000000 (N 599734632975 0x800000000000000000000000000000000000000 L L) L))) (N 600774789617 0x2000000000000000000000000000000 (N 600774787633 0x10000000000000000000000000000000000000 (N 600774787600 0x80000000000000000000000 (N 600773771824 0x20000000000000000000000000000000000000 L L) (N 600774787632 0x80000000000000 L L)) (N 600774788624 0x9000000090000000000000000000000 (N 600774788593 0x200000000000000 L L) L)) (N 600774820367 0x90000000010000000000000 (N 600774819376 0x90000000000000000000000040000000000000 (N 600774819344 0x40000000000000040000000000000 L L) (N 600774820336 0x20000000000000020000000000000 L L)) (N 600774820369 0x60000000000000000000000000000 (N 600774820368 0x2000000020000000010000040000000020000000000000 L L) L)))) (N 600775868975 0xe000000000000000000000000000000000 (N 600775867920 0x800000000000000000000000000000000 (N 600775836208 0x8000000000000000000000000000000000 (N 600774820431 0x1000000000000000000000000000000000000000000000 (N 600774820400 0xf0000000000000 L L) (N 600774821391 0x2000000000000003000000010000000000000000000000 L L)) (N 600775837200 0xb00 (N 600775837169 0x2000000000000000000000000000000 L L) L)) (N 600775868913 0x200000000000000000000000000000000 (N 600775867951 0x8000000000000000000000000000000000 (N 600775867950 0x8000000000000000000000000000000000 L L) (N 600775867952 0x4000000000000000000000000000000000 L L)) (N 600775868944 0x900000000000000000000000000000000 (N 600775868943 0x2000000000002000000000000000200 L L) L))) (N 600807326193 0x2000000000000000000000000000000000000 (N 600807293456 0x8000000 (N 600775900688 0x400000000000000000000000000000000 (N 600775869967 0x200000000000b000000000000000000 L L) (N 600775900718 0x4000000000000000000000000000000000 L L)) (N 600807295473 0x2000000 (N 600807294480 0x9000000 L L) L)) (N 600807327216 0x2000000 (N 600807326224 0x4000000 (N 600807326223 0x9000000 L L) (N 600807326225 0x5000000000000000000000000000000000000 L L)) (N 600807327248 0xf000000 (N 600807327247 0x1000000 L L) L))))) (N 601848562223 0x30000000000000 (N 601817103888 0x2000000000000000000000000000000000000000000000 (N 601816055375 0x40000000000000 (N 601816023569 0x90000000000000000000000000000 (N 600809423375 0x600 (N 600808374799 0x9000000 L L) (N 601816022608 0x80000000000000 L L)) (N 601816055312 0x50000000000000000000000000000 (N 601816023601 0x20000000000000 L L) (N 601816055344 0x20000000000000 L L))) (N 601817072176 0xb000000000000000000000000000000000000000000000 (N 601817071152 0x8000000000000000000000000000000000000000000000 (N 601816056367 0x20000000000000 L L) (N 601817072145 0x2000000000000000000000000000000000000000000000 L L)) (N 601817073168 0x2000000000000000000000000000000 (N 601817073137 0x2000000000000000000000000000000 L L) L))) (N 601848530417 0x200000000000000000000000000 (N 601848529424 0x800000000000080000000000000 (N 601817103920 0x6000000000000000000000000000000000000000000000 (N 601817103919 0x1000000000000000000000000000000000000000000000 L L) (N 601817104911 0x2000000000000000000000000000000 L L)) (N 601848529456 0x80000000000000 (N 601848529425 0x1000000000000000000000000000000080000000000000000000000000000 L L) L)) (N 601848562161 0x2000000000000000 (N 601848561200 0xf00000000000000000000000000040000000000000 (N 601848561168 0x2000000000000000000000000000000040000000000000000000000000000 L L) (N 601848561231 0x40000000000000 L L)) (N 601848562192 0x10600000000008000000000000000 (N 601848562191 0x200000000000010000000000000 L L) L)))) (N 602857259568 0xb00000000000000000000000000000 (N 601849609743 0x30000000000000000000000000000000000000000000000010000000000000 (N 601849577969 0x200000000000000000000000000000000000000000000 (N 601848563185 0x2000000000000000 (N 601848562255 0x10000000000000 L L) (N 601848594959 0x1000000000000000 L L)) (N 601849578993 0x200000000000000000000000000000002000000000000000200000000000000 (N 601849578000 0x10000000000000001000000000000004000000000000000000000000000000 L L) L)) (N 601849610768 0x200000000000000020000000000000000000000000000000 (N 601849609775 0x1000000000000000000000000000000000000000000000 (N 601849609744 0x202300000000000040040000000000000000000000000000 L L) (N 601849610767 0x200000000000000000000000000000002000000000000000200000000000000 L L)) (N 602857258576 0x400000000000000000000000000000 (N 602857258544 0x800000000000000000000000000000 L L) L))) (N 602889797136 0x10000000000000000000000000000 (N 602889764432 0x40000000000000000000000000000000400000000000000040000000000000 (N 602888747600 0x4000000000 (N 602888715856 0x8000000000 L L) (N 602889764400 0x80000000000000 L L)) (N 602889765424 0x200000000000000000000000000000003000000000000000b0000000000000 (N 602889765393 0x210000000000000000000000000000 L L) L)) (N 602922302992 0xa000000000 (N 602889797168 0x10000000000000000000000000000 (N 602889797167 0x100000000000000000000000000000 L L) (N 602889797199 0x400000000000000000000000000000 L L)) (N 602923351567 0x2020000000000000000000000000000020000000000000002020000000000000 (N 602923319824 0x10000000000000000000000000000000000000000000000090000000000000 L L) L))))))))

@[inline] def allEdges (l : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  if Nat.beq l 0 then f 0 0 && f 1 3 && f 2 1 && f 3 0
  else if Nat.beq l 1 then f 0 2 && f 3 1
  else f 1 2

@[inline] def all3 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2
@[inline] def all4 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3

lemma all3_elim {f : ℕ → Bool} (h : all3 f = true) {l : ℕ} (hl : l < 3) : f l = true := by
  simp only [all3, Bool.and_eq_true] at h
  interval_cases l <;> tauto

lemma all4_elim {f : ℕ → Bool} (h : all4 f = true) (c : Fin 4) : f c.val = true := by
  simp only [all4, Bool.and_eq_true] at h
  fin_cases c <;> tauto

lemma allEdges_elim {l : ℕ} {f : ℕ → ℕ → Bool} (h : allEdges l f = true)
    {c t : Fin 4} (he : QEdge c t l) : f c.val t.val = true := by
  rcases he with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [allEdges, Nat.beq_eq, ↓reduceIte, Bool.and_eq_true] at h
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · simp only [allEdges, Nat.beq_eq, show ¬(1 = 0) by decide, ↓reduceIte, Bool.and_eq_true] at h
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · simp only [allEdges, Nat.beq_eq, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at h
    exact h

def checkR1Triple (x0 x1 x2 x3 mu l0 l1 l2 : ℕ) : Bool :=
  let (p0, n0) := labelDelta0 l0 l1 l2
  let (p3, n3) := labelDelta3 l0 l1 l2
  let y0p := x0 + x3 + p0
  let y0n := 16 + n0
  let y1p := x2 + x3
  let y2p := x0 + x1
  let y3p := x1 + p3
  if Nat.blt y0p (y0n + 5) || Nat.blt y1p 21 || Nat.blt y2p 21 || Nat.blt y3p (n3 + 5) then true
  else
    let nx0 := y0p - y0n
    let nx1 := y1p - 16
    let nx2 := y2p - 16
    let nx3 := y3p - n3
    if !inUNat nx0 nx1 nx2 nx3 then true
    else
      let tgtM := r1Tree.lookup (pack4 nx0 nx1 nx2 nx3)
      allEdges l2 fun c2 t2 =>
        let m2 := (mu / (2 ^ (16 * c2))) % 65536
        if Nat.beq m2 0 then true
        else
          let nt2 := 16 * t2
          allEdges l1 fun c1 t1 =>
            let m1 := (m2 / (2 ^ (4 * c1))) % 16
            if Nat.beq m1 0 then true
            else
              let nt12 := 4 * t1 + nt2
              allEdges l0 fun c0 t0 =>
                if bit m1 c0 then bit tgtM (t0 + nt12) else true

def checkR1Node (ku mu : ℕ) : Bool :=
  let x0 := ku % 32; let x1 := (ku / 32) % 32; let x2 := (ku / 1024) % 32; let x3 := (ku / 32768) % 32
  all3 fun l0 => all3 fun l1 => all3 fun l2 => checkR1Triple x0 x1 x2 x3 mu l0 l1 l2

@[inline] def bstepNat (nx0 nx1 nx2 nx3 l0 l1 l2 : ℕ) : ℕ :=
  let (p0, n0) := labelDelta0 l0 l1 l2
  let (p3, n3) := labelDelta3 l0 l1 l2
  let w0p := nx0 + n0
  let w3p := nx3 + n3
  if Nat.blt w3p (p3 + 5) then 0 else
  let px1 := w3p - p3
  if Nat.blt 27 px1 then 0 else
  if Nat.blt (nx2 + 16) (px1 + 5) then 0 else
  let px0 := nx2 + 16 - px1
  if Nat.blt 27 px0 then 0 else
  if Nat.blt (w0p + 16) (p0 + px0 + 5) then 0 else
  let px3 := w0p + 16 - p0 - px0
  if Nat.blt 27 px3 then 0 else
  if Nat.blt (nx1 + 16) (px3 + 5) then 0 else
  let px2 := nx1 + 16 - px3
  if Nat.blt 27 px2 then 0 else
  pack4 px0 px1 px2 px3

def checkRbNode (kpair mnext : ℕ) : Bool :=
  let ku := kpair % 1048576
  let kv := kpair / 1048576
  let ux0 := ku % 32; let ux1 := (ku / 32) % 32; let ux2 := (ku / 1024) % 32; let ux3 := (ku / 32768) % 32
  let vx0 := kv % 32; let vx1 := (kv / 32) % 32; let vx2 := (kv / 1024) % 32; let vx3 := (kv / 32768) % 32
  all3 fun l0 => all3 fun l1 => all3 fun l2 =>
    let pu := bstepNat ux0 ux1 ux2 ux3 l0 l1 l2
    if Nat.beq pu 0 then true
    else
      let r1u := r1Tree.lookup pu
      if Nat.beq r1u 0 then true
      else
        all3 fun l3 =>
          let pv := bstepNat vx0 vx1 vx2 vx3 l1 l2 l3
          if Nat.beq pv 0 then true
          else
            let r1v := r1Tree.lookup pv
            if Nat.beq r1v 0 then true
            else
              let rbM := rbTree.lookup (pu + 1048576 * pv)
              allEdges l3 fun p3 t3 =>
                let m3 := (mnext / (2 ^ (64 * t3))) % 18446744073709551616
                if Nat.beq m3 0 then true
                else
                  let r1v3 := (r1v / (2 ^ (16 * p3))) % 65536
                  if Nat.beq r1v3 0 then true
                  else
                    allEdges l2 fun p2 t2 =>
                      let m2 := (m3 / (2 ^ (16 * t2))) % 65536
                      if Nat.beq m2 0 then true
                      else
                        let r1v2 := (r1v3 / (2 ^ (4 * p2))) % 16
                        if Nat.beq r1v2 0 then true
                        else
                          let r1u2 := (r1u / (2 ^ (16 * p2))) % 65536
                          if Nat.beq r1u2 0 then true
                          else
                            allEdges l1 fun p1 t1 =>
                              if !bit r1v2 p1 then true
                              else
                                let m1 := (m2 / (2 ^ (4 * t1))) % 16
                                if Nat.beq m1 0 then true
                                else
                                  let r1u1 := (r1u2 / (2 ^ (4 * p1))) % 16
                                  if Nat.beq r1u1 0 then true
                                  else
                                    let pbase := 4 * p1 + 16 * p2 + 64 * p3
                                    allEdges l0 fun p0 t0 =>
                                      if bit m1 t0 && bit r1u1 p0 then
                                        bit rbM (p0 + pbase)
                                      else true

def hasR012_loopR2 (c0 c2 tu0s tu1s l0 r1 h1 : ℕ) : ℕ → Bool
  | 0 => false
  | r2 + 1 =>
    let lhs := 544 + 2 * r1
    let rhs := tu0s + r2
    let ok :=
      if Nat.ble rhs lhs then
        let r0 := lhs - rhs
        if Nat.blt r0 l0 then
          Nat.beq (tu1s + tauPrefN c0 r0 + tauPrefN c2 r2) (720 + 2 * h1)
        else false
      else false
    ok || hasR012_loopR2 c0 c2 tu0s tu1s l0 r1 h1 r2

def hasR012_loopR1 (c0 c1 c2 tu0s tu1s l0 : ℕ) : ℕ → Bool
  | 0 => false
  | r1 + 1 =>
    hasR012_loopR2 c0 c2 tu0s tu1s l0 r1 (tauPrefN c1 r1) (tauLenC c2) ||
      hasR012_loopR1 c0 c1 c2 tu0s tu1s l0 r1

def hasR012N (c0 c1 c2 tu0s tu1s : ℕ) : Bool :=
  hasR012_loopR1 c0 c1 c2 tu0s tu1s (tauLenC c0) (tauLenC c1)

def checkZ1Node (ku mu : ℕ) : Bool :=
  let x0 := ku % 32; let x1 := (ku / 32) % 32; let x2 := (ku / 1024) % 32; let x3 := (ku / 32768) % 32
  let tu0s := 9 * x0 + 9 * x1 + 5 * x2 + 11 * x3
  let tu1s := 12 * x0 + 20 * x1 + 4 * x2 + 9 * x3
  if Nat.blt tu0s 524 || Nat.blt 564 tu0s || Nat.blt tu1s 680 || Nat.blt 760 tu1s then true
  else
    let zm := z1Tree.lookup ku
    all4 fun c2 =>
      let m2 := (mu / (2 ^ (16 * c2))) % 65536
      if Nat.beq m2 0 then true
      else
        all4 fun c1 =>
          let m1 := (m2 / (2 ^ (4 * c1))) % 16
          if Nat.beq m1 0 then true
          else
            all4 fun c0 =>
              let idx := c0 + 4 * c1 + 16 * c2
              if !bit m1 c0 || bit zm idx then true
              else !hasR012N c0 c1 c2 tu0s tu1s

def inZtau_loopR2 (c0 c2 c3 tu0s tu1s tv0s tv1s l0 l3 r1 h1 : ℕ) : ℕ → Bool
  | 0 => false
  | r2 + 1 =>
    let lhs0 := 544 + 2 * r1; let rhs0 := tu0s + r2
    let ok :=
      if Nat.ble rhs0 lhs0 then
        let r0 := lhs0 - rhs0
        if Nat.blt r0 l0 then
          let h2 := tauPrefN c2 r2
          if Nat.beq (tu1s + tauPrefN c0 r0 + h2) (720 + 2 * h1) then
            let lhs3 := 544 + 2 * r2; let rhs3 := tv0s + r1
            if Nat.ble rhs3 lhs3 then
              let r3 := lhs3 - rhs3
              if Nat.blt r3 l3 then
                Nat.beq (tv1s + h1 + tauPrefN c3 r3) (720 + 2 * h2)
              else false
            else false
          else false
        else false
      else false
    ok || inZtau_loopR2 c0 c2 c3 tu0s tu1s tv0s tv1s l0 l3 r1 h1 r2

def inZtau_loopR1 (c0 c1 c2 c3 tu0s tu1s tv0s tv1s l0 l3 : ℕ) : ℕ → Bool
  | 0 => false
  | r1 + 1 =>
    inZtau_loopR2 c0 c2 c3 tu0s tu1s tv0s tv1s l0 l3 r1 (tauPrefN c1 r1) (tauLenC c2) ||
      inZtau_loopR1 c0 c1 c2 c3 tu0s tu1s tv0s tv1s l0 l3 r1

def inZtauN (c0 c1 c2 c3 tu0s tu1s tv0s tv1s : ℕ) : Bool :=
  inZtau_loopR1 c0 c1 c2 c3 tu0s tu1s tv0s tv1s (tauLenC c0) (tauLenC c3) (tauLenC c1)

def checkZPairFast (ku zu tu0s tu1s kv zv : ℕ) : Bool :=
  let vx0 := kv % 32; let vx1 := (kv / 32) % 32; let vx2 := (kv / 1024) % 32; let vx3 := (kv / 32768) % 32
  let tv0s := 9 * vx0 + 9 * vx1 + 5 * vx2 + 11 * vx3
  let tv1s := 12 * vx0 + 20 * vx1 + 4 * vx2 + 9 * vx3
  let rbM := rbTree.lookup (ku + 1048576 * kv)
  all4 fun c2 =>
    let zu2 := (zu / (2 ^ (16 * c2))) % 65536
    if Nat.beq zu2 0 then true
    else
      all4 fun c1 =>
        let zu1 := (zu2 / (2 ^ (4 * c1))) % 16
        if Nat.beq zu1 0 then true
        else
          all4 fun c3 =>
            if !bit zv (c1 + 4 * c2 + 16 * c3) then true
            else
              let base := 4 * c1 + 16 * c2 + 64 * c3
              all4 fun c0 =>
                if !bit zu1 c0 || bit rbM (c0 + base) then true
                else !inZtauN c0 c1 c2 c3 tu0s tu1s tv0s tv1s

def checkZ2All : Bool :=
  z1Tree.allNodes fun ku zu =>
    let ux0 := ku % 32; let ux1 := (ku / 32) % 32; let ux2 := (ku / 1024) % 32; let ux3 := (ku / 32768) % 32
    let tu0s := 9 * ux0 + 9 * ux1 + 5 * ux2 + 11 * ux3
    let tu1s := 12 * ux0 + 20 * ux1 + 4 * ux2 + 9 * ux3
    z1Tree.allNodes fun kv zv => checkZPairFast ku zu tu0s tu1s kv zv

-- The four main pure-kernel certificate theorems (zero axioms!)
set_option maxHeartbeats 2000000 in
theorem cert_r1_closed : r1Tree.allNodes checkR1Node = true := rfl

set_option maxHeartbeats 2000000 in
theorem cert_rb_bwd_closed : rbTree.allNodes checkRbNode = true := rfl

set_option maxHeartbeats 2000000 in
theorem cert_z1_sound : r1Tree.allNodes checkZ1Node = true := rfl

set_option maxHeartbeats 2000000 in
theorem cert_z2_subset_rb : checkZ2All = true := rfl

-- Seed membership in R1 and disjointness from Rb (instantaneous rfl checks)
def inR1 (c0 c1 c2 : Fin 4) (u : Vec) : Prop :=
  bit (r1Tree.lookup (packVec u)) (c0.val + 4 * c1.val + 16 * c2.val) = true

def inRb (c0 c1 c2 c3 : Fin 4) (u v : Vec) : Prop :=
  bit (rbTree.lookup (packPair u v)) (c0.val + 4 * c1.val + 16 * c2.val + 64 * c3.val) = true

lemma packVec_zero : packVec 0 = 541200 := rfl
lemma packVec_u0 : packVec (unitVec 0) = 541201 := rfl
lemma packVec_nu0 : packVec (-unitVec 0) = 541199 := rfl
lemma packVec_u3 : packVec (unitVec 3) = 573968 := rfl
lemma packVec_nu3 : packVec (-unitVec 3) = 508432 := rfl

lemma seed_inR1 {c0 c1 c2 c3 : Fin 4} {u v : Vec} (hs : IsSeed c0 c1 c2 c3 u v) :
    inR1 c0 c1 c2 u ∧ inR1 c1 c2 c3 v := by
  rcases hs with ⟨x, y, px, hxy, hst⟩
  rcases hxy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hst with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    (constructor <;> (unfold inR1; simp only [packVec_zero, packVec_u0, packVec_nu0, packVec_u3, packVec_nu3]; decide))

def checkSeedsNotInRb : Bool :=
  !bit (rbTree.lookup (541200 + 1048576 * 541201)) (0 + 4 * 0 + 16 * 0 + 64 * 2) &&
  !bit (rbTree.lookup (541201 + 1048576 * 541199)) (0 + 4 * 0 + 16 * 2 + 64 * 2) &&
  !bit (rbTree.lookup (541199 + 1048576 * 541200)) (0 + 4 * 2 + 16 * 2 + 64 * 2) &&
  !bit (rbTree.lookup (541200 + 1048576 * 573968)) (3 + 4 * 3 + 16 * 3 + 64 * 2) &&
  !bit (rbTree.lookup (573968 + 1048576 * 508432)) (3 + 4 * 3 + 16 * 2 + 64 * 2) &&
  !bit (rbTree.lookup (508432 + 1048576 * 541200)) (3 + 4 * 2 + 16 * 2 + 64 * 2) &&
  !bit (rbTree.lookup (541200 + 1048576 * 541201)) (0 + 4 * 0 + 16 * 0 + 64 * 1) &&
  !bit (rbTree.lookup (541201 + 1048576 * 541199)) (0 + 4 * 0 + 16 * 1 + 64 * 1) &&
  !bit (rbTree.lookup (541199 + 1048576 * 541200)) (0 + 4 * 1 + 16 * 1 + 64 * 1)

theorem cert_seeds_not_in_rb : checkSeedsNotInRb = true := rfl

lemma seed_not_inRb {c0 c1 c2 c3 : Fin 4} {u v : Vec} (hs : IsSeed c0 c1 c2 c3 u v) :
    ¬ inRb c0 c1 c2 c3 u v := by
  have hc := cert_seeds_not_in_rb
  simp only [checkSeedsNotInRb, Bool.and_eq_true, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  rcases hs with ⟨x, y, px, hxy, hst⟩
  rcases hxy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hst with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro hrb; unfold inRb packPair at hrb; simp only [packVec_zero, packVec_u0] at hrb; exact Bool.false_ne_true (h1.symm.trans hrb)
    · intro hrb; unfold inRb packPair at hrb; simp only [packVec_u0, packVec_nu0] at hrb; exact Bool.false_ne_true (h2.symm.trans hrb)
    · intro hrb; unfold inRb packPair at hrb; simp only [packVec_nu0, packVec_zero] at hrb; exact Bool.false_ne_true (h3.symm.trans hrb)
  · rcases hst with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro hrb; unfold inRb packPair at hrb; simp only [packVec_zero, packVec_u3] at hrb; exact Bool.false_ne_true (h4.symm.trans hrb)
    · intro hrb; unfold inRb packPair at hrb; simp only [packVec_u3, packVec_nu3] at hrb; exact Bool.false_ne_true (h5.symm.trans hrb)
    · intro hrb; unfold inRb packPair at hrb; simp only [packVec_nu3, packVec_zero] at hrb; exact Bool.false_ne_true (h6.symm.trans hrb)
  · rcases hst with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro hrb; unfold inRb packPair at hrb; simp only [packVec_zero, packVec_u0] at hrb; exact Bool.false_ne_true (h7.symm.trans hrb)
    · intro hrb; unfold inRb packPair at hrb; simp only [packVec_u0, packVec_nu0] at hrb; exact Bool.false_ne_true (h8.symm.trans hrb)
    · intro hrb; unfold inRb packPair at hrb; simp only [packVec_nu0, packVec_zero] at hrb; exact Bool.false_ne_true (h9.symm.trans hrb)

lemma pack4_coords {x0 x1 x2 x3 : ℕ} (h0 : x0 < 32) (h1 : x1 < 32) (h2 : x2 < 32) (h3 : x3 < 32) :
    pack4 x0 x1 x2 x3 % 32 = x0 ∧
    (pack4 x0 x1 x2 x3 / 32) % 32 = x1 ∧
    (pack4 x0 x1 x2 x3 / 1024) % 32 = x2 ∧
    (pack4 x0 x1 x2 x3 / 32768) % 32 = x3 ∧
    pack4 x0 x1 x2 x3 < 1048576 := by
  unfold pack4; omega

lemma inU_coords {v : Vec} (hv : InU v) :
    5 ≤ (v.z0 + 16).toNat ∧ (v.z0 + 16).toNat ≤ 27 ∧
    5 ≤ (v.z1 + 16).toNat ∧ (v.z1 + 16).toNat ≤ 27 ∧
    5 ≤ (v.z2 + 16).toNat ∧ (v.z2 + 16).toNat ≤ 27 ∧
    5 ≤ (v.z3 + 16).toNat ∧ (v.z3 + 16).toNat ≤ 27 := by
  rcases hv with ⟨h0, h1, h2, h3, _⟩
  rw [abs_le] at h0 h1 h2 h3
  omega

lemma inU_to_inUNat {v : Vec} (hv : InU v) :
    inUNat (v.z0 + 16).toNat (v.z1 + 16).toNat (v.z2 + 16).toNat (v.z3 + 16).toNat = true := by
  have hc := inU_coords hv
  rcases hv with ⟨h0, h1, h2, h3, hL1, hL2, hL3⟩
  rw [abs_le] at h0 h1 h2 h3 hL1 hL2
  set x0 := (v.z0 + 16).toNat
  set x1 := (v.z1 + 16).toNat
  set x2 := (v.z2 + 16).toNat
  set x3 := (v.z3 + 16).toNat
  have hx0 : (x0 : ℤ) = v.z0 + 16 := by omega
  have hx1 : (x1 : ℤ) = v.z1 + 16 := by omega
  have hx2 : (x2 : ℤ) = v.z2 + 16 := by omega
  have hx3 : (x3 : ℤ) = v.z3 + 16 := by omega
  set p3 := 100 * x0 + 44 * x3
  set q3 := 47 * x1 + 59 * x2 + 608
  set dx := (p3 - q3) + (q3 - p3)
  set p4 := 48 * x2 + 560
  set q4 := 9 * x1 + 74 * x3
  set dy := (p4 - q4) + (q4 - p4)
  have hdx : (dx : ℤ) ^ 2 = (100 * v.z0 - 47 * v.z1 - 59 * v.z2 + 44 * v.z3) ^ 2 := by
    have hdiff : (p3 : ℤ) - (q3 : ℤ) = 100 * v.z0 - 47 * v.z1 - 59 * v.z2 + 44 * v.z3 := by
      dsimp [p3, q3]; linarith
    by_cases h : q3 ≤ p3
    · have : (dx : ℤ) = (p3 : ℤ) - (q3 : ℤ) := by dsimp [dx]; omega
      rw [this, hdiff]
    · have : (dx : ℤ) = (q3 : ℤ) - (p3 : ℤ) := by dsimp [dx]; omega
      rw [this]; rw [show (q3 : ℤ) - (p3 : ℤ) = -((p3 : ℤ) - (q3 : ℤ)) by ring, neg_sq, hdiff]
  have hdy : (dy : ℤ) ^ 2 = (-9 * v.z1 + 48 * v.z2 - 74 * v.z3) ^ 2 := by
    have hdiff : (p4 : ℤ) - (q4 : ℤ) = -9 * v.z1 + 48 * v.z2 - 74 * v.z3 := by
      dsimp [p4, q4]; linarith
    by_cases h : q4 ≤ p4
    · have : (dy : ℤ) = (p4 : ℤ) - (q4 : ℤ) := by dsimp [dy]; omega
      rw [this, hdiff]
    · have : (dy : ℤ) = (q4 : ℤ) - (p4 : ℤ) := by dsimp [dy]; omega
      rw [this]; rw [show (q4 : ℤ) - (p4 : ℤ) = -((p4 : ℤ) - (q4 : ℤ)) by ring, neg_sq, hdiff]
  have hsum : dx * dx + dy * dy ≤ 309136 := by
    have hZ : (dx * dx + dy * dy : ℤ) ≤ 309136 := by
      have : (dx * dx + dy * dy : ℤ) = (dx : ℤ) ^ 2 + (dy : ℤ) ^ 2 := by ring
      rw [this, hdx, hdy]; exact hL3
    exact_mod_cast hZ
  have h0a : Nat.ble 5 x0 = true := Nat.ble_eq.mpr (by omega)
  have h0b : Nat.ble x0 27 = true := Nat.ble_eq.mpr (by omega)
  have h1a : Nat.ble 5 x1 = true := Nat.ble_eq.mpr (by omega)
  have h1b : Nat.ble x1 27 = true := Nat.ble_eq.mpr (by omega)
  have h2a : Nat.ble 5 x2 = true := Nat.ble_eq.mpr (by omega)
  have h2b : Nat.ble x2 27 = true := Nat.ble_eq.mpr (by omega)
  have h3a : Nat.ble 5 x3 = true := Nat.ble_eq.mpr (by omega)
  have h3b : Nat.ble x3 27 = true := Nat.ble_eq.mpr (by omega)
  have hs1a : Nat.ble 6236 (100 * x0 + 117 * x1 + 69 * x2 + 128 * x3) = true := Nat.ble_eq.mpr (by omega)
  have hs1b : Nat.ble (100 * x0 + 117 * x1 + 69 * x2 + 128 * x3) 7012 = true := Nat.ble_eq.mpr (by omega)
  have hp2 : Nat.ble (100 * x0 + 377 * x1 + 1456) (251 * x2 + 317 * x3 + 2509) = true := Nat.ble_eq.mpr (by omega)
  have hq2 : Nat.ble (251 * x2 + 317 * x3) (100 * x0 + 377 * x1 + 1456 + 2509) = true := Nat.ble_eq.mpr (by omega)
  have hsqb : Nat.ble (dx * dx + dy * dy) 309136 = true := Nat.ble_eq.mpr hsum
  dsimp only [dx, dy, p3, q3, p4, q4] at hsqb
  unfold inUNat
  dsimp only
  rw [h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, hs1a, hs1b, hp2, hq2, hsqb]
  rfl

lemma r1_forward_closed {c0 c1 c2 t0 t1 t2 : Fin 4} {l0 l1 l2 : ℕ} {u : Vec}
    (hl0 : l0 < 3) (hl1 : l1 < 3) (hl2 : l2 < 3)
    (he0 : QEdge c0 t0 l0) (he1 : QEdge c1 t1 l1) (he2 : QEdge c2 t2 l2)
    (hu : InU u) (hnu : InU (stepVec u l0 l1 l2))
    (hr1 : inR1 c0 c1 c2 u) :
    inR1 t0 t1 t2 (stepVec u l0 l1 l2) := by
  have hne : r1Tree.lookup (packVec u) ≠ 0 := ne_zero_of_bit hr1
  have hnode := r1Tree.lookup_satisfies checkR1Node cert_r1_closed (packVec u) hne
  unfold checkR1Node at hnode
  have hcu := inU_coords hu
  have hpc := pack4_coords (x0 := (u.z0 + 16).toNat) (x1 := (u.z1 + 16).toNat)
    (x2 := (u.z2 + 16).toNat) (x3 := (u.z3 + 16).toNat) (by omega) (by omega) (by omega) (by omega)
  change all3 _ = true at hnode
  have htrip := all3_elim (all3_elim (all3_elim hnode hl0) hl1) hl2
  simp only [packVec, hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2.1] at htrip
  -- Connect shifted step coordinates to stepVec u l0 l1 l2
  set x0 := (u.z0 + 16).toNat; set x1 := (u.z1 + 16).toNat
  set x2 := (u.z2 + 16).toNat; set x3 := (u.z3 + 16).toNat
  set nu := stepVec u l0 l1 l2
  have hcnu := inU_coords hnu
  set nx0 := (nu.z0 + 16).toNat; set nx1 := (nu.z1 + 16).toNat
  set nx2 := (nu.z2 + 16).toNat; set nx3 := (nu.z3 + 16).toNat
  have hd0 : ((labelDelta0 l0 l1 l2).1 : ℤ) - ((labelDelta0 l0 l1 l2).2 : ℤ) =
      (labelVec l0).z0 - 2 * (labelVec l1).z0 + (labelVec l2).z0 := by
    interval_cases l0 <;> interval_cases l1 <;> interval_cases l2 <;> rfl
  have hd3 : ((labelDelta3 l0 l1 l2).1 : ℤ) - ((labelDelta3 l0 l1 l2).2 : ℤ) =
      (labelVec l0).z3 - 2 * (labelVec l1).z3 + (labelVec l2).z3 := by
    interval_cases l0 <;> interval_cases l1 <;> interval_cases l2 <;> rfl
  have hnu_coords :
      nu.z0 = u.z0 + u.z3 + ((labelDelta0 l0 l1 l2).1 : ℤ) - ((labelDelta0 l0 l1 l2).2 : ℤ) ∧
      nu.z1 = u.z2 + u.z3 ∧ nu.z2 = u.z0 + u.z1 ∧
      nu.z3 = u.z1 + ((labelDelta3 l0 l1 l2).1 : ℤ) - ((labelDelta3 l0 l1 l2).2 : ℤ) := by
    have h1z : (labelVec l0).z1 = 0 ∧ (labelVec l1).z1 = 0 ∧ (labelVec l2).z1 = 0 ∧
               (labelVec l0).z2 = 0 ∧ (labelVec l1).z2 = 0 ∧ (labelVec l2).z2 = 0 := by
      interval_cases l0 <;> interval_cases l1 <;> interval_cases l2 <;> decide
    dsimp [nu, stepVec, matMul]; omega
  have hnx0 : x0 + x3 + (labelDelta0 l0 l1 l2).1 ≥ 16 + (labelDelta0 l0 l1 l2).2 + 5 ∧
      x0 + x3 + (labelDelta0 l0 l1 l2).1 - (16 + (labelDelta0 l0 l1 l2).2) = nx0 := by omega
  have hnx1 : x2 + x3 ≥ 21 ∧ x2 + x3 - 16 = nx1 := by omega
  have hnx2 : x0 + x1 ≥ 21 ∧ x0 + x1 - 16 = nx2 := by omega
  have hnx3 : x1 + (labelDelta3 l0 l1 l2).1 ≥ (labelDelta3 l0 l1 l2).2 + 5 ∧
      x1 + (labelDelta3 l0 l1 l2).1 - (labelDelta3 l0 l1 l2).2 = nx3 := by omega
  have hinU_bool : inUNat nx0 nx1 nx2 nx3 = true := inU_to_inUNat hnu
  simp only [checkR1Triple] at htrip
  have hno_skip : (Nat.blt (x0 + x3 + (labelDelta0 l0 l1 l2).1) (16 + (labelDelta0 l0 l1 l2).2 + 5) ||
      Nat.blt (x2 + x3) 21 || Nat.blt (x0 + x1) 21 ||
      Nat.blt (x1 + (labelDelta3 l0 l1 l2).1) ((labelDelta3 l0 l1 l2).2 + 5)) = false := by
    simp only [nat_blt_false (show ¬ (x0 + x3 + (labelDelta0 l0 l1 l2).1 < 16 + (labelDelta0 l0 l1 l2).2 + 5) by omega),
      nat_blt_false (show ¬ (x2 + x3 < 21) by omega),
      nat_blt_false (show ¬ (x0 + x1 < 21) by omega),
      nat_blt_false (show ¬ (x1 + (labelDelta3 l0 l1 l2).1 < (labelDelta3 l0 l1 l2).2 + 5) by omega),
      Bool.or_self]
  rw [hno_skip] at htrip
  simp only [Bool.false_eq_true, ↓reduceIte, hnx0.2, hnx1.2, hnx2.2, hnx3.2, hinU_bool,
    Bool.not_true] at htrip
  have he2' := allEdges_elim htrip he2
  set mu := r1Tree.lookup (packVec u)
  set m2 := (mu / 2 ^ (16 * c2.val)) % 65536
  have hm2_bit : bit m2 (c0.val + 4 * c1.val) = true := by
    have h65 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    dsimp [m2]; rw [h65, bit_slice mu (16 * c2.val) 16 (c0.val + 4 * c1.val) (by omega)]
    have : 16 * c2.val + (c0.val + 4 * c1.val) = c0.val + 4 * c1.val + 16 * c2.val := by omega
    rw [this]; exact hr1
  have hm2_ne : Nat.beq m2 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hm2_bit)
  dsimp only [m2, mu, packVec] at hm2_ne
  rw [hm2_ne] at he2'
  simp only [Bool.false_eq_true, ↓reduceIte] at he2'
  have he1' := allEdges_elim he2' he1
  set m1 := (m2 / 2 ^ (4 * c1.val)) % 16
  have hm1_bit : bit m1 c0.val = true := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    dsimp [m1]; rw [h16, bit_slice m2 (4 * c1.val) 4 c0.val (by omega)]
    have : 4 * c1.val + c0.val = c0.val + 4 * c1.val := by omega
    rw [this]; exact hm2_bit
  have hm1_ne : Nat.beq m1 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hm1_bit)
  dsimp only [m1, m2, mu, packVec] at hm1_ne
  rw [hm1_ne] at he1'
  simp only [Bool.false_eq_true, ↓reduceIte] at he1'
  have he0' := allEdges_elim he1' he0
  dsimp only [m1, m2, mu, packVec] at hm1_bit
  rw [hm1_bit] at he0'
  simp only [↓reduceIte] at he0'
  unfold inR1 packVec
  have hidx : t0.val + (4 * t1.val + 16 * t2.val) = t0.val + 4 * t1.val + 16 * t2.val := by omega
  rw [← hidx]
  exact he0'

-- Helpers for hasR012N and inZtauN completeness
lemma loopR2_hasR012_true (c0 c1 c2 tu0s tu1s r1 : ℕ) :
    ∀ n r2, r2 < n →
      ∀ r0 < tauLenC c0,
        tu0s + r0 + r2 = 544 + 2 * r1 →
        tu1s + tauPrefN c0 r0 + tauPrefN c2 r2 = 720 + 2 * tauPrefN c1 r1 →
        hasR012_loopR2 c0 c2 tu0s tu1s (tauLenC c0) r1 (tauPrefN c1 r1) n = true := by
  intro n
  induction n with
  | zero => intro r2 hr2; omega
  | succ m ih =>
    intro r2 hr2 r0 hr0 hlen hsum
    unfold hasR012_loopR2
    by_cases heq : r2 = m
    · subst heq
      have hle : Nat.ble (tu0s + r2) (544 + 2 * r1) = true := by rw [Nat.ble_eq]; omega
      have hsub : 544 + 2 * r1 - (tu0s + r2) = r0 := by omega
      have hlt : Nat.blt r0 (tauLenC c0) = true := by rw [Nat.blt_eq]; omega
      have hbeq : Nat.beq (tu1s + tauPrefN c0 r0 + tauPrefN c2 r2) (720 + 2 * tauPrefN c1 r1) = true := by
        rw [Nat.beq_eq]; exact hsum
      simp [hle, hsub, hlt, hbeq]
    · rw [ih r2 (by omega) r0 hr0 hlen hsum, Bool.or_true]

lemma hasR012N_complete (c0 c1 c2 : Fin 4) (tu0s tu1s r0 r1 r2 : ℕ)
    (hr0 : r0 < tauLenC c0.val) (hr1 : r1 < tauLenC c1.val) (hr2 : r2 < tauLenC c2.val)
    (hlen : tu0s + r0 + r2 = 544 + 2 * r1)
    (hsum : tu1s + tauPrefN c0.val r0 + tauPrefN c2.val r2 = 720 + 2 * tauPrefN c1.val r1) :
    hasR012N c0.val c1.val c2.val tu0s tu1s = true := by
  unfold hasR012N
  suffices ∀ n, r1 < n → hasR012_loopR1 c0.val c1.val c2.val tu0s tu1s (tauLenC c0.val) n = true from
    this (tauLenC c1.val) hr1
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hlt
    unfold hasR012_loopR1
    by_cases heq : r1 = m
    · subst heq
      rw [loopR2_hasR012_true c0.val c1.val c2.val tu0s tu1s r1 (tauLenC c2.val) r2 hr2 r0 hr0 hlen hsum,
          Bool.true_or]
    · rw [ih (by omega), Bool.or_true]

lemma loopR2_inZtau_true (c0 c1 c2 c3 tu0s tu1s tv0s tv1s r1 : ℕ) :
    ∀ n r2, r2 < n →
      ∀ r0 < tauLenC c0, ∀ r3 < tauLenC c3,
        tu0s + r0 + r2 = 544 + 2 * r1 →
        tu1s + tauPrefN c0 r0 + tauPrefN c2 r2 = 720 + 2 * tauPrefN c1 r1 →
        tv0s + r1 + r3 = 544 + 2 * r2 →
        tv1s + tauPrefN c1 r1 + tauPrefN c3 r3 = 720 + 2 * tauPrefN c2 r2 →
        inZtau_loopR2 c0 c2 c3 tu0s tu1s tv0s tv1s (tauLenC c0) (tauLenC c3) r1 (tauPrefN c1 r1) n = true := by
  intro n
  induction n with
  | zero => intro r2 hr2; omega
  | succ m ih =>
    intro r2 hr2 r0 hr0 r3 hr3 hlu hsu hlv hsv
    unfold inZtau_loopR2
    by_cases heq : r2 = m
    · subst heq
      have hle0 : Nat.ble (tu0s + r2) (544 + 2 * r1) = true := by rw [Nat.ble_eq]; omega
      have hsub0 : 544 + 2 * r1 - (tu0s + r2) = r0 := by omega
      have hlt0 : Nat.blt r0 (tauLenC c0) = true := by rw [Nat.blt_eq]; omega
      have hbequ : Nat.beq (tu1s + tauPrefN c0 r0 + tauPrefN c2 r2) (720 + 2 * tauPrefN c1 r1) = true := by
        rw [Nat.beq_eq]; exact hsu
      have hle3 : Nat.ble (tv0s + r1) (544 + 2 * r2) = true := by rw [Nat.ble_eq]; omega
      have hsub3 : 544 + 2 * r2 - (tv0s + r1) = r3 := by omega
      have hlt3 : Nat.blt r3 (tauLenC c3) = true := by rw [Nat.blt_eq]; omega
      have hbeqv : Nat.beq (tv1s + tauPrefN c1 r1 + tauPrefN c3 r3) (720 + 2 * tauPrefN c2 r2) = true := by
        rw [Nat.beq_eq]; exact hsv
      simp [hle0, hsub0, hlt0, hbequ, hle3, hsub3, hlt3, hbeqv]
    · rw [ih r2 (by omega) r0 hr0 r3 hr3 hlu hsu hlv hsv, Bool.or_true]

lemma inZtauN_complete (c0 c1 c2 c3 : Fin 4) (tu0s tu1s tv0s tv1s r0 r1 r2 r3 : ℕ)
    (hr0 : r0 < tauLenC c0.val) (hr1 : r1 < tauLenC c1.val)
    (hr2 : r2 < tauLenC c2.val) (hr3 : r3 < tauLenC c3.val)
    (hlu : tu0s + r0 + r2 = 544 + 2 * r1)
    (hsu : tu1s + tauPrefN c0.val r0 + tauPrefN c2.val r2 = 720 + 2 * tauPrefN c1.val r1)
    (hlv : tv0s + r1 + r3 = 544 + 2 * r2)
    (hsv : tv1s + tauPrefN c1.val r1 + tauPrefN c3.val r3 = 720 + 2 * tauPrefN c2.val r2) :
    inZtauN c0.val c1.val c2.val c3.val tu0s tu1s tv0s tv1s = true := by
  unfold inZtauN
  suffices ∀ n, r1 < n →
      inZtau_loopR1 c0.val c1.val c2.val c3.val tu0s tu1s tv0s tv1s (tauLenC c0.val) (tauLenC c3.val) n = true from
    this (tauLenC c1.val) hr1
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hlt
    unfold inZtau_loopR1
    by_cases heq : r1 = m
    · subst heq
      rw [loopR2_inZtau_true c0.val c1.val c2.val c3.val tu0s tu1s tv0s tv1s r1 (tauLenC c2.val) r2 hr2
          r0 hr0 r3 hr3 hlu hsu hlv hsv, Bool.true_or]
    · rw [ih (by omega), Bool.or_true]

lemma z1_sound {c0 c1 c2 : Fin 4} {u : Vec} (hu : InU u) (hr1 : inR1 c0 c1 c2 u)
    (r0 r1 r2 : ℕ) (hr0 : r0 < tauLenC c0.val) (hr1' : r1 < tauLenC c1.val) (hr2 : r2 < tauLenC c2.val)
    (hg0 : gamma0 u = 2 * (r1 : ℤ) - (r0 : ℤ) - (r2 : ℤ))
    (hg1 : gamma1 u = 2 * (tauPrefN c1.val r1 : ℤ) - (tauPrefN c0.val r0 : ℤ) - (tauPrefN c2.val r2 : ℤ)) :
    bit (z1Tree.lookup (packVec u)) (c0.val + 4 * c1.val + 16 * c2.val) = true := by
  have hne : r1Tree.lookup (packVec u) ≠ 0 := ne_zero_of_bit hr1
  have hnode := r1Tree.lookup_satisfies checkZ1Node cert_z1_sound (packVec u) hne
  have hcu := inU_coords hu
  have hpc := pack4_coords (x0 := (u.z0 + 16).toNat) (x1 := (u.z1 + 16).toNat)
    (x2 := (u.z2 + 16).toNat) (x3 := (u.z3 + 16).toNat) (by omega) (by omega) (by omega) (by omega)
  set x0 := (u.z0 + 16).toNat; set x1 := (u.z1 + 16).toNat
  set x2 := (u.z2 + 16).toNat; set x3 := (u.z3 + 16).toNat
  have htu0 : 9 * x0 + 9 * x1 + 5 * x2 + 11 * x3 + r0 + r2 = 544 + 2 * r1 := by
    have : (gamma0 u : ℤ) + 544 = 9 * (x0 : ℤ) + 9 * x1 + 5 * x2 + 11 * x3 := by
      dsimp [gamma0]; omega
    omega
  have htu1 : 12 * x0 + 20 * x1 + 4 * x2 + 9 * x3 + tauPrefN c0.val r0 + tauPrefN c2.val r2 =
      720 + 2 * tauPrefN c1.val r1 := by
    have : (gamma1 u : ℤ) + 720 = 12 * (x0 : ℤ) + 20 * x1 + 4 * x2 + 9 * x3 := by
      dsimp [gamma1]; omega
    omega
  have hb0 := tau_span_bounds c0 r0 hr0
  have hb1 := tau_span_bounds c1 r1 hr1'
  have hb2 := tau_span_bounds c2 r2 hr2
  have hrange : (Nat.blt (9 * x0 + 9 * x1 + 5 * x2 + 11 * x3) 524 ||
      Nat.blt 564 (9 * x0 + 9 * x1 + 5 * x2 + 11 * x3) ||
      Nat.blt (12 * x0 + 20 * x1 + 4 * x2 + 9 * x3) 680 ||
      Nat.blt 760 (12 * x0 + 20 * x1 + 4 * x2 + 9 * x3)) = false := by
    simp only [nat_blt_false (show ¬ (9 * x0 + 9 * x1 + 5 * x2 + 11 * x3 < 524) by omega),
      nat_blt_false (show ¬ (564 < 9 * x0 + 9 * x1 + 5 * x2 + 11 * x3) by omega),
      nat_blt_false (show ¬ (12 * x0 + 20 * x1 + 4 * x2 + 9 * x3 < 680) by omega),
      nat_blt_false (show ¬ (760 < 12 * x0 + 20 * x1 + 4 * x2 + 9 * x3) by omega),
      Bool.or_self]
  unfold checkZ1Node at hnode
  dsimp only [packVec] at hnode
  rw [hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2.1] at hnode
  rw [hrange] at hnode
  simp only [Bool.false_eq_true, ↓reduceIte] at hnode
  have hc2 := all4_elim hnode c2
  set mu := r1Tree.lookup (packVec u)
  set m2 := (mu / 2 ^ (16 * c2.val)) % 65536
  have hm2_bit : bit m2 (c0.val + 4 * c1.val) = true := by
    have h65 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    dsimp [m2]; rw [h65, bit_slice mu (16 * c2.val) 16 (c0.val + 4 * c1.val) (by omega)]
    have : 16 * c2.val + (c0.val + 4 * c1.val) = c0.val + 4 * c1.val + 16 * c2.val := by omega
    rw [this]; exact hr1
  have hm2_ne : Nat.beq m2 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hm2_bit)
  dsimp only [m2, mu, packVec] at hm2_ne
  rw [hm2_ne] at hc2
  simp only [Bool.false_eq_true, ↓reduceIte] at hc2
  have hc1 := all4_elim hc2 c1
  set m1 := (m2 / 2 ^ (4 * c1.val)) % 16
  have hm1_bit : bit m1 c0.val = true := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    dsimp [m1]; rw [h16, bit_slice m2 (4 * c1.val) 4 c0.val (by omega)]
    have : 4 * c1.val + c0.val = c0.val + 4 * c1.val := by omega
    rw [this]; exact hm2_bit
  have hm1_ne : Nat.beq m1 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hm1_bit)
  dsimp only [m1, m2, mu, packVec] at hm1_ne
  rw [hm1_ne] at hc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hc1
  have hc0 := all4_elim hc1 c0
  dsimp only [m1, m2, mu, packVec] at hm1_bit
  rw [hm1_bit] at hc0
  simp only [Bool.not_true, Bool.false_or] at hc0
  by_cases hzm : bit (z1Tree.lookup (packVec u)) (c0.val + 4 * c1.val + 16 * c2.val) = true
  · exact hzm
  · rw [show bit (z1Tree.lookup (pack4 x0 x1 x2 x3)) (c0.val + 4 * c1.val + 16 * c2.val) = false from
      Bool.eq_false_iff.mpr hzm] at hc0
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hc0
    have hhas := hasR012N_complete c0 c1 c2 _ _ r0 r1 r2 hr0 hr1' hr2 htu0 htu1
    exact absurd (hc0.symm.trans hhas) Bool.false_ne_true

lemma terminal_inRb {c0 c1 c2 c3 : Fin 4} {u v : Vec}
    (hu : InU u) (hv : InU v) (hru : inR1 c0 c1 c2 u) (hrv : inR1 c1 c2 c3 v)
    (r0 r1 r2 r3 : ℕ)
    (hr0 : r0 < tauLenC c0.val) (hr1 : r1 < tauLenC c1.val)
    (hr2 : r2 < tauLenC c2.val) (hr3 : r3 < tauLenC c3.val)
    (hgu0 : gamma0 u = 2 * (r1 : ℤ) - (r0 : ℤ) - (r2 : ℤ))
    (hgu1 : gamma1 u = 2 * (tauPrefN c1.val r1 : ℤ) - (tauPrefN c0.val r0 : ℤ) - (tauPrefN c2.val r2 : ℤ))
    (hgv0 : gamma0 v = 2 * (r2 : ℤ) - (r1 : ℤ) - (r3 : ℤ))
    (hgv1 : gamma1 v = 2 * (tauPrefN c2.val r2 : ℤ) - (tauPrefN c1.val r1 : ℤ) - (tauPrefN c3.val r3 : ℤ)) :
    inRb c0 c1 c2 c3 u v := by
  have hzu := z1_sound hu hru r0 r1 r2 hr0 hr1 hr2 hgu0 hgu1
  have hzv := z1_sound hv hrv r1 r2 r3 hr1 hr2 hr3 hgv0 hgv1
  have hneu : z1Tree.lookup (packVec u) ≠ 0 := ne_zero_of_bit hzu
  have hnev : z1Tree.lookup (packVec v) ≠ 0 := ne_zero_of_bit hzv
  have h1 := z1Tree.lookup_satisfies _ cert_z2_subset_rb (packVec u) hneu
  dsimp only at h1
  have h2 := z1Tree.lookup_satisfies _ h1 (packVec v) hnev
  have hcu := inU_coords hu; have hcv := inU_coords hv
  have hpu := pack4_coords (x0 := (u.z0 + 16).toNat) (x1 := (u.z1 + 16).toNat)
    (x2 := (u.z2 + 16).toNat) (x3 := (u.z3 + 16).toNat) (by omega) (by omega) (by omega) (by omega)
  have hpv := pack4_coords (x0 := (v.z0 + 16).toNat) (x1 := (v.z1 + 16).toNat)
    (x2 := (v.z2 + 16).toNat) (x3 := (v.z3 + 16).toNat) (by omega) (by omega) (by omega) (by omega)
  unfold checkZPairFast at h2
  dsimp only [packVec] at h2
  rw [hpu.1, hpu.2.1, hpu.2.2.1, hpu.2.2.2.1, hpv.1, hpv.2.1, hpv.2.2.1, hpv.2.2.2.1] at h2
  have hc2 := all4_elim h2 c2
  set zu := z1Tree.lookup (packVec u)
  set zu2 := (zu / 2 ^ (16 * c2.val)) % 65536
  have hzu2_bit : bit zu2 (c0.val + 4 * c1.val) = true := by
    have h65 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    dsimp [zu2]; rw [h65, bit_slice zu (16 * c2.val) 16 (c0.val + 4 * c1.val) (by omega)]
    have : 16 * c2.val + (c0.val + 4 * c1.val) = c0.val + 4 * c1.val + 16 * c2.val := by omega
    rw [this]; exact hzu
  have hzu2_ne : Nat.beq zu2 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hzu2_bit)
  dsimp only [zu2, zu, packVec] at hzu2_ne
  rw [hzu2_ne] at hc2
  simp only [Bool.false_eq_true, ↓reduceIte] at hc2
  have hc1 := all4_elim hc2 c1
  set zu1 := (zu2 / 2 ^ (4 * c1.val)) % 16
  have hzu1_bit : bit zu1 c0.val = true := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    dsimp [zu1]; rw [h16, bit_slice zu2 (4 * c1.val) 4 c0.val (by omega)]
    have : 4 * c1.val + c0.val = c0.val + 4 * c1.val := by omega
    rw [this]; exact hzu2_bit
  have hzu1_ne : Nat.beq zu1 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hzu1_bit)
  dsimp only [zu1, zu2, zu, packVec] at hzu1_ne
  rw [hzu1_ne] at hc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hc1
  have hc3 := all4_elim hc1 c3
  dsimp only [packVec] at hzv
  simp only [hzv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc3
  have hc0 := all4_elim hc3 c0
  dsimp only [zu1, zu2, zu, packVec] at hzu1_bit
  rw [hzu1_bit] at hc0
  simp only [Bool.not_true, Bool.false_or] at hc0
  have hidx : c0.val + (4 * c1.val + 16 * c2.val + 64 * c3.val) =
      c0.val + 4 * c1.val + 16 * c2.val + 64 * c3.val := by omega
  by_cases hrb : inRb c0 c1 c2 c3 u v
  · exact hrb
  · unfold inRb packPair packVec at hrb
    rw [hidx, Bool.eq_false_iff.mpr hrb] at hc0
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hc0
    have htu0 : 9 * (u.z0 + 16).toNat + 9 * (u.z1 + 16).toNat + 5 * (u.z2 + 16).toNat +
        11 * (u.z3 + 16).toNat + r0 + r2 = 544 + 2 * r1 := by
      have : (gamma0 u : ℤ) + 544 = 9 * ((u.z0 + 16).toNat : ℤ) + 9 * (u.z1 + 16).toNat +
          5 * (u.z2 + 16).toNat + 11 * (u.z3 + 16).toNat := by dsimp [gamma0]; omega
      omega
    have htu1 : 12 * (u.z0 + 16).toNat + 20 * (u.z1 + 16).toNat + 4 * (u.z2 + 16).toNat +
        9 * (u.z3 + 16).toNat + tauPrefN c0.val r0 + tauPrefN c2.val r2 =
        720 + 2 * tauPrefN c1.val r1 := by
      have : (gamma1 u : ℤ) + 720 = 12 * ((u.z0 + 16).toNat : ℤ) + 20 * (u.z1 + 16).toNat +
          4 * (u.z2 + 16).toNat + 9 * (u.z3 + 16).toNat := by dsimp [gamma1]; omega
      omega
    have htv0 : 9 * (v.z0 + 16).toNat + 9 * (v.z1 + 16).toNat + 5 * (v.z2 + 16).toNat +
        11 * (v.z3 + 16).toNat + r1 + r3 = 544 + 2 * r2 := by
      have : (gamma0 v : ℤ) + 544 = 9 * ((v.z0 + 16).toNat : ℤ) + 9 * (v.z1 + 16).toNat +
          5 * (v.z2 + 16).toNat + 11 * (v.z3 + 16).toNat := by dsimp [gamma0]; omega
      omega
    have htv1 : 12 * (v.z0 + 16).toNat + 20 * (v.z1 + 16).toNat + 4 * (v.z2 + 16).toNat +
        9 * (v.z3 + 16).toNat + tauPrefN c1.val r1 + tauPrefN c3.val r3 =
        720 + 2 * tauPrefN c2.val r2 := by
      have : (gamma1 v : ℤ) + 720 = 12 * ((v.z0 + 16).toNat : ℤ) + 20 * (v.z1 + 16).toNat +
          4 * (v.z2 + 16).toNat + 9 * (v.z3 + 16).toNat := by dsimp [gamma1]; omega
      omega
    have hz := inZtauN_complete c0 c1 c2 c3 _ _ _ _ r0 r1 r2 r3 hr0 hr1 hr2 hr3 htu0 htu1 htv0 htv1
    exact absurd (hc0.symm.trans hz) Bool.false_ne_true

lemma bstepNat_stepVec (u : Vec) (l0 l1 l2 : ℕ) (hl0 : l0 < 3) (hl1 : l1 < 3) (hl2 : l2 < 3)
    (hu : InU u) (hnu : InU (stepVec u l0 l1 l2)) :
    bstepNat ((stepVec u l0 l1 l2).z0 + 16).toNat ((stepVec u l0 l1 l2).z1 + 16).toNat
      ((stepVec u l0 l1 l2).z2 + 16).toNat ((stepVec u l0 l1 l2).z3 + 16).toNat l0 l1 l2 =
      packVec u := by
  have hcu := inU_coords hu
  have hcnu := inU_coords hnu
  have hu0 := abs_le.mp hu.1; have hu1 := abs_le.mp hu.2.1
  have hu2 := abs_le.mp hu.2.2.1; have hu3 := abs_le.mp hu.2.2.2.1
  have hnu0 := abs_le.mp hnu.1; have hnu1 := abs_le.mp hnu.2.1
  have hnu2 := abs_le.mp hnu.2.2.1; have hnu3 := abs_le.mp hnu.2.2.2.1
  have hd0 : ((labelDelta0 l0 l1 l2).1 : ℤ) - ((labelDelta0 l0 l1 l2).2 : ℤ) =
      (labelVec l0).z0 - 2 * (labelVec l1).z0 + (labelVec l2).z0 := by
    interval_cases l0 <;> interval_cases l1 <;> interval_cases l2 <;> rfl
  have hd3 : ((labelDelta3 l0 l1 l2).1 : ℤ) - ((labelDelta3 l0 l1 l2).2 : ℤ) =
      (labelVec l0).z3 - 2 * (labelVec l1).z3 + (labelVec l2).z3 := by
    interval_cases l0 <;> interval_cases l1 <;> interval_cases l2 <;> rfl
  have h12 : (labelVec l0).z1 = 0 ∧ (labelVec l1).z1 = 0 ∧ (labelVec l2).z1 = 0 ∧
             (labelVec l0).z2 = 0 ∧ (labelVec l1).z2 = 0 ∧ (labelVec l2).z2 = 0 := by
    interval_cases l0 <;> interval_cases l1 <;> interval_cases l2 <;> decide
  set nx0 := ((stepVec u l0 l1 l2).z0 + 16).toNat
  set nx1 := ((stepVec u l0 l1 l2).z1 + 16).toNat
  set nx2 := ((stepVec u l0 l1 l2).z2 + 16).toNat
  set nx3 := ((stepVec u l0 l1 l2).z3 + 16).toNat
  set px0 := (u.z0 + 16).toNat; set px1 := (u.z1 + 16).toNat
  set px2 := (u.z2 + 16).toNat; set px3 := (u.z3 + 16).toNat
  dsimp [stepVec, matMul] at hnu0 hnu1 hnu2 hnu3
  have hnx0 : (nx0 : ℤ) = u.z0 + u.z3 + (labelDelta0 l0 l1 l2).1 - (labelDelta0 l0 l1 l2).2 + 16 := by
    dsimp [nx0, stepVec, matMul]; omega
  have hnx1 : (nx1 : ℤ) = u.z2 + u.z3 + 16 := by dsimp [nx1, stepVec, matMul]; omega
  have hnx2 : (nx2 : ℤ) = u.z0 + u.z1 + 16 := by dsimp [nx2, stepVec, matMul]; omega
  have hnx3 : (nx3 : ℤ) = u.z1 + (labelDelta3 l0 l1 l2).1 - (labelDelta3 l0 l1 l2).2 + 16 := by
    dsimp [nx3, stepVec, matMul]; omega
  have hpx0 : (px0 : ℤ) = u.z0 + 16 := by omega
  have hpx1 : (px1 : ℤ) = u.z1 + 16 := by omega
  have hpx2 : (px2 : ℤ) = u.z2 + 16 := by omega
  have hpx3 : (px3 : ℤ) = u.z3 + 16 := by omega
  unfold bstepNat packVec
  dsimp only
  have h1 : Nat.blt (nx3 + (labelDelta3 l0 l1 l2).2) ((labelDelta3 l0 l1 l2).1 + 5) = false := by
    exact nat_blt_false (by omega)
  have hp1 : nx3 + (labelDelta3 l0 l1 l2).2 - (labelDelta3 l0 l1 l2).1 = px1 := by omega
  have h2 : Nat.blt 27 px1 = false := by exact nat_blt_false (by omega)
  have h3 : Nat.blt (nx2 + 16) (px1 + 5) = false := by exact nat_blt_false (by omega)
  have hp0 : nx2 + 16 - px1 = px0 := by omega
  have h4 : Nat.blt 27 px0 = false := by exact nat_blt_false (by omega)
  have h5 : Nat.blt (nx0 + (labelDelta0 l0 l1 l2).2 + 16) ((labelDelta0 l0 l1 l2).1 + px0 + 5) = false := by
    exact nat_blt_false (by omega)
  have hp3 : nx0 + (labelDelta0 l0 l1 l2).2 + 16 - (labelDelta0 l0 l1 l2).1 - px0 = px3 := by omega
  have h6 : Nat.blt 27 px3 = false := by exact nat_blt_false (by omega)
  have h7 : Nat.blt (nx1 + 16) (px3 + 5) = false := by exact nat_blt_false (by omega)
  have hp2 : nx1 + 16 - px3 = px2 := by omega
  have h8 : Nat.blt 27 px2 = false := by exact nat_blt_false (by omega)
  simp only [h1, hp1, h2, h3, hp0, h4, h5, hp3, h6, h7, hp2, h8, Bool.false_eq_true, ↓reduceIte]
  rfl

lemma rb_backward_closed {p0 p1 p2 p3 t0 t1 t2 t3 : Fin 4} {l0 l1 l2 l3 : ℕ} {pu pv : Vec}
    (hl0 : l0 < 3) (hl1 : l1 < 3) (hl2 : l2 < 3) (hl3 : l3 < 3)
    (he0 : QEdge p0 t0 l0) (he1 : QEdge p1 t1 l1) (he2 : QEdge p2 t2 l2) (he3 : QEdge p3 t3 l3)
    (hpu : InU pu) (hpv : InU pv)
    (hnu : InU (stepVec pu l0 l1 l2)) (hnv : InU (stepVec pv l1 l2 l3))
    (hr1u : inR1 p0 p1 p2 pu) (hr1v : inR1 p1 p2 p3 pv)
    (hrb : inRb t0 t1 t2 t3 (stepVec pu l0 l1 l2) (stepVec pv l1 l2 l3)) :
    inRb p0 p1 p2 p3 pu pv := by
  set nu := stepVec pu l0 l1 l2
  set nv := stepVec pv l1 l2 l3
  have hne : rbTree.lookup (packPair nu nv) ≠ 0 := ne_zero_of_bit hrb
  have hnode := rbTree.lookup_satisfies checkRbNode cert_rb_bwd_closed (packPair nu nv) hne
  have hcnu := inU_coords hnu; have hcnv := inU_coords hnv
  have hpnu := pack4_coords (x0 := (nu.z0 + 16).toNat) (x1 := (nu.z1 + 16).toNat)
    (x2 := (nu.z2 + 16).toNat) (x3 := (nu.z3 + 16).toNat) (by omega) (by omega) (by omega) (by omega)
  have hpnv := pack4_coords (x0 := (nv.z0 + 16).toNat) (x1 := (nv.z1 + 16).toNat)
    (x2 := (nv.z2 + 16).toNat) (x3 := (nv.z3 + 16).toNat) (by omega) (by omega) (by omega) (by omega)
  have hpair_mod : packPair nu nv % 1048576 = packVec nu := by
    unfold packPair packVec; have := hpnu.2.2.2.2; omega
  have hpair_div : packPair nu nv / 1048576 = packVec nv := by
    unfold packPair packVec; have := hpnu.2.2.2.2; omega
  unfold checkRbNode at hnode
  rw [hpair_mod, hpair_div] at hnode
  dsimp only [packVec] at hnode
  rw [hpnu.1, hpnu.2.1, hpnu.2.2.1, hpnu.2.2.2.1, hpnv.1, hpnv.2.1, hpnv.2.2.1, hpnv.2.2.2.1] at hnode
  have h1 := all3_elim (all3_elim (all3_elim hnode hl0) hl1) hl2
  have hbs_u : bstepNat (nu.z0 + 16).toNat (nu.z1 + 16).toNat (nu.z2 + 16).toNat
      (nu.z3 + 16).toNat l0 l1 l2 = packVec pu := bstepNat_stepVec pu l0 l1 l2 hl0 hl1 hl2 hpu hnu
  have hbs_v : bstepNat (nv.z0 + 16).toNat (nv.z1 + 16).toNat (nv.z2 + 16).toNat
      (nv.z3 + 16).toNat l1 l2 l3 = packVec pv := bstepNat_stepVec pv l1 l2 l3 hl1 hl2 hl3 hpv hnv
  have hpu_ne : Nat.beq (packVec pu) 0 = false := by
    have := inU_coords hpu; unfold packVec pack4; exact nat_beq_false (by omega)
  have hpv_ne : Nat.beq (packVec pv) 0 = false := by
    have := inU_coords hpv; unfold packVec pack4; exact nat_beq_false (by omega)
  have hr1u_ne : Nat.beq (r1Tree.lookup (packVec pu)) 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hr1u)
  have hr1v_ne : Nat.beq (r1Tree.lookup (packVec pv)) 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hr1v)
  rw [hbs_u, hpu_ne] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rw [hr1u_ne] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := all3_elim h1 hl3
  rw [hbs_v, hpv_ne] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  rw [hr1v_ne] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  -- Walk through the 4 edge quantifiers l3, l2, l1, l0
  set mnext := rbTree.lookup (packPair nu nv)
  set r1u := r1Tree.lookup (packVec pu)
  set r1v := r1Tree.lookup (packVec pv)
  have he3' := allEdges_elim h2 he3
  set m3 := (mnext / 2 ^ (64 * t3.val)) % 18446744073709551616
  have hm3_bit : bit m3 (t0.val + 4 * t1.val + 16 * t2.val) = true := by
    have h64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
    dsimp [m3]; rw [h64, bit_slice mnext (64 * t3.val) 64 (t0.val + 4 * t1.val + 16 * t2.val) (by omega)]
    have : 64 * t3.val + (t0.val + 4 * t1.val + 16 * t2.val) =
        t0.val + 4 * t1.val + 16 * t2.val + 64 * t3.val := by omega
    rw [this]; exact hrb
  have hm3_ne : Nat.beq m3 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hm3_bit)
  rw [show Nat.beq ((mnext / 2 ^ (64 * t3.val)) % 18446744073709551616) 0 = false from hm3_ne] at he3'
  simp only [Bool.false_eq_true, ↓reduceIte] at he3'
  set r1v3 := (r1v / 2 ^ (16 * p3.val)) % 65536
  have hr1v3_bit : bit r1v3 (p1.val + 4 * p2.val) = true := by
    have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    dsimp [r1v3]; rw [h16, bit_slice r1v (16 * p3.val) 16 (p1.val + 4 * p2.val) (by omega)]
    have : 16 * p3.val + (p1.val + 4 * p2.val) = p1.val + 4 * p2.val + 16 * p3.val := by omega
    rw [this]; exact hr1v
  have hr1v3_ne : Nat.beq r1v3 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hr1v3_bit)
  rw [show Nat.beq ((r1v / 2 ^ (16 * p3.val)) % 65536) 0 = false from hr1v3_ne] at he3'
  simp only [Bool.false_eq_true, ↓reduceIte] at he3'
  have he2' := allEdges_elim he3' he2
  set m2 := (m3 / 2 ^ (16 * t2.val)) % 65536
  have hm2_bit : bit m2 (t0.val + 4 * t1.val) = true := by
    have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    dsimp [m2]; rw [h16, bit_slice m3 (16 * t2.val) 16 (t0.val + 4 * t1.val) (by omega)]
    have : 16 * t2.val + (t0.val + 4 * t1.val) = t0.val + 4 * t1.val + 16 * t2.val := by omega
    rw [this]; exact hm3_bit
  have hm2_ne : Nat.beq m2 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hm2_bit)
  rw [show Nat.beq ((m3 / 2 ^ (16 * t2.val)) % 65536) 0 = false from hm2_ne] at he2'
  simp only [Bool.false_eq_true, ↓reduceIte] at he2'
  set r1v2 := (r1v3 / 2 ^ (4 * p2.val)) % 16
  have hr1v2_bit : bit r1v2 p1.val = true := by
    have h4 : (16 : ℕ) = 2 ^ 4 := by norm_num
    dsimp [r1v2]; rw [h4, bit_slice r1v3 (4 * p2.val) 4 p1.val (by omega)]
    have : 4 * p2.val + p1.val = p1.val + 4 * p2.val := by omega
    rw [this]; exact hr1v3_bit
  have hr1v2_ne : Nat.beq r1v2 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hr1v2_bit)
  rw [show Nat.beq ((r1v3 / 2 ^ (4 * p2.val)) % 16) 0 = false from hr1v2_ne] at he2'
  simp only [Bool.false_eq_true, ↓reduceIte] at he2'
  set r1u2 := (r1u / 2 ^ (16 * p2.val)) % 65536
  have hr1u2_bit : bit r1u2 (p0.val + 4 * p1.val) = true := by
    have h16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
    dsimp [r1u2]; rw [h16, bit_slice r1u (16 * p2.val) 16 (p0.val + 4 * p1.val) (by omega)]
    have : 16 * p2.val + (p0.val + 4 * p1.val) = p0.val + 4 * p1.val + 16 * p2.val := by omega
    rw [this]; exact hr1u
  have hr1u2_ne : Nat.beq r1u2 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hr1u2_bit)
  rw [show Nat.beq ((r1u / 2 ^ (16 * p2.val)) % 65536) 0 = false from hr1u2_ne] at he2'
  simp only [Bool.false_eq_true, ↓reduceIte] at he2'
  have he1' := allEdges_elim he2' he1
  rw [hr1v2_bit] at he1'
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at he1'
  set m1 := (m2 / 2 ^ (4 * t1.val)) % 16
  have hm1_bit : bit m1 t0.val = true := by
    have h4 : (16 : ℕ) = 2 ^ 4 := by norm_num
    dsimp [m1]; rw [h4, bit_slice m2 (4 * t1.val) 4 t0.val (by omega)]
    have : 4 * t1.val + t0.val = t0.val + 4 * t1.val := by omega
    rw [this]; exact hm2_bit
  have hm1_ne : Nat.beq m1 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hm1_bit)
  rw [show Nat.beq ((m2 / 2 ^ (4 * t1.val)) % 16) 0 = false from hm1_ne] at he1'
  simp only [Bool.false_eq_true, ↓reduceIte] at he1'
  set r1u1 := (r1u2 / 2 ^ (4 * p1.val)) % 16
  have hr1u1_bit : bit r1u1 p0.val = true := by
    have h4 : (16 : ℕ) = 2 ^ 4 := by norm_num
    dsimp [r1u1]; rw [h4, bit_slice r1u2 (4 * p1.val) 4 p0.val (by omega)]
    have : 4 * p1.val + p0.val = p0.val + 4 * p1.val := by omega
    rw [this]; exact hr1u2_bit
  have hr1u1_ne : Nat.beq r1u1 0 = false := by
    exact nat_beq_false ( ne_zero_of_bit hr1u1_bit)
  rw [show Nat.beq ((r1u2 / 2 ^ (4 * p1.val)) % 16) 0 = false from hr1u1_ne] at he1'
  simp only [Bool.false_eq_true, ↓reduceIte] at he1'
  have he0' := allEdges_elim he1' he0
  rw [hm1_bit, hr1u1_bit] at he0'
  simp only [Bool.and_self, ↓reduceIte] at he0'
  unfold inRb packPair
  have hidx : p0.val + (4 * p1.val + 16 * p2.val + 64 * p3.val) =
      p0.val + 4 * p1.val + 16 * p2.val + 64 * p3.val := by omega
  rw [← hidx]
  exact he0'

/-! ## Section 5: Proof That `τ(w)` Contains No Additive Cube -/

theorem tauW_no_additive_cube (i k : ℕ) (hk : 0 < k) :
    ¬ ((∑ j ∈ Finset.range k, tauW (i + j)) = (∑ j ∈ Finset.range k, tauW (i + k + j)) ∧
       (∑ j ∈ Finset.range k, tauW (i + k + j)) = (∑ j ∈ Finset.range k, tauW (i + 2 * k + j))) := by
  intro ⟨hsum1, hsum2⟩
  set i0 := i
  set i1 := i + k
  set i2 := i + 2 * k
  set i3 := i + 3 * k
  have hH1 : H i0 - 2 * H i1 + H i2 = 0 := by
    rw [H_range_sub, H_range_sub] at hsum1
    have h1 : i + k + k = i2 := by omega
    rw [h1] at hsum1; linarith
  have hH2 : H i1 - 2 * H i2 + H i3 = 0 := by
    rw [H_range_sub, H_range_sub] at hsum2
    have h1 : i + k + k = i2 := by omega
    have h2 : i + 2 * k + k = i3 := by omega
    rw [h1, h2] at hsum2; linarith
  set p0 := tauPos i0; set p1 := tauPos i1; set p2 := tauPos i2; set p3 := tauPos i3
  set r0 := i0 - tauLen p0; set r1 := i1 - tauLen p1
  set r2 := i2 - tauLen p2; set r3 := i3 - tauLen p3
  have hr0 : r0 < tauLenC (w p0).val := by rw [← tau_length_eq]; exact tauRem_lt i0
  have hr1 : r1 < tauLenC (w p1).val := by rw [← tau_length_eq]; exact tauRem_lt i1
  have hr2 : r2 < tauLenC (w p2).val := by rw [← tau_length_eq]; exact tauRem_lt i2
  have hr3 : r3 < tauLenC (w p3).val := by rw [← tau_length_eq]; exact tauRem_lt i3
  have hp01 : p0 ≤ p1 := tauPos_mono (by omega)
  have hp12 : p1 ≤ p2 := tauPos_mono (by omega)
  have hp23 : p2 ≤ p3 := tauPos_mono (by omega)
  by_cases hsame : p0 = p3
  · -- Case 1: entire cube lies inside a single image τ(w p0), ruled out by (H0)
    have hp1 : p1 = p0 := by omega
    have hp2 : p2 = p0 := by omega
    have hp3 : p3 = p0 := hsame.symm
    have hi0_eq : i0 = tauLen p0 + r0 := (Nat.add_sub_of_le (tauLen_tauPos_le i0)).symm
    have hi1_eq : i1 = tauLen p0 + r1 := by rw [← hp1]; exact (Nat.add_sub_of_le (tauLen_tauPos_le i1)).symm
    have hi2_eq : i2 = tauLen p0 + r2 := by rw [← hp2]; exact (Nat.add_sub_of_le (tauLen_tauPos_le i2)).symm
    have hi3_eq : i3 = tauLen p0 + r3 := by rw [← hp3]; exact (Nat.add_sub_of_le (tauLen_tauPos_le i3)).symm
    have hr1_eq : r1 = r0 + k := by omega
    have hr2_eq : r2 = r0 + 2 * k := by omega
    have hr3_eq : r3 = r0 + 3 * k := by omega
    have hH0_eq := H_decomp i0
    have hH1_eq := H_decomp i1
    have hH2_eq := H_decomp i2
    have hH3_eq := H_decomp i3
    change H i0 = gamma1 (P p0) + (tauPrefN (w p0).val r0 : ℤ) at hH0_eq
    change H i1 = gamma1 (P p1) + (tauPrefN (w p1).val r1 : ℤ) at hH1_eq
    change H i2 = gamma1 (P p2) + (tauPrefN (w p2).val r2 : ℤ) at hH2_eq
    change H i3 = gamma1 (P p3) + (tauPrefN (w p3).val r3 : ℤ) at hH3_eq
    rw [hp1, hr1_eq] at hH1_eq
    rw [hp2, hr2_eq] at hH2_eq
    rw [hp3, hr3_eq] at hH3_eq
    have hr3_lt : r0 + 3 * k < tauLenC (w p0).val := by rw [← hr3_eq, ← hp3]; exact hr3
    exact no_cube_in_single_tau (w p0) r0 k hk hr3_lt ⟨by linarith, by linarith⟩
  · -- Case 2: p0 < p3 — descend via ancestry to one of 9 seeds and contradict Rb!
    have hp03 : p0 < p3 := by omega
    rcases exists_ancestry p0 p1 p2 p3 hp01 hp12 hp23 hp03 with
      ⟨T, f0, f1, f2, f3, hf0, hf1, hf2, hf3, hstep, hseed⟩
    obtain ⟨sp⟩ := exists_spectralParams
    -- Terminal Gamma equations at t = T
    have hu_g0 : gamma0 (diff2 (f0 T) (f1 T) (f2 T)) = 2 * (r1 : ℤ) - (r0 : ℤ) - (r2 : ℤ) := by
      rw [hf0, hf1, hf2]; unfold diff2
      rw [gamma0_sub, gamma0_sub, gamma0_sub, ← tauLen_eq_gamma0, ← tauLen_eq_gamma0, ← tauLen_eq_gamma0]
      have h0 := tauLen_tauPos_le i0; have h1 := tauLen_tauPos_le i1; have h2 := tauLen_tauPos_le i2
      have : (i0 : ℤ) - 2 * i1 + i2 = 0 := by omega
      dsimp [r0, r1, r2, p0, p1, p2] at *; omega
    have hv_g0 : gamma0 (diff2 (f1 T) (f2 T) (f3 T)) = 2 * (r2 : ℤ) - (r1 : ℤ) - (r3 : ℤ) := by
      rw [hf1, hf2, hf3]; unfold diff2
      rw [gamma0_sub, gamma0_sub, gamma0_sub, ← tauLen_eq_gamma0, ← tauLen_eq_gamma0, ← tauLen_eq_gamma0]
      have h1 := tauLen_tauPos_le i1; have h2 := tauLen_tauPos_le i2; have h3 := tauLen_tauPos_le i3
      have : (i1 : ℤ) - 2 * i2 + i3 = 0 := by omega
      dsimp [r1, r2, r3, p1, p2, p3] at *; omega
    have hu_g1 : gamma1 (diff2 (f0 T) (f1 T) (f2 T)) =
        2 * (tauPrefN (w (f1 T)).val r1 : ℤ) - (tauPrefN (w (f0 T)).val r0 : ℤ) -
          (tauPrefN (w (f2 T)).val r2 : ℤ) := by
      rw [hf0, hf1, hf2]; unfold diff2
      rw [gamma1_sub, gamma1_sub, gamma1_sub]
      have h0 := H_decomp i0; have h1 := H_decomp i1; have h2 := H_decomp i2
      change H i0 = gamma1 (P p0) + (tauPrefN (w p0).val r0 : ℤ) at h0
      change H i1 = gamma1 (P p1) + (tauPrefN (w p1).val r1 : ℤ) at h1
      change H i2 = gamma1 (P p2) + (tauPrefN (w p2).val r2 : ℤ) at h2
      linarith
    have hv_g1 : gamma1 (diff2 (f1 T) (f2 T) (f3 T)) =
        2 * (tauPrefN (w (f2 T)).val r2 : ℤ) - (tauPrefN (w (f1 T)).val r1 : ℤ) -
          (tauPrefN (w (f3 T)).val r3 : ℤ) := by
      rw [hf1, hf2, hf3]; unfold diff2
      rw [gamma1_sub, gamma1_sub, gamma1_sub]
      have h1 := H_decomp i1; have h2 := H_decomp i2; have h3 := H_decomp i3
      change H i1 = gamma1 (P p1) + (tauPrefN (w p1).val r1 : ℤ) at h1
      change H i2 = gamma1 (P p2) + (tauPrefN (w p2).val r2 : ℤ) at h2
      change H i3 = gamma1 (P p3) + (tauPrefN (w p3).val r3 : ℤ) at h3
      linarith
    -- Expanding bounds at t = T
    have hT_u := terminal_th1_th2_bounds sp (diff2 (f0 T) (f1 T) (f2 T))
      (th3Norm_diff2 sp _ _ _) (w (f0 T)) (w (f1 T)) (w (f2 T)) r0 r1 r2
      (by rw [hf0]; exact hr0) (by rw [hf1]; exact hr1) (by rw [hf2]; exact hr2) hu_g0 hu_g1
    have hT_v := terminal_th1_th2_bounds sp (diff2 (f1 T) (f2 T) (f3 T))
      (th3Norm_diff2 sp _ _ _) (w (f1 T)) (w (f2 T)) (w (f3 T)) r1 r2 r3
      (by rw [hf1]; exact hr1) (by rw [hf2]; exact hr2) (by rw [hf3]; exact hr3) hv_g0 hv_g1
    -- Backward induction from t = T down to t = 0: |th1| ≤ 19/5, |th2| ≤ 25 for all t ≤ T
    have hbound_all : ∀ d ≤ T,
        (|th1 sp (diff2 (f0 (T - d)) (f1 (T - d)) (f2 (T - d)))| ≤ 19 / 5 ∧
         |th2 sp (diff2 (f0 (T - d)) (f1 (T - d)) (f2 (T - d)))| ≤ 25) ∧
        (|th1 sp (diff2 (f1 (T - d)) (f2 (T - d)) (f3 (T - d)))| ≤ 19 / 5 ∧
         |th2 sp (diff2 (f1 (T - d)) (f2 (T - d)) (f3 (T - d)))| ≤ 25) := by
      intro d
      induction d with
      | zero => intro _; simpa using ⟨hT_u, hT_v⟩
      | succ d ih =>
        intro hd
        have ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ := ih (by omega)
        set t := T - (d + 1)
        have ht_lt : t < T := by omega
        have ht_succ : t + 1 = T - d := by omega
        rcases hstep t ht_lt with ⟨hs0, hs1, hs2, hs3⟩
        rcases diff2_step (f0 (t + 1)) (f1 (t + 1)) (f2 (t + 1)) with
          ⟨l0, l1, l2, hl0, hl1, hl2, _, _, _, hdu⟩
        rcases diff2_step (f1 (t + 1)) (f2 (t + 1)) (f3 (t + 1)) with
          ⟨m1, m2, m3, hm1, hm2, hm3, _, _, _, hdv⟩
        rw [← hs0, ← hs1, ← hs2] at hdu
        rw [← hs1, ← hs2, ← hs3] at hdv
        rw [← ht_succ, hdu] at hu1 hu2
        rw [← ht_succ, hdv] at hv1 hv2
        exact ⟨step_bwd_th1_th2 sp _ l0 l1 l2 hl0 hl1 hl2 hu1 hu2,
               step_bwd_th1_th2 sp _ m1 m2 m3 hm1 hm2 hm3 hv1 hv2⟩
    -- Every step t ≤ T lies in InU
    have hinU_all : ∀ t ≤ T,
        InU (diff2 (f0 t) (f1 t) (f2 t)) ∧ InU (diff2 (f1 t) (f2 t) (f3 t)) := by
      intro t ht
      have hb := hbound_all (T - t) (by omega)
      rw [Nat.sub_sub_self ht] at hb
      exact ⟨spectral_implies_InU sp _ hb.1.1 hb.1.2 (th3Norm_diff2 sp _ _ _),
             spectral_implies_InU sp _ hb.2.1 hb.2.2 (th3Norm_diff2 sp _ _ _)⟩
    -- Forward induction from t = 0 to t = T: every step satisfies inR1 for both u and v
    have hinR1_all : ∀ t ≤ T,
        inR1 (w (f0 t)) (w (f1 t)) (w (f2 t)) (diff2 (f0 t) (f1 t) (f2 t)) ∧
        inR1 (w (f1 t)) (w (f2 t)) (w (f3 t)) (diff2 (f1 t) (f2 t) (f3 t)) := by
      intro t
      induction t with
      | zero => intro _; exact seed_inR1 hseed
      | succ t ih =>
        intro ht
        have ⟨hru, hrv⟩ := ih (by omega)
        have ⟨hu_t, hv_t⟩ := hinU_all t (by omega)
        have ⟨hu_s, hv_s⟩ := hinU_all (t + 1) ht
        rcases hstep t (by omega) with ⟨hs0, hs1, hs2, hs3⟩
        rcases diff2_step (f0 (t + 1)) (f1 (t + 1)) (f2 (t + 1)) with
          ⟨l0, l1, l2, hl0, hl1, hl2, he0, he1, he2, hdu⟩
        rcases diff2_step (f1 (t + 1)) (f2 (t + 1)) (f3 (t + 1)) with
          ⟨m1, m2, m3, hm1, hm2, hm3, hf1e, hf2e, hf3e, hdv⟩
        rw [← hs0] at he0 hdu; rw [← hs1] at he1 hdu; rw [← hs2] at he2 hdu
        rw [← hs1] at hf1e hdv; rw [← hs2] at hf2e hdv; rw [← hs3] at hf3e hdv
        rw [hdu] at hu_s ⊢
        rw [hdv] at hv_s ⊢
        exact ⟨r1_forward_closed hl0 hl1 hl2 he0 he1 he2 hu_t hu_s hru,
               r1_forward_closed hm1 hm2 hm3 hf1e hf2e hf3e hv_t hv_s hrv⟩
    -- At t = T, the terminal state belongs to Rb
    have hT_rb : inRb (w (f0 T)) (w (f1 T)) (w (f2 T)) (w (f3 T))
        (diff2 (f0 T) (f1 T) (f2 T)) (diff2 (f1 T) (f2 T) (f3 T)) := by
      have ⟨huT, hvT⟩ := hinU_all T le_rfl
      have ⟨hruT, hrvT⟩ := hinR1_all T le_rfl
      exact terminal_inRb huT hvT hruT hrvT r0 r1 r2 r3
        (by rw [hf0]; exact hr0) (by rw [hf1]; exact hr1)
        (by rw [hf2]; exact hr2) (by rw [hf3]; exact hr3)
        hu_g0 hu_g1 hv_g0 hv_g1
    -- Backward induction from t = T down to t = 0: state at t = 0 belongs to Rb
    have hrb_all : ∀ d ≤ T,
        inRb (w (f0 (T - d))) (w (f1 (T - d))) (w (f2 (T - d))) (w (f3 (T - d)))
          (diff2 (f0 (T - d)) (f1 (T - d)) (f2 (T - d)))
          (diff2 (f1 (T - d)) (f2 (T - d)) (f3 (T - d))) := by
      intro d
      induction d with
      | zero => intro _; simpa using hT_rb
      | succ d ih =>
        intro hd
        have hnext := ih (by omega)
        set t := T - (d + 1)
        have ht_lt : t < T := by omega
        have ht_succ : t + 1 = T - d := by omega
        rw [← ht_succ] at hnext
        rcases hstep t ht_lt with ⟨hs0, hs1, hs2, hs3⟩
        rcases parent_edge (f0 (t + 1)) with ⟨l0, hl0, he0, hP0⟩
        rcases parent_edge (f1 (t + 1)) with ⟨l1, hl1, he1, hP1⟩
        rcases parent_edge (f2 (t + 1)) with ⟨l2, hl2, he2, hP2⟩
        rcases parent_edge (f3 (t + 1)) with ⟨l3, hl3, he3, hP3⟩
        rw [← hs0] at he0 hP0; rw [← hs1] at he1 hP1
        rw [← hs2] at he2 hP2; rw [← hs3] at he3 hP3
        have hdu : diff2 (f0 (t + 1)) (f1 (t + 1)) (f2 (t + 1)) =
            stepVec (diff2 (f0 t) (f1 t) (f2 t)) l0 l1 l2 := by
          unfold diff2 stepVec; rw [hP0, hP1, hP2, Vec.ext_iff]; dsimp [matMul]; omega
        have hdv : diff2 (f1 (t + 1)) (f2 (t + 1)) (f3 (t + 1)) =
            stepVec (diff2 (f1 t) (f2 t) (f3 t)) l1 l2 l3 := by
          unfold diff2 stepVec; rw [hP1, hP2, hP3, Vec.ext_iff]; dsimp [matMul]; omega
        have ⟨hpu, hpv⟩ := hinU_all t (by omega)
        have ⟨hnu, hnv⟩ := hinU_all (t + 1) (by omega)
        have ⟨hru, hrv⟩ := hinR1_all t (by omega)
        rw [hdu] at hnu hnext
        rw [hdv] at hnv hnext
        exact rb_backward_closed hl0 hl1 hl2 hl3 he0 he1 he2 he3 hpu hpv hnu hnv hru hrv hnext
    have h0_rb := hrb_all T le_rfl
    rw [Nat.sub_self] at h0_rb
    exact seed_not_inRb hseed h0_rb

end AdditiveCubes013

/-! ## Main Theorems -/

/-- **Main Theorem.** Additive cubes are avoidable over `{0, 1, 3}`. -/
theorem additive_cubes_avoidable_013 :
    ∃ w : ℕ → ℤ, (∀ i, w i = 0 ∨ w i = 1 ∨ w i = 3) ∧
      ∀ i k : ℕ, 0 < k →
        ¬ ( (∑ j ∈ Finset.range k, w (i + j)) = (∑ j ∈ Finset.range k, w (i + k + j)) ∧
            (∑ j ∈ Finset.range k, w (i + k + j)) = (∑ j ∈ Finset.range k, w (i + 2 * k + j)) ) :=
  ⟨AdditiveCubes013.tauW, AdditiveCubes013.tauW_alphabet, AdditiveCubes013.tauW_no_additive_cube⟩

/-- **Affine Corollary.** Additive cubes are avoidable over `{0, 2, 3}` (via `t ↦ 3 - t`). -/
theorem additive_cubes_avoidable_023 :
    ∃ w : ℕ → ℤ, (∀ i, w i = 0 ∨ w i = 2 ∨ w i = 3) ∧
      ∀ i k : ℕ, 0 < k →
        ¬ ( (∑ j ∈ Finset.range k, w (i + j)) = (∑ j ∈ Finset.range k, w (i + k + j)) ∧
            (∑ j ∈ Finset.range k, w (i + k + j)) = (∑ j ∈ Finset.range k, w (i + 2 * k + j)) ) := by
  rcases additive_cubes_avoidable_013 with ⟨w, hα, hfree⟩
  refine ⟨fun i => 3 - w i, ?_, ?_⟩
  · intro i
    dsimp only
    rcases hα i with h | h | h <;> omega
  · intro i k hk ⟨h1, h2⟩
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
    exact hfree i k hk ⟨by linarith, by linarith⟩

