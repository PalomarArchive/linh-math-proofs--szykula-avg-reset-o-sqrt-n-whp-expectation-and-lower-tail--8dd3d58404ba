module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import PreimageAndCycles
public import BlueGraph

@[expose] public section

/-!
# WalkConcentration: Markov Operators, 2-Walk Means & Prefix-Capped Concentration

Formalizes Section 5 (Part A — operators, BFS tree-excess, and Lemma 5.1):
- Markov operators `P_α`, `M_{B,α}`, `Q_U`, `Q_U^{(-Z)}`, laws `μ_r, ν_d`, `Z_{d,2}`,
  resolvent sums `ψ_{B, L'}, ψ_{U, L'}, Δψ_{U, L'}`, return mass `H_{t₁}`, 2-Lipschitz
  ramp `g_τ` and `G_τ(h)`, forward BFS tree-excess `tx`, sinks `Z_sink`, and `B₀`.
- **Lemma 5.1(1)–(2):** 2-walk means, prefix-capped McDiarmid concentration for
  `G_{L2}, G_{G_τ}, G_red, G_ret, E_ν, E_{Z2}`, and telescoping bounds on `Q_U^d - M_{B,α}^d`.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Transition Operators & Walk Distributions -/

/-- One-step transition kernel `P_α(x, y) = (1 - α) 1_{δ_a(x)=y} + α 1_{δ_b(x)=y}`. -/
noncomputable def matP {n : ℕ} (A : BinaryDFA n) (x y : Fin n) : ℝ :=
  (if A false x = y then 1 - alphaTilt else 0) +
  (if A true x = y then alphaTilt else 0)

/-- Blue-killed transition kernel `M_{B,α}(x, y) = (1 - α) 1_{δ_a(x)=y} + α 1_{χ(x)=true} 1_{δ_b(x)=y}`. -/
noncomputable def matMB {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (x y : Fin n) : ℝ :=
  (if A false x = y then 1 - alphaTilt else 0) +
  (if χ x = true ∧ A true x = y then alphaTilt else 0)

/-- Partial-reveal transition kernel `Q_U(x, y)` allowing `b`-steps from `B ∪ U`. -/
noncomputable def matQU {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (U : Finset (Fin n)) (x y : Fin n) : ℝ :=
  (if A false x = y then 1 - alphaTilt else 0) +
  (if (χ x = true ∨ x ∈ U) ∧ A true x = y then alphaTilt else 0)

/-- Killed operator `Q_U^{(-Z)}(x, y) = 1_{x ∉ Z} Q_U(x, y) 1_{y ∉ Z}`. -/
noncomputable def matQUKilled {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) (x y : Fin n) : ℝ :=
  if x ∉ Z ∧ y ∉ Z then matQU A χ U x y else 0

/-- Matrix multiplication for `Fin n → Fin n → ℝ`. -/
noncomputable def matMul {n : ℕ} (M N : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ :=
  ∑ z : Fin n, M x z * N z y

/-- Matrix power `M^r` on `Fin n → Fin n → ℝ`. -/
noncomputable def matPow {n : ℕ} (M : Fin n → Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, x, y => if x = y then 1 else 0
  | r + 1, x, y => matMul (matPow M r) M x y

/-- Row sum `(M 1)(x) = ∑_y M(x, y)`. -/
noncomputable def rowSum {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n) : ℝ :=
  ∑ y : Fin n, M x y

/-- Uniform-start `r`-step distribution `μ_r(y) = n⁻¹ ∑_x P_α^r(x, y)`. -/
noncomputable def muDist {n : ℕ} (A : BinaryDFA n) (r : ℕ) (y : Fin n) : ℝ :=
  (∑ x : Fin n, matPow (matP A) r x y) / (n : ℝ)

/-- Uniform-start `d`-step blue-killed distribution `ν_d(y) = n⁻¹ ∑_x M_{B,α}^d(x, y)`. -/
noncomputable def nuDist {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ) (y : Fin n) : ℝ :=
  (∑ x : Fin n, matPow (matMB A χ) d x y) / (n : ℝ)

/-- Second moment of `d`-step blue survival `Z_{d,2} = n⁻¹ ∑_x (M_{B,α}^d 1)(x)²`. -/
noncomputable def Z_d2 {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ) : ℝ :=
  (∑ x : Fin n, rowSum (matPow (matMB A χ) d) x ^ 2) / (n : ℝ)

/-- Blue resolvent vector `ψ_{B, L'}(x) = ∑_{m=0}^{L'} (M_{B,α}^m 1)(x)`. -/
noncomputable def psiB {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (L' : ℕ) (x : Fin n) : ℝ :=
  ∑ m ∈ Finset.range (L' + 1), rowSum (matPow (matMB A χ) m) x

/-- Revealed resolvent vector `ψ_{U, L'}(x) = ∑_{m=0}^{L'} (Q_U^m 1)(x)`. -/
noncomputable def psiU {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (U : Finset (Fin n)) (L' : ℕ) (x : Fin n) : ℝ :=
  ∑ m ∈ Finset.range (L' + 1), rowSum (matPow (matQU A χ U) m) x

/-- Difference resolvent `Δψ_{U, L'}(x) = ψ_{U, L'}(x) - ψ_{B, L'}(x)`. -/
noncomputable def deltaPsiU {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (U : Finset (Fin n)) (L' : ℕ) (x : Fin n) : ℝ :=
  psiU A χ U L' x - psiB A χ L' x

/-- Single-`b`-deleted kernel `P_α^{(-v, b)}`. -/
noncomputable def matPDelB {n : ℕ} (A : BinaryDFA n) (v : Fin n) (x y : Fin n) : ℝ :=
  (if A false x = y then 1 - alphaTilt else 0) +
  (if x ≠ v ∧ A true x = y then alphaTilt else 0)

/-- Avoid-`(v, b)` arrival mass `μ̲_r(v) = n⁻¹ ∑_x (P_α^{(-v, b)})^r(x, v)`. -/
noncomputable def underlineMu {n : ℕ} (A : BinaryDFA n) (r : ℕ) (v : Fin n) : ℝ :=
  (∑ x : Fin n, matPow (matPDelB A v) r x v) / (n : ℝ)

/-- Return mass defect `H_r = ∑_v (μ_r(v) - μ̲_r(v))`. -/
noncomputable def returnMassH {n : ℕ} (A : BinaryDFA n) (r : ℕ) : ℝ :=
  ∑ v : Fin n, (muDist A r v - underlineMu A r v)

/-- 2-Lipschitz ramp `g_τ(u)`: `0` on `[0, τ/2]`, `2(u - τ/2)` on `(τ/2, τ]`, `u` on `(τ, ∞)`. -/
noncomputable def rampG (τ u : ℝ) : ℝ :=
  if u ≤ τ / 2 then 0
  else if u ≤ τ then 2 * (u - τ / 2)
  else u

/-- Average heavy-entry mass `G_τ(h) = n⁻¹ ∑_{x, y} g_τ(P_α^h(x, y))`. -/
noncomputable def heavyMassG {n : ℕ} (A : BinaryDFA n) (τ : ℝ) (h : ℕ) : ℝ :=
  (∑ x : Fin n, ∑ y : Fin n, rampG τ (matPow (matP A) h x y)) / (n : ℝ)

/-- Total variation distance `‖π - π'‖_TV = (1/2) ∑_y |π(y) - π'(y)|`. -/
noncomputable def tvDist {n : ℕ} (π π' : Fin n → ℝ) : ℝ :=
  (∑ y : Fin n, |π y - π' y|) / 2

/-- Squared `ℓ²`-norm `‖π‖₂² = ∑_y π(y)²`. -/
noncomputable def l2NormSq {n : ℕ} (π : Fin n → ℝ) : ℝ :=
  ∑ y : Fin n, π y ^ 2

/-! ## Forward BFS Tree-Excess & Excision Set `B₀` -/

/-- Depth-`r` forward BFS vertex set `V_r(x)` from `x`. -/
def bfsVerts {n : ℕ} (A : BinaryDFA n) (x : Fin n) : ℕ → Finset (Fin n)
  | 0 => {x}
  | r + 1 =>
    let prev := bfsVerts A x r
    prev ∪ prev.image (A false) ∪ prev.image (A true)

/-- Depth-`r` forward BFS labeled directed edge count `|E_r(x)| = 2 |V_{r-1}(x)|` (for `r ≥ 1`). -/
def bfsEdgeCount {n : ℕ} (A : BinaryDFA n) (x : Fin n) : ℕ → ℕ
  | 0 => 0
  | r + 1 => 2 * (bfsVerts A x r).card

/-- Tree-excess `tx(G_x^lab(r)) = |E_r(x)| - |V_r(x)| + 1`. -/
def treeExcess {n : ℕ} (A : BinaryDFA n) (x : Fin n) (r : ℕ) : ℕ :=
  bfsEdgeCount A x r + 1 - (bfsVerts A x r).card

/-- Sink vertices `Z_sink = {v : δ_a(v) = v ∧ δ_b(v) = v}`. -/
def sinkVerts {n : ℕ} (A : BinaryDFA n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => A false v = v ∧ A true v = v)

/-- Excision set `B₀ = {x : tx(G_x^lab(R₀)) ≥ 3 ∨ (Z_sink ∩ V_{R₀}(x)).Nonempty}`. -/
noncomputable def excisionB0 {n : ℕ} (A : BinaryDFA n) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun x =>
    3 ≤ treeExcess A x (R0Param n) ∨ (sinkVerts A ∩ bfsVerts A x (R0Param n)).Nonempty)

/-! ## Concentration Events & Lemma 5.1 -/

/-- `G_{L²}`: `max_{0 ≤ r ≤ t₁} n ‖μ_r‖₂² ≤ 2.22`. -/
def eventGL2 (n : ℕ) (A : BinaryDFA n) : Prop :=
  ∀ r ≤ t1Param n, (n : ℝ) * l2NormSq (muDist A r) ≤ 222 / 100

/-- `G_{G_τ}`: `G_τ(h₂) ≤ 0.0032`. -/
def eventGGtau (n : ℕ) (A : BinaryDFA n) : Prop :=
  heavyMassG A (tauParam n) (h2Param n) ≤ 32 / 10000

/-- `G_red`: `min_{r ∈ {h₂, t₁}} μ_r(R) ≥ 0.247`. -/
def eventGred (n : ℕ) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  (∀ r, (r = h2Param n ∨ r = t1Param n) →
    (247 / 1000 : ℝ) ≤ ∑ v ∈ Finset.univ.filter (fun v => χ v = false), muDist A r v)

/-- `G_ret`: `H_{t₁} ≤ 0.002`. -/
def eventGret (n : ℕ) (A : BinaryDFA n) : Prop :=
  returnMassH A (t1Param n) ≤ 2 / 1000

/-- `E_ν`: `∀ 0 ≤ d < D_ν, n ‖ν_d‖₂² ≤ 2.60 · (0.91)^{2d}`. -/
def eventEnu (n : ℕ) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  ∀ d < D_nu, (n : ℝ) * l2NormSq (nuDist A χ d) ≤ (260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d))

/-- `E_{Z2}`: `∑_{d=0}^{L_max} Z_{d,2}^{1/2} < 11.6` and `∑_{d=D_ν}^{L_max} Z_{d,2}^{1/2} ≤ 12.0 · 0.91^{D_ν}`. -/
def eventEZ2 (n : ℕ) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  (∑ d ∈ Finset.range (L_max n + 1), Real.sqrt (Z_d2 A χ d) < 116 / 10) ∧
  (∑ d ∈ Finset.Icc D_nu (L_max n), Real.sqrt (Z_d2 A χ d) ≤
    12 * ((91 / 100 : ℝ) ^ D_nu))

/-! ## Product-Space Bridges & Slot McDiarmid Helpers -/

private lemma prob_mapEquiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P : FinProb Ω₁) (e : Ω₁ ≃ Ω₂) (E : Ω₂ → Prop) :
    (P.mapEquiv e).prob E = P.prob (fun x => E (e x)) := by
  classical
  simp only [FinProb.prob, FinProb.mapEquiv]
  refine Finset.sum_nbij e.symm ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa using hy
  · intro y₁ _ y₂ _ h
    exact e.symm.injective h
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨e x, by simp [hx], e.symm_apply_apply x⟩
  · intro y _
    rfl

private lemma expect_mapEquiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P : FinProb Ω₁) (e : Ω₁ ≃ Ω₂) (f : Ω₂ → ℝ) :
    (P.mapEquiv e).expect f = P.expect (fun x => f (e x)) := by
  simp only [FinProb.expect, FinProb.mapEquiv]
  rw [← Equiv.sum_comp e (fun y => P.weight (e.symm y) * f y)]
  simp

private lemma prob_prod_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P : FinProb Ω₁) (Q : FinProb Ω₂) (E : Ω₁ → Prop) :
    (P.prod Q).prob (fun p => E p.1) = P.prob E := by
  classical
  simp only [FinProb.prob, FinProb.prod]
  rw [show Finset.univ.filter (fun p : Ω₁ × Ω₂ => E p.1) =
      (Finset.univ.filter E) ×ˢ (Finset.univ : Finset Ω₂) by
    ext ⟨a, b⟩; simp]
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum, Q.sum_one, mul_one]

private lemma prob_prod_eq_expect {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P : FinProb Ω₁) (Q : FinProb Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    (P.prod Q).prob E = P.expect (fun a => Q.prob (fun b => E (a, b))) := by
  classical
  simp only [FinProb.prob, FinProb.expect, FinProb.prod]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

private def SlotType (n : ℕ) : Bool × Fin n → Type
  | (false, _) => Fin n
  | (true, _) => Fin n × Bool

private instance instFintypeSlotType (n : ℕ) (p : Bool × Fin n) : Fintype (SlotType n p) := by
  rcases p with ⟨c, v⟩
  cases c <;> dsimp [SlotType] <;> infer_instance

private noncomputable def slotProb (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∀ p : Bool × Fin n, FinProb (SlotType n p)
  | (false, _) => FinProb.uniform (Ω := Fin n)
  | (true, _) => (FinProb.uniform (Ω := Fin n)).prod (FinProb.bernoulli θ h0 h1)

private def dfaColorEquivSlot (n : ℕ) :
    (BinaryDFA n × (Fin n → Bool)) ≃ (∀ p : Bool × Fin n, SlotType n p) where
  toFun p := fun q => match q with
    | (false, v) => p.1 false v
    | (true, v) => (p.1 true v, p.2 v)
  invFun s :=
    (fun c v => match c with
      | false => s (false, v)
      | true => (s (true, v)).1,
     fun v => (s (true, v)).2)
  left_inv p := by
    rcases p with ⟨A, χ⟩
    ext c v
    · cases c <;> rfl
    · rfl
  right_inv s := by
    funext ⟨c, v⟩
    cases c <;> rfl

private lemma finProb_ext {Ω : Type*} [Fintype Ω] {P Q : FinProb Ω}
    (h : ∀ ω, P.weight ω = Q.weight ω) : P = Q := by
  cases P; cases Q
  simp only [FinProb.mk.injEq]
  exact funext h

private lemma dfaColorProb_eq_mapEquiv_slot (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    dfaColorProb n θ h0 h1 =
      (FinProb.pi (slotProb n θ h0 h1)).mapEquiv (dfaColorEquivSlot n).symm := by
  apply finProb_ext
  rintro ⟨A, χ⟩
  simp only [dfaColorProb, dfaProb_eq_mapEquiv_pi, FinProb.prod, FinProb.mapEquiv, FinProb.pi,
    Equiv.symm_symm]
  rw [Fintype.prod_prod_type (f := fun p : Bool × Fin n => (slotProb n θ h0 h1 p).weight _)]
  rw [Fintype.prod_prod_type (f := fun p : Bool × Fin n =>
    (FinProb.uniform (Ω := Fin n)).weight ((dfaEquivPi n) A p))]
  simp only [Fintype.prod_bool, dfaEquivPi, dfaColorEquivSlot, slotProb, FinProb.prod,
    Equiv.coe_fn_mk]
  rw [Finset.prod_mul_distrib]
  ring

private lemma mcdiarmid_dfaProb_upper {n : ℕ} [NeZero n]
    (f : BinaryDFA n → ℝ) {C t : ℝ} (hC : 0 < C) (ht : 0 ≤ t)
    (hdiff : ∀ (A A' : BinaryDFA n) (c : Bool) (v : Fin n),
      (∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u) → |f A - f A'| ≤ C) :
    (dfaProb n).prob (fun A => t ≤ f A - (dfaProb n).expect f) ≤
      Real.exp (-t ^ 2 / ((n : ℝ) * C ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [dfaProb_eq_mapEquiv_pi n, prob_mapEquiv, expect_mapEquiv]
  set P := fun _ : Bool × Fin n => FinProb.uniform (Ω := Fin n)
  have hden : 0 < ∑ _ : Bool × Fin n, C ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  have hmc := FinProb.mcdiarmid_upper P (fun s => f ((dfaEquivPi n).symm s))
    (fun _ => C) (fun _ => hC.le) ?_ ht hden
  · refine le_trans hmc ?_
    have hsum : ∑ _ : Bool × Fin n, C ^ 2 = 2 * (n : ℝ) * C ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [hsum]
    have hrat : -2 * t ^ 2 / (2 * (n : ℝ) * C ^ 2) = -t ^ 2 / ((n : ℝ) * C ^ 2) := by
      field_simp
    rw [hrat]
  · intro s ⟨c, v⟩ y
    refine hdiff ((dfaEquivPi n).symm s) ((dfaEquivPi n).symm (Function.update s (c, v) y)) c v ?_
    intro c' u hne
    simp only [dfaEquivPi, Equiv.coe_fn_symm_mk]
    rw [Function.update_of_ne hne]

private lemma mcdiarmid_dfaColorProb_upper {n : ℕ} [NeZero n]
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (f : BinaryDFA n × (Fin n → Bool) → ℝ) {C t : ℝ} (hC : 0 < C) (ht : 0 ≤ t)
    (hdiff : ∀ (A A' : BinaryDFA n) (χ χ' : Fin n → Bool) (c : Bool) (v : Fin n),
      (∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u) →
      (∀ u, (c = false ∨ u ≠ v) → χ u = χ' u) →
      |f (A, χ) - f (A', χ')| ≤ C) :
    (dfaColorProb n θ h0 h1).prob
      (fun p => t ≤ f p - (dfaColorProb n θ h0 h1).expect f) ≤
      Real.exp (-t ^ 2 / ((n : ℝ) * C ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [dfaColorProb_eq_mapEquiv_slot n θ h0 h1, prob_mapEquiv, expect_mapEquiv]
  have hden : 0 < ∑ _ : Bool × Fin n, C ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  have hmc := FinProb.mcdiarmid_upper (slotProb n θ h0 h1)
    (fun s => f ((dfaColorEquivSlot n).symm s))
    (fun _ => C) (fun _ => hC.le) ?_ ht hden
  · refine le_trans hmc ?_
    have hsum : ∑ _ : Bool × Fin n, C ^ 2 = 2 * (n : ℝ) * C ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [hsum]
    have hrat : -2 * t ^ 2 / (2 * (n : ℝ) * C ^ 2) = -t ^ 2 / ((n : ℝ) * C ^ 2) := by
      field_simp
    rw [hrat]
  · intro s ⟨c, v⟩ y
    refine hdiff ((dfaColorEquivSlot n).symm s).1 ((dfaColorEquivSlot n).symm (Function.update s (c, v) y)).1
      ((dfaColorEquivSlot n).symm s).2 ((dfaColorEquivSlot n).symm (Function.update s (c, v) y)).2 c v ?_ ?_
    · intro c' u hne
      cases c'
      · change s (false, u) = Function.update s (c, v) y (false, u)
        rw [Function.update_of_ne hne]
      · change (s (true, u)).1 = (Function.update s (c, v) y (true, u)).1
        rw [Function.update_of_ne hne]
    · intro u hu
      have hne : (true, u) ≠ (c, v) := by
        intro heq
        have ⟨hc, hv⟩ := Prod.mk.inj heq
        rcases hu with rfl | hne'
        · exact Bool.noConfusion hc
        · exact hne' hv
      change (s (true, u)).2 = (Function.update s (c, v) y (true, u)).2
      rw [Function.update_of_ne hne]

/-! ## Parameter Bounds for `n ≥ N₀ = 2^500` -/

private lemma log_two_bounds : (2 / 3 : ℝ) < Real.log 2 ∧ Real.log 2 < (3 / 4 : ℝ) := by
  constructor
  · have h1 : Real.exp (1 / 20 : ℝ) ≤ (20 / 19 : ℝ) := by
      have hneg := Real.add_one_le_exp (-(1 / 20 : ℝ))
      have hinv : Real.exp (1 / 20 : ℝ) = (Real.exp (-(1 / 20 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [hinv]
      have hpos : (0 : ℝ) < 19 / 20 := by norm_num
      have hle : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by linarith
      calc (Real.exp (-(1 / 20 : ℝ)))⁻¹ ≤ (19 / 20 : ℝ)⁻¹ := inv_anti₀ hpos hle
        _ = 20 / 19 := by norm_num
    have h40 : Real.exp 2 < 8 := by
      calc Real.exp 2 = (Real.exp (1 / 20 : ℝ)) ^ (40 : ℕ) := by
            rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (20 / 19 : ℝ) ^ (40 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le h1 40
        _ < 8 := by norm_num
    have hlog := Real.log_lt_log (Real.exp_pos 2) h40
    rw [Real.log_exp, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 7
    have h16 : (16 : ℝ) < Real.exp 3 := by
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hlog := Real.log_lt_log (by norm_num) h16
    rw [Real.log_exp, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow] at hlog
    push_cast at hlog
    linarith

private lemma n_ge_pow_500 {n : ℕ} (hn : N0 ≤ n) : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by
  have h : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [N0, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

private lemma n_pos_of_N0 {n : ℕ} (hn : N0 ≤ n) : (0 : ℝ) < (n : ℝ) :=
  lt_of_lt_of_le (by positivity) (n_ge_pow_500 hn)

private lemma log_n_pos {n : ℕ} (hn : N0 ≤ n) : 0 < Real.log (n : ℝ) := by
  have h := log_ge_346 hn
  linarith only [h]

private lemma log2Real_le_two_log {n : ℕ} (hn : N0 ≤ n) :
    log2Real n ≤ (3 / 2 : ℝ) * Real.log (n : ℝ) := by
  unfold log2Real
  have hl2 := log_two_bounds.1
  have hln := log_n_pos hn
  rw [div_le_iff₀ (by linarith only [hl2])]
  nlinarith only [hl2, hln]

private lemma log_le_div_50 {u : ℝ} (hu : 500 ≤ u) : Real.log u ≤ u / 50 := by
  have h1 : Real.log (500 : ℝ) ≤ 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith only [hsum]
    have h7 : (500 : ℝ) ≤ (27 / 10 : ℝ) ^ (7 : ℕ) := by norm_num
    calc (500 : ℝ) ≤ (27 / 10 : ℝ) ^ (7 : ℕ) := h7
      _ ≤ (Real.exp 1) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) he 7
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.log (u / 500) ≤ u / 500 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith only [hu])
  have hsplit : Real.log u = Real.log 500 + Real.log (u / 500) := by
    rw [← Real.log_mul (by norm_num) (by linarith only [hu])]
    congr 1; ring
  linarith only [h1, h2, hsplit, hu]

private lemma L_max_le_12_log_sq {n : ℕ} (hn : N0 ≤ n) :
    (L_max n : ℝ) ≤ 12 * (Real.log (n : ℝ)) ^ 2 := by
  have h500 := log2Real_ge_500 hn
  have hln := log_ge_346 hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [h500])
  have hl2 := log_two_bounds.1
  have hlog2 : log2Real n ≤ (3 / 2 : ℝ) * Real.log (n : ℝ) := log2Real_le_two_log hn
  have hloglog : Real.log (log2Real n) / Real.log 2 ≤ (3 / 100 : ℝ) * log2Real n := by
    rw [div_le_iff₀ (by linarith only [hl2])]
    have h50 := log_le_div_50 h500
    nlinarith only [h50, hl2, h500]
  have hlog_nn : 0 ≤ Real.log (log2Real n) := Real.log_nonneg (by linarith only [h500])
  have hceil : (L_max n : ℝ) <
      175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) + 1 := by
    unfold L_max
    refine Nat.ceil_lt_add_one ?_
    rw [hmax]
    have hl2_pos : 0 < Real.log 2 := by linarith only [hl2]
    have h500_nn : 0 ≤ log2Real n := by linarith only [h500]
    positivity
  rw [hmax] at hceil
  have hprod : 175 * log2Real n * (Real.log (log2Real n) / Real.log 2) ≤
      175 * ((3 / 2 : ℝ) * Real.log (n : ℝ)) * ((3 / 100 : ℝ) * ((3 / 2 : ℝ) * Real.log (n : ℝ))) := by
    have h2 : Real.log (log2Real n) / Real.log 2 ≤ (3 / 100 : ℝ) * ((3 / 2 : ℝ) * Real.log (n : ℝ)) := by
      linarith only [hloglog, hlog2]
    have h3 : 0 ≤ Real.log (log2Real n) / Real.log 2 := div_nonneg hlog_nn (by linarith only [hl2])
    nlinarith only [h500, hlog2, h2, h3, hln]
  nlinarith only [hceil, hprod, hln]

private lemma K_pre_le_5000_log_6 {n : ℕ} (hn : N0 ≤ n) :
    (K_pre n : ℝ) ≤ 5000 * (Real.log (n : ℝ)) ^ 6 := by
  have hln := log_ge_346 hn
  have hL := L_max_le_12_log_sq hn
  have hL_nn : (0 : ℝ) ≤ (L_max n : ℝ) := Nat.cast_nonneg _
  have hl2_ub := log_two_bounds.2
  have hl2_pos : 0 < Real.log 2 := by linarith only [log_two_bounds.1]
  have hceil : (K_pre n : ℝ) <
      2 * ((L_max n : ℝ) + 1) ^ 2 * (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) + 1 := by
    unfold K_pre
    refine Nat.ceil_lt_add_one ?_
    have hln_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [hln]
    positivity
  have hL1 : (L_max n : ℝ) + 1 ≤ 13 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hL, hln]
  have hL2 : ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) ≤ 10 * (Real.log (n : ℝ)) ^ 2 := by
    nlinarith only [hL, hL_nn, hln, hl2_ub]
  have hsq : ((L_max n : ℝ) + 1) ^ 2 ≤ (13 * (Real.log (n : ℝ)) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hL_nn]) hL1 2
  have hprod : 2 * ((L_max n : ℝ) + 1) ^ 2 *
      (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) ≤
      2 * (13 * (Real.log (n : ℝ)) ^ 2) ^ 2 * (10 * (Real.log (n : ℝ)) ^ 2) := by
    have hnn1 : 0 ≤ ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) := by
      have hln_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [hln]
      positivity
    nlinarith only [hsq, hL2, hnn1]
  have hpow6 : (Real.log (n : ℝ)) ^ 6 ≥ 1 := by
    have : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hln]
    exact one_le_pow₀ this
  have hring : 2 * (13 * (Real.log (n : ℝ)) ^ 2) ^ 2 * (10 * (Real.log (n : ℝ)) ^ 2) =
      3380 * (Real.log (n : ℝ)) ^ 6 := by ring
  linarith only [hceil, hprod, hpow6, hring]

private lemma h2Param_le_t1Param {n : ℕ} : h2Param n ≤ t1Param n := by
  have hk : 1 ≤ kMix n := by unfold kMix; omega
  have ht : h2Param n ≤ tStar n := by unfold tStar; omega
  calc h2Param n ≤ tStar n := ht
    _ = 1 * tStar n := (one_mul _).symm
    _ ≤ kMix n * tStar n := Nat.mul_le_mul_right _ hk

private lemma t1Param_le_L_max {n : ℕ} (hn : N0 ≤ n) : t1Param n ≤ L_max n := by
  have h500 := log2Real_ge_500 hn
  have hln := log_ge_346 hn
  have hl2 := log_two_bounds
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [h500])
  have htS : (tStar n : ℝ) ≤ (7 / 5 : ℝ) * log2Real n := by
    have := tStar_add_one_le hn; linarith only [this]
  have hlog2_nn : 0 ≤ Real.log (log2Real n) := Real.log_nonneg (by linarith only [h500])
  have hkm : (kMix n : ℝ) ≤ 25 * (Real.log (log2Real n) / Real.log 2) := by
    have hlog2_ge : (8 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
      rw [le_div_iff₀ (by linarith only [hl2.1])]
      have h256 : (256 : ℝ) ≤ log2Real n := by linarith only [h500]
      have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
        ring
      have hmono : Real.log 256 ≤ Real.log (log2Real n) :=
        Real.log_le_log (by norm_num) h256
      linarith only [hlog256, hmono]
    have hlnln : Real.log (Real.log (n : ℝ)) ≤ Real.log (log2Real n) := by
      apply Real.log_le_log (by linarith only [hln])
      unfold log2Real
      rw [le_div_iff₀ (by linarith only [hl2.1])]
      nlinarith only [hl2.2, hln]
    have hkceil : (kMix n : ℝ) < (4 / 5 : ℝ) * Real.log (Real.log (n : ℝ)) + 20 := by
      unfold kMix
      have h1 : (Nat.ceil ((4 / 5 : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) <
          (4 / 5 : ℝ) * Real.log (Real.log (n : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by
          have : 1 ≤ Real.log (n : ℝ) := by linarith only [hln]
          exact mul_nonneg (by norm_num) (Real.log_nonneg this))
      push_cast
      linarith only [h1]
    have hrl : Real.log (log2Real n) ≤ Real.log (log2Real n) / Real.log 2 := by
      rw [le_div_iff₀ (by linarith only [hl2.1])]
      nlinarith only [hl2.2, hlog2_nn]
    linarith only [hkceil, hlnln, hrl, hlog2_ge]
  have hprod : (t1Param n : ℝ) ≤ (L_max n : ℝ) := by
    have h1 : (t1Param n : ℝ) = (kMix n : ℝ) * (tStar n : ℝ) := by unfold t1Param; push_cast; rfl
    have h2 : 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) ≤ (L_max n : ℝ) :=
      Nat.le_ceil _
    rw [hmax] at h2
    rw [h1]
    have hnn : 0 ≤ (tStar n : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ Real.log (log2Real n) / Real.log 2 :=
      div_nonneg hlog2_nn (by linarith only [hl2.1])
    calc (kMix n : ℝ) * (tStar n : ℝ)
        ≤ (25 * (Real.log (log2Real n) / Real.log 2)) * ((7 / 5 : ℝ) * log2Real n) :=
          mul_le_mul hkm htS hnn (by positivity)
      _ = 35 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by ring
      _ ≤ 175 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by nlinarith only [h500, hnn2]
      _ ≤ (L_max n : ℝ) := h2
  exact Nat.cast_le.mp hprod

private lemma D_nu_le_L_max {n : ℕ} (hn : N0 ≤ n) : D_nu ≤ L_max n := by
  have h500 := log2Real_ge_500 hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [h500])
  have h1 : (1 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
    rw [le_div_iff₀ (by linarith only [log_two_bounds.1])]
    rw [one_mul]
    exact Real.log_le_log (by norm_num) (by linarith only [h500])
  have h2 : 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) ≤ (L_max n : ℝ) :=
    Nat.le_ceil _
  rw [hmax] at h2
  have h3 : (D_nu : ℝ) ≤ (L_max n : ℝ) := by
    unfold D_nu; push_cast; nlinarith only [h500, h1, h2]
  exact Nat.cast_le.mp h3

private lemma log_pow_le_quarter_exp {n : ℕ} (hn : N0 ≤ n) (k : ℕ) :
    (Real.log (n : ℝ)) ^ k ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (Real.log (n : ℝ) / 4) := by
  have hln_nn : 0 ≤ Real.log (n : ℝ) / 4 := by linarith only [log_ge_346 hn]
  have h := Real.pow_div_factorial_le_exp (Real.log (n : ℝ) / 4) hln_nn k
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  have h4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ h4] at h
  linarith only [h, show Real.exp (Real.log (n : ℝ) / 4) * (k.factorial : ℝ) * (4 : ℝ) ^ k =
    (4 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (Real.log (n : ℝ) / 4) by ring]

private lemma n_div_quarter_exp_ge {n : ℕ} (hn : N0 ≤ n) :
    (2 : ℝ) ^ (375 : ℕ) ≤ (n : ℝ) / Real.exp (Real.log (n : ℝ) / 4) := by
  have hn_pos := n_pos_of_N0 hn
  have hexp_pos : 0 < Real.exp (Real.log (n : ℝ) / 4) := Real.exp_pos _
  have hq4 : (Real.exp (Real.log (n : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
    rw [← Real.exp_nat_mul]
    have : (4 : ℕ) * (Real.log (n : ℝ) / 4) = Real.log (n : ℝ) := by push_cast; ring
    rw [this, Real.exp_log hn_pos]
  have h2_125 : (2 : ℝ) ^ (125 : ℕ) ≤ Real.exp (Real.log (n : ℝ) / 4) := by
    have h4le : ((2 : ℝ) ^ (125 : ℕ)) ^ (4 : ℕ) ≤ (Real.exp (Real.log (n : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [← pow_mul, hq4]
      exact n_ge_pow_500 hn
    by_contra hlt
    push Not at hlt
    have : (Real.exp (Real.log (n : ℝ) / 4)) ^ (4 : ℕ) < ((2 : ℝ) ^ (125 : ℕ)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt hexp_pos.le (by norm_num)
    linarith only [h4le, this]
  have hcube : (2 : ℝ) ^ (375 : ℕ) ≤ (Real.exp (Real.log (n : ℝ) / 4)) ^ (3 : ℕ) := by
    calc (2 : ℝ) ^ (375 : ℕ) = ((2 : ℝ) ^ (125 : ℕ)) ^ (3 : ℕ) := by rw [← pow_mul]
      _ ≤ (Real.exp (Real.log (n : ℝ) / 4)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) h2_125 3
  rw [le_div_iff₀ hexp_pos]
  calc (2 : ℝ) ^ (375 : ℕ) * Real.exp (Real.log (n : ℝ) / 4)
      ≤ (Real.exp (Real.log (n : ℝ) / 4)) ^ (3 : ℕ) * Real.exp (Real.log (n : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hcube hexp_pos.le
    _ = (Real.exp (Real.log (n : ℝ) / 4)) ^ (4 : ℕ) := by ring
    _ = (n : ℝ) := hq4

private lemma n_mul_gammaAlpha_h2_le {n : ℕ} (hn : N0 ≤ n) :
    (n : ℝ) * gammaAlpha ^ (h2Param n) ≤ 1 / 100 := by
  have hn_pos := n_pos_of_N0 hn
  have hγ_pos : 0 < gammaAlpha := by unfold gammaAlpha; norm_num
  have hγ_lt1 : gammaAlpha < 1 := by unfold gammaAlpha; norm_num
  have h113 : gammaAlpha ^ (113 : ℕ) ≤ (1 / 2 : ℝ) ^ (100 : ℕ) := by
    unfold gammaAlpha; norm_num
  have hlogγ : 113 * Real.log gammaAlpha ≤ -(100 * Real.log 2) := by
    have h1 : Real.log (gammaAlpha ^ (113 : ℕ)) ≤ Real.log ((1 / 2 : ℝ) ^ (100 : ℕ)) :=
      Real.log_le_log (by positivity) h113
    rw [Real.log_pow, Real.log_pow, one_div, Real.log_inv] at h1
    push_cast at h1
    linarith only [h1]
  set m := Nat.ceil ((113 / 100 : ℝ) * log2Real n)
  have hm : (113 / 100 : ℝ) * log2Real n ≤ (m : ℝ) := Nat.le_ceil _
  have hlog_neg : Real.log gammaAlpha < 0 := Real.log_neg hγ_pos hγ_lt1
  have hm_log : (m : ℝ) * Real.log gammaAlpha ≤ -Real.log (n : ℝ) := by
    have h1 : (m : ℝ) * Real.log gammaAlpha ≤ ((113 / 100 : ℝ) * log2Real n) * Real.log gammaAlpha :=
      mul_le_mul_of_nonpos_right hm hlog_neg.le
    have h2 : ((113 / 100 : ℝ) * log2Real n) * Real.log gammaAlpha =
        (Real.log (n : ℝ) / (100 * Real.log 2)) * (113 * Real.log gammaAlpha) := by
      unfold log2Real; ring
    have h3 : (Real.log (n : ℝ) / (100 * Real.log 2)) * (113 * Real.log gammaAlpha) ≤
        (Real.log (n : ℝ) / (100 * Real.log 2)) * (-(100 * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hlogγ (div_nonneg (log_n_pos hn).le (by linarith only [log_two_bounds.1]))
    have h4 : (Real.log (n : ℝ) / (100 * Real.log 2)) * (-(100 * Real.log 2)) = -Real.log (n : ℝ) := by
      have hl2 : (100 * Real.log 2 : ℝ) ≠ 0 := by linarith only [log_two_bounds.1]
      field_simp
    linarith only [h1, h2, h3, h4]
  have hpow_m : gammaAlpha ^ m ≤ (n : ℝ)⁻¹ := by
    rw [← Real.exp_log (pow_pos hγ_pos m), Real.log_pow, ← Real.exp_log hn_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr hm_log
  have hγ8 : gammaAlpha ^ (8 : ℕ) ≤ 1 / 100 := by unfold gammaAlpha; norm_num
  have hh2 : h2Param n = m + 8 := rfl
  rw [hh2, pow_add]
  calc (n : ℝ) * (gammaAlpha ^ m * gammaAlpha ^ (8 : ℕ))
      = ((n : ℝ) * gammaAlpha ^ m) * gammaAlpha ^ (8 : ℕ) := by ring
    _ ≤ ((n : ℝ) * (n : ℝ)⁻¹) * (1 / 100 : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hpow_m hn_pos.le
        · exact hγ8
        · positivity
        · positivity
    _ = 1 / 100 := by rw [mul_inv_cancel₀ hn_pos.ne', one_mul]

/-! ## Sequential Walk Tracing & Exact Partial-DFA Conditioning (`extProb`) -/

/-- Word weight `ℙ_α(w)` for `w : Fin r → Bool`. -/
private noncomputable def wordWeight {r : ℕ} (w : Fin r → Bool) : ℝ :=
  ∏ i : Fin r, if w i then alphaTilt else 1 - alphaTilt

private lemma wordWeight_nonneg {r : ℕ} (w : Fin r → Bool) : 0 ≤ wordWeight w := by
  unfold wordWeight alphaTilt
  exact Finset.prod_nonneg fun i _ => by cases w i <;> norm_num

private lemma sum_wordWeight {r : ℕ} : ∑ w : Fin r → Bool, wordWeight w = 1 := by
  unfold wordWeight
  rw [← Fintype.prod_sum (fun (_ : Fin r) (b : Bool) => if b then alphaTilt else 1 - alphaTilt)]
  simp

/-- Sequential walk tracer recording revealed slots `S`, visited vertices `V`,
fresh-step collision count `c`, and final vertex `endV`. -/
private def traceWalk {n : ℕ} (A : BinaryDFA n) :
    Finset (Bool × Fin n) → Finset (Fin n) → List Bool → Fin n →
    Finset (Bool × Fin n) × Finset (Fin n) × ℕ × Fin n
  | S, V, [], x => (S, V, 0, x)
  | S, V, c :: ws, x =>
    let y := A c x
    if (c, x) ∈ S then
      traceWalk A S V ws y
    else
      let hit := if y ∈ V then 1 else 0
      let res := traceWalk A (insert (c, x) S) (insert y V) ws y
      (res.1, res.2.1, hit + res.2.2.1, res.2.2.2)

private lemma traceWalk_end {n : ℕ} (A : BinaryDFA n) :
    ∀ (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (w : List Bool) (x : Fin n),
      (traceWalk A S V w x).2.2.2 = applyWord A w x
  | _, _, [], _ => rfl
  | S, V, c :: ws, x => by
    simp only [traceWalk, applyWord_cons]
    split_ifs <;> exact traceWalk_end A _ _ ws (A c x)

private lemma traceWalk_card_V_le {n : ℕ} (A : BinaryDFA n) :
    ∀ (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (w : List Bool) (x : Fin n),
      (traceWalk A S V w x).2.1.card ≤ V.card + w.length
  | _, _, [], _ => by simp [traceWalk]
  | S, V, c :: ws, x => by
    simp only [traceWalk, List.length_cons]
    by_cases hS : (c, x) ∈ S
    · simp only [hS, ↓reduceIte]
      have := traceWalk_card_V_le A S V ws (A c x); omega
    · simp only [hS, ↓reduceIte]
      have h1 := traceWalk_card_V_le A (insert (c, x) S) (insert (A c x) V) ws (A c x)
      have h2 := Finset.card_insert_le (A c x) V
      omega

private lemma traceWalk_subset_S {n : ℕ} (A : BinaryDFA n) :
    ∀ (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (w : List Bool) (x : Fin n),
      S ⊆ (traceWalk A S V w x).1
  | _, _, [], _ => Finset.Subset.refl _
  | S, V, c :: ws, x => by
    simp only [traceWalk]
    by_cases hS : (c, x) ∈ S
    · simp only [hS, ↓reduceIte]
      exact traceWalk_subset_S A S V ws (A c x)
    · simp only [hS, ↓reduceIte]
      exact Finset.Subset.trans (Finset.subset_insert _ _) (traceWalk_subset_S A _ _ ws (A c x))

private lemma traceWalk_subset_V {n : ℕ} (A : BinaryDFA n) :
    ∀ (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (w : List Bool) (x : Fin n),
      V ⊆ (traceWalk A S V w x).2.1
  | _, _, [], _ => Finset.Subset.refl _
  | S, V, c :: ws, x => by
    simp only [traceWalk]
    by_cases hS : (c, x) ∈ S
    · simp only [hS, ↓reduceIte]
      exact traceWalk_subset_V A S V ws (A c x)
    · simp only [hS, ↓reduceIte]
      exact Finset.Subset.trans (Finset.subset_insert _ _) (traceWalk_subset_V A _ _ ws (A c x))

/-- Agreement of `A` with a partial transition assignment `g` on slot set `S`. -/
private def agreesOn {n : ℕ} (A : BinaryDFA n) (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) : Prop :=
  ∀ p ∈ S, A p.1 p.2 = g p

/-- Conditional probability of event `E` under uniform `BinaryDFA n` given `agreesOn A S g`. -/
private noncomputable def extProb {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) (E : BinaryDFA n → Prop) : ℝ :=
  open Classical in
  ((Finset.univ.filter (fun A : BinaryDFA n => agreesOn A S g ∧ E A)).card : ℝ) /
    ((Finset.univ.filter (fun A : BinaryDFA n => agreesOn A S g)).card : ℝ)

private lemma card_agreesOn {n : ℕ} (S : Finset (Bool × Fin n)) (g : Bool × Fin n → Fin n) :
    open Classical in
    (Finset.univ.filter (fun A : BinaryDFA n => agreesOn A S g)).card = n ^ (2 * n - S.card) := by
  classical
  let Sc : Finset (Bool × Fin n) := Finset.univ \ S
  have hcardSc : Sc.card = 2 * n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
  let e : {A : BinaryDFA n // agreesOn A S g} ≃ (Sc → Fin n) :=
    { toFun := fun A p => A.1 p.1.1 p.1.2
      invFun := fun f =>
        ⟨fun c u => if h : (c, u) ∈ S then g (c, u) else f ⟨(c, u), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩,
         fun p hp => by simp [hp]⟩
      left_inv := fun ⟨A, hA⟩ => by
        ext c u
        by_cases h : (c, u) ∈ S
        · simp [h, hA (c, u) h]
        · simp [h]
      right_inv := fun f => by
        funext ⟨⟨c, u⟩, hp⟩
        have h : (c, u) ∉ S := (Finset.mem_sdiff.mp hp).2
        simp [h] }
  have h1 : (Finset.univ.filter (fun A : BinaryDFA n => agreesOn A S g)).card =
      Fintype.card {A : BinaryDFA n // agreesOn A S g} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hcardSc]

private lemma extProb_empty {n : ℕ} [NeZero n] (g : Bool × Fin n → Fin n) (E : BinaryDFA n → Prop) :
    extProb (∅ : Finset (Bool × Fin n)) g E = (dfaProb n).prob E := by
  classical
  simp only [extProb, dfaProb, FinProb.prob, FinProb.uniform, agreesOn, Finset.notMem_empty,
    false_implies, implies_true, true_and, Finset.filter_true, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, div_eq_mul_inv]

private lemma extProb_le_one {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) (E : BinaryDFA n → Prop) :
    extProb S g E ≤ 1 := by
  classical
  unfold extProb
  have hden : (0 : ℝ) < ((Finset.univ.filter (fun A : BinaryDFA n => agreesOn A S g)).card : ℝ) := by
    rw [card_agreesOn]
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    positivity
  rw [div_le_one hden]
  exact Nat.cast_le.mpr (Finset.card_le_card fun A hA => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢; exact hA.1)

private lemma extProb_nonneg {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) (E : BinaryDFA n → Prop) :
    0 ≤ extProb S g E := by
  unfold extProb; positivity

private lemma extProb_mono {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) {E₁ E₂ : BinaryDFA n → Prop}
    (h : ∀ A, agreesOn A S g → E₁ A → E₂ A) :
    extProb S g E₁ ≤ extProb S g E₂ := by
  classical
  unfold extProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card fun A hA => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact ⟨hA.1, h A hA.1 hA.2⟩)

private lemma extProb_congr {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) {E₁ E₂ : BinaryDFA n → Prop}
    (h : ∀ A, agreesOn A S g → (E₁ A ↔ E₂ A)) :
    extProb S g E₁ = extProb S g E₂ :=
  le_antisymm (extProb_mono S g fun A hA h1 => (h A hA).mp h1)
    (extProb_mono S g fun A hA h2 => (h A hA).mpr h2)

private lemma extProb_split_fresh {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) (p : Bool × Fin n) (hp : p ∉ S) (E : BinaryDFA n → Prop) :
    extProb S g E =
      (∑ y : Fin n, extProb (insert p S) (Function.update g p y) E) / (n : ℝ) := by
  classical
  have hSc : S.card < 2 * n := by
    have hlt : S.card < (Finset.univ : Finset (Bool × Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun heq => hp (heq ▸ Finset.mem_univ p)⟩)
    simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using hlt
  have hcard_ins : (insert p S).card = S.card + 1 := Finset.card_insert_of_notMem hp
  have hden_eq : (n : ℝ) * ((Finset.univ.filter (fun A : BinaryDFA n => agreesOn A (insert p S) (Function.update g p (0 : Fin n)))).card : ℝ) =
      ((Finset.univ.filter (fun A : BinaryDFA n => agreesOn A S g)).card : ℝ) := by
    rw [card_agreesOn, card_agreesOn, hcard_ins]
    have hexp : 2 * n - S.card = (2 * n - (S.card + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    push_cast; ring
  have hden_y : ∀ y : Fin n,
      ((Finset.univ.filter (fun A : BinaryDFA n => agreesOn A (insert p S) (Function.update g p y))).card : ℝ) =
      ((Finset.univ.filter (fun A : BinaryDFA n => agreesOn A (insert p S) (Function.update g p (0 : Fin n)))).card : ℝ) := by
    intro y; rw [card_agreesOn, card_agreesOn]
  have hnum : (Finset.univ.filter (fun A : BinaryDFA n => agreesOn A S g ∧ E A)).card =
      ∑ y : Fin n, (Finset.univ.filter (fun A : BinaryDFA n =>
        agreesOn A (insert p S) (Function.update g p y) ∧ E A)).card := by
    have hbi : Finset.univ.filter (fun A : BinaryDFA n => agreesOn A S g ∧ E A) =
        Finset.univ.biUnion (fun y : Fin n => Finset.univ.filter (fun A : BinaryDFA n =>
          agreesOn A (insert p S) (Function.update g p y) ∧ E A)) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨hA, hE⟩
        refine ⟨A p.1 p.2, ?_, hE⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · simp
        · rw [Function.update_of_ne (show q ≠ p from fun heq => hp (heq ▸ hq'))]
          exact hA q hq'
      · rintro ⟨y, hA, hE⟩
        refine ⟨?_, hE⟩
        intro q hq
        have hq' := hA q (Finset.mem_insert_of_mem hq)
        rwa [Function.update_of_ne (show q ≠ p from fun heq => hp (heq ▸ hq))] at hq'
    rw [hbi, Finset.card_biUnion]
    intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have e1 := h1.1 p (Finset.mem_insert_self p S)
    have e2 := h2.1 p (Finset.mem_insert_self p S)
    simp only [Function.update_self] at e1 e2
    exact hne (e1.symm.trans e2)
  unfold extProb
  simp_rw [hden_y]
  rw [← Finset.sum_div, div_div, mul_comm _ (n : ℝ), hden_eq, hnum, Nat.cast_sum]

/-- Bound on `extProb` of having at least 1 fresh-step collision along `w`. -/
private lemma extProb_trace_coll_ge_one {n : ℕ} [NeZero n] :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (g : Bool × Fin n → Fin n)
      (V : Finset (Fin n)) (x : Fin n),
      extProb S g (fun A => 1 ≤ (traceWalk A S V w x).2.2.1) ≤
        (∑ i ∈ Finset.range w.length, (V.card + i : ℝ)) / (n : ℝ)
  | [], S, g, V, x => by
    have h0 : extProb S g (fun A => 1 ≤ (traceWalk A S V [] x).2.2.1) = 0 := by
      classical
      simp [extProb, traceWalk]
    rw [h0]; simp
  | c :: ws, S, g, V, x => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    by_cases hp : (c, x) ∈ S
    · have hcongr : extProb S g (fun A => 1 ≤ (traceWalk A S V (c :: ws) x).2.2.1) =
          extProb S g (fun A => 1 ≤ (traceWalk A S V ws (g (c, x))).2.2.1) := by
        refine extProb_congr S g fun A hA => ?_
        simp only [traceWalk, hp, ↓reduceIte, hA (c, x) hp]
      rw [hcongr]
      refine le_trans (extProb_trace_coll_ge_one ws S g V (g (c, x))) ?_
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      rw [List.length_cons, Finset.sum_range_succ]
      have : (0 : ℝ) ≤ (V.card + ws.length : ℝ) := by positivity
      linarith
    · rw [extProb_split_fresh S g (c, x) hp]
      have hterm : ∀ y : Fin n,
          extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => 1 ≤ (traceWalk A S V (c :: ws) x).2.2.1) ≤
          if y ∈ V then 1
          else (∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ) := by
        intro y
        by_cases hy : y ∈ V
        · simp only [hy, ↓reduceIte]; exact extProb_le_one _ _ _
        · simp only [hy, ↓reduceIte]
          have hcongr : extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => 1 ≤ (traceWalk A S V (c :: ws) x).2.2.1) =
              extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => 1 ≤ (traceWalk A (insert (c, x) S) (insert y V) ws y).2.2.1) := by
            refine extProb_congr _ _ fun A hA => ?_
            have hAy : A c x = y := by
              have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
            simp only [traceWalk, hp, ↓reduceIte, hAy, hy, zero_add]
          rw [hcongr]
          have hih := extProb_trace_coll_ge_one ws (insert (c, x) S) (Function.update g (c, x) y)
            (insert y V) y
          rwa [Finset.card_insert_of_notMem hy] at hih
      have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hterm y
      have hsplit : ∑ y : Fin n,
          (if y ∈ V then (1 : ℝ)
           else (∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ)) ≤
          (V.card : ℝ) + (∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        have hf1 : (Finset.univ.filter (fun y : Fin n => y ∈ V)).card = V.card := by
          rw [show Finset.univ.filter (fun y : Fin n => y ∈ V) = V by ext y; simp]
        have hf2 : ((Finset.univ.filter (fun y : Fin n => y ∉ V)).card : ℝ) ≤ (n : ℝ) := by
          exact Nat.cast_le.mpr (le_trans (Finset.card_filter_le _ _) (by simp))
        rw [hf1]
        have hnn : 0 ≤ (∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ) := by
          positivity
        have hmul : ((Finset.univ.filter (fun y : Fin n => y ∉ V)).card : ℝ) *
            ((∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ)) ≤
            (n : ℝ) * ((∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hf2 hnn
        rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
        linarith
      have hshift : (V.card : ℝ) + ∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ) =
          ∑ i ∈ Finset.range (c :: ws).length, (V.card + i : ℝ) := by
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      calc (∑ y : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => 1 ≤ (traceWalk A S V (c :: ws) x).2.2.1)) / (n : ℝ)
          ≤ ((V.card : ℝ) + ∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (le_trans hsum hsplit) hn_pos.le
        _ = (∑ i ∈ Finset.range (c :: ws).length, (V.card + i : ℝ)) / (n : ℝ) := by rw [hshift]

/-- Bound on `extProb` of having at least 2 fresh-step collisions along `w`. -/
private lemma extProb_trace_coll_ge_two {n : ℕ} [NeZero n] :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (g : Bool × Fin n → Fin n)
      (V : Finset (Fin n)) (x : Fin n),
      extProb S g (fun A => 2 ≤ (traceWalk A S V w x).2.2.1) ≤
        ((w.length : ℝ) * (V.card + w.length : ℝ) / (n : ℝ)) ^ 2
  | [], S, g, V, x => by
    have h0 : extProb S g (fun A => 2 ≤ (traceWalk A S V [] x).2.2.1) = 0 := by
      classical
      simp [extProb, traceWalk]
    rw [h0]; simp
  | c :: ws, S, g, V, x => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    by_cases hp : (c, x) ∈ S
    · have hcongr : extProb S g (fun A => 2 ≤ (traceWalk A S V (c :: ws) x).2.2.1) =
          extProb S g (fun A => 2 ≤ (traceWalk A S V ws (g (c, x))).2.2.1) := by
        refine extProb_congr S g fun A hA => ?_
        simp only [traceWalk, hp, ↓reduceIte, hA (c, x) hp]
      rw [hcongr]
      refine le_trans (extProb_trace_coll_ge_two ws S g V (g (c, x))) ?_
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : (0 : ℝ) ≤ (ws.length : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [extProb_split_fresh S g (c, x) hp]
      set L := ws.length
      set M := (V.card + (L + 1) : ℝ)
      have hterm : ∀ y : Fin n,
          extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => 2 ≤ (traceWalk A S V (c :: ws) x).2.2.1) ≤
          if y ∈ V then ((L : ℝ) * M / (n : ℝ))
          else ((L : ℝ) * M / (n : ℝ)) ^ 2 := by
        intro y
        by_cases hy : y ∈ V
        · simp only [hy, ↓reduceIte]
          have hcongr : extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => 2 ≤ (traceWalk A S V (c :: ws) x).2.2.1) =
              extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => 1 ≤ (traceWalk A (insert (c, x) S) (insert y V) ws y).2.2.1) := by
            refine extProb_congr _ _ fun A hA => ?_
            have hAy : A c x = y := by
              have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
            simp only [traceWalk, hp, ↓reduceIte, hAy, hy]
            omega
          rw [hcongr]
          refine le_trans (extProb_trace_coll_ge_one ws (insert (c, x) S)
            (Function.update g (c, x) y) (insert y V) y) ?_
          rw [Finset.insert_eq_of_mem hy]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have hle : ∑ i ∈ Finset.range L, (V.card + i : ℝ) ≤ ∑ _i ∈ Finset.range L, M := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i < L := Finset.mem_range.mp hi
            have : (i : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (show i ≤ L + 1 by omega)
            dsimp [M]; linarith
          simpa [Finset.sum_const, nsmul_eq_mul] using hle
        · simp only [hy, ↓reduceIte]
          have hcongr : extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => 2 ≤ (traceWalk A S V (c :: ws) x).2.2.1) =
              extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => 2 ≤ (traceWalk A (insert (c, x) S) (insert y V) ws y).2.2.1) := by
            refine extProb_congr _ _ fun A hA => ?_
            have hAy : A c x = y := by
              have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
            simp only [traceWalk, hp, ↓reduceIte, hAy, hy, zero_add]
          rw [hcongr]
          have hih := extProb_trace_coll_ge_two ws (insert (c, x) S)
            (Function.update g (c, x) y) (insert y V) y
          rw [Finset.card_insert_of_notMem hy] at hih
          have hMeq : ((V.card + 1 : ℕ) + ws.length : ℝ) = M := by
            dsimp [M, L]; push_cast; ring
          rwa [hMeq] at hih
      have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hterm y
      have hsplit : ∑ y : Fin n,
          (if y ∈ V then ((L : ℝ) * M / (n : ℝ)) else ((L : ℝ) * M / (n : ℝ)) ^ 2) ≤
          (V.card : ℝ) * ((L : ℝ) * M / (n : ℝ)) + (n : ℝ) * ((L : ℝ) * M / (n : ℝ)) ^ 2 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hf1 : (Finset.univ.filter (fun y : Fin n => y ∈ V)).card = V.card := by
          rw [show Finset.univ.filter (fun y : Fin n => y ∈ V) = V by ext y; simp]
        have hf2 : ((Finset.univ.filter (fun y : Fin n => y ∉ V)).card : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (le_trans (Finset.card_filter_le _ _) (by simp))
        rw [hf1]
        have hmul := mul_le_mul_of_nonneg_right hf2 (sq_nonneg ((L : ℝ) * M / (n : ℝ)))
        linarith
      calc (∑ y : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => 2 ≤ (traceWalk A S V (c :: ws) x).2.2.1)) / (n : ℝ)
          ≤ ((V.card : ℝ) * ((L : ℝ) * M / (n : ℝ)) + (n : ℝ) * ((L : ℝ) * M / (n : ℝ)) ^ 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right (le_trans hsum hsplit) hn_pos.le
        _ = (V.card : ℝ) * (L : ℝ) * M / (n : ℝ) ^ 2 + ((L : ℝ) * M / (n : ℝ)) ^ 2 := by
            field_simp
        _ ≤ (((c :: ws).length : ℝ) * (V.card + (c :: ws).length : ℝ) / (n : ℝ)) ^ 2 := by
            have hMle : (V.card : ℝ) ≤ M := by dsimp [M]; linarith [show (0 : ℝ) ≤ (L + 1 : ℝ) by positivity]
            have hMnn : 0 ≤ M := by dsimp [M]; positivity
            have hLnn : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
            have hlen : ((c :: ws).length : ℝ) = (L : ℝ) + 1 := by simp [L]
            rw [hlen]
            change ((V.card : ℝ) * (L : ℝ) * M / (n : ℝ) ^ 2) + ((L : ℝ) * M / (n : ℝ)) ^ 2 ≤
              (((L : ℝ) + 1) * M / (n : ℝ)) ^ 2
            rw [div_pow, div_pow, ← add_div]
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            have h1 : (V.card : ℝ) * (L : ℝ) * M ≤ M * (L : ℝ) * M := by
              have hLM : 0 ≤ (L : ℝ) * M := mul_nonneg hLnn hMnn
              nlinarith [mul_le_mul_of_nonneg_right hMle hLM]
            nlinarith [sq_nonneg M, h1]

/-! ## Word-Sum Expansions & Blue-Safety Probability Given `A` -/

private lemma list_ofFn_snoc {r : ℕ} (w : Fin r → Bool) (c : Bool) :
    List.ofFn (Fin.snoc w c) = List.ofFn w ++ [c] := by
  refine List.ext_getElem (by simp) ?_
  intro i h1 h2
  simp only [List.getElem_ofFn]
  by_cases hi : i < r
  · rw [List.getElem_append_left (by simp [hi])]; simp [Fin.snoc, hi]
  · have hir : i = r := by simp at h1; omega
    subst hir
    rw [List.getElem_append_right (by simp)]
    simp [Fin.snoc]

private lemma matPow_matP_eq_wordSum {n : ℕ} (A : BinaryDFA n) :
    ∀ (r : ℕ) (x y : Fin n),
      matPow (matP A) r x y =
        ∑ w : Fin r → Bool, wordWeight w * (if applyWord A (List.ofFn w) x = y then 1 else 0)
  | 0, x, y => by
    simp [matPow, wordWeight]
  | r + 1, x, y => by
    change matMul (matPow (matP A) r) (matP A) x y = _
    unfold matMul
    simp_rw [matPow_matP_eq_wordSum A r x]
    let e : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
      { toFun := fun w => (fun i => w i.castSucc, w (Fin.last r))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun w => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨w, c⟩ => by ext i <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (w : Fin r → Bool) (c : Bool),
        wordWeight (Fin.snoc w c) * (if applyWord A (List.ofFn (Fin.snoc w c)) x = y then 1 else 0) =
          wordWeight w * ((if c then alphaTilt else 1 - alphaTilt) *
            (if A c (applyWord A (List.ofFn w) x) = y then 1 else 0)) := by
      intro w c
      have hw : wordWeight (Fin.snoc w c) = wordWeight w * (if c then alphaTilt else 1 - alphaTilt) := by
        unfold wordWeight; rw [Fin.prod_univ_castSucc]; simp
      rw [hw, list_ofFn_snoc, applyWord_append, applyWord_cons, applyWord_nil]
      ring
    simp_rw [e, Equiv.coe_fn_symm_mk, hsplit, ← Finset.mul_sum, Fintype.sum_bool]
    have hcollapse : ∀ w : Fin r → Bool,
        ∑ z : Fin n, wordWeight w * (if applyWord A (List.ofFn w) x = z then 1 else 0) * matP A z y =
          wordWeight w * matP A (applyWord A (List.ofFn w) x) y := by
      intro w
      simp [mul_ite, ite_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hcollapse]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    unfold matP
    by_cases h1 : A false (applyWord A (List.ofFn w) x) = y <;>
      by_cases h2 : A true (applyWord A (List.ofFn w) x) = y <;>
      simp [h1, h2]

private lemma matPow_matMB_eq_wordSum {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) :
    ∀ (r : ℕ) (x y : Fin n),
      matPow (matMB A χ) r x y =
        open Classical in
        ∑ w : Fin r → Bool, wordWeight w *
          (if isBlueSafe A χ (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then 1 else 0)
  | 0, x, y => by
    classical
    simp [matPow, wordWeight, isBlueSafe]
  | r + 1, x, y => by
    classical
    change matMul (matPow (matMB A χ) r) (matMB A χ) x y = _
    unfold matMul
    simp_rw [matPow_matMB_eq_wordSum A χ r x]
    let e : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
      { toFun := fun w => (fun i => w i.castSucc, w (Fin.last r))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun w => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨w, c⟩ => by ext i <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hblue_app : ∀ (u : List Bool) (c : Bool) (z : Fin n),
        isBlueSafe A χ (u ++ [c]) z ↔
          isBlueSafe A χ u z ∧ (c = true → χ (applyWord A u z) = true) := by
      intro u c z
      induction u generalizing z with
      | nil => simp [isBlueSafe]
      | cons a us ih => simp [isBlueSafe, ih, and_assoc]
    have hsplit : ∀ (w : Fin r → Bool) (c : Bool),
        wordWeight (Fin.snoc w c) *
          (if isBlueSafe A χ (List.ofFn (Fin.snoc w c)) x ∧
              applyWord A (List.ofFn (Fin.snoc w c)) x = y then 1 else 0) =
        wordWeight w * (if isBlueSafe A χ (List.ofFn w) x then 1 else 0) *
          ((if c then alphaTilt else 1 - alphaTilt) *
            (if (c = true → χ (applyWord A (List.ofFn w) x) = true) ∧
                A c (applyWord A (List.ofFn w) x) = y then 1 else 0)) := by
      intro w c
      have hw : wordWeight (Fin.snoc w c) = wordWeight w * (if c then alphaTilt else 1 - alphaTilt) := by
        unfold wordWeight; rw [Fin.prod_univ_castSucc]; simp
      rw [hw, list_ofFn_snoc, hblue_app, applyWord_append, applyWord_cons, applyWord_nil]
      by_cases hb : isBlueSafe A χ (List.ofFn w) x <;>
        by_cases h1 : (c = true → χ (applyWord A (List.ofFn w) x) = true) <;>
        by_cases h2 : A c (applyWord A (List.ofFn w) x) = y <;>
        simp [hb, h1, h2]
    simp_rw [e, Equiv.coe_fn_symm_mk, hsplit, ← Finset.mul_sum, Fintype.sum_bool]
    have hcollapse : ∀ w : Fin r → Bool,
        ∑ z : Fin n, wordWeight w *
          (if isBlueSafe A χ (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = z then 1 else 0) *
          matMB A χ z y =
        wordWeight w * (if isBlueSafe A χ (List.ofFn w) x then 1 else 0) *
          matMB A χ (applyWord A (List.ofFn w) x) y := by
      intro w
      by_cases hb : isBlueSafe A χ (List.ofFn w) x
      · simp [hb, mul_ite, ite_mul]
      · simp [hb]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hcollapse]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    unfold matMB
    by_cases h1 : A false (applyWord A (List.ofFn w) x) = y <;>
      by_cases h2 : χ (applyWord A (List.ofFn w) x) = true <;>
      by_cases h3 : A true (applyWord A (List.ofFn w) x) = y <;>
      simp [h1, h2, h3]

private lemma rowSum_matPow_matMB_eq_wordSum {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (r : ℕ) (x : Fin n) :
    rowSum (matPow (matMB A χ) r) x =
      open Classical in
      ∑ w : Fin r → Bool, wordWeight w * (if isBlueSafe A χ (List.ofFn w) x then 1 else 0) := by
  classical
  unfold rowSum
  simp_rw [matPow_matMB_eq_wordSum A χ r x]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hb : isBlueSafe A χ (List.ofFn w) x <;> simp [hb]

/-- Avoid-`(v, b)` predicate along a word `w` starting at `x`. -/
private def avoidsVB {n : ℕ} (A : BinaryDFA n) (v : Fin n) : List Bool → Fin n → Prop
  | [], _ => True
  | c :: ws, x => (c = true → x ≠ v) ∧ avoidsVB A v ws (A c x)

private lemma matPow_matPDelB_eq_wordSum {n : ℕ} (A : BinaryDFA n) (v : Fin n) :
    ∀ (r : ℕ) (x y : Fin n),
      matPow (matPDelB A v) r x y =
        open Classical in
        ∑ w : Fin r → Bool, wordWeight w *
          (if avoidsVB A v (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then 1 else 0)
  | 0, x, y => by
    classical
    simp [matPow, wordWeight, avoidsVB]
  | r + 1, x, y => by
    classical
    change matMul (matPow (matPDelB A v) r) (matPDelB A v) x y = _
    unfold matMul
    simp_rw [matPow_matPDelB_eq_wordSum A v r x]
    let e : (Fin (r + 1) → Bool) ≃ (Fin r → Bool) × Bool :=
      { toFun := fun w => (fun i => w i.castSucc, w (Fin.last r))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun w => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨w, c⟩ => by ext i <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hav_app : ∀ (u : List Bool) (c : Bool) (z : Fin n),
        avoidsVB A v (u ++ [c]) z ↔
          avoidsVB A v u z ∧ (c = true → applyWord A u z ≠ v) := by
      intro u c z
      induction u generalizing z with
      | nil => simp [avoidsVB]
      | cons a us ih => simp [avoidsVB, ih, and_assoc]
    have hsplit : ∀ (w : Fin r → Bool) (c : Bool),
        wordWeight (Fin.snoc w c) *
          (if avoidsVB A v (List.ofFn (Fin.snoc w c)) x ∧
              applyWord A (List.ofFn (Fin.snoc w c)) x = y then 1 else 0) =
        wordWeight w * (if avoidsVB A v (List.ofFn w) x then 1 else 0) *
          ((if c then alphaTilt else 1 - alphaTilt) *
            (if (c = true → applyWord A (List.ofFn w) x ≠ v) ∧
                A c (applyWord A (List.ofFn w) x) = y then 1 else 0)) := by
      intro w c
      have hw : wordWeight (Fin.snoc w c) = wordWeight w * (if c then alphaTilt else 1 - alphaTilt) := by
        unfold wordWeight; rw [Fin.prod_univ_castSucc]; simp
      rw [hw, list_ofFn_snoc, hav_app, applyWord_append, applyWord_cons, applyWord_nil]
      by_cases hb : avoidsVB A v (List.ofFn w) x <;>
        by_cases h1 : (c = true → applyWord A (List.ofFn w) x ≠ v) <;>
        by_cases h2 : A c (applyWord A (List.ofFn w) x) = y <;>
        simp [hb, h1, h2]
    simp_rw [e, Equiv.coe_fn_symm_mk, hsplit, ← Finset.mul_sum, Fintype.sum_bool]
    have hcollapse : ∀ w : Fin r → Bool,
        ∑ z : Fin n, wordWeight w *
          (if avoidsVB A v (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = z then 1 else 0) *
          matPDelB A v z y =
        wordWeight w * (if avoidsVB A v (List.ofFn w) x then 1 else 0) *
          matPDelB A v (applyWord A (List.ofFn w) x) y := by
      intro w
      by_cases hb : avoidsVB A v (List.ofFn w) x
      · simp [hb, mul_ite, ite_mul]
      · simp [hb]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hcollapse]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    unfold matPDelB
    by_cases h1 : A false (applyWord A (List.ofFn w) x) = y <;>
      by_cases h2 : applyWord A (List.ofFn w) x ≠ v <;>
      by_cases h3 : A true (applyWord A (List.ofFn w) x) = y <;>
      simp [h1, h2, h3]

private lemma returnMassH_eq_wordSum {n : ℕ} (A : BinaryDFA n) (r : ℕ) :
    returnMassH A r =
      open Classical in
      (∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
        (if ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x then 1 else 0)) / (n : ℝ) := by
  classical
  unfold returnMassH muDist underlineMu
  simp_rw [← sub_div, ← Finset.sum_div, ← Finset.sum_sub_distrib,
    matPow_matP_eq_wordSum, matPow_matPDelB_eq_wordSum, ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hterm : ∀ v : Fin n,
      wordWeight w * (if applyWord A (List.ofFn w) x = v then 1 else 0) -
        wordWeight w * (if avoidsVB A v (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = v then 1 else 0) =
      if applyWord A (List.ofFn w) x = v then
        wordWeight w * (if ¬ avoidsVB A v (List.ofFn w) x then 1 else 0)
      else 0 := by
    intro v
    by_cases h1 : applyWord A (List.ofFn w) x = v <;>
      by_cases h2 : avoidsVB A v (List.ofFn w) x <;>
      simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  simp

/-- Under i.i.d. `Bern(θ)` coloring, the probability that every vertex in `B` is Blue is `θ^|B|`. -/
private lemma prob_pi_bernoulli_all_true {n : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (B : Finset (Fin n)) :
    (FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1)).prob
      (fun χ => ∀ q ∈ B, χ q = true) = θ ^ B.card := by
  classical
  rw [FinProb.prob_eq_expect_indicator]
  have hind : ∀ χ : Fin n → Bool,
      (if ∀ q ∈ B, χ q = true then (1 : ℝ) else 0) =
        ∏ q : Fin n, if q ∈ B then (if χ q = true then (1 : ℝ) else 0) else 1 := by
    intro χ
    by_cases h : ∀ q ∈ B, χ q = true
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      symm
      refine Finset.prod_eq_one fun q _ => ?_
      by_cases hq : q ∈ B
      · simp [hq, h q hq]
      · simp [hq]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      push Not at h
      rcases h with ⟨q₀, hq₀, hf⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
      simp [hq₀, hf]
  have hexp_eq :
      (FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1)).expect
        (fun ω => @ite ℝ (∀ q ∈ B, ω q = true) (Classical.propDecidable _) 1 0) =
      (FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1)).expect
        (fun χ => ∏ q : Fin n, if q ∈ B then (if χ q = true then (1 : ℝ) else 0) else 1) := by
    simp only [FinProb.expect]
    refine Finset.sum_congr rfl fun χ _ => ?_
    congr 1
    convert hind χ
  convert hexp_eq.trans ?_
  rw [FinProb.expect_pi_prod (fun _ : Fin n => FinProb.bernoulli θ h0 h1)
    (fun q b => if q ∈ B then (if b = true then (1 : ℝ) else 0) else 1)]
  have hfac : ∀ q : Fin n,
      (FinProb.bernoulli θ h0 h1).expect
        (fun b => if q ∈ B then (if b = true then (1 : ℝ) else 0) else 1) =
      if q ∈ B then θ else 1 := by
    intro q
    by_cases hq : q ∈ B
    · simp [hq, FinProb.expect, FinProb.bernoulli, Fintype.sum_bool]
    · simp [hq, FinProb.expect_const]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hf : Finset.univ.filter (fun q : Fin n => q ∈ B) = B := by ext q; simp
  rw [hf]

/-- `FreshHead S V x` invariant: `x ∈ V`, `x` has no revealed outgoing slots in `S`, and every
revealed slot in `S` has its source in `V`. -/
private def FreshHead {n : ℕ} (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n) : Prop :=
  x ∈ V ∧ (∀ c : Bool, (c, x) ∉ S) ∧ (∀ p ∈ S, p.2 ∈ V)

private lemma freshHead_step {n : ℕ} {S : Finset (Bool × Fin n)} {V : Finset (Fin n)} {x y : Fin n}
    (hf : FreshHead S V x) (c : Bool) (hy : y ∉ V) :
    FreshHead (insert (c, x) S) (insert y V) y := by
  refine ⟨Finset.mem_insert_self y V, ?_, ?_⟩
  · intro c' hmem
    rcases Finset.mem_insert.mp hmem with heq | hS
    · have : y = x := (Prod.mk.inj heq).2
      exact hy (this ▸ hf.1)
    · exact hy (hf.2.2 _ hS)
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hS
    · exact Finset.mem_insert_of_mem hf.1
    · exact Finset.mem_insert_of_mem (hf.2.2 p hS)

private lemma traceWalk_coll_zero_not_mem {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      w ≠ [] → FreshHead S V x → (traceWalk A S V w x).2.2.1 = 0 →
      applyWord A w x ∉ V
  | [], _, _, _, hw, _, _ => absurd rfl hw
  | c :: ws, S, V, x, _, hf, hc0 => by
    have hnotS : (c, x) ∉ S := hf.2.1 c
    simp only [traceWalk, hnotS, ↓reduceIte] at hc0
    have hy : A c x ∉ V := by
      intro hmem
      simp [hmem] at hc0
    simp only [hy, ↓reduceIte, zero_add] at hc0
    cases ws with
    | nil => simpa [applyWord_cons, applyWord_nil] using hy
    | cons c' ws' =>
      have hrec := traceWalk_coll_zero_not_mem A (c' :: ws') (insert (c, x) S) (insert (A c x) V)
        (A c x) (List.cons_ne_nil _ _) (freshHead_step hf c hy) hc0
      simpa [applyWord_cons] using fun hmem => hrec (Finset.mem_insert_of_mem hmem)

private lemma traceWalk_coll_zero_avoidsVB {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      FreshHead S V x → (traceWalk A S V w x).2.2.1 = 0 →
      avoidsVB A (applyWord A w x) w x
  | [], _, _, _, _, _ => trivial
  | c :: ws, S, V, x, hf, hc0 => by
    have hnotS : (c, x) ∉ S := hf.2.1 c
    have hne : applyWord A (c :: ws) x ≠ x := by
      intro heq
      have hnotV := traceWalk_coll_zero_not_mem A (c :: ws) S V x (List.cons_ne_nil _ _) hf hc0
      rw [heq] at hnotV
      exact hnotV hf.1
    simp only [traceWalk, hnotS, ↓reduceIte] at hc0
    have hy : A c x ∉ V := by intro hmem; simp [hmem] at hc0
    simp only [hy, ↓reduceIte, zero_add] at hc0
    exact ⟨fun _ => hne.symm,
      traceWalk_coll_zero_avoidsVB A ws (insert (c, x) S) (insert (A c x) V) (A c x)
        (freshHead_step hf c hy) hc0⟩

/-- Expectation bound for `H_r` (Lemma 5.1(1)): `E[H_r] ≤ r(r + 1) / (2 n)`. -/
private lemma expect_returnMassH_le {n : ℕ} [NeZero n] (r : ℕ) :
    (dfaProb n).expect (fun A => returnMassH A r) ≤ (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  simp_rw [returnMassH_eq_wordSum, div_eq_mul_inv]
  have hcomm : (dfaProb n).expect (fun A => (∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
        (if ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0)) * (n : ℝ)⁻¹) =
      (∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
        (dfaProb n).prob (fun A => ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x)) / (n : ℝ) := by
    rw [show (fun A => (∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
          (if ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0)) * (n : ℝ)⁻¹) =
        (fun A => (n : ℝ)⁻¹ * ∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
          (if ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0)) by
      funext A; ring]
    rw [FinProb.expect_const_mul, div_eq_inv_mul]
    congr 1
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [FinProb.expect_const_mul]
    congr 1
    rw [FinProb.prob_eq_expect_indicator]
    simp only [FinProb.expect]
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1; split_ifs <;> rfl
  rw [hcomm]
  have hsum_id : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 + (i : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hterm : ∀ (x : Fin n) (w : Fin r → Bool),
      (dfaProb n).prob (fun A => ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x) ≤
        (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)) := by
    intro x w
    rw [← extProb_empty (fun _ => x)]
    have hmono : extProb ∅ (fun _ => x) (fun A => ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x) ≤
        extProb ∅ (fun _ => x) (fun A => 1 ≤ (traceWalk A ∅ {x} (List.ofFn w) x).2.2.1) := by
      refine extProb_mono _ _ fun A _ hnot => ?_
      by_contra hlt
      have hc0 : (traceWalk A ∅ {x} (List.ofFn w) x).2.2.1 = 0 := by omega
      have hfh : FreshHead (∅ : Finset (Bool × Fin n)) {x} x := ⟨Finset.mem_singleton_self x, by simp, by simp⟩
      exact hnot (traceWalk_coll_zero_avoidsVB A (List.ofFn w) ∅ {x} x hfh hc0)
    refine le_trans hmono (le_trans (extProb_trace_coll_ge_one (List.ofFn w) ∅ (fun _ => x) {x} x) ?_)
    simp only [List.length_ofFn, Finset.card_singleton, Nat.cast_one]
    rw [hsum_id r, div_div, mul_comm 2 (n : ℝ)]
  calc (∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
          (dfaProb n).prob (fun A => ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x)) / (n : ℝ)
      ≤ (∑ _x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
          ((r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)))) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hterm x w) (wordWeight_nonneg w)
    _ = (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)) := by
        have hinner : ∑ w : Fin r → Bool, wordWeight w * ((r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ))) =
            (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)) := by
          rw [← Finset.sum_mul, sum_wordWeight, one_mul]
        simp_rw [hinner]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ## Chained Two-Walk `extProb` Bounds & Expectations for `Z_{r,2}`, `ν_d`, `μ_r`, `R_2(h)` -/

/-- Chaining a uniform conditional probability bound after tracing a first walk `w`. -/
private lemma extProb_trace_after_walk_le {n : ℕ} [NeZero n]
    (Q : Finset (Bool × Fin n) → Finset (Fin n) → Fin n → BinaryDFA n → Prop)
    {C : ℝ} :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (g : Bool × Fin n → Fin n)
      (V : Finset (Fin n)) (x : Fin n),
      (∀ S' g' V' z', V'.card ≤ V.card + w.length → extProb S' g' (Q S' V' z') ≤ C) →
      extProb S g (fun A => let r1 := traceWalk A S V w x; Q r1.1 r1.2.1 r1.2.2.2 A) ≤ C
  | [], S, g, V, x, hQ => by
    simpa [traceWalk] using hQ S g V x (by simp)
  | c :: ws, S, g, V, x, hQ => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    by_cases hp : (c, x) ∈ S
    · rw [extProb_congr S g
        (E₂ := fun A => let r1 := traceWalk A S V ws (g (c, x)); Q r1.1 r1.2.1 r1.2.2.2 A)
        fun A hA => by simp only [traceWalk, hp, ↓reduceIte, hA (c, x) hp]]
      exact extProb_trace_after_walk_le Q ws S g V (g (c, x)) fun S' g' V' z' hV =>
        hQ S' g' V' z' (by simp only [List.length_cons]; omega)
    · rw [extProb_split_fresh S g (c, x) hp]
      have hterm : ∀ y : Fin n,
          extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => let r1 := traceWalk A S V (c :: ws) x; Q r1.1 r1.2.1 r1.2.2.2 A) ≤ C := by
        intro y
        rw [extProb_congr _ _
          (E₂ := fun A => let r1 := traceWalk A (insert (c, x) S) (insert y V) ws y;
            Q r1.1 r1.2.1 r1.2.2.2 A)
          fun A hA => by
            have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
            simp only [traceWalk, hp, ↓reduceIte, hAy]]
        exact extProb_trace_after_walk_le Q ws (insert (c, x) S) (Function.update g (c, x) y)
          (insert y V) y fun S' g' V' z' hV =>
            hQ S' g' V' z' (by
              have hcard := Finset.card_insert_le y V
              simp only [List.length_cons]; omega)
      calc (∑ y : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => let r1 := traceWalk A S V (c :: ws) x; Q r1.1 r1.2.1 r1.2.2.2 A)) / (n : ℝ)
          ≤ (∑ _y : Fin n, C) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hterm y) hn_pos.le
        _ = C := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel_left₀ C hn_pos.ne']

/-- Chaining a collision in walk 1 with a uniform conditional bound `C` on walk 2. -/
private lemma extProb_trace_coll_and_after_le {n : ℕ} [NeZero n]
    (Q : Finset (Bool × Fin n) → Finset (Fin n) → Fin n → BinaryDFA n → Prop)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (g : Bool × Fin n → Fin n)
      (V : Finset (Fin n)) (x : Fin n),
      (∀ S' g' V' z', V'.card ≤ V.card + w.length → extProb S' g' (Q S' V' z') ≤ C) →
      extProb S g (fun A => let r1 := traceWalk A S V w x; 1 ≤ r1.2.2.1 ∧ Q r1.1 r1.2.1 r1.2.2.2 A) ≤
        ((∑ i ∈ Finset.range w.length, (V.card + i : ℝ)) / (n : ℝ)) * C
  | [], S, g, V, x, _ => by
    have h0 : extProb S g (fun A => let r1 := traceWalk A S V [] x; 1 ≤ r1.2.2.1 ∧ Q r1.1 r1.2.1 r1.2.2.2 A) = 0 := by
      classical
      simp [extProb, traceWalk]
    rw [h0]; simp
  | c :: ws, S, g, V, x, hQ => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    by_cases hp : (c, x) ∈ S
    · rw [extProb_congr S g
        (E₂ := fun A => let r1 := traceWalk A S V ws (g (c, x)); 1 ≤ r1.2.2.1 ∧ Q r1.1 r1.2.1 r1.2.2.2 A)
        fun A hA => by simp only [traceWalk, hp, ↓reduceIte, hA (c, x) hp]]
      refine le_trans (extProb_trace_coll_and_after_le Q hC ws S g V (g (c, x))
        fun S' g' V' z' hV => hQ S' g' V' z' (by simp only [List.length_cons]; omega)) ?_
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hn_pos.le) hC
      rw [List.length_cons, Finset.sum_range_succ]
      have : (0 : ℝ) ≤ (V.card + ws.length : ℝ) := by positivity
      linarith
    · rw [extProb_split_fresh S g (c, x) hp]
      have hterm : ∀ y : Fin n,
          extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => let r1 := traceWalk A S V (c :: ws) x; 1 ≤ r1.2.2.1 ∧ Q r1.1 r1.2.1 r1.2.2.2 A) ≤
          if y ∈ V then C
          else ((∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ)) * C := by
        intro y
        by_cases hy : y ∈ V
        · simp only [hy, ↓reduceIte]
          refine le_trans (extProb_mono _ _ fun A _ h => h.2) ?_
          rw [extProb_congr _ _
            (E₂ := fun A => let r1 := traceWalk A (insert (c, x) S) (insert y V) ws y;
              Q r1.1 r1.2.1 r1.2.2.2 A)
            fun A hA => by
              have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
              simp only [traceWalk, hp, ↓reduceIte, hAy]]
          exact extProb_trace_after_walk_le Q ws (insert (c, x) S) (Function.update g (c, x) y)
            (insert y V) y fun S' g' V' z' hV =>
              hQ S' g' V' z' (by rw [Finset.insert_eq_of_mem hy] at hV; simp only [List.length_cons]; omega)
        · simp only [hy, ↓reduceIte]
          rw [extProb_congr _ _
            (E₂ := fun A => let r1 := traceWalk A (insert (c, x) S) (insert y V) ws y;
              1 ≤ r1.2.2.1 ∧ Q r1.1 r1.2.1 r1.2.2.2 A)
            fun A hA => by
              have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
              simp only [traceWalk, hp, ↓reduceIte, hAy, hy, zero_add]]
          have hih := extProb_trace_coll_and_after_le Q hC ws (insert (c, x) S)
            (Function.update g (c, x) y) (insert y V) y fun S' g' V' z' hV =>
              hQ S' g' V' z' (by
                have hcard := Finset.card_insert_le y V
                simp only [List.length_cons]; omega)
          rwa [Finset.card_insert_of_notMem hy] at hih
      have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hterm y
      have hsplit : ∑ y : Fin n,
          (if y ∈ V then C
           else ((∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ)) * C) ≤
          ((V.card : ℝ) + ∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) * C := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hf1 : (Finset.univ.filter (fun y : Fin n => y ∈ V)).card = V.card := by
          rw [show Finset.univ.filter (fun y : Fin n => y ∈ V) = V by ext y; simp]
        have hf2 : ((Finset.univ.filter (fun y : Fin n => y ∉ V)).card : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (le_trans (Finset.card_filter_le _ _) (by simp))
        rw [hf1]
        have hnn : 0 ≤ ((∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ)) * C := by
          positivity
        have hmul := mul_le_mul_of_nonneg_right hf2 hnn
        have hcancel : (n : ℝ) * (((∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) / (n : ℝ)) * C) =
            (∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) * C := by
          field_simp
        rw [hcancel] at hmul
        linarith
      have hshift : (V.card : ℝ) + ∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ) =
          ∑ i ∈ Finset.range (c :: ws).length, (V.card + i : ℝ) := by
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      calc (∑ y : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => let r1 := traceWalk A S V (c :: ws) x; 1 ≤ r1.2.2.1 ∧ Q r1.1 r1.2.1 r1.2.2.2 A)) / (n : ℝ)
          ≤ (((V.card : ℝ) + ∑ i ∈ Finset.range ws.length, ((V.card + 1 : ℕ) + i : ℝ)) * C) / (n : ℝ) :=
            div_le_div_of_nonneg_right (le_trans hsum hsplit) hn_pos.le
        _ = ((∑ i ∈ Finset.range (c :: ws).length, (V.card + i : ℝ)) / (n : ℝ)) * C := by
            rw [hshift, mul_div_right_comm]

/-- Probability that a fresh walk of length `j ≥ 1` starting at `x ∉ V` (with `FreshHead` on
`insert x V`) hits a specific target `z ∈ V` on its final step without earlier collisions is `≤ 1/n`. -/
private lemma extProb_fresh_hit_target_le {n : ℕ} [NeZero n] :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (g : Bool × Fin n → Fin n)
      (V : Finset (Fin n)) (x z : Fin n),
      w ≠ [] → FreshHead S V x →
      extProb S g (fun A =>
        (traceWalk A S V (w.take (w.length - 1)) x).2.2.1 = 0 ∧
        applyWord A w x = z) ≤ 1 / (n : ℝ)
  | [], _, _, _, _, _, hw, _ => absurd rfl hw
  | [c], S, g, V, x, z, _, hf => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hp : (c, x) ∉ S := hf.2.1 c
    rw [extProb_split_fresh S g (c, x) hp]
    have hterm : ∀ y : Fin n,
        extProb (insert (c, x) S) (Function.update g (c, x) y)
          (fun A => (traceWalk A S V ([c].take ([c].length - 1)) x).2.2.1 = 0 ∧ applyWord A [c] x = z) ≤
        if y = z then 1 else 0 := by
      intro y
      by_cases hy : y = z
      · simp only [hy, ↓reduceIte]; exact extProb_le_one _ _ _
      · simp only [hy, ↓reduceIte]
        have hzero : extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => (traceWalk A S V ([c].take ([c].length - 1)) x).2.2.1 = 0 ∧ applyWord A [c] x = z) = 0 := by
          rw [extProb_congr _ _ (E₂ := fun _ => False) fun A hA => by
            have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
            simp [applyWord_cons, applyWord_nil, hAy, hy]]
          classical
          simp [extProb]
        exact hzero.le
    calc (∑ y : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => (traceWalk A S V ([c].take ([c].length - 1)) x).2.2.1 = 0 ∧ applyWord A [c] x = z)) / (n : ℝ)
        ≤ (∑ y : Fin n, if y = z then (1 : ℝ) else 0) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hterm y) hn_pos.le
      _ = 1 / (n : ℝ) := by simp
  | c :: c' :: ws, S, g, V, x, z, _, hf => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hp : (c, x) ∉ S := hf.2.1 c
    rw [extProb_split_fresh S g (c, x) hp]
    have hterm : ∀ y : Fin n,
        extProb (insert (c, x) S) (Function.update g (c, x) y)
          (fun A => (traceWalk A S V ((c :: c' :: ws).take ((c :: c' :: ws).length - 1)) x).2.2.1 = 0 ∧
            applyWord A (c :: c' :: ws) x = z) ≤ 1 / (n : ℝ) := by
      intro y
      by_cases hy : y ∈ V
      · have hzero : extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => (traceWalk A S V ((c :: c' :: ws).take ((c :: c' :: ws).length - 1)) x).2.2.1 = 0 ∧
              applyWord A (c :: c' :: ws) x = z) = 0 := by
          rw [extProb_congr _ _ (E₂ := fun _ => False) fun A hA => by
            have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
            have htake : (c :: c' :: ws).take ((c :: c' :: ws).length - 1) =
                c :: (c' :: ws).take ((c' :: ws).length - 1) := by
              simp [List.take_succ_cons]
            rw [htake]
            simp [traceWalk, hp, hAy, hy]]
          classical
          simp [extProb]
        rw [hzero]; positivity
      · rw [extProb_congr _ _
          (E₂ := fun A => (traceWalk A (insert (c, x) S) (insert y V) ((c' :: ws).take ((c' :: ws).length - 1)) y).2.2.1 = 0 ∧
            applyWord A (c' :: ws) y = z)
          fun A hA => by
            have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
            have htake : (c :: c' :: ws).take ((c :: c' :: ws).length - 1) =
                c :: (c' :: ws).take ((c' :: ws).length - 1) := by
              simp [List.take_succ_cons]
            rw [htake]
            simp only [traceWalk, hp, ↓reduceIte, hAy, hy, zero_add, applyWord_cons]]
        exact extProb_fresh_hit_target_le (c' :: ws) (insert (c, x) S)
          (Function.update g (c, x) y) (insert y V) y z (List.cons_ne_nil _ _)
          (freshHead_step hf c hy)
    calc (∑ y : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => (traceWalk A S V ((c :: c' :: ws).take ((c :: c' :: ws).length - 1)) x).2.2.1 = 0 ∧
              applyWord A (c :: c' :: ws) x = z)) / (n : ℝ)
        ≤ (∑ _y : Fin n, 1 / (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hterm y) hn_pos.le
      _ = 1 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hn_pos.ne']

/-- Set of vertices from which a `b`-step is taken along word `w` starting at `x`. -/
private def blueVerts {n : ℕ} (A : BinaryDFA n) : List Bool → Fin n → Finset (Fin n)
  | [], _ => ∅
  | c :: ws, x => if c then insert x (blueVerts A ws (A c x)) else blueVerts A ws (A c x)

private lemma isBlueSafe_iff_blueVerts {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) :
    ∀ (w : List Bool) (x : Fin n),
      isBlueSafe A χ w x ↔ ∀ q ∈ blueVerts A w x, χ q = true
  | [], _ => by simp [isBlueSafe, blueVerts]
  | c :: ws, x => by
    cases c
    · simp [isBlueSafe, blueVerts, isBlueSafe_iff_blueVerts A χ ws (A false x)]
    · simp [isBlueSafe, blueVerts, isBlueSafe_iff_blueVerts A χ ws (A true x)]

private lemma blueVerts_fresh_props {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      FreshHead S V x → (traceWalk A S V w x).2.2.1 = 0 →
      blueVerts A w x ⊆ (traceWalk A S V w x).2.1 ∧
      (∀ q ∈ blueVerts A w x, q = x ∨ q ∉ V) ∧
      (blueVerts A w x).card = w.count true
  | [], _, _, _, _, _ => by simp [blueVerts]
  | c :: ws, S, V, x, hf, hc0 => by
    have hnotS : (c, x) ∉ S := hf.2.1 c
    simp only [traceWalk, hnotS, ↓reduceIte] at hc0
    have hy : A c x ∉ V := by intro hmem; simp [hmem] at hc0
    simp only [hy, ↓reduceIte, zero_add] at hc0
    have hrec := blueVerts_fresh_props A ws (insert (c, x) S) (insert (A c x) V) (A c x)
      (freshHead_step hf c hy) hc0
    have hsubV : (traceWalk A S V (c :: ws) x).2.1 =
        (traceWalk A (insert (c, x) S) (insert (A c x) V) ws (A c x)).2.1 := by
      simp [traceWalk, hnotS]
    have hx_not_tail : x ∉ blueVerts A ws (A c x) := by
      intro hmem
      rcases hrec.2.1 x hmem with heq | hnot
      · exact hy (heq ▸ hf.1)
      · exact hnot (Finset.mem_insert_of_mem hf.1)
    have htail_disj : ∀ q ∈ blueVerts A ws (A c x), q ∉ V := by
      intro q hq
      rcases hrec.2.1 q hq with rfl | hnot
      · exact hy
      · exact fun hV => hnot (Finset.mem_insert_of_mem hV)
    cases c
    · refine ⟨?_, ?_, ?_⟩
      · rw [hsubV]; exact hrec.1
      · intro q hq; exact Or.inr (htail_disj q hq)
      · simpa [blueVerts, List.count_cons] using hrec.2.2
    · refine ⟨?_, ?_, ?_⟩
      · simp only [hsubV, blueVerts, ↓reduceIte]
        refine Finset.insert_subset ?_ hrec.1
        exact traceWalk_subset_V A _ _ ws (A true x) (Finset.mem_insert_of_mem hf.1)
      · intro q hq
        simp only [blueVerts, ↓reduceIte, Finset.mem_insert] at hq
        rcases hq with rfl | hq'
        · exact Or.inl rfl
        · exact Or.inr (htail_disj q hq')
      · simp only [blueVerts, ↓reduceIte, Finset.card_insert_of_notMem hx_not_tail,
          List.count_cons, beq_self_eq_true, hrec.2.2]

/-! ## Remaining 2-Walk Mean Bounds (Lemma 5.1(1) & Theorem 5.3(1)) -/

/-- Second-moment collision sum `R_2(h) = n⁻¹ ∑_{x, y} P_α^h(x, y)²`. -/
private noncomputable def R2_walk {n : ℕ} (A : BinaryDFA n) (h : ℕ) : ℝ :=
  (∑ x : Fin n, ∑ y : Fin n, matPow (matP A) h x y ^ 2) / (n : ℝ)

/-- Longest common prefix length of two words `w₁ w₂ : Fin r → Bool`. -/
private def lcpFin : ∀ {r : ℕ}, (Fin r → Bool) → (Fin r → Bool) → ℕ
  | 0, _, _ => 0
  | _ + 1, w₁, w₂ =>
    if w₁ 0 = w₂ 0 then 1 + lcpFin (fun i => w₁ i.succ) (fun i => w₂ i.succ) else 0

private lemma lcpFin_le : ∀ {r : ℕ} (w₁ w₂ : Fin r → Bool), lcpFin w₁ w₂ ≤ r
  | 0, _, _ => le_rfl
  | _ + 1, w₁, w₂ => by
    unfold lcpFin
    split_ifs
    · have := lcpFin_le (fun i => w₁ i.succ) (fun i => w₂ i.succ); omega
    · omega

private lemma lcpFin_eq_iff : ∀ {r : ℕ} (w₁ w₂ : Fin r → Bool), lcpFin w₁ w₂ = r ↔ w₁ = w₂
  | 0, w₁, w₂ => by
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | r + 1, w₁, w₂ => by
    unfold lcpFin
    split_ifs with h0
    · constructor
      · intro h
        have h' : lcpFin (fun i => w₁ i.succ) (fun i => w₂ i.succ) = r := by omega
        have htail := (lcpFin_eq_iff (fun i => w₁ i.succ) (fun i => w₂ i.succ)).mp h'
        funext i
        refine Fin.cases h0 (fun j => congr_fun htail j) i
      · intro h; subst h
        have := (lcpFin_eq_iff (fun i => w₁ i.succ) (fun i => w₁ i.succ)).mpr rfl
        omega
    · constructor
      · intro h; cases h
      · intro h; subst h; exact absurd rfl h0

private lemma list_ofFn_take_lcpFin :
    ∀ {r : ℕ} (w₁ w₂ : Fin r → Bool),
      (List.ofFn w₁).take (lcpFin w₁ w₂) = (List.ofFn w₂).take (lcpFin w₁ w₂)
  | 0, _, _ => by simp [lcpFin]
  | _ + 1, w₁, w₂ => by
    unfold lcpFin
    split_ifs with h0
    · rw [List.ofFn_succ, List.ofFn_succ, h0, show 1 + lcpFin (fun i => w₁ i.succ) (fun i => w₂ i.succ) =
        lcpFin (fun i => w₁ i.succ) (fun i => w₂ i.succ) + 1 by omega,
        List.take_succ_cons, List.take_succ_cons, list_ofFn_take_lcpFin]
    · simp

private lemma traceWalk_append {n : ℕ} (A : BinaryDFA n) :
    ∀ (u v : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      let r1 := traceWalk A S V u x
      let r2 := traceWalk A r1.1 r1.2.1 v r1.2.2.2
      traceWalk A S V (u ++ v) x = (r2.1, r2.2.1, r1.2.2.1 + r2.2.2.1, r2.2.2.2)
  | [], v, S, V, x => by simp [traceWalk]
  | c :: us, v, S, V, x => by
    simp only [List.cons_append]
    by_cases hp : (c, x) ∈ S
    · simp only [traceWalk, hp, ↓reduceIte]
      exact traceWalk_append A us v S V (A c x)
    · simp only [traceWalk, hp, ↓reduceIte]
      have ih := traceWalk_append A us v (insert (c, x) S) (insert (A c x) V) (A c x)
      dsimp only at ih ⊢
      rw [ih]
      ext <;> simp [add_assoc]

private lemma traceWalk_coll_zero_freshHead {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      FreshHead S V x → (traceWalk A S V w x).2.2.1 = 0 →
      FreshHead (traceWalk A S V w x).1 (traceWalk A S V w x).2.1 (applyWord A w x)
  | [], S, V, x, hf, _ => by simpa [traceWalk, applyWord_nil] using hf
  | c :: ws, S, V, x, hf, hc0 => by
    have hnotS : (c, x) ∉ S := hf.2.1 c
    simp only [traceWalk, hnotS, ↓reduceIte] at hc0 ⊢
    have hy : A c x ∉ V := by intro hmem; simp [hmem] at hc0
    simp only [hy, ↓reduceIte, zero_add] at hc0
    simpa [applyWord_cons] using
      traceWalk_coll_zero_freshHead A ws (insert (c, x) S) (insert (A c x) V) (A c x)
        (freshHead_step hf c hy) hc0

private lemma traceWalk_coll_zero_new_slots_not_mem {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      FreshHead S V x → (traceWalk A S V w x).2.2.1 = 0 →
      ∀ p ∈ (traceWalk A S V w x).1, p ∈ S ∨ p.2 = x ∨ p.2 ∉ V
  | [], _, _, _, _, _, p, hp => Or.inl hp
  | c :: ws, S, V, x, hf, hc0, p, hp => by
    have hnotS : (c, x) ∉ S := hf.2.1 c
    simp only [traceWalk, hnotS, ↓reduceIte] at hc0 hp
    have hy : A c x ∉ V := by intro hmem; simp [hmem] at hc0
    simp only [hy, ↓reduceIte, zero_add] at hc0
    rcases traceWalk_coll_zero_new_slots_not_mem A ws (insert (c, x) S) (insert (A c x) V)
        (A c x) (freshHead_step hf c hy) hc0 p hp with hS' | hpy | hnotV'
    · rcases Finset.mem_insert.mp hS' with rfl | hS
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hS
    · exact Or.inr (Or.inr (hpy ▸ hy))
    · exact Or.inr (Or.inr (fun hV => hnotV' (Finset.mem_insert_of_mem hV)))

private lemma sum_wordWeight_theta (θ : ℝ) :
    ∀ (r : ℕ), ∑ w : Fin r → Bool, wordWeight w * θ ^ ((List.ofFn w).count true) =
      (1 - alphaTilt + alphaTilt * θ) ^ r
  | 0 => by simp [wordWeight]
  | r + 1 => by
    let e : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨c, w⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm : ∀ (c : Bool) (w : Fin r → Bool),
        wordWeight (Fin.cons c w) * θ ^ ((List.ofFn (Fin.cons c w)).count true) =
          ((if c then alphaTilt * θ else 1 - alphaTilt) *
            (wordWeight w * θ ^ ((List.ofFn w).count true))) := by
      intro c w
      have hw : wordWeight (Fin.cons c w) = (if c then alphaTilt else 1 - alphaTilt) * wordWeight w := by
        unfold wordWeight; rw [Fin.prod_univ_succ]; simp
      have hl : List.ofFn (Fin.cons c w) = c :: List.ofFn w := by
        rw [List.ofFn_succ]; simp
      rw [hw, hl, List.count_cons]
      cases c <;> simp [pow_succ] <;> ring
    simp_rw [e, Equiv.coe_fn_symm_mk, hterm, ← Finset.mul_sum, sum_wordWeight_theta θ r,
      Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [pow_succ']; ring

/-- Blue-vertex count of `B₁ ∪ B₂` along two fresh walks sharing their longest common prefix. -/
private def lcpBlueCount : ∀ {r : ℕ}, (Fin r → Bool) → (Fin r → Bool) → ℕ
  | 0, _, _ => 0
  | _ + 1, w₁, w₂ =>
    if w₁ 0 = w₂ 0 then
      (if w₁ 0 then 1 else 0) + lcpBlueCount (fun i => w₁ i.succ) (fun i => w₂ i.succ)
    else
      1 + (List.ofFn (fun i => w₁ i.succ)).count true +
          (List.ofFn (fun i => w₂ i.succ)).count true

private lemma blueVerts_lcp_fresh_props {n : ℕ} (A : BinaryDFA n) :
    ∀ {r : ℕ} (w₁ w₂ : Fin r → Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      FreshHead S V x →
      let r1 := traceWalk A S V (List.ofFn w₁) x
      let u_k := applyWord A ((List.ofFn w₁).take (lcpFin w₁ w₂)) x
      let r2 := traceWalk A r1.1 r1.2.1 ((List.ofFn w₂).drop (lcpFin w₁ w₂)) u_k
      r1.2.2.1 = 0 → r2.2.2.1 = 0 →
      (∀ q ∈ blueVerts A (List.ofFn w₁) x ∪ blueVerts A (List.ofFn w₂) x, q = x ∨ q ∉ V) ∧
      (blueVerts A (List.ofFn w₁) x ∪ blueVerts A (List.ofFn w₂) x).card = lcpBlueCount w₁ w₂
  | 0, w₁, w₂, S, V, x, _, _, _ => by
    simp [blueVerts, lcpBlueCount]
  | r + 1, w₁, w₂, S, V, x, hf, hc1, hc2 => by
    set c₁ := w₁ 0
    set c₂ := w₂ 0
    set w₁' : Fin r → Bool := fun i => w₁ i.succ
    set w₂' : Fin r → Bool := fun i => w₂ i.succ
    have hof1 : List.ofFn w₁ = c₁ :: List.ofFn w₁' := List.ofFn_succ
    have hof2 : List.ofFn w₂ = c₂ :: List.ofFn w₂' := List.ofFn_succ
    have hnotS1 : (c₁, x) ∉ S := hf.2.1 c₁
    rw [hof1] at hc1
    simp only [traceWalk, hnotS1, ↓reduceIte] at hc1
    have hy1 : A c₁ x ∉ V := by intro hmem; simp [hmem] at hc1
    simp only [hy1, ↓reduceIte, zero_add] at hc1
    have hf1 : FreshHead (insert (c₁, x) S) (insert (A c₁ x) V) (A c₁ x) := freshHead_step hf c₁ hy1
    by_cases h0 : c₁ = c₂
    · have hlcp : lcpFin w₁ w₂ = 1 + lcpFin w₁' w₂' := by
        change (if c₁ = c₂ then 1 + lcpFin w₁' w₂' else 0) = _
        simp [h0]
      have hr1_eq : traceWalk A S V (List.ofFn w₁) x =
          let res := traceWalk A (insert (c₁, x) S) (insert (A c₁ x) V) (List.ofFn w₁') (A c₁ x)
          (res.1, res.2.1, res.2.2.1, res.2.2.2) := by
        rw [hof1]; simp only [traceWalk, hnotS1, ↓reduceIte, hy1, zero_add]
      have huk_eq : applyWord A ((List.ofFn w₁).take (lcpFin w₁ w₂)) x =
          applyWord A ((List.ofFn w₁').take (lcpFin w₁' w₂')) (A c₁ x) := by
        rw [hof1, hlcp, show 1 + lcpFin w₁' w₂' = lcpFin w₁' w₂' + 1 by omega,
          List.take_succ_cons, applyWord_cons]
      have hdrop_eq : (List.ofFn w₂).drop (lcpFin w₁ w₂) = (List.ofFn w₂').drop (lcpFin w₁' w₂') := by
        rw [hof2, hlcp, show 1 + lcpFin w₁' w₂' = lcpFin w₁' w₂' + 1 by omega, List.drop_succ_cons]
      have hc2' : (traceWalk A
          (traceWalk A (insert (c₁, x) S) (insert (A c₁ x) V) (List.ofFn w₁') (A c₁ x)).1
          (traceWalk A (insert (c₁, x) S) (insert (A c₁ x) V) (List.ofFn w₁') (A c₁ x)).2.1
          ((List.ofFn w₂').drop (lcpFin w₁' w₂'))
          (applyWord A ((List.ofFn w₁').take (lcpFin w₁' w₂')) (A c₁ x))).2.2.1 = 0 := by
        rw [hr1_eq, huk_eq, hdrop_eq] at hc2
        simpa using hc2
      have ih := blueVerts_lcp_fresh_props A w₁' w₂' (insert (c₁, x) S) (insert (A c₁ x) V) (A c₁ x)
        hf1 hc1 hc2'
      have hsub_disj : ∀ q ∈ blueVerts A (List.ofFn w₁') (A c₁ x) ∪ blueVerts A (List.ofFn w₂') (A c₁ x),
          q ∉ V := by
        intro q hq
        rcases ih.1 q hq with rfl | hnot
        · exact hy1
        · exact fun hV => hnot (Finset.mem_insert_of_mem hV)
      have hx_not_mem : x ∉ blueVerts A (List.ofFn w₁') (A c₁ x) ∪ blueVerts A (List.ofFn w₂') (A c₁ x) :=
        fun hmem => hsub_disj x hmem hf.1
      rw [hof1, hof2, ← h0]
      cases hc₁ : c₁
      · rw [hc₁] at ih hsub_disj
        refine ⟨fun q hq => Or.inr (hsub_disj q (by simpa [blueVerts] using hq)), ?_⟩
        have hl : lcpBlueCount w₁ w₂ = lcpBlueCount w₁' w₂' := by
          change (if c₁ = c₂ then (if c₁ = true then 1 else 0) + lcpBlueCount w₁' w₂' else _) = _
          rw [← h0, hc₁]; simp
        simpa [blueVerts, hl] using ih.2
      · rw [hc₁] at ih hsub_disj hx_not_mem
        refine ⟨?_, ?_⟩
        · intro q hq
          simp only [blueVerts, ↓reduceIte, Finset.union_insert, Finset.insert_union,
            Finset.mem_insert] at hq
          rcases hq with rfl | rfl | hq'
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr (hsub_disj q hq')
        · have hl : lcpBlueCount w₁ w₂ = 1 + lcpBlueCount w₁' w₂' := by
            change (if c₁ = c₂ then (if c₁ = true then 1 else 0) + lcpBlueCount w₁' w₂' else _) = _
            rw [← h0, hc₁]; simp
          rw [hl]
          simp only [blueVerts, ↓reduceIte]
          rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem,
            Finset.card_insert_of_notMem hx_not_mem, ih.2]
          omega
    · have hlcp : lcpFin w₁ w₂ = 0 := by
        change (if c₁ = c₂ then _ else 0) = 0; simp [h0]
      have hr1_c0 : (traceWalk A S V (List.ofFn w₁) x).2.2.1 = 0 := by
        rw [hof1]; simp only [traceWalk, hnotS1, ↓reduceIte, hy1, zero_add]; exact hc1
      have hbv1 := blueVerts_fresh_props A (List.ofFn w₁) S V x hf hr1_c0
      have hnotS2 : (c₂, x) ∉ (traceWalk A S V (List.ofFn w₁) x).1 := by
        rw [hof1]; simp only [traceWalk, hnotS1, ↓reduceIte]
        intro hmem
        rcases traceWalk_coll_zero_new_slots_not_mem A (List.ofFn w₁') (insert (c₁, x) S)
            (insert (A c₁ x) V) (A c₁ x) hf1 hc1 (c₂, x) hmem with hS' | hpx | hnotV'
        · rcases Finset.mem_insert.mp hS' with heq | hS
          · exact h0 ((Prod.mk.inj heq).1).symm
          · exact hf.2.1 c₂ hS
        · exact hy1 (hpx.symm ▸ hf.1)
        · exact hnotV' (Finset.mem_insert_of_mem hf.1)
      rw [hlcp, List.take_zero, applyWord_nil, List.drop_zero, hof2] at hc2
      simp only [traceWalk, hnotS2, ↓reduceIte] at hc2
      have hy2 : A c₂ x ∉ (traceWalk A S V (List.ofFn w₁) x).2.1 := by
        intro hmem
        rw [ite_eq_left_iff.mpr fun hn => absurd hmem hn] at hc2
        omega
      simp only [hy2, ↓reduceIte, zero_add] at hc2
      have hV_sub : V ⊆ (traceWalk A S V (List.ofFn w₁) x).2.1 :=
        traceWalk_subset_V A S V (List.ofFn w₁) x
      have hf2 : FreshHead (insert (c₂, x) (traceWalk A S V (List.ofFn w₁) x).1)
          (insert (A c₂ x) (traceWalk A S V (List.ofFn w₁) x).2.1) (A c₂ x) := by
        refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro c' hmem
          rcases Finset.mem_insert.mp hmem with heq | hS
          · exact hy2 ((Prod.mk.inj heq).2.symm ▸ hV_sub hf.1)
          · have hfh_end := traceWalk_coll_zero_freshHead A (List.ofFn w₁) S V x hf hr1_c0
            exact hy2 (hfh_end.2.2 _ hS)
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hS
          · exact Finset.mem_insert_of_mem (hV_sub hf.1)
          · have hfh_end := traceWalk_coll_zero_freshHead A (List.ofFn w₁) S V x hf hr1_c0
            exact Finset.mem_insert_of_mem (hfh_end.2.2 p hS)
      have hbv2 := blueVerts_fresh_props A (List.ofFn w₂')
        (insert (c₂, x) (traceWalk A S V (List.ofFn w₁) x).1)
        (insert (A c₂ x) (traceWalk A S V (List.ofFn w₁) x).2.1) (A c₂ x) hf2 hc2
      have hbv2_disj_V1 : ∀ q ∈ blueVerts A (List.ofFn w₂') (A c₂ x),
          q ∉ (traceWalk A S V (List.ofFn w₁) x).2.1 := by
        intro q hq
        rcases hbv2.2.1 q hq with rfl | hnot
        · exact hy2
        · exact fun hV1 => hnot (Finset.mem_insert_of_mem hV1)
      have hbv2_disj_bv1 : Disjoint (blueVerts A (List.ofFn w₁) x)
          (blueVerts A (List.ofFn w₂') (A c₂ x)) :=
        Finset.disjoint_left.mpr fun q hq1 hq2 => hbv2_disj_V1 q hq2 (hbv1.1 hq1)
      have hl : lcpBlueCount w₁ w₂ = 1 + (List.ofFn w₁').count true + (List.ofFn w₂').count true := by
        change (if c₁ = c₂ then _ else 1 + (List.ofFn w₁').count true + (List.ofFn w₂').count true) = _
        simp [h0]
      rw [hl]
      cases hc₁ : c₁ <;> cases hc₂ : c₂
      · exact absurd (hc₁.trans hc₂.symm) h0
      · -- c₁ = false, c₂ = true
        have hx_not_bv1 : x ∉ blueVerts A (List.ofFn w₁) x := by
          rw [hof1, hc₁]; simp only [blueVerts, Bool.false_eq_true, ↓reduceIte]
          intro hmem
          have hbv1' := blueVerts_fresh_props A (List.ofFn w₁') (insert (c₁, x) S)
            (insert (A c₁ x) V) (A c₁ x) hf1 hc1
          rw [hc₁] at hbv1'
          rcases hbv1'.2.1 x hmem with heq | hnot
          · rw [hc₁] at hy1; exact hy1 (heq ▸ hf.1)
          · exact hnot (Finset.mem_insert_of_mem hf.1)
        have hx_not_bv2 : x ∉ blueVerts A (List.ofFn w₂') (A true x) := fun hmem =>
          hbv2_disj_V1 x (hc₂ ▸ hmem) (hV_sub hf.1)
        refine ⟨?_, ?_⟩
        · intro q hq
          rw [Finset.mem_union] at hq
          rcases hq with hq1 | hq2
          · exact hbv1.2.1 q hq1
          · rw [hof2, hc₂] at hq2
            simp only [blueVerts, ↓reduceIte, Finset.mem_insert] at hq2
            rcases hq2 with rfl | hq2'
            · exact Or.inl rfl
            · exact Or.inr fun hV => hbv2_disj_V1 q (hc₂ ▸ hq2') (hV_sub hV)
        · rw [hof2, hc₂]
          simp only [blueVerts, ↓reduceIte, Finset.union_insert]
          have hx_not_u : x ∉ blueVerts A (List.ofFn w₁) x ∪ blueVerts A (List.ofFn w₂') (A true x) := by
            rw [Finset.mem_union]; push Not; exact ⟨hx_not_bv1, hx_not_bv2⟩
          rw [Finset.card_insert_of_notMem hx_not_u,
            Finset.card_union_of_disjoint (hc₂ ▸ hbv2_disj_bv1),
            hbv1.2.2, hof1, hc₁]
          have hcnt1 : (false :: List.ofFn w₁').count true = (List.ofFn w₁').count true := by
            simp [List.count_cons]
          have hcard2 := hbv2.2.2
          rw [hc₂] at hcard2
          rw [hcnt1, hcard2]; omega
      · -- c₁ = true, c₂ = false
        refine ⟨?_, ?_⟩
        · intro q hq
          rw [Finset.mem_union] at hq
          rcases hq with hq1 | hq2
          · exact hbv1.2.1 q hq1
          · rw [hof2, hc₂] at hq2
            simp only [blueVerts, Bool.false_eq_true, ↓reduceIte] at hq2
            exact Or.inr fun hV => hbv2_disj_V1 q (hc₂ ▸ hq2) (hV_sub hV)
        · rw [hof2, hc₂]
          simp only [blueVerts, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.card_union_of_disjoint (hc₂ ▸ hbv2_disj_bv1),
            hbv1.2.2, hof1, hc₁]
          have hcnt1 : (true :: List.ofFn w₁').count true = (List.ofFn w₁').count true + 1 := by
            simp [List.count_cons]
          have hcard2 := hbv2.2.2
          rw [hc₂] at hcard2
          rw [hcnt1, hcard2]; omega
      · exact absurd (hc₁.trans hc₂.symm) h0

private lemma sum_wordWeight_lcpBlueCount_le (r : ℕ) :
    ∑ w₁ : Fin r → Bool, ∑ w₂ : Fin r → Bool,
      wordWeight w₁ * wordWeight w₂ * thetaBlue ^ lcpBlueCount w₁ w₂ ≤
        (128 / 119 : ℝ) * ((8281 / 10000 : ℝ) ^ r) := by
  induction r with
  | zero =>
    simp [wordWeight, lcpBlueCount]
    norm_num
  | succ r ih =>
    let e : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨c, w⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ (c₁ : Bool) (w₁' : Fin r → Bool),
        ∑ w₂ : Fin (r + 1) → Bool, wordWeight (Fin.cons c₁ w₁') * wordWeight w₂ *
          thetaBlue ^ lcpBlueCount (Fin.cons c₁ w₁') w₂ =
        ∑ c₂ : Bool, ∑ w₂' : Fin r → Bool, wordWeight (Fin.cons c₁ w₁') * wordWeight (Fin.cons c₂ w₂') *
          thetaBlue ^ lcpBlueCount (Fin.cons c₁ w₁') (Fin.cons c₂ w₂') := by
      intro c₁ w₁'
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rfl
    simp_rw [e, Equiv.coe_fn_symm_mk, hinner]
    have hswap : ∀ c₁ : Bool,
        ∑ w₁' : Fin r → Bool, ∑ c₂ : Bool, ∑ w₂' : Fin r → Bool,
          wordWeight (Fin.cons c₁ w₁') * wordWeight (Fin.cons c₂ w₂') *
            thetaBlue ^ lcpBlueCount (Fin.cons c₁ w₁') (Fin.cons c₂ w₂') =
        ∑ c₂ : Bool, ∑ w₁' : Fin r → Bool, ∑ w₂' : Fin r → Bool,
          wordWeight (Fin.cons c₁ w₁') * wordWeight (Fin.cons c₂ w₂') *
            thetaBlue ^ lcpBlueCount (Fin.cons c₁ w₁') (Fin.cons c₂ w₂') := by
      intro c₁; rw [Finset.sum_comm]
    simp_rw [hswap, Fintype.sum_bool]
    have hwc : ∀ (c : Bool) (w : Fin r → Bool),
        wordWeight (Fin.cons c w) = (if c then alphaTilt else 1 - alphaTilt) * wordWeight w := by
      intro c w; unfold wordWeight; rw [Fin.prod_univ_succ]; simp
    have hll_eq : ∀ (c : Bool) (w₁' w₂' : Fin r → Bool),
        lcpBlueCount (Fin.cons c w₁') (Fin.cons c w₂') =
          (if c then 1 else 0) + lcpBlueCount w₁' w₂' := by
      intro c w₁' w₂'
      change (if c = c then (if c = true then 1 else 0) + lcpBlueCount w₁' w₂' else _) = _
      simp
    have hll_ne : ∀ (c₁ c₂ : Bool) (w₁' w₂' : Fin r → Bool), c₁ ≠ c₂ →
        lcpBlueCount (Fin.cons c₁ w₁') (Fin.cons c₂ w₂') =
          1 + (List.ofFn w₁').count true + (List.ofFn w₂').count true := by
      intro c₁ c₂ w₁' w₂' hne
      change (if c₁ = c₂ then _ else 1 + (List.ofFn w₁').count true + (List.ofFn w₂').count true) = _
      simp [hne]
    set S := ∑ w₁' : Fin r → Bool, ∑ w₂' : Fin r → Bool,
      wordWeight w₁' * wordWeight w₂' * thetaBlue ^ lcpBlueCount w₁' w₂'
    have hTT : ∑ w₁' : Fin r → Bool, ∑ w₂' : Fin r → Bool,
        wordWeight (Fin.cons true w₁') * wordWeight (Fin.cons true w₂') *
          thetaBlue ^ lcpBlueCount (Fin.cons true w₁') (Fin.cons true w₂') =
        alphaTilt ^ 2 * thetaBlue * S := by
      simp only [hwc, hll_eq, ↓reduceIte, pow_add, pow_one]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₁' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂' _ => by ring
    have hFF : ∑ w₁' : Fin r → Bool, ∑ w₂' : Fin r → Bool,
        wordWeight (Fin.cons false w₁') * wordWeight (Fin.cons false w₂') *
          thetaBlue ^ lcpBlueCount (Fin.cons false w₁') (Fin.cons false w₂') =
        (1 - alphaTilt) ^ 2 * S := by
      simp only [hwc, hll_eq, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₁' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂' _ => by ring
    have hcross : ∀ (c₁ c₂ : Bool), c₁ ≠ c₂ →
        ∑ w₁' : Fin r → Bool, ∑ w₂' : Fin r → Bool,
          wordWeight (Fin.cons c₁ w₁') * wordWeight (Fin.cons c₂ w₂') *
            thetaBlue ^ lcpBlueCount (Fin.cons c₁ w₁') (Fin.cons c₂ w₂') =
          alphaTilt * (1 - alphaTilt) * thetaBlue *
            ((1 - alphaTilt + alphaTilt * thetaBlue) ^ r) ^ 2 := by
      intro c₁ c₂ hne
      have hfactor : (if c₁ then alphaTilt else 1 - alphaTilt) *
          (if c₂ then alphaTilt else 1 - alphaTilt) = alphaTilt * (1 - alphaTilt) := by
        cases c₁ <;> cases c₂ <;> first
          | exact absurd rfl hne
          | (simp only [↓reduceIte, Bool.false_eq_true]; try ring)
      calc ∑ w₁' : Fin r → Bool, ∑ w₂' : Fin r → Bool,
            wordWeight (Fin.cons c₁ w₁') * wordWeight (Fin.cons c₂ w₂') *
              thetaBlue ^ lcpBlueCount (Fin.cons c₁ w₁') (Fin.cons c₂ w₂')
          = alphaTilt * (1 - alphaTilt) * thetaBlue *
              ((∑ w₁' : Fin r → Bool, wordWeight w₁' * thetaBlue ^ ((List.ofFn w₁').count true)) *
               (∑ w₂' : Fin r → Bool, wordWeight w₂' * thetaBlue ^ ((List.ofFn w₂').count true))) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w₁' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w₂' _ => ?_
            rw [hwc, hwc, hll_ne c₁ c₂ w₁' w₂' hne, pow_add, pow_add, pow_one]
            calc ((if c₁ then alphaTilt else 1 - alphaTilt) * wordWeight w₁') *
                  ((if c₂ then alphaTilt else 1 - alphaTilt) * wordWeight w₂') *
                  (thetaBlue * thetaBlue ^ (List.ofFn w₁').count true *
                    thetaBlue ^ (List.ofFn w₂').count true)
                = ((if c₁ then alphaTilt else 1 - alphaTilt) *
                    (if c₂ then alphaTilt else 1 - alphaTilt)) * thetaBlue *
                  ((wordWeight w₁' * thetaBlue ^ (List.ofFn w₁').count true) *
                   (wordWeight w₂' * thetaBlue ^ (List.ofFn w₂').count true)) := by ring
              _ = _ := by rw [hfactor]
        _ = alphaTilt * (1 - alphaTilt) * thetaBlue *
              ((1 - alphaTilt + alphaTilt * thetaBlue) ^ r) ^ 2 := by
            rw [sum_wordWeight_theta, sq]
    rw [hTT, hFF, hcross true false (by decide), hcross false true (by decide)]
    have ha : (1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * thetaBlue = 5068 / 10000 := by
      unfold alphaTilt thetaBlue; norm_num
    have hb : 2 * (alphaTilt * (1 - alphaTilt) * thetaBlue) = 3456 / 10000 := by
      unfold alphaTilt thetaBlue; norm_num
    have hc : (1 - alphaTilt + alphaTilt * thetaBlue) ^ 2 = 8281 / 10000 := by
      unfold alphaTilt thetaBlue; norm_num
    have hpow : ((1 - alphaTilt + alphaTilt * thetaBlue) ^ r) ^ 2 = (8281 / 10000 : ℝ) ^ r := by
      rw [← pow_mul, mul_comm r 2, pow_mul, hc]
    calc alphaTilt ^ 2 * thetaBlue * S +
            alphaTilt * (1 - alphaTilt) * thetaBlue * ((1 - alphaTilt + alphaTilt * thetaBlue) ^ r) ^ 2 +
            (alphaTilt * (1 - alphaTilt) * thetaBlue * ((1 - alphaTilt + alphaTilt * thetaBlue) ^ r) ^ 2 +
             (1 - alphaTilt) ^ 2 * S)
        = (5068 / 10000 : ℝ) * S + (3456 / 10000 : ℝ) * (8281 / 10000 : ℝ) ^ r := by
            rw [← ha, ← hb, ← hpow]; ring
      _ ≤ (5068 / 10000 : ℝ) * ((128 / 119 : ℝ) * (8281 / 10000 : ℝ) ^ r) +
            (3456 / 10000 : ℝ) * (8281 / 10000 : ℝ) ^ r := by
            linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 5068 / 10000)]
      _ = (128 / 119 : ℝ) * (8281 / 10000 : ℝ) ^ (r + 1) := by
            rw [pow_succ]; ring

/-- Sum-over-vertex version of `extProb_trace_after_walk_le`. -/
private lemma extProb_sum_trace_after_walk_le {n : ℕ} [NeZero n]
    (Q : Fin n → Finset (Bool × Fin n) → Finset (Fin n) → Fin n → BinaryDFA n → Prop)
    {C : ℝ} :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (g : Bool × Fin n → Fin n)
      (V : Finset (Fin n)) (x : Fin n),
      (∀ S' g' V' z', V'.card ≤ V.card + w.length →
        ∑ u : Fin n, extProb S' g' (Q u S' V' z') ≤ C) →
      ∑ u : Fin n, extProb S g (fun A => let r1 := traceWalk A S V w x; Q u r1.1 r1.2.1 r1.2.2.2 A) ≤ C
  | [], S, g, V, x, hQ => by
    simpa [traceWalk] using hQ S g V x (by simp)
  | c :: ws, S, g, V, x, hQ => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    by_cases hp : (c, x) ∈ S
    · have hcongr : ∀ u : Fin n,
          extProb S g (fun A => let r1 := traceWalk A S V (c :: ws) x; Q u r1.1 r1.2.1 r1.2.2.2 A) =
          extProb S g (fun A => let r1 := traceWalk A S V ws (g (c, x)); Q u r1.1 r1.2.1 r1.2.2.2 A) := by
        intro u
        refine extProb_congr S g fun A hA => ?_
        simp only [traceWalk, hp, ↓reduceIte, hA (c, x) hp]
      simp_rw [hcongr]
      exact extProb_sum_trace_after_walk_le Q ws S g V (g (c, x)) fun S' g' V' z' hV =>
        hQ S' g' V' z' (by simp only [List.length_cons]; omega)
    · have hsplit : ∀ u : Fin n,
          extProb S g (fun A => let r1 := traceWalk A S V (c :: ws) x; Q u r1.1 r1.2.1 r1.2.2.2 A) =
          (∑ y : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => let r1 := traceWalk A (insert (c, x) S) (insert y V) ws y;
              Q u r1.1 r1.2.1 r1.2.2.2 A)) / (n : ℝ) := by
        intro u
        rw [extProb_split_fresh S g (c, x) hp]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        refine extProb_congr _ _ fun A hA => ?_
        have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
        simp only [traceWalk, hp, ↓reduceIte, hAy]
      simp_rw [hsplit]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hterm : ∀ y : Fin n,
          ∑ u : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => let r1 := traceWalk A (insert (c, x) S) (insert y V) ws y;
              Q u r1.1 r1.2.1 r1.2.2.2 A) ≤ C := by
        intro y
        exact extProb_sum_trace_after_walk_le Q ws (insert (c, x) S) (Function.update g (c, x) y)
          (insert y V) y fun S' g' V' z' hV =>
            hQ S' g' V' z' (by
              have hcard := Finset.card_insert_le y V
              simp only [List.length_cons]; omega)
      calc (∑ y : Fin n, ∑ u : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
              (fun A => let r1 := traceWalk A (insert (c, x) S) (insert y V) ws y;
                Q u r1.1 r1.2.1 r1.2.2.2 A)) / (n : ℝ)
          ≤ (∑ _y : Fin n, C) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hterm y) hn_pos.le
        _ = C := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_div_cancel_left₀ C hn_pos.ne']

/-- A traced subgraph `(S, V)` is closed if every revealed slot has both endpoints in `V`. -/
private def ClosedTrace {n : ℕ} (A : BinaryDFA n) (S : Finset (Bool × Fin n))
    (V : Finset (Fin n)) : Prop :=
  ∀ p ∈ S, p.2 ∈ V ∧ A p.1 p.2 ∈ V

private lemma traceWalk_closedTrace {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      ClosedTrace A S V → x ∈ V →
      ClosedTrace A (traceWalk A S V w x).1 (traceWalk A S V w x).2.1
  | [], S, V, _, hcl, _ => hcl
  | c :: ws, S, V, x, hcl, hx => by
    by_cases hp : (c, x) ∈ S
    · simp only [traceWalk, hp, ↓reduceIte]
      exact traceWalk_closedTrace A ws S V (A c x) hcl (hcl (c, x) hp).2
    · simp only [traceWalk, hp, ↓reduceIte]
      have hcl' : ClosedTrace A (insert (c, x) S) (insert (A c x) V) := by
        intro p hp'
        rcases Finset.mem_insert.mp hp' with rfl | hS
        · exact ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_of_mem (hcl p hS).1, Finset.mem_insert_of_mem (hcl p hS).2⟩
      exact traceWalk_closedTrace A ws (insert (c, x) S) (insert (A c x) V) (A c x) hcl'
        (Finset.mem_insert_self _ _)

/-- Every step of word `w` from `x` uses a slot already in `S`. -/
private def AllInSlots {n : ℕ} (A : BinaryDFA n) (S : Finset (Bool × Fin n)) :
    List Bool → Fin n → Prop
  | [], _ => True
  | c :: ws, x => (c, x) ∈ S ∧ AllInSlots A S ws (A c x)

private lemma traceWalk_coll_zero_allInSlots {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      ClosedTrace A S V → x ∈ V → (traceWalk A S V w x).2.2.1 = 0 →
      applyWord A w x ∈ V → AllInSlots A S w x
  | [], _, _, _, _, _, _, _ => trivial
  | c :: ws, S, V, x, hcl, hx, hc0, hend => by
    by_cases hp : (c, x) ∈ S
    · simp only [traceWalk, hp, ↓reduceIte] at hc0
      rw [applyWord_cons] at hend
      exact ⟨hp, traceWalk_coll_zero_allInSlots A ws S V (A c x) hcl (hcl (c, x) hp).2 hc0 hend⟩
    · simp only [traceWalk, hp, ↓reduceIte] at hc0
      have hy : A c x ∉ V := by intro hmem; simp [hmem] at hc0
      simp only [hy, ↓reduceIte, zero_add] at hc0
      exfalso
      cases ws with
      | nil => exact hy (by simpa [applyWord_cons, applyWord_nil] using hend)
      | cons c' ws' =>
        have hf' : FreshHead (insert (c, x) S) (insert (A c x) V) (A c x) := by
          refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
          · intro a hmem
            rcases Finset.mem_insert.mp hmem with heq | hS
            · exact hy ((Prod.mk.inj heq).2.symm ▸ hx)
            · exact hy (hcl _ hS).1
          · intro p hp'
            rcases Finset.mem_insert.mp hp' with rfl | hS
            · exact Finset.mem_insert_of_mem hx
            · exact Finset.mem_insert_of_mem (hcl p hS).1
        have hnot := traceWalk_coll_zero_not_mem A (c' :: ws') (insert (c, x) S)
          (insert (A c x) V) (A c x) (List.cons_ne_nil _ _) hf' hc0
        rw [applyWord_cons] at hend
        exact hnot (Finset.mem_insert_of_mem hend)

private lemma allInSlots_restrict {n : ℕ} (A : BinaryDFA n) (S₁ S : Finset (Bool × Fin n))
    (V₁ : Finset (Fin n)) (hcl1 : ClosedTrace A S₁ V₁)
    (hres : ∀ p ∈ S, p.2 ∈ V₁ → p ∈ S₁) :
    ∀ (w : List Bool) (x : Fin n), x ∈ V₁ → AllInSlots A S w x → AllInSlots A S₁ w x
  | [], _, _, _ => trivial
  | c :: ws, x, hx, ⟨hp, hws⟩ =>
    have hp1 : (c, x) ∈ S₁ := hres (c, x) hp hx
    ⟨hp1, allInSlots_restrict A S₁ S V₁ hcl1 hres ws (A c x) (hcl1 (c, x) hp1).2 hws⟩

private lemma traceWalk_coll_zero_mem_V {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      FreshHead S V x → (traceWalk A S V w x).2.2.1 = 0 →
      ∀ q ∈ (traceWalk A S V w x).2.1, q ∈ V ∨ ∃ t ≤ w.length, 1 ≤ t ∧ q = applyWord A (w.take t) x
  | [], _, _, _, _, _, q, hq => Or.inl hq
  | c :: ws, S, V, x, hf, hc0, q, hq => by
    have hnotS : (c, x) ∉ S := hf.2.1 c
    simp only [traceWalk, hnotS, ↓reduceIte] at hc0 hq
    have hy : A c x ∉ V := by intro hmem; simp [hmem] at hc0
    simp only [hy, ↓reduceIte, zero_add] at hc0
    rcases traceWalk_coll_zero_mem_V A ws (insert (c, x) S) (insert (A c x) V) (A c x)
        (freshHead_step hf c hy) hc0 q hq with hmem | ⟨t, ht, ht1, rfl⟩
    · rcases Finset.mem_insert.mp hmem with rfl | hV
      · exact Or.inr ⟨1, by simp, le_rfl, by simp [applyWord_cons, applyWord_nil]⟩
      · exact Or.inl hV
    · exact Or.inr ⟨t + 1, by simp only [List.length_cons]; omega, by omega, by
        simp [List.take_succ_cons, applyWord_cons]⟩

private lemma traceWalk_coll_zero_applyWord_inj {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      FreshHead S V x → (traceWalk A S V w x).2.2.1 = 0 →
      ∀ t₁ t₂, t₁ ≤ w.length → t₂ ≤ w.length →
        applyWord A (w.take t₁) x = applyWord A (w.take t₂) x → t₁ = t₂
  | w, S, V, x, hf, hc0, t₁, t₂, ht1, ht2, heq => by
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · exact (this t₂ t₁ ht2 ht1 heq.symm (by omega)).symm
    by_contra hne
    have hlt : t₁ < t₂ := lt_of_le_of_ne hle hne
    have hsplit : w = w.take t₁ ++ ((w.drop t₁).take (t₂ - t₁) ++ w.drop t₂) := by
      conv_lhs => rw [← List.take_append_drop t₁ w]
      congr 1
      conv_lhs => rw [← List.take_append_drop (t₂ - t₁) (w.drop t₁)]
      rw [List.drop_drop, show t₁ + (t₂ - t₁) = t₂ by omega]
    have hc_full := hc0
    rw [hsplit, traceWalk_append, traceWalk_append] at hc_full
    dsimp only at hc_full
    have hc_pre : (traceWalk A S V (w.take t₁) x).2.2.1 = 0 := by omega
    have hc_mid : (traceWalk A (traceWalk A S V (w.take t₁) x).1 (traceWalk A S V (w.take t₁) x).2.1
        ((w.drop t₁).take (t₂ - t₁)) (traceWalk A S V (w.take t₁) x).2.2.2).2.2.1 = 0 := by omega
    rw [traceWalk_end] at hc_mid
    have hfh_mid := traceWalk_coll_zero_freshHead A (w.take t₁) S V x hf hc_pre
    have hne_nil : (w.drop t₁).take (t₂ - t₁) ≠ [] := by
      intro hnil
      have hlen : ((w.drop t₁).take (t₂ - t₁)).length = 0 := by rw [hnil]; rfl
      simp only [List.length_take, List.length_drop] at hlen
      omega
    have hnotV := traceWalk_coll_zero_not_mem A ((w.drop t₁).take (t₂ - t₁))
      (traceWalk A S V (w.take t₁) x).1 (traceWalk A S V (w.take t₁) x).2.1
      (applyWord A (w.take t₁) x) hne_nil hfh_mid hc_mid
    have happ_eq : applyWord A ((w.drop t₁).take (t₂ - t₁)) (applyWord A (w.take t₁) x) =
        applyWord A (w.take t₂) x := by
      rw [← applyWord_append]
      congr 1
      have htake_eq : w.take t₁ ++ (w.drop t₁).take (t₂ - t₁) = w.take t₂ := by
        refine List.ext_getElem ?_ ?_
        · simp only [List.length_append, List.length_take, List.length_drop]; omega
        · intro i h1 h2
          by_cases hi : i < t₁
          · rw [List.getElem_append_left (by simp [List.length_take]; omega)]
            simp [List.getElem_take]
          · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
            simp only [List.getElem_take, List.getElem_drop, List.length_take, min_eq_left ht1]
            congr 1; omega
      exact htake_eq
    rw [happ_eq, ← heq] at hnotV
    exact hnotV hfh_mid.1

private lemma traceWalk_coll_zero_slot_eq {n : ℕ} (A : BinaryDFA n) (w : List Bool) (x : Fin n)
    (hc0 : (traceWalk A ∅ {x} w x).2.2.1 = 0)
    (t : ℕ) (ht : t ≤ w.length) (c : Bool)
    (hp : (c, applyWord A (w.take t) x) ∈ (traceWalk A ∅ {x} w x).1) :
    ∃ hlt : t < w.length, c = w[t] := by
  have hfh0 : FreshHead (∅ : Finset (Bool × Fin n)) {x} x :=
    ⟨Finset.mem_singleton_self x, by simp, by simp⟩
  by_cases hlt : t < w.length
  · refine ⟨hlt, ?_⟩
    by_contra hne
    have hsplit : w = w.take t ++ w[t] :: w.drop (t + 1) := by
      conv_lhs => rw [← List.take_append_drop t w]
      congr 1
      exact (List.cons_getElem_drop_succ (h := hlt)).symm
    have hc0' := hc0
    have hp' : (c, applyWord A (w.take t) x) ∈
        (traceWalk A ∅ {x} (w.take t ++ w[t] :: w.drop (t + 1)) x).1 := by
      rwa [← hsplit]
    rw [hsplit, traceWalk_append] at hc0'
    rw [traceWalk_append] at hp'
    dsimp only at hc0' hp'
    have hc_pre : (traceWalk A ∅ {x} (w.take t) x).2.2.1 = 0 := by omega
    have hc_suf : (traceWalk A (traceWalk A ∅ {x} (w.take t) x).1
        (traceWalk A ∅ {x} (w.take t) x).2.1 (w[t] :: w.drop (t + 1))
        (traceWalk A ∅ {x} (w.take t) x).2.2.2).2.2.1 = 0 := by omega
    rw [traceWalk_end] at hc_suf hp'
    have hfh_t := traceWalk_coll_zero_freshHead A (w.take t) ∅ {x} x hfh0 hc_pre
    have hnotS : (w[t], applyWord A (w.take t) x) ∉ (traceWalk A ∅ {x} (w.take t) x).1 :=
      hfh_t.2.1 w[t]
    simp only [traceWalk, hnotS, ↓reduceIte] at hc_suf hp'
    have hy : A w[t] (applyWord A (w.take t) x) ∉ (traceWalk A ∅ {x} (w.take t) x).2.1 := by
      intro hmem; simp [hmem] at hc_suf
    simp only [hy, ↓reduceIte, zero_add] at hc_suf
    rcases traceWalk_coll_zero_new_slots_not_mem A (w.drop (t + 1))
        (insert (w[t], applyWord A (w.take t) x) (traceWalk A ∅ {x} (w.take t) x).1)
        (insert (A w[t] (applyWord A (w.take t) x)) (traceWalk A ∅ {x} (w.take t) x).2.1)
        (A w[t] (applyWord A (w.take t) x)) (freshHead_step hfh_t w[t] hy) hc_suf
        (c, applyWord A (w.take t) x) hp' with hS' | hpy | hnotV'
    · rcases Finset.mem_insert.mp hS' with heq | hS
      · exact hne (Prod.mk.inj heq).1
      · exact hfh_t.2.1 c hS
    · exact hy (hpy.symm ▸ hfh_t.1)
    · exact hnotV' (Finset.mem_insert_of_mem hfh_t.1)
  · have hteq : t = w.length := by omega
    subst hteq
    rw [List.take_length] at hp
    have hfh_end := traceWalk_coll_zero_freshHead A w ∅ {x} x hfh0 hc0
    exact absurd hp (hfh_end.2.1 c)

private lemma traceWalk_coll_zero_allInSlots_path {n : ℕ} (A : BinaryDFA n) (w₁ : List Bool) (x : Fin n)
    (hc0 : (traceWalk A ∅ {x} w₁ x).2.2.1 = 0) :
    ∀ (w₂ : List Bool) (t : ℕ), t ≤ w₁.length →
      AllInSlots A (traceWalk A ∅ {x} w₁ x).1 w₂ (applyWord A (w₁.take t) x) →
      t + w₂.length ≤ w₁.length ∧
      w₂ = (w₁.drop t).take w₂.length ∧
      applyWord A w₂ (applyWord A (w₁.take t) x) = applyWord A (w₁.take (t + w₂.length)) x
  | [], t, ht, _ => ⟨by omega, by simp, by simp⟩
  | c :: ws, t, ht, ⟨hp, hws⟩ => by
    rcases traceWalk_coll_zero_slot_eq A w₁ x hc0 t ht c hp with ⟨hlt, rfl⟩
    have hstep : A w₁[t] (applyWord A (w₁.take t) x) = applyWord A (w₁.take (t + 1)) x := by
      rw [List.take_succ_eq_append_getElem hlt, applyWord_append, applyWord_cons, applyWord_nil]
    rw [hstep] at hws
    rcases traceWalk_coll_zero_allInSlots_path A w₁ x hc0 ws (t + 1) (by omega) hws with
      ⟨hle, hweq, hend⟩
    refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
    · rw [List.length_cons, ← List.cons_getElem_drop_succ (h := hlt), List.take_succ_cons]
      exact congrArg (w₁[t] :: ·) hweq
    · rw [applyWord_cons, hstep, hend, List.length_cons, show t + 1 + ws.length = t + (ws.length + 1) by omega]

private lemma traceWalk_coll_zero_outside_stays_outside {n : ℕ} (A : BinaryDFA n)
    (V₁ : Finset (Fin n)) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (y : Fin n),
      ClosedTrace A S V → V₁ ⊆ V → (∀ p ∈ S, p.2 ∉ V₁ → A p.1 p.2 ∉ V₁) →
      y ∈ V → y ∉ V₁ → (traceWalk A S V w y).2.2.1 = 0 →
      applyWord A w y ∉ V₁
  | [], _, _, _, _, _, _, _, hy_out, _ => by simpa [applyWord_nil] using hy_out
  | c :: ws, S, V, y, hcl, hsub, hout, hyV, hy_out, hc0 => by
    by_cases hp : (c, y) ∈ S
    · simp only [traceWalk, hp, ↓reduceIte] at hc0
      rw [applyWord_cons]
      exact traceWalk_coll_zero_outside_stays_outside A V₁ ws S V (A c y) hcl hsub hout
        (hcl (c, y) hp).2 (hout (c, y) hp hy_out) hc0
    · simp only [traceWalk, hp, ↓reduceIte] at hc0
      have hAy_notV : A c y ∉ V := by intro hmem; simp [hmem] at hc0
      simp only [hAy_notV, ↓reduceIte, zero_add] at hc0
      have hAy_notV1 : A c y ∉ V₁ := fun hmem => hAy_notV (hsub hmem)
      have hcl' : ClosedTrace A (insert (c, y) S) (insert (A c y) V) := by
        intro p hp'
        rcases Finset.mem_insert.mp hp' with rfl | hS
        · exact ⟨Finset.mem_insert_of_mem hyV, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_of_mem (hcl p hS).1, Finset.mem_insert_of_mem (hcl p hS).2⟩
      have hout' : ∀ p ∈ insert (c, y) S, p.2 ∉ V₁ → A p.1 p.2 ∉ V₁ := by
        intro p hp' hp_out
        rcases Finset.mem_insert.mp hp' with rfl | hS
        · exact hAy_notV1
        · exact hout p hS hp_out
      rw [applyWord_cons]
      exact traceWalk_coll_zero_outside_stays_outside A V₁ ws (insert (c, y) S) (insert (A c y) V)
        (A c y) hcl' (Finset.Subset.trans hsub (Finset.subset_insert _ _)) hout'
        (Finset.mem_insert_self _ _) hAy_notV1 hc0

private lemma traceWalk_coll_one_hits_V1 {n : ℕ} (A : BinaryDFA n)
    (S₁ : Finset (Bool × Fin n)) (V₁ : Finset (Fin n)) (hcl1 : ClosedTrace A S₁ V₁) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (y : Fin n),
      ClosedTrace A S V → V₁ ⊆ V →
      (∀ p ∈ S, p.2 ∈ V₁ → p ∈ S₁) →
      (∀ p ∈ S, p.2 ∉ V₁ → A p.1 p.2 ∉ V₁) →
      FreshHead S V y → y ∉ V₁ →
      (traceWalk A S V w y).2.2.1 = 1 → applyWord A w y ∈ V₁ →
      ∃ j, 1 ≤ j ∧ j ≤ w.length ∧
        (traceWalk A S V (w.take (j - 1)) y).2.2.1 = 0 ∧
        applyWord A (w.take j) y ∈ V₁ ∧
        AllInSlots A S₁ (w.drop j) (applyWord A (w.take j) y)
  | [], _, _, _, _, _, _, _, _, _, hc1, _ => by simp [traceWalk] at hc1
  | c :: ws, S, V, y, hcl, hsub, hres, hout, hf, hy_out, hc1, hend => by
    have hnotS : (c, y) ∉ S := hf.2.1 c
    simp only [traceWalk, hnotS, ↓reduceIte] at hc1
    rw [applyWord_cons] at hend
    by_cases hAy : A c y ∈ V
    · simp only [hAy, ↓reduceIte] at hc1
      have hc_rem : (traceWalk A (insert (c, y) S) (insert (A c y) V) ws (A c y)).2.2.1 = 0 := by omega
      have hcl' : ClosedTrace A (insert (c, y) S) (insert (A c y) V) := by
        intro p hp'
        rcases Finset.mem_insert.mp hp' with rfl | hS
        · exact ⟨Finset.mem_insert_of_mem hf.1, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_of_mem (hcl p hS).1, Finset.mem_insert_of_mem (hcl p hS).2⟩
      have hsub' : V₁ ⊆ insert (A c y) V := Finset.Subset.trans hsub (Finset.subset_insert _ _)
      have hAy_V1 : A c y ∈ V₁ := by
        by_contra hAy_out
        have hout' : ∀ p ∈ insert (c, y) S, p.2 ∉ V₁ → A p.1 p.2 ∉ V₁ := by
          intro p hp' hp_out
          rcases Finset.mem_insert.mp hp' with rfl | hS
          · exact hAy_out
          · exact hout p hS hp_out
        exact traceWalk_coll_zero_outside_stays_outside A V₁ ws (insert (c, y) S)
          (insert (A c y) V) (A c y) hcl' hsub' hout' (Finset.mem_insert_self _ _) hAy_out hc_rem hend
      have hall' := traceWalk_coll_zero_allInSlots A ws (insert (c, y) S) (insert (A c y) V)
        (A c y) hcl' (Finset.mem_insert_self _ _) hc_rem (hsub' hend)
      refine ⟨1, le_rfl, by simp, by simp [traceWalk], by simpa [applyWord_cons, applyWord_nil] using hAy_V1, ?_⟩
      simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        applyWord_cons, applyWord_nil]
      refine allInSlots_restrict A S₁ (insert (c, y) S) V₁ hcl1 ?_ ws (A c y) hAy_V1 hall'
      intro p hp' hpV1
      rcases Finset.mem_insert.mp hp' with rfl | hS
      · exact absurd hpV1 hy_out
      · exact hres p hS hpV1
    · simp only [hAy, ↓reduceIte, zero_add] at hc1
      have hAy_out : A c y ∉ V₁ := fun hmem => hAy (hsub hmem)
      have hcl' : ClosedTrace A (insert (c, y) S) (insert (A c y) V) := by
        intro p hp'
        rcases Finset.mem_insert.mp hp' with rfl | hS
        · exact ⟨Finset.mem_insert_of_mem hf.1, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_of_mem (hcl p hS).1, Finset.mem_insert_of_mem (hcl p hS).2⟩
      have hres' : ∀ p ∈ insert (c, y) S, p.2 ∈ V₁ → p ∈ S₁ := by
        intro p hp' hpV1
        rcases Finset.mem_insert.mp hp' with rfl | hS
        · exact absurd hpV1 hy_out
        · exact hres p hS hpV1
      have hout' : ∀ p ∈ insert (c, y) S, p.2 ∉ V₁ → A p.1 p.2 ∉ V₁ := by
        intro p hp' hp_out
        rcases Finset.mem_insert.mp hp' with rfl | hS
        · exact hAy_out
        · exact hout p hS hp_out
      rcases traceWalk_coll_one_hits_V1 A S₁ V₁ hcl1 ws (insert (c, y) S) (insert (A c y) V) (A c y)
          hcl' (Finset.Subset.trans hsub (Finset.subset_insert _ _)) hres' hout'
          (freshHead_step hf c hAy) hAy_out hc1 hend with ⟨j', hj1, hj2, hc_pre, hhit, hall⟩
      refine ⟨j' + 1, by omega, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · have htake : (c :: ws).take (j' + 1 - 1) = c :: ws.take (j' - 1) := by
          cases j' with
          | zero => omega
          | succ k => simp [List.take_succ_cons]
        rw [htake]
        simp only [traceWalk, hnotS, ↓reduceIte, hAy, zero_add]
        exact hc_pre
      · simpa [List.take_succ_cons, applyWord_cons] using hhit
      · simpa [List.drop_succ_cons, List.take_succ_cons, applyWord_cons] using hall

private lemma blueVerts_append {n : ℕ} (A : BinaryDFA n) :
    ∀ (u v : List Bool) (x : Fin n),
      blueVerts A (u ++ v) x = blueVerts A u x ∪ blueVerts A v (applyWord A u x)
  | [], v, x => by simp [blueVerts, applyWord_nil]
  | c :: us, v, x => by
    cases c
    · simp [blueVerts, applyWord_cons, blueVerts_append A us v (A false x)]
    · simp [blueVerts, applyWord_cons, blueVerts_append A us v (A true x), Finset.insert_union]

private lemma blueVerts_fresh_props_prefix {n : ℕ} (A : BinaryDFA n) :
    ∀ (u : List Bool) (c : Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      FreshHead S V x → (traceWalk A S V u x).2.2.1 = 0 →
      (∀ q ∈ blueVerts A (u ++ [c]) x, q = x ∨ q ∉ V) ∧
      (blueVerts A (u ++ [c]) x).card = (u ++ [c]).count true
  | [], c, _, _, x, _, _ => by
    cases c <;> simp [blueVerts]
  | a :: us, c, S, V, x, hf, hc0 => by
    have hnotS : (a, x) ∉ S := hf.2.1 a
    simp only [traceWalk, hnotS, ↓reduceIte] at hc0
    have hy : A a x ∉ V := by intro hmem; simp [hmem] at hc0
    simp only [hy, ↓reduceIte, zero_add] at hc0
    have hrec := blueVerts_fresh_props_prefix A us c (insert (a, x) S) (insert (A a x) V) (A a x)
      (freshHead_step hf a hy) hc0
    have htail_disj : ∀ q ∈ blueVerts A (us ++ [c]) (A a x), q ∉ V := by
      intro q hq
      rcases hrec.1 q hq with rfl | hnot
      · exact hy
      · exact fun hV => hnot (Finset.mem_insert_of_mem hV)
    have hx_not_tail : x ∉ blueVerts A (us ++ [c]) (A a x) := fun hmem => htail_disj x hmem hf.1
    cases a
    · refine ⟨fun q hq => Or.inr (htail_disj q (by simpa [blueVerts] using hq)), ?_⟩
      simpa [blueVerts, List.count_cons] using hrec.2
    · refine ⟨?_, ?_⟩
      · intro q hq
        simp only [List.cons_append, blueVerts, ↓reduceIte, Finset.mem_insert] at hq
        rcases hq with rfl | hq'
        · exact Or.inl rfl
        · exact Or.inr (htail_disj q hq')
      · simp only [List.cons_append, blueVerts, ↓reduceIte,
          Finset.card_insert_of_notMem hx_not_tail, List.count_cons, beq_self_eq_true, hrec.2]

private lemma sum_wordWeight_sq_theta (θ : ℝ) :
    ∀ (d : ℕ), ∑ w : Fin d → Bool, wordWeight w ^ 2 * θ ^ ((List.ofFn w).count true) =
      ((1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * θ) ^ d
  | 0 => by simp [wordWeight]
  | d + 1 => by
    let e : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨c, w⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm : ∀ (c : Bool) (w : Fin d → Bool),
        wordWeight (Fin.cons c w) ^ 2 * θ ^ ((List.ofFn (Fin.cons c w)).count true) =
          (if c then alphaTilt ^ 2 * θ else (1 - alphaTilt) ^ 2) *
            (wordWeight w ^ 2 * θ ^ ((List.ofFn w).count true)) := by
      intro c w
      have hw : wordWeight (Fin.cons c w) = (if c then alphaTilt else 1 - alphaTilt) * wordWeight w := by
        unfold wordWeight; rw [Fin.prod_univ_succ]; simp
      have hl : List.ofFn (Fin.cons c w) = c :: List.ofFn w := by rw [List.ofFn_succ]; simp
      rw [hw, hl, List.count_cons]
      cases c <;> simp [pow_succ] <;> ring
    simp_rw [e, Equiv.coe_fn_symm_mk, hterm, ← Finset.mul_sum, sum_wordWeight_sq_theta θ d,
      Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [pow_succ']; ring

private lemma sum_wordWeight_suffix_match (θ : ℝ) :
    ∀ (d j : ℕ), j ≤ d →
      ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
        (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
          wordWeight w₁ * wordWeight w₂ *
            θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
        else 0) =
      ((1 - alphaTilt + alphaTilt * θ) ^ 2) ^ j *
        ((1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * θ) ^ (d - j)
  | 0, 0, _ => by simp [wordWeight]
  | 0, j + 1, hj => by omega
  | d + 1, 0, _ => by
    simp only [List.drop_zero, List.take_zero, List.count_nil, add_zero, pow_zero, one_mul, Nat.sub_zero]
    have hcongr : ∀ w₁ : Fin (d + 1) → Bool,
        ∑ w₂ : Fin (d + 1) → Bool,
          (if List.ofFn w₁ = List.ofFn w₂ then
            wordWeight w₁ * wordWeight w₂ * θ ^ (List.ofFn w₁).count true else 0) =
        wordWeight w₁ ^ 2 * θ ^ (List.ofFn w₁).count true := by
      intro w₁
      have hiff : ∀ w₂ : Fin (d + 1) → Bool, (List.ofFn w₁ = List.ofFn w₂) ↔ w₁ = w₂ := by
        intro w₂
        constructor
        · intro h; exact List.ofFn_injective h
        · intro h; rw [h]
      simp only [hiff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    simp_rw [hcongr]
    exact sum_wordWeight_sq_theta θ (d + 1)
  | d + 1, j + 1, hj => by
    let e : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨c, w⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ (c₁ : Bool) (w₁' : Fin d → Bool),
        ∑ w₂ : Fin (d + 1) → Bool,
          (if (List.ofFn (Fin.cons c₁ w₁')).drop (j + 1) = (List.ofFn w₂).drop (j + 1) then
            wordWeight (Fin.cons c₁ w₁') * wordWeight w₂ *
              θ ^ ((List.ofFn (Fin.cons c₁ w₁')).count true + ((List.ofFn w₂).take (j + 1)).count true)
          else 0) =
        ∑ c₂ : Bool, ∑ w₂' : Fin d → Bool,
          (if (List.ofFn w₁').drop j = (List.ofFn w₂').drop j then
            ((if c₁ then alphaTilt * θ else 1 - alphaTilt) *
             (if c₂ then alphaTilt * θ else 1 - alphaTilt)) *
            (wordWeight w₁' * wordWeight w₂' *
              θ ^ ((List.ofFn w₁').count true + ((List.ofFn w₂').take j).count true))
          else 0) := by
      intro c₁ w₁'
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun w₂' _ => ?_
      dsimp only [e, Equiv.coe_fn_symm_mk]
      have hw1 : wordWeight (Fin.cons c₁ w₁') = (if c₁ then alphaTilt else 1 - alphaTilt) * wordWeight w₁' := by
        unfold wordWeight; rw [Fin.prod_univ_succ]; simp
      have hw2 : wordWeight (Fin.cons c₂ w₂') = (if c₂ then alphaTilt else 1 - alphaTilt) * wordWeight w₂' := by
        unfold wordWeight; rw [Fin.prod_univ_succ]; simp
      have hl1 : List.ofFn (Fin.cons c₁ w₁') = c₁ :: List.ofFn w₁' := by rw [List.ofFn_succ]; simp
      have hl2 : List.ofFn (Fin.cons c₂ w₂') = c₂ :: List.ofFn w₂' := by rw [List.ofFn_succ]; simp
      simp only [hl1, hl2, List.drop_succ_cons, List.take_succ_cons, List.count_cons, hw1, hw2]
      by_cases hdrop : (List.ofFn w₁').drop j = (List.ofFn w₂').drop j
      · simp only [hdrop, ↓reduceIte]
        cases c₁ <;> cases c₂ <;> simp [pow_add, pow_one] <;> ring
      · simp only [hdrop, ↓reduceIte]
    simp_rw [e, Equiv.coe_fn_symm_mk, hinner]
    have hfactor : ∀ c₁ : Bool,
        ∑ w₁' : Fin d → Bool, ∑ c₂ : Bool, ∑ w₂' : Fin d → Bool,
          (if (List.ofFn w₁').drop j = (List.ofFn w₂').drop j then
            ((if c₁ then alphaTilt * θ else 1 - alphaTilt) *
             (if c₂ then alphaTilt * θ else 1 - alphaTilt)) *
            (wordWeight w₁' * wordWeight w₂' *
              θ ^ ((List.ofFn w₁').count true + ((List.ofFn w₂').take j).count true))
          else 0) =
        (if c₁ then alphaTilt * θ else 1 - alphaTilt) * (1 - alphaTilt + alphaTilt * θ) *
          (((1 - alphaTilt + alphaTilt * θ) ^ 2) ^ j *
            ((1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * θ) ^ (d - j)) := by
      intro c₁
      rw [Finset.sum_comm]
      have hstep : ∀ c₂ : Bool,
          ∑ w₁' : Fin d → Bool, ∑ w₂' : Fin d → Bool,
            (if (List.ofFn w₁').drop j = (List.ofFn w₂').drop j then
              ((if c₁ then alphaTilt * θ else 1 - alphaTilt) *
               (if c₂ then alphaTilt * θ else 1 - alphaTilt)) *
              (wordWeight w₁' * wordWeight w₂' *
                θ ^ ((List.ofFn w₁').count true + ((List.ofFn w₂').take j).count true))
            else 0) =
          ((if c₁ then alphaTilt * θ else 1 - alphaTilt) *
           (if c₂ then alphaTilt * θ else 1 - alphaTilt)) *
            (((1 - alphaTilt + alphaTilt * θ) ^ 2) ^ j *
              ((1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * θ) ^ (d - j)) := by
        intro c₂
        rw [← sum_wordWeight_suffix_match θ d j (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₁' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂' _ => by split_ifs <;> ring
      simp_rw [hstep, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hfactor, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, Nat.add_sub_add_right]
    rw [pow_succ']
    ring

private lemma traceWalk_end_mem_V {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      ClosedTrace A S V → x ∈ V → applyWord A w x ∈ (traceWalk A S V w x).2.1
  | [], _, _, _, _, hx => by simpa [traceWalk, applyWord_nil] using hx
  | c :: ws, S, V, x, hcl, hx => by
    by_cases hp : (c, x) ∈ S
    · simp only [traceWalk, hp, ↓reduceIte, applyWord_cons]
      exact traceWalk_end_mem_V A ws S V (A c x) hcl (hcl (c, x) hp).2
    · simp only [traceWalk, hp, ↓reduceIte, applyWord_cons]
      have hcl' : ClosedTrace A (insert (c, x) S) (insert (A c x) V) := by
        intro p hp'
        rcases Finset.mem_insert.mp hp' with rfl | hS
        · exact ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_of_mem (hcl p hS).1, Finset.mem_insert_of_mem (hcl p hS).2⟩
      exact traceWalk_end_mem_V A ws (insert (c, x) S) (insert (A c x) V) (A c x) hcl'
        (Finset.mem_insert_self _ _)

/-- Pointwise deterministic decomposition for two-walk `L²` collision at `(x₁, x₂, w₁, w₂)`. -/
private lemma nuDist_l2_pointwise_bound {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {d : ℕ} (x₁ x₂ : Fin n) (w₁ w₂ : Fin d → Bool) (A : BinaryDFA n) :
    open Classical in
    let r1 := traceWalk A ∅ {x₁} (List.ofFn w₁) x₁
    let r2 := traceWalk A r1.1 (insert x₂ r1.2.1) (List.ofFn w₂) x₂
    (if applyWord A (List.ofFn w₁) x₁ = applyWord A (List.ofFn w₂) x₂ then
      θ ^ (blueVerts A (List.ofFn w₁) x₁ ∪ blueVerts A (List.ofFn w₂) x₂).card else 0) ≤
    (if x₂ = x₁ ∧ w₁ = w₂ then θ ^ (List.ofFn w₁).count true else 0) +
    (∑ j ∈ Finset.Icc 1 d,
      if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j ∧
          r1.2.2.1 = 0 ∧ x₂ ∉ r1.2.1 ∧
          (traceWalk A r1.1 (insert x₂ r1.2.1) ((List.ofFn w₂).take (j - 1)) x₂).2.2.1 = 0 ∧
          applyWord A ((List.ofFn w₂).take j) x₂ = applyWord A ((List.ofFn w₁).take j) x₁ then
        θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
      else 0) +
    (if x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1 then (1 : ℝ) else 0) +
    (if x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1 then (1 : ℝ) else 0) +
    (if 2 ≤ r1.2.2.1 then (1 : ℝ) else 0) +
    (if 1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1 then (1 : ℝ) else 0) +
    (if 2 ≤ r2.2.2.1 then (1 : ℝ) else 0) := by
  classical
  dsimp only
  set r1 := traceWalk A ∅ {x₁} (List.ofFn w₁) x₁
  set r2 := traceWalk A r1.1 (insert x₂ r1.2.1) (List.ofFn w₂) x₂
  have hnn_sum : 0 ≤ ∑ j ∈ Finset.Icc 1 d,
      (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j ∧
          r1.2.2.1 = 0 ∧ x₂ ∉ r1.2.1 ∧
          (traceWalk A r1.1 (insert x₂ r1.2.1) ((List.ofFn w₂).take (j - 1)) x₂).2.2.1 = 0 ∧
          applyWord A ((List.ofFn w₂).take j) x₂ = applyWord A ((List.ofFn w₁).take j) x₁ then
        θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hnn0 : 0 ≤ (if x₂ = x₁ ∧ w₁ = w₂ then θ ^ (List.ofFn w₁).count true else 0) := by
    split_ifs <;> positivity
  have hnn_err : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then (1 : ℝ) else 0) := fun P _ => by
    split_ifs <;> norm_num
  have hite1 : ∀ (P : Prop) [Decidable P], P → (if P then (1 : ℝ) else 0) = 1 := fun P _ h =>
    ite_eq_left_iff.mpr fun hn => absurd h hn
  by_cases hend : applyWord A (List.ofFn w₁) x₁ = applyWord A (List.ofFn w₂) x₂
  · rw [ite_eq_left_iff.mpr fun hn => absurd hend hn]
    have hle1 : θ ^ (blueVerts A (List.ofFn w₁) x₁ ∪ blueVerts A (List.ofFn w₂) x₂).card ≤ 1 :=
      pow_le_one₀ hθ0 hθ1
    by_cases hD1 : 2 ≤ r1.2.2.1
    · have h1 := hite1 (2 ≤ r1.2.2.1) hD1
      linarith only [hle1, h1, hnn0, hnn_sum, hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1),
        hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1), hnn_err (1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1),
        hnn_err (2 ≤ r2.2.2.1)]
    by_cases hD2 : 2 ≤ r2.2.2.1
    · have h1 := hite1 (2 ≤ r2.2.2.1) hD2
      linarith only [hle1, h1, hnn0, hnn_sum, hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1),
        hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1), hnn_err (2 ≤ r1.2.2.1),
        hnn_err (1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1)]
    by_cases hD12 : 1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1
    · have h1 := hite1 (1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1) hD12
      linarith only [hle1, h1, hnn0, hnn_sum, hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1),
        hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1), hnn_err (2 ≤ r1.2.2.1),
        hnn_err (2 ≤ r2.2.2.1)]
    by_cases hC1 : x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1
    · have h1 := hite1 (x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1) hC1
      linarith only [hle1, h1, hnn0, hnn_sum, hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1),
        hnn_err (2 ≤ r1.2.2.1), hnn_err (1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1),
        hnn_err (2 ≤ r2.2.2.1)]
    by_cases hC2 : x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1
    · have h1 := hite1 (x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1) hC2
      linarith only [hle1, h1, hnn0, hnn_sum, hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1),
        hnn_err (2 ≤ r1.2.2.1), hnn_err (1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1),
        hnn_err (2 ≤ r2.2.2.1)]
    have hfh0 : FreshHead (∅ : Finset (Bool × Fin n)) {x₁} x₁ :=
      ⟨Finset.mem_singleton_self x₁, by simp, by simp⟩
    have hcl1 : ClosedTrace A r1.1 r1.2.1 :=
      traceWalk_closedTrace A (List.ofFn w₁) ∅ {x₁} x₁ (by intro p hp; simp at hp)
        (Finset.mem_singleton_self x₁)
    have hu_mem : applyWord A (List.ofFn w₁) x₁ ∈ r1.2.1 :=
      traceWalk_end_mem_V A (List.ofFn w₁) ∅ {x₁} x₁ (by intro p hp; simp at hp)
        (Finset.mem_singleton_self x₁)
    by_cases hx2_in : x₂ ∈ r1.2.1
    · have hc1 : r1.2.2.1 = 0 := by by_contra h; exact hC1 ⟨hx2_in, by omega⟩
      have hc2 : r2.2.2.1 = 0 := by by_contra h; exact hC2 ⟨hx2_in, by omega⟩
      have hVeq : insert x₂ r1.2.1 = r1.2.1 := Finset.insert_eq_of_mem hx2_in
      have hc2' : (traceWalk A r1.1 r1.2.1 (List.ofFn w₂) x₂).2.2.1 = 0 := by
        simpa [r2, hVeq] using hc2
      have hall := traceWalk_coll_zero_allInSlots A (List.ofFn w₂) r1.1 r1.2.1 x₂
        hcl1 hx2_in hc2' (hend ▸ hu_mem)
      have ht_ex : ∃ t ≤ (List.ofFn w₁).length, x₂ = applyWord A ((List.ofFn w₁).take t) x₁ := by
        rcases traceWalk_coll_zero_mem_V A (List.ofFn w₁) ∅ {x₁} x₁ hfh0 hc1 x₂ hx2_in with hmem | ⟨t, ht, _, heq⟩
        · simp only [Finset.mem_singleton] at hmem
          exact ⟨0, Nat.zero_le _, by simpa using hmem⟩
        · exact ⟨t, ht, heq⟩
      rcases ht_ex with ⟨t, ht, hx2_eq⟩
      have hall' : AllInSlots A r1.1 (List.ofFn w₂) (applyWord A ((List.ofFn w₁).take t) x₁) :=
        hx2_eq ▸ hall
      rcases traceWalk_coll_zero_allInSlots_path A (List.ofFn w₁) x₁ hc1 (List.ofFn w₂) t ht hall' with
        ⟨hle, hweq, _⟩
      have hlen1 : (List.ofFn w₁).length = d := List.length_ofFn
      have hlen2 : (List.ofFn w₂).length = d := List.length_ofFn
      have ht0 : t = 0 := by omega
      have hx2_x1 : x₂ = x₁ := by rw [hx2_eq, ht0, List.take_zero, applyWord_nil]
      have hw_eq : w₁ = w₂ := by
        apply List.ofFn_injective
        rw [hweq, ht0, List.drop_zero, hlen2]
        exact (List.take_of_length_le (le_of_eq hlen1)).symm
      have hbv1 := blueVerts_fresh_props A (List.ofFn w₁) ∅ {x₁} x₁ hfh0 hc1
      have hcard : (blueVerts A (List.ofFn w₁) x₁ ∪ blueVerts A (List.ofFn w₂) x₂).card =
          (List.ofFn w₁).count true := by
        subst hw_eq
        rw [hx2_x1, Finset.union_idempotent, hbv1.2.2]
      rw [hcard]
      have h0_eq : (if x₂ = x₁ ∧ w₁ = w₂ then θ ^ (List.ofFn w₁).count true else 0) =
          θ ^ (List.ofFn w₁).count true :=
        ite_eq_left_iff.mpr fun hn => absurd ⟨hx2_x1, hw_eq⟩ hn
      linarith only [h0_eq, hnn_sum, hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1),
        hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1), hnn_err (2 ≤ r1.2.2.1),
        hnn_err (1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1), hnn_err (2 ≤ r2.2.2.1)]
    · have hfh2 : FreshHead r1.1 (insert x₂ r1.2.1) x₂ := by
        refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro c hmem; exact hx2_in (hcl1 _ hmem).1
        · intro p hp; exact Finset.mem_insert_of_mem (hcl1 p hp).1
      have hcl2 : ClosedTrace A r1.1 (insert x₂ r1.2.1) := by
        intro p hp
        exact ⟨Finset.mem_insert_of_mem (hcl1 p hp).1, Finset.mem_insert_of_mem (hcl1 p hp).2⟩
      by_cases hc2_0 : r2.2.2.1 = 0
      · exfalso
        have hout : ∀ p ∈ r1.1, p.2 ∉ r1.2.1 → A p.1 p.2 ∉ r1.2.1 :=
          fun p hp hnot => absurd (hcl1 p hp).1 hnot
        have hnot := traceWalk_coll_zero_outside_stays_outside A r1.2.1
          (List.ofFn w₂) r1.1 (insert x₂ r1.2.1) x₂ hcl2
          (Finset.subset_insert _ _) hout (Finset.mem_insert_self _ _) hx2_in hc2_0
        exact hnot (hend ▸ hu_mem)
      · have hc2_1 : r2.2.2.1 = 1 := by omega
        have hc1 : r1.2.2.1 = 0 := by by_contra h; exact hD12 ⟨by omega, by omega⟩
        rcases traceWalk_coll_one_hits_V1 A r1.1 r1.2.1 hcl1 (List.ofFn w₂)
            r1.1 (insert x₂ r1.2.1) x₂ hcl2 (Finset.subset_insert _ _)
            (fun p hp _ => hp) (fun p hp hnot => absurd (hcl1 p hp).1 hnot)
            hfh2 hx2_in hc2_1 (hend ▸ hu_mem) with ⟨j, hj1, hj2, hc_pre, hhitV1, hall⟩
        have hlen1 : (List.ofFn w₁).length = d := List.length_ofFn
        have hlen2 : (List.ofFn w₂).length = d := List.length_ofFn
        have hjd : j ≤ d := by omega
        have ht_ex : ∃ t ≤ (List.ofFn w₁).length,
            applyWord A ((List.ofFn w₂).take j) x₂ = applyWord A ((List.ofFn w₁).take t) x₁ := by
          rcases traceWalk_coll_zero_mem_V A (List.ofFn w₁) ∅ {x₁} x₁ hfh0 hc1
              (applyWord A ((List.ofFn w₂).take j) x₂) hhitV1 with hmem | ⟨t, ht, _, heq⟩
          · simp only [Finset.mem_singleton] at hmem
            exact ⟨0, Nat.zero_le _, by simpa using hmem⟩
          · exact ⟨t, ht, heq⟩
        rcases ht_ex with ⟨t, ht, hhit_eq⟩
        rw [hhit_eq] at hall
        rcases traceWalk_coll_zero_allInSlots_path A (List.ofFn w₁) x₁ hc1
            ((List.ofFn w₂).drop j) t ht hall with ⟨hle, hweq, hend2⟩
        have hend_eq : applyWord A ((List.ofFn w₁).take (t + ((List.ofFn w₂).drop j).length)) x₁ =
            applyWord A ((List.ofFn w₁).take (List.ofFn w₁).length) x₁ := by
          rw [← hend2, ← hhit_eq, ← applyWord_append, List.take_append_drop, ← hend, List.take_length]
        have htj : t = j := by
          have hlen_drop : ((List.ofFn w₂).drop j).length = d - j := by simp [hlen2]
          have heq_idx := traceWalk_coll_zero_applyWord_inj A (List.ofFn w₁) ∅ {x₁} x₁ hfh0 hc1
            (t + ((List.ofFn w₂).drop j).length) (List.ofFn w₁).length hle le_rfl hend_eq
          omega
        subst htj
        have hdrop_eq : (List.ofFn w₁).drop t = (List.ofFn w₂).drop t := by
          have hlen_drop1 : ((List.ofFn w₁).drop t).length = d - t := by simp [hlen1]
          have hlen_drop2 : ((List.ofFn w₂).drop t).length = d - t := by simp [hlen2]
          rw [hweq, hlen_drop2, ← hlen_drop1, List.take_length]
        have hbv1 := blueVerts_fresh_props A (List.ofFn w₁) ∅ {x₁} x₁ hfh0 hc1
        have hbv2_eq : blueVerts A (List.ofFn w₁) x₁ ∪ blueVerts A (List.ofFn w₂) x₂ =
            blueVerts A (List.ofFn w₁) x₁ ∪ blueVerts A ((List.ofFn w₂).take t) x₂ := by
          conv_lhs => rw [← List.take_append_drop t (List.ofFn w₂), blueVerts_append, hhit_eq, ← hdrop_eq]
          have hsub_drop : blueVerts A ((List.ofFn w₁).drop t) (applyWord A ((List.ofFn w₁).take t) x₁) ⊆
              blueVerts A (List.ofFn w₁) x₁ := by
            conv_rhs => rw [← List.take_append_drop t (List.ofFn w₁), blueVerts_append]
            exact Finset.subset_union_right
          rw [← Finset.union_assoc, Finset.union_comm (blueVerts A (List.ofFn w₁) x₁),
            Finset.union_assoc, Finset.union_eq_left.mpr hsub_drop, Finset.union_comm]
        have htake_split : (List.ofFn w₂).take t =
            (List.ofFn w₂).take (t - 1) ++ [(List.ofFn w₂)[t - 1]'(by omega)] := by
          have h1 : t = (t - 1) + 1 := by omega
          conv_lhs => rw [h1]
          exact List.take_succ_eq_append_getElem (by omega)
        have hbv2_props := blueVerts_fresh_props_prefix A ((List.ofFn w₂).take (t - 1))
          ((List.ofFn w₂)[t - 1]'(by omega)) r1.1 (insert x₂ r1.2.1) x₂ hfh2 hc_pre
        rw [← htake_split] at hbv2_props
        have hdisj : Disjoint (blueVerts A (List.ofFn w₁) x₁) (blueVerts A ((List.ofFn w₂).take t) x₂) := by
          refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
          have hqV1 : q ∈ r1.2.1 := hbv1.1 hq1
          rcases hbv2_props.1 q hq2 with rfl | hnot
          · exact hx2_in hqV1
          · exact hnot (Finset.mem_insert_of_mem hqV1)
        have hcard : (blueVerts A (List.ofFn w₁) x₁ ∪ blueVerts A (List.ofFn w₂) x₂).card =
            (List.ofFn w₁).count true + ((List.ofFn w₂).take t).count true := by
          rw [hbv2_eq, Finset.card_union_of_disjoint hdisj, hbv1.2.2, hbv2_props.2]
        rw [hcard]
        have hmem_Icc : t ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hj1, hjd⟩
        have hle_sum : θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take t).count true) ≤
            ∑ j ∈ Finset.Icc 1 d,
              (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j ∧
                  r1.2.2.1 = 0 ∧ x₂ ∉ r1.2.1 ∧
                  (traceWalk A r1.1 (insert x₂ r1.2.1) ((List.ofFn w₂).take (j - 1)) x₂).2.2.1 = 0 ∧
                  applyWord A ((List.ofFn w₂).take j) x₂ = applyWord A ((List.ofFn w₁).take j) x₁ then
                θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
              else 0) := by
          have hsing := Finset.single_le_sum
            (f := fun j => if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j ∧
                r1.2.2.1 = 0 ∧ x₂ ∉ r1.2.1 ∧
                (traceWalk A r1.1 (insert x₂ r1.2.1) ((List.ofFn w₂).take (j - 1)) x₂).2.2.1 = 0 ∧
                applyWord A ((List.ofFn w₂).take j) x₂ = applyWord A ((List.ofFn w₁).take j) x₁ then
              θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) else 0)
            (fun _ _ => by split_ifs <;> positivity) hmem_Icc
          have hcond : (List.ofFn w₁).drop t = (List.ofFn w₂).drop t ∧
              r1.2.2.1 = 0 ∧ x₂ ∉ r1.2.1 ∧
              (traceWalk A r1.1 (insert x₂ r1.2.1) ((List.ofFn w₂).take (t - 1)) x₂).2.2.1 = 0 ∧
              applyWord A ((List.ofFn w₂).take t) x₂ = applyWord A ((List.ofFn w₁).take t) x₁ :=
            ⟨hdrop_eq, hc1, hx2_in, hc_pre, hhit_eq⟩
          rwa [ite_eq_left_iff.mpr fun hn => absurd hcond hn] at hsing
        linarith only [hle_sum, hnn0, hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1),
          hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1), hnn_err (2 ≤ r1.2.2.1),
          hnn_err (1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1), hnn_err (2 ≤ r2.2.2.1)]
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp hend]
    linarith only [hnn0, hnn_sum, hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r1.2.2.1),
      hnn_err (x₂ ∈ r1.2.1 ∧ 1 ≤ r2.2.2.1), hnn_err (2 ≤ r1.2.2.1),
      hnn_err (1 ≤ r1.2.2.1 ∧ 1 ≤ r2.2.2.1), hnn_err (2 ≤ r2.2.2.1)]

/-- Inner sum over `x₂` for fixed `(x₁, w₁, w₂)` in the unified `L²` bound. -/
private lemma nuDist_l2_inner_x2_bound {n : ℕ} [NeZero n] (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {d : ℕ} (x₁ : Fin n) (w₁ w₂ : Fin d → Bool) :
    ∑ x₂ : Fin n,
      (dfaColorProb n θ hθ0 hθ1).prob
        (fun p => isBlueSafe p.1 p.2 (List.ofFn w₁) x₁ ∧
          isBlueSafe p.1 p.2 (List.ofFn w₂) x₂ ∧
          applyWord p.1 (List.ofFn w₁) x₁ = applyWord p.1 (List.ofFn w₂) x₂) ≤
    (∑ j ∈ Finset.range (d + 1),
      if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
        θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
      else 0) +
    8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsum_id : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 + (i : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hprob_eq : ∀ x₂ : Fin n,
      (dfaColorProb n θ hθ0 hθ1).prob
        (fun p => isBlueSafe p.1 p.2 (List.ofFn w₁) x₁ ∧
          isBlueSafe p.1 p.2 (List.ofFn w₂) x₂ ∧
          applyWord p.1 (List.ofFn w₁) x₁ = applyWord p.1 (List.ofFn w₂) x₂) =
      (dfaProb n).expect (fun A =>
        if applyWord A (List.ofFn w₁) x₁ = applyWord A (List.ofFn w₂) x₂ then
          θ ^ (blueVerts A (List.ofFn w₁) x₁ ∪ blueVerts A (List.ofFn w₂) x₂).card
        else 0) := by
    intro x₂
    unfold dfaColorProb
    rw [prob_prod_eq_expect]
    simp only [FinProb.expect]
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1
    by_cases heq : applyWord A (List.ofFn w₁) x₁ = applyWord A (List.ofFn w₂) x₂
    · simp only [heq, and_true, ↓reduceIte]
      rw [← prob_pi_bernoulli_all_true hθ0 hθ1]
      congr 1; funext χ
      rw [isBlueSafe_iff_blueVerts, isBlueSafe_iff_blueVerts]
      simp only [Finset.mem_union, or_imp, forall_and]
    · simp only [heq, and_false, ↓reduceIte]
      simp [FinProb.prob]
  simp_rw [hprob_eq]
  let r1Of (A : BinaryDFA n) := traceWalk A ∅ {x₁} (List.ofFn w₁) x₁
  let r2Of (x₂ : Fin n) (A : BinaryDFA n) :=
    traceWalk A (r1Of A).1 (insert x₂ (r1Of A).2.1) (List.ofFn w₂) x₂
  let Ehit (j : ℕ) (x₂ : Fin n) (A : BinaryDFA n) : Prop :=
    (r1Of A).2.2.1 = 0 ∧ x₂ ∉ (r1Of A).2.1 ∧
    (traceWalk A (r1Of A).1 (insert x₂ (r1Of A).2.1) ((List.ofFn w₂).take (j - 1)) x₂).2.2.1 = 0 ∧
    applyWord A ((List.ofFn w₂).take j) x₂ = applyWord A ((List.ofFn w₁).take j) x₁
  let EC1 (x₂ : Fin n) (A : BinaryDFA n) : Prop := x₂ ∈ (r1Of A).2.1 ∧ 1 ≤ (r1Of A).2.2.1
  let EC2 (x₂ : Fin n) (A : BinaryDFA n) : Prop := x₂ ∈ (r1Of A).2.1 ∧ 1 ≤ (r2Of x₂ A).2.2.1
  let ED1 (A : BinaryDFA n) : Prop := 2 ≤ (r1Of A).2.2.1
  let ED12 (x₂ : Fin n) (A : BinaryDFA n) : Prop := 1 ≤ (r1Of A).2.2.1 ∧ 1 ≤ (r2Of x₂ A).2.2.1
  let ED2 (x₂ : Fin n) (A : BinaryDFA n) : Prop := 2 ≤ (r2Of x₂ A).2.2.1
  have hsum_exp : ∑ x₂ : Fin n, (dfaProb n).expect (fun A =>
        if applyWord A (List.ofFn w₁) x₁ = applyWord A (List.ofFn w₂) x₂ then
          θ ^ (blueVerts A (List.ofFn w₁) x₁ ∪ blueVerts A (List.ofFn w₂) x₂).card else 0) ≤
      (if w₁ = w₂ then θ ^ (List.ofFn w₁).count true else 0) +
      (∑ j ∈ Finset.Icc 1 d,
        if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
          θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) *
            (∑ x₂ : Fin n, (dfaProb n).prob (Ehit j x₂))
        else 0) +
      (∑ x₂ : Fin n, (dfaProb n).prob (EC1 x₂)) +
      (∑ x₂ : Fin n, (dfaProb n).prob (EC2 x₂)) +
      (n : ℝ) * (dfaProb n).prob ED1 +
      (∑ x₂ : Fin n, (dfaProb n).prob (ED12 x₂)) +
      (∑ x₂ : Fin n, (dfaProb n).prob (ED2 x₂)) := by
    have hterm_exp : ∀ x₂ : Fin n, (dfaProb n).expect (fun A =>
          if applyWord A (List.ofFn w₁) x₁ = applyWord A (List.ofFn w₂) x₂ then
            θ ^ (blueVerts A (List.ofFn w₁) x₁ ∪ blueVerts A (List.ofFn w₂) x₂).card else 0) ≤
        (if x₂ = x₁ ∧ w₁ = w₂ then θ ^ (List.ofFn w₁).count true else 0) +
        (∑ j ∈ Finset.Icc 1 d,
          if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
            θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) *
              (dfaProb n).prob (Ehit j x₂)
          else 0) +
        (dfaProb n).prob (EC1 x₂) + (dfaProb n).prob (EC2 x₂) +
        (dfaProb n).prob ED1 + (dfaProb n).prob (ED12 x₂) + (dfaProb n).prob (ED2 x₂) := by
      intro x₂
      refine le_trans (FinProb.expect_mono (dfaProb n) (nuDist_l2_pointwise_bound θ hθ0 hθ1 x₁ x₂ w₁ w₂)) ?_
      have hind_prob : ∀ (E : BinaryDFA n → Prop) [DecidablePred E],
          (dfaProb n).expect (fun A => if E A then (1 : ℝ) else 0) = (dfaProb n).prob E := by
        intro E _; rw [FinProb.prob_eq_expect_indicator]
        simp only [FinProb.expect]; refine Finset.sum_congr rfl fun A _ => ?_
        congr 1; split_ifs <;> rfl
      rw [FinProb.expect_add, FinProb.expect_add, FinProb.expect_add, FinProb.expect_add,
        FinProb.expect_add, FinProb.expect_add, FinProb.expect_const]
      rw [hind_prob (EC1 x₂), hind_prob (EC2 x₂), hind_prob ED1, hind_prob (ED12 x₂), hind_prob (ED2 x₂)]
      have hsum_j : (dfaProb n).expect (fun A => ∑ j ∈ Finset.Icc 1 d,
          if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j ∧ Ehit j x₂ A then
            θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) else 0) =
          ∑ j ∈ Finset.Icc 1 d,
            if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
              θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) *
                (dfaProb n).prob (Ehit j x₂) else 0 := by
        rw [FinProb.expect_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hdrop : (List.ofFn w₁).drop j = (List.ofFn w₂).drop j
        · simp only [hdrop, true_and, ↓reduceIte]
          have hrew : (fun A => if Ehit j x₂ A then
              θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) else 0) =
              (fun A => θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) *
                (if Ehit j x₂ A then (1 : ℝ) else 0)) := by
            funext A; split_ifs <;> ring
          rw [hrew, FinProb.expect_const_mul, hind_prob]
        · simp only [hdrop, false_and, ↓reduceIte, FinProb.expect_const]
      rw [hsum_j]
    refine le_trans (Finset.sum_le_sum fun x₂ _ => hterm_exp x₂) ?_
    simp only [Finset.sum_add_distrib]
    have h0_sum : ∑ x₂ : Fin n, (if x₂ = x₁ ∧ w₁ = w₂ then θ ^ (List.ofFn w₁).count true else 0) =
        if w₁ = w₂ then θ ^ (List.ofFn w₁).count true else 0 := by
      by_cases hw : w₁ = w₂ <;> simp [hw]
    have hj_sum : ∑ x₂ : Fin n, ∑ j ∈ Finset.Icc 1 d,
          (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
            θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) *
              (dfaProb n).prob (Ehit j x₂) else 0) =
        ∑ j ∈ Finset.Icc 1 d,
          if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
            θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) *
              (∑ x₂ : Fin n, (dfaProb n).prob (Ehit j x₂)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hdrop : (List.ofFn w₁).drop j = (List.ofFn w₂).drop j
      · simp only [hdrop, ↓reduceIte, ← Finset.mul_sum]
      · simp [hdrop]
    have hED1_sum : ∑ _x₂ : Fin n, (dfaProb n).prob ED1 = (n : ℝ) * (dfaProb n).prob ED1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h0_sum, hj_sum, hED1_sum]
  have hEhit_le : ∀ j ∈ Finset.Icc 1 d, ∑ x₂ : Fin n, (dfaProb n).prob (Ehit j x₂) ≤ 1 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hper : ∀ x₂ : Fin n, (dfaProb n).prob (Ehit j x₂) ≤ 1 / (n : ℝ) := by
      intro x₂
      rw [← extProb_empty (fun _ => x₁)]
      have hsplit1 : List.ofFn w₁ = (List.ofFn w₁).take j ++ (List.ofFn w₁).drop j :=
        (List.take_append_drop _ _).symm
      rw [extProb_congr ∅ (fun _ => x₁)
        (E₂ := fun A =>
          let r_pre := traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁
          let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop j) r_pre.2.2.2
          r_pre.2.2.1 + r_tail.2.2.1 = 0 ∧ x₂ ∉ r_tail.2.1 ∧
          (traceWalk A r_tail.1 (insert x₂ r_tail.2.1) ((List.ofFn w₂).take (j - 1)) x₂).2.2.1 = 0 ∧
          applyWord A ((List.ofFn w₂).take j) x₂ = r_pre.2.2.2)
        fun A _ => by
          dsimp only [Ehit, r1Of]
          have hr1_eq : traceWalk A ∅ {x₁} (List.ofFn w₁) x₁ =
              let r_pre := traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁
              let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop j) r_pre.2.2.2
              (r_tail.1, r_tail.2.1, r_pre.2.2.1 + r_tail.2.2.1, r_tail.2.2.2) := by
            conv_lhs => rw [hsplit1]
            exact traceWalk_append A _ _ ∅ {x₁} x₁
          rw [hr1_eq]; dsimp only; rw [traceWalk_end]]
      refine le_trans (extProb_mono ∅ (fun _ => x₁)
        (E₂ := fun A =>
          let r_pre := traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁
          let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop j) r_pre.2.2.2
          (∀ p ∈ r_tail.1, p.2 ∈ r_tail.2.1) ∧
          x₂ ∉ r_tail.2.1 ∧
          (traceWalk A r_tail.1 (insert x₂ r_tail.2.1) ((List.ofFn w₂).take (j - 1)) x₂).2.2.1 = 0 ∧
          applyWord A ((List.ofFn w₂).take j) x₂ = r_pre.2.2.2)
        fun A _ h => by
          have hcl : ClosedTrace A (r1Of A).1 (r1Of A).2.1 :=
            traceWalk_closedTrace A (List.ofFn w₁) ∅ {x₁} x₁ (by intro p hp; simp at hp)
              (Finset.mem_singleton_self x₁)
          have hr1_eq : traceWalk A ∅ {x₁} (List.ofFn w₁) x₁ =
              let r_pre := traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁
              let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop j) r_pre.2.2.2
              (r_tail.1, r_tail.2.1, r_pre.2.2.1 + r_tail.2.2.1, r_tail.2.2.2) := by
            conv_lhs => rw [hsplit1]
            exact traceWalk_append A _ _ ∅ {x₁} x₁
          have hcl' : ∀ p ∈ (traceWalk A (traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁).1
              (traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁).2.1 ((List.ofFn w₁).drop j)
              (traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁).2.2.2).1,
              p.2 ∈ (traceWalk A (traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁).1
              (traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁).2.1 ((List.ofFn w₁).drop j)
              (traceWalk A ∅ {x₁} ((List.ofFn w₁).take j) x₁).2.2.2).2.1 := by
            intro p hp
            dsimp only [r1Of] at hcl
            rw [hr1_eq] at hcl
            exact (hcl p hp).1
          exact ⟨hcl', h.2.1, h.2.2.1, h.2.2.2⟩) ?_
      refine extProb_trace_after_walk_le
        (fun S_pre V_pre z_pre A =>
          let r_tail := traceWalk A S_pre V_pre ((List.ofFn w₁).drop j) z_pre
          (∀ p ∈ r_tail.1, p.2 ∈ r_tail.2.1) ∧
          x₂ ∉ r_tail.2.1 ∧
          (traceWalk A r_tail.1 (insert x₂ r_tail.2.1) ((List.ofFn w₂).take (j - 1)) x₂).2.2.1 = 0 ∧
          applyWord A ((List.ofFn w₂).take j) x₂ = z_pre)
        ((List.ofFn w₁).take j) ∅ (fun _ => x₁) {x₁} x₁ ?_
      intro S_pre g_pre V_pre z_pre _
      refine extProb_trace_after_walk_le
        (fun S1 V1 _ A =>
          (∀ p ∈ S1, p.2 ∈ V1) ∧
          x₂ ∉ V1 ∧
          (traceWalk A S1 (insert x₂ V1) ((List.ofFn w₂).take (j - 1)) x₂).2.2.1 = 0 ∧
          applyWord A ((List.ofFn w₂).take j) x₂ = z_pre)
        ((List.ofFn w₁).drop j) S_pre g_pre V_pre z_pre ?_
      intro S1 g1 V1 _ _
      by_cases hfh_ok : (∀ p ∈ S1, p.2 ∈ V1) ∧ x₂ ∉ V1
      · have hfh2 : FreshHead S1 (insert x₂ V1) x₂ := by
          refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
          · intro c hmem; exact hfh_ok.2 (hfh_ok.1 _ hmem)
          · intro p hp; exact Finset.mem_insert_of_mem (hfh_ok.1 p hp)
        have hne : (List.ofFn w₂).take j ≠ [] := by
          intro hnil
          have hlen : ((List.ofFn w₂).take j).length = 0 := by rw [hnil]; rfl
          simp only [List.length_take, List.length_ofFn] at hlen; omega
        have htake_eq : ((List.ofFn w₂).take j).take (((List.ofFn w₂).take j).length - 1) =
            (List.ofFn w₂).take (j - 1) := by
          rw [List.length_take, List.length_ofFn, min_eq_left hjd, List.take_take,
            min_eq_left (by omega)]
        refine le_trans (extProb_mono S1 g1
          (E₂ := fun A =>
            (traceWalk A S1 (insert x₂ V1)
              (((List.ofFn w₂).take j).take (((List.ofFn w₂).take j).length - 1)) x₂).2.2.1 = 0 ∧
            applyWord A ((List.ofFn w₂).take j) x₂ = z_pre)
          fun A _ h => ⟨htake_eq.symm ▸ h.2.2.1, h.2.2.2⟩) ?_
        exact extProb_fresh_hit_target_le ((List.ofFn w₂).take j) S1 g1 (insert x₂ V1) x₂ z_pre hne hfh2
      · rw [extProb_congr S1 g1 (E₂ := fun _ => False) fun _ _ => by
          simp only [iff_false]; intro h; exact hfh_ok ⟨h.1, h.2.1⟩]
        have h0 : extProb S1 g1 (fun _ => False) = 0 := by simp [extProb]
        rw [h0]; positivity
    calc ∑ x₂ : Fin n, (dfaProb n).prob (Ehit j x₂)
        ≤ ∑ _x₂ : Fin n, (1 / (n : ℝ)) := Finset.sum_le_sum fun x₂ _ => hper x₂
      _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          one_div, mul_inv_cancel₀ hn_pos.ne']
  have hEC1_le : ∑ x₂ : Fin n, (dfaProb n).prob (EC1 x₂) ≤ (1 / 2 : ℝ) * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
    have hcard_V1 : ∀ A : BinaryDFA n, ((r1Of A).2.1.card : ℝ) ≤ (d : ℝ) + 1 := by
      intro A
      have hc := traceWalk_card_V_le A ∅ {x₁} (List.ofFn w₁) x₁
      simp only [Finset.card_singleton, List.length_ofFn] at hc
      have : ((r1Of A).2.1.card : ℝ) ≤ (1 + d : ℕ) := Nat.cast_le.mpr hc
      push_cast at this; linarith
    have hsum_eq : ∑ x₂ : Fin n, (dfaProb n).prob (EC1 x₂) =
        (dfaProb n).expect (fun A => ((r1Of A).2.1.card : ℝ) * (if 1 ≤ (r1Of A).2.2.1 then (1 : ℝ) else 0)) := by
      have hrew : ∀ x₂ : Fin n, (dfaProb n).prob (EC1 x₂) =
          (dfaProb n).expect (fun A => (if x₂ ∈ (r1Of A).2.1 then (1 : ℝ) else 0) *
            (if 1 ≤ (r1Of A).2.2.1 then (1 : ℝ) else 0)) := by
        intro x₂
        rw [FinProb.prob_eq_expect_indicator]
        simp only [FinProb.expect]
        refine Finset.sum_congr rfl fun A _ => ?_
        congr 1; dsimp only [EC1]; by_cases h1 : x₂ ∈ (r1Of A).2.1 <;>
          by_cases h2 : 1 ≤ (r1Of A).2.2.1 <;> simp [h1, h2]
      simp_rw [hrew]
      rw [← FinProb.expect_sum]
      congr 1; funext A
      rw [← Finset.sum_mul]
      congr 1
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_eq]
    have hle_exp : (dfaProb n).expect (fun A => ((r1Of A).2.1.card : ℝ) * (if 1 ≤ (r1Of A).2.2.1 then (1 : ℝ) else 0)) ≤
        ((d : ℝ) + 1) * (dfaProb n).prob (fun A => 1 ≤ (r1Of A).2.2.1) := by
      calc (dfaProb n).expect (fun A => ((r1Of A).2.1.card : ℝ) * (if 1 ≤ (r1Of A).2.2.1 then (1 : ℝ) else 0))
          ≤ (dfaProb n).expect (fun A => ((d : ℝ) + 1) * (if 1 ≤ (r1Of A).2.2.1 then (1 : ℝ) else 0)) :=
            FinProb.expect_mono (dfaProb n) fun A =>
              mul_le_mul_of_nonneg_right (hcard_V1 A) (by split_ifs <;> norm_num)
        _ = ((d : ℝ) + 1) * (dfaProb n).prob (fun A => 1 ≤ (r1Of A).2.2.1) := by
            rw [FinProb.expect_const_mul, FinProb.prob_eq_expect_indicator]
            congr 1; simp only [FinProb.expect]; refine Finset.sum_congr rfl fun A _ => ?_
            congr 1; split_ifs <;> rfl
    have hp1 : (dfaProb n).prob (fun A => 1 ≤ (r1Of A).2.2.1) ≤ (d : ℝ) * ((d : ℝ) + 1) / (2 * (n : ℝ)) := by
      rw [← extProb_empty (fun _ => x₁)]
      refine le_trans (extProb_trace_coll_ge_one (List.ofFn w₁) ∅ (fun _ => x₁) {x₁} x₁) ?_
      simp only [List.length_ofFn, Finset.card_singleton, Nat.cast_one]
      rw [hsum_id d, div_div, mul_comm 2 (n : ℝ)]
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    calc (dfaProb n).expect (fun A => ((r1Of A).2.1.card : ℝ) * (if 1 ≤ (r1Of A).2.2.1 then (1 : ℝ) else 0))
        ≤ ((d : ℝ) + 1) * ((d : ℝ) * ((d : ℝ) + 1) / (2 * (n : ℝ))) :=
          le_trans hle_exp (mul_le_mul_of_nonneg_left hp1 (by positivity))
      _ ≤ (1 / 2 : ℝ) * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
          rw [show ((d : ℝ) + 1) * ((d : ℝ) * ((d : ℝ) + 1) / (2 * (n : ℝ))) =
              ((1 / 2 : ℝ) * ((d : ℝ) * ((d : ℝ) + 1) ^ 2)) / (n : ℝ) by ring]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have h1 : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((d : ℝ) + 1)]
  have hEC2_le : ∑ x₂ : Fin n, (dfaProb n).prob (EC2 x₂) ≤ (3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
    have hrew : ∀ x₂ : Fin n, (dfaProb n).prob (EC2 x₂) =
        extProb ∅ (fun _ => x₁) (fun A => let r1 := traceWalk A ∅ {x₁} (List.ofFn w₁) x₁;
          x₂ ∈ r1.2.1 ∧ 1 ≤ (traceWalk A r1.1 (insert x₂ r1.2.1) (List.ofFn w₂) x₂).2.2.1) :=
      fun x₂ => (extProb_empty (fun _ => x₁) (EC2 x₂)).symm
    simp_rw [hrew]
    refine extProb_sum_trace_after_walk_le
      (fun x₂ S1 V1 _ A => x₂ ∈ V1 ∧ 1 ≤ (traceWalk A S1 (insert x₂ V1) (List.ofFn w₂) x₂).2.2.1)
      (List.ofFn w₁) ∅ (fun _ => x₁) {x₁} x₁ ?_
    intro S1 g1 V1 _ hV1
    simp only [Finset.card_singleton, List.length_ofFn] at hV1
    have hper : ∀ x₂ : Fin n,
        extProb S1 g1 (fun A => x₂ ∈ V1 ∧ 1 ≤ (traceWalk A S1 (insert x₂ V1) (List.ofFn w₂) x₂).2.2.1) ≤
        if x₂ ∈ V1 then (3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 2 / (n : ℝ) else 0 := by
      intro x₂
      by_cases hx2 : x₂ ∈ V1
      · simp only [hx2, ↓reduceIte]
        refine le_trans (extProb_mono S1 g1 fun A _ h => h.2) ?_
        rw [Finset.insert_eq_of_mem hx2]
        refine le_trans (extProb_trace_coll_ge_one (List.ofFn w₂) S1 g1 V1 x₂) ?_
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        simp only [List.length_ofFn]
        have hsum_bd : ∑ i ∈ Finset.range d, ((V1.card : ℝ) + (i : ℝ)) ≤
            ∑ i ∈ Finset.range d, (((d : ℝ) + 1) + (i : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => add_le_add ?_ le_rfl
          have : (V1.card : ℝ) ≤ (1 + d : ℕ) := Nat.cast_le.mpr hV1
          push_cast at this; linarith
        have hsum_val : ∑ i ∈ Finset.range d, (((d : ℝ) + 1) + (i : ℝ)) =
            (d : ℝ) * ((d : ℝ) + 1) + (d : ℝ) * ((d : ℝ) - 1) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hsi : ∑ i ∈ Finset.range d, (i : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
            have h1 := hsum_id d
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
            linarith
          rw [hsi]
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        linarith [hsum_bd, hsum_val, show (d : ℝ) * ((d : ℝ) + 1) + (d : ℝ) * ((d : ℝ) - 1) / 2 ≤
          (3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 2 by nlinarith]
      · simp only [hx2, ↓reduceIte]
        rw [extProb_congr S1 g1 (E₂ := fun _ => False) fun _ _ => by simp [hx2]]
        simp [extProb]
    calc ∑ x₂ : Fin n, extProb S1 g1
            (fun A => x₂ ∈ V1 ∧ 1 ≤ (traceWalk A S1 (insert x₂ V1) (List.ofFn w₂) x₂).2.2.1)
        ≤ ∑ x₂ : Fin n, (if x₂ ∈ V1 then (3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 2 / (n : ℝ) else 0) :=
          Finset.sum_le_sum fun x₂ _ => hper x₂
      _ = (V1.card : ℝ) * ((3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 2 / (n : ℝ)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hf : Finset.univ.filter (fun x₂ : Fin n => x₂ ∈ V1) = V1 := by ext x; simp
          rw [hf]
      _ ≤ ((d : ℝ) + 1) * ((3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 2 / (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (V1.card : ℝ) ≤ (1 + d : ℕ) := Nat.cast_le.mpr hV1
          push_cast at this; linarith
      _ ≤ (3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
          rw [show ((d : ℝ) + 1) * ((3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 2 / (n : ℝ)) =
              ((3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 3) / (n : ℝ) by ring]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
          have hcube_nn : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
          have hcube : ((d : ℝ) + 1) ^ 3 ≤ ((d : ℝ) + 1) ^ 4 := by
            rw [show ((d : ℝ) + 1) ^ 4 = ((d : ℝ) + 1) ^ 3 * ((d : ℝ) + 1) by ring]
            nlinarith
          linarith
  have hED1_le : (n : ℝ) * (dfaProb n).prob ED1 ≤ ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
    have hp : (dfaProb n).prob ED1 ≤ (((d : ℝ) + 1) ^ 2 / (n : ℝ)) ^ 2 := by
      rw [← extProb_empty (fun _ => x₁)]
      refine le_trans (extProb_trace_coll_ge_two (List.ofFn w₁) ∅ (fun _ => x₁) {x₁} x₁) ?_
      simp only [List.length_ofFn, Finset.card_singleton, Nat.cast_one]
      refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ hn_pos.le) 2
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    calc (n : ℝ) * (dfaProb n).prob ED1
        ≤ (n : ℝ) * ((((d : ℝ) + 1) ^ 2 / (n : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left hp hn_pos.le
      _ = ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by field_simp
  have hED12_le : ∑ x₂ : Fin n, (dfaProb n).prob (ED12 x₂) ≤ ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
    have hper : ∀ x₂ : Fin n, (dfaProb n).prob (ED12 x₂) ≤ ((d : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
      intro x₂
      rw [← extProb_empty (fun _ => x₁)]
      have hC_nn : 0 ≤ (2 * ((d : ℝ) + 1) ^ 2 / (n : ℝ)) := by positivity
      refine le_trans (extProb_trace_coll_and_after_le
        (fun S1 V1 _ A => 1 ≤ (traceWalk A S1 (insert x₂ V1) (List.ofFn w₂) x₂).2.2.1)
        hC_nn (List.ofFn w₁) ∅ (fun _ => x₁) {x₁} x₁ ?_) ?_
      · intro S1 g1 V1 _ hV1
        simp only [Finset.card_singleton, List.length_ofFn] at hV1
        refine le_trans (extProb_trace_coll_ge_one (List.ofFn w₂) S1 g1 (insert x₂ V1) x₂) ?_
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        simp only [List.length_ofFn]
        have hcard_ins : (insert x₂ V1).card ≤ d + 2 := by
          have := Finset.card_insert_le x₂ V1; omega
        have hsum_bd : ∑ i ∈ Finset.range d, (((insert x₂ V1).card : ℝ) + (i : ℝ)) ≤
            ∑ i ∈ Finset.range d, (((d : ℝ) + 2) + (i : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => add_le_add ?_ le_rfl
          have : ((insert x₂ V1).card : ℝ) ≤ (d + 2 : ℕ) := Nat.cast_le.mpr hcard_ins
          push_cast at this; linarith
        have hsum_val : ∑ i ∈ Finset.range d, (((d : ℝ) + 2) + (i : ℝ)) =
            (d : ℝ) * ((d : ℝ) + 2) + (d : ℝ) * ((d : ℝ) - 1) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hsi : ∑ i ∈ Finset.range d, (i : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
            have h1 := hsum_id d
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
            linarith
          rw [hsi]
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        linarith [hsum_bd, hsum_val, show (d : ℝ) * ((d : ℝ) + 2) + (d : ℝ) * ((d : ℝ) - 1) / 2 ≤
          2 * ((d : ℝ) + 1) ^ 2 by nlinarith]
      · simp only [List.length_ofFn, Finset.card_singleton, Nat.cast_one]
        rw [hsum_id d]
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have h1 : (d : ℝ) * ((d : ℝ) + 1) / 2 ≤ (1 / 2 : ℝ) * ((d : ℝ) + 1) ^ 2 := by nlinarith
        calc ((d : ℝ) * ((d : ℝ) + 1) / 2 / (n : ℝ)) * (2 * ((d : ℝ) + 1) ^ 2 / (n : ℝ))
            ≤ ((1 / 2 : ℝ) * ((d : ℝ) + 1) ^ 2 / (n : ℝ)) * (2 * ((d : ℝ) + 1) ^ 2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hn_pos.le) (by positivity)
          _ = ((d : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by ring
    calc ∑ x₂ : Fin n, (dfaProb n).prob (ED12 x₂)
        ≤ ∑ _x₂ : Fin n, (((d : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) := Finset.sum_le_sum fun x₂ _ => hper x₂
      _ = ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hED2_le : ∑ x₂ : Fin n, (dfaProb n).prob (ED2 x₂) ≤ 4 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
    have hper : ∀ x₂ : Fin n, (dfaProb n).prob (ED2 x₂) ≤ 4 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
      intro x₂
      rw [← extProb_empty (fun _ => x₁)]
      refine extProb_trace_after_walk_le
        (fun S1 V1 _ A => 2 ≤ (traceWalk A S1 (insert x₂ V1) (List.ofFn w₂) x₂).2.2.1)
        (List.ofFn w₁) ∅ (fun _ => x₁) {x₁} x₁ ?_
      intro S1 g1 V1 _ hV1
      simp only [Finset.card_singleton, List.length_ofFn] at hV1
      refine le_trans (extProb_trace_coll_ge_two (List.ofFn w₂) S1 g1 (insert x₂ V1) x₂) ?_
      simp only [List.length_ofFn]
      have hcard_ins : (insert x₂ V1).card ≤ d + 2 := by
        have := Finset.card_insert_le x₂ V1; omega
      have hbase : (d : ℝ) * (((insert x₂ V1).card : ℝ) + (d : ℝ)) ≤ 2 * ((d : ℝ) + 1) ^ 2 := by
        have hc : ((insert x₂ V1).card : ℝ) ≤ (d + 2 : ℕ) := Nat.cast_le.mpr hcard_ins
        push_cast at hc
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      calc ((d : ℝ) * (((insert x₂ V1).card : ℝ) + (d : ℝ)) / (n : ℝ)) ^ 2
          ≤ (2 * ((d : ℝ) + 1) ^ 2 / (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hbase hn_pos.le) 2
        _ = 4 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by ring
    calc ∑ x₂ : Fin n, (dfaProb n).prob (ED2 x₂)
        ≤ ∑ _x₂ : Fin n, (4 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) := Finset.sum_le_sum fun x₂ _ => hper x₂
      _ = 4 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hmain_le :
      (if w₁ = w₂ then θ ^ (List.ofFn w₁).count true else 0) +
      (∑ j ∈ Finset.Icc 1 d,
        if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
          θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true) *
            (∑ x₂ : Fin n, (dfaProb n).prob (Ehit j x₂))
        else 0) ≤
      ∑ j ∈ Finset.range (d + 1),
        if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
          θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
        else 0 := by
    rw [Finset.sum_range_succ']
    simp only [List.drop_zero, List.take_zero, List.count_nil, add_zero]
    have h0_eq : (if List.ofFn w₁ = List.ofFn w₂ then θ ^ (List.ofFn w₁).count true else 0) =
        (if w₁ = w₂ then θ ^ (List.ofFn w₁).count true else 0) := by
      by_cases hw : w₁ = w₂
      · simp [hw]
      · have hne : List.ofFn w₁ ≠ List.ofFn w₂ := fun h => hw (List.ofFn_injective h)
        simp [hw, hne]
    rw [h0_eq, add_comm]
    refine add_le_add ?_ le_rfl
    have hIcc_eq : Finset.Icc 1 d = (Finset.range d).image (· + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hIcc_eq, Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_Icc : m + 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by
      have := Finset.mem_range.mp hm; omega⟩
    by_cases hdrop : (List.ofFn w₁).drop (m + 1) = (List.ofFn w₂).drop (m + 1)
    · simp only [hdrop, ↓reduceIte]
      have h1 := hEhit_le (m + 1) hm_Icc
      have hpow_nn : 0 ≤ θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take (m + 1)).count true) :=
        pow_nonneg hθ0 _
      nlinarith
    · simp [hdrop]
  have herr_sum : (1 / 2 : ℝ) * ((d : ℝ) + 1) ^ 4 / (n : ℝ) +
      (3 / 2 : ℝ) * ((d : ℝ) + 1) ^ 4 / (n : ℝ) +
      ((d : ℝ) + 1) ^ 4 / (n : ℝ) +
      ((d : ℝ) + 1) ^ 4 / (n : ℝ) +
      4 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) = 8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by ring
  linarith [hsum_exp, hmain_le, hEC1_le, hEC2_le, hED1_le, hED12_le, hED2_le, herr_sum]

/-- Unified 2-walk `L²` mean bound for `ν_d` under general blue density `θ ∈ [0, 1]`. -/
private lemma expect_nuDist_l2_general {n : ℕ} [NeZero n] (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (d : ℕ) :
    (dfaColorProb n θ hθ0 hθ1).expect (fun p => (n : ℝ) * l2NormSq (nuDist p.1 p.2 d)) ≤
      (∑ j ∈ Finset.range (d + 1),
        ((1 - alphaTilt + alphaTilt * θ) ^ 2) ^ j *
          ((1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * θ) ^ (d - j)) +
        8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hl2_eq : ∀ (A : BinaryDFA n) (χ : Fin n → Bool),
      (n : ℝ) * l2NormSq (nuDist A χ d) =
        (n : ℝ)⁻¹ * ∑ x₁ : Fin n, ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
          wordWeight w₁ * wordWeight w₂ *
            ∑ x₂ : Fin n,
              (if isBlueSafe A χ (List.ofFn w₁) x₁ ∧ isBlueSafe A χ (List.ofFn w₂) x₂ ∧
                  applyWord A (List.ofFn w₁) x₁ = applyWord A (List.ofFn w₂) x₂
               then (1 : ℝ) else 0) := by
    intro A χ
    unfold l2NormSq nuDist
    have hdiv : ∀ y : Fin n,
        ((∑ x : Fin n, matPow (matMB A χ) d x y) / (n : ℝ)) ^ 2 =
          ((n : ℝ) ^ 2)⁻¹ * (∑ x₁ : Fin n, ∑ x₂ : Fin n,
            matPow (matMB A χ) d x₁ y * matPow (matMB A χ) d x₂ y) := by
      intro y
      rw [div_pow, div_eq_inv_mul, sq (∑ x : Fin n, matPow (matMB A χ) d x y), Finset.sum_mul_sum]
    simp_rw [hdiv]
    rw [← Finset.mul_sum]
    rw [show (n : ℝ) * (((n : ℝ) ^ 2)⁻¹ * ∑ y : Fin n, ∑ x₁ : Fin n, ∑ x₂ : Fin n,
          matPow (matMB A χ) d x₁ y * matPow (matMB A χ) d x₂ y) =
        (n : ℝ)⁻¹ * ∑ y : Fin n, ∑ x₁ : Fin n, ∑ x₂ : Fin n,
          matPow (matMB A χ) d x₁ y * matPow (matMB A χ) d x₂ y by field_simp]
    congr 1
    simp_rw [matPow_matMB_eq_wordSum]
    have hprod_y : ∀ (y x₁ x₂ : Fin n),
        (∑ w₁ : Fin d → Bool, wordWeight w₁ *
          (if isBlueSafe A χ (List.ofFn w₁) x₁ ∧ applyWord A (List.ofFn w₁) x₁ = y then (1 : ℝ) else 0)) *
        (∑ w₂ : Fin d → Bool, wordWeight w₂ *
          (if isBlueSafe A χ (List.ofFn w₂) x₂ ∧ applyWord A (List.ofFn w₂) x₂ = y then (1 : ℝ) else 0)) =
        ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool, wordWeight w₁ * wordWeight w₂ *
          (if isBlueSafe A χ (List.ofFn w₁) x₁ ∧ isBlueSafe A χ (List.ofFn w₂) x₂ ∧
              applyWord A (List.ofFn w₁) x₁ = y ∧ applyWord A (List.ofFn w₂) x₂ = y
           then (1 : ℝ) else 0) := by
      intro y x₁ x₂
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
      by_cases h1 : isBlueSafe A χ (List.ofFn w₁) x₁ <;>
        by_cases h2 : applyWord A (List.ofFn w₁) x₁ = y <;>
        by_cases h3 : isBlueSafe A χ (List.ofFn w₂) x₂ <;>
        by_cases h4 : applyWord A (List.ofFn w₂) x₂ = y <;>
        simp [h1, h2, h3, h4] <;> ring
    simp_rw [hprod_y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    have hswap1 : ∑ x₂ : Fin n, ∑ y : Fin n, ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
          wordWeight w₁ * wordWeight w₂ *
            (if isBlueSafe A χ (List.ofFn w₁) x₁ ∧ isBlueSafe A χ (List.ofFn w₂) x₂ ∧
                applyWord A (List.ofFn w₁) x₁ = y ∧ applyWord A (List.ofFn w₂) x₂ = y
             then (1 : ℝ) else 0) =
        ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool, wordWeight w₁ * wordWeight w₂ *
          ∑ x₂ : Fin n, ∑ y : Fin n,
            (if isBlueSafe A χ (List.ofFn w₁) x₁ ∧ isBlueSafe A χ (List.ofFn w₂) x₂ ∧
                applyWord A (List.ofFn w₁) x₁ = y ∧ applyWord A (List.ofFn w₂) x₂ = y
             then (1 : ℝ) else 0) := by
      trans ∑ x₂ : Fin n, ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool, ∑ y : Fin n,
          wordWeight w₁ * wordWeight w₂ *
            (if isBlueSafe A χ (List.ofFn w₁) x₁ ∧ isBlueSafe A χ (List.ofFn w₂) x₂ ∧
                applyWord A (List.ofFn w₁) x₁ = y ∧ applyWord A (List.ofFn w₂) x₂ = y
             then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        simp_rw [← Finset.mul_sum]
    rw [hswap1]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    by_cases h1 : isBlueSafe A χ (List.ofFn w₁) x₁ <;>
      by_cases h2 : isBlueSafe A χ (List.ofFn w₂) x₂
    · by_cases heq : applyWord A (List.ofFn w₁) x₁ = applyWord A (List.ofFn w₂) x₂
      · simp only [h1, h2, heq, true_and, ↓reduceIte]
        have hsum_y : ∑ y : Fin n, (if applyWord A (List.ofFn w₂) x₂ = y then (1 : ℝ) else 0) = 1 := by
          simp
        simpa [and_self] using hsum_y
      · simp only [h1, h2, heq, true_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hy
        · exact absurd (hy.1.trans hy.2.symm) heq
        · rfl
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hcomm :
      (dfaColorProb n θ hθ0 hθ1).expect (fun p => (n : ℝ) * l2NormSq (nuDist p.1 p.2 d)) =
        (∑ x₁ : Fin n, ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
          wordWeight w₁ * wordWeight w₂ *
            ∑ x₂ : Fin n,
              (dfaColorProb n θ hθ0 hθ1).prob
                (fun p => isBlueSafe p.1 p.2 (List.ofFn w₁) x₁ ∧
                  isBlueSafe p.1 p.2 (List.ofFn w₂) x₂ ∧
                  applyWord p.1 (List.ofFn w₁) x₁ = applyWord p.1 (List.ofFn w₂) x₂)) / (n : ℝ) := by
    simp_rw [hl2_eq]
    rw [FinProb.expect_const_mul, div_eq_inv_mul]
    congr 1
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [FinProb.expect_const_mul]
    congr 1
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [FinProb.prob_eq_expect_indicator]
    simp only [FinProb.expect]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; split_ifs <;> rfl
  rw [hcomm]
  calc (∑ x₁ : Fin n, ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
          wordWeight w₁ * wordWeight w₂ *
            ∑ x₂ : Fin n,
              (dfaColorProb n θ hθ0 hθ1).prob
                (fun p => isBlueSafe p.1 p.2 (List.ofFn w₁) x₁ ∧
                  isBlueSafe p.1 p.2 (List.ofFn w₂) x₂ ∧
                  applyWord p.1 (List.ofFn w₁) x₁ = applyWord p.1 (List.ofFn w₂) x₂)) / (n : ℝ)
      ≤ (∑ _x₁ : Fin n, ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
          wordWeight w₁ * wordWeight w₂ *
            ((∑ j ∈ Finset.range (d + 1),
              if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
              else 0) +
            8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ))) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ => ?_
        exact mul_le_mul_of_nonneg_left (nuDist_l2_inner_x2_bound θ hθ0 hθ1 x₁ w₁ w₂)
          (mul_nonneg (wordWeight_nonneg w₁) (wordWeight_nonneg w₂))
    _ = (∑ j ∈ Finset.range (d + 1),
          ((1 - alphaTilt + alphaTilt * θ) ^ 2) ^ j *
            ((1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * θ) ^ (d - j)) +
        8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
        have hconst : ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
            wordWeight w₁ * wordWeight w₂ *
              ((∑ j ∈ Finset.range (d + 1),
                if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                  θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
                else 0) +
              8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ)) =
            (∑ j ∈ Finset.range (d + 1),
              ((1 - alphaTilt + alphaTilt * θ) ^ 2) ^ j *
                ((1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * θ) ^ (d - j)) +
            8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · have hswap : ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
                wordWeight w₁ * wordWeight w₂ *
                  ∑ j ∈ Finset.range (d + 1),
                    (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                      θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
                    else 0) =
                ∑ j ∈ Finset.range (d + 1), ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
                  (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                    wordWeight w₁ * wordWeight w₂ *
                      θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
                  else 0) := by
              trans ∑ w₁ : Fin d → Bool, ∑ j ∈ Finset.range (d + 1), ∑ w₂ : Fin d → Bool,
                  (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                    wordWeight w₁ * wordWeight w₂ *
                      θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
                  else 0)
              · refine Finset.sum_congr rfl fun w₁ _ => ?_
                have hmul_in : ∀ w₂ : Fin d → Bool,
                    wordWeight w₁ * wordWeight w₂ *
                      ∑ j ∈ Finset.range (d + 1),
                        (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                          θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
                        else 0) =
                    ∑ j ∈ Finset.range (d + 1),
                      (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                        wordWeight w₁ * wordWeight w₂ *
                          θ ^ ((List.ofFn w₁).count true + ((List.ofFn w₂).take j).count true)
                      else 0) := by
                  intro w₂; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                simp_rw [hmul_in]
                exact Finset.sum_comm
              · exact Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun j hj => ?_
            exact sum_wordWeight_suffix_match θ d j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          · have h1 : ∑ w₁ : Fin d → Bool, ∑ w₂ : Fin d → Bool,
                wordWeight w₁ * wordWeight w₂ * (8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ)) =
                (∑ w₁ : Fin d → Bool, wordWeight w₁) * (∑ w₂ : Fin d → Bool, wordWeight w₂) *
                  (8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ)) := by
              rw [Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w₁ _ => by rw [Finset.sum_mul]
            rw [h1, sum_wordWeight, one_mul, one_mul]
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hn_pos.ne']

private lemma expect_muDist_l2_le {n : ℕ} [NeZero n] (r : ℕ) :
    (dfaProb n).expect (fun A => (n : ℝ) * l2NormSq (muDist A r)) ≤
      (1 - gammaAlpha ^ (r + 1)) / (1 - gammaAlpha) + 8 * ((r : ℝ) + 1) ^ 4 / (n : ℝ) := by
  have h1 := expect_nuDist_l2_general (n := n) 1 (by norm_num) le_rfl r
  have heq : (dfaColorProb n 1 (by norm_num) le_rfl).expect (fun p => (n : ℝ) * l2NormSq (nuDist p.1 p.2 r)) =
      (dfaProb n).expect (fun A => (n : ℝ) * l2NormSq (muDist A r)) := by
    unfold dfaColorProb FinProb.expect FinProb.prod
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hpi : ∀ χ : Fin n → Bool,
        (FinProb.pi (fun _ : Fin n => FinProb.bernoulli 1 (by norm_num) le_rfl)).weight χ =
          if χ = fun _ => true then 1 else 0 := by
      intro χ
      simp only [FinProb.pi, FinProb.bernoulli]
      by_cases h : χ = fun _ => true
      · subst h; simp
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
        have hex : ∃ q : Fin n, χ q = false := by
          by_contra hall; push Not at hall
          exact h (funext fun q => Bool.eq_true_of_not_eq_false (hall q))
        rcases hex with ⟨q₀, hq₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
    simp_rw [hpi]
    have hsum : ∑ χ : Fin n → Bool,
          (dfaProb n).weight A * (if χ = fun _ => true then (1 : ℝ) else 0) *
            ((n : ℝ) * l2NormSq (nuDist A χ r)) =
        (dfaProb n).weight A * ((n : ℝ) * l2NormSq (nuDist A (fun _ => true) r)) := by
      have hterm : ∀ χ : Fin n → Bool,
          (dfaProb n).weight A * (if χ = fun _ => true then (1 : ℝ) else 0) *
            ((n : ℝ) * l2NormSq (nuDist A χ r)) =
          if χ = fun _ => true then
            (dfaProb n).weight A * ((n : ℝ) * l2NormSq (nuDist A χ r)) else 0 := by
        intro χ; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      rw [ite_eq_left_iff.mpr fun hn => absurd (Finset.mem_univ _) hn]
    rw [hsum]
    have hnu_mu : nuDist A (fun _ => true) r = muDist A r := by
      funext y; unfold nuDist muDist
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      have hmat : matMB A (fun _ => true) = matP A := by
        funext u v; unfold matMB matP; simp
      rw [hmat]
    rw [hnu_mu]
  rw [← heq]
  refine le_trans h1 (add_le_add ?_ le_rfl)
  have hga : (1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * 1 = gammaAlpha := by
    unfold alphaTilt gammaAlpha; norm_num
  have h1a : (1 - alphaTilt + alphaTilt * 1) ^ 2 = 1 := by ring
  simp_rw [h1a, one_pow, one_mul, hga]
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), gammaAlpha ^ (m - j) =
      (1 - gammaAlpha ^ (m + 1)) / (1 - gammaAlpha) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, pow_one]
      have hne : (1 - gammaAlpha : ℝ) ≠ 0 := by unfold gammaAlpha; norm_num
      field_simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
      have hshift : ∑ j ∈ Finset.range (k + 1), gammaAlpha ^ (k + 1 - j) =
          gammaAlpha * ∑ j ∈ Finset.range (k + 1), gammaAlpha ^ (k - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
      rw [hshift, ih]
      have hne : (1 - gammaAlpha : ℝ) ≠ 0 := by unfold gammaAlpha; norm_num
      field_simp
      rw [pow_succ']; ring
  rw [hgeom r]

/-- One-step fresh-slot generalization of `extProb_fresh_hit_target_le`. -/
private lemma extProb_fresh_slot_hit_target_le {n : ℕ} [NeZero n]
    (c : Bool) (ws : List Bool) (S : Finset (Bool × Fin n)) (g : Bool × Fin n → Fin n)
    (V : Finset (Fin n)) (x z : Fin n)
    (hxV : x ∈ V) (hSV : ∀ p ∈ S, p.2 ∈ V) (hnotS : (c, x) ∉ S) :
    extProb S g (fun A =>
      (traceWalk A S V ((c :: ws).take ((c :: ws).length - 1)) x).2.2.1 = 0 ∧
      applyWord A (c :: ws) x = z) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [extProb_split_fresh S g (c, x) hnotS]
  cases ws with
  | nil =>
    have hterm : ∀ y : Fin n,
        extProb (insert (c, x) S) (Function.update g (c, x) y)
          (fun A => (traceWalk A S V ([c].take ([c].length - 1)) x).2.2.1 = 0 ∧ applyWord A [c] x = z) ≤
        if y = z then 1 else 0 := by
      intro y
      by_cases hy : y = z
      · simp only [hy, ↓reduceIte]; exact extProb_le_one _ _ _
      · simp only [hy, ↓reduceIte]
        rw [extProb_congr _ _ (E₂ := fun _ => False) fun A hA => by
          have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
          simp [applyWord_cons, applyWord_nil, hAy, hy]]
        classical
        simp [extProb]
    calc (∑ y : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => (traceWalk A S V ([c].take ([c].length - 1)) x).2.2.1 = 0 ∧ applyWord A [c] x = z)) / (n : ℝ)
        ≤ (∑ y : Fin n, if y = z then (1 : ℝ) else 0) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hterm y) hn_pos.le
      _ = 1 / (n : ℝ) := by simp
  | cons c' ws' =>
    have hterm : ∀ y : Fin n,
        extProb (insert (c, x) S) (Function.update g (c, x) y)
          (fun A => (traceWalk A S V ((c :: c' :: ws').take ((c :: c' :: ws').length - 1)) x).2.2.1 = 0 ∧
            applyWord A (c :: c' :: ws') x = z) ≤ 1 / (n : ℝ) := by
      intro y
      by_cases hy : y ∈ V
      · rw [extProb_congr _ _ (E₂ := fun _ => False) fun A hA => by
          have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
          have htake : (c :: c' :: ws').take ((c :: c' :: ws').length - 1) =
              c :: (c' :: ws').take ((c' :: ws').length - 1) := by simp [List.take_succ_cons]
          rw [htake]; simp [traceWalk, hnotS, hAy, hy]]
        classical
        have h0 : extProb (insert (c, x) S) (Function.update g (c, x) y) (fun _ => False) = 0 := by
          simp [extProb]
        rw [h0]; positivity
      · have hf' : FreshHead (insert (c, x) S) (insert y V) y := by
          refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
          · intro a hmem
            rcases Finset.mem_insert.mp hmem with heq | hS
            · exact hy ((Prod.mk.inj heq).2.symm ▸ hxV)
            · exact hy (hSV _ hS)
          · intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hS
            · exact Finset.mem_insert_of_mem hxV
            · exact Finset.mem_insert_of_mem (hSV p hS)
        rw [extProb_congr _ _
          (E₂ := fun A =>
            (traceWalk A (insert (c, x) S) (insert y V) ((c' :: ws').take ((c' :: ws').length - 1)) y).2.2.1 = 0 ∧
            applyWord A (c' :: ws') y = z)
          fun A hA => by
            have hAy : A c x = y := by have := hA (c, x) (Finset.mem_insert_self _ _); simpa using this
            have htake : (c :: c' :: ws').take ((c :: c' :: ws').length - 1) =
                c :: (c' :: ws').take ((c' :: ws').length - 1) := by simp [List.take_succ_cons]
            rw [htake]; simp only [traceWalk, hnotS, ↓reduceIte, hAy, hy, zero_add, applyWord_cons]]
        exact extProb_fresh_hit_target_le (c' :: ws') (insert (c, x) S)
          (Function.update g (c, x) y) (insert y V) y z (List.cons_ne_nil _ _) hf'
    calc (∑ y : Fin n, extProb (insert (c, x) S) (Function.update g (c, x) y)
            (fun A => (traceWalk A S V ((c :: c' :: ws').take ((c :: c' :: ws').length - 1)) x).2.2.1 = 0 ∧
              applyWord A (c :: c' :: ws') x = z)) / (n : ℝ)
        ≤ (∑ _y : Fin n, 1 / (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hterm y) hn_pos.le
      _ = 1 / (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hn_pos.ne']

/-- Out-degree `≤ 1` invariant for revealed slots in `S`. -/
private def OutDegLeOne {n : ℕ} (S : Finset (Bool × Fin n)) : Prop :=
  ∀ v : Fin n, ∀ c₁ c₂ : Bool, (c₁, v) ∈ S → (c₂, v) ∈ S → c₁ = c₂

private lemma traceWalk_coll_zero_outDegLeOne {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      FreshHead S V x → OutDegLeOne S → (traceWalk A S V w x).2.2.1 = 0 →
      OutDegLeOne (traceWalk A S V w x).1
  | [], _, _, _, _, hod, _ => hod
  | c :: ws, S, V, x, hf, hod, hc0 => by
    have hnotS : (c, x) ∉ S := hf.2.1 c
    simp only [traceWalk, hnotS, ↓reduceIte] at hc0 ⊢
    have hy : A c x ∉ V := by intro hmem; simp [hmem] at hc0
    simp only [hy, ↓reduceIte, zero_add] at hc0
    have hod' : OutDegLeOne (insert (c, x) S) := by
      intro v c₁ c₂ h1 h2
      rcases Finset.mem_insert.mp h1 with h1e | h1S <;>
        rcases Finset.mem_insert.mp h2 with h2e | h2S
      · exact ((Prod.mk.inj h1e).1.trans (Prod.mk.inj h2e).1.symm)
      · exact absurd ((Prod.mk.inj h1e).2 ▸ h2S) (hf.2.1 c₂)
      · exact absurd ((Prod.mk.inj h2e).2 ▸ h1S) (hf.2.1 c₁)
      · exact hod v c₁ c₂ h1S h2S
    exact traceWalk_coll_zero_outDegLeOne A ws (insert (c, x) S) (insert (A c x) V) (A c x)
      (freshHead_step hf c hy) hod' hc0

/-- Structural decomposition of a 1-collision walk `w` from `x`: either every vertex in `S₁` has
out-degree `≤ 1`, or there is a unique exit step `t₂ < w.length` from `V_c` into a fresh simple
tail of length `w.length - t₂ - 1` ending at `u_h`. -/
private lemma traceWalk_coll_one_split {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (x : Fin n),
      ClosedTrace A S V → FreshHead S V x → OutDegLeOne S →
      (traceWalk A S V w x).2.2.1 = 1 →
      OutDegLeOne (traceWalk A S V w x).1 ∨
      ∃ (t₂ : ℕ) (ht₂ : t₂ < w.length) (S_c : Finset (Bool × Fin n)) (V_c : Finset (Fin n)),
        let z := applyWord A (w.take t₂) x
        let c_exit := w[t₂]
        let y_exit := A c_exit z
        S ⊆ S_c ∧ V ⊆ V_c ∧
        ClosedTrace A S_c V_c ∧ OutDegLeOne S_c ∧
        z ∈ V_c ∧ (c_exit, z) ∉ S_c ∧ y_exit ∉ V_c ∧
        (∀ s (hs : s < t₂), (w[s]'(by omega), applyWord A (w.take s) x) ∈ S_c) ∧
        (∀ s ≤ t₂, applyWord A (w.take s) x ∈ V_c) ∧
        FreshHead (insert (c_exit, z) S_c) (insert y_exit V_c) y_exit ∧
        (traceWalk A (insert (c_exit, z) S_c) (insert y_exit V_c) (w.drop (t₂ + 1)) y_exit).2.2.1 = 0 ∧
        (traceWalk A S V w x).1 =
          (traceWalk A (insert (c_exit, z) S_c) (insert y_exit V_c) (w.drop (t₂ + 1)) y_exit).1 ∧
        (traceWalk A S V w x).2.1 =
          (traceWalk A (insert (c_exit, z) S_c) (insert y_exit V_c) (w.drop (t₂ + 1)) y_exit).2.1
  | [], _, _, _, _, _, _, hc1 => by simp [traceWalk] at hc1
  | c :: ws, S, V, x, hcl, hf, hod, hc1 => by
    have hnotS : (c, x) ∉ S := hf.2.1 c
    simp only [traceWalk, hnotS, ↓reduceIte] at hc1
    have hcl' : ClosedTrace A (insert (c, x) S) (insert (A c x) V) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hS
      · exact ⟨Finset.mem_insert_of_mem hf.1, Finset.mem_insert_self _ _⟩
      · exact ⟨Finset.mem_insert_of_mem (hcl p hS).1, Finset.mem_insert_of_mem (hcl p hS).2⟩
    have hod' : OutDegLeOne (insert (c, x) S) := by
      intro v c₁ c₂ h1 h2
      rcases Finset.mem_insert.mp h1 with h1e | h1S <;>
        rcases Finset.mem_insert.mp h2 with h2e | h2S
      · exact ((Prod.mk.inj h1e).1.trans (Prod.mk.inj h2e).1.symm)
      · exact absurd ((Prod.mk.inj h1e).2 ▸ h2S) (hf.2.1 c₂)
      · exact absurd ((Prod.mk.inj h2e).2 ▸ h1S) (hf.2.1 c₁)
      · exact hod v c₁ c₂ h1S h2S
    by_cases hy : A c x ∈ V
    · simp only [hy, ↓reduceIte] at hc1
      have hc_rem : (traceWalk A (insert (c, x) S) (insert (A c x) V) ws (A c x)).2.2.1 = 0 := by omega
      have hpost : ∀ (u : List Bool) (Sc : Finset (Bool × Fin n)) (Vc : Finset (Fin n)) (v : Fin n),
          ClosedTrace A Sc Vc → OutDegLeOne Sc → v ∈ Vc →
          (traceWalk A Sc Vc u v).2.2.1 = 0 →
          OutDegLeOne (traceWalk A Sc Vc u v).1 ∨
          ∃ (m : ℕ) (hm : m < u.length),
            let z := applyWord A (u.take m) v
            let ce := u[m]
            let ye := A ce z
            z ∈ Vc ∧ (ce, z) ∉ Sc ∧ ye ∉ Vc ∧
            (∀ s (hs : s < m), (u[s]'(by omega), applyWord A (u.take s) v) ∈ Sc) ∧
            (∀ s ≤ m, applyWord A (u.take s) v ∈ Vc) ∧
            FreshHead (insert (ce, z) Sc) (insert ye Vc) ye ∧
            (traceWalk A (insert (ce, z) Sc) (insert ye Vc) (u.drop (m + 1)) ye).2.2.1 = 0 ∧
            (traceWalk A Sc Vc u v).1 =
              (traceWalk A (insert (ce, z) Sc) (insert ye Vc) (u.drop (m + 1)) ye).1 ∧
            (traceWalk A Sc Vc u v).2.1 =
              (traceWalk A (insert (ce, z) Sc) (insert ye Vc) (u.drop (m + 1)) ye).2.1 := by
        intro u
        induction u with
        | nil => intro Sc Vc v _ hodc _ _; exact Or.inl hodc
        | cons a us ih =>
          intro Sc Vc v hclc hodc hv hc0
          by_cases hp : (a, v) ∈ Sc
          · simp only [traceWalk, hp, ↓reduceIte] at hc0 ⊢
            rcases ih Sc Vc (A a v) hclc hodc (hclc (a, v) hp).2 hc0 with hod_end | ⟨m, hm, hrest⟩
            · exact Or.inl hod_end
            · refine Or.inr ⟨m + 1, by simp only [List.length_cons]; omega, ?_⟩
              rcases hrest with ⟨hz, hce, hye, hpreS, hpreV, hfh_e, hctail, hSeq, hVeq⟩
              refine ⟨by simpa [List.take_succ_cons, applyWord_cons] using hz,
                by simpa [List.take_succ_cons, applyWord_cons] using hce,
                by simpa [List.take_succ_cons, applyWord_cons] using hye,
                ?_, ?_,
                by simpa [List.take_succ_cons, applyWord_cons] using hfh_e,
                by simpa [List.take_succ_cons, List.drop_succ_cons, applyWord_cons] using hctail,
                by simpa [List.take_succ_cons, List.drop_succ_cons, applyWord_cons] using hSeq,
                by simpa [List.take_succ_cons, List.drop_succ_cons, applyWord_cons] using hVeq⟩
              · intro s hs
                cases s with
                | zero => simpa [List.take_zero, applyWord_nil] using hp
                | succ s' => simpa [List.take_succ_cons, applyWord_cons] using hpreS s' (by omega)
              · intro s hs
                cases s with
                | zero => simpa [List.take_zero, applyWord_nil] using hv
                | succ s' => simpa [List.take_succ_cons, applyWord_cons] using hpreV s' (by omega)
          · simp only [traceWalk, hp, ↓reduceIte] at hc0
            have hye : A a v ∉ Vc := by intro hmem; simp [hmem] at hc0
            simp only [hye, ↓reduceIte, zero_add] at hc0
            have hfh_e : FreshHead (insert (a, v) Sc) (insert (A a v) Vc) (A a v) := by
              refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
              · intro b hmem
                rcases Finset.mem_insert.mp hmem with heq | hS
                · exact hye ((Prod.mk.inj heq).2.symm ▸ hv)
                · exact hye (hclc _ hS).1
              · intro p hp'
                rcases Finset.mem_insert.mp hp' with rfl | hS
                · exact Finset.mem_insert_of_mem hv
                · exact Finset.mem_insert_of_mem (hclc p hS).1
            refine Or.inr ⟨0, by simp, hv, hp, hye, fun s hs => by omega,
              fun s hs => by
                have hs0 : s = 0 := by omega
                rw [hs0, List.take_zero, applyWord_nil]; exact hv,
              hfh_e, hc0, by simp [traceWalk, hp], by simp [traceWalk, hp]⟩
      rcases hpost ws (insert (c, x) S) (insert (A c x) V) (A c x) hcl' hod'
          (Finset.mem_insert_self _ _) hc_rem with hod_end | ⟨m, hm, hrest⟩
      · left; simpa [traceWalk, hnotS] using hod_end
      · right
        rcases hrest with ⟨hz, hce, hye, hpreS, hpreV, hfh_e, hctail, hSeq, hVeq⟩
        refine ⟨m + 1, by simp only [List.length_cons]; omega, insert (c, x) S, insert (A c x) V,
          Finset.subset_insert _ _, Finset.subset_insert _ _, hcl', hod',
          by simpa [List.take_succ_cons, applyWord_cons] using hz,
          by simpa [List.take_succ_cons, applyWord_cons] using hce,
          by simpa [List.take_succ_cons, applyWord_cons] using hye,
          ?_, ?_,
          by simpa [List.take_succ_cons, applyWord_cons] using hfh_e,
          by simpa [List.take_succ_cons, List.drop_succ_cons, applyWord_cons] using hctail,
          by simpa [traceWalk, hnotS, List.take_succ_cons, List.drop_succ_cons, applyWord_cons] using hSeq,
          by simpa [traceWalk, hnotS, List.take_succ_cons, List.drop_succ_cons, applyWord_cons] using hVeq⟩
        · intro s hs
          cases s with
          | zero => simp [List.take_zero, applyWord_nil]
          | succ s' => simpa [List.take_succ_cons, applyWord_cons] using hpreS s' (by omega)
        · intro s hs
          cases s with
          | zero => simp [List.take_zero, applyWord_nil, Finset.mem_insert_of_mem hf.1]
          | succ s' => simpa [List.take_succ_cons, applyWord_cons] using hpreV s' (by omega)
    · simp only [hy, ↓reduceIte, zero_add] at hc1
      rcases traceWalk_coll_one_split A ws (insert (c, x) S) (insert (A c x) V) (A c x)
          hcl' (freshHead_step hf c hy) hod' hc1 with hod_end | ⟨t₂, ht₂, Sc, Vc, hrest⟩
      · left; simpa [traceWalk, hnotS] using hod_end
      · right
        rcases hrest with ⟨hSsub, hVsub, hclc, hodc, hz, hce, hye, hpreS, hpreV, hfh_e, hctail, hSeq, hVeq⟩
        refine ⟨t₂ + 1, by simp only [List.length_cons]; omega, Sc, Vc,
          Finset.Subset.trans (Finset.subset_insert _ _) hSsub,
          Finset.Subset.trans (Finset.subset_insert _ _) hVsub,
          hclc, hodc,
          by simpa [List.take_succ_cons, applyWord_cons] using hz,
          by simpa [List.take_succ_cons, applyWord_cons] using hce,
          by simpa [List.take_succ_cons, applyWord_cons] using hye,
          ?_, ?_,
          by simpa [List.take_succ_cons, applyWord_cons] using hfh_e,
          by simpa [List.take_succ_cons, List.drop_succ_cons, applyWord_cons] using hctail,
          by simpa [traceWalk, hnotS, List.take_succ_cons, List.drop_succ_cons, applyWord_cons] using hSeq,
          by simpa [traceWalk, hnotS, List.take_succ_cons, List.drop_succ_cons, applyWord_cons] using hVeq⟩
        · intro s hs
          cases s with
          | zero => exact hSsub (Finset.mem_insert_self _ _)
          | succ s' => simpa [List.take_succ_cons, applyWord_cons] using hpreS s' (by omega)
        · intro s hs
          cases s with
          | zero => exact hVsub (Finset.mem_insert_of_mem hf.1)
          | succ s' => simpa [List.take_succ_cons, applyWord_cons] using hpreV s' (by omega)

/-- On a fresh simple tail `u` starting at `y` with `FreshHead S₀ V₀ y`, any `AllInSlots` walk
inside `(traceWalk A S₀ V₀ u y).1` starting at `applyWord A (u.take i) y` has length `≤ u.length - i`. -/
private lemma allInSlots_fresh_tail_len_le {n : ℕ} (A : BinaryDFA n) (S₀ : Finset (Bool × Fin n))
    (V₀ : Finset (Fin n)) (u : List Bool) (y : Fin n)
    (hf : FreshHead S₀ V₀ y) (hc0 : (traceWalk A S₀ V₀ u y).2.2.1 = 0) :
    ∀ (v : List Bool) (i : ℕ), i ≤ u.length →
      AllInSlots A (traceWalk A S₀ V₀ u y).1 v (applyWord A (u.take i) y) →
      i + v.length ≤ u.length ∧
      applyWord A v (applyWord A (u.take i) y) = applyWord A (u.take (i + v.length)) y
  | [], i, hi, _ => ⟨by omega, by simp⟩
  | a :: vs, i, hi, ⟨hp, hvs⟩ => by
    by_cases hlt : i < u.length
    · have hsplit : u = u.take i ++ u[i] :: u.drop (i + 1) := by
        conv_lhs => rw [← List.take_append_drop i u]
        congr 1; exact (List.cons_getElem_drop_succ (h := hlt)).symm
      have hc0' := hc0
      have hp' : (a, applyWord A (u.take i) y) ∈
          (traceWalk A S₀ V₀ (u.take i ++ u[i] :: u.drop (i + 1)) y).1 := by rwa [← hsplit]
      rw [hsplit, traceWalk_append] at hc0'
      rw [traceWalk_append] at hp'
      dsimp only at hc0' hp'
      have hc_pre : (traceWalk A S₀ V₀ (u.take i) y).2.2.1 = 0 := by omega
      have hc_suf : (traceWalk A (traceWalk A S₀ V₀ (u.take i) y).1
          (traceWalk A S₀ V₀ (u.take i) y).2.1 (u[i] :: u.drop (i + 1))
          (traceWalk A S₀ V₀ (u.take i) y).2.2.2).2.2.1 = 0 := by omega
      rw [traceWalk_end] at hc_suf hp'
      have hfh_i := traceWalk_coll_zero_freshHead A (u.take i) S₀ V₀ y hf hc_pre
      have hnotS : (u[i], applyWord A (u.take i) y) ∉ (traceWalk A S₀ V₀ (u.take i) y).1 :=
        hfh_i.2.1 u[i]
      simp only [traceWalk, hnotS, ↓reduceIte] at hc_suf hp'
      have hy : A u[i] (applyWord A (u.take i) y) ∉ (traceWalk A S₀ V₀ (u.take i) y).2.1 := by
        intro hmem; simp [hmem] at hc_suf
      simp only [hy, ↓reduceIte, zero_add] at hc_suf
      have ha_eq : a = u[i] := by
        by_contra hne
        rcases traceWalk_coll_zero_new_slots_not_mem A (u.drop (i + 1))
            (insert (u[i], applyWord A (u.take i) y) (traceWalk A S₀ V₀ (u.take i) y).1)
            (insert (A u[i] (applyWord A (u.take i) y)) (traceWalk A S₀ V₀ (u.take i) y).2.1)
            (A u[i] (applyWord A (u.take i) y)) (freshHead_step hfh_i u[i] hy) hc_suf
            (a, applyWord A (u.take i) y) hp' with hS' | hpy | hnotV'
        · rcases Finset.mem_insert.mp hS' with heq | hS
          · exact hne (Prod.mk.inj heq).1
          · exact hfh_i.2.1 a hS
        · exact hy (hpy.symm ▸ hfh_i.1)
        · exact hnotV' (Finset.mem_insert_of_mem hfh_i.1)
      subst ha_eq
      have hstep : A u[i] (applyWord A (u.take i) y) = applyWord A (u.take (i + 1)) y := by
        rw [List.take_succ_eq_append_getElem hlt, applyWord_append, applyWord_cons, applyWord_nil]
      rw [hstep] at hvs
      rcases allInSlots_fresh_tail_len_le A S₀ V₀ u y hf hc0 vs (i + 1) (by omega) hvs with ⟨hle, hend⟩
      exact ⟨by simp only [List.length_cons]; omega,
        by rw [applyWord_cons, hstep, hend, List.length_cons, show i + 1 + vs.length = i + (vs.length + 1) by omega]⟩
    · have hieq : i = u.length := by omega
      subst hieq
      rw [List.take_length] at hp
      have hfh_end := traceWalk_coll_zero_freshHead A u S₀ V₀ y hf hc0
      exact absurd hp (hfh_end.2.1 a)

/-- From any vertex in `V_c`, any `AllInSlots` walk inside `S₁ = S_c ∪ {(c_exit, z)} ∪ S_tail`
that ends at `applyWord A u y_exit ∉ V_c` must have length `≥ u.length + 1`. -/
private lemma allInSlots_from_Vc_dist_ge {n : ℕ} (A : BinaryDFA n)
    (Sc : Finset (Bool × Fin n)) (Vc : Finset (Fin n)) (z : Fin n) (ce : Bool) (u : List Bool)
    (hclc : ClosedTrace A Sc Vc) (hye : A ce z ∉ Vc)
    (hfh_e : FreshHead (insert (ce, z) Sc) (insert (A ce z) Vc) (A ce z))
    (hctail : (traceWalk A (insert (ce, z) Sc) (insert (A ce z) Vc) u (A ce z)).2.2.1 = 0) :
    ∀ (v : List Bool) (q : Fin n), q ∈ Vc →
      AllInSlots A (traceWalk A (insert (ce, z) Sc) (insert (A ce z) Vc) u (A ce z)).1 v q →
      applyWord A v q = applyWord A u (A ce z) →
      u.length + 1 ≤ v.length
  | [], q, hq, _, hend => by
    exfalso
    rw [applyWord_nil] at hend
    cases u with
    | nil => rw [applyWord_nil] at hend; exact hye (hend ▸ hq)
    | cons a us =>
      have hnot := traceWalk_coll_zero_not_mem A (a :: us) (insert (ce, z) Sc) (insert (A ce z) Vc)
        (A ce z) (List.cons_ne_nil _ _) hfh_e hctail
      exact hnot (Finset.mem_insert_of_mem (hend ▸ hq))
  | a :: vs, q, hq, ⟨hp, hvs⟩, hend => by
    have hnot_new : (a, q) ∈ insert (ce, z) Sc := by
      rcases traceWalk_coll_zero_new_slots_not_mem A u (insert (ce, z) Sc) (insert (A ce z) Vc)
          (A ce z) hfh_e hctail (a, q) hp with hS | hpy | hnotV
      · exact hS
      · exact absurd (hpy ▸ hq) hye
      · exact absurd (Finset.mem_insert_of_mem hq) hnotV
    rcases Finset.mem_insert.mp hnot_new with heq | hSc
    · have ha : a = ce := (Prod.mk.inj heq).1
      have hqz : q = z := (Prod.mk.inj heq).2
      subst ha; subst hqz
      rw [applyWord_cons] at hend
      have htail := allInSlots_fresh_tail_len_le A (insert (a, q) Sc) (insert (A a q) Vc)
        u (A a q) hfh_e hctail vs 0 (Nat.zero_le _) (by simpa using hvs)
      have hend' : applyWord A (u.take vs.length) (A a q) = applyWord A (u.take u.length) (A a q) := by
        simpa [List.take_length] using htail.2.symm.trans hend
      have hlen_eq := traceWalk_coll_zero_applyWord_inj A u (insert (a, q) Sc) (insert (A a q) Vc)
        (A a q) hfh_e hctail vs.length u.length (by omega) le_rfl hend'
      simp only [List.length_cons]; omega
    · rw [applyWord_cons] at hend
      have hih := allInSlots_from_Vc_dist_ge A Sc Vc z ce u hclc hye hfh_e hctail vs (A a q)
        (hclc (a, q) hSc).2 hvs hend
      simp only [List.length_cons]; omega

/-- Deterministic lemma: for `w₁ ≠ w₂` (`k = lcp(w₁, w₂) < h`), if `c₁ ≤ 1` and `c₂ = 0`,
then the two walks from `x` cannot end at the same vertex. -/
private lemma traceWalk_R2_coll_le_one_no_merge {n : ℕ} (A : BinaryDFA n) {h : ℕ}
    (x : Fin n) (w₁ w₂ : Fin h → Bool) (hne : w₁ ≠ w₂) :
    let k := lcpFin w₁ w₂
    let r1 := traceWalk A ∅ {x} (List.ofFn w₁) x
    let u_k := applyWord A ((List.ofFn w₁).take k) x
    let r2 := traceWalk A r1.1 r1.2.1 ((List.ofFn w₂).drop k) u_k
    r1.2.2.1 ≤ 1 → r2.2.2.1 = 0 →
    applyWord A (List.ofFn w₁) x ≠ applyWord A (List.ofFn w₂) x := by
  intro k r1 u_k r2 hc1_le hc2_0 hend
  have hk_lt : k < h := by
    have hle := lcpFin_le w₁ w₂
    have hne_eq : lcpFin w₁ w₂ ≠ h := fun heq => hne ((lcpFin_eq_iff w₁ w₂).mp heq)
    omega
  have hlen1 : (List.ofFn w₁).length = h := List.length_ofFn
  have hlen2 : (List.ofFn w₂).length = h := List.length_ofFn
  have htake_eq : (List.ofFn w₁).take k = (List.ofFn w₂).take k := list_ofFn_take_lcpFin w₁ w₂
  have hw2_end : applyWord A ((List.ofFn w₂).drop k) u_k = applyWord A (List.ofFn w₂) x := by
    dsimp only [u_k]
    rw [htake_eq, ← applyWord_append, List.take_append_drop]
  have hcl1 : ClosedTrace A r1.1 r1.2.1 :=
    traceWalk_closedTrace A (List.ofFn w₁) ∅ {x} x (by intro p hp; simp at hp) (Finset.mem_singleton_self x)
  have hu_h_mem : applyWord A (List.ofFn w₁) x ∈ r1.2.1 :=
    traceWalk_end_mem_V A (List.ofFn w₁) ∅ {x} x (by intro p hp; simp at hp) (Finset.mem_singleton_self x)
  have huk_mem : u_k ∈ r1.2.1 := by
    have hsplit : List.ofFn w₁ = (List.ofFn w₁).take k ++ (List.ofFn w₁).drop k :=
      (List.take_append_drop _ _).symm
    have hsub := traceWalk_subset_V A
      (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).1
      (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.1
      ((List.ofFn w₁).drop k) (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.2.2
    have hr1_V : r1.2.1 = (traceWalk A
        (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).1
        (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.1
        ((List.ofFn w₁).drop k) (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.2.2).2.1 := by
      dsimp only [r1]; conv_lhs => rw [hsplit]; rw [traceWalk_append]
    rw [hr1_V]
    exact hsub (traceWalk_end_mem_V A ((List.ofFn w₁).take k) ∅ {x} x
      (by intro p hp; simp at hp) (Finset.mem_singleton_self x))
  have hall2 : AllInSlots A r1.1 ((List.ofFn w₂).drop k) u_k :=
    traceWalk_coll_zero_allInSlots A ((List.ofFn w₂).drop k) r1.1 r1.2.1 u_k
      hcl1 huk_mem hc2_0 (by rw [hw2_end, ← hend]; exact hu_h_mem)
  have hdrop2 : (List.ofFn w₂).drop k = (List.ofFn w₂)[k]'(by omega) :: (List.ofFn w₂).drop (k + 1) :=
    (List.cons_getElem_drop_succ (h := by omega)).symm
  have hdiff_k : (List.ofFn w₁)[k]'(by omega) ≠ (List.ofFn w₂)[k]'(by omega) := by
    simp only [List.getElem_ofFn]
    -- Prove w₁ ⟨k, hk_lt⟩ ≠ w₂ ⟨k, hk_lt⟩ by induction on h
    have hne_k : ∀ {m : ℕ} (a b : Fin m → Bool) (hm : lcpFin a b < m),
        a ⟨lcpFin a b, hm⟩ ≠ b ⟨lcpFin a b, hm⟩ := by
      intro m
      induction m with
      | zero => intro a b hm; omega
      | succ m ih =>
        intro a b hm
        by_cases h0 : a 0 = b 0
        · have hlcp : lcpFin a b = 1 + lcpFin (fun i => a i.succ) (fun i => b i.succ) := by
            change (if a 0 = b 0 then _ else _) = _; simp [h0]
          have hm' : lcpFin (fun i => a i.succ) (fun i => b i.succ) < m := by omega
          have hrec := ih (fun i => a i.succ) (fun i => b i.succ) hm'
          have hfin : (⟨lcpFin a b, hm⟩ : Fin (m + 1)) =
              (⟨lcpFin (fun i => a i.succ) (fun i => b i.succ), hm'⟩ : Fin m).succ := by
            ext; simp [hlcp]; omega
          rw [hfin]; exact hrec
        · have hlcp : lcpFin a b = 0 := by
            change (if a 0 = b 0 then _ else 0) = 0; simp [h0]
          have hfin : (⟨lcpFin a b, hm⟩ : Fin (m + 1)) = 0 := by ext; simp [hlcp]
          rw [hfin]; exact h0
    exact hne_k w₁ w₂ hk_lt
  rw [hdrop2] at hall2
  rcases hall2 with ⟨hc2_in_r1, hall2_tail⟩
  have hfh0 : FreshHead (∅ : Finset (Bool × Fin n)) {x} x :=
    ⟨Finset.mem_singleton_self x, by simp, by simp⟩
  have hod0 : OutDegLeOne (∅ : Finset (Bool × Fin n)) := by intro v c₁ c₂ h1; simp at h1
  have hcl0 : ClosedTrace A (∅ : Finset (Bool × Fin n)) {x} := by intro p hp; simp at hp
  by_cases hc1_0 : r1.2.2.1 = 0
  · rcases traceWalk_coll_zero_slot_eq A (List.ofFn w₁) x hc1_0 k (by omega)
        ((List.ofFn w₂)[k]'(by omega)) hc2_in_r1 with ⟨_, heq⟩
    exact hdiff_k heq.symm
  · have hc1_1 : r1.2.2.1 = 1 := by omega
    -- Also (w₁[k], u_k) ∈ r1.1
    have hc1_in_r1 : ((List.ofFn w₁)[k]'(by omega), u_k) ∈ r1.1 := by
      have hsplit : List.ofFn w₁ = (List.ofFn w₁).take k ++
          ((List.ofFn w₁)[k]'(by omega) :: (List.ofFn w₁).drop (k + 1)) := by
        conv_lhs => rw [← List.take_append_drop k (List.ofFn w₁)]
        congr 1; exact (List.cons_getElem_drop_succ (h := by omega)).symm
      have hr1_S : r1.1 = (traceWalk A (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).1
          (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.1
          ((List.ofFn w₁)[k]'(by omega) :: (List.ofFn w₁).drop (k + 1)) u_k).1 := by
        dsimp only [r1, u_k]; conv_lhs => rw [hsplit]; rw [traceWalk_append, traceWalk_end]
      rw [hr1_S]
      by_cases hp : ((List.ofFn w₁)[k]'(by omega), u_k) ∈ (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).1
      · simp only [traceWalk, hp, ↓reduceIte]
        exact traceWalk_subset_S A _ _ _ _ hp
      · simp only [traceWalk, hp, ↓reduceIte]
        exact traceWalk_subset_S A _ _ _ _ (Finset.mem_insert_self _ _)
    rcases traceWalk_coll_one_split A (List.ofFn w₁) ∅ {x} x hcl0 hfh0 hod0 hc1_1 with
      hod1 | ⟨t₂, ht₂, Sc, Vc, hSsub, hVsub, hclc, hodc, hz, hce, hye, hpreS, hpreV, hfh_e, hctail, hSeq, hVeq⟩
    · exact hdiff_k (hod1 u_k _ _ hc1_in_r1 hc2_in_r1)
    · set z := applyWord A ((List.ofFn w₁).take t₂) x
      set ce := (List.ofFn w₁)[t₂]'ht₂
      set ye := A ce z
      set u := (List.ofFn w₁).drop (t₂ + 1)
      -- Every vertex with out-degree 2 in r1.1 must be z!
      have huk_eq_z : u_k = z := by
        by_contra hne_z
        by_cases huk_Vc : u_k ∈ Vc
        · have hin_Sc : ∀ a : Bool, (a, u_k) ∈ r1.1 → (a, u_k) ∈ Sc := by
            intro a ha
            rw [hSeq] at ha
            rcases traceWalk_coll_zero_new_slots_not_mem A u (insert (ce, z) Sc) (insert ye Vc) ye
                hfh_e hctail (a, u_k) ha with hS | hpy | hnotV
            · rcases Finset.mem_insert.mp hS with heq | hSc
              · exact absurd (Prod.mk.inj heq).2 hne_z
              · exact hSc
            · exact absurd (hpy ▸ huk_Vc) hye
            · exact absurd (Finset.mem_insert_of_mem huk_Vc) hnotV
          exact hdiff_k (hodc u_k _ _ (hin_Sc _ hc1_in_r1) (hin_Sc _ hc2_in_r1))
        · have hnot_in_base : ∀ a : Bool, (a, u_k) ∉ insert (ce, z) Sc := by
            intro a ha
            rcases Finset.mem_insert.mp ha with heq | hSc
            · exact huk_Vc ((Prod.mk.inj heq).2 ▸ hz)
            · exact huk_Vc (hclc (a, u_k) hSc).1
          -- Since both (w₁[k], u_k) and (w₂[k], u_k) are in r1.1 = (traceWalk ... u ye).1 and not in insert (ce, z) Sc,
          -- prove generally that fresh tail adds at most 1 slot per vertex!
          have hfresh_od : ∀ (ws : List Bool) (S' : Finset (Bool × Fin n)) (V' : Finset (Fin n)) (y' : Fin n),
              FreshHead S' V' y' → (traceWalk A S' V' ws y').2.2.1 = 0 →
              ∀ v a₁ a₂, (a₁, v) ∉ S' → (a₂, v) ∉ S' →
                (a₁, v) ∈ (traceWalk A S' V' ws y').1 → (a₂, v) ∈ (traceWalk A S' V' ws y').1 → a₁ = a₂ := by
            intro ws
            induction ws with
            | nil => intro S' _ _ _ _ _ v a₁ a₂ h1 _ h1'; exact absurd h1' h1
            | cons b bs ih =>
              intro S' V' y' hf' hc0' v a₁ a₂ h1 h2 h1' h2'
              have hnb : (b, y') ∉ S' := hf'.2.1 b
              simp only [traceWalk, hnb, ↓reduceIte] at hc0' h1' h2'
              have hy' : A b y' ∉ V' := by intro hmem; simp [hmem] at hc0'
              simp only [hy', ↓reduceIte, zero_add] at hc0'
              by_cases hvy : v = y'
              · subst hvy
                have hnot_new' : ∀ a, (a, v) ∈ (traceWalk A (insert (b, v) S') (insert (A b v) V') bs (A b v)).1 →
                    (a, v) ∈ insert (b, v) S' := by
                  intro a ha
                  rcases traceWalk_coll_zero_new_slots_not_mem A bs (insert (b, v) S') (insert (A b v) V')
                      (A b v) (freshHead_step hf' b hy') hc0' (a, v) ha with hS | hpy | hnotV
                  · exact hS
                  · exact absurd (hpy ▸ hf'.1) hy'
                  · exact absurd (Finset.mem_insert_of_mem hf'.1) hnotV
                have hb1 : a₁ = b := by
                  rcases Finset.mem_insert.mp (hnot_new' a₁ h1') with heq | hS
                  · exact (Prod.mk.inj heq).1
                  · exact absurd hS h1
                have hb2 : a₂ = b := by
                  rcases Finset.mem_insert.mp (hnot_new' a₂ h2') with heq | hS
                  · exact (Prod.mk.inj heq).1
                  · exact absurd hS h2
                exact hb1.trans hb2.symm
              · refine ih (insert (b, y') S') (insert (A b y') V') (A b y') (freshHead_step hf' b hy') hc0'
                  v a₁ a₂ ?_ ?_ h1' h2'
                · intro hmem; rcases Finset.mem_insert.mp hmem with heq | hS
                  · exact hvy (Prod.mk.inj heq).2
                  · exact h1 hS
                · intro hmem; rcases Finset.mem_insert.mp hmem with heq | hS
                  · exact hvy (Prod.mk.inj heq).2
                  · exact h2 hS
          exact hdiff_k (hfresh_od u (insert (ce, z) Sc) (insert ye Vc) ye hfh_e hctail
            u_k _ _ (hnot_in_base _) (hnot_in_base _) (hSeq ▸ hc1_in_r1) (hSeq ▸ hc2_in_r1))
      -- Since u_k = z ∈ Vc, we must have k ≤ t₂
      have hk_le_t2 : k ≤ t₂ := by
        by_contra hgt
        have hsub : k - (t₂ + 1) ≤ u.length := by simp only [u, List.length_drop, hlen1]; omega
        have huk_tail : u_k = applyWord A (u.take (k - (t₂ + 1))) ye := by
          dsimp only [u_k, u, ye, ce, z]
          have htake_split : (List.ofFn w₁).take k =
              ((List.ofFn w₁).take t₂ ++ [(List.ofFn w₁)[t₂]'ht₂]) ++
                ((List.ofFn w₁).drop (t₂ + 1)).take (k - (t₂ + 1)) := by
            refine List.ext_getElem ?_ ?_
            · simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton, hlen1]
              omega
            · intro i hi1 hi2
              simp only [List.length_take, hlen1] at hi1
              by_cases hi_t2 : i < t₂
              · rw [List.getElem_append_left (by simp [List.length_take, hlen1]; omega),
                  List.getElem_append_left (by simp [List.length_take, hlen1]; omega)]
                simp [List.getElem_take]
              · by_cases hi_eq : i = t₂
                · subst hi_eq
                  rw [List.getElem_append_left (by simp [List.length_take, hlen1]; omega),
                    List.getElem_append_right (by simp [List.length_take, hlen1])]
                  simp [List.getElem_take, List.length_take, hlen1]
                · rw [List.getElem_append_right (by simp [List.length_take, hlen1]; omega)]
                  simp only [List.getElem_take, List.getElem_drop, List.length_append,
                    List.length_take, List.length_singleton, hlen1]
                  congr 1; omega
          rw [htake_split, applyWord_append, applyWord_append, applyWord_cons, applyWord_nil]
        cases hdiff : k - (t₂ + 1) with
        | zero =>
          rw [hdiff, List.take_zero, applyWord_nil] at huk_tail
          exact hye (huk_tail ▸ huk_eq_z ▸ hz)
        | succ m =>
          have hne_nil : u.take (m + 1) ≠ [] := by
            intro hnil
            have hlen : (u.take (m + 1)).length = 0 := by rw [hnil]; rfl
            simp only [List.length_take, u, List.length_drop, hlen1] at hlen; omega
          have hctake : (traceWalk A (insert (ce, z) Sc) (insert ye Vc) (u.take (m + 1)) ye).2.2.1 = 0 := by
            have h1 := hctail
            conv_lhs at h1 => rw [← List.take_append_drop (m + 1) u]
            rw [traceWalk_append] at h1; dsimp only at h1; omega
          have hnot := traceWalk_coll_zero_not_mem A (u.take (m + 1)) (insert (ce, z) Sc) (insert ye Vc)
            ye hne_nil hfh_e hctake
          rw [hdiff] at huk_tail
          exact hnot (Finset.mem_insert_of_mem (huk_tail ▸ huk_eq_z ▸ hz))
      -- Also applyWord A (List.ofFn w₁) x = applyWord A u ye
      have hu_end : applyWord A (List.ofFn w₁) x = applyWord A u ye := by
        dsimp only [u, ye, ce, z]
        have hsp : List.ofFn w₁ = (List.ofFn w₁).take t₂ ++
            ((List.ofFn w₁)[t₂]'ht₂ :: (List.ofFn w₁).drop (t₂ + 1)) := by
          conv_lhs => rw [← List.take_append_drop t₂ (List.ofFn w₁)]
          congr 1; exact (List.cons_getElem_drop_succ (h := ht₂)).symm
        conv_lhs => rw [hsp]
        rw [applyWord_append, applyWord_cons]
      have hlen_u : u.length = h - t₂ - 1 := by simp only [u, List.length_drop, hlen1]; omega
      have hlen_tail2 : ((List.ofFn w₂).drop (k + 1)).length = h - k - 1 := by
        simp only [List.length_drop, hlen2]; omega
      by_cases hkt2 : k = t₂
      · -- Case k = t₂: w₁[t₂] = ce, so w₂[k] ≠ ce, hence (w₂[k], z) ∈ Sc, so A w₂[k] z ∈ Vc!
        have hc2_ne_ce : (List.ofFn w₂)[k]'(by omega) ≠ ce := by
          intro heq; apply hdiff_k; subst hkt2; exact heq.symm
        have hc2_in_Sc : ((List.ofFn w₂)[k]'(by omega), z) ∈ Sc := by
          have ha := hc2_in_r1; rw [huk_eq_z, hSeq] at ha
          rcases traceWalk_coll_zero_new_slots_not_mem A u (insert (ce, z) Sc) (insert ye Vc) ye
              hfh_e hctail _ ha with hS | hpy | hnotV
          · rcases Finset.mem_insert.mp hS with heq | hSc
            · exact absurd (Prod.mk.inj heq).1 hc2_ne_ce
            · exact hSc
          · exact absurd (hpy ▸ hz) hye
          · exact absurd (Finset.mem_insert_of_mem hz) hnotV
        have hstep_Vc : A ((List.ofFn w₂)[k]'(by omega)) z ∈ Vc := (hclc _ hc2_in_Sc).2
        have hall_tail' : AllInSlots A (traceWalk A (insert (ce, z) Sc) (insert ye Vc) u ye).1
            ((List.ofFn w₂).drop (k + 1)) (A ((List.ofFn w₂)[k]'(by omega)) z) := by
          rw [← hSeq, ← huk_eq_z]; exact hall2_tail
        have hend_tail' : applyWord A ((List.ofFn w₂).drop (k + 1)) (A ((List.ofFn w₂)[k]'(by omega)) z) =
            applyWord A u ye := by
          rw [← huk_eq_z, ← applyWord_cons, ← hdrop2, hw2_end, ← hend, hu_end]
        have hdist := allInSlots_from_Vc_dist_ge A Sc Vc z ce u hclc hye hfh_e hctail
          ((List.ofFn w₂).drop (k + 1)) (A ((List.ofFn w₂)[k]'(by omega)) z) hstep_Vc hall_tail' hend_tail'
        omega
      · -- Case k < t₂: (w₁[k], z) ∈ Sc, so (w₂[k], z) ∉ Sc, hence w₂[k] = ce and A w₂[k] z = ye!
        have hc1_in_Sc : ((List.ofFn w₁)[k]'(by omega), z) ∈ Sc := by
          rw [← huk_eq_z]; exact hpreS k (by omega)
        have hc2_eq_ce : (List.ofFn w₂)[k]'(by omega) = ce := by
          have ha := hc2_in_r1; rw [huk_eq_z, hSeq] at ha
          rcases traceWalk_coll_zero_new_slots_not_mem A u (insert (ce, z) Sc) (insert ye Vc) ye
              hfh_e hctail _ ha with hS | hpy | hnotV
          · rcases Finset.mem_insert.mp hS with heq | hSc
            · exact (Prod.mk.inj heq).1
            · exact absurd (hodc z _ _ hc1_in_Sc hSc) hdiff_k
          · exact absurd (hpy ▸ hz) hye
          · exact absurd (Finset.mem_insert_of_mem hz) hnotV
        have hall_tail' : AllInSlots A (traceWalk A (insert (ce, z) Sc) (insert ye Vc) u ye).1
            ((List.ofFn w₂).drop (k + 1)) ye := by
          rw [← hSeq]; dsimp only [ye]; rw [← hc2_eq_ce, ← huk_eq_z]; exact hall2_tail
        have hlen_bd := (allInSlots_fresh_tail_len_le A (insert (ce, z) Sc) (insert ye Vc) u ye
          hfh_e hctail ((List.ofFn w₂).drop (k + 1)) 0 (Nat.zero_le _) (by simpa using hall_tail')).1
        omega

/-- Deterministic lemma for `(c₁, c₂) = (0, 1)` in `expect_R2_le`: when `w₁ ≠ w₂` (`k = lcp`),
`c₁ = 0`, `c₂ = 1`, and `u_h = v_h`, Walk 2's unique collision must hit `u_j` at some `j ∈ [k+1, h]`
with matching suffix `w₁[j..] = w₂[j..]`. -/
private lemma traceWalk_R2_coll_zero_one {n : ℕ} (A : BinaryDFA n) {h : ℕ}
    (x : Fin n) (w₁ w₂ : Fin h → Bool) (hne : w₁ ≠ w₂) :
    let k := lcpFin w₁ w₂
    let r1 := traceWalk A ∅ {x} (List.ofFn w₁) x
    let u_k := applyWord A ((List.ofFn w₁).take k) x
    let tail₂ := (List.ofFn w₂).drop k
    let r2 := traceWalk A r1.1 r1.2.1 tail₂ u_k
    r1.2.2.1 = 0 → r2.2.2.1 = 1 →
    applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x →
    ∃ j, k + 1 ≤ j ∧ j ≤ h ∧
      (List.ofFn w₁).drop j = (List.ofFn w₂).drop j ∧
      (traceWalk A r1.1 r1.2.1 (tail₂.take (j - k - 1)) u_k).2.2.1 = 0 ∧
      applyWord A (tail₂.take (j - k)) u_k = applyWord A ((List.ofFn w₁).take j) x := by
  intro k r1 u_k tail₂ r2 hc1_0 hc2_1 hend
  have hk_lt : k < h := by
    have hle := lcpFin_le w₁ w₂
    have hne_eq : lcpFin w₁ w₂ ≠ h := fun heq => hne ((lcpFin_eq_iff w₁ w₂).mp heq)
    omega
  have hlen1 : (List.ofFn w₁).length = h := List.length_ofFn
  have hlen2 : (List.ofFn w₂).length = h := List.length_ofFn
  have htake_eq : (List.ofFn w₁).take k = (List.ofFn w₂).take k := list_ofFn_take_lcpFin w₁ w₂
  have hw2_end : applyWord A tail₂ u_k = applyWord A (List.ofFn w₂) x := by
    dsimp only [tail₂, u_k]; rw [htake_eq, ← applyWord_append, List.take_append_drop]
  have hfh0 : FreshHead (∅ : Finset (Bool × Fin n)) {x} x :=
    ⟨Finset.mem_singleton_self x, by simp, by simp⟩
  have hcl1 : ClosedTrace A r1.1 r1.2.1 :=
    traceWalk_closedTrace A (List.ofFn w₁) ∅ {x} x (by intro p hp; simp at hp) (Finset.mem_singleton_self x)
  have hu_h_mem : applyWord A (List.ofFn w₁) x ∈ r1.2.1 :=
    traceWalk_end_mem_V A (List.ofFn w₁) ∅ {x} x (by intro p hp; simp at hp) (Finset.mem_singleton_self x)
  have huk_mem : u_k ∈ r1.2.1 := by
    have hsplit : List.ofFn w₁ = (List.ofFn w₁).take k ++ (List.ofFn w₁).drop k :=
      (List.take_append_drop _ _).symm
    have hr1_V : r1.2.1 = (traceWalk A
        (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).1
        (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.1
        ((List.ofFn w₁).drop k) (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.2.2).2.1 := by
      dsimp only [r1]; conv_lhs => rw [hsplit]; rw [traceWalk_append]
    rw [hr1_V]
    exact traceWalk_subset_V A _ _ _ _ (traceWalk_end_mem_V A ((List.ofFn w₁).take k) ∅ {x} x
      (by intro p hp; simp at hp) (Finset.mem_singleton_self x))
  have hdrop2 : tail₂ = (List.ofFn w₂)[k]'(by omega) :: (List.ofFn w₂).drop (k + 1) :=
    (List.cons_getElem_drop_succ (h := by omega)).symm
  have hdiff_k : (List.ofFn w₁)[k]'(by omega) ≠ (List.ofFn w₂)[k]'(by omega) := by
    simp only [List.getElem_ofFn]
    have hne_k : ∀ {m : ℕ} (a b : Fin m → Bool) (hm : lcpFin a b < m),
        a ⟨lcpFin a b, hm⟩ ≠ b ⟨lcpFin a b, hm⟩ := by
      intro m
      induction m with
      | zero => intro a b hm; omega
      | succ m ih =>
        intro a b hm
        by_cases h0 : a 0 = b 0
        · have hlcp : lcpFin a b = 1 + lcpFin (fun i => a i.succ) (fun i => b i.succ) := by
            change (if a 0 = b 0 then _ else _) = _; simp [h0]
          have hm' : lcpFin (fun i => a i.succ) (fun i => b i.succ) < m := by omega
          have hfin : (⟨lcpFin a b, hm⟩ : Fin (m + 1)) =
              (⟨lcpFin (fun i => a i.succ) (fun i => b i.succ), hm'⟩ : Fin m).succ := by
            ext; simp [hlcp]; omega
          rw [hfin]; exact ih (fun i => a i.succ) (fun i => b i.succ) hm'
        · have hlcp : lcpFin a b = 0 := by change (if a 0 = b 0 then _ else 0) = 0; simp [h0]
          have hfin : (⟨lcpFin a b, hm⟩ : Fin (m + 1)) = 0 := by ext; simp [hlcp]
          rw [hfin]; exact h0
    exact hne_k w₁ w₂ hk_lt
  set c₂ := (List.ofFn w₂)[k]'(by omega)
  have hc2_not_S1 : (c₂, u_k) ∉ r1.1 := by
    intro hmem
    rcases traceWalk_coll_zero_slot_eq A (List.ofFn w₁) x hc1_0 k (by omega) c₂ hmem with ⟨_, heq⟩
    exact hdiff_k heq.symm
  -- Level helper: if S_ext adds only slots whose targets are NOT in {u_{k+1}, ..., u_h}, then
  -- no AllInSlots walk of length ≤ h - k - 1 from a vertex outside {u_{k+1}, ..., u_h} can reach u_h!
  let highV : Finset (Fin n) := (Finset.Icc (k + 1) h).image (fun s => applyWord A ((List.ofFn w₁).take s) x)
  have h_mem_high : ∀ s, k + 1 ≤ s → s ≤ h → applyWord A ((List.ofFn w₁).take s) x ∈ highV :=
    fun s hs1 hs2 => Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs1, hs2⟩, rfl⟩
  have h_not_high : ∀ s, s ≤ k → applyWord A ((List.ofFn w₁).take s) x ∉ highV := by
    intro s hs hmem
    rcases Finset.mem_image.mp hmem with ⟨s', hs', heq⟩
    have hs'_Icc := Finset.mem_Icc.mp hs'
    have := traceWalk_coll_zero_applyWord_inj A (List.ofFn w₁) ∅ {x} x hfh0 hc1_0 s' s
      (by omega) (by omega) heq
    omega
  -- Level bound: if every slot (a, v) ∈ S_ext with v ∈ highV is in r1.1, and every slot (a, v) ∈ S_ext
  -- with v ∉ highV either equals (w₁[k], u_k) or has A a v ∉ highV, then:
  -- (a) from u_s (k < s ≤ h), AllInSlots S_ext ws u_s implies AllInSlots r1.1 ws u_s!
  have hhigh_stays_r1 : ∀ (S_ext : Finset (Bool × Fin n)),
      (∀ p ∈ S_ext, p.2 ∈ highV → p ∈ r1.1) →
      ∀ (ws : List Bool) (s : ℕ), k + 1 ≤ s → s ≤ h →
        AllInSlots A S_ext ws (applyWord A ((List.ofFn w₁).take s) x) →
        AllInSlots A r1.1 ws (applyWord A ((List.ofFn w₁).take s) x) := by
    intro S_ext hres ws
    induction ws with
    | nil => intro _ _ _ _; trivial
    | cons a bs ih =>
      intro s hs1 hs2 ⟨hp, hbs⟩
      have hp1 : (a, applyWord A ((List.ofFn w₁).take s) x) ∈ r1.1 :=
        hres _ hp (h_mem_high s hs1 hs2)
      rcases traceWalk_coll_zero_slot_eq A (List.ofFn w₁) x hc1_0 s (by omega) a hp1 with ⟨hlt, rfl⟩
      have hstep : A ((List.ofFn w₁)[s]'hlt) (applyWord A ((List.ofFn w₁).take s) x) =
          applyWord A ((List.ofFn w₁).take (s + 1)) x := by
        rw [List.take_succ_eq_append_getElem hlt, applyWord_append, applyWord_cons, applyWord_nil]
      rw [hstep] at hbs
      exact ⟨hp1, by rw [hstep]; exact ih (s + 1) (by omega) (by omega) hbs⟩
  -- (b) from any q ∉ highV, reaching u_h in S_ext requires length ≥ h - k!
  have hlow_dist_ge : ∀ (S_ext : Finset (Bool × Fin n)),
      (∀ p ∈ S_ext, p.2 ∈ highV → p ∈ r1.1) →
      (∀ p ∈ S_ext, p.2 ∉ highV → A p.1 p.2 ∈ highV → A p.1 p.2 = applyWord A ((List.ofFn w₁).take (k + 1)) x) →
      ∀ (ws : List Bool) (q : Fin n), q ∉ highV →
        AllInSlots A S_ext ws q → applyWord A ws q = applyWord A (List.ofFn w₁) x →
        h - k ≤ ws.length := by
    intro S_ext hres hbridge ws
    induction ws with
    | nil =>
      intro q hq _ he
      exfalso; rw [applyWord_nil] at he
      have huh : applyWord A (List.ofFn w₁) x ∈ highV := by
        have hm := h_mem_high h (by omega) le_rfl
        rwa [List.take_of_length_le (le_of_eq hlen1)] at hm
      exact hq (he ▸ huh)
    | cons a bs ih =>
      intro q hq ⟨hp, hbs⟩ he
      rw [applyWord_cons] at he
      by_cases hstep : A a q ∈ highV
      · have hq1 := hbridge (a, q) hp hq hstep
        rw [hq1] at hbs he
        have hall1 := hhigh_stays_r1 S_ext hres bs (k + 1) le_rfl (by omega) hbs
        rcases traceWalk_coll_zero_allInSlots_path A (List.ofFn w₁) x hc1_0 bs (k + 1) (by omega) hall1 with
          ⟨hle, _, hend_bs⟩
        have heq_idx := traceWalk_coll_zero_applyWord_inj A (List.ofFn w₁) ∅ {x} x hfh0 hc1_0
          (k + 1 + bs.length) (List.ofFn w₁).length hle le_rfl
          (by rw [← hend_bs, he, List.take_length])
        simp only [List.length_cons]; omega
      · have hih := ih (A a q) hstep hbs he
        simp only [List.length_cons]; omega
  -- Now find the unique collision step along tail₂ = c₂ :: tail₂' starting from u_k!
  -- Generalize to tracing a word `ws` from `y` with `c = 1` where `S` extends `r1.1` outside `highV`
  have hfind : ∀ (ws : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (y : Fin n),
      ClosedTrace A S V → r1.2.1 ⊆ V →
      (∀ p ∈ S, p.2 ∈ highV → p ∈ r1.1) →
      (∀ p ∈ S, p.2 ∉ highV → A p.1 p.2 ∈ highV → A p.1 p.2 = applyWord A ((List.ofFn w₁).take (k + 1)) x) →
      (∀ p ∈ S, p.2 ∉ r1.2.1 → A p.1 p.2 ∉ r1.2.1) →
      (y ∈ V ∧ (∀ a, (a, y) ∈ S → y = u_k ∧ a ≠ ws.headD false)) →
      -- Actually, even simpler: handle step 0 (`c₂` from `u_k`) directly, then for `ws = tail₂'` we HAVE FreshHead!
      True := fun _ _ _ _ _ _ _ _ _ _ => trivial
  clear hfind
  -- Step 0 of tail₂: `(c₂, u_k) ∉ r1.1`
  have hc2_1' := hc2_1
  dsimp only [r2] at hc2_1'
  rw [hdrop2] at hc2_1'
  simp only [traceWalk, hc2_not_S1, ↓reduceIte] at hc2_1'
  have hcl_ins : ClosedTrace A (insert (c₂, u_k) r1.1) (insert (A c₂ u_k) r1.2.1) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hS
    · exact ⟨Finset.mem_insert_of_mem huk_mem, Finset.mem_insert_self _ _⟩
    · exact ⟨Finset.mem_insert_of_mem (hcl1 p hS).1, Finset.mem_insert_of_mem (hcl1 p hS).2⟩
  by_cases hy0 : A c₂ u_k ∈ r1.2.1
  · -- Collision at step 0! So j = k + 1.
    simp only [hy0, ↓reduceIte] at hc2_1'
    have hc_rem : (traceWalk A (insert (c₂, u_k) r1.1) (insert (A c₂ u_k) r1.2.1)
        ((List.ofFn w₂).drop (k + 1)) (A c₂ u_k)).2.2.1 = 0 := by omega
    have hVeq : insert (A c₂ u_k) r1.2.1 = r1.2.1 := Finset.insert_eq_of_mem hy0
    have hall := traceWalk_coll_zero_allInSlots A ((List.ofFn w₂).drop (k + 1))
      (insert (c₂, u_k) r1.1) (insert (A c₂ u_k) r1.2.1) (A c₂ u_k) hcl_ins
      (Finset.mem_insert_self _ _) hc_rem (by
        rw [hVeq]; rw [hend, ← hw2_end, hdrop2, applyWord_cons] at hu_h_mem; exact hu_h_mem)
    have ht_ex : ∃ t ≤ (List.ofFn w₁).length, A c₂ u_k = applyWord A ((List.ofFn w₁).take t) x := by
      rcases traceWalk_coll_zero_mem_V A (List.ofFn w₁) ∅ {x} x hfh0 hc1_0 (A c₂ u_k) hy0 with hmem | ⟨t, ht, _, heq⟩
      · simp only [Finset.mem_singleton] at hmem; exact ⟨0, Nat.zero_le _, by simpa using hmem⟩
      · exact ⟨t, ht, heq⟩
    rcases ht_ex with ⟨t, ht, ht_eq⟩
    have hres0 : ∀ p ∈ insert (c₂, u_k) r1.1, p.2 ∈ highV → p ∈ r1.1 := by
      intro p hp hpH
      rcases Finset.mem_insert.mp hp with rfl | hS
      · exact absurd hpH (h_not_high k le_rfl)
      · exact hS
    by_cases htk : t ≤ k
    · exfalso
      have hbridge0 : ∀ p ∈ insert (c₂, u_k) r1.1, p.2 ∉ highV → A p.1 p.2 ∈ highV →
          A p.1 p.2 = applyWord A ((List.ofFn w₁).take (k + 1)) x := by
        intro p hp hp_low hp_hi
        rcases p with ⟨pa, pv⟩
        dsimp only at hp_low hp_hi ⊢
        rcases Finset.mem_insert.mp hp with heq | hS
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact absurd (ht_eq ▸ hp_hi) (h_not_high t htk)
        · have hpV : pv ∈ r1.2.1 := (hcl1 (pa, pv) hS).1
          rcases traceWalk_coll_zero_mem_V A (List.ofFn w₁) ∅ {x} x hfh0 hc1_0 pv hpV with hmem | ⟨s, hs, _, hs_eq⟩
          · simp only [Finset.mem_singleton] at hmem
            have hp0 : (pa, applyWord A ((List.ofFn w₁).take 0) x) ∈ r1.1 := by simpa [hmem] using hS
            rcases traceWalk_coll_zero_slot_eq A (List.ofFn w₁) x hc1_0 0 (by omega) pa hp0 with ⟨hlt, rfl⟩
            have hstep : A ((List.ofFn w₁)[0]'hlt) pv = applyWord A ((List.ofFn w₁).take 1) x := by
              rw [hmem, List.take_succ_eq_append_getElem hlt]; simp [applyWord_cons, applyWord_nil]
            have hk0 : k = 0 := by
              by_contra hne0
              exact h_not_high 1 (by omega) (hstep ▸ hp_hi)
            rw [hk0]; exact hstep
          · have hps : (pa, applyWord A ((List.ofFn w₁).take s) x) ∈ r1.1 := by simpa [hs_eq] using hS
            rcases traceWalk_coll_zero_slot_eq A (List.ofFn w₁) x hc1_0 s hs pa hps with ⟨hlt, rfl⟩
            have hstep : A ((List.ofFn w₁)[s]'hlt) pv = applyWord A ((List.ofFn w₁).take (s + 1)) x := by
              rw [hs_eq, List.take_succ_eq_append_getElem hlt, applyWord_append, applyWord_cons, applyWord_nil]
            have hs_le_k : s ≤ k := by by_contra hgt; exact hp_low (hs_eq ▸ h_mem_high s (by omega) (by omega))
            have hsk : s = k := by
              by_contra hne_k
              exact h_not_high (s + 1) (by omega) (hstep ▸ hp_hi)
            subst hsk; exact hstep
      have hdist := hlow_dist_ge (insert (c₂, u_k) r1.1) hres0 hbridge0
        ((List.ofFn w₂).drop (k + 1)) (A c₂ u_k) (ht_eq ▸ h_not_high t htk) hall
        (by rw [← applyWord_cons, ← hdrop2, hw2_end, ← hend])
      have hlen_d : ((List.ofFn w₂).drop (k + 1)).length = h - k - 1 := by simp [hlen2]; omega
      omega
    · have hall1 := hhigh_stays_r1 (insert (c₂, u_k) r1.1) hres0 ((List.ofFn w₂).drop (k + 1)) t
        (by omega) (by omega) (ht_eq ▸ hall)
      rcases traceWalk_coll_zero_allInSlots_path A (List.ofFn w₁) x hc1_0
          ((List.ofFn w₂).drop (k + 1)) t ht hall1 with ⟨hle, hweq, hend2⟩
      have hend_eq : applyWord A ((List.ofFn w₁).take (t + ((List.ofFn w₂).drop (k + 1)).length)) x =
          applyWord A ((List.ofFn w₁).take (List.ofFn w₁).length) x := by
        rw [← hend2, ← ht_eq, ← applyWord_cons, ← hdrop2, hw2_end, ← hend, List.take_length]
      have hlen_d : ((List.ofFn w₂).drop (k + 1)).length = h - k - 1 := by simp [hlen2]; omega
      have ht_eq_k1 : t = k + 1 := by
        have heq_idx := traceWalk_coll_zero_applyWord_inj A (List.ofFn w₁) ∅ {x} x hfh0 hc1_0
          (t + ((List.ofFn w₂).drop (k + 1)).length) (List.ofFn w₁).length hle le_rfl hend_eq
        omega
      subst ht_eq_k1
      have hdrop_eq : (List.ofFn w₁).drop (k + 1) = (List.ofFn w₂).drop (k + 1) := by
        have hlen_d1 : ((List.ofFn w₁).drop (k + 1)).length = h - k - 1 := by simp [hlen1]; omega
        rw [hweq, hlen_d, ← hlen_d1, List.take_length]
      refine ⟨k + 1, le_rfl, by omega, hdrop_eq, by simp [traceWalk], ?_⟩
      rw [show k + 1 - k = 1 by omega, hdrop2, List.take_succ_cons, List.take_zero,
        applyWord_cons, applyWord_nil, ht_eq]
  · -- No collision at step 0! Now FreshHead holds at A c₂ u_k ∉ r1.2.1, and c_rem = 1 on (w₂.drop (k+1))!
    simp only [hy0, ↓reduceIte, zero_add] at hc2_1'
    have hfh_y0 : FreshHead (insert (c₂, u_k) r1.1) (insert (A c₂ u_k) r1.2.1) (A c₂ u_k) := by
      refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro a hmem
        rcases Finset.mem_insert.mp hmem with heq | hS
        · exact hy0 ((Prod.mk.inj heq).2.symm ▸ huk_mem)
        · exact hy0 (hcl1 _ hS).1
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hS
        · exact Finset.mem_insert_of_mem huk_mem
        · exact Finset.mem_insert_of_mem (hcl1 p hS).1
    -- Helper: trace ws from y ∉ r1.2.1 with FreshHead and c = 1, finding the unique collision step m ≥ 1!
    have hstep1 : ∀ (ws : List Bool) (S : Finset (Bool × Fin n)) (V : Finset (Fin n)) (y : Fin n),
        ClosedTrace A S V → r1.2.1 ⊆ V →
        (∀ p ∈ S, p.2 ∈ highV → p ∈ r1.1) →
        (∀ p ∈ S, p.2 ∉ highV → A p.1 p.2 ∈ highV → A p.1 p.2 = applyWord A ((List.ofFn w₁).take (k + 1)) x) →
        (∀ p ∈ S, p.2 ∉ r1.2.1 → A p.1 p.2 ∉ r1.2.1) →
        FreshHead S V y → y ∉ r1.2.1 →
        (traceWalk A S V ws y).2.2.1 = 1 →
        applyWord A ws y = applyWord A (List.ofFn w₁) x →
        ws.length ≤ h - k - 1 →
        ∃ m, 1 ≤ m ∧ m ≤ ws.length ∧
          (traceWalk A S V (ws.take (m - 1)) y).2.2.1 = 0 ∧
          ∃ t, k + 1 ≤ t ∧ t ≤ h ∧
            applyWord A (ws.take m) y = applyWord A ((List.ofFn w₁).take t) x ∧
            AllInSlots A r1.1 (ws.drop m) (applyWord A ((List.ofFn w₁).take t) x) := by
      intro ws
      induction ws with
      | nil => intro _ _ _ _ _ _ _ _ _ _ hc _; simp [traceWalk] at hc
      | cons a bs ih =>
        intro S V y hcl hsub hres hbridge hout hf hy_out hc hend_ws hlen_ws
        have hnotS : (a, y) ∉ S := hf.2.1 a
        simp only [traceWalk, hnotS, ↓reduceIte] at hc
        rw [applyWord_cons] at hend_ws
        have hcl' : ClosedTrace A (insert (a, y) S) (insert (A a y) V) := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hS
          · exact ⟨Finset.mem_insert_of_mem hf.1, Finset.mem_insert_self _ _⟩
          · exact ⟨Finset.mem_insert_of_mem (hcl p hS).1, Finset.mem_insert_of_mem (hcl p hS).2⟩
        have hy_not_high : y ∉ highV := fun hmem => by
          rcases Finset.mem_image.mp hmem with ⟨s, hs, heq⟩
          have hs_Icc := Finset.mem_Icc.mp hs
          have hsub_s : applyWord A ((List.ofFn w₁).take s) x ∈ r1.2.1 := by
            have hsplit : List.ofFn w₁ = (List.ofFn w₁).take s ++ (List.ofFn w₁).drop s :=
              (List.take_append_drop _ _).symm
            have hr1_V : r1.2.1 = (traceWalk A (traceWalk A ∅ {x} ((List.ofFn w₁).take s) x).1
                (traceWalk A ∅ {x} ((List.ofFn w₁).take s) x).2.1 ((List.ofFn w₁).drop s)
                (traceWalk A ∅ {x} ((List.ofFn w₁).take s) x).2.2.2).2.1 := by
              dsimp only [r1]; conv_lhs => rw [hsplit]; rw [traceWalk_append]
            rw [hr1_V]
            exact traceWalk_subset_V A _ _ _ _ (traceWalk_end_mem_V A ((List.ofFn w₁).take s) ∅ {x} x
              (by intro p hp; simp at hp) (Finset.mem_singleton_self x))
          exact hy_out (heq ▸ hsub_s)
        have hres' : ∀ p ∈ insert (a, y) S, p.2 ∈ highV → p ∈ r1.1 := by
          intro p hp hpH
          rcases Finset.mem_insert.mp hp with rfl | hS
          · exact absurd hpH hy_not_high
          · exact hres p hS hpH
        by_cases hAy : A a y ∈ V
        · simp only [hAy, ↓reduceIte] at hc
          have hc_rem : (traceWalk A (insert (a, y) S) (insert (A a y) V) bs (A a y)).2.2.1 = 0 := by omega
          have hall := traceWalk_coll_zero_allInSlots A bs (insert (a, y) S) (insert (A a y) V) (A a y)
            hcl' (Finset.mem_insert_self _ _) hc_rem
            (Finset.mem_insert_of_mem (hsub (hend_ws ▸ hu_h_mem)))
          by_cases hAy_hi : A a y ∈ highV
          · rcases Finset.mem_image.mp hAy_hi with ⟨t, ht, ht_eq⟩
            have ht_Icc := Finset.mem_Icc.mp ht
            have hall1 := hhigh_stays_r1 (insert (a, y) S) hres' bs t ht_Icc.1 ht_Icc.2 (ht_eq ▸ hall)
            refine ⟨1, le_rfl, by simp, by simp [traceWalk], t, ht_Icc.1, ht_Icc.2,
              by simpa [applyWord_cons, applyWord_nil] using ht_eq.symm, by simpa using hall1⟩
          · exfalso
            have hbridge' : ∀ p ∈ insert (a, y) S, p.2 ∉ highV → A p.1 p.2 ∈ highV →
                A p.1 p.2 = applyWord A ((List.ofFn w₁).take (k + 1)) x := by
              intro p hp hp_low hp_hi
              rcases Finset.mem_insert.mp hp with rfl | hS
              · exact absurd hp_hi hAy_hi
              · exact hbridge p hS hp_low hp_hi
            have hdist := hlow_dist_ge (insert (a, y) S) hres' hbridge' bs (A a y) hAy_hi hall hend_ws
            simp only [List.length_cons] at hlen_ws
            omega
        · simp only [hAy, ↓reduceIte, zero_add] at hc
          have hAy_out : A a y ∉ r1.2.1 := fun hmem => hAy (hsub hmem)
          have hAy_not_hi : A a y ∉ highV := fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨s, hs, heq⟩
            have hsplit : List.ofFn w₁ = (List.ofFn w₁).take s ++ (List.ofFn w₁).drop s :=
              (List.take_append_drop _ _).symm
            have hr1_V : r1.2.1 = (traceWalk A (traceWalk A ∅ {x} ((List.ofFn w₁).take s) x).1
                (traceWalk A ∅ {x} ((List.ofFn w₁).take s) x).2.1 ((List.ofFn w₁).drop s)
                (traceWalk A ∅ {x} ((List.ofFn w₁).take s) x).2.2.2).2.1 := by
              dsimp only [r1]; conv_lhs => rw [hsplit]; rw [traceWalk_append]
            have hmem1 : applyWord A ((List.ofFn w₁).take s) x ∈ r1.2.1 := by
              rw [hr1_V]; exact traceWalk_subset_V A _ _ _ _ (traceWalk_end_mem_V A ((List.ofFn w₁).take s) ∅ {x} x
                (by intro p hp; simp at hp) (Finset.mem_singleton_self x))
            exact hAy_out (heq ▸ hmem1)
          have hbridge' : ∀ p ∈ insert (a, y) S, p.2 ∉ highV → A p.1 p.2 ∈ highV →
              A p.1 p.2 = applyWord A ((List.ofFn w₁).take (k + 1)) x := by
            intro p hp hp_low hp_hi
            rcases Finset.mem_insert.mp hp with rfl | hS
            · exact absurd hp_hi hAy_not_hi
            · exact hbridge p hS hp_low hp_hi
          have hout' : ∀ p ∈ insert (a, y) S, p.2 ∉ r1.2.1 → A p.1 p.2 ∉ r1.2.1 := by
            intro p hp hp_out
            rcases Finset.mem_insert.mp hp with rfl | hS
            · exact hAy_out
            · exact hout p hS hp_out
          rcases ih (insert (a, y) S) (insert (A a y) V) (A a y) hcl'
              (Finset.Subset.trans hsub (Finset.subset_insert _ _)) hres' hbridge' hout'
              (freshHead_step hf a hAy) hAy_out hc hend_ws (by simp only [List.length_cons] at hlen_ws; omega)
              with ⟨m', hm1, hm2, hc_pre, t, ht1, ht2, hhit, hall1⟩
          refine ⟨m' + 1, by omega, by simp only [List.length_cons]; omega, ?_, t, ht1, ht2,
            by simpa [List.take_succ_cons, applyWord_cons] using hhit,
            by simpa [List.drop_succ_cons] using hall1⟩
          have htake : (a :: bs).take (m' + 1 - 1) = a :: bs.take (m' - 1) := by
            cases m' with
            | zero => omega
            | succ m'' => simp [List.take_succ_cons]
          rw [htake]; simp only [traceWalk, hnotS, ↓reduceIte, hAy, zero_add]; exact hc_pre
    have hres0 : ∀ p ∈ insert (c₂, u_k) r1.1, p.2 ∈ highV → p ∈ r1.1 := by
      intro p hp hpH
      rcases Finset.mem_insert.mp hp with rfl | hS
      · exact absurd hpH (h_not_high k le_rfl)
      · exact hS
    have hbridge0 : ∀ p ∈ insert (c₂, u_k) r1.1, p.2 ∉ highV → A p.1 p.2 ∈ highV →
        A p.1 p.2 = applyWord A ((List.ofFn w₁).take (k + 1)) x := by
      intro p hp hp_low hp_hi
      rcases p with ⟨pa, pv⟩
      dsimp only at hp_low hp_hi ⊢
      rcases Finset.mem_insert.mp hp with heq | hS
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exfalso
        rcases Finset.mem_image.mp hp_hi with ⟨s, hs, heq'⟩
        have hsplit : List.ofFn w₁ = (List.ofFn w₁).take s ++ (List.ofFn w₁).drop s :=
          (List.take_append_drop _ _).symm
        have hr1_V : r1.2.1 = (traceWalk A (traceWalk A ∅ {x} ((List.ofFn w₁).take s) x).1
            (traceWalk A ∅ {x} ((List.ofFn w₁).take s) x).2.1 ((List.ofFn w₁).drop s)
            (traceWalk A ∅ {x} ((List.ofFn w₁).take s) x).2.2.2).2.1 := by
          dsimp only [r1]; conv_lhs => rw [hsplit]; rw [traceWalk_append]
        have hmem1 : applyWord A ((List.ofFn w₁).take s) x ∈ r1.2.1 := by
          rw [hr1_V]; exact traceWalk_subset_V A _ _ _ _ (traceWalk_end_mem_V A ((List.ofFn w₁).take s) ∅ {x} x
            (by intro p hp; simp at hp) (Finset.mem_singleton_self x))
        exact hy0 (heq' ▸ hmem1)
      · have hpV : pv ∈ r1.2.1 := (hcl1 (pa, pv) hS).1
        rcases traceWalk_coll_zero_mem_V A (List.ofFn w₁) ∅ {x} x hfh0 hc1_0 pv hpV with hmem | ⟨s, hs, _, hs_eq⟩
        · simp only [Finset.mem_singleton] at hmem
          have hp0 : (pa, applyWord A ((List.ofFn w₁).take 0) x) ∈ r1.1 := by simpa [hmem] using hS
          rcases traceWalk_coll_zero_slot_eq A (List.ofFn w₁) x hc1_0 0 (by omega) pa hp0 with ⟨hlt, rfl⟩
          have hstep : A ((List.ofFn w₁)[0]'hlt) pv = applyWord A ((List.ofFn w₁).take 1) x := by
            rw [hmem, List.take_succ_eq_append_getElem hlt]; simp [applyWord_cons, applyWord_nil]
          have hk0 : k = 0 := by by_contra hne0; exact h_not_high 1 (by omega) (hstep ▸ hp_hi)
          rw [hk0]; exact hstep
        · have hps : (pa, applyWord A ((List.ofFn w₁).take s) x) ∈ r1.1 := by simpa [hs_eq] using hS
          rcases traceWalk_coll_zero_slot_eq A (List.ofFn w₁) x hc1_0 s hs pa hps with ⟨hlt, rfl⟩
          have hstep : A ((List.ofFn w₁)[s]'hlt) pv = applyWord A ((List.ofFn w₁).take (s + 1)) x := by
            rw [hs_eq, List.take_succ_eq_append_getElem hlt, applyWord_append, applyWord_cons, applyWord_nil]
          have hs_le_k : s ≤ k := by by_contra hgt; exact hp_low (hs_eq ▸ h_mem_high s (by omega) (by omega))
          have hsk : s = k := by by_contra hne_k; exact h_not_high (s + 1) (by omega) (hstep ▸ hp_hi)
          subst hsk; exact hstep
    have hout0 : ∀ p ∈ insert (c₂, u_k) r1.1, p.2 ∉ r1.2.1 → A p.1 p.2 ∉ r1.2.1 := by
      intro p hp hp_out
      rcases Finset.mem_insert.mp hp with rfl | hS
      · exact absurd huk_mem hp_out
      · exact absurd (hcl1 p hS).1 hp_out
    have hlen_d : ((List.ofFn w₂).drop (k + 1)).length = h - k - 1 := by simp [hlen2]; omega
    rcases hstep1 ((List.ofFn w₂).drop (k + 1)) (insert (c₂, u_k) r1.1) (insert (A c₂ u_k) r1.2.1)
        (A c₂ u_k) hcl_ins (Finset.subset_insert _ _) hres0 hbridge0 hout0 hfh_y0 hy0 hc2_1'
        (by rw [← applyWord_cons, ← hdrop2, hw2_end, ← hend]) (by omega)
        with ⟨m, hm1, hm2, hc_pre, t, ht1, ht2, hhit, hall1⟩
    rcases traceWalk_coll_zero_allInSlots_path A (List.ofFn w₁) x hc1_0
        (((List.ofFn w₂).drop (k + 1)).drop m) t (by omega) hall1 with ⟨hle, hweq, hend2⟩
    have hlen_rem : (((List.ofFn w₂).drop (k + 1)).drop m).length = h - k - 1 - m := by
      simp [hlen_d]; omega
    have hend_eq : applyWord A ((List.ofFn w₁).take (t + (((List.ofFn w₂).drop (k + 1)).drop m).length)) x =
        applyWord A ((List.ofFn w₁).take (List.ofFn w₁).length) x := by
      rw [← hend2, ← hhit, ← applyWord_append, List.take_append_drop, ← applyWord_cons, ← hdrop2,
        hw2_end, ← hend, List.take_length]
    have ht_eq_j : t = k + 1 + m := by
      have heq_idx := traceWalk_coll_zero_applyWord_inj A (List.ofFn w₁) ∅ {x} x hfh0 hc1_0
        (t + (((List.ofFn w₂).drop (k + 1)).drop m).length) (List.ofFn w₁).length hle le_rfl hend_eq
      omega
    subst ht_eq_j
    have hdrop_eq : (List.ofFn w₁).drop (k + 1 + m) = (List.ofFn w₂).drop (k + 1 + m) := by
      rw [List.drop_drop] at hweq
      have hlen_d1 : ((List.ofFn w₁).drop (k + 1 + m)).length = h - (k + 1 + m) := by simp [hlen1]
      have hlen_d2 : ((List.ofFn w₂).drop (k + 1 + m)).length = h - (k + 1 + m) := by simp [hlen2]
      rw [hweq, hlen_d2, ← hlen_d1, List.take_length]
    refine ⟨k + 1 + m, by omega, by omega, hdrop_eq, ?_, ?_⟩
    · have htake : tail₂.take (k + 1 + m - k - 1) = c₂ :: ((List.ofFn w₂).drop (k + 1)).take (m - 1) := by
        rw [hdrop2, show k + 1 + m - k - 1 = (m - 1) + 1 by omega, List.take_succ_cons]
      rw [htake]; simp only [traceWalk, hc2_not_S1, ↓reduceIte, hy0, zero_add]; exact hc_pre
    · have htake : tail₂.take (k + 1 + m - k) = c₂ :: ((List.ofFn w₂).drop (k + 1)).take m := by
        rw [hdrop2, show k + 1 + m - k = m + 1 by omega, List.take_succ_cons]
      rw [htake, applyWord_cons]; exact hhit

private lemma expect_R2_le {n : ℕ} [NeZero n] (h : ℕ) (hh : 1 ≤ h) :
    (dfaProb n).expect (fun A => (n : ℝ) * R2_walk A h) ≤
      (n : ℝ) * gammaAlpha ^ h + (1 - gammaAlpha ^ h) / (1 - gammaAlpha) +
        16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsum_id : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 + (i : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hR2_eq : ∀ A : BinaryDFA n,
      (n : ℝ) * R2_walk A h =
        ∑ x : Fin n, ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
          wordWeight w₁ * wordWeight w₂ *
            (if applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x then (1 : ℝ) else 0) := by
    intro A
    unfold R2_walk
    rw [mul_div_cancel₀ _ hn_pos.ne']
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [matPow_matP_eq_wordSum, sq, Finset.sum_mul_sum]
    have hprod_y : ∀ y : Fin n,
        ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
          (wordWeight w₁ * (if applyWord A (List.ofFn w₁) x = y then (1 : ℝ) else 0)) *
          (wordWeight w₂ * (if applyWord A (List.ofFn w₂) x = y then (1 : ℝ) else 0)) =
        ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool, wordWeight w₁ * wordWeight w₂ *
          (if applyWord A (List.ofFn w₁) x = y ∧ applyWord A (List.ofFn w₂) x = y then (1 : ℝ) else 0) := by
      intro y
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
      by_cases h1 : applyWord A (List.ofFn w₁) x = y <;>
        by_cases h2 : applyWord A (List.ofFn w₂) x = y <;>
        simp [h1, h2] <;> ring
    simp_rw [hprod_y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    by_cases heq : applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x
    · simp only [heq, and_self, ↓reduceIte]; simp
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hy
      · exact absurd (hy.1.trans hy.2.symm) heq
      · rfl
  have hcomm : (dfaProb n).expect (fun A => (n : ℝ) * R2_walk A h) =
      ∑ x : Fin n, ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
        wordWeight w₁ * wordWeight w₂ *
          (dfaProb n).prob (fun A => applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x) := by
    simp_rw [hR2_eq]
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [FinProb.expect_const_mul]
    congr 1
    rw [FinProb.prob_eq_expect_indicator]
    simp only [FinProb.expect]
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1; split_ifs <;> rfl
  rw [hcomm]
  -- Bound prob for each (x, w₁, w₂)
  have hterm : ∀ (x : Fin n) (w₁ w₂ : Fin h → Bool),
      (dfaProb n).prob (fun A => applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x) ≤
        (if w₁ = w₂ then (1 : ℝ) else
          (∑ j ∈ Finset.Icc 1 h, if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then 1 / (n : ℝ) else 0) +
          16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) := by
    intro x w₁ w₂
    by_cases hw : w₁ = w₂
    · simp only [hw, ↓reduceIte]; exact FinProb.prob_le_one (dfaProb n) _
    · simp only [hw, ↓reduceIte]
      set k := lcpFin w₁ w₂
      have hk_lt : k < h := by
        have hle := lcpFin_le w₁ w₂
        have hne_eq : lcpFin w₁ w₂ ≠ h := fun heq => hw ((lcpFin_eq_iff w₁ w₂).mp heq)
        omega
      let r1Of (A : BinaryDFA n) := traceWalk A ∅ {x} (List.ofFn w₁) x
      let ukOf (A : BinaryDFA n) := applyWord A ((List.ofFn w₁).take k) x
      let tail₂ := (List.ofFn w₂).drop k
      let r2Of (A : BinaryDFA n) := traceWalk A (r1Of A).1 (r1Of A).2.1 tail₂ (ukOf A)
      let Ehit (j : ℕ) (A : BinaryDFA n) : Prop :=
        (r1Of A).2.2.1 = 0 ∧
        (traceWalk A (r1Of A).1 (r1Of A).2.1 (tail₂.take (j - k - 1)) (ukOf A)).2.2.1 = 0 ∧
        applyWord A (tail₂.take (j - k)) (ukOf A) = applyWord A ((List.ofFn w₁).take j) x
      let ED1 (A : BinaryDFA n) : Prop := 2 ≤ (r1Of A).2.2.1
      let ED12 (A : BinaryDFA n) : Prop := 1 ≤ (r1Of A).2.2.1 ∧ 1 ≤ (r2Of A).2.2.1
      let ED2 (A : BinaryDFA n) : Prop := 2 ≤ (r2Of A).2.2.1
      -- Pointwise indicator bound
      have hpt : ∀ A : BinaryDFA n,
          (if applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x then (1 : ℝ) else 0) ≤
          (∑ j ∈ Finset.Icc (k + 1) h,
            if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j ∧ Ehit j A then (1 : ℝ) else 0) +
          (if ED1 A then (1 : ℝ) else 0) +
          (if ED12 A then (1 : ℝ) else 0) +
          (if ED2 A then (1 : ℝ) else 0) := by
        intro A
        have hnn_sum : 0 ≤ ∑ j ∈ Finset.Icc (k + 1) h,
            (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j ∧ Ehit j A then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hnn_e : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then (1 : ℝ) else 0) := fun P _ => by
          split_ifs <;> norm_num
        have hite1 : ∀ (P : Prop) [Decidable P], P → (if P then (1 : ℝ) else 0) = 1 := fun P _ h =>
          ite_eq_left_iff.mpr fun hn => absurd h hn
        by_cases hend : applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x
        · rw [ite_eq_left_iff.mpr fun hn => absurd hend hn]
          by_cases h1 : ED1 A
          · have he := hite1 (ED1 A) h1; linarith only [he, hnn_sum, hnn_e (ED12 A), hnn_e (ED2 A)]
          by_cases h2 : ED2 A
          · have he := hite1 (ED2 A) h2; linarith only [he, hnn_sum, hnn_e (ED1 A), hnn_e (ED12 A)]
          by_cases h12 : ED12 A
          · have he := hite1 (ED12 A) h12; linarith only [he, hnn_sum, hnn_e (ED1 A), hnn_e (ED2 A)]
          by_cases hc2_0 : (r2Of A).2.2.1 = 0
          · exfalso
            have hc1_le : (r1Of A).2.2.1 ≤ 1 := by dsimp only [ED1] at h1; omega
            exact traceWalk_R2_coll_le_one_no_merge A x w₁ w₂ hw hc1_le hc2_0 hend
          · have hc2_1 : (r2Of A).2.2.1 = 1 := by dsimp only [ED2] at h2; omega
            have hc1_0 : (r1Of A).2.2.1 = 0 := by
              by_contra hne0; exact h12 ⟨by omega, by omega⟩
            rcases traceWalk_R2_coll_zero_one A x w₁ w₂ hw hc1_0 hc2_1 hend with
              ⟨j, hj1, hj2, hdrop, hc_pre, hhit⟩
            have hmem : j ∈ Finset.Icc (k + 1) h := Finset.mem_Icc.mpr ⟨hj1, hj2⟩
            have hle_s : (1 : ℝ) ≤ ∑ j' ∈ Finset.Icc (k + 1) h,
                (if (List.ofFn w₁).drop j' = (List.ofFn w₂).drop j' ∧ Ehit j' A then (1 : ℝ) else 0) := by
              have hsing := Finset.single_le_sum
                (f := fun j' => if (List.ofFn w₁).drop j' = (List.ofFn w₂).drop j' ∧ Ehit j' A then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hmem
              have hcond : (List.ofFn w₁).drop j = (List.ofFn w₂).drop j ∧ Ehit j A :=
                ⟨hdrop, hc1_0, hc_pre, hhit⟩
              rwa [ite_eq_left_iff.mpr fun hn => absurd hcond hn] at hsing
            linarith only [hle_s, hnn_e (ED1 A), hnn_e (ED12 A), hnn_e (ED2 A)]
        · rw [ite_eq_right_iff.mpr fun hp => absurd hp hend]
          linarith only [hnn_sum, hnn_e (ED1 A), hnn_e (ED12 A), hnn_e (ED2 A)]
      have hexp_le : (dfaProb n).prob (fun A => applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x) ≤
          (∑ j ∈ Finset.Icc (k + 1) h,
            if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then (dfaProb n).prob (Ehit j) else 0) +
          (dfaProb n).prob ED1 + (dfaProb n).prob ED12 + (dfaProb n).prob ED2 := by
        have hind_prob : ∀ (E : BinaryDFA n → Prop) [DecidablePred E],
            (dfaProb n).expect (fun A => if E A then (1 : ℝ) else 0) = (dfaProb n).prob E := by
          intro E _; rw [FinProb.prob_eq_expect_indicator]
          simp only [FinProb.expect]; refine Finset.sum_congr rfl fun A _ => ?_
          congr 1; split_ifs <;> rfl
        rw [← hind_prob (fun A => applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x)]
        refine le_trans (FinProb.expect_mono (dfaProb n) hpt) ?_
        rw [FinProb.expect_add, FinProb.expect_add, FinProb.expect_add,
          hind_prob ED1, hind_prob ED12, hind_prob ED2, FinProb.expect_sum]
        refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
        refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
        by_cases hdrop : (List.ofFn w₁).drop j = (List.ofFn w₂).drop j
        · simp only [hdrop, true_and, ↓reduceIte, hind_prob]
        · simp only [hdrop, false_and, ↓reduceIte, FinProb.expect_const]
      -- Bound each term!
      -- (1) Ehit j ≤ 1 / n for j ∈ Icc (k + 1) h
      have hEhit_le : ∀ j ∈ Finset.Icc (k + 1) h, (dfaProb n).prob (Ehit j) ≤ 1 / (n : ℝ) := by
        intro j hj
        have hj1 : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj2 : j ≤ h := (Finset.mem_Icc.mp hj).2
        rw [← extProb_empty (fun _ => x)]
        have hlen1 : (List.ofFn w₁).length = h := List.length_ofFn
        have hlen2 : (List.ofFn w₂).length = h := List.length_ofFn
        have hsplit1 : List.ofFn w₁ = (List.ofFn w₁).take k ++
            (((List.ofFn w₁).drop k).take (j - k) ++ (List.ofFn w₁).drop j) := by
          conv_lhs => rw [← List.take_append_drop k (List.ofFn w₁)]
          congr 1
          conv_lhs => rw [← List.take_append_drop (j - k) ((List.ofFn w₁).drop k)]
          rw [List.drop_drop, show k + (j - k) = j by omega]
        have htake_j_eq : (List.ofFn w₁).take j =
            (List.ofFn w₁).take k ++ ((List.ofFn w₁).drop k).take (j - k) := by
          refine List.ext_getElem ?_ ?_
          · simp only [List.length_append, List.length_take, List.length_drop, hlen1]; omega
          · intro i h1 h2
            by_cases hi : i < k
            · rw [List.getElem_append_left (by simp [List.length_take, hlen1]; omega)]
              simp [List.getElem_take]
            · rw [List.getElem_append_right (by simp [List.length_take, hlen1]; omega)]
              simp only [List.getElem_take, List.getElem_drop, List.length_take, hlen1,
                min_eq_left (le_of_lt hk_lt)]
              congr 1; omega
        -- Factor walk 1 into: pref (0..k), mid (k..j), suf (j..h)
        have hdrop2 : tail₂.take (j - k) = (List.ofFn w₂)[k]'(by omega) ::
            ((List.ofFn w₂).drop (k + 1)).take (j - k - 1) := by
          dsimp only [tail₂]
          conv_lhs => rw [← List.cons_getElem_drop_succ (h := by omega),
            show j - k = (j - k - 1) + 1 by omega, List.take_succ_cons]
        have hdiff_k : (List.ofFn w₁)[k]'(by omega) ≠ (List.ofFn w₂)[k]'(by omega) := by
          simp only [List.getElem_ofFn]
          have hne_k : ∀ {m : ℕ} (a b : Fin m → Bool) (hm : lcpFin a b < m),
              a ⟨lcpFin a b, hm⟩ ≠ b ⟨lcpFin a b, hm⟩ := by
            intro m
            induction m with
            | zero => intro a b hm; omega
            | succ m ih =>
              intro a b hm
              by_cases h0 : a 0 = b 0
              · have hlcp : lcpFin a b = 1 + lcpFin (fun i => a i.succ) (fun i => b i.succ) := by
                  change (if a 0 = b 0 then _ else _) = _; simp [h0]
                have hm' : lcpFin (fun i => a i.succ) (fun i => b i.succ) < m := by omega
                have hfin : (⟨lcpFin a b, hm⟩ : Fin (m + 1)) =
                    (⟨lcpFin (fun i => a i.succ) (fun i => b i.succ), hm'⟩ : Fin m).succ := by
                  ext; simp [hlcp]; omega
                rw [hfin]; exact ih (fun i => a i.succ) (fun i => b i.succ) hm'
              · have hlcp : lcpFin a b = 0 := by change (if a 0 = b 0 then _ else 0) = 0; simp [h0]
                have hfin : (⟨lcpFin a b, hm⟩ : Fin (m + 1)) = 0 := by ext; simp [hlcp]
                rw [hfin]; exact h0
          exact hne_k w₁ w₂ hk_lt
        refine le_trans (extProb_mono ∅ (fun _ => x) (E₂ := fun A =>
          let r_k := traceWalk A ∅ {x} ((List.ofFn w₁).take k) x
          let r_j := traceWalk A r_k.1 r_k.2.1 (((List.ofFn w₁).drop k).take (j - k)) r_k.2.2.2
          let r_h := traceWalk A r_j.1 r_j.2.1 ((List.ofFn w₁).drop j) r_j.2.2.2
          r_k.2.2.2 ∈ r_h.2.1 ∧ (∀ p ∈ r_h.1, p.2 ∈ r_h.2.1) ∧
          ((List.ofFn w₂)[k]'(by omega), r_k.2.2.2) ∉ r_h.1 ∧
          (traceWalk A r_h.1 r_h.2.1 (tail₂.take (j - k - 1)) r_k.2.2.2).2.2.1 = 0 ∧
          applyWord A (tail₂.take (j - k)) r_k.2.2.2 = r_j.2.2.2) fun A _ hE => by
          dsimp only [Ehit, r1Of, ukOf] at hE
          have hr1_eq : traceWalk A ∅ {x} (List.ofFn w₁) x =
              let r_k := traceWalk A ∅ {x} ((List.ofFn w₁).take k) x
              let r_j := traceWalk A r_k.1 r_k.2.1 (((List.ofFn w₁).drop k).take (j - k)) r_k.2.2.2
              let r_h := traceWalk A r_j.1 r_j.2.1 ((List.ofFn w₁).drop j) r_j.2.2.2
              (r_h.1, r_h.2.1, r_k.2.2.1 + (r_j.2.2.1 + r_h.2.2.1), r_h.2.2.2) := by
            conv_lhs => rw [hsplit1]
            rw [traceWalk_append, traceWalk_append]
          have hcl1 := traceWalk_closedTrace A (List.ofFn w₁) ∅ {x} x
            (by intro p hp; simp at hp) (Finset.mem_singleton_self x)
          have hnotS : ((List.ofFn w₂)[k]'(by omega), applyWord A ((List.ofFn w₁).take k) x) ∉
              (traceWalk A ∅ {x} (List.ofFn w₁) x).1 := by
            intro hmem
            rcases traceWalk_coll_zero_slot_eq A (List.ofFn w₁) x hE.1 k (by omega) _ hmem with ⟨_, heq⟩
            exact hdiff_k heq.symm
          have huk_V : applyWord A ((List.ofFn w₁).take k) x ∈ (traceWalk A ∅ {x} (List.ofFn w₁) x).2.1 := by
            rw [hr1_eq]
            refine traceWalk_subset_V A _ _ _ _ (traceWalk_subset_V A _ _ _ _ ?_)
            exact traceWalk_end_mem_V A ((List.ofFn w₁).take k) ∅ {x} x
              (by intro p hp; simp at hp) (Finset.mem_singleton_self x)
          have hrj_end : (traceWalk A (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).1
              (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.1
              (((List.ofFn w₁).drop k).take (j - k))
              (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.2.2).2.2.2 =
              applyWord A ((List.ofFn w₁).take j) x := by
            rw [traceWalk_end, traceWalk_end, ← applyWord_append, ← htake_j_eq]
          dsimp only
          rw [hr1_eq] at hcl1 hnotS huk_V hE
          dsimp only at hcl1 hnotS huk_V hE
          rw [hrj_end] at hcl1 hnotS huk_V hE ⊢
          rw [traceWalk_end] at hcl1 hnotS huk_V hE ⊢
          exact ⟨huk_V, fun p hp => (hcl1 p hp).1, hnotS, hE.2.1, hE.2.2⟩) ?_
        refine extProb_trace_after_walk_le
          (fun Sk Vk zk A =>
            let r_j := traceWalk A Sk Vk (((List.ofFn w₁).drop k).take (j - k)) zk
            let r_h := traceWalk A r_j.1 r_j.2.1 ((List.ofFn w₁).drop j) r_j.2.2.2
            zk ∈ r_h.2.1 ∧ (∀ p ∈ r_h.1, p.2 ∈ r_h.2.1) ∧
            ((List.ofFn w₂)[k]'(by omega), zk) ∉ r_h.1 ∧
            (traceWalk A r_h.1 r_h.2.1 (tail₂.take (j - k - 1)) zk).2.2.1 = 0 ∧
            applyWord A (tail₂.take (j - k)) zk = r_j.2.2.2)
          ((List.ofFn w₁).take k) ∅ (fun _ => x) {x} x ?_
        intro Sk gk Vk zk _
        refine extProb_trace_after_walk_le
          (fun Sj Vj zj A =>
            let r_h := traceWalk A Sj Vj ((List.ofFn w₁).drop j) zj
            zk ∈ r_h.2.1 ∧ (∀ p ∈ r_h.1, p.2 ∈ r_h.2.1) ∧
            ((List.ofFn w₂)[k]'(by omega), zk) ∉ r_h.1 ∧
            (traceWalk A r_h.1 r_h.2.1 (tail₂.take (j - k - 1)) zk).2.2.1 = 0 ∧
            applyWord A (tail₂.take (j - k)) zk = zj)
          (((List.ofFn w₁).drop k).take (j - k)) Sk gk Vk zk ?_
        intro Sj gj Vj zj _
        refine extProb_trace_after_walk_le
          (fun S1 V1 _ A =>
            zk ∈ V1 ∧ (∀ p ∈ S1, p.2 ∈ V1) ∧
            ((List.ofFn w₂)[k]'(by omega), zk) ∉ S1 ∧
            (traceWalk A S1 V1 (tail₂.take (j - k - 1)) zk).2.2.1 = 0 ∧
            applyWord A (tail₂.take (j - k)) zk = zj)
          ((List.ofFn w₁).drop j) Sj gj Vj zj ?_
        intro S1 g1 V1 _ _
        by_cases hok : zk ∈ V1 ∧ (∀ p ∈ S1, p.2 ∈ V1) ∧ ((List.ofFn w₂)[k]'(by omega), zk) ∉ S1
        · have htake_eq' : (tail₂.take (j - k)).take ((tail₂.take (j - k)).length - 1) =
              tail₂.take (j - k - 1) := by
            have hlen_t2 : tail₂.length = h - k := by simp [tail₂, hlen2]
            rw [List.length_take, hlen_t2, min_eq_left (by omega), List.take_take,
              min_eq_left (by omega)]
          refine le_trans (extProb_mono S1 g1
            (E₂ := fun A =>
              (traceWalk A S1 V1 ((tail₂.take (j - k)).take ((tail₂.take (j - k)).length - 1)) zk).2.2.1 = 0 ∧
              applyWord A (tail₂.take (j - k)) zk = zj)
            fun A _ hA => ⟨htake_eq'.symm ▸ hA.2.2.2.1, hA.2.2.2.2⟩) ?_
          rw [hdrop2]
          exact extProb_fresh_slot_hit_target_le ((List.ofFn w₂)[k]'(by omega))
            (((List.ofFn w₂).drop (k + 1)).take (j - k - 1)) S1 g1 V1 zk zj
            hok.1 hok.2.1 hok.2.2
        · rw [extProb_congr S1 g1 (E₂ := fun _ => False) fun _ _ => by
            simp only [iff_false]; intro hA; exact hok ⟨hA.1, hA.2.1, hA.2.2.1⟩]
          have h0 : extProb S1 g1 (fun _ => False) = 0 := by simp [extProb]
          rw [h0]; positivity
      -- (2) ED1: ≤ (h + 1)^4 / n^2
      have hED1 : (dfaProb n).prob ED1 ≤ ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
        rw [← extProb_empty (fun _ => x)]
        refine le_trans (extProb_trace_coll_ge_two (List.ofFn w₁) ∅ (fun _ => x) {x} x) ?_
        simp only [List.length_ofFn, Finset.card_singleton, Nat.cast_one]
        have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        calc ((h : ℝ) * (1 + (h : ℝ)) / (n : ℝ)) ^ 2
            ≤ (((h : ℝ) + 1) ^ 2 / (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by nlinarith) hn_pos.le) 2
          _ = ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by ring
      -- (3) ED12: ≤ (h + 1)^4 / n^2
      have hED12 : (dfaProb n).prob ED12 ≤ ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
        rw [← extProb_empty (fun _ => x)]
        have hsplit1 : List.ofFn w₁ = (List.ofFn w₁).take k ++ (List.ofFn w₁).drop k :=
          (List.take_append_drop _ _).symm
        -- Split 1 ≤ c₁ into (1 ≤ c_pre) ∨ (1 ≤ c_tail)
        have hC_nn : 0 ≤ 2 * ((h : ℝ) + 1) ^ 2 / (n : ℝ) := by positivity
        have hQ_bd : ∀ (z_k : Fin n) (S1 : Finset (Bool × Fin n)) (g1 : Bool × Fin n → Fin n)
            (V1 : Finset (Fin n)), V1.card ≤ 1 + h →
            extProb S1 g1 (fun A => 1 ≤ (traceWalk A S1 V1 tail₂ z_k).2.2.1) ≤
              2 * ((h : ℝ) + 1) ^ 2 / (n : ℝ) := by
          intro z_k S1 g1 V1 hV1
          refine le_trans (extProb_trace_coll_ge_one tail₂ S1 g1 V1 z_k) ?_
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have hlen_t2 : tail₂.length ≤ h := by
            change ((List.ofFn w₂).drop k).length ≤ h
            rw [List.length_drop, List.length_ofFn]; omega
          have h1 : ∑ i ∈ Finset.range tail₂.length, ((V1.card : ℝ) + (i : ℝ)) ≤
              ∑ i ∈ Finset.range h, (((h : ℝ) + 1) + (i : ℝ)) := by
            calc ∑ i ∈ Finset.range tail₂.length, ((V1.card : ℝ) + (i : ℝ))
                ≤ ∑ i ∈ Finset.range tail₂.length, (((h : ℝ) + 1) + (i : ℝ)) := by
                  refine Finset.sum_le_sum fun i _ => add_le_add ?_ le_rfl
                  have : (V1.card : ℝ) ≤ (1 + h : ℕ) := Nat.cast_le.mpr hV1
                  push_cast at this; linarith
              _ ≤ ∑ i ∈ Finset.range h, (((h : ℝ) + 1) + (i : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen_t2) fun _ _ _ => by positivity
          have h2 : ∑ i ∈ Finset.range h, (((h : ℝ) + 1) + (i : ℝ)) =
              (h : ℝ) * ((h : ℝ) + 1) + (h : ℝ) * ((h : ℝ) - 1) / 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hsi : ∑ i ∈ Finset.range h, (i : ℝ) = (h : ℝ) * ((h : ℝ) - 1) / 2 := by
              have hs := hsum_id h
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
              linarith
            rw [hsi]
          have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          linarith [h1, h2, show (h : ℝ) * ((h : ℝ) + 1) + (h : ℝ) * ((h : ℝ) - 1) / 2 ≤
            2 * ((h : ℝ) + 1) ^ 2 by nlinarith]
        have hor : (dfaProb n).prob ED12 ≤
            (dfaProb n).prob (fun A =>
              let r_pre := traceWalk A ∅ {x} ((List.ofFn w₁).take k) x
              let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop k) r_pre.2.2.2
              1 ≤ r_pre.2.2.1 ∧ 1 ≤ (traceWalk A r_tail.1 r_tail.2.1 tail₂ r_pre.2.2.2).2.2.1) +
            (dfaProb n).prob (fun A =>
              let r_pre := traceWalk A ∅ {x} ((List.ofFn w₁).take k) x
              let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop k) r_pre.2.2.2
              1 ≤ r_tail.2.2.1 ∧ 1 ≤ (traceWalk A r_tail.1 r_tail.2.1 tail₂ r_pre.2.2.2).2.2.1) := by
          refine le_trans (FinProb.prob_mono (dfaProb n) fun A hE => ?_) (FinProb.prob_or_le (dfaProb n) _ _)
          dsimp only [ED12, r1Of, r2Of, ukOf] at hE
          have hr1_eq : traceWalk A ∅ {x} (List.ofFn w₁) x =
              let r_pre := traceWalk A ∅ {x} ((List.ofFn w₁).take k) x
              let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop k) r_pre.2.2.2
              (r_tail.1, r_tail.2.1, r_pre.2.2.1 + r_tail.2.2.1, r_tail.2.2.2) := by
            conv_lhs => rw [hsplit1]; exact traceWalk_append A _ _ ∅ {x} x
          rw [hr1_eq] at hE
          dsimp only at hE ⊢
          rw [traceWalk_end] at hE ⊢
          by_cases h1 : 1 ≤ (traceWalk A ∅ {x} ((List.ofFn w₁).take k) x).2.2.1
          · exact Or.inl ⟨h1, hE.2⟩
          · exact Or.inr ⟨by have := hE.1; omega, hE.2⟩
        rw [extProb_empty (fun _ => x)]
        have hp_pre : (dfaProb n).prob (fun A =>
              let r_pre := traceWalk A ∅ {x} ((List.ofFn w₁).take k) x
              let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop k) r_pre.2.2.2
              1 ≤ r_pre.2.2.1 ∧ 1 ≤ (traceWalk A r_tail.1 r_tail.2.1 tail₂ r_pre.2.2.2).2.2.1) ≤
            ((∑ i ∈ Finset.range k, (1 + (i : ℝ))) / (n : ℝ)) * (2 * ((h : ℝ) + 1) ^ 2 / (n : ℝ)) := by
          rw [← extProb_empty (fun _ => x)]
          have hlen_pre : ((List.ofFn w₁).take k).length = k := by simp [List.length_ofFn, le_of_lt hk_lt]
          refine le_trans (extProb_trace_coll_and_after_le
            (fun S_pre V_pre z_pre A =>
              let r_tail := traceWalk A S_pre V_pre ((List.ofFn w₁).drop k) z_pre
              1 ≤ (traceWalk A r_tail.1 r_tail.2.1 tail₂ z_pre).2.2.1)
            hC_nn ((List.ofFn w₁).take k) ∅ (fun _ => x) {x} x ?_) ?_
          · intro S_pre g_pre V_pre z_pre hV_pre
            refine extProb_trace_after_walk_le
              (fun S1 V1 _ A => 1 ≤ (traceWalk A S1 V1 tail₂ z_pre).2.2.1)
              ((List.ofFn w₁).drop k) S_pre g_pre V_pre z_pre ?_
            intro S1 g1 V1 _ hV1
            have hlen_drop : ((List.ofFn w₁).drop k).length = h - k := by simp [List.length_ofFn]
            simp only [Finset.card_singleton] at hV_pre
            exact hQ_bd z_pre S1 g1 V1 (by omega)
          · simp only [hlen_pre, Finset.card_singleton, Nat.cast_one]; exact le_rfl
        have hp_tail : (dfaProb n).prob (fun A =>
              let r_pre := traceWalk A ∅ {x} ((List.ofFn w₁).take k) x
              let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop k) r_pre.2.2.2
              1 ≤ r_tail.2.2.1 ∧ 1 ≤ (traceWalk A r_tail.1 r_tail.2.1 tail₂ r_pre.2.2.2).2.2.1) ≤
            ((∑ i ∈ Finset.range (h - k), (((1 + k : ℕ) : ℝ) + (i : ℝ))) / (n : ℝ)) *
              (2 * ((h : ℝ) + 1) ^ 2 / (n : ℝ)) := by
          rw [← extProb_empty (fun _ => x)]
          refine extProb_trace_after_walk_le
            (fun S_pre V_pre z_pre A =>
              let r_tail := traceWalk A S_pre V_pre ((List.ofFn w₁).drop k) z_pre
              1 ≤ r_tail.2.2.1 ∧ 1 ≤ (traceWalk A r_tail.1 r_tail.2.1 tail₂ z_pre).2.2.1)
            ((List.ofFn w₁).take k) ∅ (fun _ => x) {x} x ?_
          intro S_pre g_pre V_pre z_pre hV_pre
          have hlen_pre : ((List.ofFn w₁).take k).length = k := by simp [List.length_ofFn, le_of_lt hk_lt]
          have hlen_drop : ((List.ofFn w₁).drop k).length = h - k := by simp [List.length_ofFn]
          simp only [Finset.card_singleton, hlen_pre] at hV_pre
          refine le_trans (extProb_trace_coll_and_after_le
            (fun S1 V1 _ A => 1 ≤ (traceWalk A S1 V1 tail₂ z_pre).2.2.1)
            hC_nn ((List.ofFn w₁).drop k) S_pre g_pre V_pre z_pre ?_) ?_
          · intro S1 g1 V1 _ hV1
            exact hQ_bd z_pre S1 g1 V1 (by omega)
          · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hn_pos.le) hC_nn
            rw [hlen_drop]
            refine Finset.sum_le_sum fun i _ => add_le_add (Nat.cast_le.mpr hV_pre) le_rfl
        have hsum_split : (∑ i ∈ Finset.range k, (1 + (i : ℝ))) +
            (∑ i ∈ Finset.range (h - k), (((1 + k : ℕ) : ℝ) + (i : ℝ))) =
            (h : ℝ) * ((h : ℝ) + 1) / 2 := by
          have h1 := Finset.sum_range_add (fun i => (1 : ℝ) + (i : ℝ)) k (h - k)
          rw [show k + (h - k) = h by omega, hsum_id h] at h1
          rw [h1]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        have h1 : (h : ℝ) * ((h : ℝ) + 1) / 2 ≤ (1 / 2 : ℝ) * ((h : ℝ) + 1) ^ 2 := by nlinarith
        calc (dfaProb n).prob ED12
            ≤ ((∑ i ∈ Finset.range k, (1 + (i : ℝ))) / (n : ℝ)) * (2 * ((h : ℝ) + 1) ^ 2 / (n : ℝ)) +
              ((∑ i ∈ Finset.range (h - k), (((1 + k : ℕ) : ℝ) + (i : ℝ))) / (n : ℝ)) *
                (2 * ((h : ℝ) + 1) ^ 2 / (n : ℝ)) := le_trans hor (add_le_add hp_pre hp_tail)
          _ = (((h : ℝ) * ((h : ℝ) + 1) / 2) / (n : ℝ)) * (2 * ((h : ℝ) + 1) ^ 2 / (n : ℝ)) := by
              rw [← add_mul, ← add_div, hsum_split]
          _ ≤ (((1 / 2 : ℝ) * ((h : ℝ) + 1) ^ 2) / (n : ℝ)) * (2 * ((h : ℝ) + 1) ^ 2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hn_pos.le) hC_nn
          _ = ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by ring
      -- (4) ED2: ≤ 4 * (h + 1)^4 / n^2
      have hED2 : (dfaProb n).prob ED2 ≤ 4 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
        rw [← extProb_empty (fun _ => x)]
        have hsplit1 : List.ofFn w₁ = (List.ofFn w₁).take k ++ (List.ofFn w₁).drop k :=
          (List.take_append_drop _ _).symm
        rw [extProb_congr ∅ (fun _ => x)
          (E₂ := fun A =>
            let r_pre := traceWalk A ∅ {x} ((List.ofFn w₁).take k) x
            let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop k) r_pre.2.2.2
            2 ≤ (traceWalk A r_tail.1 r_tail.2.1 tail₂ r_pre.2.2.2).2.2.1)
          fun A _ => by
            dsimp only [ED2, r2Of, r1Of, ukOf]
            have hr1_eq : traceWalk A ∅ {x} (List.ofFn w₁) x =
                let r_pre := traceWalk A ∅ {x} ((List.ofFn w₁).take k) x
                let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop k) r_pre.2.2.2
                (r_tail.1, r_tail.2.1, r_pre.2.2.1 + r_tail.2.2.1, r_tail.2.2.2) := by
              conv_lhs => rw [hsplit1]; exact traceWalk_append A _ _ ∅ {x} x
            rw [hr1_eq]; dsimp only; rw [traceWalk_end]]
        refine extProb_trace_after_walk_le
          (fun S_pre V_pre z_pre A =>
            let r_tail := traceWalk A S_pre V_pre ((List.ofFn w₁).drop k) z_pre
            2 ≤ (traceWalk A r_tail.1 r_tail.2.1 tail₂ z_pre).2.2.1)
          ((List.ofFn w₁).take k) ∅ (fun _ => x) {x} x ?_
        intro S_pre g_pre V_pre z_pre hV_pre
        refine extProb_trace_after_walk_le
          (fun S1 V1 _ A => 2 ≤ (traceWalk A S1 V1 tail₂ z_pre).2.2.1)
          ((List.ofFn w₁).drop k) S_pre g_pre V_pre z_pre ?_
        intro S1 g1 V1 _ hV1
        refine le_trans (extProb_trace_coll_ge_two tail₂ S1 g1 V1 z_pre) ?_
        have hV1_le : V1.card ≤ 1 + h := by
          have hlen1 : ((List.ofFn w₁).take k).length + ((List.ofFn w₁).drop k).length = h := by
            rw [← List.length_append, List.take_append_drop, List.length_ofFn]
          simp only [Finset.card_singleton] at hV_pre; omega
        have hlen_t2 : tail₂.length ≤ h := by
          change ((List.ofFn w₂).drop k).length ≤ h
          rw [List.length_drop, List.length_ofFn]; omega
        have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        have hbase : (tail₂.length : ℝ) * ((V1.card : ℝ) + (tail₂.length : ℝ)) ≤ 2 * ((h : ℝ) + 1) ^ 2 := by
          have hc1 : (tail₂.length : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hlen_t2
          have hc2 : (V1.card : ℝ) ≤ (1 + h : ℕ) := Nat.cast_le.mpr hV1_le
          push_cast at hc2; nlinarith
        calc ((tail₂.length : ℝ) * ((V1.card : ℝ) + (tail₂.length : ℝ)) / (n : ℝ)) ^ 2
            ≤ (2 * ((h : ℝ) + 1) ^ 2 / (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀
                (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
                  (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hn_pos.le)
                (div_le_div_of_nonneg_right hbase hn_pos.le) 2
          _ = 4 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by ring
      -- Combine main + error (1 + 1 + 4 = 6 ≤ 16)
      have hmain : ∑ j ∈ Finset.Icc (k + 1) h,
            (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then (dfaProb n).prob (Ehit j) else 0) ≤
          ∑ j ∈ Finset.Icc 1 h,
            (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then 1 / (n : ℝ) else 0) := by
        calc ∑ j ∈ Finset.Icc (k + 1) h,
              (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then (dfaProb n).prob (Ehit j) else 0)
            ≤ ∑ j ∈ Finset.Icc (k + 1) h,
              (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then 1 / (n : ℝ) else 0) := by
              refine Finset.sum_le_sum fun j hj => ?_
              by_cases hdrop : (List.ofFn w₁).drop j = (List.ofFn w₂).drop j
              · simp only [hdrop, ↓reduceIte]; exact hEhit_le j hj
              · simp [hdrop]
          _ ≤ ∑ j ∈ Finset.Icc 1 h,
              (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then 1 / (n : ℝ) else 0) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
                fun _ _ _ => by split_ifs <;> positivity
      have h16 : ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 + ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 +
          4 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 ≤ 16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
        rw [← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hp4 : 0 ≤ ((h : ℝ) + 1) ^ 4 := by positivity
        linarith
      linarith [hexp_le, hmain, hED1, hED12, hED2, h16]
  -- Sum over x, w₁, w₂
  calc ∑ x : Fin n, ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
          wordWeight w₁ * wordWeight w₂ *
            (dfaProb n).prob (fun A => applyWord A (List.ofFn w₁) x = applyWord A (List.ofFn w₂) x)
      ≤ ∑ _x : Fin n, ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
          wordWeight w₁ * wordWeight w₂ *
            (if w₁ = w₂ then (1 : ℝ) else
              (∑ j ∈ Finset.Icc 1 h, if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then 1 / (n : ℝ) else 0) +
              16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ => ?_
        exact mul_le_mul_of_nonneg_left (hterm x w₁ w₂)
          (mul_nonneg (wordWeight_nonneg w₁) (wordWeight_nonneg w₂))
    _ ≤ (n : ℝ) * gammaAlpha ^ h + (1 - gammaAlpha ^ h) / (1 - gammaAlpha) +
          16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        -- Upper bound the inner double sum by gammaAlpha^h + (1/n) * (1 - gammaAlpha^h)/(1 - gammaAlpha) + 16(h+1)^4/n^2
        have hinner_le : ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
            wordWeight w₁ * wordWeight w₂ *
              (if w₁ = w₂ then (1 : ℝ) else
                (∑ j ∈ Finset.Icc 1 h, if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then 1 / (n : ℝ) else 0) +
                16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) ≤
            gammaAlpha ^ h + ((1 - gammaAlpha ^ h) / (1 - gammaAlpha)) / (n : ℝ) +
              16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
          have hpt_w : ∀ w₁ w₂ : Fin h → Bool,
              wordWeight w₁ * wordWeight w₂ *
                (if w₁ = w₂ then (1 : ℝ) else
                  (∑ j ∈ Finset.Icc 1 h, if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then 1 / (n : ℝ) else 0) +
                  16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) ≤
              (if w₁ = w₂ then wordWeight w₁ ^ 2 else 0) +
              (∑ j ∈ Finset.Icc 1 h,
                if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                  wordWeight w₁ * wordWeight w₂ * (1 / (n : ℝ)) else 0) +
              wordWeight w₁ * wordWeight w₂ * (16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) := by
            intro w₁ w₂
            have hww : 0 ≤ wordWeight w₁ * wordWeight w₂ :=
              mul_nonneg (wordWeight_nonneg w₁) (wordWeight_nonneg w₂)
            by_cases hw : w₁ = w₂
            · subst hw
              simp only [↓reduceIte, mul_one]
              rw [sq (wordWeight w₁)]
              have hnn1 : 0 ≤ ∑ _j ∈ Finset.Icc 1 h, wordWeight w₁ * wordWeight w₁ * (1 / (n : ℝ)) :=
                Finset.sum_nonneg fun _ _ => by positivity
              have hnn2 : 0 ≤ wordWeight w₁ * wordWeight w₁ * (16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) := by
                positivity
              linarith
            · simp only [hw, ↓reduceIte, zero_add, mul_add]
              refine add_le_add ?_ le_rfl
              rw [Finset.mul_sum]
              exact le_of_eq (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring)
          refine le_trans (Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ => hpt_w w₁ w₂) ?_
          simp only [Finset.sum_add_distrib]
          have hdiag : ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool, (if w₁ = w₂ then wordWeight w₁ ^ 2 else 0) =
              gammaAlpha ^ h := by
            have h1 : ∀ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool, (if w₁ = w₂ then wordWeight w₁ ^ 2 else 0) =
                wordWeight w₁ ^ 2 := fun w₁ => by simp
            simp_rw [h1]
            have hsq := sum_wordWeight_sq_theta 1 h
            simp only [one_pow, mul_one] at hsq
            rw [hsq]
            have hga : (1 - alphaTilt) ^ 2 + alphaTilt ^ 2 = gammaAlpha := by
              unfold alphaTilt gammaAlpha; norm_num
            rw [hga]
          have hmid : ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool, ∑ j ∈ Finset.Icc 1 h,
                (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                  wordWeight w₁ * wordWeight w₂ * (1 / (n : ℝ)) else 0) =
              ((1 - gammaAlpha ^ h) / (1 - gammaAlpha)) / (n : ℝ) := by
            have hswap : ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool, ∑ j ∈ Finset.Icc 1 h,
                  (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                    wordWeight w₁ * wordWeight w₂ * (1 / (n : ℝ)) else 0) =
                (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 h, ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
                  (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                    wordWeight w₁ * wordWeight w₂ else 0) := by
              trans ∑ w₁ : Fin h → Bool, ∑ j ∈ Finset.Icc 1 h, ∑ w₂ : Fin h → Bool,
                  (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                    wordWeight w₁ * wordWeight w₂ * (1 / (n : ℝ)) else 0)
              · refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_comm
              · rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun w₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun w₂ _ => by split_ifs <;> ring
            rw [hswap]
            have hper_j : ∀ j ∈ Finset.Icc 1 h,
                ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
                  (if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then
                    wordWeight w₁ * wordWeight w₂ else 0) = gammaAlpha ^ (h - j) := by
              intro j hj
              have hsm := sum_wordWeight_suffix_match 1 h j (Finset.mem_Icc.mp hj).2
              simp only [one_pow, mul_one] at hsm
              have h1a : (1 - alphaTilt + alphaTilt) ^ 2 = 1 := by ring
              have hga : (1 - alphaTilt) ^ 2 + alphaTilt ^ 2 = gammaAlpha := by
                unfold alphaTilt gammaAlpha; norm_num
              rw [h1a, one_pow, one_mul, hga] at hsm
              exact hsm
            rw [Finset.sum_congr rfl hper_j]
            have hIcc_geom : ∑ j ∈ Finset.Icc 1 h, gammaAlpha ^ (h - j) =
                (1 - gammaAlpha ^ h) / (1 - gammaAlpha) := by
              have hIcc_eq : Finset.Icc 1 h = (Finset.range h).image (· + 1) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
                constructor
                · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
                · rintro ⟨a, ha, rfl⟩; omega
              rw [hIcc_eq, Finset.sum_image (by intro a _ b _ he; dsimp only at he; omega)]
              have hgeom : ∀ m : ℕ, ∑ a ∈ Finset.range m, gammaAlpha ^ (m - (a + 1)) =
                  (1 - gammaAlpha ^ m) / (1 - gammaAlpha) := by
                intro m
                induction m with
                | zero => simp
                | succ k ih =>
                  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
                  have hshift : ∑ a ∈ Finset.range k, gammaAlpha ^ (k + 1 - (a + 1)) =
                      gammaAlpha * ∑ a ∈ Finset.range k, gammaAlpha ^ (k - (a + 1)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a ha => ?_
                    have hak : a < k := Finset.mem_range.mp ha
                    rw [show k + 1 - (a + 1) = (k - (a + 1)) + 1 by omega, pow_succ']
                  rw [hshift, ih]
                  have hne : (1 - gammaAlpha : ℝ) ≠ 0 := by unfold gammaAlpha; norm_num
                  field_simp; rw [pow_succ']; ring
              exact hgeom h
            rw [hIcc_geom]; ring
          have herr_w : ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
                wordWeight w₁ * wordWeight w₂ * (16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) =
              16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
            have h1 : ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
                wordWeight w₁ * wordWeight w₂ * (16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) =
                (∑ w₁ : Fin h → Bool, wordWeight w₁) * (∑ w₂ : Fin h → Bool, wordWeight w₂) *
                  (16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) := by
              rw [Finset.sum_mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w₁ _ => by rw [Finset.sum_mul]
            rw [h1, sum_wordWeight, one_mul, one_mul]
          rw [hdiag, hmid, herr_w]
        calc (n : ℝ) * ∑ w₁ : Fin h → Bool, ∑ w₂ : Fin h → Bool,
                wordWeight w₁ * wordWeight w₂ *
                  (if w₁ = w₂ then (1 : ℝ) else
                    (∑ j ∈ Finset.Icc 1 h, if (List.ofFn w₁).drop j = (List.ofFn w₂).drop j then 1 / (n : ℝ) else 0) +
                    16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2)
            ≤ (n : ℝ) * (gammaAlpha ^ h + ((1 - gammaAlpha ^ h) / (1 - gammaAlpha)) / (n : ℝ) +
                16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hinner_le hn_pos.le
          _ = (n : ℝ) * gammaAlpha ^ h + (1 - gammaAlpha ^ h) / (1 - gammaAlpha) +
                16 * ((h : ℝ) + 1) ^ 4 / (n : ℝ) := by
              field_simp

private lemma expect_nuDist_l2_le {n : ℕ} [NeZero n] (d : ℕ) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).expect
      (fun p => (n : ℝ) * l2NormSq (nuDist p.1 p.2 d)) ≤
      (258 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d)) + 8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) := by
  have h1 := expect_nuDist_l2_general (n := n) thetaBlue
    (by norm_num [thetaBlue]) (by norm_num [thetaBlue]) d
  refine le_trans h1 (add_le_add ?_ le_rfl)
  have ha : (1 - alphaTilt) ^ 2 + alphaTilt ^ 2 * thetaBlue = 5068 / 10000 := by
    unfold alphaTilt thetaBlue; norm_num
  have hc : (1 - alphaTilt + alphaTilt * thetaBlue) ^ 2 = 8281 / 10000 := by
    unfold alphaTilt thetaBlue; norm_num
  simp_rw [ha, hc]
  have hgeom : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), (8281 / 10000 : ℝ) ^ j * (5068 / 10000 : ℝ) ^ (m - j) ≤
        (8281 / 3213 : ℝ) * (8281 / 10000 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp; norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
      have hshift : ∑ j ∈ Finset.range (k + 1), (8281 / 10000 : ℝ) ^ j * (5068 / 10000 : ℝ) ^ (k + 1 - j) =
          (5068 / 10000 : ℝ) * ∑ j ∈ Finset.range (k + 1),
            (8281 / 10000 : ℝ) ^ j * (5068 / 10000 : ℝ) ^ (k - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']; ring
      rw [hshift]
      calc (5068 / 10000 : ℝ) *
              (∑ j ∈ Finset.range (k + 1), (8281 / 10000 : ℝ) ^ j * (5068 / 10000 : ℝ) ^ (k - j)) +
            (8281 / 10000 : ℝ) ^ (k + 1)
          ≤ (5068 / 10000 : ℝ) * ((8281 / 3213 : ℝ) * (8281 / 10000 : ℝ) ^ k) +
            (8281 / 10000 : ℝ) ^ (k + 1) := by
            linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 5068 / 10000)]
        _ = (8281 / 3213 : ℝ) * (8281 / 10000 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
  refine le_trans (hgeom d) ?_
  have hpow : (91 / 100 : ℝ) ^ (2 * d) = (8281 / 10000 : ℝ) ^ d := by rw [pow_mul]; norm_num
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma expect_Zd2_le {n : ℕ} [NeZero n] (r : ℕ) (hr : 1 ≤ r) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).expect
      (fun p => Z_d2 p.1 p.2 r) ≤
      (1076 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ (2 * r)) + 3 * (r : ℝ) ^ 2 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hθ0 : (0 : ℝ) ≤ thetaBlue := by norm_num [thetaBlue]
  have hθ1 : thetaBlue ≤ 1 := by norm_num [thetaBlue]
  have hZd2_eq : ∀ (A : BinaryDFA n) (χ : Fin n → Bool),
      Z_d2 A χ r =
        (n : ℝ)⁻¹ * ∑ x : Fin n, ∑ w₁ : Fin r → Bool, ∑ w₂ : Fin r → Bool,
          wordWeight w₁ * wordWeight w₂ *
            (if isBlueSafe A χ (List.ofFn w₁) x ∧ isBlueSafe A χ (List.ofFn w₂) x then (1 : ℝ) else 0) := by
    intro A χ
    unfold Z_d2
    rw [div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sq, rowSum_matPow_matMB_eq_wordSum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    by_cases h1 : isBlueSafe A χ (List.ofFn w₁) x <;>
      by_cases h2 : isBlueSafe A χ (List.ofFn w₂) x <;>
      simp [h1, h2] <;> ring
  have hcomm :
      (dfaColorProb n thetaBlue hθ0 hθ1).expect (fun p => Z_d2 p.1 p.2 r) =
        (∑ x : Fin n, ∑ w₁ : Fin r → Bool, ∑ w₂ : Fin r → Bool,
          wordWeight w₁ * wordWeight w₂ *
            (dfaColorProb n thetaBlue hθ0 hθ1).prob
              (fun p => isBlueSafe p.1 p.2 (List.ofFn w₁) x ∧ isBlueSafe p.1 p.2 (List.ofFn w₂) x)) / (n : ℝ) := by
    simp_rw [hZd2_eq]
    rw [FinProb.expect_const_mul, div_eq_inv_mul]
    congr 1
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [FinProb.expect_sum]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [FinProb.expect_const_mul]
    congr 1
    rw [FinProb.prob_eq_expect_indicator]
    simp only [FinProb.expect]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1; split_ifs <;> rfl
  rw [hcomm]
  have hsum_id : ∀ m : ℕ, ∑ i ∈ Finset.range m, (1 + (i : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hterm : ∀ (x : Fin n) (w₁ w₂ : Fin r → Bool),
      (dfaColorProb n thetaBlue hθ0 hθ1).prob
        (fun p => isBlueSafe p.1 p.2 (List.ofFn w₁) x ∧ isBlueSafe p.1 p.2 (List.ofFn w₂) x) ≤
      thetaBlue ^ lcpBlueCount w₁ w₂ + 3 * (r : ℝ) ^ 2 / (n : ℝ) := by
    intro x w₁ w₂
    unfold dfaColorProb
    rw [prob_prod_eq_expect]
    have hinner_prob : ∀ A : BinaryDFA n,
        (FinProb.pi (fun _ : Fin n => FinProb.bernoulli thetaBlue hθ0 hθ1)).prob
          (fun χ => isBlueSafe A χ (List.ofFn w₁) x ∧ isBlueSafe A χ (List.ofFn w₂) x) =
        thetaBlue ^ (blueVerts A (List.ofFn w₁) x ∪ blueVerts A (List.ofFn w₂) x).card := by
      intro A
      rw [← prob_pi_bernoulli_all_true hθ0 hθ1]
      congr 1; funext χ
      rw [isBlueSafe_iff_blueVerts, isBlueSafe_iff_blueVerts]
      simp only [Finset.mem_union, or_imp, forall_and]
    simp_rw [hinner_prob]
    let Ebad : BinaryDFA n → Prop := fun A =>
      let r1 := traceWalk A ∅ {x} (List.ofFn w₁) x
      let u_k := applyWord A ((List.ofFn w₁).take (lcpFin w₁ w₂)) x
      let r2 := traceWalk A r1.1 r1.2.1 ((List.ofFn w₂).drop (lcpFin w₁ w₂)) u_k
      1 ≤ r1.2.2.1 ∨ 1 ≤ r2.2.2.1
    have hpt : ∀ A : BinaryDFA n,
        thetaBlue ^ (blueVerts A (List.ofFn w₁) x ∪ blueVerts A (List.ofFn w₂) x).card ≤
          thetaBlue ^ lcpBlueCount w₁ w₂ + (if Ebad A then (1 : ℝ) else 0) := by
      intro A
      by_cases hbad : Ebad A
      · simp only [hbad, ↓reduceIte]
        have hle1 : thetaBlue ^ (blueVerts A (List.ofFn w₁) x ∪ blueVerts A (List.ofFn w₂) x).card ≤ 1 :=
          pow_le_one₀ hθ0 hθ1
        have hnn : 0 ≤ thetaBlue ^ lcpBlueCount w₁ w₂ := pow_nonneg hθ0 _
        linarith
      · simp only [hbad, ↓reduceIte, add_zero]
        dsimp only [Ebad] at hbad
        push Not at hbad
        have hc1 : (traceWalk A ∅ {x} (List.ofFn w₁) x).2.2.1 = 0 := by omega
        have hc2 : (traceWalk A (traceWalk A ∅ {x} (List.ofFn w₁) x).1
            (traceWalk A ∅ {x} (List.ofFn w₁) x).2.1
            ((List.ofFn w₂).drop (lcpFin w₁ w₂))
            (applyWord A ((List.ofFn w₁).take (lcpFin w₁ w₂)) x)).2.2.1 = 0 := by omega
        have hfh : FreshHead (∅ : Finset (Bool × Fin n)) {x} x :=
          ⟨Finset.mem_singleton_self x, by simp, by simp⟩
        have hcard := (blueVerts_lcp_fresh_props A w₁ w₂ ∅ {x} x hfh hc1 hc2).2
        rw [hcard]
    have hexp_le : (dfaProb n).expect
        (fun A => thetaBlue ^ (blueVerts A (List.ofFn w₁) x ∪ blueVerts A (List.ofFn w₂) x).card) ≤
        thetaBlue ^ lcpBlueCount w₁ w₂ + (dfaProb n).prob Ebad := by
      calc (dfaProb n).expect
            (fun A => thetaBlue ^ (blueVerts A (List.ofFn w₁) x ∪ blueVerts A (List.ofFn w₂) x).card)
          ≤ (dfaProb n).expect (fun A => thetaBlue ^ lcpBlueCount w₁ w₂ + (if Ebad A then (1 : ℝ) else 0)) :=
            FinProb.expect_mono (dfaProb n) hpt
        _ = (dfaProb n).expect (fun _ => thetaBlue ^ lcpBlueCount w₁ w₂) +
            (dfaProb n).expect (fun A => if Ebad A then (1 : ℝ) else 0) := FinProb.expect_add (dfaProb n) _ _
        _ = thetaBlue ^ lcpBlueCount w₁ w₂ + (dfaProb n).prob Ebad := by
            rw [FinProb.expect_const, FinProb.prob_eq_expect_indicator]
            congr 1; simp only [FinProb.expect]
            refine Finset.sum_congr rfl fun A _ => ?_; congr 1; split_ifs <;> rfl
    refine le_trans hexp_le (add_le_add le_rfl ?_)
    -- Bound (dfaProb n).prob Ebad ≤ 3 r^2 / n
    have hunion : (dfaProb n).prob Ebad ≤
        (dfaProb n).prob (fun A => 1 ≤ (traceWalk A ∅ {x} (List.ofFn w₁) x).2.2.1) +
        (dfaProb n).prob (fun A =>
          let r1 := traceWalk A ∅ {x} (List.ofFn w₁) x
          let u_k := applyWord A ((List.ofFn w₁).take (lcpFin w₁ w₂)) x
          1 ≤ (traceWalk A r1.1 r1.2.1 ((List.ofFn w₂).drop (lcpFin w₁ w₂)) u_k).2.2.1) :=
      FinProb.prob_or_le (dfaProb n) _ _
    have hp1 : (dfaProb n).prob (fun A => 1 ≤ (traceWalk A ∅ {x} (List.ofFn w₁) x).2.2.1) ≤
        (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)) := by
      rw [← extProb_empty (fun _ => x)]
      refine le_trans (extProb_trace_coll_ge_one (List.ofFn w₁) ∅ (fun _ => x) {x} x) ?_
      simp only [List.length_ofFn, Finset.card_singleton, Nat.cast_one]
      rw [hsum_id r, div_div, mul_comm 2 (n : ℝ)]
    have hp2 : (dfaProb n).prob (fun A =>
          let r1 := traceWalk A ∅ {x} (List.ofFn w₁) x
          let u_k := applyWord A ((List.ofFn w₁).take (lcpFin w₁ w₂)) x
          1 ≤ (traceWalk A r1.1 r1.2.1 ((List.ofFn w₂).drop (lcpFin w₁ w₂)) u_k).2.2.1) ≤
        (∑ i ∈ Finset.range r, ((1 + r : ℕ) + (i : ℝ))) / (n : ℝ) := by
      rw [← extProb_empty (fun _ => x)]
      -- Split w₁ = pref ++ tail₁ so u_k is determined after pref and S₁, V₁ after tail₁
      have hsplit1 : List.ofFn w₁ =
          (List.ofFn w₁).take (lcpFin w₁ w₂) ++ (List.ofFn w₁).drop (lcpFin w₁ w₂) :=
        (List.take_append_drop _ _).symm
      rw [extProb_congr ∅ (fun _ => x)
        (E₂ := fun A =>
          let r_pre := traceWalk A ∅ {x} ((List.ofFn w₁).take (lcpFin w₁ w₂)) x
          let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop (lcpFin w₁ w₂)) r_pre.2.2.2
          1 ≤ (traceWalk A r_tail.1 r_tail.2.1 ((List.ofFn w₂).drop (lcpFin w₁ w₂)) r_pre.2.2.2).2.2.1)
        fun A _ => by
          have hr1_eq : traceWalk A ∅ {x} (List.ofFn w₁) x =
              let r_pre := traceWalk A ∅ {x} ((List.ofFn w₁).take (lcpFin w₁ w₂)) x
              let r_tail := traceWalk A r_pre.1 r_pre.2.1 ((List.ofFn w₁).drop (lcpFin w₁ w₂)) r_pre.2.2.2
              (r_tail.1, r_tail.2.1, r_pre.2.2.1 + r_tail.2.2.1, r_tail.2.2.2) := by
            conv_lhs => rw [hsplit1]
            exact traceWalk_append A _ _ ∅ {x} x
          rw [hr1_eq]; dsimp only; rw [traceWalk_end]]
      refine extProb_trace_after_walk_le
        (fun S_pre V_pre z_pre A =>
          let r_tail := traceWalk A S_pre V_pre ((List.ofFn w₁).drop (lcpFin w₁ w₂)) z_pre
          1 ≤ (traceWalk A r_tail.1 r_tail.2.1 ((List.ofFn w₂).drop (lcpFin w₁ w₂)) z_pre).2.2.1)
        ((List.ofFn w₁).take (lcpFin w₁ w₂)) ∅ (fun _ => x) {x} x ?_
      intro S_pre g_pre V_pre z_pre hV_pre
      refine extProb_trace_after_walk_le
        (fun S1 V1 _ A => 1 ≤ (traceWalk A S1 V1 ((List.ofFn w₂).drop (lcpFin w₁ w₂)) z_pre).2.2.1)
        ((List.ofFn w₁).drop (lcpFin w₁ w₂)) S_pre g_pre V_pre z_pre ?_
      intro S1 g1 V1 _ hV1
      refine le_trans (extProb_trace_coll_ge_one ((List.ofFn w₂).drop (lcpFin w₁ w₂)) S1 g1 V1 z_pre) ?_
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have hV1_le : V1.card ≤ 1 + r := by
        have hlen1 : ((List.ofFn w₁).take (lcpFin w₁ w₂)).length +
            ((List.ofFn w₁).drop (lcpFin w₁ w₂)).length = r := by
          rw [← List.length_append, List.take_append_drop, List.length_ofFn]
        simp only [Finset.card_singleton] at hV_pre
        omega
      have hdrop_len : ((List.ofFn w₂).drop (lcpFin w₁ w₂)).length ≤ r := by
        simp only [List.length_drop, List.length_ofFn]; omega
      calc ∑ i ∈ Finset.range ((List.ofFn w₂).drop (lcpFin w₁ w₂)).length, ((V1.card : ℝ) + (i : ℝ))
          ≤ ∑ i ∈ Finset.range ((List.ofFn w₂).drop (lcpFin w₁ w₂)).length, ((1 + r : ℕ) + (i : ℝ)) :=
            Finset.sum_le_sum fun i _ => add_le_add (Nat.cast_le.mpr hV1_le) le_rfl
        _ ≤ ∑ i ∈ Finset.range r, ((1 + r : ℕ) + (i : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdrop_len) fun _ _ _ => by positivity
    have hsum2 : ∑ i ∈ Finset.range r, ((1 + r : ℕ) + (i : ℝ)) =
        (r : ℝ) * (3 * (r : ℝ) + 1) / 2 := by
      have hsplit : ∑ i ∈ Finset.range r, ((1 + r : ℕ) + (i : ℝ)) =
          ∑ i ∈ Finset.range r, ((r : ℝ) + (1 + (i : ℝ))) := by
        refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        hsum_id r]
      ring
    rw [hsum2, div_div] at hp2
    have hhr : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hcomb : (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)) +
        (r : ℝ) * (3 * (r : ℝ) + 1) / (2 * (n : ℝ)) ≤ 3 * (r : ℝ) ^ 2 / (n : ℝ) := by
      rw [← add_div]
      have hnum : (r : ℝ) * ((r : ℝ) + 1) + (r : ℝ) * (3 * (r : ℝ) + 1) ≤ 2 * (3 * (r : ℝ) ^ 2) := by
        nlinarith
      calc ((r : ℝ) * ((r : ℝ) + 1) + (r : ℝ) * (3 * (r : ℝ) + 1)) / (2 * (n : ℝ))
          ≤ (2 * (3 * (r : ℝ) ^ 2)) / (2 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 3 * (r : ℝ) ^ 2 / (n : ℝ) := by field_simp
    linarith [hunion, hp1, hp2, hcomb]
  calc (∑ x : Fin n, ∑ w₁ : Fin r → Bool, ∑ w₂ : Fin r → Bool,
          wordWeight w₁ * wordWeight w₂ *
            (dfaColorProb n thetaBlue hθ0 hθ1).prob
              (fun p => isBlueSafe p.1 p.2 (List.ofFn w₁) x ∧ isBlueSafe p.1 p.2 (List.ofFn w₂) x)) / (n : ℝ)
      ≤ (∑ _x : Fin n, ∑ w₁ : Fin r → Bool, ∑ w₂ : Fin r → Bool,
          wordWeight w₁ * wordWeight w₂ *
            (thetaBlue ^ lcpBlueCount w₁ w₂ + 3 * (r : ℝ) ^ 2 / (n : ℝ))) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ => ?_
        exact mul_le_mul_of_nonneg_left (hterm x w₁ w₂)
          (mul_nonneg (wordWeight_nonneg w₁) (wordWeight_nonneg w₂))
    _ = (∑ w₁ : Fin r → Bool, ∑ w₂ : Fin r → Bool,
          wordWeight w₁ * wordWeight w₂ * thetaBlue ^ lcpBlueCount w₁ w₂) +
          3 * (r : ℝ) ^ 2 / (n : ℝ) := by
        have hconst : ∑ w₁ : Fin r → Bool, ∑ w₂ : Fin r → Bool,
            wordWeight w₁ * wordWeight w₂ *
              (thetaBlue ^ lcpBlueCount w₁ w₂ + 3 * (r : ℝ) ^ 2 / (n : ℝ)) =
            (∑ w₁ : Fin r → Bool, ∑ w₂ : Fin r → Bool,
              wordWeight w₁ * wordWeight w₂ * thetaBlue ^ lcpBlueCount w₁ w₂) +
            3 * (r : ℝ) ^ 2 / (n : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          have h1 : ∑ w₁ : Fin r → Bool, ∑ w₂ : Fin r → Bool,
              wordWeight w₁ * wordWeight w₂ * (3 * (r : ℝ) ^ 2 / (n : ℝ)) =
              (∑ w₁ : Fin r → Bool, wordWeight w₁) * (∑ w₂ : Fin r → Bool, wordWeight w₂) *
                (3 * (r : ℝ) ^ 2 / (n : ℝ)) := by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w₁ _ => by rw [Finset.sum_mul]
          rw [h1, sum_wordWeight, one_mul, one_mul]
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hn_pos.ne']
    _ ≤ (1076 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ (2 * r)) + 3 * (r : ℝ) ^ 2 / (n : ℝ) := by
        refine add_le_add ?_ le_rfl
        refine le_trans (sum_wordWeight_lcpBlueCount_le r) ?_
        have hpow_eq : (91 / 100 : ℝ) ^ (2 * r) = (8281 / 10000 : ℝ) ^ r := by
          rw [pow_mul]; norm_num
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ## Prefix-Capped Surrogates & Deterministic Bounded Differences -/

private def constTrue {n : ℕ} : Fin n → Bool := fun _ => true

private lemma isBlueSafe_constTrue {n : ℕ} (A : BinaryDFA n) :
    ∀ (w : List Bool) (x : Fin n), isBlueSafe A constTrue w x
  | [], _ => trivial
  | _ :: ws, _ => ⟨fun _ => rfl, isBlueSafe_constTrue A ws _⟩

private lemma bluePreimageSet_subset_preimageSet {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (w : List Bool) (z : Fin n) :
    bluePreimageSet A χ w z ⊆ preimageSet A w z := by
  classical
  intro x hx
  simp only [bluePreimageSet, preimageSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.2

private lemma isPrefixCappedBlueSafe_iff_of_goodPreimage {n L K : ℕ} {A : BinaryDFA n}
    (hpre : goodPreimageEvent n L K A) (χ : Fin n → Bool) {w : List Bool} (hw : w.length ≤ L)
    (x : Fin n) :
    isPrefixCappedBlueSafe A χ K w x ↔ isBlueSafe A χ w x := by
  constructor
  · exact fun h => h.1
  · intro hb
    refine ⟨hb, fun j hj1 hj2 => ?_⟩
    have hcard := Finset.card_le_card (bluePreimageSet_subset_preimageSet A χ (w.take j) (applyWord A (w.take j) x))
    have hlen : (w.take j).length = j := List.length_take_of_le hj2
    exact le_trans hcard (hpre (applyWord A (w.take j) x) (w.take j) (by omega) (by omega))

private noncomputable def matPK {n : ℕ} (A : BinaryDFA n) (K h : ℕ) (x y : Fin n) : ℝ :=
  open Classical in
  ∑ w : Fin h → Bool, wordWeight w *
    (if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧
        applyWord A (List.ofFn w) x = y then 1 else 0)

private noncomputable def nuDistK {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K d : ℕ) (y : Fin n) : ℝ :=
  open Classical in
  (∑ x : Fin n, ∑ w : Fin d → Bool, wordWeight w *
    (if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧
        applyWord A (List.ofFn w) x = y then 1 else 0)) / (n : ℝ)

private noncomputable def muDistK {n : ℕ} (A : BinaryDFA n) (K r : ℕ) (y : Fin n) : ℝ :=
  nuDistK A constTrue K r y

private noncomputable def heavyMassGK {n : ℕ} (A : BinaryDFA n) (K : ℕ) (τ : ℝ) (h : ℕ) : ℝ :=
  (∑ x : Fin n, ∑ y : Fin n, rampG τ (matPK A K h x y)) / (n : ℝ)

private noncomputable def returnMassHK {n : ℕ} (A : BinaryDFA n) (K r : ℕ) : ℝ :=
  open Classical in
  (∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
    (if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧
        ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x then 1 else 0)) / (n : ℝ)

private noncomputable def fBlueK {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K r : ℕ) (x : Fin n) : ℝ :=
  open Classical in
  ∑ w : Fin r → Bool, wordWeight w *
    (if isPrefixCappedBlueSafe A χ K (List.ofFn w) x then 1 else 0)

private noncomputable def Z_d2K {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K r : ℕ) : ℝ :=
  (∑ x : Fin n, fBlueK A χ K r x ^ 2) / (n : ℝ)

private lemma rampG_mono {τ u v : ℝ} (hτ : 0 < τ) (huv : u ≤ v) : rampG τ u ≤ rampG τ v := by
  unfold rampG
  split_ifs <;> linarith

private lemma rampG_lipschitz {τ u v : ℝ} (hτ : 0 < τ) : |rampG τ u - rampG τ v| ≤ 2 * |u - v| := by
  unfold rampG
  rcases le_or_gt u (τ / 2) with hu1 | hu1 <;>
    rcases le_or_gt u τ with hu2 | hu2 <;>
    rcases le_or_gt v (τ / 2) with hv1 | hv1 <;>
    rcases le_or_gt v τ with hv2 | hv2 <;>
    simp only [hu1, hu2, hv1, hv2, not_le.mpr, ↓reduceIte] <;>
    rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (u - v), neg_le_abs (u - v)]

private lemma rampG_le_sq_div {τ u : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) :
    rampG τ u ≤ u ^ 2 / τ := by
  unfold rampG
  rw [le_div_iff₀ hτ]
  split_ifs with h1 h2
  · rw [zero_mul]; exact sq_nonneg u
  · nlinarith [sq_nonneg (u - τ)]
  · push Not at h2; nlinarith

private lemma matPK_nonneg {n : ℕ} (A : BinaryDFA n) (K h : ℕ) (x y : Fin n) :
    0 ≤ matPK A K h x y := by
  classical
  unfold matPK
  exact Finset.sum_nonneg fun w _ => mul_nonneg (wordWeight_nonneg w) (by split_ifs <;> norm_num)

private lemma matPK_le_matP {n : ℕ} (A : BinaryDFA n) (K h : ℕ) (x y : Fin n) :
    matPK A K h x y ≤ matPow (matP A) h x y := by
  classical
  rw [matPow_matP_eq_wordSum]
  unfold matPK
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg w)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · norm_num
  · exact le_rfl

private lemma matPK_eq_of_goodPreimage {n L K h : ℕ} {A : BinaryDFA n}
    (hpre : goodPreimageEvent n L K A) (hh : h ≤ L) (x y : Fin n) :
    matPK A K h x y = matPow (matP A) h x y := by
  classical
  rw [matPow_matP_eq_wordSum]
  unfold matPK
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  have hiff := isPrefixCappedBlueSafe_iff_of_goodPreimage hpre constTrue
    (w := List.ofFn w) (by simp [hh]) x
  simp [hiff, isBlueSafe_constTrue]

private lemma heavyMassGK_le {n : ℕ} [NeZero n] (A : BinaryDFA n) (K : ℕ) {τ : ℝ} (hτ : 0 < τ) (h : ℕ) :
    heavyMassGK A K τ h ≤ R2_walk A h / τ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold heavyMassGK R2_walk
  rw [div_div, div_le_div_iff₀ hn_pos (mul_pos hn_pos hτ)]
  have hsum : ∑ x : Fin n, ∑ y : Fin n, rampG τ (matPK A K h x y) ≤
      (∑ x : Fin n, ∑ y : Fin n, matPow (matP A) h x y ^ 2) / τ := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun y _ => ?_
    have hPnn : 0 ≤ matPow (matP A) h x y := by
      rw [matPow_matP_eq_wordSum]
      exact Finset.sum_nonneg fun w _ => mul_nonneg (wordWeight_nonneg w) (by split_ifs <;> norm_num)
    exact le_trans (rampG_mono hτ (matPK_le_matP A K h x y)) (rampG_le_sq_div hτ hPnn)
  rw [le_div_iff₀ hτ] at hsum
  nlinarith

private lemma heavyMassGK_eq_of_goodPreimage {n L K h : ℕ} {A : BinaryDFA n}
    (hpre : goodPreimageEvent n L K A) (hh : h ≤ L) (τ : ℝ) :
    heavyMassGK A K τ h = heavyMassG A τ h := by
  unfold heavyMassGK heavyMassG
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [matPK_eq_of_goodPreimage hpre hh x y]

private lemma nuDistK_nonneg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K d : ℕ) (y : Fin n) :
    0 ≤ nuDistK A χ K d y := by
  classical
  unfold nuDistK
  refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun w _ =>
    mul_nonneg (wordWeight_nonneg w) (by split_ifs <;> norm_num)) (Nat.cast_nonneg _)

private lemma nuDistK_le_nuDist {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K d : ℕ) (y : Fin n) :
    nuDistK A χ K d y ≤ nuDist A χ d y := by
  classical
  unfold nuDistK nuDist
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [matPow_matMB_eq_wordSum]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg w)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1.1, h1.2⟩ h2
  · norm_num
  · exact le_rfl

private lemma nuDistK_eq_of_goodPreimage {n L K d : ℕ} {A : BinaryDFA n}
    (hpre : goodPreimageEvent n L K A) (χ : Fin n → Bool) (hd : d ≤ L) (y : Fin n) :
    nuDistK A χ K d y = nuDist A χ d y := by
  classical
  unfold nuDistK nuDist
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [matPow_matMB_eq_wordSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  have hiff := isPrefixCappedBlueSafe_iff_of_goodPreimage hpre χ (w := List.ofFn w) (by simp [hd]) x
  simp [hiff]

private lemma muDist_eq_nuDist_constTrue {n : ℕ} (A : BinaryDFA n) (r : ℕ) (y : Fin n) :
    muDist A r y = nuDist A constTrue r y := by
  classical
  unfold muDist nuDist
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [matPow_matP_eq_wordSum, matPow_matMB_eq_wordSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [isBlueSafe_constTrue]

private lemma nuDistK_le_K_div_n {n : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool)
    {K d : ℕ} (hd : 1 ≤ d) (y : Fin n) :
    nuDistK A χ K d y ≤ (K : ℝ) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold nuDistK
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  rw [Finset.sum_comm]
  have hinner : ∀ w : Fin d → Bool,
      ∑ x : Fin n, wordWeight w *
        (if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then 1 else 0) ≤
      wordWeight w * (K : ℝ) := by
    intro w
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg w)
    rw [Finset.sum_boole]
    refine Nat.cast_le.mpr ?_
    set S := Finset.univ.filter (fun x : Fin n =>
      isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y)
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x₀, hx₀⟩
      have hx₀' := (Finset.mem_filter.mp hx₀).2
      have hsub : S ⊆ bluePreimageSet A χ (List.ofFn w) y := by
        intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx'.1.1, hx'.2⟩
      have hcap := hx₀'.1.2 d hd (by simp)
      have htake : (List.ofFn w).take d = List.ofFn w := List.take_of_length_le (by simp)
      rw [htake, hx₀'.2] at hcap
      exact le_trans (Finset.card_le_card hsub) hcap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc ∑ w : Fin d → Bool, ∑ x : Fin n, wordWeight w *
          (if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then 1 else 0)
      ≤ ∑ w : Fin d → Bool, wordWeight w * (K : ℝ) := Finset.sum_le_sum fun w _ => hinner w
    _ = (K : ℝ) := by rw [← Finset.sum_mul, sum_wordWeight, one_mul]

private lemma returnMassHK_le {n : ℕ} (A : BinaryDFA n) (K r : ℕ) :
    returnMassHK A K r ≤ returnMassH A r := by
  classical
  rw [returnMassH_eq_wordSum]
  unfold returnMassHK
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg w)
  by_cases h1 : isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x <;>
    by_cases h2 : avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x <;>
    simp [h1, h2]

private lemma returnMassHK_eq_of_goodPreimage {n L K r : ℕ} {A : BinaryDFA n}
    (hpre : goodPreimageEvent n L K A) (hr : r ≤ L) :
    returnMassHK A K r = returnMassH A r := by
  classical
  rw [returnMassH_eq_wordSum]
  unfold returnMassHK
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  congr 1
  have hiff := isPrefixCappedBlueSafe_iff_of_goodPreimage hpre constTrue
    (w := List.ofFn w) (by simp [hr]) x
  simp [hiff, isBlueSafe_constTrue]

private lemma fBlueK_bounds {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K r : ℕ) (x : Fin n) :
    0 ≤ fBlueK A χ K r x ∧ fBlueK A χ K r x ≤ 1 := by
  classical
  unfold fBlueK
  constructor
  · exact Finset.sum_nonneg fun w _ => mul_nonneg (wordWeight_nonneg w) (by split_ifs <;> norm_num)
  · calc ∑ w : Fin r → Bool, wordWeight w * (if isPrefixCappedBlueSafe A χ K (List.ofFn w) x then 1 else 0)
        ≤ ∑ w : Fin r → Bool, wordWeight w * 1 :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (wordWeight_nonneg w)
      _ = 1 := by simp [sum_wordWeight]

private lemma Z_d2K_le {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K r : ℕ) :
    Z_d2K A χ K r ≤ Z_d2 A χ r := by
  classical
  unfold Z_d2K Z_d2
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun x _ => ?_
  have hle : fBlueK A χ K r x ≤ rowSum (matPow (matMB A χ) r) x := by
    rw [rowSum_matPow_matMB_eq_wordSum]
    unfold fBlueK
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg w)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · norm_num
    · exact le_rfl
  exact pow_le_pow_left₀ (fBlueK_bounds A χ K r x).1 hle 2

private lemma Z_d2K_eq_of_goodPreimage {n L K r : ℕ} {A : BinaryDFA n}
    (hpre : goodPreimageEvent n L K A) (χ : Fin n → Bool) (hr : r ≤ L) :
    Z_d2K A χ K r = Z_d2 A χ r := by
  classical
  unfold Z_d2K Z_d2
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [rowSum_matPow_matMB_eq_wordSum]
  unfold fBlueK
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  have hiff := isPrefixCappedBlueSafe_iff_of_goodPreimage hpre χ (w := List.ofFn w) (by simp [hr]) x
  simp [hiff]

private lemma avoidsVB_congr_of_take_eq {n : ℕ} (A A' : BinaryDFA n) (v : Fin n) :
    ∀ (w : List Bool) (x : Fin n),
      (∀ j ≤ w.length, applyWord A (w.take j) x = applyWord A' (w.take j) x) →
      (avoidsVB A v w x ↔ avoidsVB A' v w x)
  | [], _, _ => Iff.rfl
  | c :: ws, x, heq => by
    have h1 : A c x = A' c x := by
      have := heq 1 (by simp)
      simpa [List.take_succ_cons, applyWord_cons, applyWord_nil] using this
    have hrec : ∀ j ≤ ws.length, applyWord A (ws.take j) (A c x) = applyWord A' (ws.take j) (A' c x) := by
      intro j hj
      have := heq (j + 1) (by simp; omega)
      simpa [List.take_succ_cons, applyWord_cons] using this
    have hrec' : ∀ j ≤ ws.length, applyWord A (ws.take j) (A c x) = applyWord A' (ws.take j) (A c x) := by
      intro j hj; rw [h1]; simpa [← h1] using hrec j hj
    have hih := avoidsVB_congr_of_take_eq A A' v ws (A c x) hrec'
    simp only [avoidsVB, h1]
    rw [← h1, hih, h1]

/-- Bounded difference for `n ‖ν_d^K‖₂²` under a single-slot change `(c, v)`. -/
private lemma diff_nuDistK_l2 {n : ℕ} [NeZero n] (A A' : BinaryDFA n) (χ χ' : Fin n → Bool)
    {K d : ℕ} (hd : 1 ≤ d) (c : Bool) (v : Fin n)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u) :
    |(n : ℝ) * l2NormSq (nuDistK A χ K d) - (n : ℝ) * l2NormSq (nuDistK A' χ' K d)| ≤
      16 * (d : ℝ) ^ 2 * (K : ℝ) ^ 2 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hl1 : ∑ y : Fin n, |nuDistK A χ K d y - nuDistK A' χ' K d y| ≤
      8 * (d : ℝ) ^ 2 * (K : ℝ) / (n : ℝ) := by
    have hterm_y : ∀ y : Fin n,
        |nuDistK A χ K d y - nuDistK A' χ' K d y| ≤
        (∑ w : Fin d → Bool, wordWeight w *
          ∑ x : Fin n, |(if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
            (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)|) / (n : ℝ) := by
      intro y
      unfold nuDistK
      rw [← sub_div, abs_div, abs_of_pos hn_pos]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have hswap : (∑ x : Fin n, ∑ w : Fin d → Bool, wordWeight w *
            (if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0)) -
          (∑ x : Fin n, ∑ w : Fin d → Bool, wordWeight w *
            (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)) =
          ∑ w : Fin d → Bool, ∑ x : Fin n,
            (wordWeight w * (if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
             wordWeight w * (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun x w => wordWeight w * (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0))]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => (Finset.sum_sub_distrib _ _).symm
      rw [hswap]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w _ => ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (wordWeight_nonneg w)]
    calc ∑ y : Fin n, |nuDistK A χ K d y - nuDistK A' χ' K d y|
        ≤ (∑ y : Fin n, ∑ w : Fin d → Bool, wordWeight w *
            ∑ x : Fin n, |(if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
              (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)|) / (n : ℝ) := by
          rw [Finset.sum_div]; exact Finset.sum_le_sum fun y _ => hterm_y y
      _ = (∑ w : Fin d → Bool, wordWeight w *
            ∑ x : Fin n, ∑ y : Fin n,
              |(if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
                (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)|) / (n : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (∑ w : Fin d → Bool, wordWeight w * (8 * (d : ℝ) ^ 2 * (K : ℝ))) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg w)) hn_pos.le
          set D := Finset.univ.filter (fun x : Fin n =>
            (isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧
              (¬ isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∨
                ∃ j ≤ (List.ofFn w).length, applyWord A ((List.ofFn w).take j) x ≠ applyWord A' ((List.ofFn w).take j) x)) ∨
            (isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧
              (¬ isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∨
                ∃ j ≤ (List.ofFn w).length, applyWord A ((List.ofFn w).take j) x ≠ applyWord A' ((List.ofFn w).take j) x)))
          have hcard : (D.card : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (K : ℝ) := by
            have hm := master_trajectory_perturbation A A' χ χ' K v c hA hχ (List.ofFn w) (by simp [hd])
            simpa [D] using hm
          have hx_le : ∀ x : Fin n,
              ∑ y : Fin n,
                |(if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
                  (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)| ≤
              if x ∈ D then 2 else 0 := by
            intro x
            by_cases hx : x ∈ D
            · simp only [hx, ↓reduceIte]
              have htri : ∀ y : Fin n,
                  |(if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
                    (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)| ≤
                  (if applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) +
                  (if applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0) := by
                intro y
                by_cases h1 : isPrefixCappedBlueSafe A χ K (List.ofFn w) x <;>
                  by_cases h2 : applyWord A (List.ofFn w) x = y <;>
                  by_cases h3 : isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x <;>
                  by_cases h4 : applyWord A' (List.ofFn w) x = y <;>
                  simp [h1, h2, h3, h4]
              calc _ ≤ ∑ y : Fin n, ((if applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) +
                        (if applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)) :=
                    Finset.sum_le_sum fun y _ => htri y
                _ = 2 := by rw [Finset.sum_add_distrib]; simp; norm_num
            · simp only [hx, ↓reduceIte]
              have hzero : ∀ y : Fin n,
                  (if isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
                  (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0) = 0 := by
                intro y
                simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                by_cases h1 : isPrefixCappedBlueSafe A χ K (List.ofFn w) x
                · have h2 : isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x := by tauto
                  have heq : applyWord A (List.ofFn w) x = applyWord A' (List.ofFn w) x := by
                    by_contra hne
                    apply hx
                    left; refine ⟨h1, Or.inr ⟨(List.ofFn w).length, le_rfl, ?_⟩⟩
                    rw [List.take_length]; exact hne
                  simp [h1, h2, heq]
                · have h2 : ¬ isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x := by tauto
                  simp [h1, h2]
              simp [hzero]
          calc ∑ x : Fin n, ∑ y : Fin n, _ ≤ ∑ x : Fin n, if x ∈ D then (2 : ℝ) else 0 :=
                Finset.sum_le_sum fun x _ => hx_le x
            _ = 2 * (D.card : ℝ) := by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
                have hf : Finset.univ.filter (fun x : Fin n => x ∈ D) = D := by ext x; simp
                rw [hf]; ring
            _ ≤ 8 * (d : ℝ) ^ 2 * (K : ℝ) := by linarith
      _ = 8 * (d : ℝ) ^ 2 * (K : ℝ) / (n : ℝ) := by
          rw [← Finset.sum_mul, sum_wordWeight, one_mul]
  rw [← mul_sub, abs_mul, abs_of_pos hn_pos]
  unfold l2NormSq
  rw [← Finset.sum_sub_distrib]
  have hsq_diff : |∑ y : Fin n, (nuDistK A χ K d y ^ 2 - nuDistK A' χ' K d y ^ 2)| ≤
      (2 * (K : ℝ) / (n : ℝ)) * ∑ y : Fin n, |nuDistK A χ K d y - nuDistK A' χ' K d y| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [sq_sub_sq, abs_mul]
    have h1 := nuDistK_le_K_div_n A χ (K := K) hd y
    have h2 := nuDistK_le_K_div_n A' χ' (K := K) hd y
    have h1nn := nuDistK_nonneg A χ K d y
    have h2nn := nuDistK_nonneg A' χ' K d y
    rw [abs_of_nonneg (add_nonneg h1nn h2nn)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hsum_k : (K : ℝ) / (n : ℝ) + (K : ℝ) / (n : ℝ) = 2 * (K : ℝ) / (n : ℝ) := by ring
    linarith only [h1, h2, hsum_k]
  calc (n : ℝ) * |∑ y : Fin n, (nuDistK A χ K d y ^ 2 - nuDistK A' χ' K d y ^ 2)|
      ≤ (n : ℝ) * ((2 * (K : ℝ) / (n : ℝ)) * ∑ y : Fin n, |nuDistK A χ K d y - nuDistK A' χ' K d y|) :=
        mul_le_mul_of_nonneg_left hsq_diff hn_pos.le
    _ = 2 * (K : ℝ) * ∑ y : Fin n, |nuDistK A χ K d y - nuDistK A' χ' K d y| := by field_simp
    _ ≤ 2 * (K : ℝ) * (8 * (d : ℝ) ^ 2 * (K : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = 16 * (d : ℝ) ^ 2 * (K : ℝ) ^ 2 / (n : ℝ) := by ring

/-- Bounded difference for `G_τ^K(h)` under a single-slot change `(c, v)`. -/
private lemma diff_heavyMassGK {n : ℕ} [NeZero n] (A A' : BinaryDFA n)
    {K h : ℕ} (hh : 1 ≤ h) {τ : ℝ} (hτ : 0 < τ) (c : Bool) (v : Fin n)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u) :
    |heavyMassGK A K τ h - heavyMassGK A' K τ h| ≤ 16 * (h : ℝ) ^ 2 * (K : ℝ) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold heavyMassGK
  rw [← sub_div, abs_div, abs_of_pos hn_pos]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hxy : ∑ x : Fin n, |∑ y : Fin n, rampG τ (matPK A K h x y) - ∑ y : Fin n, rampG τ (matPK A' K h x y)| ≤
      2 * ∑ x : Fin n, ∑ y : Fin n, |matPK A K h x y - matPK A' K h x y| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => rampG_lipschitz hτ)
  refine le_trans hxy ?_
  have hl1 : ∑ x : Fin n, ∑ y : Fin n, |matPK A K h x y - matPK A' K h x y| ≤
      8 * (h : ℝ) ^ 2 * (K : ℝ) := by
    have hterm : ∀ x y : Fin n,
        |matPK A K h x y - matPK A' K h x y| ≤
        ∑ w : Fin h → Bool, wordWeight w *
          |(if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
            (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)| := by
      intro x y
      unfold matPK
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (wordWeight_nonneg w)]
    calc ∑ x : Fin n, ∑ y : Fin n, |matPK A K h x y - matPK A' K h x y|
        ≤ ∑ x : Fin n, ∑ y : Fin n, ∑ w : Fin h → Bool, wordWeight w *
            |(if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
              (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)| :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
      _ = ∑ w : Fin h → Bool, wordWeight w * ∑ x : Fin n, ∑ y : Fin n,
            |(if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
              (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)| := by
          have h1 : ∀ x : Fin n,
              ∑ y : Fin n, ∑ w : Fin h → Bool, wordWeight w *
                |(if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
                  (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)| =
              ∑ w : Fin h → Bool, wordWeight w * ∑ y : Fin n,
                |(if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
                  (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)| := by
            intro x; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ w : Fin h → Bool, wordWeight w * (8 * (h : ℝ) ^ 2 * (K : ℝ)) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg w)
          set D := Finset.univ.filter (fun x : Fin n =>
            (isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧
              (¬ isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∨
                ∃ j ≤ (List.ofFn w).length, applyWord A ((List.ofFn w).take j) x ≠ applyWord A' ((List.ofFn w).take j) x)) ∨
            (isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧
              (¬ isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∨
                ∃ j ≤ (List.ofFn w).length, applyWord A ((List.ofFn w).take j) x ≠ applyWord A' ((List.ofFn w).take j) x)))
          have hcard : (D.card : ℝ) ≤ 4 * (h : ℝ) ^ 2 * (K : ℝ) := by
            have hm := master_trajectory_perturbation A A' constTrue constTrue K v c hA (fun _ _ => rfl)
              (List.ofFn w) (by simp [hh])
            simpa [D] using hm
          have hx_le : ∀ x : Fin n,
              ∑ y : Fin n,
                |(if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
                  (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)| ≤
              if x ∈ D then 2 else 0 := by
            intro x
            by_cases hx : x ∈ D
            · simp only [hx, ↓reduceIte]
              have htri : ∀ y : Fin n,
                  |(if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
                    (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)| ≤
                  (if applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) +
                  (if applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0) := by
                intro y
                by_cases h1 : isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x <;>
                  by_cases h2 : applyWord A (List.ofFn w) x = y <;>
                  by_cases h3 : isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x <;>
                  by_cases h4 : applyWord A' (List.ofFn w) x = y <;>
                  simp [h1, h2, h3, h4]
              calc _ ≤ ∑ y : Fin n, ((if applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) +
                        (if applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0)) :=
                    Finset.sum_le_sum fun y _ => htri y
                _ = 2 := by rw [Finset.sum_add_distrib]; simp; norm_num
            · simp only [hx, ↓reduceIte]
              have hzero : ∀ y : Fin n,
                  (if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧ applyWord A (List.ofFn w) x = y then (1 : ℝ) else 0) -
                  (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧ applyWord A' (List.ofFn w) x = y then (1 : ℝ) else 0) = 0 := by
                intro y
                simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                by_cases h1 : isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x
                · have h2 : isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x := by tauto
                  have heq : applyWord A (List.ofFn w) x = applyWord A' (List.ofFn w) x := by
                    by_contra hne
                    apply hx
                    left; refine ⟨h1, Or.inr ⟨(List.ofFn w).length, le_rfl, ?_⟩⟩
                    rw [List.take_length]; exact hne
                  simp [h1, h2, heq]
                · have h2 : ¬ isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x := by tauto
                  simp [h1, h2]
              simp [hzero]
          calc ∑ x : Fin n, ∑ y : Fin n, _ ≤ ∑ x : Fin n, if x ∈ D then (2 : ℝ) else 0 :=
                Finset.sum_le_sum fun x _ => hx_le x
            _ = 2 * (D.card : ℝ) := by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
                have hf : Finset.univ.filter (fun x : Fin n => x ∈ D) = D := by ext x; simp
                rw [hf]; ring
            _ ≤ 8 * (h : ℝ) ^ 2 * (K : ℝ) := by linarith
      _ = 8 * (h : ℝ) ^ 2 * (K : ℝ) := by rw [← Finset.sum_mul, sum_wordWeight, one_mul]
  linarith

/-- Bounded difference for `H_r^K` under a single-slot change `(c, v)`. -/
private lemma diff_returnMassHK {n : ℕ} [NeZero n] (A A' : BinaryDFA n)
    {K r : ℕ} (hr : 1 ≤ r) (c : Bool) (v : Fin n)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u) :
    |returnMassHK A K r - returnMassHK A' K r| ≤ 4 * (r : ℝ) ^ 2 * (K : ℝ) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold returnMassHK
  rw [← sub_div, abs_div, abs_of_pos hn_pos]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  have hswap : (∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
        (if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧
            ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0)) -
      (∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
        (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧
            ¬ avoidsVB A' (applyWord A' (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0)) =
      ∑ w : Fin r → Bool, ∑ x : Fin n,
        (wordWeight w * (if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧
            ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0) -
         wordWeight w * (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧
            ¬ avoidsVB A' (applyWord A' (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x w => wordWeight w * (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧
          ¬ avoidsVB A' (applyWord A' (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => (Finset.sum_sub_distrib _ _).symm
  rw [hswap]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ w : Fin r → Bool, _
      ≤ ∑ w : Fin r → Bool, wordWeight w * (4 * (r : ℝ) ^ 2 * (K : ℝ)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        set D := Finset.univ.filter (fun x : Fin n =>
          (isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧
            (¬ isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∨
              ∃ j ≤ (List.ofFn w).length, applyWord A ((List.ofFn w).take j) x ≠ applyWord A' ((List.ofFn w).take j) x)) ∨
          (isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧
            (¬ isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∨
              ∃ j ≤ (List.ofFn w).length, applyWord A ((List.ofFn w).take j) x ≠ applyWord A' ((List.ofFn w).take j) x)))
        have hcard : (D.card : ℝ) ≤ 4 * (r : ℝ) ^ 2 * (K : ℝ) := by
          have hm := master_trajectory_perturbation A A' constTrue constTrue K v c hA (fun _ _ => rfl)
            (List.ofFn w) (by simp [hr])
          simpa [D] using hm
        have hx_le : ∀ x : Fin n,
            |wordWeight w * (if isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x ∧
                ¬ avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0) -
              wordWeight w * (if isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x ∧
                ¬ avoidsVB A' (applyWord A' (List.ofFn w) x) (List.ofFn w) x then (1 : ℝ) else 0)| ≤
            if x ∈ D then wordWeight w else 0 := by
          intro x
          rw [← mul_sub, abs_mul, abs_of_nonneg (wordWeight_nonneg w)]
          by_cases hx : x ∈ D
          · simp only [hx, ↓reduceIte]
            refine mul_le_of_le_one_right (wordWeight_nonneg w) ?_
            split_ifs <;> norm_num
          · simp only [hx, ↓reduceIte]
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            by_cases h1 : isPrefixCappedBlueSafe A constTrue K (List.ofFn w) x
            · have h2 : isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x := by tauto
              have htake : ∀ j ≤ (List.ofFn w).length,
                  applyWord A ((List.ofFn w).take j) x = applyWord A' ((List.ofFn w).take j) x := by
                intro j hj
                by_contra hne
                exact hx (Or.inl ⟨h1, Or.inr ⟨j, hj, hne⟩⟩)
              have hend : applyWord A (List.ofFn w) x = applyWord A' (List.ofFn w) x := by
                have := htake (List.ofFn w).length le_rfl
                rwa [List.take_length] at this
              have hav : avoidsVB A (applyWord A (List.ofFn w) x) (List.ofFn w) x ↔
                  avoidsVB A' (applyWord A' (List.ofFn w) x) (List.ofFn w) x := by
                rw [hend]
                exact avoidsVB_congr_of_take_eq A A' (applyWord A' (List.ofFn w) x) (List.ofFn w) x htake
              simp [h1, h2, hav]
            · have h2 : ¬ isPrefixCappedBlueSafe A' constTrue K (List.ofFn w) x := by tauto
              simp [h1, h2]
        calc ∑ x : Fin n, _ ≤ ∑ x : Fin n, if x ∈ D then wordWeight w else 0 :=
              Finset.sum_le_sum fun x _ => hx_le x
          _ = wordWeight w * (D.card : ℝ) := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
              have hf : Finset.univ.filter (fun x : Fin n => x ∈ D) = D := by ext x; simp
              rw [hf, mul_comm]
          _ ≤ wordWeight w * (4 * (r : ℝ) ^ 2 * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard (wordWeight_nonneg w)
    _ = 4 * (r : ℝ) ^ 2 * (K : ℝ) := by rw [← Finset.sum_mul, sum_wordWeight, one_mul]

/-- Bounded difference for `Z_{r,2}^K` under a single-slot change `(c, v)`. -/
private lemma diff_Z_d2K {n : ℕ} [NeZero n] (A A' : BinaryDFA n) (χ χ' : Fin n → Bool)
    {K r : ℕ} (hr : 1 ≤ r) (c : Bool) (v : Fin n)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u) :
    |Z_d2K A χ K r - Z_d2K A' χ' K r| ≤ 8 * (r : ℝ) ^ 2 * (K : ℝ) / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold Z_d2K
  rw [← sub_div, abs_div, abs_of_pos hn_pos]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hsq : ∑ x : Fin n, |fBlueK A χ K r x ^ 2 - fBlueK A' χ' K r x ^ 2| ≤
      2 * ∑ x : Fin n, |fBlueK A χ K r x - fBlueK A' χ' K r x| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [sq_sub_sq, abs_mul]
    have h1 := fBlueK_bounds A χ K r x
    have h2 := fBlueK_bounds A' χ' K r x
    rw [abs_of_nonneg (add_nonneg h1.1 h2.1)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  refine le_trans hsq ?_
  have hl1 : ∑ x : Fin n, |fBlueK A χ K r x - fBlueK A' χ' K r x| ≤ 4 * (r : ℝ) ^ 2 * (K : ℝ) := by
    have hterm : ∀ x : Fin n,
        |fBlueK A χ K r x - fBlueK A' χ' K r x| ≤
        ∑ w : Fin r → Bool, wordWeight w *
          |(if isPrefixCappedBlueSafe A χ K (List.ofFn w) x then (1 : ℝ) else 0) -
            (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x then (1 : ℝ) else 0)| := by
      intro x
      unfold fBlueK
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (wordWeight_nonneg w)]
    calc ∑ x : Fin n, |fBlueK A χ K r x - fBlueK A' χ' K r x|
        ≤ ∑ x : Fin n, ∑ w : Fin r → Bool, wordWeight w *
            |(if isPrefixCappedBlueSafe A χ K (List.ofFn w) x then (1 : ℝ) else 0) -
              (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x then (1 : ℝ) else 0)| :=
          Finset.sum_le_sum fun x _ => hterm x
      _ = ∑ w : Fin r → Bool, wordWeight w * ∑ x : Fin n,
            |(if isPrefixCappedBlueSafe A χ K (List.ofFn w) x then (1 : ℝ) else 0) -
              (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x then (1 : ℝ) else 0)| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ w : Fin r → Bool, wordWeight w * (4 * (r : ℝ) ^ 2 * (K : ℝ)) := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg w)
          set D := Finset.univ.filter (fun x : Fin n =>
            (isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∧
              (¬ isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∨
                ∃ j ≤ (List.ofFn w).length, applyWord A ((List.ofFn w).take j) x ≠ applyWord A' ((List.ofFn w).take j) x)) ∨
            (isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x ∧
              (¬ isPrefixCappedBlueSafe A χ K (List.ofFn w) x ∨
                ∃ j ≤ (List.ofFn w).length, applyWord A ((List.ofFn w).take j) x ≠ applyWord A' ((List.ofFn w).take j) x)))
          have hcard : (D.card : ℝ) ≤ 4 * (r : ℝ) ^ 2 * (K : ℝ) := by
            have hm := master_trajectory_perturbation A A' χ χ' K v c hA hχ (List.ofFn w) (by simp [hr])
            simpa [D] using hm
          have hx_le : ∀ x : Fin n,
              |(if isPrefixCappedBlueSafe A χ K (List.ofFn w) x then (1 : ℝ) else 0) -
                (if isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x then (1 : ℝ) else 0)| ≤
              if x ∈ D then 1 else 0 := by
            intro x
            by_cases hx : x ∈ D
            · simp only [hx, ↓reduceIte]; split_ifs <;> norm_num
            · simp only [hx, ↓reduceIte]
              simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              by_cases h1 : isPrefixCappedBlueSafe A χ K (List.ofFn w) x
              · have h2 : isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x := by tauto
                simp [h1, h2]
              · have h2 : ¬ isPrefixCappedBlueSafe A' χ' K (List.ofFn w) x := by tauto
                simp [h1, h2]
          calc ∑ x : Fin n, _ ≤ ∑ x : Fin n, if x ∈ D then (1 : ℝ) else 0 :=
                Finset.sum_le_sum fun x _ => hx_le x
            _ = (D.card : ℝ) := by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
                have hf : Finset.univ.filter (fun x : Fin n => x ∈ D) = D := by ext x; simp
                rw [hf]
            _ ≤ 4 * (r : ℝ) ^ 2 * (K : ℝ) := hcard
      _ = 4 * (r : ℝ) ^ 2 * (K : ℝ) := by rw [← Finset.sum_mul, sum_wordWeight, one_mul]
  linarith

/-- Helper: `exp(-12 * log n) ≤ (1/2) * n^(-10)` for `n ≥ N₀`. -/
private lemma exp_neg_12_log_le_half_n_neg10 {n : ℕ} (hn : N0 ≤ n) :
    Real.exp (-(12 * Real.log (n : ℝ))) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by
  have hn_pos := n_pos_of_N0 hn
  have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    have h500 := n_ge_pow_500 hn
    have h2_le_500 : (2 : ℝ) ≤ (2 : ℝ) ^ (500 : ℕ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (500 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := le_trans h2_le_500 h500
    nlinarith only [hn2]
  have hexp : Real.exp (-(12 * Real.log (n : ℝ))) = ((n : ℝ) ^ (12 : ℕ))⁻¹ := by
    rw [Real.exp_neg, show (12 : ℝ) * Real.log (n : ℝ) = ((12 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
      ← Real.log_pow, Real.exp_log (pow_pos hn_pos 12)]
  have hpow : (n : ℝ) ^ (-(10 : ℤ)) = ((n : ℝ) ^ (10 : ℕ))⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [hexp, hpow]
  have h12 : (n : ℝ) ^ (12 : ℕ) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (10 : ℕ) := by ring
  rw [h12, mul_inv]
  have hinv : ((n : ℝ) ^ (2 : ℕ))⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h2
  exact mul_le_mul_of_nonneg_right hinv (by positivity)

/-- Helper: `L_max^4 * K_pre^4 * log n ≤ 2^(-120) * n` for `n ≥ N₀`. -/
private lemma polylog_le_n_quarter {n : ℕ} (hn : N0 ≤ n) :
    ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ) ≤
      (n : ℝ) / (2 : ℝ) ^ (100 : ℕ) := by
  have hln := log_ge_346 hn
  have hL := L_max_le_12_log_sq hn
  have hK := K_pre_le_5000_log_6 hn
  have hL1 : (L_max n : ℝ) + 1 ≤ 13 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hL, hln]
  have hL4 : ((L_max n : ℝ) + 1) ^ 4 ≤ (13 : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 8 := by
    calc ((L_max n : ℝ) + 1) ^ 4 ≤ (13 * (Real.log (n : ℝ)) ^ 2) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hL1 4
      _ = (13 : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 8 := by ring
  have hK4 : (K_pre n : ℝ) ^ 4 ≤ (5000 : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 24 := by
    calc (K_pre n : ℝ) ^ 4 ≤ (5000 * (Real.log (n : ℝ)) ^ 6) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hK 4
      _ = (5000 : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 24 := by ring
  have h33 := log_pow_le_quarter_exp hn 33
  have hdiv := n_div_quarter_exp_ge hn
  have hexp_pos : 0 < Real.exp (Real.log (n : ℝ) / 4) := Real.exp_pos _
  have hconst : (13 : ℝ) ^ 4 * (5000 : ℝ) ^ 4 * ((4 : ℝ) ^ 33 * ((33 : ℕ).factorial : ℝ)) ≤
      (2 : ℝ) ^ (256 : ℕ) := by norm_num [Nat.factorial]
  have h256_375 : (2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (100 : ℕ) ≤ (2 : ℝ) ^ (375 : ℕ) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hprod : ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ) ≤
      (2 : ℝ) ^ (256 : ℕ) * Real.exp (Real.log (n : ℝ) / 4) := by
    have h1 : ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ) ≤
        ((13 : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 8) * ((5000 : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 24) *
          Real.log (n : ℝ) := by
      have hnn1 : 0 ≤ ((L_max n : ℝ) + 1) ^ 4 := by positivity
      have hnn2 : 0 ≤ (K_pre n : ℝ) ^ 4 := by positivity
      have hnn3 : 0 ≤ Real.log (n : ℝ) := by linarith only [hln]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hL4 hK4 hnn2 (by positivity)) hnn3
    have h2 : ((13 : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 8) * ((5000 : ℝ) ^ 4 * (Real.log (n : ℝ)) ^ 24) *
        Real.log (n : ℝ) = ((13 : ℝ) ^ 4 * (5000 : ℝ) ^ 4) * (Real.log (n : ℝ)) ^ 33 := by ring
    rw [h2] at h1
    calc ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)
        ≤ ((13 : ℝ) ^ 4 * (5000 : ℝ) ^ 4) *
            ((4 : ℝ) ^ 33 * ((33 : ℕ).factorial : ℝ) * Real.exp (Real.log (n : ℝ) / 4)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h33 (by positivity))
      _ = ((13 : ℝ) ^ 4 * (5000 : ℝ) ^ 4 * ((4 : ℝ) ^ 33 * ((33 : ℕ).factorial : ℝ))) *
            Real.exp (Real.log (n : ℝ) / 4) := by ring
      _ ≤ (2 : ℝ) ^ (256 : ℕ) * Real.exp (Real.log (n : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hconst hexp_pos.le
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hexp_pos] at hdiv
  calc (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) * (2 : ℝ) ^ (100 : ℕ)
      ≤ ((2 : ℝ) ^ (256 : ℕ) * Real.exp (Real.log (n : ℝ) / 4)) * (2 : ℝ) ^ (100 : ℕ) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = ((2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (100 : ℕ)) * Real.exp (Real.log (n : ℝ) / 4) := by ring
    _ ≤ (2 : ℝ) ^ (375 : ℕ) * Real.exp (Real.log (n : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h256_375 hexp_pos.le
    _ ≤ (n : ℝ) := hdiv

set_option maxHeartbeats 800000 in
/-- Lemma 5.1(2) (Concentration): On `G_pre(L_max, K_pre)`, each of the six events
`G_{L2}, G_{G_τ}, G_red, G_ret, E_ν, E_{Z2}` fails with probability `≤ n^{-10}` for `n ≥ N₀`. -/
theorem lemma5_1_concentration (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    let P := dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])
    P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGL2 n p.1) ≤ (n : ℝ) ^ (-(10 : ℤ)) ∧
    P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGGtau n p.1) ≤ (n : ℝ) ^ (-(10 : ℤ)) ∧
    P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGred n p.1 p.2) ≤ (n : ℝ) ^ (-(10 : ℤ)) ∧
    P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGret n p.1) ≤ (n : ℝ) ^ (-(10 : ℤ)) ∧
    P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventEnu n p.1 p.2) ≤ (n : ℝ) ^ (-(10 : ℤ)) ∧
    P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventEZ2 n p.1 p.2) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
  intro P
  have hn_pos := n_pos_of_N0 hn
  have hln := log_ge_346 hn
  have hL_le := L_max_le_12_log_sq hn
  have hK_le := K_pre_le_5000_log_6 hn
  have hpoly := polylog_le_n_quarter hn
  have hK_pos : (1 : ℝ) ≤ (K_pre n : ℝ) := by
    have h1 : (1 : ℝ) ≤ 2 * ((L_max n : ℝ) + 1) ^ 2 *
        (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) := by
      have hl2 := log_two_bounds.1
      have hLnn : (0 : ℝ) ≤ (L_max n : ℝ) := Nat.cast_nonneg _
      have hsq : (1 : ℝ) ≤ ((L_max n : ℝ) + 1) ^ 2 := by nlinarith only [hLnn]
      have hfac : (1 : ℝ) ≤ ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) := by
        nlinarith only [hln, hl2, hLnn]
      nlinarith only [hsq, hfac]
    exact le_trans h1 (Nat.le_ceil _)
  have hL_pos : (1 : ℝ) ≤ (L_max n : ℝ) := by
    have hD := D_nu_le_L_max hn
    have : (1 : ℕ) ≤ L_max n := le_trans (by unfold D_nu; omega) hD
    exact_mod_cast this
  have hL1_le_n : ((L_max n : ℝ) + 1) ≤ (n : ℝ) := by
    have hL1ge : (1 : ℝ) ≤ (L_max n : ℝ) + 1 := by linarith only [hL_pos]
    have hK4ge : (1 : ℝ) ≤ (K_pre n : ℝ) ^ 4 := one_le_pow₀ hK_pos
    have hL3ge : (1 : ℝ) ≤ ((L_max n : ℝ) + 1) ^ 3 := one_le_pow₀ hL1ge
    have hlnge : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hln]
    have h1 : ((L_max n : ℝ) + 1) ≤ ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ) := by
      have ha : (L_max n : ℝ) + 1 ≤ ((L_max n : ℝ) + 1) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hL3ge (by linarith only [hL1ge] : 0 ≤ (L_max n : ℝ) + 1)
        linarith only [this, show ((L_max n : ℝ) + 1) * ((L_max n : ℝ) + 1) ^ 3 = ((L_max n : ℝ) + 1) ^ 4 by ring]
      have hb : ((L_max n : ℝ) + 1) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 :=
        le_mul_of_one_le_right (by positivity) hK4ge
      have hc : ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 ≤
          ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlnge
      linarith only [ha, hb, hc]
    have h2 : (n : ℝ) / (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) :=
      div_le_self hn_pos.le (by norm_num)
    linarith only [h1, hpoly, h2]
  -- Useful helper: `((L_max + 1)^4 / n) ≤ 2^(-100)`
  have hL4_div_n : ((L_max n : ℝ) + 1) ^ 4 / (n : ℝ) ≤ 1 / (2 : ℝ) ^ (100 : ℕ) := by
    rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
    have hK4ge : (1 : ℝ) ≤ (K_pre n : ℝ) ^ 4 := one_le_pow₀ hK_pos
    have hlnge : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hln]
    have h1 : ((L_max n : ℝ) + 1) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ) := by
      have hb : ((L_max n : ℝ) + 1) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 :=
        le_mul_of_one_le_right (by positivity) hK4ge
      have hc : ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 ≤
          ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlnge
      linarith only [hb, hc]
    rw [le_div_iff₀ (by positivity)] at hpoly
    nlinarith only [h1, hpoly, show (0 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by positivity]
  -- 1. eventGL2 (with extra factor 1/2 so eventGred can reuse it!)
  have hGL2_half :
      (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGL2 n A) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by
    have hsub : (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGL2 n A) ≤
        (dfaProb n).prob (fun A => ∃ r ∈ Finset.range (t1Param n + 1),
          goodPreimageEvent n (L_max n) (K_pre n) A ∧ (222 / 100 : ℝ) < (n : ℝ) * l2NormSq (muDist A r)) := by
      refine FinProb.prob_mono _ fun A ⟨hpre, hnot⟩ => ?_
      unfold eventGL2 at hnot
      push Not at hnot
      rcases hnot with ⟨r, hr, hgt⟩
      exact ⟨r, Finset.mem_range.mpr (by omega), hpre, hgt⟩
    refine le_trans hsub (le_trans (FinProb.prob_exists_finset_le _ _ _) ?_)
    have hterm : ∀ r ∈ Finset.range (t1Param n + 1),
        (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧
          (222 / 100 : ℝ) < (n : ℝ) * l2NormSq (muDist A r)) ≤
        Real.exp (-(13 * Real.log (n : ℝ))) := by
      intro r hr
      have hr_le : r ≤ t1Param n := by have := Finset.mem_range.mp hr; omega
      have hr_L : r ≤ L_max n := le_trans hr_le (t1Param_le_L_max hn)
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · -- r = 0: n * l2NormSq (muDist A 0) = 1 ≤ 2.22
        have hzero : (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧
            (222 / 100 : ℝ) < (n : ℝ) * l2NormSq (muDist A 0)) = 0 := by
          have hfalse : ∀ A : BinaryDFA n, ¬ (goodPreimageEvent n (L_max n) (K_pre n) A ∧
              (222 / 100 : ℝ) < (n : ℝ) * l2NormSq (muDist A 0)) := by
            intro A ⟨_, hgt⟩
            have hmu0 : ∀ y : Fin n, muDist A 0 y = 1 / (n : ℝ) := by
              intro y; simp [muDist, matPow]
            have hl2 : (n : ℝ) * l2NormSq (muDist A 0) = 1 := by
              unfold l2NormSq
              simp_rw [hmu0]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp
            linarith only [hgt, hl2]
          classical
          simp [FinProb.prob, hfalse]
        rw [hzero]; positivity
      · -- 1 ≤ r ≤ L_max n
        set f : BinaryDFA n → ℝ := fun A => (n : ℝ) * l2NormSq (muDistK A (K_pre n) r)
        have hmean : (dfaProb n).expect f ≤ 218 / 100 := by
          have hle : (dfaProb n).expect f ≤ (dfaProb n).expect (fun A => (n : ℝ) * l2NormSq (muDist A r)) := by
            refine FinProb.expect_mono _ fun A => mul_le_mul_of_nonneg_left ?_ hn_pos.le
            refine Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (nuDistK_nonneg A constTrue (K_pre n) r y) ?_ 2
            rw [muDist_eq_nuDist_constTrue]
            exact nuDistK_le_nuDist A constTrue (K_pre n) r y
          have hexp := expect_muDist_l2_le (n := n) r
          have hγ : (1 - gammaAlpha ^ (r + 1)) / (1 - gammaAlpha) ≤ 2171 / 1000 := by
            have hpow_nn : 0 ≤ (337 / 625 : ℝ) ^ (r + 1) := by positivity
            unfold gammaAlpha
            rw [div_le_iff₀ (by norm_num)]
            linarith only [hpow_nn]
          have herr : 8 * ((r : ℝ) + 1) ^ 4 / (n : ℝ) ≤ 1 / 1000 := by
            have hr1 : (r : ℝ) + 1 ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show r + 1 ≤ L_max n + 1 by omega)
            have hr4 : ((r : ℝ) + 1) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hr1 4
            have h1 : 8 * ((r : ℝ) + 1) ^ 4 / (n : ℝ) ≤ 8 * (((L_max n : ℝ) + 1) ^ 4 / (n : ℝ)) := by
              rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr4 hn_pos.le) (by norm_num)
            have h2 : (8 : ℝ) / (2 : ℝ) ^ (100 : ℕ) ≤ 1 / 1000 := by norm_num
            linarith only [h1, hL4_div_n, h2]
          linarith only [hle, hexp, hγ, herr]
        have hmono : (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧
            (222 / 100 : ℝ) < (n : ℝ) * l2NormSq (muDist A r)) ≤
            (dfaProb n).prob (fun A => (4 / 100 : ℝ) ≤ f A - (dfaProb n).expect f) := by
          refine FinProb.prob_mono _ fun A ⟨hpre, hgt⟩ => ?_
          have heq : f A = (n : ℝ) * l2NormSq (muDist A r) := by
            dsimp [f]; congr 1; unfold l2NormSq
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [muDist_eq_nuDist_constTrue, muDistK, nuDistK_eq_of_goodPreimage hpre constTrue hr_L y]
          linarith only [heq, hgt, hmean]
        set C : ℝ := 16 * (r : ℝ) ^ 2 * (K_pre n : ℝ) ^ 2 / (n : ℝ)
        have hC_pos : 0 < C := by
          have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
          positivity
        have hmc := mcdiarmid_dfaProb_upper f hC_pos (show (0 : ℝ) ≤ 4 / 100 by norm_num)
          (fun A A' c v hA => diff_nuDistK_l2 A A' constTrue constTrue hr_pos c v hA (fun _ _ => rfl))
        refine le_trans hmono (le_trans hmc (Real.exp_le_exp.mpr ?_))
        have hden : (n : ℝ) * C ^ 2 ≤ 256 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ) := by
          have hr1 : (r : ℝ) ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show r ≤ L_max n + 1 by omega)
          have hr4 : (r : ℝ) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr1 4
          have hCsq : (n : ℝ) * C ^ 2 = 256 * ((r : ℝ) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ) := by
            dsimp [C]; field_simp; ring
          rw [hCsq]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr4 (by positivity)) (by norm_num)
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        have h13 : 13 * Real.log (n : ℝ) * ((n : ℝ) * C ^ 2) ≤
            13 * 256 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hden (by linarith only [hln] : 0 ≤ 13 * Real.log (n : ℝ))
          linarith only [hmul, show 13 * Real.log (n : ℝ) *
            (256 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ)) =
            13 * 256 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) by ring]
        have hrat : (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ) ≤
            1 / (2 : ℝ) ^ (100 : ℕ) := by
          rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
          rw [le_div_iff₀ (by positivity)] at hpoly
          linarith only [hpoly]
        have hnum : 13 * 256 * (1 / (2 : ℝ) ^ (100 : ℕ)) ≤ (4 / 100 : ℝ) ^ 2 := by norm_num
        nlinarith only [h13, hrat, hnum]
    calc ∑ r ∈ Finset.range (t1Param n + 1),
            (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧
              (222 / 100 : ℝ) < (n : ℝ) * l2NormSq (muDist A r))
        ≤ ∑ _r ∈ Finset.range (t1Param n + 1), Real.exp (-(13 * Real.log (n : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = ((t1Param n : ℝ) + 1) * Real.exp (-(13 * Real.log (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      _ ≤ (n : ℝ) * Real.exp (-(13 * Real.log (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have ht1 : (t1Param n : ℝ) + 1 ≤ (L_max n : ℝ) + 1 := by
            exact_mod_cast (Nat.add_le_add_right (t1Param_le_L_max hn) 1)
          linarith only [ht1, hL1_le_n]
      _ = Real.exp (-(12 * Real.log (n : ℝ))) := by
          conv_lhs => arg 1; rw [← Real.exp_log hn_pos]
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := exp_neg_12_log_le_half_n_neg10 hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: eventGL2
    rw [show P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGL2 n p.1) =
        (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGL2 n A) from by
      dsimp [P, dfaColorProb]
      exact prob_prod_fst _ _ (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGL2 n A)]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by positivity
    linarith only [hGL2_half, hnn]
  · -- Conjunct 2: eventGGtau
    rw [show P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGGtau n p.1) =
        (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGGtau n A) from by
      dsimp [P, dfaColorProb]
      exact prob_prod_fst _ _ (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGGtau n A)]
    have hh2_pos : 1 ≤ h2Param n := by unfold h2Param; omega
    have hh2_L : h2Param n ≤ L_max n := le_trans h2Param_le_t1Param (t1Param_le_L_max hn)
    have hτ_pos : 0 < tauParam n := by unfold tauParam; positivity
    set f : BinaryDFA n → ℝ := fun A => heavyMassGK A (K_pre n) (tauParam n) (h2Param n)
    have hmean : (dfaProb n).expect f ≤ 22 / 10000 := by
      have hle : (dfaProb n).expect f ≤ (dfaProb n).expect (fun A : BinaryDFA n => R2_walk A (h2Param n) / tauParam n) :=
        FinProb.expect_mono _ fun A => heavyMassGK_le A (K_pre n) hτ_pos (h2Param n)
      have hr2_eq : (fun A : BinaryDFA n => R2_walk A (h2Param n) / tauParam n) =
          (fun A : BinaryDFA n => (1 / 1000 : ℝ) * ((n : ℝ) * R2_walk A (h2Param n))) := by
        funext A; unfold tauParam; field_simp
      rw [hr2_eq, FinProb.expect_const_mul] at hle
      have hexp := expect_R2_le (n := n) (h2Param n) hh2_pos
      have hng := n_mul_gammaAlpha_h2_le hn
      have hγ : (1 - gammaAlpha ^ (h2Param n)) / (1 - gammaAlpha) ≤ 2171 / 1000 := by
        have hpow_nn : 0 ≤ (337 / 625 : ℝ) ^ (h2Param n) := by positivity
        unfold gammaAlpha
        rw [div_le_iff₀ (by norm_num)]
        linarith only [hpow_nn]
      have herr : 16 * ((h2Param n : ℝ) + 1) ^ 4 / (n : ℝ) ≤ 1 / 1000 := by
        have h1 : (h2Param n : ℝ) + 1 ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show h2Param n + 1 ≤ L_max n + 1 by omega)
        have h4 : ((h2Param n : ℝ) + 1) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        have h2 : 16 * ((h2Param n : ℝ) + 1) ^ 4 / (n : ℝ) ≤ 16 * (((L_max n : ℝ) + 1) ^ 4 / (n : ℝ)) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hn_pos.le) (by norm_num)
        have h3 : (16 : ℝ) / (2 : ℝ) ^ (100 : ℕ) ≤ 1 / 1000 := by norm_num
        linarith only [h2, hL4_div_n, h3]
      linarith only [hle, hexp, hng, hγ, herr]
    have hmono : (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGGtau n A) ≤
        (dfaProb n).prob (fun A => (1 / 1000 : ℝ) ≤ f A - (dfaProb n).expect f) := by
      refine FinProb.prob_mono _ fun A ⟨hpre, hnot⟩ => ?_
      unfold eventGGtau at hnot; push Not at hnot
      have heq : f A = heavyMassG A (tauParam n) (h2Param n) :=
        heavyMassGK_eq_of_goodPreimage hpre hh2_L (tauParam n)
      linarith only [heq, hnot, hmean]
    set C : ℝ := 16 * (h2Param n : ℝ) ^ 2 * (K_pre n : ℝ) / (n : ℝ)
    have hC_pos : 0 < C := by
      have : (0 : ℝ) < (h2Param n : ℝ) := Nat.cast_pos.mpr hh2_pos
      positivity
    have hmc := mcdiarmid_dfaProb_upper f hC_pos (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
      (fun A A' c v hA => diff_heavyMassGK A A' hh2_pos hτ_pos c v hA)
    refine le_trans hmono (le_trans hmc (le_trans (Real.exp_le_exp.mpr ?_)
      (le_trans (exp_neg_12_log_le_half_n_neg10 hn) (by
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by positivity
        linarith only [hnn]))))
    have hden : (n : ℝ) * C ^ 2 ≤ 256 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ) := by
      have hr1 : (h2Param n : ℝ) ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show h2Param n ≤ L_max n + 1 by omega)
      have hr4 : (h2Param n : ℝ) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr1 4
      have hK24 : (K_pre n : ℝ) ^ 2 ≤ (K_pre n : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (K_pre n : ℝ) ^ 2 := one_le_pow₀ hK_pos
        nlinarith only [h1, sq_nonneg (K_pre n : ℝ)]
      have hCsq : (n : ℝ) * C ^ 2 = 256 * ((h2Param n : ℝ) ^ 4 * (K_pre n : ℝ) ^ 2) / (n : ℝ) := by
        dsimp [C]; field_simp; ring
      rw [hCsq]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul hr4 hK24 (by positivity) (by positivity)) (by norm_num)
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h12 : 12 * Real.log (n : ℝ) * ((n : ℝ) * C ^ 2) ≤
        12 * 256 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hden (by linarith only [hln] : 0 ≤ 12 * Real.log (n : ℝ))
      linarith only [hmul, show 12 * Real.log (n : ℝ) *
        (256 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ)) =
        12 * 256 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) by ring]
    have hrat : (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ) ≤
        1 / (2 : ℝ) ^ (100 : ℕ) := by
      rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
      rw [le_div_iff₀ (by positivity)] at hpoly
      linarith only [hpoly]
    have hnum : 12 * 256 * (1 / (2 : ℝ) ^ (100 : ℕ)) ≤ (1 / 1000 : ℝ) ^ 2 := by norm_num
    nlinarith only [h12, hrat, hnum]
  · -- Conjunct 3: eventGred
    have hsplit : P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGred n p.1 p.2) ≤
        P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGL2 n p.1) +
        P.prob (fun p => eventGL2 n p.1 ∧ ¬ eventGred n p.1 p.2) := by
      refine le_trans (FinProb.prob_mono _ (E₂ := fun p =>
        (goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGL2 n p.1) ∨
        (eventGL2 n p.1 ∧ ¬ eventGred n p.1 p.2)) fun p ⟨hpre, hnot⟩ => by
          by_cases hgl : eventGL2 n p.1
          · exact Or.inr ⟨hgl, hnot⟩
          · exact Or.inl ⟨hpre, hgl⟩) (FinProb.prob_or_le _ _ _)
    refine le_trans hsplit ?_
    rw [show P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGL2 n p.1) =
        (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGL2 n A) from by
      dsimp [P, dfaColorProb]
      exact prob_prod_fst _ _ (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGL2 n A)]
    have hcond : P.prob (fun p => eventGL2 n p.1 ∧ ¬ eventGred n p.1 p.2) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by
      dsimp [P, dfaColorProb]
      rw [prob_prod_eq_expect]
      set Q := FinProb.pi (fun _ : Fin n => FinProb.bernoulli thetaBlue
        (by norm_num [thetaBlue]) (by norm_num [thetaBlue]))
      have hA_bound : ∀ A : BinaryDFA n,
          Q.prob (fun χ => eventGL2 n A ∧ ¬ eventGred n A χ) ≤
            (1 / 2 : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by
        intro A
        by_cases hgl : eventGL2 n A
        · have hsub : Q.prob (fun χ => eventGL2 n A ∧ ¬ eventGred n A χ) ≤
              Q.prob (fun χ => ∑ v ∈ Finset.univ.filter (fun v => χ v = false), muDist A (h2Param n) v < 247 / 1000) +
              Q.prob (fun χ => ∑ v ∈ Finset.univ.filter (fun v => χ v = false), muDist A (t1Param n) v < 247 / 1000) := by
            refine le_trans (FinProb.prob_mono _ fun χ ⟨_, hnot⟩ => ?_) (FinProb.prob_or_le _ _ _)
            unfold eventGred at hnot; push Not at hnot
            rcases hnot with ⟨r, rfl | rfl, hlt⟩
            · exact Or.inl hlt
            · exact Or.inr hlt
          have hhoeff : ∀ r : ℕ, r ≤ t1Param n →
              Q.prob (fun χ => ∑ v ∈ Finset.univ.filter (fun v => χ v = false), muDist A r v < 247 / 1000) ≤
                Real.exp (-(13 * Real.log (n : ℝ))) := by
            intro r hr
            have hmu_nn : ∀ v : Fin n, 0 ≤ muDist A r v := fun v => by
              refine div_nonneg (Finset.sum_nonneg fun x _ => ?_) hn_pos.le
              rw [matPow_matP_eq_wordSum]
              exact Finset.sum_nonneg fun w _ => mul_nonneg (wordWeight_nonneg w) (by split_ifs <;> norm_num)
            have hmu_sum : ∑ v : Fin n, muDist A r v = 1 := by
              unfold muDist
              rw [← Finset.sum_div, Finset.sum_comm]
              have hrow : ∀ x : Fin n, ∑ v : Fin n, matPow (matP A) r x v = 1 := by
                intro x
                simp_rw [matPow_matP_eq_wordSum]
                rw [Finset.sum_comm]
                have h1 : ∀ w : Fin r → Bool,
                    ∑ v : Fin n, wordWeight w * (if applyWord A (List.ofFn w) x = v then 1 else 0) = wordWeight w := by
                  intro w; simp [mul_ite]
                simp_rw [h1]; exact sum_wordWeight
              simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
              exact div_self hn_pos.ne'
            have hl2_pos : 0 < l2NormSq (muDist A r) := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
                (fun _ => (1 : ℝ)) (fun v => muDist A r v)
              simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one, hmu_sum] at hcs
              unfold l2NormSq
              nlinarith only [hcs, hn_pos]
            have hl2_ub : l2NormSq (muDist A r) ≤ (222 / 100 : ℝ) / (n : ℝ) := by
              rw [le_div_iff₀ hn_pos, mul_comm]; exact hgl r hr
            set f : ∀ _ : Fin n, Bool → ℝ := fun v b => if b = false then -muDist A r v else 0
            have hfab : ∀ v b, -muDist A r v ≤ f v b ∧ f v b ≤ 0 := by
              intro v b; cases b <;> simp [f, hmu_nn v]
            have hexp_f : ∑ v : Fin n, (FinProb.bernoulli thetaBlue (by norm_num [thetaBlue])
                (by norm_num [thetaBlue])).expect (f v) = -(1 / 4 : ℝ) := by
              have h1 : ∀ v : Fin n, (FinProb.bernoulli thetaBlue (by norm_num [thetaBlue])
                  (by norm_num [thetaBlue])).expect (f v) = -(1 / 4 : ℝ) * muDist A r v := by
                intro v; dsimp [FinProb.expect, FinProb.bernoulli, f, thetaBlue]
                simp [Finset.sum_pair]; left; norm_num
              simp_rw [h1, ← Finset.mul_sum, hmu_sum, mul_one]
            have hden_eq : ∑ v : Fin n, ((0 : ℝ) - (-muDist A r v)) ^ 2 = l2NormSq (muDist A r) := by
              unfold l2NormSq; refine Finset.sum_congr rfl fun v _ => by ring
            have hmono : Q.prob (fun χ => ∑ v ∈ Finset.univ.filter (fun v => χ v = false), muDist A r v < 247 / 1000) ≤
                Q.prob (fun χ => (3 / 1000 : ℝ) ≤ (∑ v : Fin n, f v (χ v)) -
                  ∑ v : Fin n, (FinProb.bernoulli thetaBlue (by norm_num [thetaBlue])
                    (by norm_num [thetaBlue])).expect (f v)) := by
              refine FinProb.prob_mono _ fun χ hlt => ?_
              have hsum_f : ∑ v : Fin n, f v (χ v) =
                  -(∑ v ∈ Finset.univ.filter (fun v => χ v = false), muDist A r v) := by
                dsimp [f]
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
              rw [hsum_f, hexp_f]
              linarith only [hlt]
            have hhf := FinProb.hoeffding_pi_upper
              (fun _ : Fin n => FinProb.bernoulli thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue]))
              f (fun v => -muDist A r v) (fun _ => 0) hfab
              (show (0 : ℝ) ≤ 3 / 1000 by norm_num) (by rw [hden_eq]; exact hl2_pos)
            refine le_trans hmono (le_trans hhf (Real.exp_le_exp.mpr ?_))
            rw [hden_eq, show -2 * (3 / 1000 : ℝ) ^ 2 / l2NormSq (muDist A r) =
              -(2 * (3 / 1000 : ℝ) ^ 2 / l2NormSq (muDist A r)) by ring,
              neg_le_neg_iff, le_div_iff₀ hl2_pos]
            have h13 : 13 * Real.log (n : ℝ) * l2NormSq (muDist A r) ≤
                13 * (222 / 100 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
              have hmul := mul_le_mul_of_nonneg_left hl2_ub (by linarith only [hln] : 0 ≤ 13 * Real.log (n : ℝ))
              linarith only [hmul, show 13 * Real.log (n : ℝ) * ((222 / 100 : ℝ) / (n : ℝ)) =
                13 * (222 / 100 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) by ring]
            have hlog_div : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / (2 : ℝ) ^ (100 : ℕ) := by
              rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
              have hL1ge : (1 : ℝ) ≤ ((L_max n : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith only [hL_pos])
              have hK4ge : (1 : ℝ) ≤ (K_pre n : ℝ) ^ 4 := one_le_pow₀ hK_pos
              rw [le_div_iff₀ (by positivity)] at hpoly
              have hln_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [hln]
              have : Real.log (n : ℝ) ≤ ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ) :=
                le_mul_of_one_le_left hln_nn (one_le_mul_of_one_le_of_one_le hL1ge hK4ge)
              nlinarith only [this, hpoly, show (0 : ℝ) < (2 : ℝ) ^ (100 : ℕ) by positivity]
            have hnum : 13 * (222 / 100 : ℝ) * (1 / (2 : ℝ) ^ (100 : ℕ)) ≤ 2 * (3 / 1000 : ℝ) ^ 2 := by
              norm_num
            nlinarith only [h13, hlog_div, hnum]
          have hb1 := hhoeff (h2Param n) h2Param_le_t1Param
          have hb2 := hhoeff (t1Param n) le_rfl
          have h2le : 2 * Real.exp (-(13 * Real.log (n : ℝ))) ≤ Real.exp (-(12 * Real.log (n : ℝ))) := by
            have h2n : (2 : ℝ) ≤ (n : ℝ) := by
              have h500 := n_ge_pow_500 hn
              have h2_le_500 : (2 : ℝ) ≤ (2 : ℝ) ^ (500 : ℕ) :=
                le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 1 ≤ 500 by omega))
              exact le_trans h2_le_500 h500
            calc 2 * Real.exp (-(13 * Real.log (n : ℝ)))
                ≤ (n : ℝ) * Real.exp (-(13 * Real.log (n : ℝ))) :=
                  mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le
              _ = Real.exp (-(12 * Real.log (n : ℝ))) := by
                  conv_lhs => arg 1; rw [← Real.exp_log hn_pos]
                  rw [← Real.exp_add]; congr 1; ring
          linarith only [hsub, hb1, hb2, h2le, exp_neg_12_log_le_half_n_neg10 hn]
        · have hzero : Q.prob (fun χ => eventGL2 n A ∧ ¬ eventGred n A χ) = 0 := by
            classical
            simp [FinProb.prob, hgl]
          rw [hzero]; positivity
      calc (dfaProb n).expect (fun A => Q.prob (fun χ => eventGL2 n A ∧ ¬ eventGred n A χ))
          ≤ (dfaProb n).expect (fun _ => (1 / 2 : ℝ) * (n : ℝ) ^ (-(10 : ℤ))) :=
            FinProb.expect_mono _ hA_bound
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := FinProb.expect_const _ _
    linarith only [hGL2_half, hcond]
  · -- Conjunct 4: eventGret
    rw [show P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGret n p.1) =
        (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGret n A) from by
      dsimp [P, dfaColorProb]
      exact prob_prod_fst _ _ (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGret n A)]
    have ht1_pos : 1 ≤ t1Param n := by
      have : 1 ≤ h2Param n := by unfold h2Param; omega
      exact le_trans this h2Param_le_t1Param
    have ht1_L : t1Param n ≤ L_max n := t1Param_le_L_max hn
    set f : BinaryDFA n → ℝ := fun A => returnMassHK A (K_pre n) (t1Param n)
    have hmean : (dfaProb n).expect f ≤ 1 / 1000 := by
      have hle : (dfaProb n).expect f ≤ (dfaProb n).expect (fun A => returnMassH A (t1Param n)) :=
        FinProb.expect_mono _ fun A => returnMassHK_le A (K_pre n) (t1Param n)
      have hexp := expect_returnMassH_le (n := n) (t1Param n)
      have herr : (t1Param n : ℝ) * ((t1Param n : ℝ) + 1) / (2 * (n : ℝ)) ≤ 1 / 1000 := by
        have h1 : (t1Param n : ℝ) + 1 ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show t1Param n + 1 ≤ L_max n + 1 by omega)
        have h2 : (t1Param n : ℝ) * ((t1Param n : ℝ) + 1) ≤ ((L_max n : ℝ) + 1) ^ 4 := by
          have hL1ge : (1 : ℝ) ≤ (L_max n : ℝ) + 1 := by linarith only [hL_pos]
          have hL2ge : (1 : ℝ) ≤ ((L_max n : ℝ) + 1) ^ 2 := one_le_pow₀ hL1ge
          have hnn : (0 : ℝ) ≤ (t1Param n : ℝ) := Nat.cast_nonneg _
          nlinarith only [h1, hL1ge, hL2ge, hnn]
        have h3 : (t1Param n : ℝ) * ((t1Param n : ℝ) + 1) / (2 * (n : ℝ)) ≤
            ((L_max n : ℝ) + 1) ^ 4 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          nlinarith only [h2, hn_pos, show (0 : ℝ) ≤ ((L_max n : ℝ) + 1) ^ 4 by positivity]
        have h4 : (1 : ℝ) / (2 : ℝ) ^ (100 : ℕ) ≤ 1 / 1000 := by norm_num
        linarith only [h3, hL4_div_n, h4]
      linarith only [hle, hexp, herr]
    have hmono : (dfaProb n).prob (fun A => goodPreimageEvent n (L_max n) (K_pre n) A ∧ ¬ eventGret n A) ≤
        (dfaProb n).prob (fun A => (1 / 1000 : ℝ) ≤ f A - (dfaProb n).expect f) := by
      refine FinProb.prob_mono _ fun A ⟨hpre, hnot⟩ => ?_
      unfold eventGret at hnot; push Not at hnot
      have heq : f A = returnMassH A (t1Param n) := returnMassHK_eq_of_goodPreimage hpre ht1_L
      linarith only [heq, hnot, hmean]
    set C : ℝ := 4 * (t1Param n : ℝ) ^ 2 * (K_pre n : ℝ) / (n : ℝ)
    have hC_pos : 0 < C := by
      have : (0 : ℝ) < (t1Param n : ℝ) := Nat.cast_pos.mpr ht1_pos
      positivity
    have hmc := mcdiarmid_dfaProb_upper f hC_pos (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
      (fun A A' c v hA => diff_returnMassHK A A' ht1_pos c v hA)
    refine le_trans hmono (le_trans hmc (le_trans (Real.exp_le_exp.mpr ?_)
      (le_trans (exp_neg_12_log_le_half_n_neg10 hn) (by
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by positivity
        linarith only [hnn]))))
    have hden : (n : ℝ) * C ^ 2 ≤ 16 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ) := by
      have hr1 : (t1Param n : ℝ) ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show t1Param n ≤ L_max n + 1 by omega)
      have hr4 : (t1Param n : ℝ) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr1 4
      have hK24 : (K_pre n : ℝ) ^ 2 ≤ (K_pre n : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (K_pre n : ℝ) ^ 2 := one_le_pow₀ hK_pos
        nlinarith only [h1, sq_nonneg (K_pre n : ℝ)]
      have hCsq : (n : ℝ) * C ^ 2 = 16 * ((t1Param n : ℝ) ^ 4 * (K_pre n : ℝ) ^ 2) / (n : ℝ) := by
        dsimp [C]; field_simp; ring
      rw [hCsq]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul hr4 hK24 (by positivity) (by positivity)) (by norm_num)
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h12 : 12 * Real.log (n : ℝ) * ((n : ℝ) * C ^ 2) ≤
        12 * 16 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hden (by linarith only [hln] : 0 ≤ 12 * Real.log (n : ℝ))
      linarith only [hmul, show 12 * Real.log (n : ℝ) *
        (16 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ)) =
        12 * 16 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) by ring]
    have hrat : (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ) ≤
        1 / (2 : ℝ) ^ (100 : ℕ) := by
      rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
      rw [le_div_iff₀ (by positivity)] at hpoly
      linarith only [hpoly]
    have hnum : 12 * 16 * (1 / (2 : ℝ) ^ (100 : ℕ)) ≤ (1 / 1000 : ℝ) ^ 2 := by norm_num
    nlinarith only [h12, hrat, hnum]
  · -- Conjunct 5: eventEnu
    have hsub : P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventEnu n p.1 p.2) ≤
        P.prob (fun p => ∃ d ∈ Finset.range D_nu,
          goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
          (260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d)) < (n : ℝ) * l2NormSq (nuDist p.1 p.2 d)) := by
      refine FinProb.prob_mono _ fun p ⟨hpre, hnot⟩ => ?_
      unfold eventEnu at hnot; push Not at hnot
      rcases hnot with ⟨d, hd, hgt⟩
      exact ⟨d, Finset.mem_range.mpr hd, hpre, hgt⟩
    refine le_trans hsub (le_trans (FinProb.prob_exists_finset_le _ _ _) ?_)
    have hterm : ∀ d ∈ Finset.range D_nu,
        P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
          (260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d)) < (n : ℝ) * l2NormSq (nuDist p.1 p.2 d)) ≤
        Real.exp (-(13 * Real.log (n : ℝ))) := by
      intro d hd
      have hd_lt : d < D_nu := Finset.mem_range.mp hd
      have hd_L : d ≤ L_max n := le_trans hd_lt.le (D_nu_le_L_max hn)
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · have hzero : P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
            (260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * 0)) < (n : ℝ) * l2NormSq (nuDist p.1 p.2 0)) = 0 := by
          have hfalse : ∀ p : BinaryDFA n × (Fin n → Bool), ¬ (goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
              (260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * 0)) < (n : ℝ) * l2NormSq (nuDist p.1 p.2 0)) := by
            intro ⟨A, χ⟩ ⟨_, hgt⟩
            have hnu0 : ∀ y : Fin n, nuDist A χ 0 y = 1 / (n : ℝ) := by
              intro y; simp [nuDist, matPow]
            have hl2 : (n : ℝ) * l2NormSq (nuDist A χ 0) = 1 := by
              unfold l2NormSq; simp_rw [hnu0]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
            norm_num at hgt; linarith only [hgt, hl2]
          rw [FinProb.prob_eq_expect_indicator]
          refine Finset.sum_eq_zero fun p _ => ?_
          simp [if_neg (hfalse p)]
        rw [hzero]; positivity
      · set f : BinaryDFA n × (Fin n → Bool) → ℝ := fun p => (n : ℝ) * l2NormSq (nuDistK p.1 p.2 (K_pre n) d)
        have h91_lb : (1 : ℝ) / (2 : ℝ) ^ (32 : ℕ) ≤ (91 / 100 : ℝ) ^ (2 * d) := by
          have h220 : (1 : ℝ) / (2 : ℝ) ^ (32 : ℕ) ≤ (91 / 100 : ℝ) ^ (220 : ℕ) := by norm_num
          have hpow : (91 / 100 : ℝ) ^ (220 : ℕ) ≤ (91 / 100 : ℝ) ^ (2 * d) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold D_nu at hd_lt; omega)
          linarith only [h220, hpow]
        have hmean : P.expect f ≤ (259 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d)) := by
          have hle : P.expect f ≤ P.expect (fun p => (n : ℝ) * l2NormSq (nuDist p.1 p.2 d)) := by
            refine FinProb.expect_mono _ fun p => mul_le_mul_of_nonneg_left ?_ hn_pos.le
            exact Finset.sum_le_sum fun y _ =>
              pow_le_pow_left₀ (nuDistK_nonneg p.1 p.2 (K_pre n) d y) (nuDistK_le_nuDist p.1 p.2 (K_pre n) d y) 2
          have hexp := expect_nuDist_l2_le (n := n) d
          have herr : 8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) ≤ (1 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d)) := by
            have hd1 : (d : ℝ) + 1 ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show d + 1 ≤ L_max n + 1 by omega)
            have hd4 : ((d : ℝ) + 1) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hd1 4
            have h1 : 8 * ((d : ℝ) + 1) ^ 4 / (n : ℝ) ≤ 8 * (((L_max n : ℝ) + 1) ^ 4 / (n : ℝ)) := by
              rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd4 hn_pos.le) (by norm_num)
            have h2 : (8 : ℝ) * (1 / (2 : ℝ) ^ (100 : ℕ)) ≤ (1 / 100 : ℝ) * (1 / (2 : ℝ) ^ (32 : ℕ)) := by norm_num
            linarith only [h1, hL4_div_n, h2, h91_lb]
          linarith only [hle, hexp, herr]
        set t : ℝ := (1 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d))
        have ht_nn : 0 ≤ t := by dsimp [t]; positivity
        have hmono : P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
            (260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d)) < (n : ℝ) * l2NormSq (nuDist p.1 p.2 d)) ≤
            P.prob (fun p => t ≤ f p - P.expect f) := by
          refine FinProb.prob_mono _ fun p ⟨hpre, hgt⟩ => ?_
          have heq : f p = (n : ℝ) * l2NormSq (nuDist p.1 p.2 d) := by
            dsimp [f]; congr 1; unfold l2NormSq
            exact Finset.sum_congr rfl fun y _ => by rw [nuDistK_eq_of_goodPreimage hpre p.2 hd_L y]
          dsimp [t]; linarith only [heq, hgt, hmean]
        set C : ℝ := 16 * (d : ℝ) ^ 2 * (K_pre n : ℝ) ^ 2 / (n : ℝ)
        have hC_pos : 0 < C := by
          have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          positivity
        have hmc := mcdiarmid_dfaColorProb_upper (θ := thetaBlue) (by norm_num [thetaBlue]) (by norm_num [thetaBlue])
          f hC_pos ht_nn (fun A A' χ χ' c v hA hχ => diff_nuDistK_l2 A A' χ χ' hd_pos c v hA hχ)
        refine le_trans hmono (le_trans hmc (Real.exp_le_exp.mpr ?_))
        have hden : (n : ℝ) * C ^ 2 ≤ 256 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ) := by
          have hr1 : (d : ℝ) ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show d ≤ L_max n + 1 by omega)
          have hr4 : (d : ℝ) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr1 4
          have hCsq : (n : ℝ) * C ^ 2 = 256 * ((d : ℝ) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ) := by
            dsimp [C]; field_simp; ring
          rw [hCsq]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr4 (by positivity)) (by norm_num)
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        have h13 : 13 * Real.log (n : ℝ) * ((n : ℝ) * C ^ 2) ≤
            13 * 256 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hden (by linarith only [hln] : 0 ≤ 13 * Real.log (n : ℝ))
          linarith only [hmul, show 13 * Real.log (n : ℝ) *
            (256 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ)) =
            13 * 256 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) by ring]
        have hrat : (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ) ≤
            1 / (2 : ℝ) ^ (100 : ℕ) := by
          rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
          rw [le_div_iff₀ (by positivity)] at hpoly
          linarith only [hpoly]
        have ht_sq : ((1 / 100 : ℝ) * (1 / (2 : ℝ) ^ (32 : ℕ))) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h91_lb (by norm_num)) 2
        have hnum : 13 * 256 * (1 / (2 : ℝ) ^ (100 : ℕ)) ≤ ((1 / 100 : ℝ) * (1 / (2 : ℝ) ^ (32 : ℕ))) ^ 2 := by
          norm_num
        nlinarith only [h13, hrat, ht_sq, hnum]
    calc ∑ d ∈ Finset.range D_nu, _
        ≤ ∑ _d ∈ Finset.range D_nu, Real.exp (-(13 * Real.log (n : ℝ))) := Finset.sum_le_sum hterm
      _ = (D_nu : ℝ) * Real.exp (-(13 * Real.log (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (-(13 * Real.log (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hD : (D_nu : ℝ) ≤ (L_max n : ℝ) + 1 := by
            have := D_nu_le_L_max hn; exact_mod_cast (show D_nu ≤ L_max n + 1 by omega)
          linarith only [hD, hL1_le_n]
      _ = Real.exp (-(12 * Real.log (n : ℝ))) := by
          conv_lhs => arg 1; rw [← Real.exp_log hn_pos]
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
          have h := exp_neg_12_log_le_half_n_neg10 hn
          have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by positivity
          linarith only [h, hnn]
  · -- Conjunct 6: eventEZ2
    set epsZ : ℝ := 1 / (((L_max n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (40 : ℕ))
    have hdet : ∀ p : BinaryDFA n × (Fin n → Bool),
        (∀ r ∈ Finset.Icc 1 (L_max n),
          Z_d2 p.1 p.2 r ≤ (1076 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ (2 * r)) + 3 * (r : ℝ) ^ 2 / (n : ℝ) + epsZ) →
        eventEZ2 n p.1 p.2 := by
      intro ⟨A, χ⟩ hZ
      have hZ0 : Z_d2 A χ 0 = 1 := by
        unfold Z_d2 rowSum
        simp [matPow, Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
      have hL1_pos : (0 : ℝ) < (L_max n : ℝ) + 1 := by linarith only [hL_pos]
      have hsqrt_le : ∀ r ∈ Finset.Icc 1 (L_max n),
          Real.sqrt (Z_d2 A χ r) ≤
            (1038 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ r) + 1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ)) := by
        intro r hr
        have hr_le : r ≤ L_max n := (Finset.mem_Icc.mp hr).2
        have herr : 3 * (r : ℝ) ^ 2 / (n : ℝ) + epsZ ≤
            (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) ^ 2 := by
          have hr2 : (r : ℝ) ^ 2 * ((L_max n : ℝ) + 1) ^ 2 ≤ ((L_max n : ℝ) + 1) ^ 4 := by
            have h1 : (r : ℝ) ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show r ≤ L_max n + 1 by omega)
            have hsq : (r : ℝ) ^ 2 ≤ ((L_max n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
            have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ((L_max n : ℝ) + 1))
            linarith only [hmul, show ((L_max n : ℝ) + 1) ^ 2 * ((L_max n : ℝ) + 1) ^ 2 = ((L_max n : ℝ) + 1) ^ 4 by ring]
          have h3 : 3 * (r : ℝ) ^ 2 / (n : ℝ) ≤ 3 / (((L_max n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (100 : ℕ)) := by
            rw [div_le_div_iff₀ hn_pos (by positivity)]
            have hpoly2 : ((L_max n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := by
              rw [div_le_div_iff₀ hn_pos (by positivity), one_mul] at hL4_div_n
              exact hL4_div_n
            nlinarith only [hr2, hpoly2]
          have h4 : 3 / (((L_max n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (100 : ℕ)) +
              1 / (((L_max n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (40 : ℕ)) ≤
              (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) ^ 2 := by
            have hnum : (3 : ℝ) / (2 : ℝ) ^ (100 : ℕ) + 1 / (2 : ℝ) ^ (40 : ℕ) ≤ 1 / (2 : ℝ) ^ (38 : ℕ) := by
              norm_num
            have hfac : 3 / (((L_max n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (100 : ℕ)) +
                1 / (((L_max n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (40 : ℕ)) =
                (1 / ((L_max n : ℝ) + 1) ^ 2) * (3 / (2 : ℝ) ^ (100 : ℕ) + 1 / (2 : ℝ) ^ (40 : ℕ)) := by
              field_simp
            have hrhs : (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) ^ 2 =
                (1 / ((L_max n : ℝ) + 1) ^ 2) * (1 / (2 : ℝ) ^ (38 : ℕ)) := by
              field_simp
            rw [hfac, hrhs]
            exact mul_le_mul_of_nonneg_left hnum (by positivity)
          dsimp [epsZ]; linarith only [h3, h4]
        have hsq_le : Z_d2 A χ r ≤
            ((1038 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ r) + 1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) ^ 2 := by
          have h1076 : (1076 / 1000 : ℝ) ≤ (1038 / 1000 : ℝ) ^ 2 := by norm_num
          have hbase : (1076 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ (2 * r)) ≤
              ((1038 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ r)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm r 2]
            exact mul_le_mul_of_nonneg_right h1076 (by positivity)
          have hcross : 0 ≤ 2 * ((1038 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ r)) *
              (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) := by positivity
          have hZr := hZ r hr
          nlinarith only [hZr, herr, hbase, hcross]
        calc Real.sqrt (Z_d2 A χ r)
            ≤ Real.sqrt (((1038 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ r) +
                1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) ^ 2) :=
              Real.sqrt_le_sqrt hsq_le
          _ = (1038 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ r) + 1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ)) :=
              Real.sqrt_sq (by positivity)
      have herr_sum : (L_max n : ℝ) * (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) ≤
          1 / (2 : ℝ) ^ (19 : ℕ) := by
        have h1 : (L_max n : ℝ) / ((L_max n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hL1_pos]; linarith
        have h2 : (L_max n : ℝ) * (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) =
            ((L_max n : ℝ) / ((L_max n : ℝ) + 1)) * (1 / (2 : ℝ) ^ (19 : ℕ)) := by
          field_simp
        rw [h2]
        nlinarith only [h1, show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (19 : ℕ) by positivity]
      constructor
      · -- sum 0..L_max < 11.6
        rw [Finset.sum_range_succ']
        simp only [hZ0, Real.sqrt_one]
        have hIcc : ∑ x ∈ Finset.range (L_max n), Real.sqrt (Z_d2 A χ (x + 1)) =
            ∑ r ∈ Finset.Icc 1 (L_max n), Real.sqrt (Z_d2 A χ r) := by
          refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
          · intro x hx; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩
          · intro x₁ _ x₂ _ h; dsimp at h; omega
          · intro r hr; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
            exact ⟨r - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
          · intro _ _; rfl
        rw [hIcc]
        have hsum1 : ∑ r ∈ Finset.Icc 1 (L_max n), Real.sqrt (Z_d2 A χ r) ≤
            (1038 / 1000 : ℝ) * (∑ r ∈ Finset.Icc 1 (L_max n), ((91 / 100 : ℝ) ^ r)) +
              (L_max n : ℝ) * (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) := by
          calc ∑ r ∈ Finset.Icc 1 (L_max n), Real.sqrt (Z_d2 A χ r)
              ≤ ∑ r ∈ Finset.Icc 1 (L_max n),
                  ((1038 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ r) + 1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) :=
                Finset.sum_le_sum hsqrt_le
            _ = (1038 / 1000 : ℝ) * (∑ r ∈ Finset.Icc 1 (L_max n), ((91 / 100 : ℝ) ^ r)) +
                  (L_max n : ℝ) * (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                simp
        have hgeom : ∑ r ∈ Finset.Icc 1 (L_max n), ((91 / 100 : ℝ) ^ r) ≤ 91 / 9 := by
          have hsub : Finset.Icc 1 (L_max n) ⊆ (Finset.range (L_max n + 1)).erase 0 := by
            intro r hr; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          calc ∑ r ∈ Finset.Icc 1 (L_max n), ((91 / 100 : ℝ) ^ r)
              ≤ ∑ r ∈ (Finset.range (L_max n + 1)).erase 0, ((91 / 100 : ℝ) ^ r) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = (∑ r ∈ Finset.range (L_max n + 1), ((91 / 100 : ℝ) ^ r)) - 1 := by
                rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos _)), pow_zero]
            _ = (1 - (91 / 100 : ℝ) ^ (L_max n + 1)) * (100 / 9 : ℝ) - 1 := by
                rw [geom_sum_eq (by norm_num)]; ring
            _ ≤ 91 / 9 := by
                have hnn : (0 : ℝ) ≤ (91 / 100 : ℝ) ^ (L_max n + 1) := by positivity
                linarith only [hnn]
        have hnum : (1 : ℝ) + (1038 / 1000 : ℝ) * (91 / 9 : ℝ) + 1 / (2 : ℝ) ^ (19 : ℕ) < 116 / 10 := by
          norm_num
        linarith only [hsum1, hgeom, herr_sum, hnum]
      · -- sum D_nu..L_max ≤ 12 * 0.91^D_nu
        have hsum2 : ∑ r ∈ Finset.Icc D_nu (L_max n), Real.sqrt (Z_d2 A χ r) ≤
            (1038 / 1000 : ℝ) * (∑ r ∈ Finset.Icc D_nu (L_max n), ((91 / 100 : ℝ) ^ r)) +
              (L_max n : ℝ) * (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) := by
          have hsub : Finset.Icc D_nu (L_max n) ⊆ Finset.Icc 1 (L_max n) := by
            intro r hr; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
            exact Finset.mem_Icc.mpr ⟨by unfold D_nu at h1; omega, h2⟩
          calc ∑ r ∈ Finset.Icc D_nu (L_max n), Real.sqrt (Z_d2 A χ r)
              ≤ ∑ r ∈ Finset.Icc D_nu (L_max n),
                  ((1038 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ r) + 1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) :=
                Finset.sum_le_sum fun r hr => hsqrt_le r (hsub hr)
            _ ≤ (1038 / 1000 : ℝ) * (∑ r ∈ Finset.Icc D_nu (L_max n), ((91 / 100 : ℝ) ^ r)) +
                  (L_max n : ℝ) * (1 / (((L_max n : ℝ) + 1) * (2 : ℝ) ^ (19 : ℕ))) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
                have hc : ((Finset.Icc D_nu (L_max n)).card : ℝ) ≤ (L_max n : ℝ) := by
                  have hnat : (Finset.Icc D_nu (L_max n)).card ≤ L_max n := by
                    rw [Nat.card_Icc]; unfold D_nu; omega
                  exact_mod_cast hnat
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))
        have hgeom2 : ∑ r ∈ Finset.Icc D_nu (L_max n), ((91 / 100 : ℝ) ^ r) ≤
            (100 / 9 : ℝ) * ((91 / 100 : ℝ) ^ D_nu) := by
          have hshift : ∑ r ∈ Finset.Icc D_nu (L_max n), ((91 / 100 : ℝ) ^ r) =
              ((91 / 100 : ℝ) ^ D_nu) * ∑ k ∈ Finset.range (L_max n + 1 - D_nu), ((91 / 100 : ℝ) ^ k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_nbij (· - D_nu) ?_ ?_ ?_ ?_
            · intro r hr; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
              exact Finset.mem_range.mpr (by omega)
            · intro r₁ h1 r₂ h2 heq
              dsimp at heq
              have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
            · intro k hk
              have hk' := Finset.mem_range.mp hk
              exact ⟨D_nu + k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
            · intro r hr; have h1 := (Finset.mem_Icc.mp hr).1
              rw [← pow_add, Nat.add_sub_of_le h1]
          rw [hshift, geom_sum_eq (by norm_num)]
          have hnn : (0 : ℝ) ≤ (91 / 100 : ℝ) ^ (L_max n + 1 - D_nu) := by positivity
          have hDnn : (0 : ℝ) ≤ (91 / 100 : ℝ) ^ D_nu := by positivity
          have hden : ((91 / 100 : ℝ) ^ (L_max n + 1 - D_nu) - 1) / (91 / 100 - 1) ≤ 100 / 9 := by
            have : ((91 / 100 : ℝ) ^ (L_max n + 1 - D_nu) - 1) / (91 / 100 - 1) =
                (1 - (91 / 100 : ℝ) ^ (L_max n + 1 - D_nu)) * (100 / 9 : ℝ) := by ring
            rw [this]; linarith only [hnn]
          nlinarith only [hDnn, hden]
        have h91_D : (1 : ℝ) / (2 : ℝ) ^ (16 : ℕ) ≤ (91 / 100 : ℝ) ^ D_nu := by
          unfold D_nu; norm_num
        have hnum2 : (1 : ℝ) / (2 : ℝ) ^ (19 : ℕ) ≤ (4 / 10 : ℝ) * (1 / (2 : ℝ) ^ (16 : ℕ)) := by
          norm_num
        linarith only [hsum2, hgeom2, herr_sum, h91_D, hnum2]
    have hsub : P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventEZ2 n p.1 p.2) ≤
        P.prob (fun p => ∃ r ∈ Finset.Icc 1 (L_max n),
          goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
          (1076 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ (2 * r)) + 3 * (r : ℝ) ^ 2 / (n : ℝ) + epsZ <
            Z_d2 p.1 p.2 r) := by
      refine FinProb.prob_mono _ fun p ⟨hpre, hnot⟩ => ?_
      by_contra hno
      push Not at hno
      exact hnot (hdet p fun r hr => not_lt.mp fun hgt => (hno r hr hpre).not_gt hgt)
    refine le_trans hsub (le_trans (FinProb.prob_exists_finset_le _ _ _) ?_)
    have hterm : ∀ r ∈ Finset.Icc 1 (L_max n),
        P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
          (1076 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ (2 * r)) + 3 * (r : ℝ) ^ 2 / (n : ℝ) + epsZ <
            Z_d2 p.1 p.2 r) ≤
        Real.exp (-(13 * Real.log (n : ℝ))) := by
      intro r hr
      have ⟨hr1, hrL⟩ := Finset.mem_Icc.mp hr
      set f : BinaryDFA n × (Fin n → Bool) → ℝ := fun p => Z_d2K p.1 p.2 (K_pre n) r
      have hmean : P.expect f ≤ (1076 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ (2 * r)) + 3 * (r : ℝ) ^ 2 / (n : ℝ) :=
        le_trans (FinProb.expect_mono _ fun p => Z_d2K_le p.1 p.2 (K_pre n) r) (expect_Zd2_le r hr1)
      have hmono : P.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
          (1076 / 1000 : ℝ) * ((91 / 100 : ℝ) ^ (2 * r)) + 3 * (r : ℝ) ^ 2 / (n : ℝ) + epsZ <
            Z_d2 p.1 p.2 r) ≤
          P.prob (fun p => epsZ ≤ f p - P.expect f) := by
        refine FinProb.prob_mono _ fun p ⟨hpre, hgt⟩ => ?_
        have heq : f p = Z_d2 p.1 p.2 r := Z_d2K_eq_of_goodPreimage hpre p.2 hrL
        linarith only [heq, hgt, hmean]
      set C : ℝ := 8 * (r : ℝ) ^ 2 * (K_pre n : ℝ) / (n : ℝ)
      have hC_pos : 0 < C := by
        have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        positivity
      have hmc := mcdiarmid_dfaColorProb_upper (θ := thetaBlue) (by norm_num [thetaBlue]) (by norm_num [thetaBlue])
        f hC_pos (show 0 ≤ epsZ by positivity)
        (fun A A' χ χ' c v hA hχ => diff_Z_d2K A A' χ χ' hr1 c v hA hχ)
      refine le_trans hmono (le_trans hmc (Real.exp_le_exp.mpr ?_))
      have hL4_le_K2 : ((L_max n : ℝ) + 1) ^ 4 ≤ (K_pre n : ℝ) ^ 2 := by
        have h1 : ((L_max n : ℝ) + 1) ^ 2 ≤ (K_pre n : ℝ) := by
          have h2 : ((L_max n : ℝ) + 1) ^ 2 ≤ 2 * ((L_max n : ℝ) + 1) ^ 2 *
              (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) := by
            have hl2 := log_two_bounds.1
            have hLnn : (0 : ℝ) ≤ (L_max n : ℝ) := Nat.cast_nonneg _
            have hsq_nn : 0 ≤ ((L_max n : ℝ) + 1) ^ 2 := by positivity
            have hfac : (1 : ℝ) ≤ ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) := by
              nlinarith only [hln, hl2, hLnn]
            nlinarith only [hfac, hsq_nn]
          exact le_trans h2 (Nat.le_ceil _)
        calc ((L_max n : ℝ) + 1) ^ 4 = (((L_max n : ℝ) + 1) ^ 2) ^ 2 := by ring
          _ ≤ (K_pre n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have hden : ((L_max n : ℝ) + 1) ^ 4 * ((n : ℝ) * C ^ 2) ≤
          64 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ) := by
        have hr1' : (r : ℝ) ≤ (L_max n : ℝ) + 1 := by exact_mod_cast (show r ≤ L_max n + 1 by omega)
        have hr4 : (r : ℝ) ^ 4 ≤ ((L_max n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr1' 4
        have hCsq : ((L_max n : ℝ) + 1) ^ 4 * ((n : ℝ) * C ^ 2) =
            64 * ((r : ℝ) ^ 4 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 2)) / (n : ℝ) := by
          dsimp [C]; field_simp; ring
        rw [hCsq]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have hmul : ((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 2 ≤ (K_pre n : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_right hL4_le_K2 (sq_nonneg (K_pre n : ℝ))
          linarith only [this, show (K_pre n : ℝ) ^ 2 * (K_pre n : ℝ) ^ 2 = (K_pre n : ℝ) ^ 4 by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hr4 hmul (by positivity) (by positivity)) (by norm_num)
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have h13 : 13 * Real.log (n : ℝ) * (((L_max n : ℝ) + 1) ^ 4 * ((n : ℝ) * C ^ 2)) ≤
          13 * 64 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hden (by linarith only [hln] : 0 ≤ 13 * Real.log (n : ℝ))
        linarith only [hmul, show 13 * Real.log (n : ℝ) *
          (64 * (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4) / (n : ℝ)) =
          13 * 64 * ((((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ)) by ring]
      have hrat : (((L_max n : ℝ) + 1) ^ 4 * (K_pre n : ℝ) ^ 4 * Real.log (n : ℝ)) / (n : ℝ) ≤
          1 / (2 : ℝ) ^ (100 : ℕ) := by
        rw [div_le_div_iff₀ hn_pos (by positivity), one_mul]
        rw [le_div_iff₀ (by positivity)] at hpoly
        linarith only [hpoly]
      have hnum : 13 * 64 * (1 / (2 : ℝ) ^ (100 : ℕ)) ≤ 1 / (2 : ℝ) ^ (80 : ℕ) := by norm_num
      have heps_sq : epsZ ^ 2 = (1 / (2 : ℝ) ^ (80 : ℕ)) / ((L_max n : ℝ) + 1) ^ 4 := by
        dsimp [epsZ]; field_simp
      rw [heps_sq, le_div_iff₀ (by positivity)]
      have hrearr : 13 * Real.log (n : ℝ) * ((n : ℝ) * C ^ 2) * ((L_max n : ℝ) + 1) ^ 4 =
          13 * Real.log (n : ℝ) * (((L_max n : ℝ) + 1) ^ 4 * ((n : ℝ) * C ^ 2)) := by ring
      rw [hrearr]
      nlinarith only [h13, hrat, hnum]
    calc ∑ r ∈ Finset.Icc 1 (L_max n), _
        ≤ ∑ _r ∈ Finset.Icc 1 (L_max n), Real.exp (-(13 * Real.log (n : ℝ))) := Finset.sum_le_sum hterm
      _ = (L_max n : ℝ) * Real.exp (-(13 * Real.log (n : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ (n : ℝ) * Real.exp (-(13 * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith only [hL1_le_n]) (Real.exp_pos _).le
      _ = Real.exp (-(12 * Real.log (n : ℝ))) := by
          conv_lhs => arg 1; rw [← Real.exp_log hn_pos]
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
          have h := exp_neg_12_log_le_half_n_neg10 hn
          have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by positivity
          linarith only [h, hnn]

/-! ## Matrix Algebra & Telescoping Helpers -/

private lemma matMul_assoc {n : ℕ} (M₁ M₂ M₃ : Fin n → Fin n → ℝ) (x y : Fin n) :
    matMul (matMul M₁ M₂) M₃ x y = matMul M₁ (matMul M₂ M₃) x y := by
  simp only [matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  ring

private lemma matMul_nonneg {n : ℕ} {M₁ M₂ : Fin n → Fin n → ℝ}
    (h1 : ∀ x y, 0 ≤ M₁ x y) (h2 : ∀ x y, 0 ≤ M₂ x y) (x y : Fin n) :
    0 ≤ matMul M₁ M₂ x y :=
  Finset.sum_nonneg fun z _ => mul_nonneg (h1 x z) (h2 z y)

private lemma matPow_nonneg {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hM : ∀ x y, 0 ≤ M x y) : ∀ d x y, 0 ≤ matPow M d x y
  | 0, x, y => by simp only [matPow]; split_ifs <;> norm_num
  | d + 1, x, y => matMul_nonneg (matPow_nonneg hM d) hM x y

private lemma matP_nonneg {n : ℕ} (A : BinaryDFA n) (x y : Fin n) :
    0 ≤ matP A x y := by
  unfold matP alphaTilt
  split_ifs <;> norm_num

private lemma matMB_nonneg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (x y : Fin n) :
    0 ≤ matMB A χ x y := by
  unfold matMB alphaTilt
  split_ifs <;> norm_num

private lemma matQU_nonneg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) (x y : Fin n) :
    0 ≤ matQU A χ U x y := by
  unfold matQU alphaTilt
  split_ifs <;> norm_num

private lemma rowSum_matMul {n : ℕ} (M₁ M₂ : Fin n → Fin n → ℝ) (x : Fin n) :
    rowSum (matMul M₁ M₂) x = ∑ z : Fin n, M₁ x z * rowSum M₂ z := by
  simp only [rowSum, matMul, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma rowSum_matQU_le_one {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) (x : Fin n) :
    rowSum (matQU A χ U) x ≤ 1 := by
  unfold rowSum matQU
  rw [Finset.sum_add_distrib]
  have h1 : (∑ y : Fin n, if A false x = y then 1 - alphaTilt else 0) = 1 - alphaTilt := by
    simp
  have h2 : (∑ y : Fin n, if (χ x = true ∨ x ∈ U) ∧ A true x = y then alphaTilt else 0) ≤
      alphaTilt := by
    by_cases h : χ x = true ∨ x ∈ U
    · simp [h]
    · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
      unfold alphaTilt; norm_num
  linarith

private lemma rowSum_matPow_le_one {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hM0 : ∀ x y, 0 ≤ M x y) (hM1 : ∀ x, rowSum M x ≤ 1) :
    ∀ d x, rowSum (matPow M d) x ≤ 1
  | 0, x => by simp [rowSum, matPow]
  | d + 1, x => by
    change rowSum (matMul (matPow M d) M) x ≤ 1
    rw [rowSum_matMul]
    calc ∑ z : Fin n, matPow M d x z * rowSum M z
        ≤ ∑ z : Fin n, matPow M d x z * 1 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hM1 z) (matPow_nonneg hM0 d x z)
      _ = rowSum (matPow M d) x := by simp [rowSum]
      _ ≤ 1 := rowSum_matPow_le_one hM0 hM1 d x

private lemma matPow_sub_eq_sum {n : ℕ} (Q M : Fin n → Fin n → ℝ) :
    ∀ d x y,
      matPow Q d x y - matPow M d x y =
        ∑ j ∈ Finset.range d,
          matMul (matPow M j) (matMul (fun u v => Q u v - M u v) (matPow Q (d - 1 - j))) x y
  | 0, x, y => by simp [matPow]
  | d + 1, x, y => by
    have hstep :
        matPow Q (d + 1) x y - matPow M (d + 1) x y =
          matMul (fun u v => matPow Q d u v - matPow M d u v) Q x y +
          matMul (matPow M d) (fun u v => Q u v - M u v) x y := by
      simp only [matPow, matMul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [hstep]
    rw [Finset.sum_range_succ]
    congr 1
    · simp only [matMul]
      have hsub : ∀ z : Fin n,
          (matPow Q d x z - matPow M d x z) * Q z y =
            ∑ j ∈ Finset.range d,
              matMul (matPow M j) (matMul (fun u v => Q u v - M u v) (matPow Q (d - 1 - j))) x z *
                Q z y := by
        intro z
        rw [matPow_sub_eq_sum Q M d x z, Finset.sum_mul]
      simp_rw [hsub]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < d := Finset.mem_range.mp hj
      have hidx : d + 1 - 1 - j = d - 1 - j + 1 := by omega
      change matMul (matMul (matPow M j)
          (matMul (fun u v => Q u v - M u v) (matPow Q (d - 1 - j)))) Q x y = _
      rw [matMul_assoc]
      simp only [hidx, matMul, matPow]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      change matMul (matMul (fun u v => Q u v - M u v) (matPow Q (d - 1 - j))) Q z y = _
      rw [matMul_assoc]
      rfl
    · have hzero : d + 1 - 1 - d = 0 := by omega
      rw [hzero]
      simp only [matMul, matPow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_nuDist_filter_le_of_eventEnu {n : ℕ} [NeZero n] {A : BinaryDFA n}
    {χ : Fin n → Bool} {d : ℕ} (hEnu : eventEnu n A χ) (hd : d < D_nu)
    {U : Finset (Fin n)} {ε : ℝ} (hε : 0 ≤ ε) (hU : (U.card : ℝ) ≤ ε * (n : ℝ)) :
    ∑ z ∈ U, nuDist A χ d z ≤ Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ d) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnu_nn : ∀ z, 0 ≤ nuDist A χ d z := fun z =>
    div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg (matMB_nonneg A χ) d x z) hn_pos.le
  have hcs : (∑ z ∈ U, nuDist A χ d z) ^ 2 ≤ (U.card : ℝ) * ∑ z ∈ U, nuDist A χ d z ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun z => nuDist A χ d z)
    simpa [one_mul, one_pow] using h
  have hsub : ∑ z ∈ U, nuDist A χ d z ^ 2 ≤ l2NormSq (nuDist A χ d) :=
    Finset.sum_le_univ_sum_of_nonneg fun z => sq_nonneg _
  have hbound : (n : ℝ) * l2NormSq (nuDist A χ d) ≤ (260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d)) :=
    hEnu d hd
  have hsq : (∑ z ∈ U, nuDist A χ d z) ^ 2 ≤
      (Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ d)) ^ 2 := by
    calc (∑ z ∈ U, nuDist A χ d z) ^ 2
        ≤ (U.card : ℝ) * l2NormSq (nuDist A χ d) :=
          le_trans hcs (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
      _ ≤ (ε * (n : ℝ)) * l2NormSq (nuDist A χ d) :=
          mul_le_mul_of_nonneg_right hU (Finset.sum_nonneg fun z _ => sq_nonneg _)
      _ = ε * ((n : ℝ) * l2NormSq (nuDist A χ d)) := by ring
      _ ≤ ε * ((260 / 100 : ℝ) * ((91 / 100 : ℝ) ^ (2 * d))) :=
          mul_le_mul_of_nonneg_left hbound hε
      _ = (Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ d)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hε, ← pow_mul]
          ring
  have hlhs_nn : 0 ≤ ∑ z ∈ U, nuDist A χ d z := Finset.sum_nonneg fun z _ => hnu_nn z
  have hrhs_nn : 0 ≤ Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ d) := by positivity
  rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

private lemma sum_nuDist_le_sqrt_Zd2 {n : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool)
    (d : ℕ) (U : Finset (Fin n)) :
    ∑ z ∈ U, nuDist A χ d z ≤ Real.sqrt (Z_d2 A χ d) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnu_nn : ∀ z, 0 ≤ nuDist A χ d z := fun z =>
    div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg (matMB_nonneg A χ) d x z) hn_pos.le
  have h1 : ∑ z ∈ U, nuDist A χ d z ≤ ∑ z : Fin n, nuDist A χ d z :=
    Finset.sum_le_univ_sum_of_nonneg hnu_nn
  have hsum_eq : ∑ z : Fin n, nuDist A χ d z =
      (∑ x : Fin n, rowSum (matPow (matMB A χ) d) x) / (n : ℝ) := by
    simp only [nuDist, rowSum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  have hcs : (∑ x : Fin n, rowSum (matPow (matMB A χ) d) x) ^ 2 ≤
      (n : ℝ) * ∑ x : Fin n, rowSum (matPow (matMB A χ) d) x ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun x => rowSum (matPow (matMB A χ) d) x)
    simpa [one_mul, one_pow] using h
  have hsq : ((∑ x : Fin n, rowSum (matPow (matMB A χ) d) x) / (n : ℝ)) ^ 2 ≤ Z_d2 A χ d := by
    rw [Z_d2, div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    calc (∑ x : Fin n, rowSum (matPow (matMB A χ) d) x) ^ 2 * (n : ℝ)
        ≤ ((n : ℝ) * ∑ x : Fin n, rowSum (matPow (matMB A χ) d) x ^ 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hn_pos.le
      _ = (∑ x : Fin n, rowSum (matPow (matMB A χ) d) x ^ 2) * (n : ℝ) ^ 2 := by ring
  have h2 : (∑ x : Fin n, rowSum (matPow (matMB A χ) d) x) / (n : ℝ) ≤ Real.sqrt (Z_d2 A χ d) := by
    have hnn : 0 ≤ (∑ x : Fin n, rowSum (matPow (matMB A χ) d) x) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun x _ =>
        Finset.sum_nonneg fun y _ => matPow_nonneg (matMB_nonneg A χ) d x y) hn_pos.le
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-- Lemma 5.1(2) (Deterministic Telescoping): On `E_ν ∩ E_{Z2}`, every `U ⊆ Fin n` with
`|U| ≤ ε n` satisfies the uniform `Q_U^d - M_{B,α}^d` bound for all `d ≤ L' ≤ L_max`. -/
theorem lemma5_1_telescoping {n L' : ℕ} [NeZero n] {A : BinaryDFA n} {χ : Fin n → Bool}
    (hEnu : eventEnu n A χ) (hEZ2 : eventEZ2 n A χ)
    (hL' : L' ≤ L_max n) {U : Finset (Fin n)} {ε : ℝ} (hε : 0 ≤ ε)
    (hU : (U.card : ℝ) ≤ ε * (n : ℝ)) :
    ∀ d ≤ L',
      (∑ x : Fin n, (rowSum (matPow (matQU A χ U) d) x - rowSum (matPow (matMB A χ) d) x)) / (n : ℝ) ≤
        alphaTilt * (18 * Real.sqrt ε + 12 * ((91 / 100 : ℝ) ^ D_nu)) := by
  intro d hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hα_nn : 0 ≤ alphaTilt := by unfold alphaTilt; norm_num
  have hdiff_le : ∀ x : Fin n,
      rowSum (matPow (matQU A χ U) d) x - rowSum (matPow (matMB A χ) d) x ≤
        alphaTilt * ∑ j ∈ Finset.range d, ∑ z ∈ U, matPow (matMB A χ) j x z := by
    intro x
    have hrow : rowSum (matPow (matQU A χ U) d) x - rowSum (matPow (matMB A χ) d) x =
        ∑ y : Fin n, (matPow (matQU A χ U) d x y - matPow (matMB A χ) d x y) := by
      simp [rowSum, Finset.sum_sub_distrib]
    rw [hrow]
    simp_rw [matPow_sub_eq_sum (matQU A χ U) (matMB A χ) d x]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hrhs : ∑ y : Fin n,
        matMul (matPow (matMB A χ) j)
          (matMul (fun u v => matQU A χ U u v - matMB A χ u v)
            (matPow (matQU A χ U) (d - 1 - j))) x y =
        ∑ z : Fin n, matPow (matMB A χ) j x z *
          ∑ w : Fin n, (matQU A χ U z w - matMB A χ z w) *
            rowSum (matPow (matQU A χ U) (d - 1 - j)) w := by
      change rowSum (matMul (matPow (matMB A χ) j)
        (matMul (fun u v => matQU A χ U u v - matMB A χ u v)
          (matPow (matQU A χ U) (d - 1 - j)))) x = _
      rw [rowSum_matMul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [rowSum_matMul]
    rw [hrhs, Finset.mul_sum]
    have hinner : ∀ z : Fin n,
        ∑ w : Fin n, (matQU A χ U z w - matMB A χ z w) *
          rowSum (matPow (matQU A χ U) (d - 1 - j)) w ≤
        if z ∈ U then alphaTilt else 0 := by
      intro z
      have hterm : ∀ w : Fin n,
          (matQU A χ U z w - matMB A χ z w) *
            rowSum (matPow (matQU A χ U) (d - 1 - j)) w ≤
          if z ∈ U ∧ A true z = w then alphaTilt else 0 := by
        intro w
        have hdiff_nn : 0 ≤ matQU A χ U z w - matMB A χ z w := by
          unfold matQU matMB
          split_ifs <;> first | linarith | tauto
        have hdiff_ub : matQU A χ U z w - matMB A χ z w ≤
            if z ∈ U ∧ A true z = w then alphaTilt else 0 := by
          unfold matQU matMB
          by_cases h1 : χ z = true ∧ A true z = w
          · simp only [h1.1, h1.2, true_or, and_self, ↓reduceIte, sub_self]
            split_ifs <;> linarith
          · by_cases h2 : (χ z = true ∨ z ∈ U) ∧ A true z = w
            · have hzU : z ∈ U := by tauto
              have hχf : χ z ≠ true := fun hc => h1 ⟨hc, h2.2⟩
              simp [h2, hzU, hχf]
            · simp only [h1, h2, ↓reduceIte, add_zero, sub_self]
              split_ifs <;> linarith
        have hq1 : rowSum (matPow (matQU A χ U) (d - 1 - j)) w ≤ 1 :=
          rowSum_matPow_le_one (matQU_nonneg A χ U) (rowSum_matQU_le_one A χ U) (d - 1 - j) w
        calc (matQU A χ U z w - matMB A χ z w) *
              rowSum (matPow (matQU A χ U) (d - 1 - j)) w
            ≤ (matQU A χ U z w - matMB A χ z w) * 1 :=
              mul_le_mul_of_nonneg_left hq1 hdiff_nn
          _ = matQU A χ U z w - matMB A χ z w := mul_one _
          _ ≤ if z ∈ U ∧ A true z = w then alphaTilt else 0 := hdiff_ub
      calc ∑ w : Fin n, (matQU A χ U z w - matMB A χ z w) *
              rowSum (matPow (matQU A χ U) (d - 1 - j)) w
          ≤ ∑ w : Fin n, if z ∈ U ∧ A true z = w then alphaTilt else 0 :=
            Finset.sum_le_sum fun w _ => hterm w
        _ = if z ∈ U then alphaTilt else 0 := by
            by_cases hz : z ∈ U <;> simp [hz]
    calc ∑ z : Fin n, matPow (matMB A χ) j x z *
            ∑ w : Fin n, (matQU A χ U z w - matMB A χ z w) *
              rowSum (matPow (matQU A χ U) (d - 1 - j)) w
        ≤ ∑ z : Fin n, matPow (matMB A χ) j x z * (if z ∈ U then alphaTilt else 0) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hinner z) (matPow_nonneg (matMB_nonneg A χ) j x z)
      _ = ∑ z ∈ U, alphaTilt * matPow (matMB A χ) j x z := by
          have hflt : Finset.univ.filter (fun z : Fin n => z ∈ U) = U := by
            ext z; simp
          simp_rw [mul_ite, mul_zero]
          rw [← Finset.sum_filter, hflt]
          refine Finset.sum_congr rfl fun z _ => mul_comm _ _
  have htot : (∑ x : Fin n, (rowSum (matPow (matQU A χ U) d) x - rowSum (matPow (matMB A χ) d) x)) / (n : ℝ) ≤
      alphaTilt * ∑ j ∈ Finset.range d, ∑ z ∈ U, nuDist A χ j z := by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hdiff_le x
    rw [← Finset.mul_sum, Finset.sum_comm] at hsum
    have hswap : ∑ j ∈ Finset.range d, ∑ x : Fin n, ∑ z ∈ U, matPow (matMB A χ) j x z =
        ∑ j ∈ Finset.range d, ∑ z ∈ U, ∑ x : Fin n, matPow (matMB A χ) j x z :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hswap] at hsum
    calc (∑ x : Fin n, (rowSum (matPow (matQU A χ U) d) x - rowSum (matPow (matMB A χ) d) x)) / (n : ℝ)
        ≤ (alphaTilt * ∑ j ∈ Finset.range d, ∑ z ∈ U, ∑ x : Fin n, matPow (matMB A χ) j x z) / (n : ℝ) :=
          div_le_div_of_nonneg_right hsum hn_pos.le
      _ = alphaTilt * ∑ j ∈ Finset.range d, ∑ z ∈ U, nuDist A χ j z := by
          simp only [nuDist, mul_div_assoc, Finset.sum_div]
  refine le_trans htot (mul_le_mul_of_nonneg_left ?_ hα_nn)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range d) (fun j => j < D_nu)]
  have hpart1 : ∑ j ∈ (Finset.range d).filter (fun j => j < D_nu), ∑ z ∈ U, nuDist A χ j z ≤
      18 * Real.sqrt ε := by
    calc ∑ j ∈ (Finset.range d).filter (fun j => j < D_nu), ∑ z ∈ U, nuDist A χ j z
        ≤ ∑ j ∈ (Finset.range d).filter (fun j => j < D_nu),
            Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j hj =>
            sum_nuDist_filter_le_of_eventEnu hEnu (Finset.mem_filter.mp hj).2 hε hU
      _ ≤ ∑ j ∈ Finset.range D_nu,
            Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro j hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ = Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ∑ j ∈ Finset.range D_nu, ((91 / 100 : ℝ) ^ j) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * (100 / 9 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num)]
          have hpow_nn : (0 : ℝ) ≤ (91 / 100 : ℝ) ^ D_nu := by positivity
          have hden : ((91 / 100 : ℝ) ^ D_nu - 1) / (91 / 100 - 1) =
              (1 - (91 / 100 : ℝ) ^ D_nu) * (100 / 9 : ℝ) := by ring
          rw [hden]
          linarith
      _ ≤ 18 * Real.sqrt ε := by
          have hconst : Real.sqrt (260 / 100 : ℝ) * (100 / 9 : ℝ) ≤ 18 := by
            have h1 : Real.sqrt (260 / 100 : ℝ) ≤ 18 * (9 / 100 : ℝ) := by
              rw [Real.sqrt_le_left (by norm_num)]
              norm_num
            linarith
          have hsqε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
          nlinarith
  have hpart2 : ∑ j ∈ (Finset.range d).filter (fun j => ¬ j < D_nu), ∑ z ∈ U, nuDist A χ j z ≤
      12 * ((91 / 100 : ℝ) ^ D_nu) := by
    calc ∑ j ∈ (Finset.range d).filter (fun j => ¬ j < D_nu), ∑ z ∈ U, nuDist A χ j z
        ≤ ∑ j ∈ (Finset.range d).filter (fun j => ¬ j < D_nu), Real.sqrt (Z_d2 A χ j) :=
          Finset.sum_le_sum fun j _ => sum_nuDist_le_sqrt_Zd2 A χ j U
      _ ≤ ∑ j ∈ Finset.Icc D_nu (L_max n), Real.sqrt (Z_d2 A χ j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.sqrt_nonneg _)
          intro j hj
          have ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
          have hj_lt : j < d := Finset.mem_range.mp hj1
          exact Finset.mem_Icc.mpr ⟨not_lt.mp hj2, by omega⟩
      _ ≤ 12 * ((91 / 100 : ℝ) ^ D_nu) := hEZ2.2
  linarith

end SzykulaAvgReset
