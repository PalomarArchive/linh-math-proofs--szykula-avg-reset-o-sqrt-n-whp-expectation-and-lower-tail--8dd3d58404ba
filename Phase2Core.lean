module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import PreimageAndCycles
public import BlueGraph
public import WalkConcentration
public import MixingAndResolvent
public import Phase2Algorithm

@[expose] public section

/-!
# Phase2Core: Phase 2 State Machine, Deferred Reveal Schedule & Exact-`ℙ_α` Suffix Law

Formalizes Section 6 (Part B — Proposition 6.4 and the parameterized Phase 2 contraction
theorem used by both Theorem A and Theorem C):
- **Section 1:** Elementary parameter and ledger inequalities derived from `Phase2Admissible`.
- **Section 2:** Finite uniform sampler for rational distributions and the Phase 2
  macro-block state machine on `Ω = BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀`.
- **Section 3:** Construction of the `DeferredRevealSchedule` for Phase 2 and marginal
  reduction from `dfaProb n` to the joint space.
- **Section 4:** Macro-block good event `E_q`, exact-`ℙ_α` word law, and clean RN coupling.
- **Section 5:** Proposition 6.4(1)–(2) macro-block conditional expectation bounds for
  Red-only reveals (`≤ 0.286 L s_m`) and starvation (`≤ 0.58 B_macro`).
- **Section 6:** Epoch Azuma–Hoeffding concentration for reveals, starvation, and good-step
  merges (via Lemma 6.1).
- **Section 7:** Epoch induction and end-to-end proof of `phase2_contraction`.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Section 1: Elementary Parameter & Ledger Inequalities -/

lemma two_le_N0 : 2 ≤ N0 := by
  unfold N0
  exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))

lemma alphaTilt_nonneg : (0 : ℝ) ≤ alphaTilt := by norm_num [alphaTilt]
lemma alphaTilt_le_one : alphaTilt ≤ (1 : ℝ) := by norm_num [alphaTilt]
lemma thetaBlue_nonneg : (0 : ℝ) ≤ thetaBlue := by norm_num [thetaBlue]
lemma thetaBlue_le_one : thetaBlue ≤ (1 : ℝ) := by norm_num [thetaBlue]
lemma epsRev_nonneg : (0 : ℝ) ≤ epsRev := by norm_num [epsRev]
lemma epsRev_le_ten_neg5 : epsRev ≤ (1 / 100000 : ℝ) := by norm_num [epsRev]
lemma M_ub_lt_one : M_ub < (1 : ℝ) := by norm_num [M_ub]
lemma betaStar_gt_one : (1 : ℝ) < betaStar := by norm_num [betaStar]
lemma betaStar_pos : (0 : ℝ) < betaStar := by norm_num [betaStar]
lemma log_betaStar_pos : (0 : ℝ) < Real.log betaStar := Real.log_pos betaStar_gt_one
lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

lemma n_pos_of_admissible {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀) :
    (0 : ℝ) < (n : ℝ) := by
  have h2 : 2 ≤ n := le_trans two_le_N0 hadm.1
  positivity

lemma sEpoch_antitone (n : ℕ) {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    sEpoch n δ₀ m₂ ≤ sEpoch n δ₀ m₁ := by
  unfold sEpoch
  have hpow : (2 : ℝ) ^ (-(m₂ : ℤ)) ≤ (2 : ℝ) ^ (-(m₁ : ℤ)) := by
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  have hfac : 0 ≤ δ₀ * Real.sqrt (n : ℝ) := mul_nonneg hδ0 (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hpow hfac
  simpa [mul_assoc] using hmul

lemma sEpoch_succ (n : ℕ) (δ₀ : ℝ) (m : ℕ) :
    sEpoch n δ₀ (m + 1) = sEpoch n δ₀ m / 2 := by
  unfold sEpoch
  have hpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) / 2 := by
    have heq : (-((m + 1 : ℕ) : ℤ)) = (-(m : ℤ)) - 1 := by omega
    rw [heq, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hpow]
  ring

lemma sEpoch_zero (n : ℕ) (δ₀ : ℝ) :
    sEpoch n δ₀ 0 = δ₀ * Real.sqrt (n : ℝ) := by
  simp [sEpoch]

lemma rEpoch_ge_100000 {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm : m ≤ M_epochs n) :
    100000 ≤ rEpoch n δ₀ m := by
  have hsM : (40000000 : ℝ) ≤ sEpoch n δ₀ (M_epochs n) :=
    le_trans (le_max_left _ _) hadm.2.2.2.2.2
  have hsm : (40000000 : ℝ) ≤ sEpoch n δ₀ m :=
    le_trans hsM (sEpoch_antitone n (le_of_lt hadm.2.1) hm)
  unfold rEpoch
  have h1 : (100000 : ℝ) ≤ (Nat.ceil (sEpoch n δ₀ m / 400) : ℝ) :=
    le_trans (by linarith) (Nat.le_ceil _)
  exact Nat.cast_le.mp h1

lemma dEpoch_pos {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm2 : m ≤ M_epochs n) :
    1 ≤ dEpoch n δ₀ m := by
  have hn : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hrm_pos : (0 : ℝ) < (rEpoch n δ₀ m : ℝ) := by
    have := rEpoch_ge_100000 hadm hm2; positivity
  have hsm_le : sEpoch n δ₀ m ≤ delta0Base * Real.sqrt (n : ℝ) := by
    calc sEpoch n δ₀ m ≤ sEpoch n δ₀ 0 := sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.zero_le m)
      _ = δ₀ * Real.sqrt (n : ℝ) := sEpoch_zero n δ₀
      _ ≤ delta0Base * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hadm.2.2.1 (Real.sqrt_nonneg _)
  have hs_ge : (40000000 : ℝ) ≤ sEpoch n δ₀ m :=
    le_trans (le_trans (le_max_left _ _) hadm.2.2.2.2.2)
      (sEpoch_antitone n (le_of_lt hadm.2.1) hm2)
  have hrm_le : (rEpoch n δ₀ m : ℝ) ≤ sEpoch n δ₀ m / 400 + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith))
  have hrm_sq_lt : (rEpoch n δ₀ m : ℝ) ^ 2 < C0Param * (n : ℝ) := by
    have hrm_le2 : (rEpoch n δ₀ m : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt (n : ℝ) := by
      have h1 : sEpoch n δ₀ m / 400 + 1 ≤ sEpoch n δ₀ m / 300 := by linarith
      have h2 : sEpoch n δ₀ m / 300 ≤ delta0Base / 300 * Real.sqrt (n : ℝ) := by linarith
      have h3 : delta0Base / 300 ≤ (1 / 100 : ℝ) := by norm_num [delta0Base]
      have h4 : delta0Base / 300 * Real.sqrt (n : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
      linarith
    have hsq : (rEpoch n δ₀ m : ℝ) ^ 2 ≤ ((1 / 100 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hrm_pos) hrm_le2 2
    have hsq2 : ((1 / 100 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (1 / 10000 : ℝ) * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hn)]
      norm_num
    have hC0 : (1 / 10000 : ℝ) * (n : ℝ) < C0Param * (n : ℝ) := by
      unfold C0Param; linarith
    linarith
  have hratio : 1 < C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 := by
    rw [one_lt_div (pow_pos hrm_pos 2)]
    exact hrm_sq_lt
  have hlog_pos : 0 < logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) :=
    div_pos (Real.log_pos hratio) log_betaStar_pos
  unfold dEpoch
  exact Nat.ceil_pos.mpr hlog_pos

lemma dEpoch_beta_bounds {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm2 : m ≤ M_epochs n) :
    C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤ betaStar ^ (dEpoch n δ₀ m) ∧
    betaStar ^ (dEpoch n δ₀ m) ≤ betaStar * (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hrm_pos : (0 : ℝ) < (rEpoch n δ₀ m : ℝ) := by
    have := rEpoch_ge_100000 hadm hm2; positivity
  set X : ℝ := C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2
  have hX_pos : 0 < X := div_pos (mul_pos (by norm_num [C0Param]) hn) (pow_pos hrm_pos 2)
  have hd_pos : 1 ≤ dEpoch n δ₀ m := dEpoch_pos hadm hm2
  have hceil_ge : logBetaStar X ≤ (dEpoch n δ₀ m : ℝ) := Nat.le_ceil _
  have hceil_lt : (dEpoch n δ₀ m : ℝ) ≤ logBetaStar X + 1 := by
    have hnn : 0 ≤ logBetaStar X := by
      have : 0 < dEpoch n δ₀ m := hd_pos
      unfold dEpoch at this
      exact le_of_lt (Nat.ceil_pos.mp this)
    exact le_of_lt (Nat.ceil_lt_add_one hnn)
  have hX_eq : X = betaStar ^ (logBetaStar X) := by
    unfold logBetaStar
    rw [Real.rpow_def_of_pos betaStar_pos, mul_div_cancel₀ _ (ne_of_gt log_betaStar_pos),
      Real.exp_log hX_pos]
  constructor
  · calc X = betaStar ^ (logBetaStar X) := hX_eq
      _ ≤ betaStar ^ (dEpoch n δ₀ m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt betaStar_gt_one) hceil_ge
      _ = betaStar ^ (dEpoch n δ₀ m) := Real.rpow_natCast _ _
  · calc betaStar ^ (dEpoch n δ₀ m) = betaStar ^ (dEpoch n δ₀ m : ℝ) :=
          (Real.rpow_natCast _ _).symm
      _ ≤ betaStar ^ (logBetaStar X + 1) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt betaStar_gt_one) hceil_lt
      _ = betaStar ^ (logBetaStar X) * betaStar ^ (1 : ℝ) :=
          Real.rpow_add betaStar_pos _ _
      _ = betaStar * X := by rw [Real.rpow_one, ← hX_eq, mul_comm]

lemma dEpoch_le_D_max {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm2 : m ≤ M_epochs n) :
    dEpoch n δ₀ m ≤ D_max n δ₀ := by
  have hn : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hlog2_ge : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hadm.1
  have hlog2_pos : 0 < log2Real n := by linarith
  have hδ0_pos : 0 < δ₀ := hadm.2.1
  -- `2^m ≤ 2^{M_epochs n} ≤ 2 * log2Real n`
  have hM_lt : (M_epochs n : ℝ) ≤ Real.log (log2Real n) / Real.log 2 + 1 := by
    unfold M_epochs
    apply le_of_lt (Nat.ceil_lt_add_one _)
    exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt log_two_pos)
  have h2m_le : (2 : ℝ) ^ m ≤ 2 * log2Real n := by
    calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (M_epochs n : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.cast_le.mpr hm2)
      _ ≤ (2 : ℝ) ^ (Real.log (log2Real n) / Real.log 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_lt
      _ = (2 : ℝ) ^ (Real.log (log2Real n) / Real.log 2) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 2 * log2Real n := by
          rw [Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_div_cancel₀ _ (ne_of_gt log_two_pos), Real.exp_log hlog2_pos, mul_comm]
  -- `r_m ≥ s_m / 400 = δ₀ √n / (400 * 2^m) ≥ δ₀ √n / (800 * log2Real n)`
  have hrm_ge : δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n) ≤ (rEpoch n δ₀ m : ℝ) := by
    have hs_ge : δ₀ * Real.sqrt (n : ℝ) / (2 * log2Real n) ≤ sEpoch n δ₀ m := by
      unfold sEpoch
      rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hδ0_pos) (Real.sqrt_nonneg _))
        (by positivity) h2m_le
    calc δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n)
        = (δ₀ * Real.sqrt (n : ℝ) / (2 * log2Real n)) / 400 := by ring
      _ ≤ sEpoch n δ₀ m / 400 := by linarith
      _ ≤ (rEpoch n δ₀ m : ℝ) := Nat.le_ceil _
  have hrm_lb_pos : 0 < δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n) := by positivity
  have hratio_le :
      C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤
        (38400 : ℝ) * (log2Real n / δ₀) ^ 2 := by
    have hsq : (δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n)) ^ 2 ≤ (rEpoch n δ₀ m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hrm_lb_pos) hrm_ge 2
    have hdiv : C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤
        C0Param * (n : ℝ) / (δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n)) ^ 2 :=
      div_le_div_of_nonneg_left (by unfold C0Param; positivity) (pow_pos hrm_lb_pos 2) hsq
    have hsimp : C0Param * (n : ℝ) / (δ₀ * Real.sqrt (n : ℝ) / (800 * log2Real n)) ^ 2 =
        (38400 : ℝ) * (log2Real n / δ₀) ^ 2 := by
      unfold C0Param
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn)]
      field_simp [ne_of_gt hn, ne_of_gt hδ0_pos, ne_of_gt hlog2_pos]
      norm_num
    linarith
  have hlog_le :
      logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) ≤
        2 * logBetaStar (log2Real n / δ₀) + 34 := by
    have hpos_l : 0 < C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 := by
      have := rEpoch_ge_100000 hadm hm2; unfold C0Param; positivity
    have hlog_mono :
        logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) ≤
        logBetaStar ((38400 : ℝ) * (log2Real n / δ₀) ^ 2) :=
      div_le_div_of_nonneg_right (Real.log_le_log hpos_l hratio_le) (le_of_lt log_betaStar_pos)
    have hsplit :
        logBetaStar ((38400 : ℝ) * (log2Real n / δ₀) ^ 2) =
        logBetaStar 38400 + 2 * logBetaStar (log2Real n / δ₀) := by
      unfold logBetaStar
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    have h38400 : logBetaStar 38400 ≤ 34 := by
      unfold logBetaStar
      rw [div_le_iff₀ log_betaStar_pos]
      have hpow : (38400 : ℝ) ≤ betaStar ^ (34 : ℕ) := by
        unfold betaStar; norm_num
      calc Real.log 38400 ≤ Real.log (betaStar ^ (34 : ℕ)) :=
            Real.log_le_log (by norm_num) hpow
        _ = 34 * Real.log betaStar := by rw [Real.log_pow]; push_cast; ring
    linarith
  unfold dEpoch D_max
  have h1 : (Nat.ceil (logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2)) : ℝ) ≤
      ((Nat.ceil (2 * logBetaStar (log2Real n / δ₀)) + 35 : ℕ) : ℝ) := by
    have hnn : 0 ≤ logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) := by
      have hd := dEpoch_pos hadm hm2
      unfold dEpoch at hd
      exact le_of_lt (Nat.ceil_pos.mp hd)
    have hceil1 := le_of_lt (Nat.ceil_lt_add_one hnn)
    have hceil2 := Nat.le_ceil (2 * logBetaStar (log2Real n / δ₀))
    push_cast
    linarith
  exact Nat.cast_le.mp h1

lemma macroBlockLen_le_L_max_sub_one {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : ℕ} (hm2 : m ≤ M_epochs n) :
    macroBlockLen n δ₀ m ≤ L_max n - 1 := by
  unfold macroBlockLen
  have hd : dEpoch n δ₀ m ≤ D_max n δ₀ := dEpoch_le_D_max hadm hm2
  calc L_macro n + B_macro n * (1 + dEpoch n δ₀ m)
      ≤ L_macro n + B_macro n * (1 + D_max n δ₀) := by gcongr
    _ ≤ L_max n - 1 := hadm.2.2.2.2.1

lemma D_max_pos (n : ℕ) (δ₀ : ℝ) :
    1 ≤ D_max n δ₀ := by
  unfold D_max; omega

lemma D_max_le_D_pair {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀) :
    D_max n δ₀ ≤ D_pair n := by
  have h1 : (D_max n δ₀ : ℝ) ≤ (3 / 10 : ℝ) * log2Real n := hadm.2.2.2.1
  have hlog2 : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hadm.1
  have h2 : (3 / 10 : ℝ) * log2Real n ≤ (D_pair n : ℝ) := by
    unfold D_pair
    exact le_trans (by linarith) (Nat.le_ceil _)
  exact Nat.cast_le.mp (le_trans h1 h2)

/-! ## Section 2: Finite Uniform Sampler & Phase 2 State Machine -/

/-- Exact finite uniform sampler for any rational probability distribution on a nonempty
finite type `α` with common denominator `D > 0`. -/
lemma exists_fin_sampler {α : Type*} [Fintype α] [Nonempty α] (D : ℕ) [NeZero D]
    (p : α → ℝ) (hp_sum : ∑ u, p u = 1)
    (hp_rat : ∀ u, ∃ k : ℕ, p u = (k : ℝ) / (D : ℝ)) :
    ∃ f : Fin D → α, ∀ u, (FinProb.uniform (Ω := Fin D)).prob (fun x => f x = u) = p u := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let k : α → ℕ := fun u => Classical.choose (hp_rat u)
  have hk : ∀ u, p u = (k u : ℝ) / (D : ℝ) := fun u => Classical.choose_spec (hp_rat u)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hsum_k : ∑ u, k u = D := by
    have h1 : ((∑ u, k u : ℕ) : ℝ) / (D : ℝ) = 1 := by
      rw [Nat.cast_sum, Finset.sum_div]
      simpa [hk] using hp_sum
    have h2 : ((∑ u, k u : ℕ) : ℝ) = (D : ℝ) := by
      rwa [div_eq_one_iff_eq (ne_of_gt hD_pos)] at h1
    exact Nat.cast_injective h2
  let kFin : Fin (Fintype.card α) → ℕ := fun i => k (e.symm i)
  have hsum_kFin : ∑ i, kFin i = D := by
    have := Equiv.sum_comp e.symm k
    simpa [kFin] using this.trans hsum_k
  let pref : ℕ → ℕ := fun m =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card α) => j.1 < m), kFin j
  have hpref_zero : pref 0 = 0 := by simp [pref]
  have hpref_card : pref (Fintype.card α) = D := by
    simp [pref, hsum_kFin]
  have hpref_succ : ∀ i : Fin (Fintype.card α), pref (i.1 + 1) = pref i.1 + kFin i := by
    intro i
    have hfilt :
        Finset.univ.filter (fun j : Fin (Fintype.card α) => j.1 < i.1 + 1) =
        insert i (Finset.univ.filter (fun j : Fin (Fintype.card α) => j.1 < i.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin (Fintype.card α) => j.1 < i.1) := by
      simp
    simp only [pref, hfilt, Finset.sum_insert hnotmem, add_comm]
  have hpref_mono : ∀ {a b : ℕ}, a ≤ b → pref a ≤ pref b := by
    intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    · intro _ _ _; exact Nat.zero_le _
  have hex : ∀ x : Fin D, ∃ i : Fin (Fintype.card α), pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1) := by
    intro x
    have hS : (Finset.univ.filter (fun i : Fin (Fintype.card α) => x.1 < pref (i.1 + 1))).Nonempty := by
      have hcard_pos : 0 < Fintype.card α := Fintype.card_pos
      refine ⟨⟨Fintype.card α - 1, Nat.sub_lt hcard_pos Nat.one_pos⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : Fintype.card α - 1 + 1 = Fintype.card α := Nat.sub_add_cancel hcard_pos
      rw [hsub, hpref_card]
      exact x.isLt
    set i := (Finset.univ.filter (fun i : Fin (Fintype.card α) => x.1 < pref (i.1 + 1))).min' hS
    have hi_mem : i ∈ Finset.univ.filter (fun i : Fin (Fintype.card α) => x.1 < pref (i.1 + 1)) :=
      Finset.min'_mem _ hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
    refine ⟨i, ?_, hi_mem⟩
    by_cases hi0 : i.1 = 0
    · rw [hi0, hpref_zero]; exact Nat.zero_le _
    · have hi_lt : i.1 < Fintype.card α := i.isLt
      let prev : Fin (Fintype.card α) := ⟨i.1 - 1, by omega⟩
      have hlt : prev < i := Fin.lt_def.mpr (by dsimp [prev]; omega)
      have hnot : prev ∉ Finset.univ.filter (fun j : Fin (Fintype.card α) => x.1 < pref (j.1 + 1)) := by
        intro hmem
        have := Finset.min'_le _ prev hmem
        exact not_le_of_gt hlt this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hprev_eq : prev.1 + 1 = i.1 := by simp [prev]; omega
      simpa [hprev_eq] using hnot
  let f : Fin D → α := fun x => e.symm (Classical.choose (hex x))
  refine ⟨f, fun u => ?_⟩
  have huniq : ∀ (x : Fin D) (i : Fin (Fintype.card α)),
      f x = e.symm i ↔ pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1) := by
    intro x i
    constructor
    · intro hfx
      have heq : Classical.choose (hex x) = i := e.symm.injective hfx
      rw [← heq]
      exact Classical.choose_spec (hex x)
    · intro hrange
      set j := Classical.choose (hex x)
      have hj : pref j.1 ≤ x.1 ∧ x.1 < pref (j.1 + 1) := Classical.choose_spec (hex x)
      have hij : j = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : pref (j.1 + 1) ≤ pref i.1 := hpref_mono (Nat.succ_le_of_lt hlt)
          omega
        · have hle : pref (i.1 + 1) ≤ pref j.1 := hpref_mono (Nat.succ_le_of_lt hgt)
          omega
      exact congrArg e.symm hij
  let i := e u
  have hfilt :
      Finset.univ.filter (fun x : Fin D => f x = u) =
      Finset.univ.filter (fun x : Fin D => pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hu : u = e.symm i := (e.symm_apply_apply u).symm
    conv_lhs => rw [hu]
    exact huniq x i
  have hcard :
      (Finset.univ.filter (fun x : Fin D => pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1))).card = kFin i := by
    have hle_D : pref (i.1 + 1) ≤ D := by
      rw [← hpref_card]
      exact hpref_mono (Nat.succ_le_of_lt i.isLt)
    have hbij :
        Finset.univ.filter (fun x : Fin D => pref i.1 ≤ x.1 ∧ x.1 < pref (i.1 + 1)) =
        (Finset.range (kFin i)).attach.image
          (fun m => ⟨pref i.1 + m.1, by
            have hm := Finset.mem_range.mp m.2
            have := hpref_succ i
            omega⟩) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨x.1 - pref i.1, ?_, ?_⟩
        · have := hpref_succ i; omega
        · omega
      · rintro ⟨m, hm, hmx⟩
        have := hpref_succ i
        omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simp only [Fin.ext_iff] at hab
      exact Subtype.ext (Nat.add_left_cancel hab)
  simp only [FinProb.prob, FinProb.uniform, hfilt, Finset.sum_const, hcard, nsmul_eq_mul,
    Fintype.card_fin]
  have hku : kFin i = k u := by simp [kFin, i]
  rw [hku, hk u, div_eq_mul_inv]

/-- Common denominator for exact finite sampling of `q_k^{miss}` at `(n, d, r)`. -/
def missSamplerDenom (n d r : ℕ) : ℕ := 25 ^ d * (n ^ r).factorial

lemma missSamplerDenom_pos (n d r : ℕ) : 0 < missSamplerDenom n d r :=
  Nat.mul_pos (pow_pos (by norm_num) d) (Nat.factorial_pos _)

instance missSamplerDenom_neZero (n d r : ℕ) : NeZero (missSamplerDenom n d r) :=
  ⟨Nat.ne_of_gt (missSamplerDenom_pos n d r)⟩

/-- Auxiliary randomness for a single step `k` in epoch `em`: `(c_k, u_ind, miss_seed)`. -/
abbrev StepAux (n : ℕ) (δ₀ : ℝ) (em : ℕ) : Type :=
  Bool × (Fin (dEpoch n δ₀ em) → Bool) ×
    Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em))

/-- Auxiliary randomness for a single macro-block in epoch `em`: `(w_pad, step_aux)`. -/
abbrev MacroBlockAux (n : ℕ) (δ₀ : ℝ) (em : ℕ) : Type :=
  (Fin (L_macro n) → Bool) × (Fin (B_macro n) → StepAux n δ₀ em)

/-- Full Phase 2 auxiliary space `Ω_aux` across all `M` epochs and `Q_m` macro-blocks. -/
abbrev Phase2Aux (n : ℕ) (δ₀ : ℝ) : Type :=
  ∀ m : Fin (M_epochs n), Fin (QEpoch n δ₀ (m.1 + 1)) → MacroBlockAux n δ₀ (m.1 + 1)

/-- Independent distribution on `StepAux n δ₀ em`. -/
noncomputable def stepAuxProb (n : ℕ) (δ₀ : ℝ) (em : ℕ) : FinProb (StepAux n δ₀ em) :=
  (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).prod
    ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (dEpoch n δ₀ em)).prod
      (FinProb.uniform (Ω := Fin (missSamplerDenom n (dEpoch n δ₀ em) (rEpoch n δ₀ em)))))

/-- Independent distribution on `MacroBlockAux n δ₀ em`. -/
noncomputable def macroBlockAuxProb (n : ℕ) (δ₀ : ℝ) (em : ℕ) :
    FinProb (MacroBlockAux n δ₀ em) :=
  (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).prod
    (FinProb.pi (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ em))

/-- Independent distribution on `Phase2Aux n δ₀`. -/
noncomputable def phase2AuxProb (n : ℕ) (δ₀ : ℝ) : FinProb (Phase2Aux n δ₀) :=
  FinProb.pi (fun m : Fin (M_epochs n) =>
    FinProb.pi (fun _ : Fin (QEpoch n δ₀ (m.1 + 1)) => macroBlockAuxProb n δ₀ (m.1 + 1)))

/-- Fallback distribution `q_k^{miss}(u) = (ℙ_α(u) - qMerge(u)) / (1 - M_k)`. -/
noncomputable def qMiss {n d : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool)
    (r : ℕ) (u : Fin d → Bool) : ℝ :=
  (wordProbAlpha alphaTilt (List.ofFn u) - qMerge A χ r u) / (1 - totalMergeProb A χ d r)

/-- Exact finite uniform sampler for `qMiss` whenever `∀ u, qMerge u ≤ ℙ_α(u)` and `M_k < 1`;
depends only on `blueObs A χ`. -/
noncomputable def sampleMiss {n d : ℕ} [NeZero n]
    (bo : (Fin n → Fin n) × (Fin n → Bool) × (Fin n → Option (Fin n)))
    (r : ℕ) : Fin (missSamplerDenom n d r) → (Fin d → Bool) :=
  open Classical in
  -- Reconstruct a canonical DFA `A_bo` agreeing with `bo` on `δ_a` and `δ_b|_B`
  let A_bo : BinaryDFA n := fun c v =>
    if c = false then bo.1 v else (bo.2.2 v).getD ⟨0, NeZero.pos n⟩
  let χ_bo : Fin n → Bool := bo.2.1
  if h : (∑ u : Fin d → Bool, qMiss A_bo χ_bo r u = 1) ∧
         (∀ u : Fin d → Bool, ∃ k : ℕ, qMiss A_bo χ_bo r u =
           (k : ℝ) / (missSamplerDenom n d r : ℝ)) then
    Classical.choose (exists_fin_sampler (missSamplerDenom n d r) (qMiss A_bo χ_bo r) h.1 h.2)
  else
    fun _ _ => false

/-- Time coordinate decoding: maps global step `t : ℕ` into `(m, q, τ)` across epochs
`1..M_epochs n`. Returns `none` if `t ≥ phase2TotalLen n δ₀`. -/
noncomputable def decodeTimeAux (n : ℕ) (δ₀ : ℝ) :
    ℕ → ℕ → Option (Σ m : Fin (M_epochs n), Fin (QEpoch n δ₀ (m.1 + 1)) × Fin (macroBlockLen n δ₀ (m.1 + 1)))
  | 0, _ => none
  | m + 1, t =>
      if hm : m < M_epochs n then
        let em := m + 1
        let Qm := QEpoch n δ₀ em
        let Lm := macroBlockLen n δ₀ em
        let prevLen := ∑ j ∈ Finset.Icc 1 m, QEpoch n δ₀ j * macroBlockLen n δ₀ j
        if hlt : t < prevLen then
          decodeTimeAux n δ₀ m t
        else if hcur : t - prevLen < Qm * Lm then
          have hLm_pos : 0 < Lm := by
            by_contra h0
            have hLm0 : Lm = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
            rw [hLm0, mul_zero] at hcur; omega
          let qVal := (t - prevLen) / Lm
          let tauVal := (t - prevLen) % Lm
          have hq : qVal < Qm := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have htau : tauVal < Lm := Nat.mod_lt _ hLm_pos
          some ⟨⟨m, hm⟩, ⟨qVal, hq⟩, ⟨tauVal, htau⟩⟩
        else
          none
      else
        none

/-- Start time of epoch `m` (`0 ≤ m ≤ M_epochs n`), i.e., `∑_{j=1}^m Q_j L(j)`. -/
noncomputable def epochStartTime (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 m, QEpoch n δ₀ j * macroBlockLen n δ₀ j

/-- Start time of macro-block `q` in 1-indexed epoch `em = m.1 + 1`. -/
noncomputable def macroStartTime (n : ℕ) (δ₀ : ℝ)
    (m : Fin (M_epochs n)) (q : ℕ) : ℕ :=
  epochStartTime n δ₀ m.1 + q * macroBlockLen n δ₀ (m.1 + 1)

/-- Runtime state of the Phase 2 algorithm at time `t`. -/
structure Phase2State (n : ℕ) where
  S : Finset (Fin n)
  U : Finset (Fin n)
  curU : List Bool
  wordRev : List Bool

/-- Fresh unrevealed Red states in `S \ U`. -/
def freshRedSet {n : ℕ} (χ : Fin n → Bool) (S U : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun v => χ v = false ∧ v ∉ U)

/-- Lexicographically first `r` elements of a finset `F` (when `r ≤ F.card`). -/
def firstKFinset {n : ℕ} (F : Finset (Fin n)) (r : ℕ) (hr : r ≤ F.card) : Fin r → Fin n :=
  let L := F.sort (· ≤ ·)
  have hlen : L.length = F.card := Finset.length_sort _
  fun i => L.get ⟨i.1, by omega⟩

/-- One step of the Phase 2 algorithm at global time `t`. -/
noncomputable def phase2Step {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (A : BinaryDFA n) (χ : Fin n → Bool) (aux : Phase2Aux n δ₀)
    (t : ℕ) (st : Phase2State n) : Phase2State n :=
  open Classical in
  match decodeTimeAux n δ₀ (M_epochs n) t with
  | none => st
  | some ⟨m, q, τ⟩ =>
      let em := m.1 + 1
      let dm := dEpoch n δ₀ em
      let rm := rEpoch n δ₀ em
      let mb := aux m q
      if hpad : τ.1 < L_macro n then
        let c := mb.1 ⟨τ.1, hpad⟩
        let U' := if c then st.U ∪ st.S.filter (fun v => χ v = false) else st.U
        { S := st.S.image (A c)
          U := U'
          curU := []
          wordRev := c :: st.wordRev }
      else
        let off := τ.1 - L_macro n
        let kVal := off / (1 + dm)
        let rVal := off % (1 + dm)
        if rVal = 0 then
          if hk : kVal < B_macro n then
            let stepA := mb.2 ⟨kVal, hk⟩
            let c := stepA.1
            let U' := if c then st.U ∪ st.S.filter (fun v => χ v = false) else st.U
            let F := freshRedSet χ st.S st.U
            let uWord : Fin dm → Bool :=
              if hgood : goodBlueEvent n (D_max n δ₀) A χ ∧
                  sEpoch n δ₀ em < (st.S.card : ℝ) ∧ rm ≤ F.card ∧ c = true then
                let F' := firstKFinset F rm hgood.2.2.1
                let Y' : Fin rm → Fin n := fun i => A true (F' i)
                if hhit : mergePairCount A χ dm Y' = 1 ∧
                    ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A χ u) ∨
                       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A χ u)) then
                  Classical.choose hhit.2
                else
                  sampleMiss (blueObs A χ) rm stepA.2.2
              else
                stepA.2.1
            { S := st.S.image (A c)
              U := U'
              curU := List.ofFn uWord
              wordRev := c :: st.wordRev }
          else st
        else
          let c := st.curU.headD false
          let U' := if c then st.U ∪ st.S.filter (fun v => χ v = false) else st.U
          { S := st.S.image (A c)
            U := U'
            curU := st.curU.tail
            wordRev := c :: st.wordRev }

/-- Execution of the Phase 2 algorithm for `t` steps starting from `(S₀ A, V_used(δ_a) ∩ R)`. -/
noncomputable def phase2Run {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) : ℕ → Phase2State n
  | 0 =>
      { S := S₀ ω.1
        U := (V_used (ω.1 false)).filter (fun v => ω.2.1 v = false)
        curU := []
        wordRev := [] }
  | t + 1 => phase2Step δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t)

/-! ## Section 3: Deferred-Decisions Reveal Schedule & Marginal Reduction -/

lemma blueObs_eq_iff {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ₁ χ₂ : Fin n → Bool} :
    blueObs A₁ χ₁ = blueObs A₂ χ₂ ↔
      A₁ false = A₂ false ∧ χ₁ = χ₂ ∧ ∀ v, χ₁ v = true → A₁ true v = A₂ true v := by
  unfold blueObs
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hχ, hb⟩
    refine ⟨ha, hχ, fun v hv => ?_⟩
    have hbv := congrFun hb v
    rw [hv, ← hχ, hv] at hbv
    simpa using hbv
  · rintro ⟨ha, hχ, hb⟩
    refine ⟨ha, hχ, funext fun v => ?_⟩
    rw [← hχ]
    by_cases hv : χ₁ v = true
    · simp [hv, hb v hv]
    · simp [hv]

lemma isBlueSafe_and_applyWord_congr_blueObs {n : ℕ} {A₁ A₂ : BinaryDFA n}
    {χ₁ χ₂ : Fin n → Bool} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂) :
    ∀ (w : List Bool) (x : Fin n),
      (isBlueSafe A₁ χ₁ w x ↔ isBlueSafe A₂ χ₂ w x) ∧
      (isBlueSafe A₁ χ₁ w x → applyWord A₁ w x = applyWord A₂ w x) := by
  obtain ⟨ha, hχ, hb⟩ := blueObs_eq_iff.mp hbo
  intro w
  induction w with
  | nil => intro x; simp [isBlueSafe, applyWord]
  | cons c ws ih =>
      intro x
      have hc_eq : (c = true → χ₁ x = true) → A₁ c x = A₂ c x := by
        intro hc
        cases c
        · exact congrFun ha x
        · exact hb x (hc rfl)
      constructor
      · simp only [isBlueSafe]
        constructor
        · rintro ⟨hc1, hrest⟩
          refine ⟨by rwa [← hχ], ?_⟩
          have hstep : A₁ c x = A₂ c x := hc_eq hc1
          rw [← hstep]
          exact (ih (A₁ c x)).1.mp hrest
        · rintro ⟨hc2, hrest⟩
          have hc1 : c = true → χ₁ x = true := by rwa [hχ]
          refine ⟨hc1, ?_⟩
          have hstep : A₁ c x = A₂ c x := hc_eq hc1
          rw [hstep]
          exact (ih (A₂ c x)).1.mpr hrest
      · rintro ⟨hc1, hrest⟩
        simp only [applyWord_cons]
        rw [hc_eq hc1]
        exact (ih (A₂ c x)).2 (by rw [← hc_eq hc1]; exact hrest)

lemma isSimpleBlueMerge_congr_blueObs {n : ℕ} {A₁ A₂ : BinaryDFA n}
    {χ₁ χ₂ : Fin n → Bool} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂)
    (x y : Fin n) (u : List Bool) :
    isSimpleBlueMerge A₁ χ₁ x y u ↔ isSimpleBlueMerge A₂ χ₂ x y u := by
  have htake : ∀ (w : List Bool) (z : Fin n) (i : ℕ),
      isBlueSafe A₁ χ₁ w z → isBlueSafe A₁ χ₁ (w.take i) z := by
    intro w
    induction w with
    | nil => intro z i _; simp [isBlueSafe]
    | cons c ws ih =>
        intro z i hs
        cases i with
        | zero => simp [isBlueSafe]
        | succ k =>
            simp only [List.take_succ_cons, isBlueSafe]
            exact ⟨hs.1, ih (A₁ c z) k hs.2⟩
  have hcongr := isBlueSafe_and_applyWord_congr_blueObs hbo
  unfold isSimpleBlueMerge
  constructor
  · rintro ⟨hxy, hbx, hby, heq, hx1, hy1, hxy1, hx2, hy2⟩
    have hbx2 := (hcongr u x).1.mp hbx
    have hby2 := (hcongr u y).1.mp hby
    have hax : applyWord A₁ u x = applyWord A₂ u x := (hcongr u x).2 hbx
    have hay : applyWord A₁ u y = applyWord A₂ u y := (hcongr u y).2 hby
    have htx : ∀ i, applyWord A₁ (u.take i) x = applyWord A₂ (u.take i) x :=
      fun i => (hcongr (u.take i) x).2 (htake u x i hbx)
    have hty : ∀ i, applyWord A₁ (u.take i) y = applyWord A₂ (u.take i) y :=
      fun i => (hcongr (u.take i) y).2 (htake u y i hby)
    refine ⟨hxy, hbx2, hby2, by rw [← hax, ← hay, heq], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj hij; rw [← htx i, ← htx j]; exact hx1 i j hi hj hij
    · intro i j hi hj hij; rw [← hty i, ← hty j]; exact hy1 i j hi hj hij
    · intro i j hi hj; rw [← htx i, ← hty j]; exact hxy1 i j hi hj
    · intro i hi; rw [← htx i, ← hax]; exact hx2 i hi
    · intro i hi; rw [← hty i, ← hax]; exact hy2 i hi
  · rintro ⟨hxy, hbx2, hby2, heq, hx1, hy1, hxy1, hx2, hy2⟩
    have hbx := (hcongr u x).1.mpr hbx2
    have hby := (hcongr u y).1.mpr hby2
    have hax : applyWord A₁ u x = applyWord A₂ u x := (hcongr u x).2 hbx
    have hay : applyWord A₁ u y = applyWord A₂ u y := (hcongr u y).2 hby
    have htx : ∀ i, applyWord A₁ (u.take i) x = applyWord A₂ (u.take i) x :=
      fun i => (hcongr (u.take i) x).2 (htake u x i hbx)
    have hty : ∀ i, applyWord A₁ (u.take i) y = applyWord A₂ (u.take i) y :=
      fun i => (hcongr (u.take i) y).2 (htake u y i hby)
    refine ⟨hxy, hbx, hby, by rw [hax, hay, heq], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi hj hij; rw [htx i, htx j]; exact hx1 i j hi hj hij
    · intro i j hi hj hij; rw [hty i, hty j]; exact hy1 i j hi hj hij
    · intro i j hi hj; rw [htx i, hty j]; exact hxy1 i j hi hj
    · intro i hi; rw [htx i, hax]; exact hx2 i hi
    · intro i hi; rw [hty i, hax]; exact hy2 i hi

lemma blueGraph_congr_blueObs {n : ℕ} {A₁ A₂ : BinaryDFA n}
    {χ₁ χ₂ : Fin n → Bool} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂) :
    (∀ u, blueMergePairsForWord A₁ χ₁ u = blueMergePairsForWord A₂ χ₂ u) ∧
    (∀ d, blueGraphEdges A₁ χ₁ d = blueGraphEdges A₂ χ₂ d) ∧
    (∀ d, prunedBlueEdges A₁ χ₁ d = prunedBlueEdges A₂ χ₂ d) ∧
    (∀ d (u : Fin d → Bool), minLexCell A₁ χ₁ u = minLexCell A₂ χ₂ u) ∧
    (∀ d r (Y : Fin r → Fin n), mergePairCount A₁ χ₁ d Y = mergePairCount A₂ χ₂ d Y) ∧
    (∀ D, goodBlueEvent n D A₁ χ₁ ↔ goodBlueEvent n D A₂ χ₂) := by
  have hsm := isSimpleBlueMerge_congr_blueObs hbo
  have hmp : ∀ u, blueMergePairsForWord A₁ χ₁ u = blueMergePairsForWord A₂ χ₂ u := by
    intro u
    classical
    ext p; simp [blueMergePairsForWord, hsm]
  have hge : ∀ d, blueGraphEdges A₁ χ₁ d = blueGraphEdges A₂ χ₂ d := by
    intro d
    classical
    ext p; simp [blueGraphEdges, hsm]
  have hdeg : ∀ d v, blueGraphDeg A₁ χ₁ d v = blueGraphDeg A₂ χ₂ d v := by
    intro d v
    classical
    simp [blueGraphDeg, hge]
  have hpe : ∀ d, prunedBlueEdges A₁ χ₁ d = prunedBlueEdges A₂ χ₂ d := by
    intro d
    classical
    ext p; simp [prunedBlueEdges, hge, hdeg]
  have hml : ∀ d (u : Fin d → Bool), minLexCell A₁ χ₁ u = minLexCell A₂ χ₂ u := by
    intro d u
    classical
    ext p; simp [minLexCell, hpe, hsm]
  have hmpc : ∀ d r (Y : Fin r → Fin n), mergePairCount A₁ χ₁ d Y = mergePairCount A₂ χ₂ d Y := by
    intro d r Y
    classical
    simp [mergePairCount, hpe]
  have hgb : ∀ D, goodBlueEvent n D A₁ χ₁ ↔ goodBlueEvent n D A₂ χ₂ := by
    intro D
    simp [goodBlueEvent, hge, blueGraphQ, hdeg, hmp]
  exact ⟨hmp, hge, hpe, hml, hmpc, hgb⟩

lemma phase2Step_spec {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (A : BinaryDFA n) (χ : Fin n → Bool) (aux : Phase2Aux n δ₀)
    (t : ℕ) (st : Phase2State n) :
    phase2Step δ₀ A χ aux t st = st ∨
    ∃ (c : Bool) (curU' : List Bool),
      phase2Step δ₀ A χ aux t st =
        { S := st.S.image (A c)
          U := if c then st.U ∪ st.S.filter (fun v => χ v = false) else st.U
          curU := curU'
          wordRev := c :: st.wordRev } := by
  unfold phase2Step
  split
  · left; rfl
  · rename_i m q τ _hdec
    dsimp only
    by_cases hpad : τ.1 < L_macro n
    · rw [dif_pos hpad]; right; exact ⟨_, _, rfl⟩
    · rw [dif_neg hpad]
      by_cases hr0 : (τ.1 - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0
      · rw [if_pos hr0]
        by_cases hk : (τ.1 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n
        · rw [dif_pos hk]; right; exact ⟨_, _, rfl⟩
        · rw [dif_neg hk]; left; rfl
      · rw [if_neg hr0]; right; exact ⟨_, _, rfl⟩

lemma phase2Step_S_eq_imageSet {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (A : BinaryDFA n) (χ : Fin n → Bool) (aux : Phase2Aux n δ₀)
    (t : ℕ) (st : Phase2State n) (S₀ : Finset (Fin n))
    (hS : st.S = imageSet A st.wordRev.reverse S₀) :
    (phase2Step δ₀ A χ aux t st).S =
      imageSet A (phase2Step δ₀ A χ aux t st).wordRev.reverse S₀ := by
  rcases phase2Step_spec δ₀ A χ aux t st with h | ⟨c, curU', h⟩
  · rw [h]; exact hS
  · rw [h, List.reverse_cons, imageSet_append, ← hS]
    ext y; simp [imageSet, applyWord]

lemma phase2Run_S_eq_imageSet {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) (t : ℕ) :
    (phase2Run δ₀ V_used S₀ ω t).S =
      imageSet ω.1 (phase2Run δ₀ V_used S₀ ω t).wordRev.reverse (S₀ ω.1) := by
  induction t with
  | zero =>
      ext y
      simp [phase2Run, imageSet, applyWord]
  | succ t ih =>
      exact phase2Step_S_eq_imageSet δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t) (S₀ ω.1) ih

lemma phase2Run_wordRev_length_le {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) (t : ℕ) :
    (phase2Run δ₀ V_used S₀ ω t).wordRev.length ≤ t := by
  induction t with
  | zero => simp [phase2Run]
  | succ t ih =>
      rcases phase2Step_spec δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t) with h | ⟨c, curU', h⟩
      · change (phase2Step δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t)).wordRev.length ≤ t + 1
        rw [h]; omega
      · change (phase2Step δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t)).wordRev.length ≤ t + 1
        rw [h]; simp; omega

lemma phase2Run_U_red {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) (t : ℕ) :
    ∀ u ∈ (phase2Run δ₀ V_used S₀ ω t).U, ω.2.1 u = false := by
  induction t with
  | zero =>
      intro u hu
      simp only [phase2Run, Finset.mem_filter] at hu
      exact hu.2
  | succ t ih =>
      intro u hu
      change u ∈ (phase2Step δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t)).U at hu
      rcases phase2Step_spec δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t) with h | ⟨c, curU', h⟩
      · rw [h] at hu; exact ih u hu
      · rw [h] at hu
        dsimp only at hu
        by_cases hc : c = true
        · rw [if_pos hc] at hu
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · exact ih u hu1
          · exact (Finset.mem_filter.mp hu2).2
        · rw [if_neg hc] at hu; exact ih u hu

lemma phase2Run_U_mono {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) (t : ℕ) :
    (phase2Run δ₀ V_used S₀ ω t).U ⊆ (phase2Run δ₀ V_used S₀ ω (t + 1)).U := by
  change (phase2Run δ₀ V_used S₀ ω t).U ⊆
    (phase2Step δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t)).U
  rcases phase2Step_spec δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t) with h | ⟨c, curU', h⟩
  · rw [h]
  · rw [h]; dsimp only
    by_cases hc : c = true
    · rw [if_pos hc]; exact Finset.subset_union_left
    · rw [if_neg hc]

lemma phase2Run_S_card_antitone {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (phase2Run δ₀ V_used S₀ ω t₂).S.card ≤ (phase2Run δ₀ V_used S₀ ω t₁).S.card := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      refine le_trans ?_ ih
      change (phase2Step δ₀ ω.1 ω.2.1 ω.2.2 m (phase2Run δ₀ V_used S₀ ω m)).S.card ≤
        (phase2Run δ₀ V_used S₀ ω m).S.card
      rcases phase2Step_spec δ₀ ω.1 ω.2.1 ω.2.2 m (phase2Run δ₀ V_used S₀ ω m) with h | ⟨c, curU', h⟩
      · rw [h]
      · rw [h]; exact Finset.card_image_le

/-- Observation type at time `t` for the Phase 2 deferred-decisions filtration. -/
def phase2ObsType (n : ℕ) : ℕ → Type
  | 0 =>
      ((Fin n → Fin n) × (Fin n → Bool) × (Fin n → Option (Fin n))) ×
      (Fin n → Option (Fin n)) ×
      Phase2State n
  | t + 1 =>
      phase2ObsType n t ×
      (Fin n → Option (Fin n)) ×
      Phase2State n

/-- Observation map `π_t` at time `t` for the Phase 2 deferred-decisions filtration. -/
noncomputable def phase2Obs {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n)) :
    ∀ t : ℕ, (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → phase2ObsType n t
  | 0, ω =>
      let st := phase2Run δ₀ V_used S₀ ω 0
      (blueObs ω.1 ω.2.1, fun v => if v ∈ st.U then some (ω.1 true v) else none, st)
  | t + 1, ω =>
      let st := phase2Run δ₀ V_used S₀ ω (t + 1)
      (phase2Obs δ₀ V_used S₀ t ω, fun v => if v ∈ st.U then some (ω.1 true v) else none, st)

/-- Extract the revealed `δ_b|_U` map from `phase2Obs`. -/
def phase2ObsMap {n : ℕ} : ∀ {t : ℕ}, phase2ObsType n t → (Fin n → Option (Fin n))
  | 0, x => x.2.1
  | _ + 1, x => x.2.1

lemma phase2ObsMap_eq {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (t : ℕ) (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    phase2ObsMap (phase2Obs δ₀ V_used S₀ t ω) =
      fun v => if v ∈ (phase2Run δ₀ V_used S₀ ω t).U then some (ω.1 true v) else none := by
  cases t <;> rfl

/-- Extract `Phase2State n` from `phase2Obs`. -/
def phase2ObsState {n : ℕ} : ∀ {t : ℕ}, phase2ObsType n t → Phase2State n
  | 0, x => x.2.2
  | _ + 1, x => x.2.2

lemma phase2ObsState_eq {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (t : ℕ) (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    phase2ObsState (phase2Obs δ₀ V_used S₀ t ω) = phase2Run δ₀ V_used S₀ ω t := by
  cases t <;> rfl

lemma phase2Obs_unrevealed_indep {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A') :
    ∀ (t : ℕ) (ω₁ ω₂ : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀),
      ω₁.1 false = ω₂.1 false → ω₁.2.1 = ω₂.2.1 → ω₁.2.2 = ω₂.2.2 →
      (∀ v, (ω₁.2.1 v = true ∨ v ∈ (phase2Run δ₀ V_used S₀ ω₁ t).U) →
        ω₁.1 true v = ω₂.1 true v) →
      phase2Obs δ₀ V_used S₀ t ω₁ = phase2Obs δ₀ V_used S₀ t ω₂ := by
  intro t
  induction t with
  | zero =>
      intro ω₁ ω₂ ha hχ haux hagree
      have hbo : blueObs ω₁.1 ω₁.2.1 = blueObs ω₂.1 ω₂.2.1 :=
        blueObs_eq_iff.mpr ⟨ha, hχ, fun v hv => hagree v (Or.inl hv)⟩
      have hU : (phase2Run δ₀ V_used S₀ ω₁ 0).U = (phase2Run δ₀ V_used S₀ ω₂ 0).U := by
        simp [phase2Run, ha, hχ]
      have hS0 : S₀ ω₁.1 = S₀ ω₂.1 := by
        apply hS₀_local ω₁.1 ω₂.1 ha
        intro v hv
        apply hagree v
        by_cases hcv : ω₁.2.1 v = true
        · exact Or.inl hcv
        · right
          simp only [phase2Run, Finset.mem_filter]
          exact ⟨hv, by cases h : ω₁.2.1 v <;> simp_all⟩
      have hst : phase2Run δ₀ V_used S₀ ω₁ 0 = phase2Run δ₀ V_used S₀ ω₂ 0 := by
        simp [phase2Run, hS0, ha, hχ]
      have hdb : (fun v => if v ∈ (phase2Run δ₀ V_used S₀ ω₁ 0).U then some (ω₁.1 true v) else none) =
          (fun v => if v ∈ (phase2Run δ₀ V_used S₀ ω₂ 0).U then some (ω₂.1 true v) else none) := by
        funext v
        rw [hU]
        split_ifs with hv
        · congr 1; exact hagree v (Or.inr (hU ▸ hv))
        · rfl
      simp only [phase2Obs]
      exact Prod.ext hbo (Prod.ext hdb hst)
  | succ t ih =>
      classical
      intro ω₁ ω₂ ha hχ haux hagree
      have hagree_prev : ∀ v, (ω₁.2.1 v = true ∨ v ∈ (phase2Run δ₀ V_used S₀ ω₁ t).U) →
          ω₁.1 true v = ω₂.1 true v := by
        intro v hv
        apply hagree v
        rcases hv with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (phase2Run_U_mono δ₀ V_used S₀ ω₁ t h2)
      have hobs_prev := ih ω₁ ω₂ ha hχ haux hagree_prev
      have hst_prev : phase2Run δ₀ V_used S₀ ω₁ t = phase2Run δ₀ V_used S₀ ω₂ t := by
        have := congrArg phase2ObsState hobs_prev
        simpa [phase2ObsState_eq] using this
      have hbo : blueObs ω₁.1 ω₁.2.1 = blueObs ω₂.1 ω₂.2.1 :=
        blueObs_eq_iff.mpr ⟨ha, hχ, fun v hv => hagree v (Or.inl hv)⟩
      have hbg := blueGraph_congr_blueObs hbo
      have himg : ∀ (c : Bool) (st : Phase2State n),
          (∀ v ∈ st.S, c = true → ω₁.2.1 v = true ∨ v ∈ (phase2Run δ₀ V_used S₀ ω₁ (t + 1)).U) →
          st.S.image (ω₁.1 c) = st.S.image (ω₂.1 c) := by
        intro c st hmem
        apply Finset.image_congr
        intro v hv
        cases c
        · exact congrFun ha v
        · exact hagree v (hmem v hv rfl)
      have hst_next : phase2Run δ₀ V_used S₀ ω₁ (t + 1) = phase2Run δ₀ V_used S₀ ω₂ (t + 1) := by
        change phase2Step δ₀ ω₁.1 ω₁.2.1 ω₁.2.2 t (phase2Run δ₀ V_used S₀ ω₁ t) =
          phase2Step δ₀ ω₂.1 ω₂.2.1 ω₂.2.2 t (phase2Run δ₀ V_used S₀ ω₂ t)
        rw [← hst_prev, ← hχ, ← haux]
        set st := phase2Run δ₀ V_used S₀ ω₁ t
        have hstep_img : ∀ c : Bool,
            (if c then st.U ∪ st.S.filter (fun v => ω₁.2.1 v = false) else st.U) =
              (phase2Run δ₀ V_used S₀ ω₁ (t + 1)).U →
            st.S.image (ω₁.1 c) = st.S.image (ω₂.1 c) := by
          intro c hUeq
          apply himg c st
          intro v hv hc
          by_cases hcv : ω₁.2.1 v = true
          · exact Or.inl hcv
          · right
            rw [← hUeq, if_pos hc]
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, by cases h : ω₁.2.1 v <;> simp_all⟩)
        unfold phase2Step
        split
        · rfl
        · rename_i m q τ hdec
          by_cases hpad : τ.1 < L_macro n
          · simp only [dif_pos hpad]
            have hUeq : (if (ω₁.2.2 m q).1 ⟨τ.1, hpad⟩ then
                  st.U ∪ st.S.filter (fun v => ω₁.2.1 v = false) else st.U) =
                (phase2Run δ₀ V_used S₀ ω₁ (t + 1)).U := by
              change _ = (phase2Step δ₀ ω₁.1 ω₁.2.1 ω₁.2.2 t st).U
              unfold phase2Step; rw [hdec]; simp [hpad]
            congr 1
            exact hstep_img _ hUeq
          · simp only [dif_neg hpad]
            by_cases hr0 : (τ.1 - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0
            · simp only [if_pos hr0]
              by_cases hk : (τ.1 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n
              · simp only [dif_pos hk]
                set stepA := (ω₁.2.2 m q).2 ⟨(τ.1 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩
                have hUeq : (if stepA.1 then
                      st.U ∪ st.S.filter (fun v => ω₁.2.1 v = false) else st.U) =
                    (phase2Run δ₀ V_used S₀ ω₁ (t + 1)).U := by
                  change _ = (phase2Step δ₀ ω₁.1 ω₁.2.1 ω₁.2.2 t st).U
                  unfold phase2Step; rw [hdec]; simp [hpad, hr0, hk, stepA]
                have hS_eq : st.S.image (ω₁.1 stepA.1) = st.S.image (ω₂.1 stepA.1) :=
                  hstep_img _ hUeq
                have hcur_eq :
                    (if hgood : goodBlueEvent n (D_max n δ₀) ω₁.1 ω₁.2.1 ∧
                        sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
                        rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet ω₁.2.1 st.S st.U).card ∧
                        stepA.1 = true then
                      let F' := firstKFinset (freshRedSet ω₁.2.1 st.S st.U)
                        (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1
                      let Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n := fun i => ω₁.1 true (F' i)
                      if hhit : mergePairCount ω₁.1 ω₁.2.1 (dEpoch n δ₀ (m.1 + 1)) Y' = 1 ∧
                          ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool,
                            ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
                              ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell ω₁.1 ω₁.2.1 u) ∨
                               (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell ω₁.1 ω₁.2.1 u)) then
                        Classical.choose hhit.2
                      else
                        sampleMiss (blueObs ω₁.1 ω₁.2.1) (rEpoch n δ₀ (m.1 + 1)) stepA.2.2
                    else
                      stepA.2.1) =
                    (if hgood : goodBlueEvent n (D_max n δ₀) ω₂.1 ω₁.2.1 ∧
                        sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
                        rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet ω₁.2.1 st.S st.U).card ∧
                        stepA.1 = true then
                      let F' := firstKFinset (freshRedSet ω₁.2.1 st.S st.U)
                        (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1
                      let Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n := fun i => ω₂.1 true (F' i)
                      if hhit : mergePairCount ω₂.1 ω₁.2.1 (dEpoch n δ₀ (m.1 + 1)) Y' = 1 ∧
                          ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool,
                            ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
                              ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell ω₂.1 ω₁.2.1 u) ∨
                               (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell ω₂.1 ω₁.2.1 u)) then
                        Classical.choose hhit.2
                      else
                        sampleMiss (blueObs ω₂.1 ω₁.2.1) (rEpoch n δ₀ (m.1 + 1)) stepA.2.2
                    else
                      stepA.2.1) := by
                  have hgb_iff : goodBlueEvent n (D_max n δ₀) ω₁.1 ω₁.2.1 ↔
                      goodBlueEvent n (D_max n δ₀) ω₂.1 ω₁.2.1 := by
                    simpa [hχ] using hbg.2.2.2.2.2 (D_max n δ₀)
                  by_cases hg : goodBlueEvent n (D_max n δ₀) ω₁.1 ω₁.2.1 ∧
                      sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
                      rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet ω₁.2.1 st.S st.U).card ∧
                      stepA.1 = true
                  · have hg2 : goodBlueEvent n (D_max n δ₀) ω₂.1 ω₁.2.1 ∧
                        sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
                        rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet ω₁.2.1 st.S st.U).card ∧
                        stepA.1 = true := ⟨hgb_iff.mp hg.1, hg.2⟩
                    rw [dif_pos hg, dif_pos hg2]
                    have hY_eq : (fun i => ω₁.1 true (firstKFinset (freshRedSet ω₁.2.1 st.S st.U)
                        (rEpoch n δ₀ (m.1 + 1)) hg.2.2.1 i)) =
                        (fun i => ω₂.1 true (firstKFinset (freshRedSet ω₁.2.1 st.S st.U)
                        (rEpoch n δ₀ (m.1 + 1)) hg2.2.2.1 i)) := by
                      funext i
                      apply hagree
                      right
                      rw [← hUeq, if_pos hg.2.2.2]
                      have hmemF : firstKFinset (freshRedSet ω₁.2.1 st.S st.U)
                          (rEpoch n δ₀ (m.1 + 1)) hg.2.2.1 i ∈ freshRedSet ω₁.2.1 st.S st.U := by
                        unfold firstKFinset
                        exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
                      simp only [freshRedSet, Finset.mem_filter] at hmemF
                      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmemF.1, hmemF.2.1⟩)
                    have hbo' : blueObs ω₁.1 ω₁.2.1 = blueObs ω₂.1 ω₁.2.1 := by simpa [hχ] using hbo
                    have hml' : ∀ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool,
                        minLexCell ω₁.1 ω₁.2.1 u = minLexCell ω₂.1 ω₁.2.1 u := by
                      intro u; simpa [hχ] using hbg.2.2.2.1 _ u
                    have hmpc' : ∀ Y : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n,
                        mergePairCount ω₁.1 ω₁.2.1 (dEpoch n δ₀ (m.1 + 1)) Y =
                        mergePairCount ω₂.1 ω₁.2.1 (dEpoch n δ₀ (m.1 + 1)) Y := by
                      intro Y; simpa [hχ] using hbg.2.2.2.2.1 _ _ Y
                    have hchoose_eq : ∀ {r' d' : ℕ} (A₁ A₂ : BinaryDFA n) (χ' : Fin n → Bool)
                        (Y₁ Y₂ : Fin r' → Fin n)
                        (hY : Y₁ = Y₂)
                        (hbo_eq : blueObs A₁ χ' = blueObs A₂ χ')
                        (hml_eq : ∀ u : Fin d' → Bool, minLexCell A₁ χ' u = minLexCell A₂ χ' u)
                        (hmpc_eq : mergePairCount A₁ χ' d' Y₁ = mergePairCount A₂ χ' d' Y₂)
                        (seed : Fin (missSamplerDenom n d' r')),
                        (if hhit : mergePairCount A₁ χ' d' Y₁ = 1 ∧
                            ∃ u : Fin d' → Bool, ∃ i j : Fin r', i < j ∧
                              ((Y₁ i < Y₁ j ∧ (Y₁ i, Y₁ j) ∈ minLexCell A₁ χ' u) ∨
                               (Y₁ j < Y₁ i ∧ (Y₁ j, Y₁ i) ∈ minLexCell A₁ χ' u)) then
                          Classical.choose hhit.2
                        else sampleMiss (blueObs A₁ χ') r' seed) =
                        (if hhit : mergePairCount A₂ χ' d' Y₂ = 1 ∧
                            ∃ u : Fin d' → Bool, ∃ i j : Fin r', i < j ∧
                              ((Y₂ i < Y₂ j ∧ (Y₂ i, Y₂ j) ∈ minLexCell A₂ χ' u) ∨
                               (Y₂ j < Y₂ i ∧ (Y₂ j, Y₂ i) ∈ minLexCell A₂ χ' u)) then
                          Classical.choose hhit.2
                        else sampleMiss (blueObs A₂ χ') r' seed) := by
                      intro r' d' A₁ A₂ χ' Y₁ Y₂ hY hbo_eq hml_eq hmpc_eq seed
                      subst hY
                      have hml_fun : minLexCell A₁ χ' = minLexCell A₂ χ' := funext hml_eq
                      simp only [hbo_eq, hmpc_eq, hml_fun]
                    exact hchoose_eq ω₁.1 ω₂.1 ω₁.2.1 _ _ hY_eq hbo' hml'
                      ((hmpc' _).trans (congrArg _ hY_eq)) stepA.2.2
                  · have hg2 : ¬ (goodBlueEvent n (D_max n δ₀) ω₂.1 ω₁.2.1 ∧
                        sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
                        rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet ω₁.2.1 st.S st.U).card ∧
                        stepA.1 = true) := fun h => hg ⟨hgb_iff.mpr h.1, h.2⟩
                    rw [dif_neg hg, dif_neg hg2]
                exact congrArg₂
                  (fun s cu =>
                    ({ S := s
                       U := if stepA.1 = true then st.U ∪ st.S.filter (fun v => ω₁.2.1 v = false) else st.U
                       curU := cu
                       wordRev := stepA.1 :: st.wordRev } : Phase2State n))
                  hS_eq (congrArg List.ofFn hcur_eq)
              · simp only [dif_neg hk]
            · simp only [if_neg hr0]
              have hUeq : (if st.curU.headD false then
                    st.U ∪ st.S.filter (fun v => ω₁.2.1 v = false) else st.U) =
                  (phase2Run δ₀ V_used S₀ ω₁ (t + 1)).U := by
                change _ = (phase2Step δ₀ ω₁.1 ω₁.2.1 ω₁.2.2 t st).U
                unfold phase2Step; rw [hdec]; simp [hpad, hr0]
              congr 1
              exact hstep_img _ hUeq
      have hdb : (fun v => if v ∈ (phase2Run δ₀ V_used S₀ ω₁ (t + 1)).U then some (ω₁.1 true v) else none) =
          (fun v => if v ∈ (phase2Run δ₀ V_used S₀ ω₂ (t + 1)).U then some (ω₂.1 true v) else none) := by
        funext v
        rw [hst_next]
        split_ifs with hv
        · congr 1; exact hagree v (Or.inr (hst_next ▸ hv))
        · rfl
      simp only [phase2Obs]
      exact Prod.ext hobs_prev (Prod.ext hdb hst_next)

/-- The Phase 2 deferred-decisions reveal schedule on `Ω = BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀`. -/
noncomputable def phase2Schedule {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A') :
    DeferredRevealSchedule n (phase2TotalLen n δ₀) (Phase2Aux n δ₀) where
  auxProb := phase2AuxProb n δ₀
  β t := phase2ObsType n t.1
  obs t ω := phase2Obs δ₀ V_used S₀ t.1 ω
  refining t ω₁ ω₂ h := congrArg Prod.fst h
  blue_meas ω₁ ω₂ h := congrArg Prod.fst h
  U_rev t ω := (phase2Run δ₀ V_used S₀ ω t.1).U
  U_rev_red t ω := phase2Run_U_red δ₀ V_used S₀ ω t.1
  U_rev_mono t ω := phase2Run_U_mono δ₀ V_used S₀ ω t.1
  U_rev_adapted t ω₁ ω₂ h := by
    have := congrArg (fun x => (phase2ObsState x).U) h
    simpa [phase2ObsState_eq] using this
  unrevealed_indep t ω₁ ω₂ ha hχ haux hagree :=
    phase2Obs_unrevealed_indep δ₀ V_used S₀ hS₀_local t.1 ω₁ ω₂ ha hχ haux hagree
  revealed_meas t ω₁ ω₂ h u hu := by
    have hm := congrFun (congrArg phase2ObsMap h) u
    have hU := congrArg (fun x => (phase2ObsState x).U) h
    simp only [phase2ObsMap_eq, phase2ObsState_eq] at hm hU
    rw [if_pos hu, ← hU, if_pos hu] at hm
    exact Option.some.inj hm

/-- Marginal projection of `S.jointProb` onto `BinaryDFA n` is `dfaProb n`. -/
lemma jointProb_dfa_eq {n L_tot : ℕ} [NeZero n] {Ω_aux : Type*} [Fintype Ω_aux]
    (S : DeferredRevealSchedule n L_tot Ω_aux) (E : BinaryDFA n → Prop) :
    S.jointProb.prob (fun ω => E ω.1) = (dfaProb n).prob E := by
  classical
  have h1 : S.jointProb.prob (fun ω => E ω.1) =
      ∑ A : BinaryDFA n, ∑ χ : Fin n → Bool, ∑ a : Ω_aux,
        (if E A then (dfaProb n).weight A *
          (FinProb.pi (fun _ : Fin n => FinProb.bernoulli thetaBlue thetaBlue_nonneg thetaBlue_le_one)).weight χ *
          S.auxProb.weight a else 0) := by
    simp only [FinProb.prob, DeferredRevealSchedule.jointProb, FinProb.mapEquiv, FinProb.prod,
      dfaColorProb, Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  rw [h1]
  trans (∑ A : BinaryDFA n, if E A then (dfaProb n).weight A else 0)
  · apply Finset.sum_congr rfl
    intro A _
    by_cases hEA : E A
    · simp only [if_pos hEA]
      simp_rw [← Finset.mul_sum, S.auxProb.sum_one, mul_one, ← Finset.mul_sum,
        (FinProb.pi (fun _ : Fin n => FinProb.bernoulli thetaBlue thetaBlue_nonneg thetaBlue_le_one)).sum_one,
        mul_one]
    · simp [hEA]
  · simp [FinProb.prob, Finset.sum_filter]

/-- Marginal projection of `S.jointProb` onto `BinaryDFA n × (Fin n → Bool)` is `dfaColorProb n (3/4)`. -/
lemma jointProb_dfaColor_eq {n L_tot : ℕ} [NeZero n] {Ω_aux : Type*} [Fintype Ω_aux]
    (S : DeferredRevealSchedule n L_tot Ω_aux) (E : BinaryDFA n × (Fin n → Bool) → Prop) :
    S.jointProb.prob (fun ω => E (ω.1, ω.2.1)) =
      (dfaColorProb n thetaBlue thetaBlue_nonneg thetaBlue_le_one).prob E := by
  classical
  set Pbase := dfaColorProb n thetaBlue thetaBlue_nonneg thetaBlue_le_one
  have h1 : S.jointProb.prob (fun ω => E (ω.1, ω.2.1)) =
      ∑ p : BinaryDFA n × (Fin n → Bool), ∑ a : Ω_aux,
        (if E p then Pbase.weight p * S.auxProb.weight a else 0) := by
    simp only [FinProb.prob, DeferredRevealSchedule.jointProb, FinProb.mapEquiv, FinProb.prod,
      Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  rw [h1]
  trans (∑ p : BinaryDFA n × (Fin n → Bool), if E p then Pbase.weight p else 0)
  · apply Finset.sum_congr rfl
    intro p _
    by_cases hEp : E p
    · simp only [if_pos hEp, ← Finset.mul_sum, S.auxProb.sum_one, mul_one]
    · simp [hEp]
  · simp [FinProb.prob, Finset.sum_filter]

/-! ## Section 4: Macro-Block Indexing, Counts & Good Events -/

lemma epochStartTime_zero (n : ℕ) (δ₀ : ℝ) : epochStartTime n δ₀ 0 = 0 := by
  simp [epochStartTime]

lemma epochStartTime_succ (n : ℕ) (δ₀ : ℝ) (m : ℕ) :
    epochStartTime n δ₀ (m + 1) =
      epochStartTime n δ₀ m + QEpoch n δ₀ (m + 1) * macroBlockLen n δ₀ (m + 1) := by
  unfold epochStartTime
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

lemma epochStartTime_M (n : ℕ) (δ₀ : ℝ) :
    epochStartTime n δ₀ (M_epochs n) = phase2TotalLen n δ₀ := rfl

lemma epochStartTime_mono (n : ℕ) (δ₀ : ℝ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    epochStartTime n δ₀ m₁ ≤ epochStartTime n δ₀ m₂ := by
  unfold epochStartTime
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro _ _ _; exact Nat.zero_le _

lemma macroStartTime_zero (n : ℕ) (δ₀ : ℝ) (m : Fin (M_epochs n)) :
    macroStartTime n δ₀ m 0 = epochStartTime n δ₀ m.1 := by
  simp [macroStartTime]

lemma macroStartTime_succ (n : ℕ) (δ₀ : ℝ) (m : Fin (M_epochs n)) (q : ℕ) :
    macroStartTime n δ₀ m (q + 1) = macroStartTime n δ₀ m q + macroBlockLen n δ₀ (m.1 + 1) := by
  unfold macroStartTime; ring

lemma macroStartTime_Q (n : ℕ) (δ₀ : ℝ) (m : Fin (M_epochs n)) :
    macroStartTime n δ₀ m (QEpoch n δ₀ (m.1 + 1)) = epochStartTime n δ₀ (m.1 + 1) := by
  rw [epochStartTime_succ]; rfl

lemma macroStartTime_le_total (n : ℕ) (δ₀ : ℝ) (m : Fin (M_epochs n))
    {q : ℕ} (hq : q ≤ QEpoch n δ₀ (m.1 + 1)) :
    macroStartTime n δ₀ m q ≤ phase2TotalLen n δ₀ := by
  calc macroStartTime n δ₀ m q
      ≤ macroStartTime n δ₀ m (QEpoch n δ₀ (m.1 + 1)) := by
        unfold macroStartTime; gcongr
    _ = epochStartTime n δ₀ (m.1 + 1) := macroStartTime_Q n δ₀ m
    _ ≤ epochStartTime n δ₀ (M_epochs n) := epochStartTime_mono n δ₀ m.isLt
    _ = phase2TotalLen n δ₀ := epochStartTime_M n δ₀

lemma phase2Obs_refining_le {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    {ω₁ ω₂ : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀}
    (hobs : phase2Obs δ₀ V_used S₀ t₂ ω₁ = phase2Obs δ₀ V_used S₀ t₂ ω₂) :
    phase2Obs δ₀ V_used S₀ t₁ ω₁ = phase2Obs δ₀ V_used S₀ t₁ ω₂ := by
  induction h with
  | refl => exact hobs
  | @step k _ ih => exact ih (congrArg Prod.fst hobs)

lemma phase2Run_U_subset_le {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (phase2Run δ₀ V_used S₀ ω t₁).U ⊆ (phase2Run δ₀ V_used S₀ ω t₂).U := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih => exact Finset.Subset.trans ih (phase2Run_U_mono δ₀ V_used S₀ ω k)

lemma phase2Run_U_sdiff_step_card_le {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) (t : ℕ) :
    ((phase2Run δ₀ V_used S₀ ω (t + 1)).U \ (phase2Run δ₀ V_used S₀ ω t).U).card ≤
      (phase2Run δ₀ V_used S₀ ω t).S.card := by
  change ((phase2Step δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t)).U \
    (phase2Run δ₀ V_used S₀ ω t).U).card ≤ (phase2Run δ₀ V_used S₀ ω t).S.card
  rcases phase2Step_spec δ₀ ω.1 ω.2.1 ω.2.2 t (phase2Run δ₀ V_used S₀ ω t) with h | ⟨c, curU', h⟩
  · rw [h, Finset.sdiff_self]; simp
  · rw [h]; dsimp only
    by_cases hc : c = true
    · rw [if_pos hc]
      calc (((phase2Run δ₀ V_used S₀ ω t).U ∪
              (phase2Run δ₀ V_used S₀ ω t).S.filter (fun v => ω.2.1 v = false)) \
              (phase2Run δ₀ V_used S₀ ω t).U).card
          ≤ ((phase2Run δ₀ V_used S₀ ω t).S.filter (fun v => ω.2.1 v = false)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_union] at hx
            rcases hx.1 with h1 | h2
            · exact absurd h1 hx.2
            · exact h2
        _ ≤ (phase2Run δ₀ V_used S₀ ω t).S.card := Finset.card_filter_le _ _
    · rw [if_neg hc, Finset.sdiff_self]; simp

/-- Number of newly revealed Red states `|ΔU_q|` during macro-block `(m, q)`. -/
noncomputable def macroRevealCard {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) : ℕ :=
  ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m (q.1 + 1))).U \
   (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).U).card

lemma macroRevealCard_le {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    macroRevealCard δ₀ V_used S₀ m q ω ≤
      macroBlockLen n δ₀ (m.1 + 1) *
        (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).S.card := by
  have hgen : ∀ (t₀ k : ℕ),
      ((phase2Run δ₀ V_used S₀ ω (t₀ + k)).U \ (phase2Run δ₀ V_used S₀ ω t₀).U).card ≤
        k * (phase2Run δ₀ V_used S₀ ω t₀).S.card := by
    intro t₀ k
    induction k with
    | zero => simp
    | succ k ih =>
        have hsub : (phase2Run δ₀ V_used S₀ ω (t₀ + k + 1)).U \ (phase2Run δ₀ V_used S₀ ω t₀).U ⊆
            ((phase2Run δ₀ V_used S₀ ω (t₀ + k + 1)).U \ (phase2Run δ₀ V_used S₀ ω (t₀ + k)).U) ∪
            ((phase2Run δ₀ V_used S₀ ω (t₀ + k)).U \ (phase2Run δ₀ V_used S₀ ω t₀).U) := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hxk : x ∈ (phase2Run δ₀ V_used S₀ ω (t₀ + k)).U
          · exact Or.inr ⟨hxk, hx.2⟩
          · exact Or.inl ⟨hx.1, hxk⟩
        have hstep := phase2Run_U_sdiff_step_card_le δ₀ V_used S₀ ω (t₀ + k)
        have hS := phase2Run_S_card_antitone δ₀ V_used S₀ ω (Nat.le_add_right t₀ k)
        calc ((phase2Run δ₀ V_used S₀ ω (t₀ + (k + 1))).U \ (phase2Run δ₀ V_used S₀ ω t₀).U).card
            ≤ (((phase2Run δ₀ V_used S₀ ω (t₀ + k + 1)).U \ (phase2Run δ₀ V_used S₀ ω (t₀ + k)).U) ∪
               ((phase2Run δ₀ V_used S₀ ω (t₀ + k)).U \ (phase2Run δ₀ V_used S₀ ω t₀).U)).card :=
              Finset.card_le_card hsub
          _ ≤ ((phase2Run δ₀ V_used S₀ ω (t₀ + k + 1)).U \ (phase2Run δ₀ V_used S₀ ω (t₀ + k)).U).card +
              ((phase2Run δ₀ V_used S₀ ω (t₀ + k)).U \ (phase2Run δ₀ V_used S₀ ω t₀).U).card :=
              Finset.card_union_le _ _
          _ ≤ (phase2Run δ₀ V_used S₀ ω t₀).S.card + k * (phase2Run δ₀ V_used S₀ ω t₀).S.card := by
              omega
          _ = (k + 1) * (phase2Run δ₀ V_used S₀ ω t₀).S.card := by ring
  simpa [macroRevealCard, macroStartTime_succ] using
    hgen (macroStartTime n δ₀ m q.1) (macroBlockLen n δ₀ (m.1 + 1))

lemma U_card_macro_succ {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m (q.1 + 1))).U.card =
      (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).U.card +
        macroRevealCard δ₀ V_used S₀ m q ω := by
  have hsub : (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).U ⊆
      (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m (q.1 + 1))).U :=
    phase2Run_U_subset_le δ₀ V_used S₀ ω (by rw [macroStartTime_succ]; omega)
  have h := Finset.card_sdiff_add_card_eq_card hsub
  unfold macroRevealCard
  omega

/-- Start time of step `k : Fin (B_macro n)` inside macro-block `(m, q)`. -/
noncomputable def stepStartTime (n : ℕ) (δ₀ : ℝ)
    (m : Fin (M_epochs n)) (q : ℕ) (k : ℕ) : ℕ :=
  macroStartTime n δ₀ m q + L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1))

/-- Start time of epoch-local step `j : ℕ` (`j < Q_m * B_macro n`) in epoch `m`. -/
noncomputable def epochStepStartTime (n : ℕ) (δ₀ : ℝ)
    (m : Fin (M_epochs n)) (j : ℕ) : ℕ :=
  if j < QEpoch n δ₀ (m.1 + 1) * B_macro n then
    stepStartTime n δ₀ m (j / B_macro n) (j % B_macro n)
  else
    epochStartTime n δ₀ (m.1 + 1)

lemma epochStepStartTime_mono (n : ℕ) (δ₀ : ℝ) (m : Fin (M_epochs n))
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    epochStepStartTime n δ₀ m j₁ ≤ epochStepStartTime n δ₀ m j₂ := by
  have hB_pos : 0 < B_macro n ∨ B_macro n = 0 := by omega
  rcases hB_pos with hB | hB0
  · have hlt_bound : ∀ j, j < QEpoch n δ₀ (m.1 + 1) * B_macro n →
        stepStartTime n δ₀ m (j / B_macro n) (j % B_macro n) + (1 + dEpoch n δ₀ (m.1 + 1)) ≤
          epochStartTime n δ₀ (m.1 + 1) := by
      intro j hj
      have hq : j / B_macro n < QEpoch n δ₀ (m.1 + 1) := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hk : j % B_macro n < B_macro n := Nat.mod_lt j hB
      calc stepStartTime n δ₀ m (j / B_macro n) (j % B_macro n) + (1 + dEpoch n δ₀ (m.1 + 1))
          = macroStartTime n δ₀ m (j / B_macro n) + L_macro n +
              (j % B_macro n + 1) * (1 + dEpoch n δ₀ (m.1 + 1)) := by
            unfold stepStartTime; ring
        _ ≤ macroStartTime n δ₀ m (j / B_macro n) + L_macro n +
              B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) := by
            gcongr; omega
        _ = macroStartTime n δ₀ m (j / B_macro n + 1) := by
            rw [macroStartTime_succ]; unfold macroBlockLen; omega
        _ ≤ macroStartTime n δ₀ m (QEpoch n δ₀ (m.1 + 1)) := by
            unfold macroStartTime; gcongr; omega
        _ = epochStartTime n δ₀ (m.1 + 1) := macroStartTime_Q n δ₀ m
    by_cases h2 : j₂ < QEpoch n δ₀ (m.1 + 1) * B_macro n
    · have h1 : j₁ < QEpoch n δ₀ (m.1 + 1) * B_macro n := lt_of_le_of_lt h h2
      simp only [epochStepStartTime, if_pos h1, if_pos h2]
      have hq_le : j₁ / B_macro n ≤ j₂ / B_macro n := Nat.div_le_div_right h
      rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
      · have hr_le : j₁ % B_macro n ≤ j₂ % B_macro n := by
          have h1e := Nat.div_add_mod j₁ (B_macro n)
          have h2e := Nat.div_add_mod j₂ (B_macro n)
          rw [hq_eq] at h1e
          omega
        unfold stepStartTime; rw [hq_eq]; gcongr
      · have hk1 : j₁ % B_macro n < B_macro n := Nat.mod_lt j₁ hB
        calc stepStartTime n δ₀ m (j₁ / B_macro n) (j₁ % B_macro n)
            ≤ macroStartTime n δ₀ m (j₁ / B_macro n) + L_macro n +
                B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) := by
              unfold stepStartTime; gcongr
          _ = macroStartTime n δ₀ m (j₁ / B_macro n + 1) := by
              rw [macroStartTime_succ]; unfold macroBlockLen; omega
          _ ≤ macroStartTime n δ₀ m (j₂ / B_macro n) := by
              unfold macroStartTime; gcongr; omega
          _ ≤ stepStartTime n δ₀ m (j₂ / B_macro n) (j₂ % B_macro n) := by
              unfold stepStartTime; omega
    · simp only [epochStepStartTime, if_neg h2]
      by_cases h1 : j₁ < QEpoch n δ₀ (m.1 + 1) * B_macro n
      · rw [if_pos h1]; have := hlt_bound j₁ h1; omega
      · rw [if_neg h1]
  · simp [epochStepStartTime, hB0]

/-- Step `k` in macro-block `(m, q)` is starved (`|S| > s_m ∧ |F| < r_m`). -/
def isStarvedStep {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (m : Fin (M_epochs n)) (q : ℕ) (k : ℕ)
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) : Prop :=
  let st := phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m q k)
  sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
  (freshRedSet ω.2.1 st.S st.U).card < rEpoch n δ₀ (m.1 + 1)

/-- Step `k` in macro-block `(m, q)` is a good step (`G_blue ∧ |S| > s_m ∧ |F| ≥ r_m`). -/
def isGoodStep {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (m : Fin (M_epochs n)) (q : ℕ) (k : ℕ)
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) : Prop :=
  let st := phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m q k)
  goodBlueEvent n (D_max n δ₀) ω.1 ω.2.1 ∧
  sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
  rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet ω.2.1 st.S st.U).card

/-- Step `k` in macro-block `(m, q)` merges at least one pair (reduces `|S|` by `≥ 1`). -/
def isMergeStep {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (m : Fin (M_epochs n)) (q : ℕ) (k : ℕ)
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) : Prop :=
  isGoodStep δ₀ V_used S₀ m q k ω ∧
  (phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m q k + (1 + dEpoch n δ₀ (m.1 + 1)))).S.card + 1 ≤
    (phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m q k)).S.card

/-- Number of starved steps `Y_q ∈ [0, B_macro]` in macro-block `(m, q)`. -/
noncomputable def macroStarvedCount {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun k : Fin (B_macro n) => isStarvedStep δ₀ V_used S₀ m q.1 k.1 ω)).card

lemma macroStarvedCount_le {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    macroStarvedCount δ₀ V_used S₀ m q ω ≤ B_macro n := by
  classical
  calc macroStarvedCount δ₀ V_used S₀ m q ω
      ≤ (Finset.univ : Finset (Fin (B_macro n))).card := Finset.card_filter_le _ _
    _ = B_macro n := by simp

/-- `F_{t_macro}`-measurable pad-escape event `E_pad(q)` (Proposition 6.4). -/
def eventEpad (n : ℕ) (U_old : Finset (Fin n)) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  ∃ Z : Finset (Fin n), Z.card ≤ K_Z n ∧
    ∀ x : Fin n, x ∉ Z →
      rowSum (matPow (matQUKilled A χ U_old Z) (tEarly n)) x ≤ 58 / 10000

/-- States surviving a word `w` inside `B ∪ U_old`. -/
def survivesInBU {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (U_old : Finset (Fin n)) :
    List Bool → Fin n → Prop
  | [], _ => True
  | c :: ws, x => (c = true → χ x = true ∨ x ∈ U_old) ∧ survivesInBU A χ U_old ws (A c x)

/-- `F_{t_macro}`-measurable preimage cap `E_pre(q)` inside `B ∪ U_old`. -/
def eventEpre (n L : ℕ) (U_old : Finset (Fin n)) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  open Classical in
  ∀ v : Fin n, ∀ u : List Bool, 1 ≤ u.length → u.length ≤ L →
    (Finset.univ.filter (fun x => survivesInBU A χ U_old u x ∧ applyWord A u x = v)).card ≤ K_pre n

/-- `F_{t_macro}`-measurable two-word collision cap `E_coll(q)` inside `B ∪ U_old`. -/
def eventEcoll (n L : ℕ) (U_old : Finset (Fin n)) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  open Classical in
  ∀ w₁ w₂ : List Bool, w₁ ≠ w₂ → w₁.length ≤ L → w₂.length ≤ L →
    (Finset.univ.filter (fun y =>
      survivesInBU A χ U_old w₁ y ∧ survivesInBU A χ U_old w₂ y ∧
      applyWord A w₁ y = applyWord A w₂ y)).card ≤ 2 * L_max n * K_pre n * c_cyc n

/-- Macro-block good event `E_q ∈ F_{t_macro}` (Proposition 6.4). -/
noncomputable def macroGoodEvent {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) : Prop :=
  let t0 := macroStartTime n δ₀ m q.1
  let ht0 : t0 < phase2TotalLen n δ₀ + 1 := Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))
  let st := phase2Run δ₀ V_used S₀ ω t0
  let Lm := macroBlockLen n δ₀ (m.1 + 1)
  goodBlueEvent n (D_max n δ₀) ω.1 ω.2.1 ∧
  eventGres (phase2Schedule δ₀ V_used S₀ hS₀_local) epsRev ⟨t0, ht0⟩ ω ∧
  eventEnu n ω.1 ω.2.1 ∧
  eventEZ2 n ω.1 ω.2.1 ∧
  eventEpad n st.U ω.1 ω.2.1 ∧
  eventEpre n Lm st.U ω.1 ω.2.1 ∧
  eventEcoll n Lm st.U ω.1 ω.2.1 ∧
  eventEDR n ω.1 ω.2.1 ∧
  (st.S.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) ∧
  (st.U.card : ℝ) ≤ epsRev * (n : ℝ)

/-- Global high-probability good event across the entire Phase 2 run. -/
noncomputable def globalGoodEvent {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) : Prop :=
  goodPreimageEvent n (L_max n) (K_pre n) ω.1 ∧
  goodPreimageEvent n (D_pair n) (K_pair n) ω.1 ∧
  goodCycleEvent n (L_max n) ω.1 ∧
  goodBlueEvent n (D_max n δ₀) ω.1 ω.2.1 ∧
  eventEnu n ω.1 ω.2.1 ∧
  eventEZ2 n ω.1 ω.2.1 ∧
  eventGmix n ω.1 ω.2.1 ∧
  (∀ t : Fin (phase2TotalLen n δ₀ + 1),
    eventGres (phase2Schedule δ₀ V_used S₀ hS₀_local) epsRev t ω) ∧
  eventEDR n ω.1 ω.2.1

lemma macroGoodEvent_of_global {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀)
    (hglob : globalGoodEvent δ₀ V_used S₀ hS₀_local ω)
    (hS : ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).S.card : ℝ) ≤
      2 * sEpoch n δ₀ (m.1 + 1))
    (hU : ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).U.card : ℝ) ≤
      epsRev * (n : ℝ)) :
    macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω := by
  classical
  rcases hglob with ⟨hpreL, _, hcyc, hblue, hEnu, hEZ2, hmix, hres, hEDR⟩
  have hLm_le : macroBlockLen n δ₀ (m.1 + 1) ≤ L_max n :=
    le_trans (macroBlockLen_le_L_max_sub_one hadm m.isLt) (Nat.sub_le _ _)
  refine ⟨hblue, hres _, hEnu, hEZ2, ?_, ?_, ?_, hEDR, hS, hU⟩
  · -- `eventEpad` from `eventGmix`
    refine ⟨excisionB0 ω.1, hmix.1, hmix.2.2.2 _ (phase2Run_U_red δ₀ V_used S₀ ω _) ?_⟩
    exact le_trans hU (mul_le_mul_of_nonneg_right epsRev_le_ten_neg5 (Nat.cast_nonneg _))
  · -- `eventEpre` from `goodPreimageEvent`
    intro v u hu1 hu2
    calc (Finset.univ.filter (fun x =>
            survivesInBU ω.1 ω.2.1 (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).U u x ∧
            applyWord ω.1 u x = v)).card
        ≤ (preimageSet ω.1 u v).card := by
          apply Finset.card_le_card
          intro x hx; simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.2
      _ ≤ K_pre n := hpreL v u hu1 (le_trans hu2 hLm_le)
  · -- `eventEcoll` from `goodCycleEvent` and `goodPreimageEvent`
    intro w₁ w₂ hne hw1 hw2
    calc (Finset.univ.filter (fun y =>
            survivesInBU ω.1 ω.2.1 (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).U w₁ y ∧
            survivesInBU ω.1 ω.2.1 (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).U w₂ y ∧
            applyWord ω.1 w₁ y = applyWord ω.1 w₂ y)).card
        ≤ (collSet ω.1 w₁ w₂).card := by
          apply Finset.card_le_card
          intro y hy; simp only [collSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact hy.2.2
      _ ≤ 2 * L_max n * K_pre n * c_cyc n := by
          apply hcyc.2 w₁ w₂ hne (le_trans hw1 hLm_le) (le_trans hw2 hLm_le) (K_pre n)
          intro w hw t ht v
          have hwL : w.length ≤ L_max n := by
            rcases hw with rfl | rfl
            · exact le_trans hw1 hLm_le
            · exact le_trans hw2 hLm_le
          by_cases ht0 : t = 0
          · -- `w.take 0 = []` has preimage `{v}` of card `1 ≤ K_pre n`
            have hcard1 : (preimageSet ω.1 (w.take t) v).card = 1 := by
              rw [ht0, List.take_zero]
              have hfilt : preimageSet ω.1 [] v = {v} := by
                ext x
                simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton]
                rfl
              rw [hfilt]; simp
            have hK1 : 1 ≤ K_pre n := by
              unfold K_pre
              apply Nat.ceil_pos.mpr
              have hlogn : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hadm.1
              have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
              positivity
            omega
          · apply hpreL v (w.take t)
            · rw [List.length_take]; omega
            · rw [List.length_take]; omega

/-! ## Section 5: Proposition 6.4(1)–(2) & Lemma 6.1 Conditional Bounds -/

/-! ### Section 5.1: Positive Weights, Time Decoding, and Fiber Factorization -/

lemma bernoulli_weight_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < (FinProb.bernoulli p (le_of_lt hp0) (le_of_lt hp1)).weight b := by
  cases b <;> simp [FinProb.bernoulli] <;> linarith

lemma wordDist_weight_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (L : ℕ) (w : Fin L → Bool) :
    0 < (FinProb.wordDist α (le_of_lt h0) (le_of_lt h1) L).weight w := by
  unfold FinProb.wordDist FinProb.pi
  dsimp only
  apply Finset.prod_pos
  intro i _
  exact bernoulli_weight_pos h0 h1 (w i)

lemma phase2AuxProb_weight_pos (n : ℕ) (δ₀ : ℝ) (aux : Phase2Aux n δ₀) :
    0 < (phase2AuxProb n δ₀).weight aux := by
  have hα0 : (0 : ℝ) < alphaTilt := by norm_num [alphaTilt]
  have hα1 : alphaTilt < (1 : ℝ) := by norm_num [alphaTilt]
  unfold phase2AuxProb FinProb.pi
  dsimp only
  apply Finset.prod_pos; intro m _
  apply Finset.prod_pos; intro q _
  unfold macroBlockAuxProb FinProb.prod
  dsimp only
  refine mul_pos (wordDist_weight_pos hα0 hα1 _ _) ?_
  unfold FinProb.pi
  dsimp only
  apply Finset.prod_pos; intro k _
  unfold stepAuxProb FinProb.prod
  dsimp only
  refine mul_pos (bernoulli_weight_pos hα0 hα1 _) (mul_pos (wordDist_weight_pos hα0 hα1 _ _) ?_)
  unfold FinProb.uniform
  simp only [inv_pos, Nat.cast_pos, Fintype.card_fin]
  exact missSamplerDenom_pos _ _ _

lemma phase2JointProb_weight_pos {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    0 < (phase2Schedule δ₀ V_used S₀ hS₀_local).jointProb.weight ω := by
  have hθ0 : (0 : ℝ) < thetaBlue := by norm_num [thetaBlue]
  have hθ1 : thetaBlue < (1 : ℝ) := by norm_num [thetaBlue]
  simp only [DeferredRevealSchedule.jointProb, FinProb.mapEquiv, FinProb.prod, dfaColorProb,
    dfaProb, FinProb.uniform, phase2Schedule]
  refine mul_pos (mul_pos ?_ ?_) (phase2AuxProb_weight_pos n δ₀ ω.2.2)
  · simp only [inv_pos, Nat.cast_pos]; exact Fintype.card_pos
  · unfold FinProb.pi
    dsimp only
    apply Finset.prod_pos; intro v _
    exact bernoulli_weight_pos hθ0 hθ1 (ω.2.1 v)

lemma phase2_fiber_weight_pos {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (t : Fin (phase2TotalLen n δ₀ + 1))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    let S := phase2Schedule δ₀ V_used S₀ hS₀_local
    0 < open Classical in
      ∑ ω' ∈ Finset.univ.filter (fun ω' => S.obs t ω' = S.obs t ω), S.jointProb.weight ω' := by
  classical
  set S := phase2Schedule δ₀ V_used S₀ hS₀_local
  have hpos : 0 < S.jointProb.weight ω := phase2JointProb_weight_pos δ₀ V_used S₀ hS₀_local ω
  have hmem : ω ∈ Finset.univ.filter (fun ω' => S.obs t ω' = S.obs t ω) := by simp
  have hle : S.jointProb.weight ω ≤
      ∑ ω' ∈ Finset.univ.filter (fun ω' => S.obs t ω' = S.obs t ω), S.jointProb.weight ω' :=
    Finset.single_le_sum (fun ω' _ => S.jointProb.nonneg ω') hmem
  exact lt_of_lt_of_le hpos hle

lemma decodeTimeAux_eq_aux (n : ℕ) (δ₀ : ℝ) :
    ∀ (k : ℕ), k ≤ M_epochs n →
      ∀ (m : Fin (M_epochs n)), m.1 < k →
        ∀ (q : Fin (QEpoch n δ₀ (m.1 + 1))) (τ : Fin (macroBlockLen n δ₀ (m.1 + 1))),
          decodeTimeAux n δ₀ k (macroStartTime n δ₀ m q.1 + τ.1) = some ⟨m, q, τ⟩
  | 0, _, m, hm => fun _ _ => absurd hm (Nat.not_lt_zero _)
  | k + 1, hk, m, hm => by
      have hk' : k < M_epochs n := Nat.lt_of_succ_le hk
      by_cases hmk : m.1 < k
      · intro q τ
        unfold decodeTimeAux
        simp only [hk', ↓reduceDIte]
        have hlt : macroStartTime n δ₀ m q.1 + τ.1 < ∑ j ∈ Finset.Icc 1 k, QEpoch n δ₀ j * macroBlockLen n δ₀ j := by
          have h1 : macroStartTime n δ₀ m q.1 + τ.1 < macroStartTime n δ₀ m (q.1 + 1) := by
            rw [macroStartTime_succ]; exact Nat.add_lt_add_left τ.isLt _
          have h2 : macroStartTime n δ₀ m (q.1 + 1) ≤ epochStartTime n δ₀ (m.1 + 1) := by
            rw [← macroStartTime_Q n δ₀ m]
            unfold macroStartTime
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt)) _
          have h3 : epochStartTime n δ₀ (m.1 + 1) ≤ epochStartTime n δ₀ k :=
            epochStartTime_mono n δ₀ (Nat.succ_le_of_lt hmk)
          exact lt_of_lt_of_le h1 (le_trans h2 h3)
        simp only [hlt, ↓reduceDIte]
        exact decodeTimeAux_eq_aux n δ₀ k (Nat.le_of_succ_le hk) m hmk q τ
      · have hm_eq : m.1 = k := by omega
        have hm_fin : m = ⟨k, hk'⟩ := Fin.ext hm_eq
        subst hm_fin
        intro q τ
        unfold decodeTimeAux
        simp only [hk', ↓reduceDIte]
        let prevLen := ∑ j ∈ Finset.Icc 1 k, QEpoch n δ₀ j * macroBlockLen n δ₀ j
        let Lm := macroBlockLen n δ₀ (k + 1)
        let Qm := QEpoch n δ₀ (k + 1)
        have hnotlt : ¬ (macroStartTime n δ₀ ⟨k, hk'⟩ q.1 + τ.1 < prevLen) := by
          unfold macroStartTime epochStartTime; dsimp only [prevLen]; omega
        have hsub : macroStartTime n δ₀ ⟨k, hk'⟩ q.1 + τ.1 - prevLen = q.1 * Lm + τ.1 := by
          unfold macroStartTime epochStartTime; dsimp only [prevLen, Lm]
          rw [add_assoc]; exact Nat.add_sub_cancel_left _ _
        have hLm_pos : 0 < Lm := Nat.lt_of_le_of_lt (Nat.zero_le _) τ.isLt
        have hcur : macroStartTime n δ₀ ⟨k, hk'⟩ q.1 + τ.1 - prevLen < Qm * Lm := by
          rw [hsub]
          have h1 : (q.1 + 1) * Lm ≤ Qm * Lm := Nat.mul_le_mul_right Lm (Nat.succ_le_of_lt q.isLt)
          have h2 : q.1 * Lm + τ.1 < (q.1 + 1) * Lm := by
            rw [add_mul, one_mul]; exact Nat.add_lt_add_left τ.isLt _
          exact lt_of_lt_of_le h2 h1
        have hdiv : (q.1 * Lm + τ.1) / Lm = q.1 := by
          rw [mul_comm q.1 Lm, Nat.mul_add_div hLm_pos, Nat.div_eq_of_lt τ.isLt, add_zero]
        have hmod : (q.1 * Lm + τ.1) % Lm = τ.1 := by
          rw [mul_comm q.1 Lm, Nat.mul_add_mod, Nat.mod_eq_of_lt τ.isLt]
        dsimp only [prevLen, Lm, Qm] at hnotlt hcur hsub hdiv hmod
        simp only [hnotlt, ↓reduceDIte, hcur]
        congr 1
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact Prod.ext (Fin.ext (by dsimp only; rw [hsub, hdiv])) (Fin.ext (by dsimp only; rw [hsub, hmod]))

lemma decodeTimeAux_eq (n : ℕ) (δ₀ : ℝ)
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (τ : Fin (macroBlockLen n δ₀ (m.1 + 1))) :
    decodeTimeAux n δ₀ (M_epochs n) (macroStartTime n δ₀ m q.1 + τ.1) = some ⟨m, q, τ⟩ :=
  decodeTimeAux_eq_aux n δ₀ (M_epochs n) le_rfl m m.isLt q τ

lemma decodeTimeAux_some_eq (n : ℕ) (δ₀ : ℝ) :
    ∀ (k t : ℕ) (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
      (τ : Fin (macroBlockLen n δ₀ (m.1 + 1))),
      decodeTimeAux n δ₀ k t = some ⟨m, q, τ⟩ →
      t = macroStartTime n δ₀ m q.1 + τ.1
  | 0, _, _, _, _, h => by simp [decodeTimeAux] at h
  | k + 1, t, m, q, τ, h => by
      unfold decodeTimeAux at h
      by_cases hk : k < M_epochs n
      · rw [dif_pos hk] at h
        dsimp only at h
        by_cases hlt : t < ∑ j ∈ Finset.Icc 1 k, QEpoch n δ₀ j * macroBlockLen n δ₀ j
        · rw [dif_pos hlt] at h
          exact decodeTimeAux_some_eq n δ₀ k t m q τ h
        · rw [dif_neg hlt] at h
          by_cases hcur : t - ∑ j ∈ Finset.Icc 1 k, QEpoch n δ₀ j * macroBlockLen n δ₀ j <
              QEpoch n δ₀ (k + 1) * macroBlockLen n δ₀ (k + 1)
          · rw [dif_pos hcur] at h
            injection h with hsig
            have hm_eq : (⟨k, hk⟩ : Fin (M_epochs n)) = m := congrArg Sigma.fst hsig
            cases hm_eq
            have hpair := eq_of_heq (Sigma.ext_iff.mp hsig).2
            have hq_eq : (t - epochStartTime n δ₀ k) / macroBlockLen n δ₀ (k + 1) = q.1 :=
              congrArg (fun p => p.1.1) hpair
            have hτ_eq : (t - epochStartTime n δ₀ k) % macroBlockLen n δ₀ (k + 1) = τ.1 :=
              congrArg (fun p => p.2.1) hpair
            have hdm := Nat.div_add_mod (t - epochStartTime n δ₀ k) (macroBlockLen n δ₀ (k + 1))
            rw [hq_eq, hτ_eq] at hdm
            have hmul : macroBlockLen n δ₀ (k + 1) * q.1 = q.1 * macroBlockLen n δ₀ (k + 1) :=
              Nat.mul_comm _ _
            have hge : epochStartTime n δ₀ k ≤ t := Nat.le_of_not_lt hlt
            unfold macroStartTime
            dsimp only
            omega
          · rw [dif_neg hcur] at h; cases h
      · rw [dif_neg hk] at h; cases h

lemma phase2Obs_congr_aux_before {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (t : ℕ) (ω₁ ω₂ : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀)
    (hA : ω₁.1 = ω₂.1) (hχ : ω₁.2.1 = ω₂.2.1)
    (hstep : ∀ s < t, phase2Step δ₀ ω₁.1 ω₁.2.1 ω₁.2.2 s = phase2Step δ₀ ω₁.1 ω₁.2.1 ω₂.2.2 s) :
    phase2Obs δ₀ V_used S₀ t ω₁ = phase2Obs δ₀ V_used S₀ t ω₂ := by
  induction t with
  | zero =>
      have hrun : phase2Run δ₀ V_used S₀ ω₁ 0 = phase2Run δ₀ V_used S₀ ω₂ 0 := by
        simp [phase2Run, hA, hχ]
      simp only [phase2Obs]
      refine Prod.ext (by simp [blueObs, hA, hχ]) (Prod.ext ?_ hrun)
      funext v; rw [hrun, hA]
  | succ t ih =>
      have hprev := ih (fun s hs => hstep s (Nat.lt_succ_of_lt hs))
      have hrun_prev : phase2Run δ₀ V_used S₀ ω₁ t = phase2Run δ₀ V_used S₀ ω₂ t := by
        have := congrArg phase2ObsState hprev
        simpa [phase2ObsState_eq] using this
      have hrun_next : phase2Run δ₀ V_used S₀ ω₁ (t + 1) = phase2Run δ₀ V_used S₀ ω₂ (t + 1) := by
        change phase2Step δ₀ ω₁.1 ω₁.2.1 ω₁.2.2 t (phase2Run δ₀ V_used S₀ ω₁ t) =
          phase2Step δ₀ ω₂.1 ω₂.2.1 ω₂.2.2 t (phase2Run δ₀ V_used S₀ ω₂ t)
        rw [← hA, ← hχ, ← hrun_prev]
        exact congrFun (hstep t (Nat.lt_succ_self t)) _
      simp only [phase2Obs]
      refine Prod.ext hprev (Prod.ext ?_ hrun_next)
      funext v; rw [hrun_next, hA]

lemma finprob_pi_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (P : ∀ i, FinProb (α i)) (i₀ : ι) :
    ∃ (e : (∀ i, α i) ≃ (∀ j : {j : ι // j ≠ i₀}, α j.1) × α i₀),
      (∀ f, (e f).2 = f i₀) ∧
      (∀ bg x, (e.symm (bg, x)) i₀ = x) ∧
      (∀ bg x j (hj : j ≠ i₀), (e.symm (bg, x)) j = bg ⟨j, hj⟩) ∧
      (∀ f, (FinProb.pi P).weight f =
        (FinProb.pi (fun j : {j : ι // j ≠ i₀} => P j.1)).weight (e f).1 * (P i₀).weight (e f).2) := by
  let e : (∀ i, α i) ≃ (∀ j : {j : ι // j ≠ i₀}, α j.1) × α i₀ :=
    { toFun := fun f => (fun j => f j.1, f i₀)
      invFun := fun p i => if h : i = i₀ then h ▸ p.2 else p.1 ⟨i, h⟩
      left_inv := fun f => by
        funext i
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun p =>
        Prod.ext (funext fun j => by simp [j.2]) (by simp) }
  refine ⟨e, fun _ => rfl, fun _ _ => by simp [e], fun _ _ j hj => by simp [e, hj], fun f => ?_⟩
  simp only [FinProb.pi, e, Equiv.coe_fn_mk]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (P i).weight (f i)) (Finset.mem_univ i₀),
    mul_comm]
  congr 1
  symm
  refine Finset.prod_bij (fun (j : {j : ι // j ≠ i₀}) _ => j.1) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact Subtype.ext h
  · intro i hi; exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

lemma finprob_pi_split_ex.{u, v} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {α : ι → Type v} [∀ i, Fintype (α i)] (P : ∀ i, FinProb (α i)) (i₀ : ι) :
    ∃ (Ω_bg : Type (max u v)) (_ : Fintype Ω_bg) (P_bg : FinProb Ω_bg) (e : (∀ i, α i) ≃ Ω_bg × α i₀),
      (∀ f, (e f).2 = f i₀) ∧
      (∀ bg x, (e.symm (bg, x)) i₀ = x) ∧
      (∀ bg x₁ x₂ j, j ≠ i₀ → (e.symm (bg, x₁)) j = (e.symm (bg, x₂)) j) ∧
      (∀ f, (FinProb.pi P).weight f = P_bg.weight (e f).1 * (P i₀).weight (e f).2) := by
  obtain ⟨e, he2, he_at, he_ne, he_w⟩ := finprob_pi_split P i₀
  exact ⟨∀ j : {j : ι // j ≠ i₀}, α j.1, inferInstance,
    FinProb.pi (fun j : {j : ι // j ≠ i₀} => P j.1), e,
    he2, he_at, fun bg x₁ x₂ j hj => by rw [he_ne bg x₁ j hj, he_ne bg x₂ j hj], he_w⟩

lemma dfaProb_split_inj {n r : ℕ} [NeZero n] (F' : Fin r → Fin n)
    (hF'_inj : Function.Injective F') :
    ∃ (Ω_bg : Type) (_ : Fintype Ω_bg) (P_bg : FinProb Ω_bg)
      (e : BinaryDFA n ≃ Ω_bg × (Fin r → Fin n)),
      (∀ A i, (e A).2 i = A true (F' i)) ∧
      (∀ bg Y i, e.symm (bg, Y) true (F' i) = Y i) ∧
      (∀ bg Y₁ Y₂, e.symm (bg, Y₁) false = e.symm (bg, Y₂) false) ∧
      (∀ bg Y₁ Y₂ v, (∀ i, F' i ≠ v) → e.symm (bg, Y₁) true v = e.symm (bg, Y₂) true v) ∧
      (∀ A, (dfaProb n).weight A =
        P_bg.weight (e A).1 * (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).weight (e A).2) := by
  classical
  let V_F : Finset (Fin n) := Finset.univ.image F'
  let DFARest := (Fin n → Fin n) × ({v : Fin n // v ∉ V_F} → Fin n)
  let eDFA : BinaryDFA n ≃ DFARest × (Fin r → Fin n) :=
    { toFun := fun A => ((A false, fun v => A true v.1), fun i => A true (F' i))
      invFun := fun p c v =>
        if c = false then p.1.1 v
        else if h : ∃ i : Fin r, F' i = v then p.2 (Classical.choose h)
        else p.1.2 ⟨v, fun hv => by
          rw [Finset.mem_image] at hv
          rcases hv with ⟨i, _, hi⟩
          exact h ⟨i, hi⟩⟩
      left_inv := fun A => by
        funext c v; cases c
        · simp
        · simp only [Bool.true_eq_false, ↓reduceIte]
          split_ifs with h
          · rw [Classical.choose_spec h]
          · rfl
      right_inv := fun p => by
        refine Prod.ext (Prod.ext (funext fun v => by simp) ?_) ?_
        · funext v
          have hne : ¬ ∃ i : Fin r, F' i = v.1 := by
            rintro ⟨i, hi⟩; exact v.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          simp [hne]
        · funext i
          have hex : ∃ j : Fin r, F' j = F' i := ⟨i, rfl⟩
          simp only [Bool.true_eq_false, ↓reduceIte, hex, ↓reduceDIte]
          exact congrArg p.2 (hF'_inj (Classical.choose_spec hex)) }
  refine ⟨DFARest, inferInstance, FinProb.uniform (Ω := DFARest), eDFA,
    fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro bg Y i
    have hex : ∃ j : Fin r, F' j = F' i := ⟨i, rfl⟩
    simp only [eDFA, Equiv.coe_fn_symm_mk, Bool.true_eq_false, ↓reduceIte, hex, ↓reduceDIte]
    exact congrArg Y (hF'_inj (Classical.choose_spec hex))
  · intro bg Y₁ Y₂; funext v; simp [eDFA]
  · intro bg Y₁ Y₂ v hv
    have hno : ¬ ∃ i : Fin r, F' i = v := fun ⟨i, hi⟩ => hv i hi
    simp [eDFA, hno]
  · intro A
    have hcard : Fintype.card (BinaryDFA n) = Fintype.card DFARest * n ^ r := by
      rw [Fintype.card_congr eDFA, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp only [dfaProb, FinProb.uniform, FinProb.pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow, ← mul_inv, hcard, Nat.cast_mul, Nat.cast_pow]

lemma phase2Aux_split_macroBlock (n : ℕ) (δ₀ : ℝ)
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1))) :
    ∃ (Ω_bg : Type) (_ : Fintype Ω_bg) (P_bg : FinProb Ω_bg)
      (e : Phase2Aux n δ₀ ≃ Ω_bg × MacroBlockAux n δ₀ (m.1 + 1)),
      (∀ aux, (e aux).2 = aux m q) ∧
      (∀ bg mb, e.symm (bg, mb) m q = mb) ∧
      (∀ bg mb₁ mb₂ m' q', m' ≠ m → e.symm (bg, mb₁) m' q' = e.symm (bg, mb₂) m' q') ∧
      (∀ bg mb₁ mb₂ q', q' ≠ q → e.symm (bg, mb₁) m q' = e.symm (bg, mb₂) m q') ∧
      (∀ aux, (phase2AuxProb n δ₀).weight aux =
        P_bg.weight (e aux).1 * (macroBlockAuxProb n δ₀ (m.1 + 1)).weight (e aux).2) := by
  obtain ⟨ΩM, instM, PM, eM, heM2, heM_at, heM_ne, heM_w⟩ := finprob_pi_split_ex
    (fun m' : Fin (M_epochs n) =>
      FinProb.pi (fun _ : Fin (QEpoch n δ₀ (m'.1 + 1)) => macroBlockAuxProb n δ₀ (m'.1 + 1))) m
  obtain ⟨ΩQ, instQ, PQ, eQ, heQ2, heQ_at, heQ_ne, heQ_w⟩ := finprob_pi_split_ex
    (fun _ : Fin (QEpoch n δ₀ (m.1 + 1)) => macroBlockAuxProb n δ₀ (m.1 + 1)) q
  let e : Phase2Aux n δ₀ ≃ (ΩM × ΩQ) × MacroBlockAux n δ₀ (m.1 + 1) :=
    { toFun := fun aux => (((eM aux).1, (eQ (eM aux).2).1), (eQ (eM aux).2).2)
      invFun := fun p => eM.symm (p.1.1, eQ.symm (p.1.2, p.2))
      left_inv := fun aux => by simp
      right_inv := fun p => by simp }
  refine ⟨ΩM × ΩQ, inferInstance, PM.prod PQ, e, ?_, ?_, ?_, ?_, ?_⟩
  · intro aux; simp [e, heQ2, heM2]
  · intro bg mb; simp [e, heM_at, heQ_at]
  · intro bg mb₁ mb₂ m' q' hm'; simp only [e, Equiv.coe_fn_symm_mk]
    exact congrFun (heM_ne bg.1 _ _ m' hm') q'
  · intro bg mb₁ mb₂ q' hq'; simp only [e, Equiv.coe_fn_symm_mk, heM_at]
    exact heQ_ne bg.2 mb₁ mb₂ q' hq'
  · intro aux
    change (FinProb.pi _).weight aux = _
    rw [heM_w aux, heQ_w (eM aux).2]
    dsimp only [FinProb.prod, e, Equiv.coe_fn_mk]
    ring

lemma phase2Aux_split_stepCoin (n : ℕ) (δ₀ : ℝ)
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1))) (k : Fin (B_macro n)) :
    ∃ (Ω_bg : Type) (_ : Fintype Ω_bg) (P_bg : FinProb Ω_bg)
      (e : Phase2Aux n δ₀ ≃ Ω_bg × Bool),
      (∀ aux, (e aux).2 = ((aux m q).2 k).1) ∧
      (∀ bg c, ((e.symm (bg, c) m q).2 k).1 = c) ∧
      (∀ bg c₁ c₂ m' q', m' ≠ m → e.symm (bg, c₁) m' q' = e.symm (bg, c₂) m' q') ∧
      (∀ bg c₁ c₂ q', q' ≠ q → e.symm (bg, c₁) m q' = e.symm (bg, c₂) m q') ∧
      (∀ bg c₁ c₂, (e.symm (bg, c₁) m q).1 = (e.symm (bg, c₂) m q).1) ∧
      (∀ bg c₁ c₂ k', k' ≠ k → (e.symm (bg, c₁) m q).2 k' = (e.symm (bg, c₂) m q).2 k') ∧
      (∀ aux, (phase2AuxProb n δ₀).weight aux =
        P_bg.weight (e aux).1 *
        (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight (e aux).2) := by
  let dm := dEpoch n δ₀ (m.1 + 1)
  let rm := rEpoch n δ₀ (m.1 + 1)
  obtain ⟨ΩMQ, instMQ, PMQ, eMQ, heMQ2, heMQ_at, heMQ_neM, heMQ_neQ, heMQ_w⟩ :=
    phase2Aux_split_macroBlock n δ₀ m q
  obtain ⟨ΩK, instK, PK, eK, heK2, heK_at, heK_ne, heK_w⟩ := finprob_pi_split_ex
    (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ (m.1 + 1)) k
  let P_rest :=
    PMQ.prod ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).prod
      (PK.prod ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
        (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))))))
  let e : Phase2Aux n δ₀ ≃
      (ΩMQ × (Fin (L_macro n) → Bool) × ΩK ×
        ((Fin dm → Bool) × Fin (missSamplerDenom n dm rm))) × Bool :=
    { toFun := fun aux =>
        let pMQ := eMQ aux
        let pK := eK pMQ.2.2
        ((pMQ.1, pMQ.2.1, pK.1, pK.2.2), pK.2.1)
      invFun := fun p =>
        eMQ.symm (p.1.1, (p.1.2.1, eK.symm (p.1.2.2.1, (p.2, p.1.2.2.2))))
      left_inv := fun aux => by
        dsimp only
        have h1 : eK.symm ((eK (eMQ aux).2.2).1, ((eK (eMQ aux).2.2).2.1, (eK (eMQ aux).2.2).2.2)) =
            (eMQ aux).2.2 := by simpa using eK.symm_apply_apply (eMQ aux).2.2
        rw [h1]
        exact eMQ.symm_apply_apply aux
      right_inv := fun p => by
        dsimp only
        rw [eMQ.apply_symm_apply, eK.apply_symm_apply] }
  refine ⟨_, inferInstance, P_rest, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro aux
    dsimp only [e, Equiv.coe_fn_mk]
    rw [heK2, heMQ2]
  · intro bg c
    dsimp only [e, Equiv.coe_fn_symm_mk]
    rw [heMQ_at]
    dsimp only
    rw [heK_at]
  · intro bg c₁ c₂ m' q' hm'
    dsimp only [e, Equiv.coe_fn_symm_mk]
    exact heMQ_neM bg.1 _ _ m' q' hm'
  · intro bg c₁ c₂ q' hq'
    dsimp only [e, Equiv.coe_fn_symm_mk]
    exact heMQ_neQ bg.1 _ _ q' hq'
  · intro bg c₁ c₂
    dsimp only [e, Equiv.coe_fn_symm_mk]
    rw [heMQ_at, heMQ_at]
  · intro bg c₁ c₂ k' hk'
    dsimp only [e, Equiv.coe_fn_symm_mk]
    rw [heMQ_at, heMQ_at]
    exact heK_ne bg.2.2.1 (c₁, bg.2.2.2) (c₂, bg.2.2.2) k' hk'
  · intro aux
    rw [heMQ_w aux]
    unfold macroBlockAuxProb FinProb.prod
    dsimp only [e, Equiv.coe_fn_mk, P_rest]
    rw [heK_w (eMQ aux).2.2]
    dsimp only [stepAuxProb, FinProb.prod]
    ring

lemma condExpect_le_of_fiber_split
    {Ω Ω_bg Ω_fresh β : Type*} [Fintype Ω] [Fintype Ω_bg] [Fintype Ω_fresh]
    (P : FinProb Ω) (P_bg : FinProb Ω_bg) (P_fresh : FinProb Ω_fresh)
    (e : Ω ≃ Ω_bg × Ω_fresh)
    (hweight : ∀ ω, P.weight ω = P_bg.weight (e ω).1 * P_fresh.weight (e ω).2)
    (π : Ω → β) (ω₀ : Ω)
    (hpos : 0 < P.weight ω₀)
    (hindep : ∀ bg z₁ z₂, π (e.symm (bg, z₁)) = π ω₀ → π (e.symm (bg, z₂)) = π ω₀)
    (f : Ω → ℝ) (C : ℝ)
    (hbound : ∀ bg, (∃ z, π (e.symm (bg, z)) = π ω₀) →
      P_fresh.expect (fun z => f (e.symm (bg, z))) ≤ C) :
    P.condExpect π f ω₀ ≤ C := by
  classical
  let B : Finset Ω_bg := Finset.univ.filter (fun bg => ∃ z : Ω_fresh, π (e.symm (bg, z)) = π ω₀)
  have hmem_iff : ∀ ω : Ω, π ω = π ω₀ ↔ (e ω).1 ∈ B := by
    intro ω
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨(e ω).2, ?_⟩
      simpa using h
    · rintro ⟨z, hz⟩
      have := hindep (e ω).1 z (e ω).2 hz
      simpa using this
  have hsum_eq : ∀ g : Ω → ℝ,
      ∑ ω ∈ Finset.univ.filter (fun ω' => π ω' = π ω₀), g ω =
        ∑ bg ∈ B, ∑ z : Ω_fresh, g (e.symm (bg, z)) := by
    intro g
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun ω _ => e ω) ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact Finset.mem_product.mpr ⟨(hmem_iff ω).mp hω, Finset.mem_univ _⟩
    · intro ω₁ _ ω₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmem_iff, e.apply_symm_apply]
      exact (Finset.mem_product.mp hp).1
    · intro ω _; simp
  have hdenom_eq :
      ∑ ω ∈ Finset.univ.filter (fun ω' => π ω' = π ω₀), P.weight ω =
        ∑ bg ∈ B, P_bg.weight bg := by
    rw [hsum_eq]
    apply Finset.sum_congr rfl; intro bg _
    have h1 : ∑ z : Ω_fresh, P.weight (e.symm (bg, z)) =
        ∑ z : Ω_fresh, P_bg.weight bg * P_fresh.weight z := by
      apply Finset.sum_congr rfl; intro z _
      rw [hweight, e.apply_symm_apply]
    rw [h1, ← Finset.mul_sum, P_fresh.sum_one, mul_one]
  have hdenom_pos : 0 < ∑ ω ∈ Finset.univ.filter (fun ω' => π ω' = π ω₀), P.weight ω := by
    have hmem : ω₀ ∈ Finset.univ.filter (fun ω' => π ω' = π ω₀) := by simp
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun ω' _ => P.nonneg ω') hmem)
  have hnum_le :
      ∑ ω ∈ Finset.univ.filter (fun ω' => π ω' = π ω₀), P.weight ω * f ω ≤
        (∑ bg ∈ B, P_bg.weight bg) * C := by
    rw [hsum_eq, Finset.sum_mul]
    apply Finset.sum_le_sum; intro bg hbg
    have h1 : ∑ z : Ω_fresh, P.weight (e.symm (bg, z)) * f (e.symm (bg, z)) =
        P_bg.weight bg * P_fresh.expect (fun z => f (e.symm (bg, z))) := by
      unfold FinProb.expect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _
      rw [hweight, e.apply_symm_apply, mul_assoc]
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (hbound bg (Finset.mem_filter.mp hbg).2) (P_bg.nonneg bg)
  unfold FinProb.condExpect
  rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 (ne_of_gt hdenom_pos))]
  rw [div_le_iff₀ hdenom_pos, mul_comm, hdenom_eq]
  exact hnum_le

lemma firstKFinset_injective {n : ℕ} (F : Finset (Fin n)) (r : ℕ) (hr : r ≤ F.card) :
    Function.Injective (firstKFinset F r hr) := by
  intro i j hij
  unfold firstKFinset at hij
  have hnodup : (F.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hfin := (List.Nodup.get_inj_iff hnodup).mp hij
  have hval : i.1 = j.1 := by simpa using congrArg Fin.val hfin
  exact Fin.ext hval

lemma firstKFinset_mem {n : ℕ} (F : Finset (Fin n)) (r : ℕ) (hr : r ≤ F.card) (i : Fin r) :
    firstKFinset F r hr i ∈ F := by
  unfold firstKFinset
  exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)

lemma list_drop_headD {α : Type*} (d : α) :
    ∀ (u : List α) (r : ℕ) (hr : r < u.length), (u.drop r).headD d = u[r]
  | [], _, hr => by simp at hr
  | _ :: _, 0, _ => rfl
  | _ :: us, r + 1, hr => list_drop_headD d us r (by simpa using hr)

lemma phase2Run_curU_steps {n : ℕ} [NeZero n] (δ₀ : ℝ)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀)
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1))) (k : Fin (B_macro n))
    (u : List Bool) (hlen : u.length = dEpoch n δ₀ (m.1 + 1))
    (hcur : (phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m q.1 k.1 + 1)).curU = u) :
    ∀ r ≤ dEpoch n δ₀ (m.1 + 1),
      (phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m q.1 k.1 + 1 + r)).S =
        imageSet ω.1 (u.take r)
          (phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m q.1 k.1 + 1)).S ∧
      (phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m q.1 k.1 + 1 + r)).curU = u.drop r := by
  set dm := dEpoch n δ₀ (m.1 + 1)
  set t0 := stepStartTime n δ₀ m q.1 k.1
  intro r hr
  induction r with
  | zero =>
      refine ⟨?_, ?_⟩
      · ext x; simp [imageSet, applyWord]
      · simpa using hcur
  | succ r ih =>
      obtain ⟨ihS, ihCur⟩ := ih (Nat.le_of_succ_le hr)
      have hτ_lt : L_macro n + k.1 * (1 + dm) + (r + 1) < macroBlockLen n δ₀ (m.1 + 1) := by
        have hmb : macroBlockLen n δ₀ (m.1 + 1) = L_macro n + B_macro n * (1 + dm) := rfl
        have h1 : (k.1 + 1) * (1 + dm) ≤ B_macro n * (1 + dm) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt k.isLt)
        have h2 : k.1 * (1 + dm) + (r + 1) < (k.1 + 1) * (1 + dm) := by
          rw [add_mul, one_mul]; omega
        omega
      have ht_eq : t0 + 1 + r = macroStartTime n δ₀ m q.1 + (L_macro n + k.1 * (1 + dm) + (r + 1)) := by
        have ht0 : t0 = macroStartTime n δ₀ m q.1 + L_macro n + k.1 * (1 + dm) := rfl
        omega
      have hdec : decodeTimeAux n δ₀ (M_epochs n) (t0 + 1 + r) =
          some ⟨m, q, ⟨L_macro n + k.1 * (1 + dm) + (r + 1), hτ_lt⟩⟩ := by
        rw [ht_eq]
        exact decodeTimeAux_eq n δ₀ m q ⟨L_macro n + k.1 * (1 + dm) + (r + 1), hτ_lt⟩
      have hnotpad : ¬ (L_macro n + k.1 * (1 + dm) + (r + 1) < L_macro n) := by omega
      have hoff : L_macro n + k.1 * (1 + dm) + (r + 1) - L_macro n = k.1 * (1 + dm) + (r + 1) := by omega
      have hmod_ne : (k.1 * (1 + dm) + (r + 1)) % (1 + dm) ≠ 0 := by
        rw [mul_comm k.1 (1 + dm), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hstep : phase2Run δ₀ V_used S₀ ω (t0 + 1 + (r + 1)) =
          let st := phase2Run δ₀ V_used S₀ ω (t0 + 1 + r)
          let c := st.curU.headD false
          { S := st.S.image (ω.1 c)
            U := if c then st.U ∪ st.S.filter (fun v => ω.2.1 v = false) else st.U
            curU := st.curU.tail
            wordRev := c :: st.wordRev } := by
        change phase2Step δ₀ ω.1 ω.2.1 ω.2.2 (t0 + 1 + r) (phase2Run δ₀ V_used S₀ ω (t0 + 1 + r)) = _
        unfold phase2Step
        rw [hdec]
        simp only [hnotpad, ↓reduceDIte]
        have hmod_ne' : (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)) + (r + 1) - L_macro n) %
            (1 + dEpoch n δ₀ (m.1 + 1)) ≠ 0 := by
          rw [hoff]; exact hmod_ne
        rw [ite_eq_right_iff.mpr (fun h => absurd h hmod_ne')]
      rw [hstep]
      dsimp only
      rw [ihS, ihCur]
      constructor
      · have hlt : r < u.length := by omega
        have hdrop : (u.drop r).headD false = u[r] := list_drop_headD false u r hlt
        have htake : u.take (r + 1) = u.take r ++ [u[r]] := List.take_succ_eq_append_getElem hlt
        rw [hdrop, htake, imageSet_append]
        ext y; simp [imageSet, applyWord]
      · rw [List.tail_drop]

/-! ### Section 5.2: Proposition 6.4 Setup, `sampleMiss` Law, and Local Macro-Block Reduction -/

lemma wordProbAlpha_eq_nat_div {d : ℕ} (u : Fin d → Bool) :
    ∃ a : ℕ, wordProbAlpha alphaTilt (List.ofFn u) = (a : ℝ) / ((25 : ℝ) ^ d) := by
  let w := List.ofFn u
  have hlen : w.count false + w.count true = d := by
    have h1 : ∀ l : List Bool, l.count false + l.count true = l.length := by
      intro l; induction l with
      | nil => simp
      | cons c ls ih => cases c <;> simp [List.count_cons] <;> omega
    simpa [w, List.length_ofFn] using h1 w
  refine ⟨16 ^ (w.count false) * 9 ^ (w.count true), ?_⟩
  unfold wordProbAlpha alphaTilt
  have h1 : (1 - (9 / 25 : ℝ)) = 16 / 25 := by norm_num
  rw [h1, div_pow, div_pow, div_mul_div_comm, ← pow_add, hlen]
  push_cast; rfl

lemma wordProbAlpha_eq_wordDist_weight {d : ℕ} (u : Fin d → Bool) :
    wordProbAlpha alphaTilt (List.ofFn u) =
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).weight u := by
  have hgen : ∀ (m : ℕ) (v : Fin m → Bool),
      wordProbAlpha alphaTilt (List.ofFn v) =
        ∏ i : Fin m, (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight (v i) := by
    intro m
    induction m with
    | zero => intro v; simp [wordProbAlpha]
    | succ m ih =>
        intro v
        rw [List.ofFn_succ, Fin.prod_univ_succ, ← ih (fun i => v i.succ)]
        unfold wordProbAlpha
        cases hv0 : v 0
        · simp [FinProb.bernoulli, List.count_cons, pow_succ]; ring
        · simp [FinProb.bernoulli, List.count_cons, pow_succ]; ring
  exact hgen d u

lemma wordProbAlpha_sum_one (d : ℕ) :
    ∑ u : Fin d → Bool, wordProbAlpha alphaTilt (List.ofFn u) = 1 := by
  simp_rw [wordProbAlpha_eq_wordDist_weight]
  exact (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).sum_one

lemma qMerge_eq_nat_div {n d r : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool)
    (u : Fin d → Bool) :
    ∃ c : ℕ, qMerge A χ r u = (c : ℝ) / ((n : ℝ) ^ r) := by
  classical
  let P := FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))
  let E : (Fin r → Fin n) → Prop := fun Y =>
    mergePairCount A χ d Y = 1 ∧
    ∃ i j : Fin r, i < j ∧
      ((Y i < Y j ∧ (Y i, Y j) ∈ minLexCell A χ u) ∨
       (Y j < Y i ∧ (Y j, Y i) ∈ minLexCell A χ u))
  refine ⟨(Finset.univ.filter E).card, ?_⟩
  unfold qMerge FinProb.prob
  have hw : ∀ Y : Fin r → Fin n, P.weight Y = ((n : ℝ) ^ r)⁻¹ := by
    intro Y
    simp [P, FinProb.pi, FinProb.uniform]
  rw [show (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).weight = P.weight from rfl]
  trans (∑ Y ∈ Finset.univ.filter E, P.weight Y)
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext Y; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hw]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

lemma qMiss_congr_blueObs {n d r : ℕ} [NeZero n] {A₁ A₂ : BinaryDFA n}
    {χ₁ χ₂ : Fin n → Bool} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂) :
    ∀ u : Fin d → Bool, qMiss A₁ χ₁ r u = qMiss A₂ χ₂ r u := by
  have hbg := blueGraph_congr_blueObs hbo
  have hqM : ∀ u : Fin d → Bool, qMerge A₁ χ₁ r u = qMerge A₂ χ₂ r u := by
    intro u
    unfold qMerge FinProb.prob
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hbg.2.2.2.2.1, hbg.2.2.2.1]
  have htot : totalMergeProb A₁ χ₁ d r = totalMergeProb A₂ χ₂ d r := by
    unfold totalMergeProb; simp_rw [hqM]
  intro u; unfold qMiss; rw [hqM, htot]

def blueObsCanonDFA {n : ℕ} [NeZero n]
    (bo : (Fin n → Fin n) × (Fin n → Bool) × (Fin n → Option (Fin n))) : BinaryDFA n :=
  fun c v => if c = false then bo.1 v else (bo.2.2 v).getD ⟨0, NeZero.pos n⟩

lemma qMiss_prob_sampleMiss {n D d r : ℕ} [NeZero n] {A : BinaryDFA n} {χ : Fin n → Bool}
    (hblue : goodBlueEvent n D A χ) (hd1 : 1 ≤ d) (hd2 : d ≤ D) (hr : 4000 ≤ r)
    (hbeta : C0Param * (n : ℝ) / (r : ℝ) ^ 2 ≤ betaStar ^ d ∧
             betaStar ^ d ≤ betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2))
    (u : Fin d → Bool) :
    (FinProb.uniform (Ω := Fin (missSamplerDenom n d r))).prob
      (fun s => sampleMiss (blueObs A χ) r s = u) = qMiss A χ r u := by
  classical
  have h61 := lemma6_1_merge_rate hblue hd1 hd2 hr hbeta
  set A_bo : BinaryDFA n := blueObsCanonDFA (blueObs A χ)
  have hbo_eq : blueObs A_bo (blueObs A χ).2.1 = blueObs A χ := by
    rw [blueObs_eq_iff]
    refine ⟨funext (fun _ => rfl), rfl, fun v hv => ?_⟩
    have hv' : χ v = true := hv
    simp [A_bo, blueObsCanonDFA, blueObs, hv']
  have hqMiss_eq : ∀ u' : Fin d → Bool, qMiss A_bo (blueObs A χ).2.1 r u' = qMiss A χ r u' :=
    qMiss_congr_blueObs hbo_eq
  have hM_lt : totalMergeProb A χ d r < 1 := lt_of_le_of_lt h61.2.1 M_ub_lt_one
  have h1mM_pos : 0 < 1 - totalMergeProb A χ d r := by linarith only [hM_lt]
  have hsum_one : ∑ u' : Fin d → Bool, qMiss A_bo (blueObs A χ).2.1 r u' = 1 := by
    simp_rw [hqMiss_eq]
    unfold qMiss
    rw [← Finset.sum_div, Finset.sum_sub_distrib, wordProbAlpha_sum_one]
    change (1 - totalMergeProb A χ d r) / (1 - totalMergeProb A χ d r) = 1
    exact div_self (ne_of_gt h1mM_pos)
  have hrat : ∀ u' : Fin d → Bool, ∃ k : ℕ,
      qMiss A_bo (blueObs A χ).2.1 r u' = (k : ℝ) / (missSamplerDenom n d r : ℝ) := by
    intro u'
    rw [hqMiss_eq]
    have hcu : ∀ v : Fin d → Bool, ∃ c : ℕ, qMerge A χ r v = (c : ℝ) / ((n : ℝ) ^ r) :=
      fun v => qMerge_eq_nat_div A χ v
    let cFn : (Fin d → Bool) → ℕ := fun v => Classical.choose (hcu v)
    have hcFn : ∀ v, qMerge A χ r v = (cFn v : ℝ) / ((n : ℝ) ^ r) :=
      fun v => Classical.choose_spec (hcu v)
    let C : ℕ := ∑ v : Fin d → Bool, cFn v
    have hC_eq : totalMergeProb A χ d r = (C : ℝ) / ((n : ℝ) ^ r) := by
      unfold totalMergeProb
      simp_rw [hcFn]
      rw [← Finset.sum_div, Nat.cast_sum]
    have hnr_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) r
    have hC_lt : C < n ^ r := by
      have h1 : (C : ℝ) < (n : ℝ) ^ r := by
        rw [hC_eq, div_lt_one hnr_pos] at hM_lt
        exact hM_lt
      exact_mod_cast h1
    let D_tot : ℕ := n ^ r - C
    have hD_pos : 0 < D_tot := Nat.sub_pos_of_lt hC_lt
    have hD_le : D_tot ≤ n ^ r := Nat.sub_le _ _
    have hD_dvd : D_tot ∣ (n ^ r).factorial := Nat.dvd_factorial hD_pos hD_le
    obtain ⟨qFac, hqFac⟩ := hD_dvd
    obtain ⟨a, ha⟩ := wordProbAlpha_eq_nat_div u'
    have h25_pos : (0 : ℝ) < (25 : ℝ) ^ d := pow_pos (by norm_num) d
    have hle_num : cFn u' * 25 ^ d ≤ a * n ^ r := by
      have h1 : qMerge A χ r u' ≤ wordProbAlpha alphaTilt (List.ofFn u') := by
        have hM1 : M_ub ≤ 1 := le_of_lt M_ub_lt_one
        have hp_nn : 0 ≤ wordProbAlpha alphaTilt (List.ofFn u') := by
          unfold wordProbAlpha alphaTilt; positivity
        exact le_trans (h61.1 u') (by nlinarith only [hM1, hp_nn])
      rw [hcFn u', ha, div_le_div_iff₀ hnr_pos h25_pos] at h1
      exact_mod_cast h1
    let num : ℕ := a * n ^ r - cFn u' * 25 ^ d
    refine ⟨num * qFac, ?_⟩
    have h1mM_eq : 1 - totalMergeProb A χ d r = (D_tot : ℝ) / ((n : ℝ) ^ r) := by
      rw [hC_eq]
      have hD_cast : (D_tot : ℝ) = (n : ℝ) ^ r - (C : ℝ) := by
        have := Nat.cast_sub (R := ℝ) (le_of_lt hC_lt)
        simpa [D_tot] using this
      rw [hD_cast, sub_div, div_self (ne_of_gt hnr_pos)]
    have hnum_cast : (num : ℝ) = (a : ℝ) * (n : ℝ) ^ r - (cFn u' : ℝ) * (25 : ℝ) ^ d := by
      have := Nat.cast_sub (R := ℝ) hle_num
      simpa [num] using this
    have hdenom_cast : (missSamplerDenom n d r : ℝ) = (25 : ℝ) ^ d * ((D_tot : ℝ) * (qFac : ℝ)) := by
      unfold missSamplerDenom
      rw [hqFac]
      push_cast; ring
    have hD_ne : (D_tot : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD_pos
    have hqFac_pos : 0 < qFac := by
      by_contra h0
      have hq0 : qFac = 0 := by omega
      rw [hq0, mul_zero] at hqFac
      exact Nat.ne_of_gt (Nat.factorial_pos _) hqFac
    have hqFac_ne : (qFac : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hqFac_pos
    unfold qMiss
    rw [ha, hcFn u', h1mM_eq, hdenom_cast, Nat.cast_mul, hnum_cast]
    field_simp [ne_of_gt h25_pos, ne_of_gt hnr_pos, hD_ne, hqFac_ne]
  have hcond : (∑ u' : Fin d → Bool, qMiss A_bo (blueObs A χ).2.1 r u' = 1) ∧
      (∀ u' : Fin d → Bool, ∃ k : ℕ, qMiss A_bo (blueObs A χ).2.1 r u' = (k : ℝ) / (missSamplerDenom n d r : ℝ)) :=
    ⟨hsum_one, hrat⟩
  have hspec := Classical.choose_spec
    (exists_fin_sampler (missSamplerDenom n d r) (qMiss A_bo (blueObs A χ).2.1 r) hcond.1 hcond.2) u
  have hfun : sampleMiss (blueObs A χ) r =
      Classical.choose (exists_fin_sampler (missSamplerDenom n d r) (qMiss A_bo (blueObs A χ).2.1 r) hcond.1 hcond.2) := by
    change (if h : (∑ u' : Fin d → Bool, qMiss A_bo (blueObs A χ).2.1 r u' = 1) ∧
        (∀ u' : Fin d → Bool, ∃ k : ℕ, qMiss A_bo (blueObs A χ).2.1 r u' =
          (k : ℝ) / (missSamplerDenom n d r : ℝ)) then
      Classical.choose (exists_fin_sampler (missSamplerDenom n d r) (qMiss A_bo (blueObs A χ).2.1 r) h.1 h.2)
    else fun _ _ => false) = _
    rw [dif_pos hcond]
  rw [hfun, hspec, hqMiss_eq]

lemma matMB_congr_blueObs {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ₁ χ₂ : Fin n → Bool}
    (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂) :
    matMB A₁ χ₁ = matMB A₂ χ₂ := by
  obtain ⟨ha, hχ, hb⟩ := blueObs_eq_iff.mp hbo
  funext x y
  unfold matMB
  rw [congrFun ha x, ← hχ]
  by_cases hx : χ₁ x = true
  · simp [hx, hb x hx]
  · simp [hx]

lemma matQU_congr_revealed {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ₁ χ₂ : Fin n → Bool}
    {U : Finset (Fin n)} (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂)
    (hrev : ∀ u ∈ U, A₁ true u = A₂ true u) :
    matQU A₁ χ₁ U = matQU A₂ χ₂ U := by
  obtain ⟨ha, hχ, hb⟩ := blueObs_eq_iff.mp hbo
  funext x y
  unfold matQU
  rw [congrFun ha x, ← hχ]
  by_cases hx : χ₁ x = true ∨ x ∈ U
  · have hbx : A₁ true x = A₂ true x := by
      rcases hx with h1 | h2
      · exact hb x h1
      · exact hrev x h2
    simp [hx, hbx]
  · simp [hx]

lemma survivesInBU_and_applyWord_congr_revealed {n : ℕ} {A₁ A₂ : BinaryDFA n}
    {χ₁ χ₂ : Fin n → Bool} {U : Finset (Fin n)}
    (hbo : blueObs A₁ χ₁ = blueObs A₂ χ₂)
    (hrev : ∀ u ∈ U, A₁ true u = A₂ true u) :
    ∀ (w : List Bool) (x : Fin n),
      (survivesInBU A₁ χ₁ U w x ↔ survivesInBU A₂ χ₂ U w x) ∧
      (survivesInBU A₁ χ₁ U w x → applyWord A₁ w x = applyWord A₂ w x) := by
  obtain ⟨ha, hχ, hb⟩ := blueObs_eq_iff.mp hbo
  intro w
  induction w with
  | nil => intro x; simp [survivesInBU, applyWord]
  | cons c ws ih =>
      intro x
      have hc_eq : (c = true → χ₁ x = true ∨ x ∈ U) → A₁ c x = A₂ c x := by
        intro hc
        cases c
        · exact congrFun ha x
        · rcases hc rfl with h1 | h2
          · exact hb x h1
          · exact hrev x h2
      constructor
      · simp only [survivesInBU]
        constructor
        · rintro ⟨hc1, hrest⟩
          refine ⟨by rwa [← hχ], ?_⟩
          rw [← hc_eq hc1]
          exact (ih (A₁ c x)).1.mp hrest
        · rintro ⟨hc2, hrest⟩
          have hc1 : c = true → χ₁ x = true ∨ x ∈ U := by rwa [hχ]
          refine ⟨hc1, ?_⟩
          rw [hc_eq hc1]
          exact (ih (A₂ c x)).1.mpr hrest
      · rintro ⟨hc1, hrest⟩
        simp only [applyWord_cons]
        rw [hc_eq hc1]
        exact (ih (A₂ c x)).2 (by rw [← hc_eq hc1]; exact hrest)

lemma macroGoodEvent_meas {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    {ω₁ ω₂ : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀}
    (hobs : (phase2Schedule δ₀ V_used S₀ hS₀_local).obs
      ⟨macroStartTime n δ₀ m q.1, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₁ =
      (phase2Schedule δ₀ V_used S₀ hS₀_local).obs
      ⟨macroStartTime n δ₀ m q.1, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₂) :
    macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω₁ ↔
      macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω₂ := by
  set S := phase2Schedule δ₀ V_used S₀ hS₀_local
  set t0 : Fin (phase2TotalLen n δ₀ + 1) :=
    ⟨macroStartTime n δ₀ m q.1, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩
  have hobs0 : phase2Obs δ₀ V_used S₀ 0 ω₁ = phase2Obs δ₀ V_used S₀ 0 ω₂ :=
    phase2Obs_refining_le δ₀ V_used S₀ (Nat.zero_le _) hobs
  have hbo : blueObs ω₁.1 ω₁.2.1 = blueObs ω₂.1 ω₂.2.1 := congrArg Prod.fst hobs0
  have hst : phase2Run δ₀ V_used S₀ ω₁ t0.1 = phase2Run δ₀ V_used S₀ ω₂ t0.1 := by
    have h1 : phase2ObsState (phase2Obs δ₀ V_used S₀ t0.1 ω₁) =
        phase2ObsState (phase2Obs δ₀ V_used S₀ t0.1 ω₂) := congrArg phase2ObsState hobs
    simpa [phase2ObsState_eq] using h1
  have hrev : ∀ u ∈ (phase2Run δ₀ V_used S₀ ω₁ t0.1).U, ω₁.1 true u = ω₂.1 true u :=
    S.revealed_meas t0 ω₁ ω₂ hobs
  have hMB : matMB ω₁.1 ω₁.2.1 = matMB ω₂.1 ω₂.2.1 := matMB_congr_blueObs hbo
  have hQU : matQU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0.1).U =
      matQU ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0.1).U :=
    matQU_congr_revealed hbo hrev
  have hsurv := survivesInBU_and_applyWord_congr_revealed hbo hrev
  have hobs' : S.obs t0 ω₁ = S.obs t0 ω₂ := hobs
  have hcond : ∀ f : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → ℝ,
      S.jointProb.condExpect (S.obs t0) f ω₁ = S.jointProb.condExpect (S.obs t0) f ω₂ := by
    intro f; unfold FinProb.condExpect; rw [hobs']
  have hgb : goodBlueEvent n (D_max n δ₀) ω₁.1 ω₁.2.1 ↔
      goodBlueEvent n (D_max n δ₀) ω₂.1 ω₂.2.1 := (blueGraph_congr_blueObs hbo).2.2.2.2.2 _
  have hgres : eventGres S epsRev t0 ω₁ ↔ eventGres S epsRev t0 ω₂ := by
    unfold eventGres
    dsimp only
    rw [hcond, hcond, hcond, hcond]
    have hUeq : S.U_rev t0 ω₁ = S.U_rev t0 ω₂ := S.U_rev_adapted t0 ω₁ ω₂ hobs
    have hpsi : psiB ω₁.1 ω₁.2.1 (L_max n) = psiB ω₂.1 ω₂.2.1 (L_max n) := by
      funext x; unfold psiB; rw [hMB]
    have hsum : ∑ u ∈ S.U_rev t0 ω₁, psiB ω₁.1 ω₁.2.1 (L_max n) (ω₁.1 true u) ^ 2 =
        ∑ u ∈ S.U_rev t0 ω₂, psiB ω₂.1 ω₂.2.1 (L_max n) (ω₂.1 true u) ^ 2 := by
      rw [← hUeq]
      apply Finset.sum_congr rfl
      intro u hu
      rw [hpsi, hrev u hu]
    rw [hsum, hUeq]
  have hEnu : eventEnu n ω₁.1 ω₁.2.1 ↔ eventEnu n ω₂.1 ω₂.2.1 := by
    unfold eventEnu nuDist; rw [hMB]
  have hEZ2 : eventEZ2 n ω₁.1 ω₁.2.1 ↔ eventEZ2 n ω₂.1 ω₂.2.1 := by
    unfold eventEZ2 Z_d2; rw [hMB]
  have hEpad : eventEpad n (phase2Run δ₀ V_used S₀ ω₁ t0.1).U ω₁.1 ω₁.2.1 ↔
      eventEpad n (phase2Run δ₀ V_used S₀ ω₂ t0.1).U ω₂.1 ω₂.2.1 := by
    rw [← hst]; unfold eventEpad matQUKilled; rw [hQU]
  have hEpre : eventEpre n (macroBlockLen n δ₀ (m.1 + 1)) (phase2Run δ₀ V_used S₀ ω₁ t0.1).U ω₁.1 ω₁.2.1 ↔
      eventEpre n (macroBlockLen n δ₀ (m.1 + 1)) (phase2Run δ₀ V_used S₀ ω₂ t0.1).U ω₂.1 ω₂.2.1 := by
    classical
    rw [← hst]; unfold eventEpre
    have hfilt : ∀ v u,
        Finset.univ.filter (fun x => survivesInBU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0.1).U u x ∧
          applyWord ω₁.1 u x = v) =
        Finset.univ.filter (fun x => survivesInBU ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0.1).U u x ∧
          applyWord ω₂.1 u x = v) := by
      intro v u; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hs, ha⟩; exact ⟨(hsurv u x).1.mp hs, by rw [← (hsurv u x).2 hs]; exact ha⟩
      · intro ⟨hs, ha⟩
        have hs1 := (hsurv u x).1.mpr hs
        exact ⟨hs1, by rw [(hsurv u x).2 hs1]; exact ha⟩
    simp_rw [hfilt]
  have hEcoll : eventEcoll n (macroBlockLen n δ₀ (m.1 + 1)) (phase2Run δ₀ V_used S₀ ω₁ t0.1).U ω₁.1 ω₁.2.1 ↔
      eventEcoll n (macroBlockLen n δ₀ (m.1 + 1)) (phase2Run δ₀ V_used S₀ ω₂ t0.1).U ω₂.1 ω₂.2.1 := by
    classical
    rw [← hst]; unfold eventEcoll
    have hfilt : ∀ w₁ w₂,
        Finset.univ.filter (fun y => survivesInBU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0.1).U w₁ y ∧
          survivesInBU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0.1).U w₂ y ∧
          applyWord ω₁.1 w₁ y = applyWord ω₁.1 w₂ y) =
        Finset.univ.filter (fun y => survivesInBU ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0.1).U w₁ y ∧
          survivesInBU ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0.1).U w₂ y ∧
          applyWord ω₂.1 w₁ y = applyWord ω₂.1 w₂ y) := by
      intro w₁ w₂; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hs1, hs2, ha⟩
        exact ⟨(hsurv w₁ y).1.mp hs1, (hsurv w₂ y).1.mp hs2,
          by rw [← (hsurv w₁ y).2 hs1, ← (hsurv w₂ y).2 hs2]; exact ha⟩
      · intro ⟨hs1, hs2, ha⟩
        have hs1' := (hsurv w₁ y).1.mpr hs1
        have hs2' := (hsurv w₂ y).1.mpr hs2
        exact ⟨hs1', hs2', by rw [(hsurv w₁ y).2 hs1', (hsurv w₂ y).2 hs2']; exact ha⟩
    simp_rw [hfilt]
  have hEDR : eventEDR n ω₁.1 ω₁.2.1 ↔ eventEDR n ω₂.1 ω₂.2.1 := by
    classical
    have hbs := isBlueSafe_and_applyWord_congr_blueObs hbo
    have hχ := (blueObs_eq_iff.mp hbo).2.1
    have hS : ∀ w, blueSafeStarts ω₁.1 ω₁.2.1 w = blueSafeStarts ω₂.1 ω₂.2.1 w := by
      intro w; ext y; simp only [blueSafeStarts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hbs w y).1
    have hR : ∀ w, blueSafeRedEnds ω₁.1 ω₁.2.1 w = blueSafeRedEnds ω₂.1 ω₂.2.1 w := by
      intro w; ext y
      simp only [blueSafeRedEnds, blueSafeStarts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hs, hr⟩; exact ⟨(hbs w y).1.mp hs, by rw [← hχ, ← (hbs w y).2 hs]; exact hr⟩
      · intro ⟨hs, hr⟩
        have hs1 := (hbs w y).1.mpr hs
        exact ⟨hs1, by rw [hχ, (hbs w y).2 hs1]; exact hr⟩
    unfold eventEDR
    simp_rw [hS, hR]
  unfold macroGoodEvent
  dsimp only
  rw [hgb, hgres, hEnu, hEZ2, hEpad, hEpre, hEcoll, hEDR, hst]

lemma dfaProb_split_finset {n : ℕ} [NeZero n] (R : Finset (Fin n)) :
    ∃ (Ω_bg : Type) (_ : Fintype Ω_bg) (P_bg : FinProb Ω_bg)
      (e : BinaryDFA n ≃ Ω_bg × (R → Fin n)),
      (∀ A v, (e A).2 v = A true v.1) ∧
      (∀ bg Y (v : R), e.symm (bg, Y) true v.1 = Y v) ∧
      (∀ bg Y₁ Y₂, e.symm (bg, Y₁) false = e.symm (bg, Y₂) false) ∧
      (∀ bg Y₁ Y₂ v, v ∉ R → e.symm (bg, Y₁) true v = e.symm (bg, Y₂) true v) ∧
      (∀ A, (dfaProb n).weight A =
        P_bg.weight (e A).1 * (FinProb.pi (fun _ : R => FinProb.uniform (Ω := Fin n))).weight (e A).2) := by
  classical
  let DFARest := (Fin n → Fin n) × ({v : Fin n // v ∉ R} → Fin n)
  let eDFA : BinaryDFA n ≃ DFARest × (R → Fin n) :=
    { toFun := fun A => ((A false, fun v => A true v.1), fun v => A true v.1)
      invFun := fun p c v =>
        if c = false then p.1.1 v
        else if hv : v ∈ R then p.2 ⟨v, hv⟩
        else p.1.2 ⟨v, hv⟩
      left_inv := fun A => by
        funext c v; cases c
        · simp
        · simp only [Bool.true_eq_false, ↓reduceIte]; split_ifs <;> rfl
      right_inv := fun p => by
        refine Prod.ext (Prod.ext (funext fun v => by simp) (funext fun v => by simp [v.2]))
          (funext fun v => by simp [v.2]) }
  refine ⟨DFARest, inferInstance, FinProb.uniform (Ω := DFARest), eDFA,
    fun _ _ => rfl, fun _ _ v => by simp [eDFA, v.2], fun _ _ _ => funext fun _ => by simp [eDFA],
    fun _ _ _ v hv => by simp [eDFA, hv], fun A => ?_⟩
  have hcard : Fintype.card (BinaryDFA n) = Fintype.card DFARest * n ^ R.card := by
    rw [Fintype.card_congr eDFA, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  simp only [dfaProb, FinProb.uniform, FinProb.pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, Fintype.card_fin, inv_pow, ← mul_inv, hcard, Nat.cast_mul, Nat.cast_pow]

/-- Patch `A₀` on `R_fresh` with fresh targets `Y : R_fresh → Fin n`. -/
def patchDFA {n : ℕ} (A₀ : BinaryDFA n) (R_fresh : Finset (Fin n))
    (Y : R_fresh → Fin n) : BinaryDFA n :=
  fun c v => if c = false then A₀ false v else if hv : v ∈ R_fresh then Y ⟨v, hv⟩ else A₀ true v

/-- Deterministic fiber data for a single macro-block `(m, q)` on `macroGoodEvent`. -/
structure MacroGoodData (n : ℕ) (δ₀ : ℝ) (m : Fin (M_epochs n)) where
  A₀ : BinaryDFA n
  χ₀ : Fin n → Bool
  S₀ : Finset (Fin n)
  U_old : Finset (Fin n)
  hU_red : ∀ u ∈ U_old, χ₀ u = false
  hblue : goodBlueEvent n (D_max n δ₀) A₀ χ₀
  hEnu : eventEnu n A₀ χ₀
  hEZ2 : eventEZ2 n A₀ χ₀
  hEpad : eventEpad n U_old A₀ χ₀
  hEpre : eventEpre n (macroBlockLen n δ₀ (m.1 + 1)) U_old A₀ χ₀
  hEcoll : eventEcoll n (macroBlockLen n δ₀ (m.1 + 1)) U_old A₀ χ₀
  hEDR : eventEDR n A₀ χ₀
  hS0 : (S₀.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1)
  hU0 : (U_old.card : ℝ) ≤ epsRev * (n : ℝ)
  hΔψ : (∑ x : Fin n, deltaPsiU A₀ χ₀ U_old (macroBlockLen n δ₀ (m.1 + 1) + 1) x) / (n : ℝ) ≤
    78 * Real.sqrt epsRev + 1 / 10000

def MacroGoodData.R_fresh {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) : Finset (Fin n) :=
  Finset.univ.filter (fun v => D.χ₀ v = false ∧ v ∉ D.U_old)

structure LocalState (n : ℕ) where
  S : Finset (Fin n)
  U : Finset (Fin n)
  curU : List Bool

/-- Local step `τ` (`0 ≤ τ < macroBlockLen`) inside macro-block `(m, q)`. -/
noncomputable def localStep {n : ℕ} [NeZero n] (δ₀ : ℝ) (m : Fin (M_epochs n))
    (A : BinaryDFA n) (χ : Fin n → Bool) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    (τ : ℕ) (st : LocalState n) : LocalState n :=
  open Classical in
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  if hpad : τ < L_macro n then
    let c := mb.1 ⟨τ, hpad⟩
    let U' := if c then st.U ∪ st.S.filter (fun v => χ v = false) else st.U
    { S := st.S.image (A c), U := U', curU := [] }
  else
    let off := τ - L_macro n
    let kVal := off / (1 + dm)
    let rVal := off % (1 + dm)
    if rVal = 0 then
      if hk : kVal < B_macro n then
        let stepA := mb.2 ⟨kVal, hk⟩
        let c := stepA.1
        let U' := if c then st.U ∪ st.S.filter (fun v => χ v = false) else st.U
        let F := freshRedSet χ st.S st.U
        let uWord : Fin dm → Bool :=
          if hgood : goodBlueEvent n (D_max n δ₀) A χ ∧
              sEpoch n δ₀ em < (st.S.card : ℝ) ∧ rm ≤ F.card ∧ c = true then
            let F' := firstKFinset F rm hgood.2.2.1
            let Y' : Fin rm → Fin n := fun i => A true (F' i)
            if hhit : mergePairCount A χ dm Y' = 1 ∧
                ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                  ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A χ u) ∨
                   (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A χ u)) then
              Classical.choose hhit.2
            else
              sampleMiss (blueObs A χ) rm stepA.2.2
          else
            stepA.2.1
        { S := st.S.image (A c), U := U', curU := List.ofFn uWord }
      else st
    else
      let c := st.curU.headD false
      let U' := if c then st.U ∪ st.S.filter (fun v => χ v = false) else st.U
      { S := st.S.image (A c), U := U', curU := st.curU.tail }

noncomputable def localRun {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    ℕ → LocalState n
  | 0 => { S := D.S₀, U := D.U_old, curU := [] }
  | τ + 1 => localStep δ₀ m (patchDFA D.A₀ D.R_fresh Y) D.χ₀ mb τ (localRun D Y mb τ)

noncomputable def localProb {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) :
    FinProb ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) :=
  (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))).prod
    (macroBlockAuxProb n δ₀ (m.1 + 1))

lemma phase2Run_eq_localRun_on_fiber {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (D : MacroGoodData n δ₀ m)
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀)
    (Y : D.R_fresh → Fin n)
    (hA : ω.1 = patchDFA D.A₀ D.R_fresh Y)
    (hχ : ω.2.1 = D.χ₀)
    (hS0 : (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).S = D.S₀)
    (hU0 : (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).U = D.U_old) :
    ∀ τ ≤ macroBlockLen n δ₀ (m.1 + 1),
      (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1 + τ)).S = (localRun D Y (ω.2.2 m q) τ).S ∧
      (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1 + τ)).U = (localRun D Y (ω.2.2 m q) τ).U ∧
      (0 < τ → (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1 + τ)).curU =
        (localRun D Y (ω.2.2 m q) τ).curU) := by
  classical
  intro τ hτ
  induction τ with
  | zero => exact ⟨hS0, hU0, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ τ ih =>
      obtain ⟨ihS, ihU, ihCur⟩ := ih (Nat.le_of_succ_le hτ)
      have hτ_lt : τ < macroBlockLen n δ₀ (m.1 + 1) := Nat.lt_of_succ_le hτ
      have hdec := decodeTimeAux_eq n δ₀ m q ⟨τ, hτ_lt⟩
      change (phase2Step δ₀ ω.1 ω.2.1 ω.2.2 (macroStartTime n δ₀ m q.1 + τ)
          (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1 + τ))).S = _ ∧
        (phase2Step δ₀ ω.1 ω.2.1 ω.2.2 (macroStartTime n δ₀ m q.1 + τ)
          (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1 + τ))).U = _ ∧
        (0 < τ + 1 → (phase2Step δ₀ ω.1 ω.2.1 ω.2.2 (macroStartTime n δ₀ m q.1 + τ)
          (phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1 + τ))).curU = _)
      unfold phase2Step localRun localStep
      rw [hdec, hA, hχ]
      dsimp only
      by_cases hpad : τ < L_macro n
      · simp only [hpad, ↓reduceDIte, ihS, ihU, true_and, implies_true]
      · simp only [hpad, ↓reduceDIte]
        by_cases hr0 : (τ - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0
        · simp only [hr0, ↓reduceIte]
          by_cases hk : (τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n
          · simp only [hk, ↓reduceDIte]
            have hSU : ∀ (S₁ S₂ U₁ U₂ : Finset (Fin n)), S₁ = S₂ → U₁ = U₂ →
                (S₁.image (patchDFA D.A₀ D.R_fresh Y ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).1) =
                 S₂.image (patchDFA D.A₀ D.R_fresh Y ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).1)) ∧
                ((if ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).1 then
                    U₁ ∪ S₁.filter (fun v => D.χ₀ v = false) else U₁) =
                 (if ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).1 then
                    U₂ ∪ S₂.filter (fun v => D.χ₀ v = false) else U₂)) ∧
                (0 < τ + 1 →
                  List.ofFn (if hgood : goodBlueEvent n (D_max n δ₀) (patchDFA D.A₀ D.R_fresh Y) D.χ₀ ∧
                      sEpoch n δ₀ (m.1 + 1) < (S₁.card : ℝ) ∧
                      rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet D.χ₀ S₁ U₁).card ∧
                      ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).1 = true then
                    let F' := firstKFinset (freshRedSet D.χ₀ S₁ U₁) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1
                    let Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n := fun i => patchDFA D.A₀ D.R_fresh Y true (F' i)
                    if hhit : mergePairCount (patchDFA D.A₀ D.R_fresh Y) D.χ₀ (dEpoch n δ₀ (m.1 + 1)) Y' = 1 ∧
                        ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool, ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
                          ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell (patchDFA D.A₀ D.R_fresh Y) D.χ₀ u) ∨
                           (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell (patchDFA D.A₀ D.R_fresh Y) D.χ₀ u)) then
                      Classical.choose hhit.2
                    else
                      sampleMiss (blueObs (patchDFA D.A₀ D.R_fresh Y) D.χ₀) (rEpoch n δ₀ (m.1 + 1))
                        ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).2.2
                  else
                    ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).2.1) =
                  List.ofFn (if hgood : goodBlueEvent n (D_max n δ₀) (patchDFA D.A₀ D.R_fresh Y) D.χ₀ ∧
                      sEpoch n δ₀ (m.1 + 1) < (S₂.card : ℝ) ∧
                      rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet D.χ₀ S₂ U₂).card ∧
                      ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).1 = true then
                    let F' := firstKFinset (freshRedSet D.χ₀ S₂ U₂) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1
                    let Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n := fun i => patchDFA D.A₀ D.R_fresh Y true (F' i)
                    if hhit : mergePairCount (patchDFA D.A₀ D.R_fresh Y) D.χ₀ (dEpoch n δ₀ (m.1 + 1)) Y' = 1 ∧
                        ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool, ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
                          ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell (patchDFA D.A₀ D.R_fresh Y) D.χ₀ u) ∨
                           (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell (patchDFA D.A₀ D.R_fresh Y) D.χ₀ u)) then
                      Classical.choose hhit.2
                    else
                      sampleMiss (blueObs (patchDFA D.A₀ D.R_fresh Y) D.χ₀) (rEpoch n δ₀ (m.1 + 1))
                        ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).2.2
                  else
                    ((ω.2.2 m q).2 ⟨(τ - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk⟩).2.1)) := by
              intro S₁ S₂ U₁ U₂ hS hU; subst hS; subst hU; exact ⟨rfl, rfl, fun _ => rfl⟩
            exact hSU _ _ _ _ ihS ihU
          · simp only [hk, ↓reduceDIte]
            have hτ_pos : 0 < τ := by
              have : 0 < L_macro n := by unfold L_macro D_nu; omega
              omega
            exact ⟨ihS, ihU, fun _ => ihCur hτ_pos⟩
        · simp only [hr0, ↓reduceIte]
          have hτ_pos : 0 < τ := by
            have : 0 < L_macro n := by unfold L_macro D_nu; omega
            omega
          simp only [ihS, ihU, ihCur hτ_pos, true_and, implies_true]

lemma condExpect_macroBlock_reduce {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀)
    (f : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → ℝ)
    (C : ℝ) (hC_nn : 0 ≤ C)
    (hf_local : ∀ (D : MacroGoodData n δ₀ m),
      ∃ g : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) → ℝ,
        (∀ (ω' : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) (Y : D.R_fresh → Fin n),
          ω'.1 = patchDFA D.A₀ D.R_fresh Y → ω'.2.1 = D.χ₀ →
          (phase2Run δ₀ V_used S₀ ω' (macroStartTime n δ₀ m q.1)).S = D.S₀ →
          (phase2Run δ₀ V_used S₀ ω' (macroStartTime n δ₀ m q.1)).U = D.U_old →
          f ω' = g (Y, ω'.2.2 m q)) ∧
        (localProb D).expect g ≤ C) :
    let S := phase2Schedule δ₀ V_used S₀ hS₀_local
    let t0 : Fin (phase2TotalLen n δ₀ + 1) :=
      ⟨macroStartTime n δ₀ m q.1, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩
    open Classical in
    S.jointProb.condExpect (S.obs t0)
      (fun ω' => if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω' then f ω' else 0) ω ≤ C := by
  classical
  set S := phase2Schedule δ₀ V_used S₀ hS₀_local
  set t0 : Fin (phase2TotalLen n δ₀ + 1) :=
    ⟨macroStartTime n δ₀ m q.1, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩
  by_cases hgood : macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω
  swap
  · dsimp only [FinProb.condExpect]
    by_cases h0 : ∑ ω' ∈ Finset.univ.filter (fun ω' => S.obs t0 ω' = S.obs t0 ω), S.jointProb.weight ω' = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]; exact hC_nn
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
      have hnum : ∑ ω' ∈ Finset.univ.filter (fun ω' => S.obs t0 ω' = S.obs t0 ω),
          S.jointProb.weight ω' * (if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω' then f ω' else 0) = 0 := by
        apply Finset.sum_eq_zero; intro ω' hω'
        have hng : ¬ macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω' :=
          fun h => hgood ((macroGoodEvent_meas V_used S₀ hS₀_local m q (Finset.mem_filter.mp hω').2).mp h)
        simp [hng]
      rw [hnum, zero_div]; exact hC_nn
  -- Construct `D : MacroGoodData n δ₀ m` from `hgood`
  set st0 := phase2Run δ₀ V_used S₀ ω t0.1
  have hLm1 : 1 ≤ macroBlockLen n δ₀ (m.1 + 1) := by
    unfold macroBlockLen L_macro D_nu; omega
  have hLm2 : macroBlockLen n δ₀ (m.1 + 1) ≤ L_max n - 1 :=
    macroBlockLen_le_L_max_sub_one hadm m.isLt
  have hΔψ : (∑ x : Fin n, deltaPsiU ω.1 ω.2.1 st0.U (macroBlockLen n δ₀ (m.1 + 1) + 1) x) / (n : ℝ) ≤
      78 * Real.sqrt epsRev + 1 / 10000 :=
    theorem5_3_resolvent_bound hadm.1 S epsRev_nonneg epsRev_le_ten_neg5 t0 ω
      (phase2_fiber_weight_pos δ₀ V_used S₀ hS₀_local t0 ω) hgood.2.1 hgood.2.2.2.2.2.2.2.2.2
      (macroBlockLen n δ₀ (m.1 + 1)) hLm1 hLm2
  let D : MacroGoodData n δ₀ m :=
    { A₀ := ω.1
      χ₀ := ω.2.1
      S₀ := st0.S
      U_old := st0.U
      hU_red := phase2Run_U_red δ₀ V_used S₀ ω t0.1
      hblue := hgood.1
      hEnu := hgood.2.2.1
      hEZ2 := hgood.2.2.2.1
      hEpad := hgood.2.2.2.2.1
      hEpre := hgood.2.2.2.2.2.1
      hEcoll := hgood.2.2.2.2.2.2.1
      hEDR := hgood.2.2.2.2.2.2.2.1
      hS0 := hgood.2.2.2.2.2.2.2.2.1
      hU0 := hgood.2.2.2.2.2.2.2.2.2
      hΔψ := hΔψ }
  obtain ⟨g, hg_eq, hg_le⟩ := hf_local D
  obtain ⟨Ω_dfa, instDFA, P_dfa, eDFA, _, heDFA_at, heDFA_a, heDFA_ne, heDFA_w⟩ :=
    dfaProb_split_finset D.R_fresh
  obtain ⟨Ω_aux, instAux, P_aux, eAux, _, heAux_at, heAux_neM, heAux_neQ, heAux_w⟩ :=
    phase2Aux_split_macroBlock n δ₀ m q
  let P_bg := P_dfa.prod ((FinProb.pi (fun _ : Fin n =>
    FinProb.bernoulli thetaBlue thetaBlue_nonneg thetaBlue_le_one)).prod P_aux)
  let eFull : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) ≃
      (Ω_dfa × (Fin n → Bool) × Ω_aux) × ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) :=
    { toFun := fun x =>
        (((eDFA x.1).1, x.2.1, (eAux x.2.2).1), ((eDFA x.1).2, (eAux x.2.2).2))
      invFun := fun p =>
        (eDFA.symm (p.1.1, p.2.1), p.1.2.1, eAux.symm (p.1.2.2, p.2.2))
      left_inv := fun x => by simp
      right_inv := fun p => by simp }
  have heFull_w : ∀ x, S.jointProb.weight x = P_bg.weight (eFull x).1 * (localProb D).weight (eFull x).2 := by
    intro x
    change ((dfaProb n).weight x.1 *
      (FinProb.pi (fun _ : Fin n => FinProb.bernoulli thetaBlue thetaBlue_nonneg thetaBlue_le_one)).weight x.2.1) *
      (phase2AuxProb n δ₀).weight x.2.2 =
      (P_dfa.weight (eDFA x.1).1 *
        ((FinProb.pi (fun _ : Fin n => FinProb.bernoulli thetaBlue thetaBlue_nonneg thetaBlue_le_one)).weight x.2.1 *
          P_aux.weight (eAux x.2.2).1)) *
      ((FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))).weight (eDFA x.1).2 *
        (macroBlockAuxProb n δ₀ (m.1 + 1)).weight (eAux x.2.2).2)
    rw [heDFA_w x.1, heAux_w x.2.2]; ring
  have hindep : ∀ bg z₁ z₂,
      S.obs t0 (eFull.symm (bg, z₁)) = S.obs t0 ω →
      S.obs t0 (eFull.symm (bg, z₂)) = S.obs t0 ω := by
    intro bg z₁ z₂ h1
    rw [← h1]
    set x₁ := eFull.symm (bg, z₁)
    set x₂ := eFull.symm (bg, z₂)
    set x_mid : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀ := (x₁.1, x₁.2.1, x₂.2.2)
    have hobs1 : phase2Obs δ₀ V_used S₀ t0.1 x₁ = phase2Obs δ₀ V_used S₀ t0.1 x_mid := by
      apply phase2Obs_congr_aux_before δ₀ V_used S₀ t0.1 x₁ x_mid rfl rfl
      intro s hs
      funext st
      unfold phase2Step
      cases hdec : decodeTimeAux n δ₀ (M_epochs n) s with
      | none => rfl
      | some triple =>
          rcases triple with ⟨m', q', τ'⟩
          have hs_eq := decodeTimeAux_some_eq n δ₀ (M_epochs n) s m' q' τ' hdec
          have hs_lt : macroStartTime n δ₀ m' q'.1 + τ'.1 < macroStartTime n δ₀ m q.1 := by
            rw [← hs_eq]; exact hs
          by_cases hm' : m' = m
          · revert q' τ' hdec hs_eq hs_lt; rw [hm']; intro q' τ' hdec hs_eq hs_lt
            have hq_ne : q' ≠ q := by
              intro hqeq; rw [hqeq] at hs_lt; omega
            have hq_eq : x₁.2.2 m q' = x_mid.2.2 m q' := heAux_neQ bg.2.2 z₁.2 z₂.2 q' hq_ne
            dsimp only; simp only [hq_eq]
          · have hm_eq : x₁.2.2 m' q' = x_mid.2.2 m' q' := heAux_neM bg.2.2 z₁.2 z₂.2 m' q' hm'
            dsimp only; simp only [hm_eq]
    have hobs2 : phase2Obs δ₀ V_used S₀ t0.1 x_mid = phase2Obs δ₀ V_used S₀ t0.1 x₂ := by
      have hmid_obs : phase2Obs δ₀ V_used S₀ t0.1 x_mid = phase2Obs δ₀ V_used S₀ t0.1 ω :=
        hobs1.symm.trans h1
      have hst_mid : phase2Run δ₀ V_used S₀ x_mid t0.1 = st0 := by
        have := congrArg phase2ObsState hmid_obs
        simpa [phase2ObsState_eq] using this
      have hχ_mid : x_mid.2.1 = ω.2.1 := by
        have h0 := phase2Obs_refining_le δ₀ V_used S₀ (Nat.zero_le _) hmid_obs
        exact (blueObs_eq_iff.mp (congrArg Prod.fst h0)).2.1
      apply phase2Obs_unrevealed_indep δ₀ V_used S₀ hS₀_local t0.1 x_mid x₂
      · exact heDFA_a bg.1 z₁.1 z₂.1
      · rfl
      · rfl
      · intro v hv
        rw [hst_mid, hχ_mid] at hv
        apply heDFA_ne bg.1 z₁.1 z₂.1 v
        intro hvR
        simp only [MacroGoodData.R_fresh, D, Finset.mem_filter, Finset.mem_univ, true_and] at hvR
        rcases hv with hblue | hU
        · rw [hvR.1] at hblue; cases hblue
        · exact hvR.2 hU
    exact (hobs1.trans hobs2).symm
  apply condExpect_le_of_fiber_split S.jointProb P_bg (localProb D) eFull heFull_w (S.obs t0) ω
    (phase2JointProb_weight_pos δ₀ V_used S₀ hS₀_local ω) hindep _ C
  intro bg ⟨z0, hz0⟩
  have hfun_eq : ∀ z, (if macroGoodEvent δ₀ V_used S₀ hS₀_local m q (eFull.symm (bg, z)) then
      f (eFull.symm (bg, z)) else 0) = g z := by
    intro z
    have hobs_z : S.obs t0 (eFull.symm (bg, z)) = S.obs t0 ω := hindep bg z0 z hz0
    have hgood_z : macroGoodEvent δ₀ V_used S₀ hS₀_local m q (eFull.symm (bg, z)) :=
      (macroGoodEvent_meas V_used S₀ hS₀_local m q hobs_z).mpr hgood
    rw [if_pos hgood_z]
    set ω' := eFull.symm (bg, z)
    have hobs0_z : blueObs ω'.1 ω'.2.1 = blueObs ω.1 ω.2.1 :=
      congrArg Prod.fst (phase2Obs_refining_le δ₀ V_used S₀ (Nat.zero_le _) hobs_z)
    obtain ⟨ha_z, hχ_z, hb_z⟩ := blueObs_eq_iff.mp hobs0_z
    have hrev_z : ∀ u ∈ st0.U, ω'.1 true u = ω.1 true u := by
      intro u hu
      have hU_eq : S.U_rev t0 ω' = st0.U := S.U_rev_adapted t0 ω' ω hobs_z
      exact S.revealed_meas t0 ω' ω hobs_z u (hU_eq.symm ▸ hu)
    have hA_z : ω'.1 = patchDFA D.A₀ D.R_fresh z.1 := by
      funext c v; cases c
      · simp [patchDFA, D, congrFun ha_z v]
      · simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
        by_cases hv : v ∈ D.R_fresh
        · rw [dif_pos hv]; exact heDFA_at bg.1 z.1 ⟨v, hv⟩
        · rw [dif_neg hv]
          simp only [MacroGoodData.R_fresh, D, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and, not_not] at hv
          by_cases hχv : ω.2.1 v = true
          · exact hb_z v (by rw [hχ_z]; exact hχv)
          · have hχf : ω.2.1 v = false := Bool.eq_false_iff.mpr hχv
            exact hrev_z v (hv hχf)
    have hst_z : phase2Run δ₀ V_used S₀ ω' t0.1 = st0 := by
      have h1 : phase2ObsState (phase2Obs δ₀ V_used S₀ t0.1 ω') =
          phase2ObsState (phase2Obs δ₀ V_used S₀ t0.1 ω) := congrArg phase2ObsState hobs_z
      simpa [phase2ObsState_eq] using h1
    have hmb_z : ω'.2.2 m q = z.2 := heAux_at bg.2.2 z.2
    have hfeq := hg_eq ω' z.1 hA_z hχ_z (congrArg Phase2State.S hst_z) (congrArg Phase2State.U hst_z)
    simpa [hmb_z] using hfeq
  simp_rw [hfun_eq]
  exact hg_le

/-! ### Section 5.3: Deterministic Runner, Exact-`ℙ_α` Suffix Law & Clean RN Coupling -/

/-- Deterministic macro-block execution along an explicit word `w : List Bool`. -/
def detRun {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) :
    Finset (Fin n) → Finset (Fin n) → List Bool → Finset (Fin n) × Finset (Fin n)
  | S, U, [] => (S, U)
  | S, U, c :: ws =>
      detRun A χ (S.image (A c)) (if c then U ∪ S.filter (fun v => χ v = false) else U) ws

lemma detRun_append {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (w₁ w₂ : List Bool) :
    detRun A χ S U (w₁ ++ w₂) =
      let r := detRun A χ S U w₁
      detRun A χ r.1 r.2 w₂ := by
  induction w₁ generalizing S U with
  | nil => rfl
  | cons c ws ih => exact ih _ _

lemma detRun_U_subset {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (w : List Bool) :
    U ⊆ (detRun A χ S U w).2 := by
  induction w generalizing S U with
  | nil => exact Finset.Subset.rfl
  | cons c ws ih =>
      refine Finset.Subset.trans ?_ (ih _ _)
      cases c <;> simp [Finset.subset_union_left]

lemma detRun_U_red {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (hU : ∀ u ∈ U, χ u = false) (w : List Bool) :
    ∀ u ∈ (detRun A χ S U w).2, χ u = false := by
  induction w generalizing S U with
  | nil => exact hU
  | cons c ws ih =>
      apply ih
      cases c
      · simpa using hU
      · intro u hu
        simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter] at hu
        rcases hu with h1 | h2
        · exact hU u h1
        · exact h2.2

lemma detRun_S_card_le {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (w : List Bool) :
    (detRun A χ S U w).1.card ≤ S.card := by
  induction w generalizing S U with
  | nil => exact le_rfl
  | cons c ws ih => exact le_trans (ih _ _) Finset.card_image_le

lemma detRun_congr_on_U_end {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ : Fin n → Bool}
    (ha : A₁ false = A₂ false) (hbB : ∀ v, χ v = true → A₁ true v = A₂ true v)
    (S U : Finset (Fin n)) (w : List Bool)
    (hbU : ∀ v ∈ (detRun A₂ χ S U w).2, A₁ true v = A₂ true v) :
    detRun A₁ χ S U w = detRun A₂ χ S U w := by
  induction w generalizing S U with
  | nil => rfl
  | cons c ws ih =>
      simp only [detRun]
      have hU' : (if c then U ∪ S.filter (fun v => χ v = false) else U) ⊆
          (detRun A₂ χ (S.image (A₂ c)) (if c then U ∪ S.filter (fun v => χ v = false) else U) ws).2 :=
        detRun_U_subset A₂ χ _ _ ws
      have hS_eq : S.image (A₁ c) = S.image (A₂ c) := by
        apply Finset.image_congr
        intro x hx
        cases c
        · exact congrFun ha x
        · by_cases hxB : χ x = true
          · exact hbB x hxB
          · have hxR : χ x = false := Bool.eq_false_iff.mpr hxB
            apply hbU x
            apply hU'
            simp only [↓reduceIte, Finset.mem_union, Finset.mem_filter]
            exact Or.inr ⟨hx, hxR⟩
      rw [hS_eq]
      exact ih _ _ hbU

lemma wordProbAlpha_append (w₁ w₂ : List Bool) :
    wordProbAlpha alphaTilt (w₁ ++ w₂) =
      wordProbAlpha alphaTilt w₁ * wordProbAlpha alphaTilt w₂ := by
  unfold wordProbAlpha
  rw [List.count_append, List.count_append, pow_add, pow_add]
  ring

lemma wordProbAlpha_cons (c : Bool) (ws : List Bool) :
    wordProbAlpha alphaTilt (c :: ws) =
      (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c *
      wordProbAlpha alphaTilt ws := by
  cases c <;> simp [wordProbAlpha, FinProb.bernoulli, List.count_cons, pow_succ] <;> ring

lemma patchDFA_blueObs {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n) :
    blueObs (patchDFA D.A₀ D.R_fresh Y) D.χ₀ = blueObs D.A₀ D.χ₀ := by
  rw [blueObs_eq_iff]
  refine ⟨funext (fun _ => rfl), rfl, fun v hv => ?_⟩
  have hnot : v ∉ D.R_fresh := by
    simp [MacroGoodData.R_fresh, hv]
  simp [patchDFA, hnot]

/-- Single Phase 2 step `k` (`1 + dm` letters) from `(S, U)`, returning
`(S_next, U_next, uWord, winners)`. -/
noncomputable def localOneStep {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : BinaryDFA n) (sa : StepAux n δ₀ (m.1 + 1))
    (S U : Finset (Fin n)) :
    Finset (Fin n) × Finset (Fin n) × (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) × Finset (Fin n) :=
  open Classical in
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let c := sa.1
  let S1 := S.image (A c)
  let U1 := if c then U ∪ S.filter (fun v => D.χ₀ v = false) else U
  let F := freshRedSet D.χ₀ S U
  if hgood : goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧
      sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ F.card ∧ c = true then
    let F' := firstKFinset F rm hgood.2.2.1
    let Y' : Fin rm → Fin n := fun i => A true (F' i)
    if hhit : mergePairCount A D.χ₀ dm Y' = 1 ∧
        ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
          ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A D.χ₀ u) ∨
           (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A D.χ₀ u)) then
      let u := Classical.choose hhit.2
      let hpair := Classical.choose_spec hhit.2
      let i0 := Classical.choose hpair
      let j0 := Classical.choose (Classical.choose_spec hpair)
      let r := detRun A D.χ₀ S1 U1 (List.ofFn u)
      (r.1, r.2, u, {F' i0, F' j0})
    else
      let u := sampleMiss (blueObs A D.χ₀) rm sa.2.2
      let r := detRun A D.χ₀ S1 U1 (List.ofFn u)
      (r.1, r.2, u, ∅)
  else
    let u := sa.2.1
    let r := detRun A D.χ₀ S1 U1 (List.ofFn u)
    (r.1, r.2, u, ∅)

/-- Run `rem` consecutive steps (`rem * (1 + dm)` letters) from `(S, U)`, returning
`(S_end, U_end, emittedWord, winnersUnion)`. -/
noncomputable def stepsRun {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : BinaryDFA n) :
    ∀ (rem : ℕ), (Fin rem → StepAux n δ₀ (m.1 + 1)) →
      Finset (Fin n) → Finset (Fin n) →
      Finset (Fin n) × Finset (Fin n) × List Bool × Finset (Fin n)
  | 0, _, S, U => (S, U, [], ∅)
  | rem + 1, steps, S, U =>
      let sa := steps 0
      let res1 := localOneStep D A sa S U
      let res2 := stepsRun D A rem (fun i => steps i.succ) res1.1 res1.2.1
      (res2.1, res2.2.1, (sa.1 :: List.ofFn res1.2.2.1) ++ res2.2.2.1, res1.2.2.2 ∪ res2.2.2.2)

lemma localOneStep_winners_spec {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : BinaryDFA n) (sa : StepAux n δ₀ (m.1 + 1))
    (S U : Finset (Fin n)) (hUold : D.U_old ⊆ U) :
    let r := localOneStep D A sa S U
    (r.1, r.2.1) = detRun A D.χ₀ S U (sa.1 :: List.ofFn r.2.2.1) ∧
    r.2.2.2.card ≤ 2 ∧
    (∀ v ∈ r.2.2.2, v ∈ D.R_fresh ∧ v ∉ U ∧ v ∈ r.2.1) := by
  classical
  unfold localOneStep
  dsimp only
  by_cases hgood : goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧
      sEpoch n δ₀ (m.1 + 1) < (S.card : ℝ) ∧
      rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet D.χ₀ S U).card ∧ sa.1 = true
  · rw [dif_pos hgood]
    by_cases hhit : mergePairCount A D.χ₀ (dEpoch n δ₀ (m.1 + 1))
        (fun i => A true (firstKFinset (freshRedSet D.χ₀ S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i)) = 1 ∧
        ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool, ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
          ((A true (firstKFinset (freshRedSet D.χ₀ S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i) <
              A true (firstKFinset (freshRedSet D.χ₀ S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 j) ∧
            (A true (firstKFinset (freshRedSet D.χ₀ S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i),
             A true (firstKFinset (freshRedSet D.χ₀ S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
           (A true (firstKFinset (freshRedSet D.χ₀ S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 j) <
              A true (firstKFinset (freshRedSet D.χ₀ S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i) ∧
            (A true (firstKFinset (freshRedSet D.χ₀ S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 j),
             A true (firstKFinset (freshRedSet D.χ₀ S U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1 i)) ∈ minLexCell A D.χ₀ u))
    · rw [dif_pos hhit]
      refine ⟨rfl, le_trans (Finset.card_insert_le _ _) (by simp), ?_⟩
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have hvF : v ∈ freshRedSet D.χ₀ S U := by
        rcases hv with rfl | rfl <;> exact firstKFinset_mem _ _ _ _
      simp only [freshRedSet, Finset.mem_filter] at hvF
      refine ⟨?_, hvF.2.2, ?_⟩
      · simp only [MacroGoodData.R_fresh, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hvF.2.1, fun hu => hvF.2.2 (hUold hu)⟩
      · apply detRun_U_subset
        simp [hgood.2.2.2, hvF.1, hvF.2.1]
    · rw [dif_neg hhit]
      exact ⟨rfl, by simp, fun _ h => by simp at h⟩
  · rw [dif_neg hgood]
    exact ⟨rfl, by simp, fun _ h => by simp at h⟩

lemma stepsRun_spec {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : BinaryDFA n) :
    ∀ (rem : ℕ) (steps : Fin rem → StepAux n δ₀ (m.1 + 1))
      (S U : Finset (Fin n)), D.U_old ⊆ U →
      let r := stepsRun D A rem steps S U
      r.2.2.1.length = rem * (1 + dEpoch n δ₀ (m.1 + 1)) ∧
      (r.1, r.2.1) = detRun A D.χ₀ S U r.2.2.1 ∧
      r.2.2.2.card ≤ 2 * rem ∧
      (∀ v ∈ r.2.2.2, v ∈ D.R_fresh ∧ v ∉ U ∧ v ∈ r.2.1)
  | 0, _, S, U, _ => by simp [stepsRun, detRun]
  | rem + 1, steps, S, U, hUold => by
      dsimp only [stepsRun]
      have h1 := localOneStep_winners_spec D A (steps 0) S U hUold
      have hU1_sub : U ⊆ (localOneStep D A (steps 0) S U).2.1 := by
        have hdet : (localOneStep D A (steps 0) S U).2.1 =
            (detRun A D.χ₀ S U ((steps 0).1 :: List.ofFn (localOneStep D A (steps 0) S U).2.2.1)).2 :=
          congrArg Prod.snd h1.1
        rw [hdet]; exact detRun_U_subset _ _ _ _ _
      have h2 := stepsRun_spec D A rem (fun i => steps i.succ)
        (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1
        (Finset.Subset.trans hUold hU1_sub)
      have hU2_sub : (localOneStep D A (steps 0) S U).2.1 ⊆
          (stepsRun D A rem (fun i => steps i.succ)
            (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.1 := by
        have hdet : (stepsRun D A rem (fun i => steps i.succ)
              (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.1 =
            (detRun A D.χ₀ (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1
              (stepsRun D A rem (fun i => steps i.succ)
                (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.2.1).2 :=
          congrArg Prod.snd h2.2.1
        rw [hdet]; exact detRun_U_subset _ _ _ _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h2.1]; ring
      · rw [detRun_append, ← h1.1, h2.2.1]
      · calc ((localOneStep D A (steps 0) S U).2.2.2 ∪
              (stepsRun D A rem (fun i => steps i.succ)
                (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.2.2).card
            ≤ (localOneStep D A (steps 0) S U).2.2.2.card +
              (stepsRun D A rem (fun i => steps i.succ)
                (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1).2.2.2.card :=
              Finset.card_union_le _ _
          _ ≤ 2 + 2 * rem := Nat.add_le_add h1.2.1 h2.2.2.1
          _ = 2 * (rem + 1) := by ring
      · intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · obtain ⟨hR, hnotU, hU1⟩ := h1.2.2 v hv1
          exact ⟨hR, hnotU, hU2_sub hU1⟩
        · obtain ⟨hR, hnotU1, hU2⟩ := h2.2.2.2 v hv2
          exact ⟨hR, fun hU => hnotU1 (hU1_sub hU), hU2⟩

/-- Override `Y_bg : D.R_fresh → Fin n` on `{v : D.R_fresh // v.1 ∉ U}` by `Y_rem`. -/
def overrideY {n : ℕ} {R : Finset (Fin n)} (U : Finset (Fin n))
    (Y_bg : R → Fin n) (Y_rem : {v : R // v.1 ∉ U} → Fin n) : R → Fin n :=
  fun v => if hv : v.1 ∉ U then Y_rem ⟨v, hv⟩ else Y_bg v

/-- Split a uniform product distribution on a finite index type by a predicate `p`. -/
lemma pi_uniform_split_pred {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} [NeZero n] (p : α → Prop) [DecidablePred p] :
    ∃ e : (α → Fin n) ≃ ({a : α // p a} → Fin n) × ({a : α // ¬ p a} → Fin n),
      (∀ f a, (e f).1 a = f a.1) ∧
      (∀ f a, (e f).2 a = f a.1) ∧
      (∀ g h a (ha : p a), e.symm (g, h) a = g ⟨a, ha⟩) ∧
      (∀ g h a (ha : ¬ p a), e.symm (g, h) a = h ⟨a, ha⟩) ∧
      (∀ f, (FinProb.pi (fun _ : α => FinProb.uniform (Ω := Fin n))).weight f =
        (FinProb.pi (fun _ : {a : α // p a} => FinProb.uniform (Ω := Fin n))).weight (e f).1 *
        (FinProb.pi (fun _ : {a : α // ¬ p a} => FinProb.uniform (Ω := Fin n))).weight (e f).2) := by
  let e : (α → Fin n) ≃ ({a : α // p a} → Fin n) × ({a : α // ¬ p a} → Fin n) :=
    { toFun := fun f => (fun a => f a.1, fun a => f a.1)
      invFun := fun gh a => if ha : p a then gh.1 ⟨a, ha⟩ else gh.2 ⟨a, ha⟩
      left_inv := fun f => funext fun a => by by_cases ha : p a <;> simp [ha]
      right_inv := fun gh => Prod.ext (funext fun a => by simp [a.2]) (funext fun a => by simp [a.2]) }
  refine ⟨e, fun _ _ => rfl, fun _ _ => rfl, fun _ _ a ha => by simp [e, ha],
    fun _ _ a ha => by simp [e, ha], fun f => ?_⟩
  have hcard : Fintype.card α = Fintype.card {a : α // p a} + Fintype.card {a : α // ¬ p a} := by
    have h1 := Fintype.card_subtype_compl p
    have h2 := Fintype.card_subtype_le p
    omega
  simp only [FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, ← mul_inv, ← pow_add, ← hcard]

/-- Count of `b`-heads at the `rem` step starts in a word `w` of length `rem * (1 + dm)`. -/
def stepHeadBCount (dm : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | rem + 1, w => (if w.headD false = true then 1 else 0) + stepHeadBCount dm rem (w.drop (1 + dm))

lemma card_subtype_not_mem_eq {n : ℕ} (R U : Finset (Fin n)) :
    Fintype.card {v : R // v.1 ∉ U} = (R \ U).card := by
  classical
  have e : {v : R // v.1 ∉ U} ≃ (R \ U : Finset (Fin n)) :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_sdiff.mpr ⟨v.1.2, v.2⟩⟩
      invFun := fun v => ⟨⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩, (Finset.mem_sdiff.mp v.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

lemma overrideY_eq_on_not_mem {n : ℕ} {R : Finset (Fin n)} (U : Finset (Fin n))
    (Y_bg : R → Fin n) (Y_rem : {v : R // v.1 ∉ U} → Fin n) (v : R) (hv : v.1 ∉ U) :
    overrideY U Y_bg Y_rem v = Y_rem ⟨v, hv⟩ := by
  simp [overrideY, hv]

lemma overrideY_eq_on_mem {n : ℕ} {R : Finset (Fin n)} (U : Finset (Fin n))
    (Y_bg : R → Fin n) (Y_rem : {v : R // v.1 ∉ U} → Fin n) (v : R) (hv : v.1 ∈ U) :
    overrideY U Y_bg Y_rem v = Y_bg v := by
  simp [overrideY, hv]

/-- Conditional expectation invariance across a deterministic word `w_det`: if a bounded/constant
expectation holds over `Y_rem` on `R_fresh \ U'` for every reachable `(S', U', Y_bg')`, then it
holds before running `detRun` along `w_det`. -/
lemma detRun_expect_const {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (C : ℝ)
    (h : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ)
    (hbase : ∀ (S' U' : Finset (Fin n)) (Y_bg' : D.R_fresh → Fin n),
      D.U_old ⊆ U' →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h S' U' (overrideY U' Y_bg' Y_rem)) = C) :
    ∀ (w : List Bool) (S U : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n),
      D.U_old ⊆ U →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U w
          h r.1 r.2 Y) = C := by
  intro w
  induction w with
  | nil =>
      intro S U Y_bg hU
      exact hbase S U Y_bg hU
  | cons c ws ih =>
      intro S U Y_bg hU
      cases c
      · -- `c = false`: `A false = D.A₀ false`, `U` unchanged
        have hstep : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ S U (false :: ws) =
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀
              (S.image (D.A₀ false)) U ws := by
          intro Y_rem; rfl
        simp_rw [hstep]
        exact ih (S.image (D.A₀ false)) U Y_bg hU
      · -- `c = true`: split `{v // v.1 ∉ U}` into `U' \ U` and `∉ U'`
        classical
        set U' : Finset (Fin n) := U ∪ S.filter (fun v => D.χ₀ v = false)
        have hU_sub : U ⊆ U' := Finset.subset_union_left
        have hU'_old : D.U_old ⊆ U' := Finset.Subset.trans hU hU_sub
        obtain ⟨e, _, _, he1, he2, hew⟩ :=
          pi_uniform_split_pred (α := {v : D.R_fresh // v.1 ∉ U}) (n := n) (fun v => v.1.1 ∈ U')
        let P_all := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
        let P_d := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U'} =>
          FinProb.uniform (Ω := Fin n))
        let P_r := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U'} =>
          FinProb.uniform (Ω := Fin n))
        let P_u' := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))
        let eRest : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U'} ≃ {v : D.R_fresh // v.1 ∉ U'} :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU_sub h)⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eFun : ({v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U'} → Fin n) ≃
            ({v : D.R_fresh // v.1 ∉ U'} → Fin n) :=
          Equiv.arrowCongr eRest (Equiv.refl (Fin n))
        -- Reindex expectation over `e` into `P_d.expect (fun yd => P_r.expect ...)`
        have hreidx : ∀ F : ({v : D.R_fresh // v.1 ∉ U} → Fin n) → ℝ,
            P_all.expect F = P_d.expect (fun yd => P_r.expect (fun yr => F (e.symm (yd, yr)))) := by
          intro F
          unfold FinProb.expect
          dsimp only
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => e f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => e.injective h)
            (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
          intro f _
          rw [hew f, e.symm_apply_apply, mul_assoc]
        rw [hreidx]
        suffices hinner : ∀ yd, P_r.expect (fun yr =>
            let Y := overrideY U Y_bg (e.symm (yd, yr))
            let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U (true :: ws)
            h r.1 r.2 Y) = C by
          simp_rw [hinner]; exact P_d.expect_const C
        intro yd
        let Y_bg' : D.R_fresh → Fin n := fun v =>
          if hv : v.1 ∉ U then
            if hv' : v.1 ∈ U' then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v
          else Y_bg v
        have hY_eq : ∀ yr, overrideY U Y_bg (e.symm (yd, yr)) = overrideY U' Y_bg' (eFun yr) := by
          intro yr; funext v
          by_cases hv : v.1 ∉ U
          · by_cases hv' : v.1 ∈ U'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg']
              exact he1 yd yr ⟨v, hv⟩ hv'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
                Equiv.coe_fn_mk, Equiv.refl_apply, eRest]
              exact he2 yd yr ⟨v, hv⟩ hv'
          · have hv' : v.1 ∈ U' := hU_sub (not_not.mp hv)
            simp [overrideY, hv, hv', Y_bg']
        have hS'_eq : ∀ yr, S.image (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd, yr))) true) =
            S.image (patchDFA D.A₀ D.R_fresh Y_bg' true) := by
          intro yr
          apply Finset.image_congr; intro x hx
          rw [hY_eq yr]
          simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hxR
          · have hxU' : x ∈ U' := by
              have hR := (Finset.mem_filter.mp hxR).2.1
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hR⟩)
            simp [overrideY, hxU']
          · rfl
        have hdet_eq : ∀ yr,
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd, yr)))) D.χ₀ S U (true :: ws) =
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' (eFun yr))) D.χ₀
              (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws := by
          intro yr
          simp only [detRun, ↓reduceIte]
          rw [hS'_eq yr, hY_eq yr]
        have hrew : ∀ yr,
            (let Y := overrideY U Y_bg (e.symm (yd, yr))
             let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U (true :: ws)
             h r.1 r.2 Y) =
            (let Y := overrideY U' Y_bg' (eFun yr)
             let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
               (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws
             h r.1 r.2 Y) := by
          intro yr; dsimp only; rw [hdet_eq yr, hY_eq yr]
        simp_rw [hrew]
        -- Reindex `P_r` via `eFun` to `P_u'`
        have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U'} =
            Fintype.card {v : D.R_fresh // v.1 ∉ U'} := Fintype.card_congr eRest
        have hPr_eq : ∀ F : ({v : D.R_fresh // v.1 ∉ U'} → Fin n) → ℝ,
            P_r.expect (fun yr => F (eFun yr)) = P_u'.expect F := by
          intro F
          unfold FinProb.expect
          refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eFun.injective h)
            (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
          intro yr _
          congr 1
          simp [P_r, P_u', FinProb.pi, FinProb.uniform, hcard_eq]
        exact (hPr_eq (fun y' =>
          let Y := overrideY U' Y_bg' y'
          let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
            (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws
          h r.1 r.2 Y)).trans
          (ih (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' Y_bg' hU'_old)

/-- Exact `ℙ_α` suffix word law for `stepsRun`: starting from any `(S, U)` with `U_old ⊆ U`,
the emitted word of length `rem * (1 + d_m)` has exact distribution `ℙ_α^{\otimes rem(1+d_m)}`. -/
lemma stepsRun_word_prob {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    ∀ (rem : ℕ) (S U : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n) (w : List Bool),
      D.U_old ⊆ U →
      w.length = rem * (1 + dEpoch n δ₀ (m.1 + 1)) →
      let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
      let P_st := FinProb.pi (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
      (P_Y.prod P_st).prob (fun p =>
        (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1 = w) =
        wordProbAlpha alphaTilt w := by
  classical
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  set rm := rEpoch n δ₀ em
  have hdm1 : 1 ≤ dm := dEpoch_pos hadm m.isLt
  have hdm2 : dm ≤ D_max n δ₀ := dEpoch_le_D_max hadm m.isLt
  have hrm4 : 4000 ≤ rm := le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)
  have hbeta := dEpoch_beta_bounds hadm m.isLt
  intro rem
  induction rem with
  | zero =>
      intro S U Y_bg w _ hw
      have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
      subst hwnil
      simp [stepsRun, wordProbAlpha, FinProb.prob, FinProb.sum_one]
  | succ rem ih =>
      intro S U Y_bg w hUold hw
      have hw' : w.length = (rem + 1) * (1 + dm) := hw
      have hw_pos : 1 + dm ≤ w.length := by
        rw [hw', add_mul, one_mul]; omega
      let c0 : Bool := w.headD false
      let u0_list : List Bool := (w.tail).take dm
      let w_rest : List Bool := w.drop (1 + dm)
      have hu0_len : u0_list.length = dm := by
        simp only [u0_list, List.length_take, List.length_tail]; omega
      let u0 : Fin dm → Bool := fun i => u0_list[i.1]'(by omega)
      have hu0_ofFn : List.ofFn u0 = u0_list := by
        apply List.ext_getElem
        · simp [hu0_len]
        · intro i h1 h2; simp [u0]
      have hw_split : w = (c0 :: List.ofFn u0) ++ w_rest := by
        have hne : w ≠ [] := by intro h; rw [h] at hw_pos; simp at hw_pos
        cases w with
        | nil => exact absurd rfl hne
        | cons c ws =>
            simp only [c0, List.headD_cons, hu0_ofFn, u0_list, List.tail_cons, w_rest]
            rw [List.cons_append]
            congr 1
            have hdrop : (c :: ws).drop (1 + dm) = ws.drop dm := by
              rw [add_comm, List.drop_succ_cons]
            rw [hdrop]
            exact (List.take_append_drop dm ws).symm
      have hw_rest_len : w_rest.length = rem * (1 + dm) := by
        simp only [w_rest, List.length_drop, hw', add_mul, one_mul]; omega
      have hprob_split : wordProbAlpha alphaTilt w =
          (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
          wordProbAlpha alphaTilt (List.ofFn u0) * wordProbAlpha alphaTilt w_rest := by
        conv_lhs => rw [hw_split]
        rw [wordProbAlpha_append, wordProbAlpha_cons]
      -- Split `steps : Fin (rem + 1) → StepAux` into `(sa0, steps_rest)`
      let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
      let P_sa := stepAuxProb n δ₀ em
      let P_sr := FinProb.pi (fun _ : Fin rem => stepAuxProb n δ₀ em)
      let eSt : (Fin (rem + 1) → StepAux n δ₀ em) ≃ StepAux n δ₀ em × (Fin rem → StepAux n δ₀ em) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p i => Fin.cases p.1 p.2 i
          left_inv := fun f => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
      have heSt_w : ∀ f, (FinProb.pi (fun _ : Fin (rem + 1) => P_sa)).weight f =
          P_sa.weight (eSt f).1 * P_sr.weight (eSt f).2 := by
        intro f
        dsimp only [FinProb.pi, P_sa, P_sr, eSt, Equiv.coe_fn_mk]
        exact Fin.prod_univ_succ _
      -- Rewrite the LHS probability as expectation over `P_Y`, `P_sa`, `P_sr`
      have hrewrite :
          (P_Y.prod (FinProb.pi (fun _ : Fin (rem + 1) => P_sa))).prob (fun p =>
            (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg p.1)) (rem + 1) p.2 S U).2.2.1 = w) =
          P_sa.expect (fun sa0 =>
            P_Y.expect (fun Y_rem =>
              P_sr.expect (fun sr =>
                let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
                let res1 := localOneStep D A sa0 S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if sa0.1 = c0 ∧ res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0))) := by
        rw [FinProb.prob_eq_expect_indicator]
        unfold FinProb.expect
        simp_rw [Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        -- Swap `P_sa` to outer sum via `eSt`
        trans (∑ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
          ∑ sa0 : StepAux n δ₀ em, ∑ sr : Fin rem → StepAux n δ₀ em,
            P_Y.weight Y_rem * (P_sa.weight sa0 * P_sr.weight sr) *
              (if sa0.1 = c0 ∧
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) sa0 S U).2.2.1 = u0 ∧
                  (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem sr
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) sa0 S U).1
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) sa0 S U).2.1).2.2.1 = w_rest
               then (1 : ℝ) else 0))
        · apply Finset.sum_congr rfl; intro Y_rem _
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => eSt f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eSt.injective h)
            (fun p _ => ⟨eSt.symm p, Finset.mem_univ _, eSt.apply_symm_apply p⟩) ?_
          intro f _
          dsimp only [FinProb.prod]
          rw [heSt_w f]
          congr 1
          have hiff : (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (rem + 1) f S U).2.2.1 = w ↔
              (eSt f).1.1 = c0 ∧
              (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.2.1 = u0 ∧
              (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem (eSt f).2
                (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).1
                (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.1).2.2.1 = w_rest := by
            dsimp only [stepsRun, eSt, Equiv.coe_fn_mk]
            rw [hw_split, List.cons_append, List.cons_append]
            constructor
            · intro h
              have hc : (f 0).1 = c0 := List.cons.inj h |>.1
              have htail : List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (f 0) S U).2.2.1 ++
                  (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem (fun i => f i.succ) _ _).2.2.1 =
                  List.ofFn u0 ++ w_rest := List.cons.inj h |>.2
              have hlen1 : (List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (f 0) S U).2.2.1).length =
                  (List.ofFn u0).length := by simp [dm, em]
              obtain ⟨hu_l, hwr⟩ := List.append_inj htail hlen1
              refine ⟨hc, ?_, hwr⟩
              funext i
              have := congrArg (fun l => l[i.1]?) hu_l
              exact (by simpa [dm, em] using this : i.1 < dm ∧ _).2
            · rintro ⟨hc, hu, hwr⟩
              rw [hc, hu, hwr]
          by_cases h : (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (rem + 1) f S U).2.2.1 = w
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (mt hiff.mpr h)]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro sa0 _
          apply Finset.sum_congr rfl; intro Y_rem _
          apply Finset.sum_congr rfl; intro sr _
          ring
      dsimp only
      rw [hrewrite, hprob_split]
      -- Now evaluate step 0: for fixed `(sa0, Y_rem)`, split by whether step 0 is good & `c0 = true`
      set F := freshRedSet D.χ₀ S U
      -- Helper: for any fixed `(S1, U1, u0)` with `U_old ⊆ U1`, integrating `1[stepsRun = w_rest]`
      -- across `detRun` on `List.ofFn u0` gives `wordProbAlpha w_rest`!
      have hdet_rest : ∀ (S1 U1 : Finset (Fin n)) (Y_bg1 : D.R_fresh → Fin n), D.U_old ⊆ U1 →
          (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))).expect
            (fun Y_rem1 =>
              P_sr.expect (fun sr =>
                let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 Y_rem1)
                let r := detRun A D.χ₀ S1 U1 (List.ofFn u0)
                if (stepsRun D A rem sr r.1 r.2).2.2.1 = w_rest then (1 : ℝ) else 0)) =
            wordProbAlpha alphaTilt w_rest := by
        intro S1 U1 Y_bg1 hU1
        apply detRun_expect_const D (wordProbAlpha alphaTilt w_rest)
          (fun S' U' Y' => P_sr.expect (fun sr =>
            if (stepsRun D (patchDFA D.A₀ D.R_fresh Y') rem sr S' U').2.2.1 = w_rest then (1 : ℝ) else 0))
        · intro S' U' Y_bg' hU'
          have hih := ih S' U' Y_bg' w_rest hU' hw_rest_len
          dsimp only at hih
          rw [FinProb.prob_eq_expect_indicator] at hih
          unfold FinProb.expect at hih ⊢
          rw [Fintype.sum_prod_type] at hih
          simp_rw [Finset.mul_sum]
          simpa [FinProb.prod, mul_assoc] using hih
        · exact hU1
      -- Helper: for fixed `c0 = sa0.1`, first peel off `c0` from `P_sa`
      have hPeelC : ∀ g : StepAux n δ₀ em → ℝ,
          P_sa.expect (fun sa0 => if sa0.1 = c0 then g sa0 else 0) =
            (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
              ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
                (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))).expect (fun p => g (c0, p)) := by
        intro g
        unfold P_sa stepAuxProb FinProb.expect
        rw [Fintype.sum_prod_type]
        have hsum : ∑ b : Bool, ∑ p : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
            (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight b *
              ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
                (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))).weight p *
              (if b = c0 then g (b, p) else 0) =
            ∑ p : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
              (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
                ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
                  (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))).weight p * g (c0, p) := by
          rw [Finset.sum_eq_single c0]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ c0) h
        exact hsum.trans (by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring)
      have hfactor_c : ∀ sa0 : StepAux n δ₀ em,
          P_Y.expect (fun Y_rem => P_sr.expect (fun sr =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
            let res1 := localOneStep D A sa0 S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if sa0.1 = c0 ∧ res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)) =
          if sa0.1 = c0 then
            P_Y.expect (fun Y_rem => P_sr.expect (fun sr =>
              let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0))
          else 0 := by
        intro sa0
        by_cases hc : sa0.1 = c0
        · simp [hc]
        · simp [hc, FinProb.expect]
      simp_rw [hfactor_c]
      rw [hPeelC]
      rw [mul_assoc]
      congr 1
      -- Now evaluate the inner expectation over `(u_ind, seed)` and `Y_rem` at fixed `c0`
      by_cases hgood_cond : sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ F.card ∧ c0 = true
      · -- Good step with `c0 = true`!
        set U1 : Finset (Fin n) := U ∪ S.filter (fun v => D.χ₀ v = false)
        have hU_sub : U ⊆ U1 := Finset.subset_union_left
        have hU1_old : D.U_old ⊆ U1 := Finset.Subset.trans hUold hU_sub
        let F' : Fin rm → Fin n := firstKFinset F rm hgood_cond.2.1
        have hF'_inj : Function.Injective F' := firstKFinset_injective F rm hgood_cond.2.1
        have hF'_mem : ∀ i, F' i ∈ D.R_fresh ∧ F' i ∉ U ∧ F' i ∈ U1 := by
          intro i
          have hmem := firstKFinset_mem F rm hgood_cond.2.1 i
          simp only [F, freshRedSet, Finset.mem_filter] at hmem
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.1, fun hu => hmem.2.2 (hUold hu)⟩,
            hmem.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1⟩)⟩
        -- Split `Y_rem` on `{v // v.1 ∉ U}` into `U1 \ U` and `∉ U1`
        obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
          pi_uniform_split_pred (α := {v : D.R_fresh // v.1 ∉ U}) (n := n) (fun v => v.1.1 ∈ U1)
        let P_d := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} =>
          FinProb.uniform (Ω := Fin n))
        let P_r := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U1} =>
          FinProb.uniform (Ω := Fin n))
        let eRest : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U1} ≃ {v : D.R_fresh // v.1 ∉ U1} :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU_sub h)⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let eFun : ({v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U1} → Fin n) ≃
            ({v : D.R_fresh // v.1 ∉ U1} → Fin n) :=
          Equiv.arrowCongr eRest (Equiv.refl (Fin n))
        let P_us := (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
          (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
        -- For each `yd`, `Y'` and `S1` are completely determined!
        have hstep_good : ∀ (us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm))
            (yd : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} → Fin n),
            let Y_bg1 : D.R_fresh → Fin n := fun v =>
              if hv : v.1 ∉ U then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
            let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
            let u_chosen : Fin dm → Bool :=
              if hhit : mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
                  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u)) then
                Classical.choose hhit.2
              else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2
            P_r.expect (fun yr => P_sr.expect (fun sr =>
              let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)) =
              (if u_chosen = u0 then wordProbAlpha alphaTilt w_rest else 0) := by
          intro us yd
          dsimp only
          set Y_bg1 : D.R_fresh → Fin n := fun v =>
            if hv : v.1 ∉ U then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
          set Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
          set u_chosen : Fin dm → Bool :=
            if hhit : mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
                ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                  ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                   (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u)) then
              Classical.choose hhit.2
            else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2
          have hres1_eq : ∀ yr,
              let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))
              let res1 := localOneStep D A (c0, us) S U
              res1.2.2.1 = u_chosen ∧
              (res1.1, res1.2.1) = detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen) := by
            intro yr
            set Y_full := overrideY U Y_bg (eU.symm (yd, yr))
            set A := patchDFA D.A₀ D.R_fresh Y_full
            have hboA : blueObs A D.χ₀ = blueObs D.A₀ D.χ₀ := patchDFA_blueObs D Y_full
            have hbgA := blueGraph_congr_blueObs hboA
            have hgoodA : goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧ sEpoch n δ₀ em < (S.card : ℝ) ∧
                rm ≤ F.card ∧ c0 = true :=
              ⟨hbgA.2.2.2.2.2 (D_max n δ₀) |>.mpr D.hblue, hgood_cond⟩
            have hYA : (fun i : Fin rm => A true (F' i)) = Y' := by
              funext i
              simp only [A, patchDFA, Bool.true_eq_false, ↓reduceIte, (hF'_mem i).1, ↓reduceDIte,
                Y_full, overrideY, (hF'_mem i).2.1]
              exact heU1 yd yr ⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩ (hF'_mem i).2.2
            have hu_eq : (localOneStep D A (c0, us) S U).2.2.1 = u_chosen := by
              have hYA_pt : ∀ i : Fin rm, A true (F' i) = Y' i := fun i => congrFun hYA i
              unfold localOneStep
              dsimp only
              rw [dif_pos hgoodA]
              dsimp only [u_chosen]
              have hhit_iff_A :
                  (mergePairCount A D.χ₀ dm (fun i => A true (firstKFinset F rm hgoodA.2.2.1 i)) = 1 ∧
                    ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                      ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
                       (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u))) ↔
                  (mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
                    ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u))) := by
                have hF'_eq : firstKFinset F rm hgoodA.2.2.1 = F' := rfl
                rw [hF'_eq, hYA, hbgA.2.2.2.2.1]
                simp_rw [hYA_pt, hbgA.2.2.2.1]
              by_cases hhit : mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
                  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u))
              · have hhitA := hhit_iff_A.mpr hhit
                rw [dif_pos hhitA, dif_pos hhit]
                dsimp only
                have hF'_eq : firstKFinset F rm hgoodA.2.2.1 = F' := rfl
                have hpred_eq :
                    (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                      ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
                       (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u))) =
                    (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u))) := by
                  funext u
                  exact propext (by rw [hF'_eq]; simp_rw [hYA_pt, hbgA.2.2.2.1])
                have hcc : ∀ (P₁ P₂ : (Fin dm → Bool) → Prop) (hP : P₁ = P₂)
                    (h₁ : ∃ u, P₁ u) (h₂ : ∃ u, P₂ u), Classical.choose h₁ = Classical.choose h₂ := by
                  intro P₁ P₂ hP h₁ h₂; subst hP; rfl
                exact hcc _ _ hpred_eq hhitA.2 hhit.2
              · have hnhitA := mt hhit_iff_A.mp hhit
                rw [dif_neg hnhitA, dif_neg hhit]
                dsimp only
                rw [hboA]
            have hY_eq : Y_full = overrideY U1 Y_bg1 (eFun yr) := by
              funext v
              by_cases hv : v.1 ∉ U
              · by_cases hv' : v.1 ∈ U1
                · simp only [Y_full, overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
                  exact heU1 yd yr ⟨v, hv⟩ hv'
                · simp only [Y_full, overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun,
                    Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, eRest]
                  exact heU2 yd yr ⟨v, hv⟩ hv'
              · have hv' : v.1 ∈ U1 := hU_sub (not_not.mp hv)
                simp [Y_full, overrideY, hv, hv', Y_bg1]
            have hS1_eq : S.image (A c0) = S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true) := by
              rw [hgood_cond.2.2]
              apply Finset.image_congr; intro x hx
              rw [show A = patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr)) by simp [A, hY_eq]]
              simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
              split_ifs with hxR
              · have hxU1 : x ∈ U1 :=
                  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
                simp [overrideY, hxU1]
              · rfl
            have hdet := (localOneStep_winners_spec D A (c0, us) S U hUold).1
            refine ⟨hu_eq, ?_⟩
            rw [hdet, hu_eq]
            simp only [detRun]
            rw [hS1_eq, hgood_cond.2.2]
            simp only [↓reduceIte]
            have hA_eq : A = patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr)) := by
              simp [A, hY_eq]
            rw [hA_eq]
          by_cases huc : u_chosen = u0
          · rw [if_pos huc]
            have hrew : ∀ yr, P_sr.expect (fun sr =>
                let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0) =
                P_sr.expect (fun sr =>
                  let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
                  let r := detRun A D.χ₀ (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u0)
                  if (stepsRun D A rem sr r.1 r.2).2.2.1 = w_rest then (1 : ℝ) else 0) := by
              intro yr
              obtain ⟨hu1, hd1⟩ := hres1_eq yr
              have hY_eq : overrideY U Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
                funext v
                by_cases hv : v.1 ∉ U
                · by_cases hv' : v.1 ∈ U1
                  · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
                    exact heU1 yd yr ⟨v, hv⟩ hv'
                  · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun,
                      Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, eRest]
                    exact heU2 yd yr ⟨v, hv⟩ hv'
                · have hv' : v.1 ∈ U1 := hU_sub (not_not.mp hv)
                  simp [overrideY, hv, hv', Y_bg1]
              have hS1' : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1 =
                  (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
                    (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)).1 :=
                congrArg Prod.fst hd1
              have hU1' : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1 =
                  (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
                    (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)).2 :=
                congrArg Prod.snd hd1
              dsimp only
              rw [hu1, hS1', hU1', huc, hY_eq]
              simp
            simp_rw [hrew]
            have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U1} =
                Fintype.card {v : D.R_fresh // v.1 ∉ U1} := Fintype.card_congr eRest
            have hPr_eq : ∀ G : ({v : D.R_fresh // v.1 ∉ U1} → Fin n) → ℝ,
                P_r.expect (fun yr => G (eFun yr)) =
                (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))).expect G := by
              intro G; unfold FinProb.expect
              refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => eFun.injective h)
                (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
              intro yr _; congr 1
              simp [P_r, FinProb.pi, FinProb.uniform, hcard_eq]
            exact (hPr_eq (fun y' => P_sr.expect (fun sr =>
              let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 y')
              let r := detRun A D.χ₀ (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u0)
              if (stepsRun D A rem sr r.1 r.2).2.2.1 = w_rest then (1 : ℝ) else 0))).trans
              (hdet_rest (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 Y_bg1 hU1_old)
          · rw [if_neg huc]
            have hzero : ∀ yr, P_sr.expect (fun sr =>
                let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0) = 0 := by
              intro yr
              obtain ⟨hu1, _⟩ := hres1_eq yr
              simp [hu1, huc, FinProb.expect]
            simp_rw [hzero]; simp [FinProb.expect]
        -- Reindex `P_Y` via `eU`, apply `hstep_good`, and compute `P(u_chosen = u0) = wordProbAlpha u0`
        have hreidx_Y : ∀ us, P_Y.expect (fun Y_rem => P_sr.expect (fun sr =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
            let res1 := localOneStep D A (c0, us) S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)) =
            P_d.expect (fun yd => P_r.expect (fun yr => P_sr.expect (fun sr =>
              let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0))) := by
          intro us
          set G : ({v : D.R_fresh // v.1 ∉ U} → Fin n) → ℝ := fun Y_rem => P_sr.expect (fun sr =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
            let res1 := localOneStep D A (c0, us) S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)
          unfold FinProb.expect
          dsimp only
          have hrhs : ∑ yd, P_d.weight yd * ∑ yr, P_r.weight yr * G (eU.symm (yd, yr)) =
              ∑ p ∈ (Finset.univ : Finset _) ×ˢ (Finset.univ : Finset _),
                P_d.weight p.1 * (P_r.weight p.2 * G (eU.symm p)) := by
            simp_rw [Finset.mul_sum]; exact (Finset.sum_product' _ _ _).symm
          change ∑ ω, P_Y.weight ω * G ω = ∑ yd, P_d.weight yd * ∑ yr, P_r.weight yr * G (eU.symm (yd, yr))
          rw [hrhs]
          refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eU.injective h)
            (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
          intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
        simp_rw [hreidx_Y, hstep_good]
        -- Factor out `wordProbAlpha alphaTilt w_rest` and integrate `(if u_chosen = u0 then 1 else 0)` over `(us, yd)`
        let idxF' : Fin rm → {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} :=
          fun i => ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
        have hidxF'_inj : Function.Injective idxF' := by
          intro i j hij
          exact hF'_inj (congrArg (fun x => x.1.1.1) hij)
        -- Marginals of `P_d` on `idxF'` are `P_rm := FinProb.pi (fun _ : Fin rm => uniform)`
        let P_rm := FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n))
        have hmarg : ∀ G : (Fin rm → Fin n) → ℝ,
            P_d.expect (fun yd => G (fun i => yd (idxF' i))) = P_rm.expect G := by
          intro G
          let V_img : Finset {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} := Finset.univ.image idxF'
          obtain ⟨eF, heF0, _, _, _, heFw⟩ :=
            pi_uniform_split_pred (α := {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1}) (n := n)
              (fun v => v ∈ V_img)
          let eFin : Fin rm ≃ {v : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} :=
            { toFun := fun i => ⟨idxF' i, Finset.mem_image_of_mem idxF' (Finset.mem_univ i)⟩
              invFun := fun v => Classical.choose (Finset.mem_image.mp v.2)
              left_inv := fun i =>
                hidxF'_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem idxF' (Finset.mem_univ i)))).2
              right_inv := fun v => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
          let eFfun : ({v : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} → Fin n) ≃
              (Fin rm → Fin n) := Equiv.arrowCongr eFin.symm (Equiv.refl (Fin n))
          have hcardF : Fintype.card {v : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} = rm := by
            rw [← Fintype.card_congr eFin, Fintype.card_fin]
          unfold FinProb.expect
          trans (∑ y1 : {v : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} → Fin n,
            ∑ y2 : {v : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} // v ∉ V_img} → Fin n,
              (FinProb.pi (fun _ => FinProb.uniform (Ω := Fin n))).weight y1 *
              (FinProb.pi (fun _ => FinProb.uniform (Ω := Fin n))).weight y2 * G (eFfun y1))
          · rw [← Finset.sum_product']
            refine Finset.sum_bij (fun yd _ => eF yd)
              (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => eF.injective h)
              (fun p _ => ⟨eF.symm p, Finset.mem_univ _, eF.apply_symm_apply p⟩) ?_
            intro yd _
            dsimp only
            rw [heFw yd]
            have hGeq : (fun i => yd (idxF' i)) = eFfun (eF yd).1 := by
              funext i
              dsimp only [eFfun, Equiv.arrowCongr, Equiv.coe_fn_mk, Equiv.refl_apply, eFin]
              exact (heF0 yd ⟨idxF' i, Finset.mem_image_of_mem idxF' (Finset.mem_univ i)⟩).symm
            rw [hGeq]
            simp [FinProb.pi, FinProb.uniform]
          · trans (∑ y1 : {v : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} → Fin n,
              (FinProb.pi (fun _ => FinProb.uniform (Ω := Fin n))).weight y1 * G (eFfun y1))
            · apply Finset.sum_congr rfl; intro y1 _
              simp_rw [mul_assoc, ← Finset.mul_sum]
              congr 1
              rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
            · refine Finset.sum_bij (fun y1 _ => eFfun y1) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => eFfun.injective h)
                (fun Y' _ => ⟨eFfun.symm Y', Finset.mem_univ _, eFfun.apply_symm_apply Y'⟩) ?_
              intro y1 _
              have hw1 : (FinProb.pi (fun _ : {v : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} // v ∈ V_img} =>
                  FinProb.uniform (Ω := Fin n))).weight y1 = P_rm.weight (eFfun y1) := by
                have hVc : V_img.card = rm := (Fintype.card_coe V_img).symm.trans hcardF
                simp [P_rm, FinProb.pi, FinProb.uniform, hVc]
              rw [hw1]
        have hstep_prob :
            P_us.expect (fun us => P_d.expect (fun yd =>
              if (if hhit : mergePairCount D.A₀ D.χ₀ dm (fun i => yd (idxF' i)) = 1 ∧
                    ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                      ((yd (idxF' i) < yd (idxF' j) ∧ (yd (idxF' i), yd (idxF' j)) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                       (yd (idxF' j) < yd (idxF' i) ∧ (yd (idxF' j), yd (idxF' i)) ∈ minLexCell D.A₀ D.χ₀ u)) then
                  Classical.choose hhit.2
                else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0)) =
            wordProbAlpha alphaTilt (List.ofFn u0) * wordProbAlpha alphaTilt w_rest := by
          let HitPred : (Fin rm → Fin n) → Prop := fun Y' =>
            mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
            ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
              ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
               (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u))
          let HitU : (Fin rm → Fin n) → Prop := fun Y' =>
            mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
            ∃ i j : Fin rm, i < j ∧
              ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u0) ∨
               (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u0))
          have hmarg_us : ∀ us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
              P_d.expect (fun yd =>
                if (if hhit : HitPred (fun i => yd (idxF' i)) then Classical.choose hhit.2
                    else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0) =
              P_rm.expect (fun Y' =>
                if (if hhit : HitPred Y' then Classical.choose hhit.2
                    else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0) :=
            fun us => hmarg (fun Y' =>
              if (if hhit : HitPred Y' then Classical.choose hhit.2
                  else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0)
          change P_us.expect (fun us => P_d.expect (fun yd =>
            if (if hhit : HitPred (fun i => yd (idxF' i)) then Classical.choose hhit.2
                else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2) = u0 then wordProbAlpha alphaTilt w_rest else 0)) = _
          simp_rw [hmarg_us]
          have hprops := prunedBlue_props_of_goodBlueEvent D.hblue hdm1 hdm2
          have hhit_iff : ∀ Y', (∃ h : HitPred Y', Classical.choose h.2 = u0) ↔ HitU Y' := by
            intro Y'
            constructor
            · rintro ⟨h, hu⟩
              refine ⟨h.1, ?_⟩
              rw [← hu]
              exact Classical.choose_spec h.2
            · intro hu
              have hp : HitPred Y' := ⟨hu.1, u0, hu.2⟩
              refine ⟨hp, ?_⟩
              -- Unique cell in `minLexCell` since `mergePairCount = 1`
              rcases Classical.choose_spec hp.2 with ⟨i1, j1, hij1, he1⟩
              rcases hu.2 with ⟨i2, j2, hij2, he2⟩
              -- Both `(i1, j1)` and `(i2, j2)` are in the singleton matching-pair set
              have hmem1 : (i1, j1) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.A₀ D.χ₀ dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.A₀ D.χ₀ dm))) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he1 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
                · exact ⟨hij1, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
                · exact ⟨hij1, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
              have hmem2 : (i2, j2) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.A₀ D.χ₀ dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.A₀ D.χ₀ dm))) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he2 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
                · exact ⟨hij2, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
                · exact ⟨hij2, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
              have hcard_le1 : (Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.A₀ D.χ₀ dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.A₀ D.χ₀ dm)))).card ≤ 1 := by
                have h1 := hu.1
                unfold mergePairCount at h1
                exact le_of_eq (by convert h1)
              have heq_p : (i1, j1) = (i2, j2) :=
                Finset.card_le_one.mp hcard_le1 (i1, j1) hmem1 (i2, j2) hmem2
              have hi : i1 = i2 := congrArg Prod.fst heq_p
              have hj : j1 = j2 := congrArg Prod.snd heq_p
              subst hi; subst hj
              rcases he1 with ⟨hlt1, hm1⟩ | ⟨hlt1, hm1⟩ <;> rcases he2 with ⟨hlt2, hm2⟩ | ⟨hlt2, hm2⟩
              · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
                  ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
              · exact absurd hlt2 (not_lt_of_gt hlt1)
              · exact absurd hlt2 (not_lt_of_gt hlt1)
              · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
                  ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
          -- Swap `P_us` and `P_rm`
          have hswap : P_us.expect (fun us => P_rm.expect (fun Y' =>
              if (if hhit : HitPred Y' then Classical.choose hhit.2 else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2) = u0
              then wordProbAlpha alphaTilt w_rest else 0)) =
              P_rm.expect (fun Y' => P_us.expect (fun us =>
                if (if hhit : HitPred Y' then Classical.choose hhit.2 else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2) = u0
                then wordProbAlpha alphaTilt w_rest else 0)) := by
            unfold FinProb.expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro Y' _; apply Finset.sum_congr rfl; intro us _; ring
          rw [hswap]
          have hinner_us : ∀ Y', P_us.expect (fun us =>
              if (if hhit : HitPred Y' then Classical.choose hhit.2 else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2) = u0
              then wordProbAlpha alphaTilt w_rest else 0) =
              ((if HitU Y' then (1 : ℝ) else 0) +
               (if ¬ HitPred Y' then qMiss D.A₀ D.χ₀ rm u0 else 0)) * wordProbAlpha alphaTilt w_rest := by
            intro Y'
            by_cases hhp : HitPred Y'
            · simp only [hhp, ↓reduceDIte, not_true_eq_false, ↓reduceIte, add_zero]
              by_cases hcu : Classical.choose hhp.2 = u0
              · have hhu : HitU Y' := (hhit_iff Y').mp ⟨hhp, hcu⟩
                simp [hcu, hhu, P_us.expect_const]
              · have hnhu : ¬ HitU Y' := fun h => hcu ((hhit_iff Y').mpr h).choose_spec
                simp [hcu, hnhu, P_us.expect_const]
            · have hnhu : ¬ HitU Y' := fun h => hhp ⟨h.1, u0, h.2⟩
              simp only [hhp, ↓reduceDIte, hnhu, ↓reduceIte, not_false_eq_true, zero_add]
              have hmiss_p : P_us.expect (fun us =>
                  if sampleMiss (blueObs D.A₀ D.χ₀) rm us.2 = u0 then wordProbAlpha alphaTilt w_rest else 0) =
                  qMiss D.A₀ D.χ₀ rm u0 * wordProbAlpha alphaTilt w_rest := by
                have hq := qMiss_prob_sampleMiss D.hblue hdm1 hdm2 hrm4 hbeta u0
                rw [FinProb.prob_eq_expect_indicator] at hq
                have hprod := FinProb.expect_prod_eq_mul
                  (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
                  (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
                  (fun _ => (1 : ℝ))
                  (fun s => if sampleMiss (blueObs D.A₀ D.χ₀) rm s = u0 then (1 : ℝ) else 0)
                simp only [one_mul, FinProb.expect_const] at hprod
                have h2 : (fun us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm) =>
                    if sampleMiss (blueObs D.A₀ D.χ₀) rm us.2 = u0 then wordProbAlpha alphaTilt w_rest else 0) =
                    (fun us => wordProbAlpha alphaTilt w_rest *
                      (if sampleMiss (blueObs D.A₀ D.χ₀) rm us.2 = u0 then (1 : ℝ) else 0)) := by
                  funext us; split_ifs <;> ring
                rw [h2, FinProb.expect_const_mul, hprod, mul_comm]
                congr 1
                rw [← hq]
                congr 1; funext s; split_ifs <;> rfl
              exact hmiss_p
          simp_rw [hinner_us]
          rw [show (fun Y' => ((if HitU Y' then (1 : ℝ) else 0) +
              (if ¬ HitPred Y' then qMiss D.A₀ D.χ₀ rm u0 else 0)) * wordProbAlpha alphaTilt w_rest) =
              (fun Y' => wordProbAlpha alphaTilt w_rest *
                ((if HitU Y' then (1 : ℝ) else 0) +
                 (if ¬ HitPred Y' then qMiss D.A₀ D.χ₀ rm u0 else 0))) by funext Y'; ring]
          rw [FinProb.expect_const_mul, FinProb.expect_add, mul_comm]
          congr 1
          have h1 : P_rm.expect (fun Y' => if HitU Y' then (1 : ℝ) else 0) = qMerge D.A₀ D.χ₀ rm u0 := by
            trans (P_rm.prob HitU)
            · rw [FinProb.prob_eq_expect_indicator]; congr 1; funext Y'; split_ifs <;> rfl
            · rfl
          have h2 : P_rm.expect (fun Y' => if ¬ HitPred Y' then qMiss D.A₀ D.χ₀ rm u0 else 0) =
              (1 - totalMergeProb D.A₀ D.χ₀ dm rm) * qMiss D.A₀ D.χ₀ rm u0 := by
            have h3 : (fun Y' => if ¬ HitPred Y' then qMiss D.A₀ D.χ₀ rm u0 else 0) =
                (fun Y' => qMiss D.A₀ D.χ₀ rm u0 * (if ¬ HitPred Y' then (1 : ℝ) else 0)) := by
              funext Y'; split_ifs <;> ring
            have h4 : P_rm.expect (fun Y' => if ¬ HitPred Y' then (1 : ℝ) else 0) = P_rm.prob (fun Y' => ¬ HitPred Y') := by
              rw [FinProb.prob_eq_expect_indicator]; congr 1; funext Y'; split_ifs <;> rfl
            rw [h3, FinProb.expect_const_mul, h4, FinProb.prob_not, mul_comm]
            congr 2
            -- `P_rm.prob HitPred = ∑ u, qMerge u = totalMergeProb`
            unfold totalMergeProb
            have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin dm → Bool))
                (fun u => Finset.univ.filter (fun Y' : Fin rm → Fin n =>
                  mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
                  ∃ i j : Fin rm, i < j ∧
                    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u)))) := by
              intro u₁ _ u₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro Y' h1' h2'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
              rcases h1'.2 with ⟨i1, j1, hij1, he1⟩
              rcases h2'.2 with ⟨i2, j2, hij2, he2⟩
              have hmem1 : (i1, j1) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.A₀ D.χ₀ dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.A₀ D.χ₀ dm))) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he1 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
                · exact ⟨hij1, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
                · exact ⟨hij1, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
              have hmem2 : (i2, j2) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.A₀ D.χ₀ dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.A₀ D.χ₀ dm))) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases he2 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
                · exact ⟨hij2, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
                · exact ⟨hij2, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
              have hcard_le1' : (Finset.univ.filter (fun p : Fin rm × Fin rm =>
                  p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
                  ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.A₀ D.χ₀ dm) ∨
                   (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.A₀ D.χ₀ dm)))).card ≤ 1 := by
                have h1 := h1'.1
                unfold mergePairCount at h1
                exact le_of_eq (by convert h1)
              have heq_p := Finset.card_le_one.mp hcard_le1' (i1, j1) hmem1 (i2, j2) hmem2
              have hi : i1 = i2 := congrArg Prod.fst heq_p
              have hj : j1 = j2 := congrArg Prod.snd heq_p
              subst hi; subst hj
              apply hne
              rcases he1 with ⟨hlt1, hm1⟩ | ⟨hlt1, hm1⟩ <;> rcases he2 with ⟨hlt2, hm2⟩ | ⟨hlt2, hm2⟩
              · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
                  ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
              · exact absurd hlt2 (not_lt_of_gt hlt1)
              · exact absurd hlt2 (not_lt_of_gt hlt1)
              · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
                  ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
            have hbiU : Finset.univ.filter HitPred =
                (Finset.univ : Finset (Fin dm → Bool)).biUnion (fun u : Fin dm → Bool =>
                  Finset.univ.filter (fun Y' : Fin rm → Fin n =>
                    mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
                    ∃ i j : Fin rm, i < j ∧
                      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u)))) := by
              ext Y'; simp [HitPred]
            unfold FinProb.prob qMerge
            trans (∑ Y' ∈ Finset.univ.filter HitPred, P_rm.weight Y')
            · apply Finset.sum_congr _ (fun _ _ => rfl); ext Y'; simp
            rw [hbiU, Finset.sum_biUnion (fun a _ b _ h => hdisj (Set.mem_univ a) (Set.mem_univ b) h)]
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext Y'; simp
          rw [h1, h2]
          unfold qMiss
          have hM_lt : totalMergeProb D.A₀ D.χ₀ dm rm < 1 :=
            lt_of_le_of_lt (lemma6_1_merge_rate D.hblue hdm1 hdm2 hrm4 hbeta).2.1 M_ub_lt_one
          have h1mM_ne : 1 - totalMergeProb D.A₀ D.χ₀ dm rm ≠ 0 := by linarith only [hM_lt]
          field_simp [h1mM_ne]; ring
        exact hstep_prob
      · -- Not a good `b`-step: `u_chosen = us.1` independently of `Y`!
        let P_us := (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
          (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
        have hstep_ng : ∀ us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
            P_Y.expect (fun Y_rem => P_sr.expect (fun sr =>
              let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0)) =
            if us.1 = u0 then wordProbAlpha alphaTilt w_rest else 0 := by
          intro us
          have hres1_ng : ∀ Y_rem,
              let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
              let res1 := localOneStep D A (c0, us) S U
              res1.2.2.1 = us.1 ∧
              (res1.1, res1.2.1) = detRun A D.χ₀ S U (c0 :: List.ofFn us.1) := by
            intro Y_rem
            set A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
            have hngA : ¬ (goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧ sEpoch n δ₀ em < (S.card : ℝ) ∧
                rm ≤ F.card ∧ c0 = true) := fun h => hgood_cond h.2
            refine ⟨?_, (localOneStep_winners_spec D A (c0, us) S U hUold).1 |> fun h => ?_⟩
            · unfold localOneStep; dsimp only; rw [dif_neg hngA]
            · unfold localOneStep at h ⊢; dsimp only at h ⊢; rw [dif_neg hngA] at h ⊢; exact h
          by_cases hu : us.1 = u0
          · rw [if_pos hu]
            have hrew : ∀ Y_rem, P_sr.expect (fun sr =>
                let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0) =
                P_sr.expect (fun sr =>
                  let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
                  let r := detRun A D.χ₀ S U (c0 :: List.ofFn u0)
                  if (stepsRun D A rem sr r.1 r.2).2.2.1 = w_rest then (1 : ℝ) else 0) := by
              intro Y_rem
              obtain ⟨hu1, hd1⟩ := hres1_ng Y_rem
              have hS1' : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (c0, us) S U).1 =
                  (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ S U (c0 :: List.ofFn us.1)).1 :=
                congrArg Prod.fst hd1
              have hU1' : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (c0, us) S U).2.1 =
                  (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ S U (c0 :: List.ofFn us.1)).2 :=
                congrArg Prod.snd hd1
              dsimp only
              rw [hu1, hu, hS1', hU1']
              simp [hu]
            simp_rw [hrew]
            apply detRun_expect_const D (wordProbAlpha alphaTilt w_rest)
              (fun S' U' Y' => P_sr.expect (fun sr =>
                if (stepsRun D (patchDFA D.A₀ D.R_fresh Y') rem sr S' U').2.2.1 = w_rest then (1 : ℝ) else 0))
            · intro S' U' Y_bg' hU'
              have hih := ih S' U' Y_bg' w_rest hU' hw_rest_len
              dsimp only at hih
              rw [FinProb.prob_eq_expect_indicator] at hih
              unfold FinProb.expect at hih ⊢
              rw [Fintype.sum_prod_type] at hih
              simp_rw [Finset.mul_sum]
              simpa [FinProb.prod, mul_assoc] using hih
            · exact hUold
          · rw [if_neg hu]
            have hzero : ∀ Y_rem, P_sr.expect (fun sr =>
                let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest then (1 : ℝ) else 0) = 0 := by
              intro Y_rem
              obtain ⟨hu1, _⟩ := hres1_ng Y_rem
              simp [hu1, hu, FinProb.expect]
            simp_rw [hzero]; simp [FinProb.expect]
        simp_rw [hstep_ng]
        unfold FinProb.expect
        rw [Fintype.sum_prod_type]
        simp_rw [FinProb.prod]
        trans (∑ s : Fin (missSamplerDenom n dm rm),
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).weight u0 *
          (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).weight s *
          wordProbAlpha alphaTilt w_rest)
        · rw [Finset.sum_eq_single u0]
          · simp
          · intro u _ hu; simp [hu]
          · intro h; exact absurd (Finset.mem_univ u0) h
        · rw [← wordProbAlpha_eq_wordDist_weight u0]
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul, FinProb.sum_one, one_mul]


end SzykulaAvgReset
