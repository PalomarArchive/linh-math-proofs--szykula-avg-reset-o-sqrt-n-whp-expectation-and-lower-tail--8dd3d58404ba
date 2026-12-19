module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import PreimageAndCycles
public import Phase1Contraction
public import BlueGraph
public import WalkConcentration
public import MixingAndResolvent
public import Phase2Algorithm
public import Phase2Analysis
public import Phase3PairSync
public import CayleyForest
public import LowerTailForest

@[expose] public section

/-!
# Solution: Theorems A, B, and C for Uniformly Random Binary Automata

Assembles the modular proof of Theorems A, B, and C (Section 7) and derives the exact
target `SzykulaAvgReset.main_target`:
- **Theorem A (`theorem_A_finite_n`, `theorem_A`):** Base `n ≥ N₀ = 2^500` conditional
  upper tail `P(A ∈ S ∧ rt(A) > C₂^asym √n) ≤ 10⁶ / n⁴` via Phase 1 (`Phase1Contraction`),
  Phase 2 (`Phase2Analysis`), and Phase 3 (`Phase3PairSync`), plus deterministic `rt < n³`
  for `2 ≤ n < N₀`.
- **Theorem B (`theorem_B`):** Optimal `O(√n)` conditional expectation
  `E[rt(A) | A ∈ S] ≤ (C₂ + o(1)) √n` via `theorem_A_finite_n`, `resetThreshold_lt_cube`,
  and `P(A ∈ S) ≥ 1/2`.
- **Theorem C (`theorem_C_small`, `theorem_C`):** Exact-exponent `2π² / c₁²` small-scale
  lower-tail anti-concentration via `LowerTailForest` (Proposition 7.3(2)) and Phases 2–3,
  extended to all `c₁ > 0` by monotonicity of `condProbResetLe`.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Minimal-Context Numeric Helpers for `n ≥ N₀ = 2^500` -/

private lemma nat_ge_million_of_ge_N0 {n : ℕ} (hn : N0 ≤ n) : 1000000 ≤ n := by
  have h1 : 1000000 ≤ 2 ^ 20 := by norm_num
  have h2 : 2 ^ 20 ≤ 2 ^ 500 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  exact le_trans (le_trans h1 h2) hn

private lemma real_ge_billion_of_ge_N0 {n : ℕ} (hn : N0 ≤ n) : (1000000000 : ℝ) ≤ (n : ℝ) := by
  have h1 : (1000000000 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
  have h2 : (2 : ℝ) ^ (30 : ℕ) ≤ (2 : ℝ) ^ (500 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact le_trans (le_trans h1 h2) h3

private lemma three_pow_19_28_le_eps {x : ℝ} (hx : (2 : ℝ) ^ (500 : ℕ) ≤ x) :
    3 * x ^ ((19 : ℝ) / 28) ≤ (1 / 100 : ℝ) * epsRev * x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hpow : (3 : ℝ) / ((1 / 100 : ℝ) * epsRev) ≤ x ^ ((9 : ℝ) / 28) := by
    have h0 : (3 : ℝ) / ((1 / 100 : ℝ) * epsRev) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num [epsRev]
    have h1 : (2 : ℝ) ^ (30 : ℕ) ≤ (2 : ℝ) ^ (160 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (160 : ℕ) ≤ x ^ ((9 : ℝ) / 28) := by
      have ha : ((2 : ℝ) ^ (160 : ℕ)) = (2 : ℝ) ^ (160 : ℝ) := (Real.rpow_natCast 2 160).symm
      have hb : (2 : ℝ) ^ (160 : ℝ) ≤ (2 : ℝ) ^ ((500 : ℝ) * ((9 : ℝ) / 28)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hc : (2 : ℝ) ^ ((500 : ℝ) * ((9 : ℝ) / 28)) =
          ((2 : ℝ) ^ (500 : ℕ)) ^ ((9 : ℝ) / 28) := by
        rw [Real.rpow_mul (by norm_num)]
        congr 1
        exact Real.rpow_natCast 2 500
      have hd : ((2 : ℝ) ^ (500 : ℕ)) ^ ((9 : ℝ) / 28) ≤ x ^ ((9 : ℝ) / 28) :=
        Real.rpow_le_rpow (by positivity) hx (by norm_num)
      linarith
    exact le_trans (le_trans h0 h1) h2
  have hsplit : x ^ ((19 : ℝ) / 28) * x ^ ((9 : ℝ) / 28) = x := by
    rw [← Real.rpow_add hx_pos]; norm_num
  have hcoef_pos : 0 < (1 / 100 : ℝ) * epsRev := by norm_num [epsRev]
  have h3 : 3 ≤ (1 / 100 : ℝ) * epsRev * x ^ ((9 : ℝ) / 28) := by
    rwa [div_le_iff₀ hcoef_pos, mul_comm] at hpow
  calc 3 * x ^ ((19 : ℝ) / 28)
      ≤ ((1 / 100 : ℝ) * epsRev * x ^ ((9 : ℝ) / 28)) * x ^ ((19 : ℝ) / 28) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx_pos.le _)
    _ = (1 / 100 : ℝ) * epsRev * (x ^ ((19 : ℝ) / 28) * x ^ ((9 : ℝ) / 28)) := by ring
    _ = (1 / 100 : ℝ) * epsRev * x := by rw [hsplit]

private lemma tail_budget_A_aux {x : ℝ} (hx : (1000000000 : ℝ) ≤ x) :
    2 / x ^ 5 + 4 * x ^ (-(9 : ℝ) / 2) + 600000 / x ^ 4 + 1 / x ^ 4 ≤ 1000000 / x ^ 4 := by
  have hx_pos : 0 < x := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  have hx5 : 0 < x ^ 5 := by positivity
  have h1 : 2 / x ^ 5 ≤ 100000 / x ^ 4 := by
    rw [div_le_div_iff₀ hx5 hx4]
    have hx5eq : x ^ 5 = x * x ^ 4 := by ring
    nlinarith
  have h2 : 4 * x ^ (-(9 : ℝ) / 2) ≤ 100000 / x ^ 4 := by
    have hneg : x ^ (-(9 : ℝ) / 2) = (x ^ ((9 : ℝ) / 2))⁻¹ := by
      rw [show (-(9 : ℝ) / 2) = -((9 : ℝ) / 2) by ring, Real.rpow_neg hx_pos.le]
    have hle : x ^ (4 : ℕ) ≤ x ^ ((9 : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hinv : (x ^ ((9 : ℝ) / 2))⁻¹ ≤ (x ^ (4 : ℕ))⁻¹ := inv_anti₀ hx4 hle
    have hnonneg : 0 ≤ (x ^ (4 : ℕ))⁻¹ := by positivity
    rw [hneg]
    calc 4 * (x ^ ((9 : ℝ) / 2))⁻¹ ≤ 4 * (x ^ (4 : ℕ))⁻¹ := by linarith
      _ ≤ 100000 * (x ^ (4 : ℕ))⁻¹ := by linarith
      _ = 100000 / x ^ 4 := (div_eq_mul_inv _ _).symm
  have hsum : 100000 / x ^ 4 + 100000 / x ^ 4 + 600000 / x ^ 4 + 1 / x ^ 4 ≤ 1000000 / x ^ 4 := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hx4.le
  linarith

private lemma tail_budget_compl_aux {x : ℝ} (hx : (1000000000 : ℝ) ≤ x) :
    600000 / x ^ 4 + 1000000 / x ^ 4 ≤ 1 / x := by
  have hx_pos : 0 < x := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  rw [← add_div, div_le_div_iff₀ hx4 hx_pos]
  have hsq : x ≤ x ^ 2 := by nlinarith
  have hcube : x ≤ x ^ 3 := by nlinarith
  have h4 : (1600000 : ℝ) * x ≤ x ^ 4 := by
    have h1 : (1600000 : ℝ) ≤ x ^ 3 := by linarith
    nlinarith
  linarith

private lemma tail_budget_sync_aux {x : ℝ} (hx : (1000000000 : ℝ) ≤ x) :
    2 / x + 600000 / x ^ 4 ≤ 1 / 2 := by
  have hx_pos : 0 < x := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  have ha : 2 / x ≤ 1 / 4 := by rw [div_le_div_iff₀ hx_pos (by norm_num)]; linarith
  have hb : 600000 / x ^ 4 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hx4 (by norm_num)]
    have hsq : x ≤ x ^ 2 := by nlinarith
    have h4 : x ≤ x ^ 4 := by nlinarith
    linarith
  linarith

private lemma tail_budget_C_aux {x : ℝ} (hx : (1000000000 : ℝ) ≤ x) :
    4 * x ^ (-(9 : ℝ) / 2) + 2 / x + 600000 / x ^ 4 ≤ 3 / x := by
  have hx_pos : 0 < x := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  have hne : x ≠ 0 := hx_pos.ne'
  have ha : 4 * x ^ (-(9 : ℝ) / 2) ≤ 1 / (2 * x) := by
    have hneg : x ^ (-(9 : ℝ) / 2) = (x ^ ((9 : ℝ) / 2))⁻¹ := by
      rw [show (-(9 : ℝ) / 2) = -((9 : ℝ) / 2) by ring, Real.rpow_neg hx_pos.le]
    have hle : 8 * x ≤ x ^ ((9 : ℝ) / 2) := by
      have h1 : x ^ (2 : ℕ) ≤ x ^ ((9 : ℝ) / 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : 8 * x ≤ x ^ (2 : ℕ) := by nlinarith
      linarith
    have hinv : (x ^ ((9 : ℝ) / 2))⁻¹ ≤ (8 * x)⁻¹ := inv_anti₀ (by positivity) hle
    have hlin : 4 * (8 * x)⁻¹ = 1 / (2 * x) := by field_simp [hne]; ring
    rw [hneg]; linarith
  have hb : 600000 / x ^ 4 ≤ 1 / (2 * x) := by
    rw [div_le_div_iff₀ hx4 (by positivity)]
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hcube : x ≤ x ^ 3 := by nlinarith
    have h4 : (1200000 : ℝ) * x ≤ x ^ 4 := by
      have : (1200000 : ℝ) ≤ x ^ 3 := by linarith
      nlinarith
    linarith
  have hcomb : 1 / (2 * x) + 2 / x + 1 / (2 * x) = 3 / x := by field_simp [hne]; ring
  linarith

private lemma C2_asym_add_one_le_C2 : C2_asym + 1 ≤ C2 := by
  unfold C2_asym C2
  have h1 : (250000 : ℝ) + 1 ≤ (2 : ℝ) ^ (18 : ℕ) := by norm_num
  have h2 : (2 : ℝ) ^ (18 : ℕ) ≤ (2 : ℝ) ^ (1250 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact le_trans h1 h2

private lemma applyWord_replicate_false {n : ℕ} (A A' : BinaryDFA n) (ha : A false = A' false) :
    ∀ (m : ℕ) (q : Fin n),
      applyWord A (List.replicate m false) q = applyWord A' (List.replicate m false) q
  | 0, _ => rfl
  | m + 1, q => by
      simp only [List.replicate_succ, applyWord_cons]
      rw [ha]
      exact applyWord_replicate_false A A' ha m (A' false q)

/-! ## Helper: Phase 3 Resetting from a Small Active Set `S_end` -/

/-- Deterministic Phase 3 assembly: if `A` is synchronizing, `S_end` is nonempty of size
`≤ s_end`, and either `pairSyncEvent n A` holds (when `¬ C_{≤ 3}`) or
`smallClosedReachEvent n A` holds (when `C_{≤ 3}`), then `S_end` resets within length
`≤ s_end · 18 log₂ n + 6`. -/
private lemma phase3_deterministic_reset {n : ℕ} {A : BinaryDFA n}
    (hSync : IsSynchronizing A)
    {S_end : Finset (Fin n)} (hSne : S_end.Nonempty)
    {s_end : ℝ} (hScard : (S_end.card : ℝ) ≤ s_end)
    (hP3 : (¬ hasSmallClosedSet 3 A → pairSyncEvent n A) ∧
           (hasSmallClosedSet 3 A → smallClosedReachEvent n A)) :
    ∃ w₃ : List Bool,
      (w₃.length : ℝ) ≤ s_end * (18 * log2Real n) + 6 ∧
      (imageSet A w₃ S_end).card = 1 := by
  have hlog : 0 ≤ 18 * log2Real n := by
    by_cases hn0 : n = 0
    · subst hn0; simp [log2Real]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact mul_nonneg (by norm_num) (div_nonneg h1 h2.le)
  let D := Nat.floor (18 * log2Real n)
  have hD_le : (D : ℝ) ≤ 18 * log2Real n := Nat.floor_le hlog
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hS0 : (0 : ℝ) ≤ s_end := le_trans (Nat.cast_nonneg _) hScard
  by_cases hC3 : hasSmallClosedSet 3 A
  · obtain ⟨T, hTne, hTcard, hTclosed, hreach⟩ := hP3.2 hC3
    have hreachD : ∀ x : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x ∈ T := by
      intro x; obtain ⟨w, hwlen, hwT⟩ := hreach x; exact ⟨w, Nat.le_floor hwlen, hwT⟩
    obtain ⟨w₃, hw₃len, hw₃card⟩ :=
      collapse_of_reach_small_closed A D hSync T hTne hTcard hTclosed hreachD S_end hSne
    refine ⟨w₃, ?_, hw₃card⟩
    have h1 : (w₃.length : ℝ) ≤ (S_end.card : ℝ) * (D : ℝ) + 6 := by exact_mod_cast hw₃len
    calc (w₃.length : ℝ) ≤ (S_end.card : ℝ) * (D : ℝ) + 6 := h1
      _ ≤ s_end * (D : ℝ) + 6 := by gcongr
      _ ≤ s_end * (18 * log2Real n) + 6 := by gcongr
  · have hpair := hP3.1 hC3
    have hpairD : ∀ x y : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x = applyWord A w y := by
      intro x y; obtain ⟨w, hwlen, hweq⟩ := hpair x y; exact ⟨w, Nat.le_floor hwlen, hweq⟩
    obtain ⟨w₃, hw₃len, hw₃card⟩ := collapse_of_all_pairs_merge A D hpairD S_end hSne
    refine ⟨w₃, ?_, hw₃card⟩
    have h1 : (w₃.length : ℝ) ≤ ((S_end.card - 1 : ℕ) : ℝ) * (D : ℝ) := by exact_mod_cast hw₃len
    have h2 : ((S_end.card - 1 : ℕ) : ℝ) ≤ (S_end.card : ℝ) := by exact_mod_cast Nat.sub_le _ _
    calc (w₃.length : ℝ) ≤ ((S_end.card - 1 : ℕ) : ℝ) * (D : ℝ) := h1
      _ ≤ (S_end.card : ℝ) * (D : ℝ) := by gcongr
      _ ≤ s_end * (D : ℝ) := by gcongr
      _ ≤ s_end * (18 * log2Real n) := by gcongr
      _ ≤ s_end * (18 * log2Real n) + 6 := by linarith

/-- Helper: `sEpoch n δ₀ (M_epochs n) * log2Real n ≤ δ₀ * √n` for `n ≥ N₀`. -/
private lemma sEpoch_M_mul_log2_le {n : ℕ} (hn : N0 ≤ n) {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) :
    sEpoch n δ₀ (M_epochs n) * log2Real n ≤ δ₀ * Real.sqrt n := by
  unfold sEpoch M_epochs
  have hlog500 : 500 ≤ log2Real n := log2Real_ge_500 hn
  have hlog_pos : 0 < log2Real n := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M := Nat.ceil (Real.log (log2Real n) / Real.log 2)
  have hceil : Real.log (log2Real n) / Real.log 2 ≤ (M : ℝ) := Nat.le_ceil _
  have hpow : log2Real n ≤ (2 : ℝ) ^ M := by
    have h1 : Real.log (log2Real n) ≤ Real.log 2 * (M : ℝ) := by
      have h' := (div_le_iff₀ hlog2_pos).mp hceil
      linarith
    have h2 : Real.exp (Real.log (log2Real n)) ≤ Real.exp (Real.log 2 * (M : ℝ)) :=
      Real.exp_le_exp.mpr h1
    rw [Real.exp_log hlog_pos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast] at h2
    exact h2
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hzpow : (2 : ℝ) ^ (-(M : ℤ)) = ((2 : ℝ) ^ M)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzpow]
  have hmul : ((2 : ℝ) ^ M)⁻¹ * log2Real n ≤ 1 := by
    rw [inv_mul_le_iff₀ hpow_pos, mul_one]
    exact hpow
  have hfac : 0 ≤ δ₀ * Real.sqrt n := mul_nonneg hδ0 (Real.sqrt_nonneg _)
  calc ((2 : ℝ) ^ M)⁻¹ * δ₀ * Real.sqrt n * log2Real n
      = (((2 : ℝ) ^ M)⁻¹ * log2Real n) * (δ₀ * Real.sqrt n) := by ring
    _ ≤ 1 * (δ₀ * Real.sqrt n) := mul_le_mul_of_nonneg_right hmul hfac
    _ = δ₀ * Real.sqrt n := one_mul _

/-! ## Theorem A: Finite-`n` Conditional Upper Tail & Uniform All-`n` Bound -/

/-- Theorem A (Finite-`n` Conditional Upper Tail): For all `n ≥ N₀ = 2^500`,
`P(A ∈ S ∧ rt(A) > C₂^asym √n) ≤ 10⁶ / n⁴`. -/
theorem theorem_A_finite_n (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    (dfaProb n).prob (fun A => IsSynchronizing A ∧ C2_asym * Real.sqrt n < (resetThreshold A : ℝ)) ≤
      1000000 / ((n : ℝ) ^ 4) := by
  have hn_big : (1000000000 : ℝ) ≤ (n : ℝ) := real_ge_billion_of_ge_N0 hn
  have hn1 : 1 ≤ n := NeZero.pos n
  have hn_ge_2_500 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  let w₁ := phase1Word n C1Base
  let S₀ : BinaryDFA n → Finset (Fin n) := fun A => imageSet A w₁ Finset.univ
  let V_used : (Fin n → Fin n) → Finset (Fin n) := fun fa => iterImage fa (mPhase1 n)
  let E_init : BinaryDFA n → Prop := fun A =>
    ((phase1VPrime A).card : ℝ) ≤ 3 * (n : ℝ) ^ ((19 : ℝ) / 28) ∧
    ((S₀ A).card : ℝ) ≤ delta0Base * Real.sqrt n
  have hP1 := phase1_base_concentration n hn
  have hV_le_eps : ∀ A, E_init A →
      ((V_used (A false)).card : ℝ) ≤ (1 / 100 : ℝ) * epsRev * (n : ℝ) :=
    fun A hA => le_trans hA.1 (three_pow_19_28_le_eps hn_ge_2_500)
  have hP2 := phase2_contraction (phase2Admissible_base hn) V_used S₀
    (fun A A' ha hb => phase1_only_queries_VPrime A A' ha hb)
    E_init
    (fun A A' ha hb => by
      have hS := phase1_only_queries_VPrime (C1 := C1Base) A A' ha hb
      simp only [E_init, S₀, w₁, phase1VPrime, ha, hS])
    hV_le_eps
    (fun A hA => hA.2)
  have hP3a := theorem7_1_pair_sync n hn
  have hP3b := prop7_2_reach_small_closed n hn
  let Bad1 : BinaryDFA n → Prop := fun A => ¬ E_init A
  let Bad2 : BinaryDFA n → Prop := fun A =>
    E_init A ∧
    ¬ ∃ w₂ : List Bool,
        (w₂.length : ℝ) ≤
          K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) * Real.sqrt n +
            (M_epochs n : ℝ) * (L_max n : ℝ) ∧
        ((imageSet A w₂ (S₀ A)).card : ℝ) ≤ sEpoch n delta0Base (M_epochs n)
  let Bad3a : BinaryDFA n → Prop := fun A => ¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A
  let Bad3b : BinaryDFA n → Prop := fun A =>
    IsSynchronizing A ∧ hasSmallClosedSet 3 A ∧ ¬ smallClosedReachEvent n A
  have hsub : ∀ A : BinaryDFA n,
      (IsSynchronizing A ∧ C2_asym * Real.sqrt n < (resetThreshold A : ℝ)) →
      Bad1 A ∨ Bad2 A ∨ Bad3a A ∨ Bad3b A := by
    intro A ⟨hSync, hrt⟩
    by_contra hnone
    push Not at hnone
    obtain ⟨h1, h2, h3a, h3b⟩ := hnone
    have hE1 : E_init A := by simpa [Bad1] using h1
    have hE2 : ∃ w₂ : List Bool,
        (w₂.length : ℝ) ≤
          K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) * Real.sqrt n +
            (M_epochs n : ℝ) * (L_max n : ℝ) ∧
        ((imageSet A w₂ (S₀ A)).card : ℝ) ≤ sEpoch n delta0Base (M_epochs n) := by
      by_contra hno; exact h2 ⟨hE1, hno⟩
    obtain ⟨w₂, hw₂len, hw₂card⟩ := hE2
    have hSne : (imageSet A w₂ (S₀ A)).Nonempty :=
      (Finset.univ_nonempty.image _).image _
    have hP3 : (¬ hasSmallClosedSet 3 A → pairSyncEvent n A) ∧
               (hasSmallClosedSet 3 A → smallClosedReachEvent n A) := by
      constructor
      · intro hnc; by_contra hnp; exact h3a ⟨hnp, hnc⟩
      · intro hc; by_contra hnr; exact h3b ⟨hSync, hc, hnr⟩
    obtain ⟨w₃, hw₃len, hw₃card⟩ := phase3_deterministic_reset hSync hSne hw₂card hP3
    let w := w₁ ++ w₂ ++ w₃
    have himg : imageSet A w Finset.univ = imageSet A w₃ (imageSet A w₂ (S₀ A)) := by
      simp [w, S₀, imageSet_append]
    have hreset : IsResetWord A w :=
      isResetWord_of_image_subset_singleton A w (by rw [himg, hw₃card]) hn1
    have hrt_le : (resetThreshold A : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast (resetThreshold_le_of_isResetWord hreset).2
    have hlen_sum : (w.length : ℝ) = (w₁.length : ℝ) + (w₂.length : ℝ) + (w₃.length : ℝ) := by
      simp only [w, List.length_append, Nat.cast_add]
    have hsM : sEpoch n delta0Base (M_epochs n) * (18 * log2Real n) ≤
        18 * delta0Base * Real.sqrt n := by
      have h := sEpoch_M_mul_log2_le hn (δ₀ := delta0Base) (by norm_num [delta0Base])
      linarith only [h]
    have htot := phase1_2_3_length_base hn
    have hw1len := hP1.1
    linarith only [hrt, hrt_le, hlen_sum, hw1len, hw₂len, hw₃len, hsM, htot]
  have hunion : (dfaProb n).prob
      (fun A => IsSynchronizing A ∧ C2_asym * Real.sqrt n < (resetThreshold A : ℝ)) ≤
      (dfaProb n).prob Bad1 + (dfaProb n).prob Bad2 +
      (dfaProb n).prob Bad3a + (dfaProb n).prob Bad3b := by
    calc (dfaProb n).prob (fun A => IsSynchronizing A ∧ C2_asym * Real.sqrt n < (resetThreshold A : ℝ))
        ≤ (dfaProb n).prob (fun A => Bad1 A ∨ (Bad2 A ∨ (Bad3a A ∨ Bad3b A))) :=
          (dfaProb n).prob_mono (fun A hA => by
            rcases hsub A hA with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h)))
      _ ≤ (dfaProb n).prob Bad1 + (dfaProb n).prob (fun A => Bad2 A ∨ (Bad3a A ∨ Bad3b A)) :=
          (dfaProb n).prob_or_le _ _
      _ ≤ (dfaProb n).prob Bad1 + ((dfaProb n).prob Bad2 + (dfaProb n).prob (fun A => Bad3a A ∨ Bad3b A)) := by
          gcongr; exact (dfaProb n).prob_or_le _ _
      _ ≤ (dfaProb n).prob Bad1 + ((dfaProb n).prob Bad2 + ((dfaProb n).prob Bad3a + (dfaProb n).prob Bad3b)) := by
          gcongr; exact (dfaProb n).prob_or_le _ _
      _ = _ := by ring
  have hBad1 : (dfaProb n).prob Bad1 ≤ 2 / ((n : ℝ) ^ 5) := hP1.2
  have hBad2 : (dfaProb n).prob Bad2 ≤ 4 * (n : ℝ) ^ (-(9 : ℝ) / 2) := hP2
  have hBad3a : (dfaProb n).prob Bad3a ≤ 600000 / ((n : ℝ) ^ 4) := hP3a
  have hBad3b : (dfaProb n).prob Bad3b ≤ 1 / ((n : ℝ) ^ 4) := hP3b
  have hbud := tail_budget_A_aux hn_big
  linarith only [hunion, hBad1, hBad2, hBad3a, hBad3b, hbud]

/-- Theorem A (Uniform All-`n` Bound): With `C₂ = 2^1250`, there exists `K > 0` such that
for all `n ≥ 2`, `1 - K (log n)² n^{-3/50} ≤ probSyncAndResetLe n (C₂ √n)`. -/
theorem theorem_A :
    ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, 2 ≤ n →
        1 - K * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 50) ≤
          probSyncAndResetLe n (C2 * Real.sqrt (n : ℝ)) := by
  obtain ⟨K, hKpos, hKsmall, hKlarge⟩ := three_div_n_le_target_error
  refine ⟨K, hKpos, fun n hn => ?_⟩
  have : NeZero n := ⟨by omega⟩
  by_cases hbig : N0 ≤ n
  · rw [probSyncAndResetLe_eq_dfaProb]
    have hn15 : 15 ≤ n := le_trans (by norm_num) (nat_ge_million_of_ge_N0 hbig)
    have hbad1 := prob_hasSmallClosedSet_three n hn15
    have hbad2 := theorem7_1_pair_sync n hbig
    have hbad3 := theorem_A_finite_n n hbig
    have hcompl :
        (dfaProb n).prob (fun A => ¬ (IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ C2 * Real.sqrt n)) ≤
        (dfaProb n).prob (hasSmallClosedSet 3) +
        (dfaProb n).prob (fun A => ¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A) +
        (dfaProb n).prob (fun A => IsSynchronizing A ∧ C2_asym * Real.sqrt n < (resetThreshold A : ℝ)) := by
      calc (dfaProb n).prob (fun A => ¬ (IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ C2 * Real.sqrt n))
          ≤ (dfaProb n).prob (fun A =>
              hasSmallClosedSet 3 A ∨
              ((¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A) ∨
               (IsSynchronizing A ∧ C2_asym * Real.sqrt n < (resetThreshold A : ℝ)))) := by
            apply (dfaProb n).prob_mono
            intro A hA
            by_cases hSync : IsSynchronizing A
            · right; right
              refine ⟨hSync, ?_⟩
              have hnotle : C2 * Real.sqrt n < (resetThreshold A : ℝ) := by
                by_contra hle; exact hA ⟨hSync, not_lt.mp hle⟩
              have hC : C2_asym * Real.sqrt n ≤ C2 * Real.sqrt n :=
                mul_le_mul_of_nonneg_right C2_asym_le_C2 (Real.sqrt_nonneg _)
              linarith only [hnotle, hC]
            · by_cases hC3 : hasSmallClosedSet 3 A
              · exact Or.inl hC3
              · right; left
                refine ⟨?_, hC3⟩
                intro hpair
                let D := Nat.floor (18 * log2Real n)
                have hpairD : ∀ x y : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x = applyWord A w y := by
                  intro x y
                  obtain ⟨w, hwlen, hweq⟩ := hpair x y
                  exact ⟨w, Nat.le_floor hwlen, hweq⟩
                obtain ⟨w, _, hwcard⟩ := collapse_of_all_pairs_merge A D hpairD Finset.univ Finset.univ_nonempty
                exact hSync ⟨w, isResetWord_of_image_subset_singleton A w (by omega) (NeZero.pos n)⟩
        _ ≤ (dfaProb n).prob (hasSmallClosedSet 3) +
            (dfaProb n).prob (fun A =>
              (¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A) ∨
              (IsSynchronizing A ∧ C2_asym * Real.sqrt n < (resetThreshold A : ℝ))) :=
            (dfaProb n).prob_or_le _ _
        _ ≤ (dfaProb n).prob (hasSmallClosedSet 3) +
            ((dfaProb n).prob (fun A => ¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A) +
             (dfaProb n).prob (fun A => IsSynchronizing A ∧ C2_asym * Real.sqrt n < (resetThreshold A : ℝ))) := by
            gcongr; exact (dfaProb n).prob_or_le _ _
        _ = _ := by ring
    have hprob_not := (dfaProb n).prob_not
      (fun A => IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ C2 * Real.sqrt n)
    have htail_le := tail_budget_compl_aux (real_ge_billion_of_ge_N0 hbig)
    have hK := hKlarge n hbig
    have h23 : 2 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) := by ring
    linarith only [hcompl, hbad1, hbad2, hbad3, hprob_not, htail_le, hK, h23]
  · push Not at hbig
    have h0 : 0 ≤ probSyncAndResetLe n (C2 * Real.sqrt (n : ℝ)) := by
      rw [probSyncAndResetLe_eq_dfaProb]
      exact (dfaProb n).prob_nonneg _
    have h1 := hKsmall n hn hbig
    linarith only [h0, h1]

/-! ## Theorem B: Optimal `O(√n)` Conditional Expectation Upper Bound -/

/-- Theorem B: With the same constant `C₂ = 2^1250`,
`E[rt(A) | A ∈ S] ≤ (C₂ + o(1)) √n`. -/
theorem theorem_B :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        condExpResetThreshold n ≤ (C2 + ε) * Real.sqrt (n : ℝ) := by
  intro ε hε
  refine ⟨N0, fun n hn => ?_⟩
  have hn_m : 1000000 ≤ n := nat_ge_million_of_ge_N0 hn
  have : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hn_big : (1000000000 : ℝ) ≤ (n : ℝ) := real_ge_billion_of_ge_N0 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_big]
  have hS : (1 / 2 : ℝ) ≤ (dfaProb n).prob IsSynchronizing := by
    have h1 := prob_hasSmallClosedSet_three n (by omega)
    have h2 := theorem7_1_pair_sync n hn
    have hnot : (dfaProb n).prob (fun A => ¬ IsSynchronizing A) ≤
        (dfaProb n).prob (hasSmallClosedSet 3) +
        (dfaProb n).prob (fun A => ¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A) := by
      calc (dfaProb n).prob (fun A => ¬ IsSynchronizing A)
          ≤ (dfaProb n).prob (fun A => hasSmallClosedSet 3 A ∨ (¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A)) := by
            apply (dfaProb n).prob_mono
            intro A hns
            by_cases hc : hasSmallClosedSet 3 A
            · exact Or.inl hc
            · right; refine ⟨?_, hc⟩
              intro hpair
              let D := Nat.floor (18 * log2Real n)
              have hpairD : ∀ x y : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x = applyWord A w y := by
                intro x y; obtain ⟨w, hwlen, hweq⟩ := hpair x y; exact ⟨w, Nat.le_floor hwlen, hweq⟩
              obtain ⟨w, _, hwcard⟩ := collapse_of_all_pairs_merge A D hpairD Finset.univ Finset.univ_nonempty
              exact hns ⟨w, isResetWord_of_image_subset_singleton A w (by omega) (NeZero.pos n)⟩
        _ ≤ _ := (dfaProb n).prob_or_le _ _
    have hpn := (dfaProb n).prob_not IsSynchronizing
    have hbud := tail_budget_sync_aux hn_big
    linarith only [h1, h2, hnot, hpn, hbud]
  have htail := theorem_A_finite_n n hn
  have hcond := condExpResetThreshold_le_of_tail n hn2
    (mul_nonneg C2_asym_pos.le (Real.sqrt_nonneg _)) hS htail
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have herr : 2 * (n : ℝ) ^ 3 * (1000000 / ((n : ℝ) ^ 4)) ≤ 1 := by
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsimp : 2 * (n : ℝ) ^ 3 * (1000000 / ((n : ℝ) ^ 4)) = 2000000 / (n : ℝ) := by
      field_simp [hne]; ring
    rw [hsimp, div_le_one hn_pos]
    linarith only [hn_big]
  have hgap : C2_asym * Real.sqrt n + 1 ≤ C2 * Real.sqrt n := by
    have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]
      linarith only [hn_big]
    have hCdiff := C2_asym_add_one_le_C2
    nlinarith only [hsqrt1, hCdiff]
  have hεterm : 0 ≤ ε * Real.sqrt (n : ℝ) := mul_nonneg hε.le hsqrt_pos.le
  linarith only [hcond, herr, hgap, hεterm]

/-! ## Theorem C: Lower-Tail Anti-Concentration at Scale `√n` -/

/-- Theorem C (Small-Scale Exact `2π² / c₁²` Bound): For every `ε ∈ (0, 1]` and
`c₁ ∈ (0, (ε / 200)^7]`, for all sufficiently large `n`,
`exp(-(2π² + ε) / c₁²) ≤ probSyncAndResetLe n (c₁ √n)`. -/
theorem theorem_C_small {ε c₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc1_pos : 0 < c₁) (hc1_le : c₁ ≤ (ε / 200) ^ 7) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.exp (-(2 * Real.pi ^ 2 + ε) / c₁ ^ 2) ≤
        probSyncAndResetLe n (c₁ * Real.sqrt (n : ℝ)) := by
  obtain ⟨x, y, hx_eq, hy0, hyx, hyδ, hxle, hxy_eq, hPlb_ge⟩ :=
    exists_theoremC_small_params hε0 hε1 hc1_pos hc1_le
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
  have hPlb_pos : 0 < P_lb_b x y ε := P_lb_b_pos hx0 hy0 hε0
  obtain ⟨N_adm, hN_adm⟩ := phase2Admissible_eventually hy0 hyδ
  obtain ⟨N_len, hN_len⟩ := phase23_length_lower_tail_eventually hy0
  obtain ⟨N_inv, hN_inv⟩ := inv_n_eventually_lt hPlb_pos
  let N := max (max (max N0 (N_dec_b x y ε)) (max N_adm N_len)) N_inv
  refine ⟨N, fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hndec : N_dec_b x y ε ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hnadm : N_adm ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hnlen : N_len ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hninv : N_inv ≤ n := le_trans (le_max_right _ _) hn
  have hn_m : 1000000 ≤ n := nat_ge_million_of_ge_N0 hn0
  have : NeZero n := ⟨by omega⟩
  rw [probSyncAndResetLe_eq_dfaProb]
  have hEdec := prop7_3_exact_cycle_height_lower_tail hε0 hε1 hy0 hyx hxle n hndec
  let m₁ := Nat.floor (x * Real.sqrt n)
  let w₁ := List.replicate m₁ false
  let S₀ : BinaryDFA n → Finset (Fin n) := fun A => imageSet A w₁ Finset.univ
  let V_used : (Fin n → Fin n) → Finset (Fin n) := fun _ => ∅
  have hP2 := phase2_contraction (hN_adm n hnadm) V_used S₀
    (fun A A' ha _ => by
      ext q
      simp only [S₀, w₁, imageSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a, (applyWord_replicate_false A A' ha m₁ a).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨a, applyWord_replicate_false A A' ha m₁ a⟩)
    (eventEdec n x y)
    (fun A A' ha _ => by simp [eventEdec, ha])
    (fun _ _ => by
      simp only [V_used, Finset.card_empty, Nat.cast_zero]
      have : (0 : ℝ) ≤ (1 / 100 : ℝ) * epsRev := by norm_num [epsRev]
      exact mul_nonneg this (Nat.cast_nonneg _))
    (fun A hA => by
      have hsub := imageSet_replicate_false_subset_cyclic A hA.2
      have hcard : ((S₀ A).card : ℝ) ≤ ((cyclicVertices (A false)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact le_trans hcard hA.1)
  have hC3 := prob_hasSmallClosedSet_three n (by omega)
  have hP3 := theorem7_1_pair_sync n hn0
  let BadP2 : BinaryDFA n → Prop := fun A =>
    eventEdec n x y A ∧
    ¬ ∃ w₂ : List Bool,
        (w₂.length : ℝ) ≤
          K_len * y * Real.log (Real.exp 1 / y) * Real.sqrt n +
            (M_epochs n : ℝ) * (L_max n : ℝ) ∧
        ((imageSet A w₂ (S₀ A)).card : ℝ) ≤ sEpoch n y (M_epochs n)
  let BadP3 : BinaryDFA n → Prop := fun A => ¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A
  have hgood : ∀ A : BinaryDFA n,
      eventEdec n x y A → ¬ BadP2 A → ¬ hasSmallClosedSet 3 A → ¬ BadP3 A →
      IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ c₁ * Real.sqrt n := by
    intro A hdec hnb2 hnc3 hnb3
    have hpair : pairSyncEvent n A := by
      by_contra hnp; exact hnb3 ⟨hnp, hnc3⟩
    have h2 : ∃ w₂ : List Bool,
        (w₂.length : ℝ) ≤
          K_len * y * Real.log (Real.exp 1 / y) * Real.sqrt n +
            (M_epochs n : ℝ) * (L_max n : ℝ) ∧
        ((imageSet A w₂ (S₀ A)).card : ℝ) ≤ sEpoch n y (M_epochs n) := by
      by_contra hno; exact hnb2 ⟨hdec, hno⟩
    obtain ⟨w₂, hw₂len, hw₂card⟩ := h2
    have hSne : (imageSet A w₂ (S₀ A)).Nonempty :=
      (Finset.univ_nonempty.image _).image _
    let D := Nat.floor (18 * log2Real n)
    have hpairD : ∀ a b : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w a = applyWord A w b := by
      intro a b; obtain ⟨w, hwlen, hweq⟩ := hpair a b; exact ⟨w, Nat.le_floor hwlen, hweq⟩
    obtain ⟨w₃, hw₃len, hw₃card⟩ := collapse_of_all_pairs_merge A D hpairD (imageSet A w₂ (S₀ A)) hSne
    let w := w₁ ++ w₂ ++ w₃
    have himg : imageSet A w Finset.univ = imageSet A w₃ (imageSet A w₂ (S₀ A)) := by
      simp [w, S₀, imageSet_append]
    have hreset : IsResetWord A w :=
      isResetWord_of_image_subset_singleton A w (by rw [himg, hw₃card]) (NeZero.pos n)
    obtain ⟨hSync, hrt⟩ := resetThreshold_le_of_isResetWord hreset
    refine ⟨hSync, ?_⟩
    have hrt' : (resetThreshold A : ℝ) ≤ (w₁.length : ℝ) + (w₂.length : ℝ) + (w₃.length : ℝ) := by
      have hlen : (w.length : ℝ) = (w₁.length : ℝ) + (w₂.length : ℝ) + (w₃.length : ℝ) := by
        simp only [w, List.length_append, Nat.cast_add]
      have hrtR : (resetThreshold A : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hrt
      linarith only [hrtR, hlen]
    have hw1_le : (w₁.length : ℝ) ≤ x * Real.sqrt n := by
      simp only [w₁, List.length_replicate, m₁]
      exact Nat.floor_le (mul_nonneg hx0.le (Real.sqrt_nonneg _))
    have hD_le : (D : ℝ) ≤ 18 * log2Real n := by
      have hlog : 0 ≤ 18 * log2Real n := by
        have := log2Real_ge_500 hn0; linarith only [this]
      exact Nat.floor_le hlog
    have hw3_le : (w₃.length : ℝ) ≤ 18 * y * Real.sqrt n := by
      have h1 : (w₃.length : ℝ) ≤ ((imageSet A w₂ (S₀ A)).card : ℝ) * (D : ℝ) := by
        have hsub : ((imageSet A w₂ (S₀ A)).card - 1) * D ≤ (imageSet A w₂ (S₀ A)).card * D :=
          Nat.mul_le_mul_right D (Nat.sub_le _ _)
        exact_mod_cast le_trans hw₃len hsub
      have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      have hsM := sEpoch_M_mul_log2_le hn0 hy0.le
      have hS0 : 0 ≤ sEpoch n y (M_epochs n) := le_trans (Nat.cast_nonneg _) hw₂card
      calc (w₃.length : ℝ) ≤ ((imageSet A w₂ (S₀ A)).card : ℝ) * (D : ℝ) := h1
        _ ≤ sEpoch n y (M_epochs n) * (D : ℝ) := by gcongr
        _ ≤ sEpoch n y (M_epochs n) * (18 * log2Real n) := by gcongr
        _ = 18 * (sEpoch n y (M_epochs n) * log2Real n) := by ring
        _ ≤ 18 * (y * Real.sqrt n) := by linarith only [hsM]
        _ = 18 * y * Real.sqrt n := by ring
    have hML := hN_len n hnlen
    have htot_eq : x * Real.sqrt n + (19 + K_len * Real.log (Real.exp 1 / y)) * y * Real.sqrt n =
        c₁ * Real.sqrt n := by
      rw [hxy_eq, hx_eq]; ring
    linarith only [hrt', hw1_le, hw₂len, hw3_le, hML, htot_eq]
  have hsub : (dfaProb n).prob (eventEdec n x y) ≤
      (dfaProb n).prob (fun A => IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ c₁ * Real.sqrt n) +
      (dfaProb n).prob BadP2 + (dfaProb n).prob (hasSmallClosedSet 3) + (dfaProb n).prob BadP3 := by
    calc (dfaProb n).prob (eventEdec n x y)
        ≤ (dfaProb n).prob (fun A =>
            (IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ c₁ * Real.sqrt n) ∨
            (BadP2 A ∨ (hasSmallClosedSet 3 A ∨ BadP3 A))) := by
          apply (dfaProb n).prob_mono
          intro A hdec
          by_cases hb2 : BadP2 A
          · exact Or.inr (Or.inl hb2)
          · by_cases hc3 : hasSmallClosedSet 3 A
            · exact Or.inr (Or.inr (Or.inl hc3))
            · by_cases hb3 : BadP3 A
              · exact Or.inr (Or.inr (Or.inr hb3))
              · exact Or.inl (hgood A hdec hb2 hc3 hb3)
      _ ≤ (dfaProb n).prob (fun A => IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ c₁ * Real.sqrt n) +
          (dfaProb n).prob (fun A => BadP2 A ∨ (hasSmallClosedSet 3 A ∨ BadP3 A)) :=
          (dfaProb n).prob_or_le _ _
      _ ≤ (dfaProb n).prob (fun A => IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ c₁ * Real.sqrt n) +
          ((dfaProb n).prob BadP2 + (dfaProb n).prob (fun A => hasSmallClosedSet 3 A ∨ BadP3 A)) := by
          gcongr; exact (dfaProb n).prob_or_le _ _
      _ ≤ (dfaProb n).prob (fun A => IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ c₁ * Real.sqrt n) +
          ((dfaProb n).prob BadP2 + ((dfaProb n).prob (hasSmallClosedSet 3) + (dfaProb n).prob BadP3)) := by
          gcongr; exact (dfaProb n).prob_or_le _ _
      _ = _ := by ring
  have herr_sum := tail_budget_C_aux (real_ge_billion_of_ge_N0 hn0)
  have hinv_lt := hN_inv n hninv
  have hBadP2 : (dfaProb n).prob BadP2 ≤ 4 * (n : ℝ) ^ (-(9 : ℝ) / 2) := hP2
  have hBadP3 : (dfaProb n).prob BadP3 ≤ 600000 / ((n : ℝ) ^ 4) := hP3
  linarith only [hEdec, hsub, herr_sum, hinv_lt, hBadP2, hC3, hBadP3, hPlb_ge]

/-- Theorem C (All `c₁ > 0`): For every `c₁ > 0`, there exists `c > 0` such that
`c ≤ condProbResetLe n (c₁ √n)` for all sufficiently large `n`. -/
theorem theorem_C :
    ∀ c₁ : ℝ, 0 < c₁ →
      ∃ c : ℝ, 0 < c ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          c ≤ condProbResetLe n (c₁ * Real.sqrt (n : ℝ)) := by
  intro c₁ hc₁
  let c₁' := min c₁ ((1 / 200 : ℝ) ^ 7)
  have hc1'_pos : 0 < c₁' := lt_min hc₁ (by positivity)
  have hc1'_le_c1 : c₁' ≤ c₁ := min_le_left _ _
  have hc1'_le_cap : c₁' ≤ ((1 : ℝ) / 200) ^ 7 := min_le_right _ _
  obtain ⟨N, hN⟩ := theorem_C_small (ε := 1) (by norm_num) (by norm_num) hc1'_pos hc1'_le_cap
  refine ⟨Real.exp (-(2 * Real.pi ^ 2 + 1) / c₁' ^ 2), Real.exp_pos _, max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have : NeZero n := ⟨by omega⟩
  calc Real.exp (-(2 * Real.pi ^ 2 + 1) / c₁' ^ 2)
      ≤ probSyncAndResetLe n (c₁' * Real.sqrt (n : ℝ)) := hN n hnN
    _ ≤ condProbResetLe n (c₁' * Real.sqrt (n : ℝ)) :=
        probSyncAndResetLe_le_condProbResetLe n _ (syncAutomata_nonempty n)
    _ ≤ condProbResetLe n (c₁ * Real.sqrt (n : ℝ)) :=
        condProbResetLe_mono n (mul_le_mul_of_nonneg_right hc1'_le_c1 (Real.sqrt_nonneg _))

/-! ## Main Target Theorem (Matching `Challenge.lean`) -/

/-- Combined statement of Theorems A, B, and C for uniformly random binary `n`-state DFAs. -/
theorem main_target :
    (∃ C₂ : ℝ, 0 < C₂ ∧
      (∃ K : ℝ, 0 < K ∧
        ∀ n : ℕ, 2 ≤ n →
          1 - K * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 50) ≤
            probSyncAndResetLe n (C₂ * Real.sqrt (n : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          condExpResetThreshold n ≤ (C₂ + ε) * Real.sqrt (n : ℝ))) ∧
    (∀ c₁ : ℝ, 0 < c₁ →
      ∃ c : ℝ, 0 < c ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          c ≤ condProbResetLe n (c₁ * Real.sqrt (n : ℝ))) :=
  ⟨⟨C2, C2_pos, theorem_A, theorem_B⟩, theorem_C⟩

end SzykulaAvgReset
