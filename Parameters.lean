module

public import Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Parameters: Explicit Base-Ledger Constants and Asymptotic Bounds

Defines the explicit numerical constants and `n`-dependent ledger parameters for the
base `n ≥ N₀ = 2^500` proof of Theorems A, B, and C (Sections 1–7), together with the
elementary asymptotic inequalities shared across all downstream modules.
-/

namespace SzykulaAvgReset

/-! ## Global Constants -/

/-- Base threshold `N₀ = 2^500`. -/
def N0 : ℕ := 2 ^ 500

/-- Asymptotic reset-threshold constant `C₂^asym = 2.5 × 10^5`. -/
def C2_asym : ℝ := 250000

/-- Uniform all-`n` reset-threshold constant `C₂ = 2^1250 = max(C₂^asym, N₀^{5/2})`. -/
def C2 : ℝ := (2 : ℝ) ^ 1250

/-- Single-pool Red probability `p = 1/4`. -/
noncomputable def pRed : ℝ := 1 / 4

/-- Single-pool Blue probability `θ = 3/4`. -/
noncomputable def thetaBlue : ℝ := 3 / 4

/-- Single-pool effective branching base `β_* = 1 + θ² = 25/16`. -/
noncomputable def betaStar : ℝ := 25 / 16

/-- Single-pool tilted `b`-letter probability `α = θ² / β_* = 9/25`. -/
noncomputable def alphaTilt : ℝ := 9 / 25

/-- Single-pool 2-walk match weight `γ_α = α² + (1 - α)² = 337/625`. -/
noncomputable def gammaAlpha : ℝ := 337 / 625

/-- Backward-`L²` cutoff `D_ν = 110`. -/
def D_nu : ℕ := 110

/-- Early-tree step budget `s₁ = 26`. -/
def s1Param : ℕ := 26

/-- Phase 2 edge-density constant `C₀ = 0.06`. -/
noncomputable def C0Param : ℝ := 3 / 50

/-- Phase 2 subsample ratio `c_r = 0.01`. -/
noncomputable def crParam : ℝ := 1 / 100

/-- Phase 2 reveal budget `ε_rev = 7.40 × 10^{-6}`. -/
noncomputable def epsRev : ℝ := 74 / 10000000

/-- Base Phase 1 target density `δ₀ = 2.41 × 10^{-5}`. -/
noncomputable def delta0Base : ℝ := 241 / 10000000

/-- Base Phase 1 constant `C₁ = ⌈6.0 / δ₀⌉ = 248,963`. -/
def C1Base : ℕ := 248963

/-- Single-step merge probability upper bound `M_ub = 33/640`. -/
noncomputable def M_ub : ℝ := 33 / 640

/-- Single-`b`-step clean RN factor `Λ = 1.0001 / (1 - M_ub)`. -/
noncomputable def LambdaRN : ℝ := (10001 / 10000 : ℝ) / (1 - M_ub)

/-- Squared fallback ratio `Λ₂ = (1 - M_ub)^{-2}`. -/
noncomputable def Lambda2 : ℝ := 1 / (1 - M_ub) ^ 2

/-- Phase 2 total length prefactor `K_len = 100,000`. -/
def K_len : ℝ := 100000

/-! ## `n`-Dependent Base-Ledger Parameters -/

/-- Base-2 logarithm `log₂(n)` as a real number. -/
noncomputable def log2Real (n : ℕ) : ℝ := Real.log (n : ℝ) / Real.log 2

/-- Base-`β_*` logarithm `log_{β_*}(x)`. -/
noncomputable def logBetaStar (x : ℝ) : ℝ := Real.log x / Real.log betaStar

/-- Base-`4/3` logarithm `log_{4/3}(n)`. -/
noncomputable def log43Real (n : ℕ) : ℝ := Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)

/-- Maximum word horizon `L_max = ⌈175 log₂ n · log₂(max(2, log₂ n))⌉`. -/
noncomputable def L_max (n : ℕ) : ℕ :=
  Nat.ceil (175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2))

/-- Pair-sync preimage horizon `D_pair = ⌈9 log₂ n⌉`. -/
noncomputable def D_pair (n : ℕ) : ℕ := Nat.ceil (9 * log2Real n)

/-- Preimage cap `K_pre` at horizon `L_max`. -/
noncomputable def K_pre (n : ℕ) : ℕ :=
  Nat.ceil (2 * ((L_max n : ℝ) + 1) ^ 2 * (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log n))

/-- Preimage cap `K_pair` at horizon `D_pair`. -/
noncomputable def K_pair (n : ℕ) : ℕ :=
  Nat.ceil (2 * ((D_pair n : ℝ) + 1) ^ 2 * (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log n))

/-- Cyclomatic threshold `c = ⌈n^{1/4}⌉`. -/
noncomputable def c_cyc (n : ℕ) : ℕ := Nat.ceil ((n : ℝ) ^ ((1 : ℝ) / 4))

/-- Leaf-decoupling depth `s₂ = ⌈2.25 ln(ln n)⌉ + 41`. -/
noncomputable def s2Param (n : ℕ) : ℕ :=
  Nat.ceil ((9 / 4 : ℝ) * Real.log (Real.log (n : ℝ))) + 41

/-- Total local-BFS radius `R₀ = s₁ + s₂`. -/
noncomputable def R0Param (n : ℕ) : ℕ := s1Param + s2Param n

/-- Preimage cap `K₀` at horizon `R₀`. -/
noncomputable def K0Param (n : ℕ) : ℕ :=
  Nat.ceil (2 * ((R0Param n : ℝ) + 1) ^ 2 * (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log n))

/-- Mixing horizon `h₂ = ⌈1.13 log₂ n⌉ + 8`. -/
noncomputable def h2Param (n : ℕ) : ℕ := Nat.ceil ((113 / 100 : ℝ) * log2Real n) + 8

/-- Leaf-to-mix time `t₀ = s₂ + 1 + h₂`. -/
noncomputable def t0Param (n : ℕ) : ℕ := s2Param n + 1 + h2Param n

/-- Dobrushin contraction time `t_* = R₀ + 1 + h₂`. -/
noncomputable def tStar (n : ℕ) : ℕ := R0Param n + 1 + h2Param n

/-- Early pad length `t_early = 70 (t_* + 1)`. -/
noncomputable def tEarly (n : ℕ) : ℕ := 70 * (tStar n + 1)

/-- Mixing iteration count `k_mix = ⌈0.80 ln(ln n)⌉ + 19`. -/
noncomputable def kMix (n : ℕ) : ℕ :=
  Nat.ceil ((4 / 5 : ℝ) * Real.log (Real.log (n : ℝ))) + 19

/-- Stationary-approximation time `t₁ = k_mix · t_*`. -/
noncomputable def t1Param (n : ℕ) : ℕ := kMix n * tStar n

/-- Ramp threshold `τ = 1000 / n`. -/
noncomputable def tauParam (n : ℕ) : ℝ := 1000 / (n : ℝ)

/-- Bennett truncation level `M_ben = 1 / (110,000 n ln n)`. -/
noncomputable def M_ben (n : ℕ) : ℝ := 1 / (110000 * (n : ℝ) * Real.log (n : ℝ))

/-- Excision set size cap `K_Z = 6 · 2^{2 R₀ + 2} · K₀`. -/
noncomputable def K_Z (n : ℕ) : ℕ := 6 * 2 ^ (2 * R0Param n + 2) * K0Param n

/-- Macro-block step count `B_macro = ⌈4 log₂ n⌉`. -/
noncomputable def B_macro (n : ℕ) : ℕ := Nat.ceil (4 * log2Real n)

/-- Late pad time `t_late = 8 t_early`. -/
noncomputable def tLate (n : ℕ) : ℕ := 8 * tEarly n

/-- Full pad time `t_pad = 9 t_early`. -/
noncomputable def tPad (n : ℕ) : ℕ := 9 * tEarly n

/-- Macro-block pad length `L_macro = t_pad + D_ν`. -/
noncomputable def L_macro (n : ℕ) : ℕ := tPad n + D_nu

/-- Number of Phase 2 dyadic epochs `M = ⌈log₂(log₂ n)⌉`. -/
noncomputable def M_epochs (n : ℕ) : ℕ :=
  Nat.ceil (Real.log (log2Real n) / Real.log 2)

/-- Maximum Phase 2 merge depth `D_max(δ₀) = ⌈2 log_{β_*}(log₂ n / δ₀)⌉ + 35`. -/
noncomputable def D_max (n : ℕ) (δ₀ : ℝ) : ℕ :=
  Nat.ceil (2 * logBetaStar (log2Real n / δ₀)) + 35

/-- Epoch-`m` active-set threshold `s_m = 2^{-m} δ₀ √n`. -/
noncomputable def sEpoch (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(m : ℤ)) * δ₀ * Real.sqrt (n : ℝ)

/-- Epoch-`m` subsample size `r_m = ⌈s_m / 400⌉`. -/
noncomputable def rEpoch (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil (sEpoch n δ₀ m / 400)

/-- Epoch-`m` merge depth `d_m = ⌈log_{β_*}(C₀ n / r_m²)⌉`. -/
noncomputable def dEpoch (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil (logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2))

/-- Epoch-`m` macro-block count `Q_m = ⌈390 s_m / B_macro⌉`. -/
noncomputable def QEpoch (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil (390 * sEpoch n δ₀ m / (B_macro n : ℝ))

/-- High-`b` count cutoff `J₀ = ⌈0.35 log_{4/3} n⌉`. -/
noncomputable def J0Param (n : ℕ) : ℕ := Nat.ceil ((7 / 20 : ℝ) * log43Real n)

/-- Balanced Phase 1 exponent `m₁(n) = ⌊n^{9/28}⌋`. -/
noncomputable def mPhase1 (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((9 : ℝ) / 28))

/-- Dense blue pair-sync depth `d₁ = ⌊1.15 log₂ n⌋`. -/
noncomputable def d1Pair (n : ℕ) : ℕ := Nat.floor ((23 / 20 : ℝ) * log2Real n)

/-- 2-color pair-sync Red probability `p₀ = n^{-0.15}`. -/
noncomputable def p0Pair (n : ℕ) : ℝ := (n : ℝ) ^ (-(3 : ℝ) / 20)

/-! ## Core Numerical & Asymptotic Ledger Inequalities for `n ≥ N₀` -/

lemma C2_asym_pos : 0 < C2_asym := by norm_num [C2_asym]

lemma C2_pos : 0 < C2 := by unfold C2; positivity

lemma C2_asym_le_C2 : C2_asym ≤ C2 := by
  unfold C2_asym C2
  have h1 : (250000 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) := by norm_num
  have h2 : (2 : ℝ) ^ (18 : ℕ) ≤ (2 : ℝ) ^ (1250 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact le_trans h1 h2

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_gt : (693 / 1000 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith only [h]

private lemma log_two_lt : Real.log 2 < (694 / 1000 : ℝ) := by
  have h := Real.log_two_lt_d9
  linarith only [h]

private lemma log_log_two_le : Real.log (Real.log 2) ≤ -(1 / 2 : ℝ) * Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_lt : Real.log 2 < 694 / 1000 := log_two_lt
  have hsq : (Real.log 2) ^ 2 ≤ (2 : ℝ)⁻¹ := by
    have h1 : (Real.log 2) ^ 2 ≤ (694 / 1000 : ℝ) ^ 2 := by nlinarith only [hlog2_pos, hlog2_lt]
    have h2 : (694 / 1000 : ℝ) ^ 2 ≤ (2 : ℝ)⁻¹ := by norm_num
    exact le_trans h1 h2
  have hlog := Real.log_le_log (sq_pos_of_pos hlog2_pos) hsq
  rw [Real.log_pow, Real.log_inv] at hlog
  push_cast at hlog
  linarith only [hlog]

private lemma nat_ge_N0_pos {n : ℕ} (hn : N0 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  have h1 : (1 : ℕ) ≤ N0 := by
    change 1 ≤ 2 ^ 500
    exact Nat.one_le_two_pow
  have h2 : (1 : ℕ) ≤ n := le_trans h1 hn
  exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one h2)

private lemma nat_ge_N0_ge_one {n : ℕ} (hn : N0 ≤ n) : (1 : ℝ) ≤ (n : ℝ) := by
  have h1 : (1 : ℕ) ≤ N0 := by
    change 1 ≤ 2 ^ 500
    exact Nat.one_le_two_pow
  exact_mod_cast le_trans h1 hn

private lemma nat_lt_N0_le_pow {n : ℕ} (hn : n < N0) : (n : ℝ) ≤ (2 : ℝ) ^ (500 : ℕ) := by
  have h : (n : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr (le_of_lt hn)
  have hN0 : (N0 : ℝ) = (2 : ℝ) ^ (500 : ℕ) := by
    change ((2 ^ 500 : ℕ) : ℝ) = (2 : ℝ) ^ (500 : ℕ)
    rw [Nat.cast_pow, Nat.cast_ofNat]
  exact hN0 ▸ h

lemma cube_le_C2_mul_sqrt {n : ℕ} (hn : n < N0) :
    (n : ℝ) ^ 3 ≤ C2 * Real.sqrt (n : ℝ) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (500 : ℕ) := nat_lt_N0_le_pow hn
  have hpow5 : (n : ℝ) ^ 5 ≤ C2 ^ 2 := by
    calc (n : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (500 : ℕ)) ^ 5 := pow_le_pow_left₀ hn_nonneg hn_le 5
      _ = (2 : ℝ) ^ (500 * 5 : ℕ) := by rw [← pow_mul]
      _ = ((2 : ℝ) ^ (1250 : ℕ)) ^ 2 := by rw [← pow_mul]
      _ = C2 ^ 2 := rfl
  have hsq : ((n : ℝ) ^ 3) ^ 2 ≤ (C2 * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn_nonneg]
    calc ((n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 5 * (n : ℝ) := by ring
      _ ≤ C2 ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hpow5 hn_nonneg
  have hC2_nonneg : 0 ≤ C2 * Real.sqrt (n : ℝ) := mul_nonneg (le_of_lt C2_pos) (Real.sqrt_nonneg _)
  nlinarith only [hsq, hn_nonneg, hC2_nonneg]

lemma log2Real_ge_500 {n : ℕ} (hn : N0 ≤ n) : 500 ≤ log2Real n := by
  unfold log2Real
  rw [le_div_iff₀ log_two_pos]
  have hle : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  simpa using hlog

lemma log_ge_346 {n : ℕ} (hn : N0 ≤ n) : 346 ≤ Real.log (n : ℝ) := by
  have h500 := log2Real_ge_500 hn
  unfold log2Real at h500
  rw [le_div_iff₀ log_two_pos] at h500
  have hgt := log_two_gt
  linarith only [h500, hgt]

private lemma log_n_eq_log2Real_mul {n : ℕ} :
    Real.log (n : ℝ) = log2Real n * Real.log 2 := by
  unfold log2Real
  rw [div_mul_cancel₀ _ (ne_of_gt log_two_pos)]

private lemma log_log_n_le_log2 {n : ℕ} (hn : N0 ≤ n) :
    Real.log (Real.log (n : ℝ)) ≤
      (Real.log (log2Real n) / Real.log 2 - 1 / 2) * Real.log 2 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hL_pos : 0 < log2Real n := by linarith only [hL]
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  rw [log_n_eq_log2Real_mul, Real.log_mul (ne_of_gt hL_pos) (ne_of_gt hlog2_pos)]
  have h1 : Real.log (log2Real n) = (Real.log (log2Real n) / Real.log 2) * Real.log 2 := by
    rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
  have h2 := log_log_two_le
  linarith only [h1, h2]

private lemma log2_log2Real_ge {n : ℕ} (hn : N0 ≤ n) :
    (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  rw [le_div_iff₀ log_two_pos]
  have h1 : (2 : ℝ) ^ (35 : ℕ) ≤ (500 : ℝ) ^ (4 : ℕ) := by norm_num
  have h2 : (500 : ℝ) ^ (4 : ℕ) ≤ (log2Real n) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hL 4
  have hlog := Real.log_le_log (by positivity) (le_trans h1 h2)
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith only [hlog]

private lemma log2_log2Real_le {n : ℕ} (hn : N0 ≤ n) :
    Real.log (log2Real n) / Real.log 2 ≤
      9 + (log2Real n / 500 - 1) / (693 / 1000 : ℝ) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hL_pos : 0 < log2Real n := by linarith only [hL]
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := log_two_gt
  have hsplit : Real.log (log2Real n) = Real.log 500 + Real.log (log2Real n / 500) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have h500 : Real.log 500 ≤ 9 * Real.log 2 := by
    have hpow : (500 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have h := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow] at h
    simpa using h
  have hsub : Real.log (log2Real n / 500) ≤ log2Real n / 500 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hnonneg : 0 ≤ log2Real n / 500 - 1 := by linarith only [hL]
  have hdiv1 : Real.log 500 / Real.log 2 ≤ 9 := by
    rw [div_le_iff₀ hlog2_pos]; exact h500
  have hdiv2 : Real.log (log2Real n / 500) / Real.log 2 ≤
      (log2Real n / 500 - 1) / (693 / 1000 : ℝ) := by
    calc Real.log (log2Real n / 500) / Real.log 2
        ≤ (log2Real n / 500 - 1) / Real.log 2 := div_le_div_of_nonneg_right hsub (le_of_lt hlog2_pos)
      _ ≤ (log2Real n / 500 - 1) / (693 / 1000 : ℝ) :=
          div_le_div_of_nonneg_left hnonneg (by norm_num) (le_of_lt hlog2_gt)
  rw [hsplit, add_div]
  linarith only [hdiv1, hdiv2]

private lemma log2_M_real_le {M : ℝ} (hM : (35 / 4 : ℝ) ≤ M) :
    Real.log M / Real.log 2 ≤ 16 / 5 + (M / (35 / 4) - 1) / (693 / 1000 : ℝ) := by
  have hM_pos : 0 < M := by linarith only [hM]
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := log_two_gt
  have hsplit : Real.log M = Real.log (35 / 4 : ℝ) + Real.log (M / (35 / 4 : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have h35 : Real.log (35 / 4 : ℝ) / Real.log 2 ≤ 16 / 5 := by
    rw [div_le_iff₀ hlog2_pos]
    have hpow : (35 / 4 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith only [h]
  have hsub : Real.log (M / (35 / 4 : ℝ)) ≤ M / (35 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hnonneg : 0 ≤ M / (35 / 4 : ℝ) - 1 := by linarith only [hM]
  have hdiv2 : Real.log (M / (35 / 4 : ℝ)) / Real.log 2 ≤
      (M / (35 / 4 : ℝ) - 1) / (693 / 1000 : ℝ) := by
    calc Real.log (M / (35 / 4 : ℝ)) / Real.log 2
        ≤ (M / (35 / 4 : ℝ) - 1) / Real.log 2 :=
          div_le_div_of_nonneg_right hsub (le_of_lt hlog2_pos)
      _ ≤ (M / (35 / 4 : ℝ) - 1) / (693 / 1000 : ℝ) :=
          div_le_div_of_nonneg_left hnonneg (by norm_num) (le_of_lt hlog2_gt)
  rw [hsplit, add_div]
  linarith only [h35, hdiv2]

private lemma log2_div_log_betaStar_le : Real.log 2 / Real.log betaStar ≤ 11 / 7 := by
  have hb_gt : (1 : ℝ) < betaStar := by unfold betaStar; norm_num
  have hb_pos : 0 < Real.log betaStar := Real.log_pos hb_gt
  rw [div_le_iff₀ hb_pos]
  have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ betaStar ^ (11 : ℕ) := by unfold betaStar; norm_num
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h]

private lemma log2_inv_delta0Base_le : Real.log (1 / delta0Base) / Real.log 2 ≤ 31 / 2 := by
  rw [div_le_iff₀ log_two_pos]
  have hpow : (1 / delta0Base) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (31 : ℕ) := by
    unfold delta0Base; norm_num
  have h := Real.log_le_log (by unfold delta0Base; positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h]

private lemma D_max_le_linear {n : ℕ} {δ₀ : ℝ} (hn : N0 ≤ n) (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) :
    (D_max n δ₀ : ℝ) ≤
      (22 / 7 : ℝ) * (Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2) + 36 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hL_pos : 0 < log2Real n := by linarith only [hL]
  have hb_pos : 0 < Real.log betaStar := Real.log_pos (by unfold betaStar; norm_num)
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hinv_ge : (1 : ℝ) ≤ 1 / δ₀ := (one_le_div hδ0).mpr hδ1
  have hlog_inv_nonneg : 0 ≤ Real.log (1 / δ₀) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hinv_ge) (le_of_lt hlog2_pos)
  have hM : (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := log2_log2Real_ge hn
  have hsum : 0 ≤ Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2 := by
    linarith only [hM, hlog_inv_nonneg]
  have hlog_eq : Real.log (log2Real n / δ₀) =
      (Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2) * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_div (ne_of_gt hL_pos) (ne_of_gt hδ0)]
    field_simp [ne_of_gt hlog2_pos]
    ring
  have hterm_eq : 2 * (Real.log (log2Real n / δ₀) / Real.log betaStar) =
      2 * (Real.log 2 / Real.log betaStar) *
        (Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2) := by
    rw [hlog_eq]; ring
  have hterm_nonneg : 0 ≤ 2 * (Real.log (log2Real n / δ₀) / Real.log betaStar) := by
    rw [hterm_eq]
    have hpos : 0 ≤ 2 * (Real.log 2 / Real.log betaStar) := by positivity
    exact mul_nonneg hpos hsum
  unfold D_max logBetaStar
  push_cast
  have hceil : (Nat.ceil (2 * (Real.log (log2Real n / δ₀) / Real.log betaStar)) : ℝ) ≤
      2 * (Real.log (log2Real n / δ₀) / Real.log betaStar) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hterm_nonneg)
  have hratio := log2_div_log_betaStar_le
  have hbound : 2 * (Real.log (log2Real n / δ₀) / Real.log betaStar) ≤
      (22 / 7 : ℝ) * (Real.log (log2Real n) / Real.log 2 + Real.log (1 / δ₀) / Real.log 2) := by
    rw [hterm_eq]
    nlinarith only [hratio, hsum]
  linarith only [hceil, hbound]

lemma tStar_add_one_le {n : ℕ} (hn : N0 ≤ n) :
    (tStar n : ℝ) + 1 ≤ (7 / 5 : ℝ) * log2Real n := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hln : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hll_pos : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_nonneg (by linarith only [hln])
  have hM_le := log2_log2Real_le hn
  have hll_le := log_log_n_le_log2 hn
  have hlog2_lt := log_two_lt
  have hlog2_pos := log_two_pos
  have hM_ge := log2_log2Real_ge hn
  have hll_lin : Real.log (Real.log (n : ℝ)) ≤
      (9 + (log2Real n / 500 - 1) / (693 / 1000 : ℝ)) * (694 / 1000 : ℝ) := by
    have h1 : Real.log (log2Real n) / Real.log 2 - 1 / 2 ≤
        9 + (log2Real n / 500 - 1) / (693 / 1000 : ℝ) := by linarith only [hM_le]
    have h2 : 0 ≤ Real.log (log2Real n) / Real.log 2 - 1 / 2 := by linarith only [hM_ge]
    nlinarith only [hll_le, h1, h2, hlog2_lt, hlog2_pos]
  unfold tStar R0Param s1Param s2Param h2Param
  push_cast
  have hc1 : (Nat.ceil ((9 / 4 : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) ≤
      (9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hc2 : (Nat.ceil ((113 / 100 : ℝ) * log2Real n) : ℝ) ≤
      (113 / 100 : ℝ) * log2Real n + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith only [hL]))
  linarith only [hc1, hc2, hll_lin, hL]

lemma D_max_base_le {n : ℕ} (hn : N0 ≤ n) :
    (D_max n delta0Base : ℝ) ≤ 13 * (Real.log (log2Real n) / Real.log 2) := by
  have hM := log2_log2Real_ge hn
  have hd := log2_inv_delta0Base_le
  have hδ0 : 0 < delta0Base := by unfold delta0Base; norm_num
  have hδ1 : delta0Base ≤ 1 := by unfold delta0Base; norm_num
  have hlin := D_max_le_linear hn hδ0 hδ1
  linarith only [hM, hd, hlin]

/-- Combined Section 6 admissibility predicate for `(n, δ₀)`. -/
def Phase2Admissible (n : ℕ) (δ₀ : ℝ) : Prop :=
  N0 ≤ n ∧
  0 < δ₀ ∧ δ₀ ≤ delta0Base ∧
  (D_max n δ₀ : ℝ) ≤ (3 / 10 : ℝ) * log2Real n ∧
  L_macro n + B_macro n * (1 + D_max n δ₀) ≤ L_max n - 1 ∧
  max (40000000 : ℝ)
    (max (1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ))
      (100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3))) ≤
    sEpoch n δ₀ (M_epochs n)

private lemma L_max_ge {n : ℕ} (hn : N0 ≤ n) :
    175 * log2Real n * (Real.log (log2Real n) / Real.log 2) ≤ (L_max n : ℝ) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
  unfold L_max
  rw [hmax]
  exact Nat.le_ceil _

private lemma L_max_add_one_le {n : ℕ} (hn : N0 ≤ n) :
    (L_max n : ℝ) + 1 ≤ 176 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM : (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := log2_log2Real_ge hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
  unfold L_max
  rw [hmax]
  have hnonneg : 0 ≤ 175 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by positivity
  have hc : (Nat.ceil (175 * log2Real n * (Real.log (log2Real n) / Real.log 2)) : ℝ) ≤
      175 * log2Real n * (Real.log (log2Real n) / Real.log 2) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hnonneg)
  have hLM : 2 ≤ log2Real n * (Real.log (log2Real n) / Real.log 2) := by nlinarith only [hL, hM]
  linarith only [hc, hLM]

private lemma B_macro_le {n : ℕ} (hn : N0 ≤ n) :
    (B_macro n : ℝ) ≤ (4002 / 1000 : ℝ) * log2Real n := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  unfold B_macro
  have hc : (Nat.ceil (4 * log2Real n) : ℝ) ≤ 4 * log2Real n + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith only [hL]))
  linarith only [hc, hL]

private lemma L_macro_plus_B_macro_le_L_max {n : ℕ} {δ₀ : ℝ} (hn : N0 ≤ n)
    (hD : (D_max n δ₀ : ℝ) ≤ 14 * (Real.log (log2Real n) / Real.log 2)) :
    L_macro n + B_macro n * (1 + D_max n δ₀) ≤ L_max n - 1 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM : (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := log2_log2Real_ge hn
  have ht := tStar_add_one_le hn
  have hB := B_macro_le hn
  have hLmax := L_max_ge hn
  have hLmacro : (L_macro n : ℝ) + 1 ≤
      101 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by
    unfold L_macro tPad tEarly D_nu
    push_cast
    have h1 : (9 * (70 * ((tStar n : ℝ) + 1)) + 110) + 1 ≤ 883 * log2Real n := by
      linarith only [ht, hL]
    nlinarith only [h1, hL, hM]
  have hD1 : (1 : ℝ) + (D_max n δ₀ : ℝ) ≤ (1412 / 100 : ℝ) * (Real.log (log2Real n) / Real.log 2) := by
    linarith only [hD, hM]
  have hB_nonneg : (0 : ℝ) ≤ (B_macro n : ℝ) := Nat.cast_nonneg _
  have hD1_nonneg : (0 : ℝ) ≤ (1 : ℝ) + (D_max n δ₀ : ℝ) := by positivity
  have hprod : (B_macro n : ℝ) * (1 + (D_max n δ₀ : ℝ)) ≤
      (4002 / 1000 : ℝ) * (1412 / 100 : ℝ) *
        (log2Real n * (Real.log (log2Real n) / Real.log 2)) := by
    calc (B_macro n : ℝ) * (1 + (D_max n δ₀ : ℝ))
        ≤ ((4002 / 1000 : ℝ) * log2Real n) *
            ((1412 / 100 : ℝ) * (Real.log (log2Real n) / Real.log 2)) :=
          mul_le_mul hB hD1 hD1_nonneg (by positivity)
      _ = (4002 / 1000 : ℝ) * (1412 / 100 : ℝ) *
            (log2Real n * (Real.log (log2Real n) / Real.log 2)) := by ring
  have hsum_real : ((L_macro n + B_macro n * (1 + D_max n δ₀) + 1 : ℕ) : ℝ) ≤ (L_max n : ℝ) := by
    push_cast
    have hLM_pos : 0 ≤ log2Real n * (Real.log (log2Real n) / Real.log 2) := by positivity
    nlinarith only [hLmacro, hprod, hLmax, hLM_pos]
  have hsum_nat : L_macro n + B_macro n * (1 + D_max n δ₀) + 1 ≤ L_max n :=
    Nat.cast_le.mp hsum_real
  omega

private lemma R0Param_le {n : ℕ} (hn : N0 ≤ n) :
    (R0Param n : ℝ) ≤
      68 + (9 / 4 : ℝ) * (694 / 1000 : ℝ) * (Real.log (log2Real n) / Real.log 2 - 1 / 2) := by
  have hln : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hll_pos : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith only [hln])
  have hll_le := log_log_n_le_log2 hn
  have hM_ge := log2_log2Real_ge hn
  have hlog2_lt := log_two_lt
  have hlog2_pos := log_two_pos
  have hll_bound : Real.log (Real.log (n : ℝ)) ≤
      (694 / 1000 : ℝ) * (Real.log (log2Real n) / Real.log 2 - 1 / 2) := by
    have hsub : 0 ≤ Real.log (log2Real n) / Real.log 2 - 1 / 2 := by linarith only [hM_ge]
    nlinarith only [hll_le, hsub, hlog2_lt, hlog2_pos]
  unfold R0Param s1Param s2Param
  push_cast
  have hc : (Nat.ceil ((9 / 4 : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) ≤
      (9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  linarith only [hc, hll_bound]

private lemma K0Param_le {n : ℕ} (hn : N0 ≤ n) :
    (K0Param n : ℝ) ≤ 1662 * (Real.log (log2Real n) / Real.log 2) ^ 2 * log2Real n := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM_ge := log2_log2Real_ge hn
  have hM_le := log2_log2Real_le hn
  have hR0 := R0Param_le hn
  have hlog2_lt := log_two_lt
  have hlog2_pos := log_two_pos
  have hM_le_L : Real.log (log2Real n) / Real.log 2 ≤ (1 / 40 : ℝ) * log2Real n := by
    linarith only [hM_le, hL]
  have hR0_1 : (R0Param n : ℝ) + 1 ≤ (19 / 2 : ℝ) * (Real.log (log2Real n) / Real.log 2) := by
    linarith only [hR0, hM_ge]
  have hR0_2 : (R0Param n : ℝ) + 2 ≤ 10 * (Real.log (log2Real n) / Real.log 2) := by
    linarith only [hR0, hM_ge]
  have hinner : ((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ) ≤
      (92 / 10 : ℝ) * log2Real n := by
    rw [log_n_eq_log2Real_mul]
    have hR0_2_nonneg : 0 ≤ (R0Param n : ℝ) + 2 := by positivity
    have h1 : ((R0Param n : ℝ) + 2) * Real.log 2 ≤
        (694 / 100 : ℝ) * (Real.log (log2Real n) / Real.log 2) := by
      nlinarith only [hR0_2, hR0_2_nonneg, hlog2_lt, hlog2_pos]
    have h2 : 13 * (log2Real n * Real.log 2) ≤ (9022 / 1000 : ℝ) * log2Real n := by
      nlinarith only [hL, hlog2_lt]
    linarith only [h1, h2, hM_le_L, hL]
  have hinner_nonneg : 0 ≤ ((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ) := by
    rw [log_n_eq_log2Real_mul]
    have hL_pos : 0 < log2Real n := by linarith only [hL]
    positivity
  have hsq : ((R0Param n : ℝ) + 1) ^ 2 ≤
      ((19 / 2 : ℝ) * (Real.log (log2Real n) / Real.log 2)) ^ 2 := by
    have hpos : 0 ≤ (R0Param n : ℝ) + 1 := by positivity
    nlinarith only [hR0_1, hpos]
  have hprod : 2 * ((R0Param n : ℝ) + 1) ^ 2 *
        (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) ≤
      (16606 / 10 : ℝ) * (Real.log (log2Real n) / Real.log 2) ^ 2 * log2Real n := by
    calc 2 * ((R0Param n : ℝ) + 1) ^ 2 *
            (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ))
        ≤ 2 * (((19 / 2 : ℝ) * (Real.log (log2Real n) / Real.log 2)) ^ 2) *
            ((92 / 10 : ℝ) * log2Real n) := by
          gcongr
      _ = (16606 / 10 : ℝ) * (Real.log (log2Real n) / Real.log 2) ^ 2 * log2Real n := by ring
  unfold K0Param
  have hceil : (Nat.ceil (2 * ((R0Param n : ℝ) + 1) ^ 2 *
        (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ))) : ℝ) ≤
      2 * ((R0Param n : ℝ) + 1) ^ 2 *
        (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hM2L : 1 ≤ (Real.log (log2Real n) / Real.log 2) ^ 2 * log2Real n := by
    have hM2 : 1 ≤ (Real.log (log2Real n) / Real.log 2) ^ 2 := by nlinarith only [hM_ge]
    nlinarith only [hM2, hL]
  linarith only [hceil, hprod, hM2L]

private lemma max_terms_le_sEpoch_of_log_bound {n : ℕ} {δ₀ : ℝ}
    (hn : N0 ≤ n) (hδ0 : 0 < δ₀)
    (hbound : (22372 / 100 : ℝ) + (1 / 50 : ℝ) * log2Real n +
      Real.log (1 / δ₀) / Real.log 2 ≤ log2Real n / 2) :
    max (40000000 : ℝ)
      (max (1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ))
        (100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3))) ≤
      sEpoch n δ₀ (M_epochs n) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hL_pos : 0 < log2Real n := by linarith only [hL]
  have hM_ge : (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := log2_log2Real_ge hn
  have hM_pos : 0 < Real.log (log2Real n) / Real.log 2 := by linarith only [hM_ge]
  have hM_le := log2_log2Real_le hn
  have hlM_le := log2_M_real_le hM_ge
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos hn
  have hsEpoch_pos : 0 < sEpoch n δ₀ (M_epochs n) := by
    unfold sEpoch; positivity
  -- Lower bound on log2(sEpoch)
  have hsEpoch_log2 :
      log2Real n / 2 - (Real.log (log2Real n) / Real.log 2 + 1) -
        Real.log (1 / δ₀) / Real.log 2 ≤
      Real.log (sEpoch n δ₀ (M_epochs n)) / Real.log 2 := by
    have hlog_s : Real.log (sEpoch n δ₀ (M_epochs n)) =
        -(M_epochs n : ℝ) * Real.log 2 + Real.log δ₀ + Real.log (n : ℝ) / 2 := by
      unfold sEpoch
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (ne_of_gt hδ0),
          Real.log_zpow, Real.log_sqrt (le_of_lt hn_pos)]
      push_cast; ring
    have hM_ceil : (M_epochs n : ℝ) ≤ Real.log (log2Real n) / Real.log 2 + 1 := by
      unfold M_epochs
      exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt hM_pos))
    have hlog_inv : Real.log (1 / δ₀) = -Real.log δ₀ := by rw [one_div, Real.log_inv]
    rw [hlog_s, log_n_eq_log2Real_mul]
    rw [le_div_iff₀ hlog2_pos]
    have hrew : (log2Real n / 2 - (Real.log (log2Real n) / Real.log 2 + 1) -
        Real.log (1 / δ₀) / Real.log 2) * Real.log 2 =
        log2Real n * Real.log 2 / 2 - (Real.log (log2Real n) / Real.log 2 + 1) * Real.log 2 +
          Real.log δ₀ := by
      rw [hlog_inv]
      field_simp [ne_of_gt hlog2_pos]
      ring
    rw [hrew]
    nlinarith only [hM_ceil, hlog2_pos]
  -- Common log2 ceiling B for all 3 terms
  set M_real := Real.log (log2Real n) / Real.log 2
  set B : ℝ := (31 + 138 - (9 / 4 : ℝ) * (694 / 1000 : ℝ)) +
      (2 + (9 / 2 : ℝ) * (694 / 1000 : ℝ)) * M_real +
      3 * (Real.log M_real / Real.log 2)
  have hB_le_sEpoch : B ≤ Real.log (sEpoch n δ₀ (M_epochs n)) / Real.log 2 := by
    have hM_le' : M_real ≤ 5237 / 693 + (2 / 693 : ℝ) * log2Real n := by
      linarith only [hM_le]
    have hlM_le' : Real.log M_real / Real.log 2 ≤ 6088 / 3465 + (800 / 4851 : ℝ) * M_real := by
      linarith only [hlM_le]
    have hB_lin : B + (M_real + 1) ≤ (22372 / 100 : ℝ) + (1 / 50 : ℝ) * log2Real n := by
      have hB_eq : B + (M_real + 1) =
          (1684385 / 10000 : ℝ) + (6123 / 1000 : ℝ) * M_real +
            3 * (Real.log M_real / Real.log 2) := by
        dsimp [B]; ring
      rw [hB_eq]
      linarith only [hM_le', hlM_le', hL]
    linarith only [hB_lin, hbound, hsEpoch_log2]
  -- Helper: from log2(X) ≤ B to X ≤ sEpoch
  have of_log2 : ∀ X : ℝ, 0 < X → Real.log X / Real.log 2 ≤ B →
      X ≤ sEpoch n δ₀ (M_epochs n) := by
    intro X hX hXlog
    have hle : Real.log X ≤ Real.log (sEpoch n δ₀ (M_epochs n)) := by
      have h1 : Real.log X / Real.log 2 ≤ Real.log (sEpoch n δ₀ (M_epochs n)) / Real.log 2 :=
        le_trans hXlog hB_le_sEpoch
      exact (div_le_div_iff_of_pos_right hlog2_pos).mp h1
    exact (Real.log_le_log_iff hX hsEpoch_pos).mp hle
  -- Term 1: 40000000
  have hTerm1 : (40000000 : ℝ) ≤ sEpoch n δ₀ (M_epochs n) := by
    apply of_log2 _ (by norm_num)
    have h1 : Real.log (40000000 : ℝ) / Real.log 2 ≤ 26 := by
      rw [div_le_iff₀ hlog2_pos]
      have hpow : (40000000 : ℝ) ≤ (2 : ℝ) ^ (26 : ℕ) := by norm_num
      have h := Real.log_le_log (by norm_num) hpow
      rw [Real.log_pow] at h
      simpa using h
    have hlM_pos : 0 ≤ Real.log M_real / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith only [hM_ge])) (le_of_lt hlog2_pos)
    dsimp [B]
    linarith only [h1, hM_ge, hlM_pos]
  -- Term 2: 1000 * (L_max + 1) * K_Z
  have hTerm2 : 1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ) ≤ sEpoch n δ₀ (M_epochs n) := by
    have hLmax_le := L_max_add_one_le hn
    have hK0_le := K0Param_le hn
    have hR0_le := R0Param_le hn
    have hLmax_pos : 0 < (L_max n : ℝ) + 1 := by positivity
    have hK0_ge : 1 ≤ K0Param n := by
      unfold K0Param
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hle := Nat.ceil_eq_zero.mp h0
        have hpos : 0 < 2 * ((R0Param n : ℝ) + 1) ^ 2 *
            (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) := by
          have hln := log_ge_346 hn
          positivity
        linarith only [hle, hpos])
    have hK0_pos : (0 : ℝ) < (K0Param n : ℝ) := Nat.cast_pos.mpr hK0_ge
    have hKZ_pos : (0 : ℝ) < (K_Z n : ℝ) := by unfold K_Z; push_cast; positivity
    apply of_log2 _ (by positivity)
    have hpoly : 6000 * ((L_max n : ℝ) + 1) * (K0Param n : ℝ) ≤
        (2 : ℝ) ^ (31 : ℕ) * (log2Real n) ^ 2 * M_real ^ 3 := by
      calc 6000 * ((L_max n : ℝ) + 1) * (K0Param n : ℝ)
          ≤ 6000 * (176 * log2Real n * M_real) * (1662 * M_real ^ 2 * log2Real n) := by
            gcongr
        _ = 1755072000 * (log2Real n) ^ 2 * M_real ^ 3 := by ring
        _ ≤ (2 : ℝ) ^ (31 : ℕ) * (log2Real n) ^ 2 * M_real ^ 3 := by
            have hnum : (1755072000 : ℝ) ≤ (2 : ℝ) ^ (31 : ℕ) := by norm_num
            gcongr
    have hlog_poly : Real.log (6000 * ((L_max n : ℝ) + 1) * (K0Param n : ℝ)) / Real.log 2 ≤
        31 + 2 * M_real + 3 * (Real.log M_real / Real.log 2) := by
      have hlog := Real.log_le_log (by positivity) hpoly
      have hrhs : Real.log ((2 : ℝ) ^ (31 : ℕ) * (log2Real n) ^ 2 * M_real ^ 3) =
          (31 : ℕ) * Real.log 2 + (2 : ℕ) * Real.log (log2Real n) + (3 : ℕ) * Real.log M_real := by
        rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow]
      rw [hrhs] at hlog
      rw [div_le_iff₀ hlog2_pos]
      have hrew : (31 + 2 * M_real + 3 * (Real.log M_real / Real.log 2)) * Real.log 2 =
          (31 : ℕ) * Real.log 2 + (2 : ℕ) * Real.log (log2Real n) + (3 : ℕ) * Real.log M_real := by
        dsimp [M_real]
        field_simp [ne_of_gt hlog2_pos]
      rw [hrew]
      exact hlog
    have hsplit : 1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ) =
        (6000 * ((L_max n : ℝ) + 1) * (K0Param n : ℝ)) * (2 : ℝ) ^ (2 * R0Param n + 2) := by
      unfold K_Z; push_cast; ring
    rw [hsplit, Real.log_mul (by positivity) (by positivity), Real.log_pow, add_div]
    have hpow_div : ((2 * R0Param n + 2 : ℕ) : ℝ) * Real.log 2 / Real.log 2 =
        2 * (R0Param n : ℝ) + 2 := by
      push_cast; rw [mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos)]
    rw [hpow_div]
    dsimp [B]
    linarith only [hlog_poly, hR0_le]
  -- Term 3: 100000 * B_macro * L_max^3
  have hTerm3 : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤ sEpoch n δ₀ (M_epochs n) := by
    have hB_le := B_macro_le hn
    have hLmax_le := L_max_add_one_le hn
    have hB_pos : (0 : ℝ) < (B_macro n : ℝ) := by
      unfold B_macro
      have h1 : (1 : ℝ) ≤ (Nat.ceil (4 * log2Real n) : ℝ) :=
        le_trans (by linarith only [hL]) (Nat.le_ceil _)
      linarith only [h1]
    have hLmax_pos : (0 : ℝ) < (L_max n : ℝ) := by
      have h1 := L_max_ge hn
      have hpos : 0 < 175 * log2Real n * M_real := by positivity
      linarith only [h1, hpos]
    apply of_log2 _ (by positivity)
    have hpoly : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤
        (2 : ℝ) ^ (42 : ℕ) * (log2Real n) ^ 4 * M_real ^ 3 := by
      have hLmax_le' : (L_max n : ℝ) ≤ 176 * log2Real n * M_real := by linarith only [hLmax_le]
      calc 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3)
          ≤ 100000 * ((4002 / 1000 : ℝ) * log2Real n) * ((176 * log2Real n * M_real) ^ 3) := by
            gcongr
        _ = (400200 * 176 ^ 3 : ℝ) * (log2Real n) ^ 4 * M_real ^ 3 := by ring
        _ ≤ (2 : ℝ) ^ (42 : ℕ) * (log2Real n) ^ 4 * M_real ^ 3 := by
            have hnum : (400200 * 176 ^ 3 : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
            gcongr
    have hlog := Real.log_le_log (by positivity) hpoly
    have hrhs : Real.log ((2 : ℝ) ^ (42 : ℕ) * (log2Real n) ^ 4 * M_real ^ 3) =
        (42 : ℕ) * Real.log 2 + (4 : ℕ) * Real.log (log2Real n) + (3 : ℕ) * Real.log M_real := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow]
    rw [hrhs] at hlog
    have hlog_div : Real.log (100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3)) / Real.log 2 ≤
        42 + 4 * M_real + 3 * (Real.log M_real / Real.log 2) := by
      rw [div_le_iff₀ hlog2_pos]
      have hrew : (42 + 4 * M_real + 3 * (Real.log M_real / Real.log 2)) * Real.log 2 =
          (42 : ℕ) * Real.log 2 + (4 : ℕ) * Real.log (log2Real n) + (3 : ℕ) * Real.log M_real := by
        dsimp [M_real]
        field_simp [ne_of_gt hlog2_pos]
      rw [hrew]
      exact hlog
    dsimp [B]
    linarith only [hlog_div, hM_ge]
  exact max_le hTerm1 (max_le hTerm2 hTerm3)

lemma phase2Admissible_base {n : ℕ} (hn : N0 ≤ n) :
    Phase2Admissible n delta0Base := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM_le := log2_log2Real_le hn
  have hD := D_max_base_le hn
  have hd := log2_inv_delta0Base_le
  have hδ0 : 0 < delta0Base := by unfold delta0Base; norm_num
  refine ⟨hn, hδ0, le_rfl, ?_, ?_, ?_⟩
  · linarith only [hD, hM_le, hL]
  · exact L_macro_plus_B_macro_le_L_max hn (by
      have hM_ge := log2_log2Real_ge hn
      linarith only [hD, hM_ge])
  · exact max_terms_le_sEpoch_of_log_bound hn hδ0 (by linarith only [hL, hd])

private lemma log2Real_ge_of_pow_le {K n : ℕ} (hn : 2 ^ K ≤ n) :
    (K : ℝ) ≤ log2Real n := by
  unfold log2Real
  rw [le_div_iff₀ log_two_pos]
  have hle : (2 : ℝ) ^ K ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  exact hlog

lemma phase2Admissible_eventually {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ delta0Base) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Phase2Admissible n δ₀ := by
  have hδ_le_one : δ₀ ≤ 1 := le_trans hδ1 (by unfold delta0Base; norm_num)
  set c : ℝ := max 0 (Real.log (1 / δ₀) / Real.log 2)
  have hc_ge : Real.log (1 / δ₀) / Real.log 2 ≤ c := le_max_right _ _
  have hc_nonneg : 0 ≤ c := le_max_left _ _
  set KM : ℕ := Nat.ceil ((22 / 7 : ℝ) * c + 36)
  set KL : ℕ := max (Nat.ceil (250 * (c + 250))) (2 ^ KM)
  refine ⟨max N0 (2 ^ KL), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hnKL : 2 ^ KL ≤ n := le_trans (le_max_right _ _) hn
  have hL_ge_KL : (KL : ℝ) ≤ log2Real n := log2Real_ge_of_pow_le hnKL
  have hL_ge_c : 250 * (c + 250) ≤ log2Real n := by
    have h1 : 250 * (c + 250) ≤ (Nat.ceil (250 * (c + 250)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (250 * (c + 250)) : ℝ) ≤ (KL : ℝ) := by exact_mod_cast le_max_left _ _
    linarith only [h1, h2, hL_ge_KL]
  have hM_ge_KM : (KM : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos]
    have h1 : (2 : ℝ) ^ KM ≤ (KL : ℝ) := by exact_mod_cast le_max_right _ _
    have h2 : (2 : ℝ) ^ KM ≤ log2Real n := le_trans h1 hL_ge_KL
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hlog
    exact hlog
  have hD_lin := D_max_le_linear hn0 hδ0 hδ_le_one
  have hD_14 : (D_max n δ₀ : ℝ) ≤ 14 * (Real.log (log2Real n) / Real.log 2) := by
    have hKM_ge : (22 / 7 : ℝ) * c + 36 ≤ (KM : ℝ) := Nat.le_ceil _
    have hM_ge : (35 / 4 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := log2_log2Real_ge hn0
    linarith only [hD_lin, hc_ge, hKM_ge, hM_ge_KM, hM_ge]
  have hM_le := log2_log2Real_le hn0
  refine ⟨hn0, hδ0, hδ1, ?_, ?_, ?_⟩
  · have hL500 : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn0
    linarith only [hD_lin, hc_ge, hM_le, hL_ge_c, hL500]
  · exact L_macro_plus_B_macro_le_L_max hn0 hD_14
  · exact max_terms_le_sEpoch_of_log_bound hn0 hδ0 (by linarith only [hc_ge, hL_ge_c, hc_nonneg])

private lemma M_epochs_mul_L_max_add_six_le {n : ℕ} (hn : N0 ≤ n) :
    (M_epochs n : ℝ) * (L_max n : ℝ) + 6 ≤
      100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM_ge := log2_log2Real_ge hn
  have hM_le := log2_log2Real_le hn
  have hMe_le : (M_epochs n : ℝ) ≤ (B_macro n : ℝ) := by
    unfold M_epochs B_macro
    have h1 : (Nat.ceil (Real.log (log2Real n) / Real.log 2) : ℝ) ≤
        Real.log (log2Real n) / Real.log 2 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by linarith only [hM_ge]))
    have h2 : 4 * log2Real n ≤ (Nat.ceil (4 * log2Real n) : ℝ) := Nat.le_ceil _
    linarith only [h1, h2, hM_le, hL]
  have hB_ge : (1 : ℝ) ≤ (B_macro n : ℝ) := by
    unfold B_macro
    exact le_trans (by linarith only [hL]) (Nat.le_ceil _)
  have hLmax_ge : (1 : ℝ) ≤ (L_max n : ℝ) := by
    have h1 := L_max_ge hn
    nlinarith only [h1, hL, hM_ge]
  have hLmax_le_cube : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 3 := by
    have hsq : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLmax_ge]
    nlinarith only [hLmax_ge, hsq]
  have h1 : (M_epochs n : ℝ) * (L_max n : ℝ) ≤ (B_macro n : ℝ) * (L_max n : ℝ) :=
    mul_le_mul_of_nonneg_right hMe_le (by linarith only [hLmax_ge])
  have h2 : (6 : ℝ) ≤ 6 * ((B_macro n : ℝ) * (L_max n : ℝ)) := by nlinarith only [hB_ge, hLmax_ge]
  have h3 : 7 * ((B_macro n : ℝ) * (L_max n : ℝ)) ≤
      100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) := by
    have hB_pos : 0 ≤ (B_macro n : ℝ) := by linarith only [hB_ge]
    nlinarith only [hLmax_le_cube, hB_pos, hLmax_ge]
  linarith only [h1, h2, h3]

private lemma sEpoch_le_delta_mul_sqrt {n : ℕ} {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀) (m : ℕ) :
    sEpoch n δ₀ m ≤ δ₀ * Real.sqrt (n : ℝ) := by
  unfold sEpoch
  have hpow : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have h1 : (2 : ℝ) ^ (-(m : ℤ)) * δ₀ ≤ 1 * δ₀ :=
    mul_le_mul_of_nonneg_right hpow hδ0
  calc (2 : ℝ) ^ (-(m : ℤ)) * δ₀ * Real.sqrt (n : ℝ)
      ≤ 1 * δ₀ * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right h1 hsqrt
    _ = δ₀ * Real.sqrt (n : ℝ) := by ring

lemma phase1_2_3_length_base {n : ℕ} (hn : N0 ≤ n) :
    (C1Base : ℝ) * Real.sqrt n + 3 * (n : ℝ) ^ ((9 : ℝ) / 28) +
      K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) * Real.sqrt n +
      (M_epochs n : ℝ) * (L_max n : ℝ) +
      18 * delta0Base * Real.sqrt n + 6 ≤
    C2_asym * Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := nat_ge_N0_ge_one hn
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hpow_le : (n : ℝ) ^ ((9 : ℝ) / 28) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num)
  have hlog_ed : Real.log (Real.exp 1 / delta0Base) ≤ 12 := by
    have hδ0 : 0 < delta0Base := by unfold delta0Base; norm_num
    rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hδ0), Real.log_exp]
    have hd := log2_inv_delta0Base_le
    rw [one_div, Real.log_inv, div_le_iff₀ log_two_pos] at hd
    have hlt := log_two_lt
    linarith only [hd, hlt]
  have hML6 : (M_epochs n : ℝ) * (L_max n : ℝ) + 6 ≤ Real.sqrt (n : ℝ) := by
    have h1 := M_epochs_mul_L_max_add_six_le hn
    have hadm := phase2Admissible_base hn
    have h2 : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤
        sEpoch n delta0Base (M_epochs n) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h3 : sEpoch n delta0Base (M_epochs n) ≤ delta0Base * Real.sqrt (n : ℝ) :=
      sEpoch_le_delta_mul_sqrt (by unfold delta0Base; norm_num) _
    have h4 : delta0Base * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hd1 : delta0Base ≤ 1 := by unfold delta0Base; norm_num
      nlinarith only [hd1, hsqrt_nonneg]
    linarith only [h1, h2, h3, h4]
  have hK : K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) * Real.sqrt (n : ℝ) ≤
      30 * Real.sqrt (n : ℝ) := by
    have hcoeff : K_len * delta0Base * Real.log (Real.exp 1 / delta0Base) ≤ 30 := by
      have hKd : K_len * delta0Base = (241 / 100 : ℝ) := by unfold K_len delta0Base; norm_num
      rw [hKd]
      linarith only [hlog_ed]
    exact mul_le_mul_of_nonneg_right hcoeff hsqrt_nonneg
  have h18 : 18 * delta0Base * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hcoeff : 18 * delta0Base ≤ 1 := by unfold delta0Base; norm_num
    nlinarith only [hcoeff, hsqrt_nonneg]
  unfold C1Base C2_asym
  push_cast
  linarith only [hpow_le, hML6, hK, h18, hsqrt_nonneg]

lemma three_div_n_le_target_error :
    ∃ K : ℝ, 0 < K ∧
      (∀ n : ℕ, 2 ≤ n → n < N0 →
        1 ≤ K * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 50)) ∧
      (∀ n : ℕ, N0 ≤ n →
        3 / (n : ℝ) ≤ K * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 50)) := by
  refine ⟨(2 : ℝ) ^ (32 : ℕ), by positivity, ?_, ?_⟩
  · intro n hn2 hnlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn2)
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have h1 := Real.log_le_log (by norm_num) h2
      have hgt := log_two_gt
      linarith only [h1, hgt]
    have hlog_sq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog_ge]
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (500 : ℕ) := nat_lt_N0_le_pow hnlt
    have hrpow_le : (n : ℝ) ^ ((3 : ℝ) / 50) ≤ (2 : ℝ) ^ (30 : ℕ) := by
      calc (n : ℝ) ^ ((3 : ℝ) / 50)
          ≤ ((2 : ℝ) ^ (500 : ℕ)) ^ ((3 : ℝ) / 50) :=
            Real.rpow_le_rpow (le_of_lt hn_pos) hn_le (by norm_num)
        _ = ((2 : ℝ) ^ ((500 : ℕ) : ℝ)) ^ ((3 : ℝ) / 50) := by rw [Real.rpow_natCast]
        _ = (2 : ℝ) ^ (((500 : ℕ) : ℝ) * ((3 : ℝ) / 50)) := by rw [← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ ((30 : ℕ) : ℝ) := by norm_num
        _ = (2 : ℝ) ^ (30 : ℕ) := by rw [Real.rpow_natCast]
    have hrpow_neg : ((2 : ℝ) ^ (30 : ℕ))⁻¹ ≤ (n : ℝ) ^ (-(3 : ℝ) / 50) := by
      rw [show (-(3 : ℝ) / 50) = -((3 : ℝ) / 50) by ring, Real.rpow_neg (le_of_lt hn_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hrpow_le
    calc (1 : ℝ) = (2 : ℝ) ^ (32 : ℕ) * (1 / 4 : ℝ) * ((2 : ℝ) ^ (30 : ℕ))⁻¹ := by norm_num
      _ ≤ (2 : ℝ) ^ (32 : ℕ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 50) := by
          gcongr
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos hn
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := nat_ge_N0_ge_one hn
    have hlog := log_ge_346 hn
    have hlog_sq : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog]
    have hrpow : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(3 : ℝ) / 50) := by
      rw [← Real.rpow_neg_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num)
    have hK3 : (3 : ℝ) ≤ (2 : ℝ) ^ (32 : ℕ) := by norm_num
    calc 3 / (n : ℝ) = 3 * 1 * (n : ℝ)⁻¹ := by ring
      _ ≤ (2 : ℝ) ^ (32 : ℕ) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 50) := by
          gcongr

lemma phase23_length_lower_tail_eventually {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (M_epochs n : ℝ) * (L_max n : ℝ) + 6 ≤ δ₀ * Real.sqrt n := by
  have hδ0' : 0 < min δ₀ delta0Base := lt_min hδ (by unfold delta0Base; norm_num)
  obtain ⟨N, hN⟩ := phase2Admissible_eventually hδ0' (min_le_right _ _)
  refine ⟨N, fun n hn => ?_⟩
  have hadm := hN n hn
  have h1 := M_epochs_mul_L_max_add_six_le hadm.1
  have h2 : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤
      sEpoch n (min δ₀ delta0Base) (M_epochs n) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
  have h3 : sEpoch n (min δ₀ delta0Base) (M_epochs n) ≤
      min δ₀ delta0Base * Real.sqrt (n : ℝ) :=
    sEpoch_le_delta_mul_sqrt (le_of_lt hδ0') _
  have h4 : min δ₀ delta0Base * Real.sqrt (n : ℝ) ≤ δ₀ * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
  linarith only [h1, h2, h3, h4]

lemma inv_n_eventually_lt {P : ℝ} (hP : 0 < P) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 / (n : ℝ) < P / 2 := by
  refine ⟨Nat.floor (6 / P) + 1, fun n hn => ?_⟩
  have hlt : 6 / P < (n : ℝ) := by
    have h1 : 6 / P < (Nat.floor (6 / P) : ℝ) + 1 := Nat.lt_floor_add_one (6 / P)
    have h2 : ((Nat.floor (6 / P) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at h2
    linarith only [h1, h2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hlt
  rw [div_lt_div_iff₀ hn_pos (by norm_num)]
  have hmul : 6 < (n : ℝ) * P := (div_lt_iff₀ hP).mp hlt
  linarith only [hmul]

end SzykulaAvgReset
