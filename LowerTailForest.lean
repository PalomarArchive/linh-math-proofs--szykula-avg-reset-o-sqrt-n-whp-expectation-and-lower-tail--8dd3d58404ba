module

public import LowerTailStages

@[expose] public section

/-!
# LowerTailForest: Proposition 7.3(2) Assembly & Theorem C Small-Scale Parameter Root

Assembles the Stage-1, Stage-2, and Stage-3 lower bounds from `LowerTailStages` into:
- **Proposition 7.3(2) (`prop7_3_exact_cycle_height_lower_tail`):** Exact `2π² / x²`
  cycle–height lower tail for `δ_a` on `0 < y ≤ x ≤ (ε / 200)^7`.
- **`P_lb_b_pos` & `exists_theoremC_small_params`:** Positivity and IVT scale-pair root
  existence for Theorem C(2).
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Combinatorial & Analytic Helpers for Proposition 7.3(2) -/

private lemma getLastD_ofFn_eq_lastVal (k₀ : ℕ) :
    ∀ {t : ℕ} (w : Fin t → ℕ), (List.ofFn w).getLastD k₀ = lastVal k₀ w
  | 0, _ => by simp [lastVal]
  | t + 1, w => by
    rw [List.ofFn_succ, List.getLastD_cons]
    have ih := getLastD_ofFn_eq_lastVal (w 0) (fun i : Fin t => w i.succ)
    rw [ih]
    cases t with
    | zero => simp [lastVal]
    | succ t' => simp [lastVal, Fin.last]

private lemma sumPre_eq_sum_fin (k₀ : ℕ) :
    ∀ {t : ℕ} (w : Fin t → ℕ),
      sumPre k₀ w = ∑ i : Fin t, if _h : i.1 = 0 then k₀ else w ⟨i.1 - 1, by omega⟩
  | 0, _ => by simp [sumPre]
  | t + 1, w => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    have ih := sumPre_eq_sum_fin (w 0) (fun i : Fin t => w i.succ)
    simp only [sumPre]
    congr 1
    rw [ih]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte]; rfl
    · simp only [hi, ↓reduceDIte]
      congr 1
      exact Fin.ext (by simp; omega)

private def concatLayerSizes {s₀ T : ℕ} (k₀ : ℕ) (w₁ : Fin s₀ → ℕ) (w₂ : Fin T → ℕ) :
    Fin (s₀ + T + 1) → ℕ :=
  fun i =>
    if h0 : i.1 = 0 then k₀
    else if h1 : i.1 ≤ s₀ then w₁ ⟨i.1 - 1, by omega⟩
    else w₂ ⟨i.1 - s₀ - 1, by omega⟩

private lemma concatLayerSizes_zero {s₀ T : ℕ} (k₀ : ℕ) (w₁ : Fin s₀ → ℕ) (w₂ : Fin T → ℕ) :
    concatLayerSizes k₀ w₁ w₂ 0 = k₀ := by
  simp [concatLayerSizes]

private lemma concatLayerSizes_last {s₀ T : ℕ} (hT : 1 ≤ T) (k₀ : ℕ)
    (w₁ : Fin s₀ → ℕ) (w₂ : Fin T → ℕ) :
    concatLayerSizes k₀ w₁ w₂ (Fin.last (s₀ + T)) = lastVal (lastVal k₀ w₁) w₂ := by
  cases T with
  | zero => omega
  | succ T' =>
    simp only [concatLayerSizes, Fin.val_last, lastVal]
    have h1 : ¬ (s₀ + (T' + 1) = 0) := by omega
    have h2 : ¬ (s₀ + (T' + 1) ≤ s₀) := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    exact Fin.ext (by simp [Fin.last])

private lemma concatLayerSizes_ofFn_succ {s₀ T : ℕ} (k₀ : ℕ)
    (w₁ : Fin s₀ → ℕ) (w₂ : Fin T → ℕ) :
    List.ofFn (fun i : Fin (s₀ + T) => concatLayerSizes k₀ w₁ w₂ i.succ) =
      List.ofFn w₁ ++ List.ofFn w₂ := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro n hn1 hn2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    simp only [concatLayerSizes, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte]
    by_cases hlt : n < s₀
    · have hle : n + 1 ≤ s₀ := by omega
      simp only [hlt, hle, ↓reduceDIte, Nat.add_sub_cancel]
    · have hle : ¬ (n + 1 ≤ s₀) := by omega
      simp only [hlt, hle, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)

private lemma concatLayerSizes_sum_castSucc {s₀ T : ℕ} (hs₀ : 1 ≤ s₀) (k₀ : ℕ)
    (w₁ : Fin s₀ → ℕ) (w₂ : Fin T → ℕ) :
    ∑ t : Fin (s₀ + T), concatLayerSizes k₀ w₁ w₂ t.castSucc =
      sumPre k₀ w₁ + sumPre (lastVal k₀ w₁) w₂ := by
  rw [Fin.sum_univ_add, sumPre_eq_sum_fin, sumPre_eq_sum_fin]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [concatLayerSizes, Fin.val_castSucc, Fin.val_castAdd]
    by_cases h0 : i.1 = 0
    · simp [h0]
    · have hle : i.1 ≤ s₀ := by omega
      simp [h0, hle]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [concatLayerSizes, Fin.val_castSucc, Fin.val_natAdd]
    have h0 : ¬ (s₀ + j.1 = 0) := by omega
    by_cases hj : j.1 = 0
    · have hle : s₀ + j.1 ≤ s₀ := by omega
      simp only [hj, ↓reduceDIte]
      cases s₀ with
      | zero => omega
      | succ s₀' =>
        simp only [Nat.add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, le_refl, Nat.add_sub_cancel, lastVal]
        rfl
    · have hle : ¬ (s₀ + j.1 ≤ s₀) := by omega
      simp only [h0, hle, hj, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)

private lemma coord_le_sumPre_add_lastVal (z₀ : ℕ) :
    ∀ {t : ℕ} (w : Fin t → ℕ) (i : Fin t), w i ≤ sumPre z₀ w + lastVal z₀ w
  | 0, _, i => Fin.elim0 i
  | t + 1, w, i => by
    refine Fin.cases ?_ ?_ i
    · cases t with
      | zero => simp [lastVal]
      | succ t' =>
        simp only [sumPre]
        have h0 : w 0 ≤ sumPre (w 0) (fun j => w j.succ) := by simp [sumPre]
        omega
    · intro i'
      have hrec := coord_le_sumPre_add_lastVal (w 0) (fun j => w j.succ) i'
      cases t with
      | zero => exact Fin.elim0 i'
      | succ t' =>
        simp only [sumPre, lastVal] at hrec ⊢
        have hlast : (Fin.last t').succ = Fin.last (t' + 1) := rfl
        rw [hlast] at hrec
        omega

private lemma stirling_lower_sqrt (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * (n : ℝ)) ≤ (n.factorial : ℝ) * Real.exp (n : ℝ) / ((n : ℝ) ^ n) := by
  have hst := Stirling.le_factorial_stirling n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
  have hexp_pos : (0 : ℝ) < Real.exp (n : ℝ) := Real.exp_pos _
  rw [le_div_iff₀ hnn_pos]
  have hmul := mul_le_mul_of_nonneg_right hst hexp_pos.le
  have hsimp : Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (n : ℝ) =
      Real.sqrt (2 * Real.pi * (n : ℝ)) * (n : ℝ) ^ n := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, mul_assoc, div_mul_cancel₀ _ hexp_pos.ne']
  linarith only [hmul, hsimp]

private lemma exp_three_halves_log {x : ℝ} (hx : 0 < x) :
    Real.exp ((3 / 2 : ℝ) * Real.log (1 / x)) = 1 / (x * Real.sqrt x) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (1 / x) = 2 * Real.log (1 / Real.sqrt x) := by
    have hsq : 1 / x = (1 / Real.sqrt x) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hx.le]
    rw [hsq, Real.log_pow]; norm_num
  rw [h1, show (3 / 2 : ℝ) * (2 * Real.log (1 / Real.sqrt x)) =
      ((3 : ℕ) : ℝ) * Real.log (1 / Real.sqrt x) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log (div_pos zero_lt_one hs)]
  rw [div_pow, one_pow, show Real.sqrt x ^ 3 = Real.sqrt x ^ 2 * Real.sqrt x by ring,
    Real.sq_sqrt hx.le]

private lemma log_inv_le_four_div_fourth_root {x : ℝ} (hx : 0 < x) :
    Real.log (1 / x) ≤ 4 / Real.sqrt (Real.sqrt x) := by
  set q : ℝ := Real.sqrt (Real.sqrt x)
  have hq : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hq4 : q ^ 4 = x := by
    dsimp only [q]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x),
      Real.sq_sqrt hx.le]
  have h1 : 1 / x = (1 / q) ^ 4 := by rw [div_pow, one_pow, hq4]
  rw [h1, Real.log_pow]
  have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hq)
  push_cast
  have h4 : (4 : ℝ) * (1 / q) = 4 / q := by ring
  linarith only [h2, h4]

/-! ## Modular Stage-2 IVT & Stage-3 Block-Bound Helpers -/

private structure Stage2ScaleData (ε x ω a : ℝ) (n m s₀ T h z₀ M₁ : ℕ) where
  hε0 : 0 < ε
  hε1 : ε ≤ 1
  hx0 : 0 < x
  hx : x ≤ (ε / 200) ^ 7
  hx_le_c : x ≤ (1 / 200 : ℝ) ^ 7
  hx_le_1 : x ≤ 1
  hx_le_eps_div : x ≤ ε / (200 : ℝ) ^ 7
  hsqrt_x_pos : 0 < Real.sqrt x
  hsqrt_x_le : Real.sqrt x ≤ (ε / 200) ^ 3
  hsqrt_x_le_c : Real.sqrt x ≤ (1 / 200 : ℝ) ^ 3
  hq_pos : 0 < Real.sqrt (Real.sqrt x)
  hq_le : Real.sqrt (Real.sqrt x) ≤ 1 / 10000
  hq2 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x
  hq4 : Real.sqrt (Real.sqrt x) ^ 4 = x
  hn_pos : (0 : ℝ) < (n : ℝ)
  hsqrtn_pos : 0 < Real.sqrt (n : ℝ)
  hxsqrtn_lb : (10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3) ≤ x * Real.sqrt (n : ℝ)
  hxsqrtn_ge : (10 : ℝ) ^ 20 ≤ x * Real.sqrt (n : ℝ)
  hm'_le : ((m - s₀ : ℕ) : ℝ) ≤ x * Real.sqrt (n : ℝ)
  hm'_ge : (1 - ε / 390) * (x * Real.sqrt (n : ℝ)) ≤ ((m - s₀ : ℕ) : ℝ)
  hm'_ge_995 : (995 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ)) ≤ ((m - s₀ : ℕ) : ℝ)
  hm'_ge_1000 : (1000 : ℝ) ≤ ((m - s₀ : ℕ) : ℝ)
  hm'_pos : (0 : ℝ) < ((m - s₀ : ℕ) : ℝ)
  hT_le : (T : ℝ) ≤ (1 - ε / 200) * ((m - s₀ : ℕ) : ℝ)
  hT_ge_99 : (99 / 100 : ℝ) * ((m - s₀ : ℕ) : ℝ) ≤ (T : ℝ)
  hT_ge_985 : (985 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ)) ≤ (T : ℝ)
  hT_le_xsqrtn : (T : ℝ) ≤ x * Real.sqrt (n : ℝ)
  hT_pos : (0 : ℝ) < (T : ℝ)
  hh_ge : (ε / 200) * ((m - s₀ : ℕ) : ℝ) ≤ (h : ℝ)
  hh_ge_1 : 1 ≤ h
  hω_def : ω = Real.pi / ((m - s₀ : ℕ) : ℝ)
  hω_pos : 0 < ω
  hω_le : ω ≤ 4 / (x * Real.sqrt (n : ℝ))
  hsinω_pos : 0 < Real.sin ω
  hTω_le : (T : ℝ) * ω ≤ Real.pi * (1 - ε / 200)
  hTω_ge : Real.pi * (1 - ε / 200) - ω ≤ (T : ℝ) * ω
  hNrem_ge : (999 / 1000 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (M₁ : ℝ)
  hNrem_le : (n : ℝ) - (M₁ : ℝ) ≤ (n : ℝ)
  hNrem_pos : 0 < (n : ℝ) - (M₁ : ℝ)
  hz₀_pos : (0 : ℝ) < (z₀ : ℝ)
  hz₀_le_val : (z₀ : ℝ) ≤ (325 / 600000 : ℝ) * ε * (Real.sqrt (n : ℝ) / Real.sqrt x)
  hz₀T_2n_lb : (2 / 10 ^ 5 : ℝ) * ε * Real.sqrt (Real.sqrt x) ^ 3 ≤ (z₀ : ℝ) * (T : ℝ) / (2 * (n : ℝ))
  hθ_lo_pos : 0 < min ((5 / 1000 : ℝ) * (ε / 200)) (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ))))
  hθ_lo_le_hi : min ((5 / 1000 : ℝ) * (ε / 200)) (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)))) ≤
      (1 / 100 : ℝ) * (ε / 200)
  hθ_hi_lt_pi2 : (1 / 100 : ℝ) * (ε / 200) ≤ Real.pi / 2
  hω_tiny : (10000 : ℝ) * ω / ε ≤
      min ((5 / 1000 : ℝ) * (ε / 200)) (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ))))
  hω_lt_θlo : ω < min ((5 / 1000 : ℝ) * (ε / 200)) (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ))))

private lemma stage2_scale_data {ε x : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hx0 : 0 < x) (hx : x ≤ (ε / 200) ^ 7)
    {n m s₀ T h z₀ M₁ : ℕ} {ω a : ℝ}
    (hn_lb : (10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 8) ≤ (n : ℝ))
    (hm_def : m = Nat.floor (x * Real.sqrt n))
    (hs₀_def : s₀ = Nat.floor ((ε / 400) * x * Real.sqrt n))
    (hT_def : T = Nat.floor ((1 - ε / 200) * ((m - s₀ : ℕ) : ℝ)))
    (hh_def : h = m - (s₀ + T))
    (hω_def : ω = Real.pi / ((m - s₀ : ℕ) : ℝ))
    (ha_def : a = (3 / 2 : ℝ) * Real.log (1 / x))
    (hz₀_lo : (123 / 1000 : ℝ) * ((Real.exp a - 1) / a) * (s₀ : ℝ) ≤ (z₀ : ℝ))
    (hz₀_hi : (z₀ : ℝ) ≤ (325 / 100 : ℝ) * ((Real.exp a - 1) / a) * (s₀ : ℝ))
    (hM₁_hi : (M₁ : ℝ) ≤
      ((184 / 10 : ℝ) * ((Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2) + (21 / 100 : ℝ)) *
        (s₀ : ℝ) ^ 2) :
    Stage2ScaleData ε x ω a n m s₀ T h z₀ M₁ := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx_le_c : x ≤ (1 / 200 : ℝ) ^ 7 :=
    le_trans hx (pow_le_pow_left₀ (by positivity) (by linarith only [hε1]) 7)
  have hx_le_1 : x ≤ 1 := le_trans hx_le_c (by norm_num)
  have hx_le_eps_div : x ≤ ε / (200 : ℝ) ^ 7 := by
    have he7 : ε ^ 7 ≤ ε := by
      calc ε ^ 7 ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
        _ = ε := pow_one _
    calc x ≤ (ε / 200) ^ 7 := hx
      _ = ε ^ 7 / (200 : ℝ) ^ 7 := div_pow _ _ _
      _ ≤ ε / (200 : ℝ) ^ 7 := div_le_div_of_nonneg_right he7 (by positivity)
  have hsqrt_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_x_le : Real.sqrt x ≤ (ε / 200) ^ 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h76 : (ε / 200) ^ 7 ≤ (ε / 200) ^ 6 := by
      have hle1 : ε / 200 ≤ 1 := by linarith only [hε1]
      have h7 : (ε / 200) ^ 7 = (ε / 200) ^ 6 * (ε / 200) := by ring
      nlinarith only [h7, hle1, pow_nonneg (by positivity : (0 : ℝ) ≤ ε / 200) 6]
    have hsq : ((ε / 200) ^ 3) ^ 2 = (ε / 200) ^ 6 := by ring
    linarith only [hx, h76, hsq]
  have hsqrt_x_le_c : Real.sqrt x ≤ (1 / 200 : ℝ) ^ 3 :=
    le_trans hsqrt_x_le (pow_le_pow_left₀ (by positivity) (by linarith only [hε1]) 3)
  let q : ℝ := Real.sqrt (Real.sqrt x)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hsqrt_x_pos
  have hq2 : q ^ 2 = Real.sqrt x := Real.sq_sqrt hsqrt_x_pos.le
  have hq4 : q ^ 4 = x := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = Real.sqrt x ^ 2 := by rw [hq2]
      _ = x := Real.sq_sqrt hx0.le
  have hq_le : q ≤ 1 / 10000 := by
    have hq4_le : q ^ 4 ≤ (1 / 10000 : ℝ) ^ 4 := by
      rw [hq4]; exact le_trans hx_le_c (by norm_num)
    have hq2_le : q ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by
      have h1 : Real.sqrt ((q ^ 2) ^ 2) ≤ Real.sqrt (((1 / 10000 : ℝ) ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [hq4_le, show (q ^ 2) ^ 2 = q ^ 4 by ring,
          show ((1 / 10000 : ℝ) ^ 2) ^ 2 = (1 / 10000 : ℝ) ^ 4 by ring])
      rwa [Real.sqrt_sq (sq_nonneg q), Real.sqrt_sq (by norm_num)] at h1
    have h2 : Real.sqrt (q ^ 2) ≤ Real.sqrt ((1 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hq2_le
    rwa [Real.sqrt_sq hq_pos.le, Real.sqrt_sq (by norm_num)] at h2
  have hexp_a : Real.exp a = 1 / (x * Real.sqrt x) := by
    rw [ha_def]; exact exp_three_halves_log hx0
  have ha_ge_15 : (15 : ℝ) ≤ a := by
    rw [ha_def]
    have hlog10 : (10 : ℝ) ≤ Real.log (1 / x) := by
      rw [Real.le_log_iff_exp_le (div_pos zero_lt_one hx0)]
      have he10 : Real.exp 10 ≤ (3 : ℝ) ^ 10 := by
        calc Real.exp 10 = Real.exp ((10 : ℕ) * (1 : ℝ)) := by norm_num
          _ = Real.exp 1 ^ 10 := Real.exp_nat_mul 1 10
          _ ≤ 3 ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 10
      have hinv : (200 : ℝ) ^ 7 ≤ 1 / x := by
        rw [le_div_iff₀ hx0]
        have hmul := mul_le_mul_of_nonneg_left hx_le_c (by positivity : (0 : ℝ) ≤ (200 : ℝ) ^ 7)
        have hprod : (200 : ℝ) ^ 7 * (1 / 200 : ℝ) ^ 7 = 1 := by norm_num
        linarith only [hmul, hprod]
      linarith only [he10, hinv, show (3 : ℝ) ^ 10 ≤ (200 : ℝ) ^ 7 by norm_num]
    linarith only [hlog10]
  have ha_pos : 0 < a := by linarith only [ha_ge_15]
  have ha_le : a ≤ 6 / q := by
    rw [ha_def]
    have h := log_inv_le_four_div_fourth_root hx0
    have h6 : (3 / 2 : ℝ) * (4 / q) = 6 / q := by ring
    linarith only [h, h6]
  have hexp_a_ge : (10 : ℝ) ^ 20 ≤ Real.exp a := by
    rw [hexp_a, le_div_iff₀ (mul_pos hx0 hsqrt_x_pos)]
    have hmul : x * Real.sqrt x ≤ (1 / 200 : ℝ) ^ 7 * (1 / 200 : ℝ) ^ 3 :=
      mul_le_mul hx_le_c hsqrt_x_le_c hsqrt_x_pos.le (by positivity)
    have hnum : (10 : ℝ) ^ 20 * ((1 / 200 : ℝ) ^ 7 * (1 / 200 : ℝ) ^ 3) ≤ 1 := by norm_num
    nlinarith only [hmul, hnum]
  have hsqrtn_lb : (10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 4) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n)]
    calc ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 4)) ^ 2
        = (10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 8) := by ring
      _ ≤ (n : ℝ) := hn_lb
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_lb
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hxsqrtn_lb : (10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3) ≤ x * Real.sqrt (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hsqrtn_lb hx0.le
    have hsimp : x * ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 4)) = (10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3) := by
      field_simp [hx0.ne', hε0.ne']
    linarith only [h, hsimp]
  have hxsqrtn_ge : (10 : ℝ) ^ 20 ≤ x * Real.sqrt (n : ℝ) := by
    have hx3 : x ^ 3 ≤ (1 / 200 : ℝ) ^ 21 := by
      calc x ^ 3 ≤ ((1 / 200 : ℝ) ^ 7) ^ 3 := pow_le_pow_left₀ hx0.le hx_le_c 3
        _ = (1 / 200 : ℝ) ^ 21 := by ring
    have he6 : ε ^ 6 ≤ 1 := pow_le_one₀ hε0.le hε1
    have hden : ε ^ 6 * x ^ 3 ≤ (1 / 200 : ℝ) ^ 21 := by
      nlinarith only [he6, hx3, pow_nonneg hx0.le 3]
    have h1 : (10 : ℝ) ^ 20 ≤ (10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hden, show (10 : ℝ) ^ 20 * (1 / 200 : ℝ) ^ 21 ≤ (10 : ℝ) ^ 8 by norm_num]
    linarith only [h1, hxsqrtn_lb]
  have h1_le_eps_xsqrtn : (1 : ℝ) ≤ (ε / 40000) * (x * Real.sqrt (n : ℝ)) := by
    have hx3 : x ^ 3 ≤ ε ^ 3 / (200 : ℝ) ^ 21 := by
      calc x ^ 3 ≤ (ε / (200 : ℝ) ^ 7) ^ 3 := pow_le_pow_left₀ hx0.le hx_le_eps_div 3
        _ = ε ^ 3 / (200 : ℝ) ^ 21 := by rw [div_pow]; ring
    have hden : ε ^ 5 * x ^ 3 ≤ 1 / (200 : ℝ) ^ 21 := by
      have he8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε0.le hε1
      have h1 : ε ^ 5 * x ^ 3 ≤ ε ^ 8 / (200 : ℝ) ^ 21 := by
        have := mul_le_mul_of_nonneg_left hx3 (pow_nonneg hε0.le 5)
        linarith only [this, show ε ^ 5 * (ε ^ 3 / (200 : ℝ) ^ 21) = ε ^ 8 / (200 : ℝ) ^ 21 by ring]
      have h2 : ε ^ 8 / (200 : ℝ) ^ 21 ≤ 1 / (200 : ℝ) ^ 21 :=
        div_le_div_of_nonneg_right he8 (by positivity)
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hxsqrtn_lb (by positivity : (0 : ℝ) ≤ ε / 40000)
    have hsimp : (ε / 40000) * ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3)) =
        (10 : ℝ) ^ 8 / (40000 * (ε ^ 5 * x ^ 3)) := by field_simp [hε0.ne', hx0.ne']
    have hge : (1 : ℝ) ≤ (10 : ℝ) ^ 8 / (40000 * (ε ^ 5 * x ^ 3)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hden, show (40000 : ℝ) * (1 / (200 : ℝ) ^ 21) ≤ (10 : ℝ) ^ 8 by norm_num]
    linarith only [hmul, hsimp, hge]
  have hm_le : (m : ℝ) ≤ x * Real.sqrt (n : ℝ) := by
    rw [hm_def]; exact Nat.floor_le (by positivity)
  have hm_ge : x * Real.sqrt (n : ℝ) - 1 ≤ (m : ℝ) := by
    rw [hm_def]; linarith [Nat.lt_floor_add_one (x * Real.sqrt (n : ℝ))]
  have hs₀_le : (s₀ : ℝ) ≤ (ε / 400) * x * Real.sqrt (n : ℝ) := by
    rw [hs₀_def]; exact Nat.floor_le (by positivity)
  have hs₀_ge : (ε / 400) * x * Real.sqrt (n : ℝ) - 1 ≤ (s₀ : ℝ) := by
    rw [hs₀_def]; linarith [Nat.lt_floor_add_one ((ε / 400) * x * Real.sqrt (n : ℝ))]
  have hs₀_ge_99 : (99 / 100 : ℝ) * ((ε / 400) * x * Real.sqrt (n : ℝ)) ≤ (s₀ : ℝ) := by
    linarith only [hs₀_ge, h1_le_eps_xsqrtn]
  have hs₀_le_m : s₀ ≤ m := by
    rw [hs₀_def, hm_def]
    exact Nat.floor_mono (by
      have h1 : ε / 400 ≤ 1 := by linarith only [hε1]
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hx0.le hsqrtn_pos.le)
      linarith only [h2, show (ε / 400) * (x * Real.sqrt (n : ℝ)) = ε / 400 * x * Real.sqrt (n : ℝ) by ring])
  let m' : ℕ := m - s₀
  have hm'_cast : (m' : ℝ) = (m : ℝ) - (s₀ : ℝ) := Nat.cast_sub hs₀_le_m
  have hm'_le : (m' : ℝ) ≤ x * Real.sqrt (n : ℝ) := by
    rw [hm'_cast]; linarith only [hm_le, Nat.cast_nonneg (α := ℝ) s₀]
  have hm'_ge : (1 - ε / 390) * (x * Real.sqrt (n : ℝ)) ≤ (m' : ℝ) := by
    rw [hm'_cast]
    nlinarith only [hm_ge, hs₀_le, h1_le_eps_xsqrtn, hε0, hx0, hsqrtn_pos]
  have hm'_ge_995 : (995 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ)) ≤ (m' : ℝ) := by
    have h1 : (995 / 1000 : ℝ) ≤ 1 - ε / 390 := by linarith only [hε1]
    nlinarith only [hm'_ge, h1, hx0, hsqrtn_pos]
  have hm'_ge_1000 : (1000 : ℝ) ≤ (m' : ℝ) := by
    nlinarith only [hm'_ge_995, hxsqrtn_ge]
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by linarith only [hm'_ge_1000]
  have hT_le : (T : ℝ) ≤ (1 - ε / 200) * (m' : ℝ) := by
    rw [hT_def]; exact Nat.floor_le (by nlinarith only [hε1, hm'_pos])
  have hT_ge : (1 - ε / 200) * (m' : ℝ) - 1 ≤ (T : ℝ) := by
    rw [hT_def]
    have hlt := Nat.lt_floor_add_one ((1 - ε / 200) * (m' : ℝ))
    linarith only [hlt]
  have hT_le_m' : T ≤ m' := by
    rw [hT_def]
    exact Nat.floor_le_of_le (by nlinarith only [hε0, hm'_pos])
  have hT_ge_99 : (99 / 100 : ℝ) * (m' : ℝ) ≤ (T : ℝ) := by
    nlinarith only [hT_ge, hε1, hm'_ge_1000]
  have hT_ge_985 : (985 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ)) ≤ (T : ℝ) := by
    nlinarith only [hT_ge_99, hm'_ge_995]
  have hT_le_xsqrtn : (T : ℝ) ≤ x * Real.sqrt (n : ℝ) := by
    nlinarith only [hT_le, hm'_le, hε0, hm'_pos]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by nlinarith only [hT_ge_99, hm'_ge_1000]
  have hh_eq : h = m' - T := by rw [hh_def]; dsimp only [m']; omega
  have hh_cast : (h : ℝ) = (m' : ℝ) - (T : ℝ) := by rw [hh_eq]; exact Nat.cast_sub hT_le_m'
  have hh_ge : (ε / 200) * (m' : ℝ) ≤ (h : ℝ) := by rw [hh_cast]; linarith only [hT_le]
  have hh_ge_1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ (h : ℝ) := by
      have h1 : (ε / 200) * (m' : ℝ) ≥ (ε / 200) * ((995 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hm'_ge_995 (by positivity)
      linarith only [hh_ge, h1, h1_le_eps_xsqrtn]
    exact_mod_cast this
  have hω_pos : 0 < ω := by rw [hω_def]; exact div_pos hpi_pos hm'_pos
  have hω_le : ω ≤ 4 / (x * Real.sqrt (n : ℝ)) := by
    rw [hω_def, div_le_div_iff₀ hm'_pos (mul_pos hx0 hsqrtn_pos)]
    have h1 : Real.pi * (x * Real.sqrt (n : ℝ)) ≤ 3.15 * (x * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hpi_lt.le (mul_nonneg hx0.le hsqrtn_pos.le)
    nlinarith only [h1, hm'_ge_995, hx0, hsqrtn_pos]
  have hω_lt_pi : ω < Real.pi := by
    rw [hω_def, div_lt_iff₀ hm'_pos]; nlinarith only [hpi_pos, hm'_ge_1000]
  have hsinω_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω_pos hω_lt_pi
  have hTω_le : (T : ℝ) * ω ≤ Real.pi * (1 - ε / 200) := by
    rw [hω_def, mul_div_assoc', div_le_iff₀ hm'_pos]
    nlinarith only [hT_le, hpi_pos]
  have hTω_ge : Real.pi * (1 - ε / 200) - ω ≤ (T : ℝ) * ω := by
    rw [hω_def]
    have h1 := mul_le_mul_of_nonneg_right hT_ge (div_nonneg hpi_pos.le hm'_pos.le)
    have h2 : ((1 - ε / 200) * (m' : ℝ) - 1) * (Real.pi / (m' : ℝ)) =
        Real.pi * (1 - ε / 200) - Real.pi / (m' : ℝ) := by field_simp [hm'_pos.ne']
    linarith only [h1, h2]
  have hM₁_le : (M₁ : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) := by
    have hsa_le : (Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2 ≤ Real.exp a := by
      have h1 : 1 - Real.exp (-a) ≤ 1 := by linarith [Real.exp_pos (-a)]
      have h2 : (Real.exp a - 1) * (1 - Real.exp (-a)) ≤ Real.exp a := by
        nlinarith only [h1, hexp_a_ge]
      have h3 : (1 : ℝ) ≤ a ^ 2 := by nlinarith only [ha_ge_15]
      rw [div_le_iff₀ (pow_pos ha_pos 2)]
      nlinarith only [h2, h3, hexp_a_ge]
    have hcoeff : (184 / 10 : ℝ) * ((Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2) + (21 / 100 : ℝ) ≤
        19 * Real.exp a := by linarith only [hsa_le, hexp_a_ge]
    have hs0_sq : (s₀ : ℝ) ^ 2 ≤ (ε / 400) ^ 2 * x ^ 2 * (n : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg s₀) hs₀_le 2
      have h2 : ((ε / 400) * x * Real.sqrt (n : ℝ)) ^ 2 = (ε / 400) ^ 2 * x ^ 2 * (n : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      linarith only [h1, h2]
    have hexp_x2 : Real.exp a * x ^ 2 = Real.sqrt x := by
      rw [hexp_a]; field_simp [hx0.ne', hsqrt_x_pos.ne']; rw [Real.sq_sqrt hx0.le]
    have hM1_1 : (M₁ : ℝ) ≤ 19 * Real.exp a * ((ε / 400) ^ 2 * x ^ 2 * (n : ℝ)) :=
      le_trans hM₁_hi (mul_le_mul hcoeff hs0_sq (sq_nonneg _) (by positivity))
    have hM1_2 : 19 * Real.exp a * ((ε / 400) ^ 2 * x ^ 2 * (n : ℝ)) =
        19 * (ε / 400) ^ 2 * Real.sqrt x * (n : ℝ) := by
      calc 19 * Real.exp a * ((ε / 400) ^ 2 * x ^ 2 * (n : ℝ))
          = 19 * (ε / 400) ^ 2 * (Real.exp a * x ^ 2) * (n : ℝ) := by ring
        _ = 19 * (ε / 400) ^ 2 * Real.sqrt x * (n : ℝ) := by rw [hexp_x2]
    have hsmall : 19 * (ε / 400) ^ 2 * Real.sqrt x ≤ 1 / 1000 := by
      have he2 : (ε / 400) ^ 2 ≤ (1 / 400 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hε1]) 2
      have hmul := mul_le_mul he2 hsqrt_x_le_c hsqrt_x_pos.le (by positivity)
      nlinarith only [hmul, show (19 : ℝ) * ((1 / 400 : ℝ) ^ 2 * (1 / 200 : ℝ) ^ 3) ≤ 1 / 1000 by norm_num]
    nlinarith only [hM1_1, hM1_2, hsmall, hn_pos]
  have hNrem_ge : (999 / 1000 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (M₁ : ℝ) := by linarith only [hM₁_le]
  have hNrem_le : (n : ℝ) - (M₁ : ℝ) ≤ (n : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) M₁]
  have hNrem_pos : 0 < (n : ℝ) - (M₁ : ℝ) := by linarith only [hNrem_ge, hn_pos]
  have hz₀_ge_val : (12 / 100 : ℝ) * (ε / 400) * (1 / (x * Real.sqrt x) / a) * (x * Real.sqrt (n : ℝ)) ≤ (z₀ : ℝ) := by
    have h1 : (99 / 100 : ℝ) * Real.exp a ≤ Real.exp a - 1 := by linarith only [hexp_a_ge]
    have h2 : (99 / 100 : ℝ) * (1 / (x * Real.sqrt x)) / a ≤ (Real.exp a - 1) / a := by
      rw [← hexp_a]; exact div_le_div_of_nonneg_right h1 ha_pos.le
    have hfa_nn : 0 ≤ (Real.exp a - 1) / a := by
      have : 0 ≤ Real.exp a - 1 := by linarith only [hexp_a_ge]
      exact div_nonneg this ha_pos.le
    have h3 : (123 / 1000 : ℝ) * ((99 / 100 : ℝ) * (1 / (x * Real.sqrt x)) / a) *
        ((99 / 100 : ℝ) * ((ε / 400) * x * Real.sqrt (n : ℝ))) ≤ (z₀ : ℝ) := by
      have ha : (123 / 1000 : ℝ) * ((99 / 100 : ℝ) * (1 / (x * Real.sqrt x)) / a) ≤
          (123 / 1000 : ℝ) * ((Real.exp a - 1) / a) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hb := mul_le_mul ha hs₀_ge_99 (by positivity) (mul_nonneg (by norm_num) hfa_nn)
      linarith only [hb, hz₀_lo]
    have h4 : (12 / 100 : ℝ) ≤ (123 / 1000 : ℝ) * (99 / 100 : ℝ) * (99 / 100 : ℝ) := by norm_num
    have h5 : (123 / 1000 : ℝ) * ((99 / 100 : ℝ) * (1 / (x * Real.sqrt x)) / a) *
        ((99 / 100 : ℝ) * ((ε / 400) * x * Real.sqrt (n : ℝ))) =
        ((123 / 1000 : ℝ) * (99 / 100 : ℝ) * (99 / 100 : ℝ)) *
          ((ε / 400) * (1 / (x * Real.sqrt x) / a) * (x * Real.sqrt (n : ℝ))) := by ring
    nlinarith only [h3, h4, h5, show (0 : ℝ) ≤ (ε / 400) * (1 / (x * Real.sqrt x) / a) * (x * Real.sqrt (n : ℝ)) by positivity]
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := lt_of_lt_of_le (by positivity) hz₀_ge_val
  have hz₀_le_val : (z₀ : ℝ) ≤ (325 / 600000 : ℝ) * ε * (Real.sqrt (n : ℝ) / Real.sqrt x) := by
    have hfa_le : (Real.exp a - 1) / a ≤ Real.exp a / 15 := by
      have h1 : Real.exp a - 1 ≤ Real.exp a := by linarith
      calc (Real.exp a - 1) / a ≤ Real.exp a / a := div_le_div_of_nonneg_right h1 ha_pos.le
        _ ≤ Real.exp a / 15 := div_le_div_of_nonneg_left (Real.exp_pos a).le (by norm_num) ha_ge_15
    have h1 : (z₀ : ℝ) ≤ (325 / 100 : ℝ) * (Real.exp a / 15) * ((ε / 400) * x * Real.sqrt (n : ℝ)) := by
      have ha : (325 / 100 : ℝ) * ((Real.exp a - 1) / a) ≤ (325 / 100 : ℝ) * (Real.exp a / 15) :=
        mul_le_mul_of_nonneg_left hfa_le (by norm_num)
      have hb := mul_le_mul ha hs₀_le (Nat.cast_nonneg s₀) (by positivity)
      linarith only [hb, hz₀_hi]
    have h2 : (325 / 100 : ℝ) * (Real.exp a / 15) * ((ε / 400) * x * Real.sqrt (n : ℝ)) =
        (325 / 600000 : ℝ) * ε * (Real.sqrt (n : ℝ) / Real.sqrt x) := by
      rw [hexp_a]; field_simp [hx0.ne', hsqrt_x_pos.ne']; ring
    linarith only [h1, h2]
  have hz₀T_2n_lb : (2 / 10 ^ 5 : ℝ) * ε * q ^ 3 ≤ (z₀ : ℝ) * (T : ℝ) / (2 * (n : ℝ)) := by
    have h1 := mul_le_mul hz₀_ge_val hT_ge_985 (by positivity) (by positivity)
    have h2 : ((12 / 100 : ℝ) * (ε / 400) * (1 / (x * Real.sqrt x) / a) * (x * Real.sqrt (n : ℝ))) *
        ((985 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ))) / (2 * (n : ℝ)) =
        (12 / 100 * 985 / 1000 / 800 : ℝ) * ε * (Real.sqrt x / a) := by
      field_simp [hx0.ne', hsqrt_x_pos.ne', ha_pos.ne', hn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hx0.le]; ring
    have h3 : q ^ 3 / 6 ≤ Real.sqrt x / a := by
      rw [div_le_div_iff₀ (by norm_num) ha_pos, ← hq2]
      have hmul := mul_le_mul_of_nonneg_left ha_le (pow_nonneg hq_pos.le 3)
      have hsimp : q ^ 3 * (6 / q) = 6 * q ^ 2 := by field_simp [hq_pos.ne']
      linarith only [hmul, hsimp]
    have h4 : (12 / 100 * 985 / 1000 / 800 : ℝ) * ε * (Real.sqrt x / a) ≤ (z₀ : ℝ) * (T : ℝ) / (2 * (n : ℝ)) := by
      have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      linarith only [this, h2]
    have h5 : (2 / 10 ^ 5 : ℝ) * ε * q ^ 3 ≤ (12 / 100 * 985 / 1000 / 800 : ℝ) * ε * (q ^ 3 / 6) := by
      have hnum : (2 / 10 ^ 5 : ℝ) ≤ (12 / 100 * 985 / 1000 / 800 : ℝ) / 6 := by norm_num
      nlinarith only [hnum, hε0, pow_pos hq_pos 3]
    have h6 : (12 / 100 * 985 / 1000 / 800 : ℝ) * ε * (q ^ 3 / 6) ≤
        (12 / 100 * 985 / 1000 / 800 : ℝ) * ε * (Real.sqrt x / a) := by gcongr
    linarith only [h4, h5, h6]
  let θ_hi : ℝ := (1 / 100 : ℝ) * (ε / 200)
  let θ_lo : ℝ := min ((5 / 1000 : ℝ) * (ε / 200)) (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ))))
  have hθ_lo_pos : 0 < θ_lo := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hθ_lo_le_hi : θ_lo ≤ θ_hi := le_trans (min_le_left _ _) (by dsimp only [θ_hi]; linarith only [hε0])
  have hθ_hi_lt_pi2 : θ_hi ≤ Real.pi / 2 := by dsimp only [θ_hi]; linarith only [hε1, hpi_gt]
  have hω_tiny : (10000 : ℝ) * ω / ε ≤ θ_lo := by
    have hω_ub : (10000 : ℝ) * ω / ε ≤ (4 / 10 ^ 4 : ℝ) * ε ^ 5 * x ^ 3 := by
      have h1 : ω ≤ 4 / ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3)) :=
        le_trans hω_le (div_le_div_of_nonneg_left (by norm_num) (by positivity) hxsqrtn_lb)
      have h2 : (10000 : ℝ) * (4 / ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3))) / ε =
          (4 / 10 ^ 4 : ℝ) * ε ^ 5 * x ^ 3 := by field_simp [hε0.ne', hx0.ne']; ring
      have h3 : (10000 : ℝ) * ω / ε ≤
          (10000 : ℝ) * (4 / ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3))) / ε := by gcongr
      linarith only [h2, h3]
    refine le_min ?_ ?_
    · have hx3 : x ^ 3 ≤ (1 / 200 : ℝ) ^ 21 := by
        calc x ^ 3 ≤ ((1 / 200 : ℝ) ^ 7) ^ 3 := pow_le_pow_left₀ hx0.le hx_le_c 3
          _ = (1 / 200 : ℝ) ^ 21 := by ring
      have he4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
      have h1 : ε ^ 5 * x ^ 3 ≤ ε * (1 / 200 : ℝ) ^ 21 := by
        have := mul_le_mul he4 hx3 (pow_nonneg hx0.le 3) (by positivity)
        nlinarith only [this, hε0, show ε ^ 5 * x ^ 3 = ε * (ε ^ 4 * x ^ 3) by ring]
      have h2 : (4 / 10 ^ 4 : ℝ) * ε ^ 5 * x ^ 3 ≤ (5 / 1000 : ℝ) * (ε / 200) := by
        nlinarith only [h1, hε0, show (4 / 10 ^ 4 : ℝ) * (1 / 200 : ℝ) ^ 21 ≤ (5 / 1000 : ℝ) * (1 / 200) by norm_num]
      linarith only [hω_ub, h2]
    · rw [Real.le_sqrt (by positivity) (by positivity)]
      have hsq : ((10000 : ℝ) * ω / ε) ^ 2 ≤ ((4 / 10 ^ 4 : ℝ) * ε ^ 5 * x ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hω_ub 2
      have hq3_ge : x ≤ q ^ 3 := by
        have hq_le_1 : q ≤ 1 := le_trans hq_le (by norm_num)
        have : q ^ 4 ≤ q ^ 3 := by
          have := mul_le_mul_of_nonneg_left hq_le_1 (pow_nonneg hq_pos.le 3)
          linarith only [this, show q ^ 3 * q = q ^ 4 by ring, show q ^ 3 * 1 = q ^ 3 by ring]
        linarith only [this, hq4]
      have hx5 : x ^ 5 ≤ (1 / 200 : ℝ) ^ 35 := by
        calc x ^ 5 ≤ ((1 / 200 : ℝ) ^ 7) ^ 5 := pow_le_pow_left₀ hx0.le hx_le_c 5
          _ = (1 / 200 : ℝ) ^ 35 := by ring
      have he9 : ε ^ 9 ≤ 1 := pow_le_one₀ hε0.le hε1
      have h1 : ε ^ 10 * x ^ 6 ≤ ε * q ^ 3 * (1 / 200 : ℝ) ^ 35 := by
        have hm1 : ε ^ 9 * x ^ 5 ≤ (1 / 200 : ℝ) ^ 35 := by nlinarith only [he9, hx5, pow_nonneg hx0.le 5]
        have hm2 := mul_le_mul (by nlinarith only [hq3_ge, hε0] : ε * x ≤ ε * q ^ 3) hm1
          (by positivity) (by positivity)
        linarith only [hm2, show (ε * x) * (ε ^ 9 * x ^ 5) = ε ^ 10 * x ^ 6 by ring]
      have h2 : ((4 / 10 ^ 4 : ℝ) * ε ^ 5 * x ^ 3) ^ 2 ≤ (1 / 4 : ℝ) * ((2 / 10 ^ 5 : ℝ) * ε * q ^ 3) := by
        have h3 : ((4 / 10 ^ 4 : ℝ) * ε ^ 5 * x ^ 3) ^ 2 = (4 / 10 ^ 4 : ℝ) ^ 2 * (ε ^ 10 * x ^ 6) := by ring
        have hnum : (4 / 10 ^ 4 : ℝ) ^ 2 * (1 / 200 : ℝ) ^ 35 ≤ (1 / 4 : ℝ) * (2 / 10 ^ 5 : ℝ) := by norm_num
        nlinarith only [h1, h3, hnum, hε0, pow_pos hq_pos 3]
      have h4 : (1 / 4 : ℝ) * ((2 / 10 ^ 5 : ℝ) * ε * q ^ 3) ≤ (z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)) := by
        have : (z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)) = (1 / 4 : ℝ) * ((z₀ : ℝ) * (T : ℝ) / (2 * (n : ℝ))) := by ring
        linarith only [this, hz₀T_2n_lb]
      linarith only [hsq, h2, h4]
  have hω_lt_θlo : ω < θ_lo := by
    have : ω < (10000 : ℝ) * ω / ε := by rw [lt_div_iff₀ hε0]; nlinarith only [hω_pos, hε1]
    linarith only [this, hω_tiny]
  exact ⟨hε0, hε1, hx0, hx, hx_le_c, hx_le_1, hx_le_eps_div, hsqrt_x_pos, hsqrt_x_le, hsqrt_x_le_c,
    hq_pos, hq_le, hq2, hq4, hn_pos, hsqrtn_pos, hxsqrtn_lb, hxsqrtn_ge, hm'_le, hm'_ge,
    hm'_ge_995, hm'_ge_1000, hm'_pos, hT_le, hT_ge_99, hT_ge_985, hT_le_xsqrtn, hT_pos, hh_ge,
    hh_ge_1, hω_def, hω_pos, hω_le, hsinω_pos, hTω_le, hTω_ge, hNrem_ge, hNrem_le, hNrem_pos,
    hz₀_pos, hz₀_le_val, hz₀T_2n_lb, hθ_lo_pos, hθ_lo_le_hi, hθ_hi_lt_pi2, hω_tiny, hω_lt_θlo⟩

private lemma stage2_trig_signs {ε x ω a : ℝ} {n m s₀ T h z₀ M₁ : ℕ}
    (d : Stage2ScaleData ε x ω a n m s₀ T h z₀ M₁)
    {θ : ℝ}
    (hθ : θ ∈ Set.Icc (min ((5 / 1000 : ℝ) * (ε / 200)) (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)))))
      ((1 / 100 : ℝ) * (ε / 200))) :
    Real.sin (2 * (θ + (T : ℝ) * ω)) - Real.sin (2 * θ) ≤ 0 ∧
    Real.sin (2 * (θ + (T : ℝ) * ω) - ω) - Real.sin (2 * θ - ω) ≤ 0 ∧
    θ + (T : ℝ) * ω < Real.pi ∧
    Real.pi * (1 - ε / 200) < θ + (T : ℝ) * ω := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hθ_pos : 0 < θ := lt_of_lt_of_le d.hθ_lo_pos hθ.1
  have hθ_gt_ω : ω < θ := lt_of_lt_of_le d.hω_lt_θlo hθ.1
  have hθT_lt_pi : θ + (T : ℝ) * ω < Real.pi := by
    nlinarith only [hθ.2, d.hTω_le, d.hε0, hpi_gt]
  have hθT_gt : Real.pi * (1 - ε / 200) < θ + (T : ℝ) * ω := by
    linarith only [hθ_gt_ω, d.hTω_ge]
  have h2θ_lt_pi : 2 * θ < Real.pi := by linarith only [hθ.2, d.hε1, hpi_gt]
  have hsin2θ : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ_pos]) h2θ_lt_pi
  have hsin2θw : 0 < Real.sin (2 * θ - ω) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [hθ_gt_ω, hθ_pos]) (by linarith only [h2θ_lt_pi, d.hω_pos])
  have h2θT_gt_pi : Real.pi < 2 * (θ + (T : ℝ) * ω) := by
    nlinarith only [hθT_gt, d.hε1, hpi_gt]
  have h2θT_lt_2pi : 2 * (θ + (T : ℝ) * ω) < 2 * Real.pi := by linarith only [hθT_lt_pi]
  have hω_small : ω < 1 / 10 := by
    have := le_trans d.hω_le (div_le_div_of_nonneg_left (by norm_num) (by positivity) d.hxsqrtn_ge)
    linarith only [this, show (4 : ℝ) / (10 : ℝ) ^ 20 < 1 / 10 by norm_num]
  have h2θTw_gt_pi : Real.pi < 2 * (θ + (T : ℝ) * ω) - ω := by
    nlinarith only [hθT_gt, d.hε1, hpi_gt, hω_small]
  have h2θTw_lt_2pi : 2 * (θ + (T : ℝ) * ω) - ω < 2 * Real.pi := by linarith only [h2θT_lt_2pi, d.hω_pos]
  have hsin2θT : Real.sin (2 * (θ + (T : ℝ) * ω)) < 0 := by
    have h1 : 0 < Real.sin (2 * Real.pi - 2 * (θ + (T : ℝ) * ω)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [h2θT_lt_2pi]) (by linarith only [h2θT_gt_pi])
    rw [Real.sin_two_pi_sub] at h1; linarith only [h1]
  have hsin2θTw : Real.sin (2 * (θ + (T : ℝ) * ω) - ω) < 0 := by
    have h1 : 0 < Real.sin (2 * Real.pi - (2 * (θ + (T : ℝ) * ω) - ω)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [h2θTw_lt_2pi]) (by linarith only [h2θTw_gt_pi])
    rw [Real.sin_two_pi_sub] at h1; linarith only [h1]
  exact ⟨by linarith only [hsin2θT, hsin2θ], by linarith only [hsin2θTw, hsin2θw],
    hθT_lt_pi, hθT_gt⟩

private lemma stage2_ivt_existence {ε x ω a : ℝ} {n m s₀ T h z₀ M₁ : ℕ}
    (d : Stage2ScaleData ε x ω a n m s₀ T h z₀ M₁) :
    ∃ θ₀ ∈ Set.Icc (min ((5 / 1000 : ℝ) * (ε / 200)) (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)))))
        ((1 / 100 : ℝ) * (ε / 200)),
      let C := (z₀ : ℝ) / Real.sin θ₀ ^ 2
      tailSum (fun j => C * Real.sin (θ₀ + (j : ℝ) * ω) ^ 2) 0 T +
        (C * Real.sin (θ₀ + (T : ℝ) * ω) ^ 2) ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) -
        ((n : ℝ) - (M₁ : ℝ)) = 0 := by
  let θ_hi : ℝ := (1 / 100 : ℝ) * (ε / 200)
  let θ_lo : ℝ := min ((5 / 1000 : ℝ) * (ε / 200)) (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ))))
  let N_rem : ℝ := (n : ℝ) - (M₁ : ℝ)
  let C_fn : ℝ → ℝ := fun θ => (z₀ : ℝ) / Real.sin θ ^ 2
  let M2_fn : ℝ → ℝ := fun θ => tailSum (fun j => C_fn θ * Real.sin (θ + (j : ℝ) * ω) ^ 2) 0 T
  let F : ℝ → ℝ := fun θ =>
    M2_fn θ + (C_fn θ * Real.sin (θ + (T : ℝ) * ω) ^ 2) ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) - N_rem
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hM2_formula : ∀ θ, M2_fn θ = C_fn θ * ∑ j ∈ Finset.range T, Real.sin (θ + (j : ℝ) * ω) ^ 2 := by
    intro θ; dsimp only [M2_fn, tailSum]; simp only [zero_add, ← Finset.mul_sum]
  have hF_cont : ContinuousOn F (Set.Icc θ_lo θ_hi) := by
    intro θ hθ
    have hθ_pos : 0 < θ := lt_of_lt_of_le d.hθ_lo_pos hθ.1
    have hsinθ : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_of_le_of_lt (le_trans hθ.2 d.hθ_hi_lt_pi2) (by linarith only [hpi_pos]))).ne'
    have hC_cont : ContinuousAt C_fn θ :=
      continuousAt_const.div (Real.continuous_sin.continuousAt.pow 2) (pow_ne_zero 2 hsinθ)
    have hM2_cont : ContinuousAt M2_fn θ := by
      have heq : M2_fn = fun t => C_fn t * ∑ j ∈ Finset.range T, Real.sin (t + (j : ℝ) * ω) ^ 2 :=
        funext hM2_formula
      rw [heq]
      have hsum_cont : Continuous (fun t : ℝ => ∑ j ∈ Finset.range T, Real.sin (t + (j : ℝ) * ω) ^ 2) := by
        induction (Finset.range T) using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact ((Real.continuous_sin.comp (continuous_id.add continuous_const)).pow 2).add ih
      exact hC_cont.mul hsum_cont.continuousAt
    have hμT_cont : ContinuousAt (fun t => C_fn t * Real.sin (t + (T : ℝ) * ω) ^ 2) θ :=
      hC_cont.mul ((Real.continuous_sin.continuousAt.comp (continuousAt_id.add continuousAt_const)).pow 2)
    exact ((hM2_cont.add ((hμT_cont.pow 2).mul continuousAt_const |>.div_const _)).sub continuousAt_const).continuousWithinAt
  have hF_lo : 0 ≤ F θ_lo := by
    have hsigns := stage2_trig_signs d ⟨le_refl _, d.hθ_lo_le_hi⟩
    have hsum_ge : (T : ℝ) / 2 ≤ ∑ j ∈ Finset.range T, Real.sin (θ_lo + (j : ℝ) * ω) ^ 2 := by
      rw [sin_sq_sum_formula θ_lo ω d.hsinω_pos.ne' T]
      have hdiv : (Real.sin (2 * (θ_lo + (T : ℝ) * ω) - ω) - Real.sin (2 * θ_lo - ω)) / (4 * Real.sin ω) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hsigns.2.1 (by have := d.hsinω_pos; positivity)
      linarith only [hdiv]
    have hsin_pos : 0 < Real.sin θ_lo :=
      Real.sin_pos_of_pos_of_lt_pi d.hθ_lo_pos
        (lt_of_le_of_lt (le_trans d.hθ_lo_le_hi d.hθ_hi_lt_pi2) (by linarith only [hpi_pos]))
    have hθlo_sq : θ_lo ^ 2 ≤ (z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)) := by
      calc θ_lo ^ 2 ≤ (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ d.hθ_lo_pos.le (min_le_right _ _) 2
        _ = (z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)) := Real.sq_sqrt (by have := d.hz₀_pos; have := d.hT_pos; have := d.hn_pos; positivity)
    have hsin_sq : Real.sin θ_lo ^ 2 ≤ (z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)) :=
      le_trans (pow_le_pow_left₀ hsin_pos.le (Real.sin_le d.hθ_lo_pos.le) 2) hθlo_sq
    have hM2_ge : 4 * (n : ℝ) ≤ M2_fn θ_lo := by
      rw [hM2_formula]
      have hC_ge : (z₀ : ℝ) / ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ))) ≤ C_fn θ_lo :=
        div_le_div_of_nonneg_left d.hz₀_pos.le (pow_pos hsin_pos 2) hsin_sq
      have hC_simp : (z₀ : ℝ) / ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ))) = 8 * (n : ℝ) / (T : ℝ) := by
        field_simp [d.hz₀_pos.ne', d.hT_pos.ne', d.hn_pos.ne']
      have hmul := mul_le_mul hC_ge hsum_ge (by have := d.hT_pos; positivity) (by have := d.hz₀_pos; positivity)
      have hprod : 8 * (n : ℝ) / (T : ℝ) * ((T : ℝ) / 2) = 4 * (n : ℝ) := by
        field_simp [d.hT_pos.ne']; ring
      have hmul' : 8 * (n : ℝ) / (T : ℝ) * ((T : ℝ) / 2) ≤
          C_fn θ_lo * ∑ j ∈ Finset.range T, Real.sin (θ_lo + (j : ℝ) * ω) ^ 2 := by
        rw [← hC_simp]; exact hmul
      linarith only [hmul', hprod]
    have hη_nn : 0 ≤ (C_fn θ_lo * Real.sin (θ_lo + (T : ℝ) * ω) ^ 2) ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) := by
      have := d.hε0; positivity
    dsimp only [F]
    linarith only [hM2_ge, hη_nn, d.hNrem_le, d.hn_pos]
  have hF_hi : F θ_hi ≤ 0 := by
    have hsin_hi : (2 / Real.pi) * θ_hi ≤ Real.sin θ_hi :=
      Real.mul_le_sin (by have := d.hε0; dsimp only [θ_hi]; positivity) d.hθ_hi_lt_pi2
    have hsin_hi_lb : (3 / 10 ^ 5 : ℝ) * ε ≤ Real.sin θ_hi := by
      have hp : (2 / 3.15 : ℝ) ≤ 2 / Real.pi := div_le_div_of_nonneg_left (by norm_num) hpi_pos hpi_lt.le
      have h1 : (2 / 3.15 : ℝ) * θ_hi ≤ (2 / Real.pi) * θ_hi :=
        mul_le_mul_of_nonneg_right hp (by have := d.hε0; dsimp only [θ_hi]; positivity)
      dsimp only [θ_hi] at hsin_hi h1 ⊢
      nlinarith only [hsin_hi, h1, d.hε0]
    have hC_hi : C_fn θ_hi ≤ (10 : ℝ) ^ 6 * (Real.sqrt (n : ℝ) / (ε * Real.sqrt x)) := by
      dsimp only [C_fn]
      have h1 : (z₀ : ℝ) / Real.sin θ_hi ^ 2 ≤
          ((325 / 600000 : ℝ) * ε * (Real.sqrt (n : ℝ) / Real.sqrt x)) / (((3 / 10 ^ 5 : ℝ) * ε) ^ 2) :=
        div_le_div₀ (by have := d.hε0; have := d.hsqrtn_pos; have := d.hsqrt_x_pos; positivity)
          d.hz₀_le_val (by have := d.hε0; positivity)
          (pow_le_pow_left₀ (by have := d.hε0; positivity) hsin_hi_lb 2)
      have h2 : ((325 / 600000 : ℝ) * ε * (Real.sqrt (n : ℝ) / Real.sqrt x)) / (((3 / 10 ^ 5 : ℝ) * ε) ^ 2) =
          ((325 / 600000 : ℝ) / (3 / 10 ^ 5 : ℝ) ^ 2) * (Real.sqrt (n : ℝ) / (ε * Real.sqrt x)) := by
        field_simp [d.hε0.ne', d.hsqrt_x_pos.ne']
      have hnum : (325 / 600000 : ℝ) / (3 / 10 ^ 5 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 6 := by norm_num
      nlinarith only [h1, h2, hnum, show (0 : ℝ) ≤ Real.sqrt (n : ℝ) / (ε * Real.sqrt x) by
        have := d.hε0; have := d.hsqrtn_pos; have := d.hsqrt_x_pos; positivity]
    have hsum_le : ∑ j ∈ Finset.range T, Real.sin (θ_hi + (j : ℝ) * ω) ^ 2 ≤ (T : ℝ) := by
      calc ∑ j ∈ Finset.range T, Real.sin (θ_hi + (j : ℝ) * ω) ^ 2
          ≤ ∑ _j ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum (fun j _ => Real.sin_sq_le_one _)
        _ = (T : ℝ) := by simp
    have hM2_hi : M2_fn θ_hi ≤ (2 / 10 : ℝ) * (n : ℝ) := by
      rw [hM2_formula]
      have h1 : C_fn θ_hi * ∑ j ∈ Finset.range T, Real.sin (θ_hi + (j : ℝ) * ω) ^ 2 ≤
          ((10 : ℝ) ^ 6 * (Real.sqrt (n : ℝ) / (ε * Real.sqrt x))) * (x * Real.sqrt (n : ℝ)) :=
        mul_le_mul hC_hi (le_trans hsum_le d.hT_le_xsqrtn)
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (by have := d.hε0; have := d.hsqrtn_pos; have := d.hsqrt_x_pos; positivity)
      have h2 : ((10 : ℝ) ^ 6 * (Real.sqrt (n : ℝ) / (ε * Real.sqrt x))) * (x * Real.sqrt (n : ℝ)) =
          (10 : ℝ) ^ 6 * (Real.sqrt x / ε) * (n : ℝ) := by
        field_simp [d.hε0.ne', d.hsqrt_x_pos.ne']
        rw [Real.sq_sqrt d.hn_pos.le, Real.sq_sqrt d.hx0.le]; ring
      have h3 : (10 : ℝ) ^ 6 * (Real.sqrt x / ε) ≤ 2 / 10 := by
        have hsq_div : Real.sqrt x / ε ≤ ε ^ 2 / (200 : ℝ) ^ 3 := by
          rw [div_le_div_iff₀ d.hε0 (by positivity)]
          have : (ε / 200) ^ 3 * (200 : ℝ) ^ 3 = ε ^ 3 := by ring
          nlinarith only [d.hsqrt_x_le, this]
        have he2 : ε ^ 2 ≤ 1 := pow_le_one₀ d.hε0.le d.hε1
        nlinarith only [hsq_div, he2, show (10 : ℝ) ^ 6 / (200 : ℝ) ^ 3 ≤ 2 / 10 by norm_num]
      nlinarith only [h1, h2, h3, d.hn_pos]
    have hη_hi : (C_fn θ_hi * Real.sin (θ_hi + (T : ℝ) * ω) ^ 2) ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) ≤
        (1 / 10 : ℝ) * (n : ℝ) := by
      have hμ_le : C_fn θ_hi * Real.sin (θ_hi + (T : ℝ) * ω) ^ 2 ≤
          (10 : ℝ) ^ 6 * (Real.sqrt (n : ℝ) / (ε * Real.sqrt x)) := by
        have h1 : C_fn θ_hi * Real.sin (θ_hi + (T : ℝ) * ω) ^ 2 ≤ C_fn θ_hi * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (by dsimp only [C_fn]; have := d.hz₀_pos; positivity)
        linarith only [h1, hC_hi]
      have hsq : (C_fn θ_hi * Real.sin (θ_hi + (T : ℝ) * ω) ^ 2) ^ 2 ≤
          ((10 : ℝ) ^ 6 * (Real.sqrt (n : ℝ) / (ε * Real.sqrt x))) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [C_fn]; have := d.hz₀_pos; positivity) hμ_le 2
      have h1 : ((10 : ℝ) ^ 6 * (Real.sqrt (n : ℝ) / (ε * Real.sqrt x))) ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) =
          ((10 : ℝ) ^ 12 / (60 / 100 : ℝ)) * (x / ε ^ 3) * (n : ℝ) := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt d.hn_pos.le, Real.sq_sqrt d.hx0.le]
        field_simp [d.hε0.ne', d.hx0.ne']
      have hx_div : x / ε ^ 3 ≤ 1 / (200 : ℝ) ^ 7 := by
        rw [div_le_div_iff₀ (pow_pos d.hε0 3) (by positivity)]
        have he4 : ε ^ 4 ≤ 1 := pow_le_one₀ d.hε0.le d.hε1
        have : (ε / 200) ^ 7 * (200 : ℝ) ^ 7 = ε ^ 7 := by ring
        nlinarith only [d.hx, this, he4, pow_pos d.hε0 3, show ε ^ 7 = ε ^ 3 * ε ^ 4 by ring]
      have h2 : ((10 : ℝ) ^ 12 / (60 / 100 : ℝ)) * (x / ε ^ 3) ≤ 1 / 10 := by
        nlinarith only [hx_div, show ((10 : ℝ) ^ 12 / (60 / 100 : ℝ)) * (1 / (200 : ℝ) ^ 7) ≤ 1 / 10 by norm_num]
      have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg x))
        (by have := d.hε0; positivity : (0 : ℝ) ≤ (60 / 100 : ℝ) * ε)
      nlinarith only [h3, h1, h2, d.hn_pos]
    dsimp only [F]
    linarith only [hM2_hi, hη_hi, d.hNrem_ge, d.hn_pos]
  exact intermediate_value_Icc' d.hθ_lo_le_hi hF_cont ⟨hF_hi, hF_lo⟩

set_option maxHeartbeats 800000 in
private lemma stage2_root_estimates {ε x ω a : ℝ} {n m s₀ T h z₀ M₁ : ℕ}
    (d : Stage2ScaleData ε x ω a n m s₀ T h z₀ M₁)
    {θ₀ : ℝ}
    (hθ₀_mem : θ₀ ∈ Set.Icc (min ((5 / 1000 : ℝ) * (ε / 200)) (Real.sqrt ((z₀ : ℝ) * (T : ℝ) / (8 * (n : ℝ)))))
        ((1 / 100 : ℝ) * (ε / 200)))
    (hF_zero :
      let C := (z₀ : ℝ) / Real.sin θ₀ ^ 2
      tailSum (fun j => C * Real.sin (θ₀ + (j : ℝ) * ω) ^ 2) 0 T +
        (C * Real.sin (θ₀ + (T : ℝ) * ω) ^ 2) ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) -
        ((n : ℝ) - (M₁ : ℝ)) = 0) :
    let δ : ℝ := ε / 200
    let C : ℝ := (z₀ : ℝ) / Real.sin θ₀ ^ 2
    let μ : ℕ → ℝ := fun j => C * Real.sin (θ₀ + (j : ℝ) * ω) ^ 2
    let M2 : ℝ := tailSum μ 0 T
    let N_rem : ℝ := (n : ℝ) - (M₁ : ℝ)
    let η : ℝ := μ T ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε * N_rem)
    let A : ℝ := ∑ i ∈ Finset.range T, 1 / μ (1 + i)
    let N_tol : ℝ := (ε / 80) * (η * N_rem)
    let p_g : ℝ := 1 - A / (ε / 160) ^ 2 - M2 ^ 2 * A / N_tol ^ 2
    let D_base : ℝ :=
      2 * (1 + ω / (3 * Real.sin θ₀)) * C * ω ^ 2 *
        ((T : ℝ) / 2 + (Real.sin (2 * (θ₀ + (T : ℝ) * ω)) - Real.sin (2 * θ₀)) / (4 * Real.sin ω))
    0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ Real.pi / 2 ∧ 0 < ω ∧
    θ₀ + (T : ℝ) * ω < Real.pi ∧ 0 < Real.sin ω ∧
    (z₀ : ℝ) = C * Real.sin θ₀ ^ 2 ∧
    0 < N_rem ∧ 0 < η ∧ η ≤ (1 / 10000 : ℝ) ∧
    M2 = (1 - η) * N_rem ∧
    (99 / 100 : ℝ) ≤ p_g ∧
    (D_base + 1) / p_g ≤ (2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2 ∧
    1 ≤ h ∧
    3 * δ ^ 2 * Real.sqrt (n : ℝ) / x ≤ μ T ∧
    μ T ≤ (2 * N_rem / (T : ℝ)) * (Real.pi * δ) ^ 2 ∧
    (9 / (10 : ℝ) ^ 9) * ε ^ 3 * (n : ℝ) ≤ η * N_rem ∧
    (58 / 10 : ℝ) ≤ μ T * (h : ℝ) / (η * N_rem) ∧
    M2 + N_tol ≤ N_rem ∧
    μ T ≤ (n : ℝ) / 2 := by
  intro δ C μ M2 N_rem η A N_tol p_g D_base
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hδ0 : 0 < δ := by dsimp only [δ]; have := d.hε0; positivity
  have hδ1 : δ ≤ 1 / 200 := by dsimp only [δ]; linarith only [d.hε1]
  have hθ₀_pos : 0 < θ₀ := lt_of_lt_of_le d.hθ_lo_pos hθ₀_mem.1
  have hθ₀_le_pi2 : θ₀ ≤ Real.pi / 2 := le_trans hθ₀_mem.2 d.hθ_hi_lt_pi2
  have hsinθ₀_pos : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (lt_of_le_of_lt hθ₀_le_pi2 (by linarith only [hpi_pos]))
  have hC_pos : 0 < C := div_pos d.hz₀_pos (pow_pos hsinθ₀_pos 2)
  have hz₀_eq : (z₀ : ℝ) = C * Real.sin θ₀ ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hsinθ₀_pos.ne')).symm
  have hsigns := stage2_trig_signs d hθ₀_mem
  have hθT_lt_pi : θ₀ + (T : ℝ) * ω < Real.pi := hsigns.2.2.1
  have hθT_gt : Real.pi * (1 - δ) < θ₀ + (T : ℝ) * ω := hsigns.2.2.2
  have hM2_formula : M2 = C * ∑ j ∈ Finset.range T, Real.sin (θ₀ + (j : ℝ) * ω) ^ 2 := by
    dsimp only [M2, tailSum, μ]; simp only [zero_add, ← Finset.mul_sum]
  have hη_mul : η * N_rem = μ T ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) := by
    dsimp only [η, N_rem]; field_simp [d.hNrem_pos.ne', d.hε0.ne']
  have hM2_eq_1mη : M2 = (1 - η) * N_rem := by
    have hF0 : M2 + μ T ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) - N_rem = 0 := hF_zero
    linarith only [hF0, hη_mul]
  have hsinθT_pos : 0 < Real.sin (θ₀ + (T : ℝ) * ω) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := d.hω_pos; positivity) hθT_lt_pi
  have hμT_pos : 0 < μ T := mul_pos hC_pos (pow_pos hsinθT_pos 2)
  have hη_pos : 0 < η := by dsimp only [η]; have := d.hε0; have := d.hx0; have := d.hNrem_pos; positivity
  have hM2_ge_CT2 : C * ((T : ℝ) / 2) ≤ M2 := by
    rw [hM2_formula, sin_sq_sum_formula θ₀ ω d.hsinω_pos.ne' T]
    have hdiv : (Real.sin (2 * (θ₀ + (T : ℝ) * ω) - ω) - Real.sin (2 * θ₀ - ω)) / (4 * Real.sin ω) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hsigns.2.1 (by have := d.hsinω_pos; positivity)
    nlinarith only [hdiv, hC_pos]
  have hM2_le_CT : M2 ≤ C * (T : ℝ) := by
    rw [hM2_formula]
    have hsum_le : ∑ j ∈ Finset.range T, Real.sin (θ₀ + (j : ℝ) * ω) ^ 2 ≤ (T : ℝ) := by
      calc ∑ j ∈ Finset.range T, Real.sin (θ₀ + (j : ℝ) * ω) ^ 2
          ≤ ∑ _j ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum (fun j _ => Real.sin_sq_le_one _)
        _ = (T : ℝ) := by simp
    exact mul_le_mul_of_nonneg_left hsum_le hC_pos.le
  have hM2_le_Nrem : M2 ≤ N_rem := by nlinarith only [hM2_eq_1mη, hη_pos, d.hNrem_pos]
  have hC_le : C ≤ 2 * N_rem / (T : ℝ) := by
    rw [le_div_iff₀ d.hT_pos]; linarith only [hM2_ge_CT2, hM2_le_Nrem]
  have hsinθT_le : Real.sin (θ₀ + (T : ℝ) * ω) ≤ Real.pi * δ := by
    rw [← Real.sin_pi_sub]
    exact le_trans (Real.sin_le (by linarith only [hθT_lt_pi])) (by linarith only [hθT_gt])
  have hμT_le : μ T ≤ (2 * N_rem / (T : ℝ)) * (Real.pi * δ) ^ 2 :=
    mul_le_mul hC_le (pow_le_pow_left₀ hsinθT_pos.le hsinθT_le 2) (sq_nonneg _) (by have := d.hNrem_pos; have := d.hT_pos; positivity)
  have hη_le : η ≤ (1 / 10000 : ℝ) := by
    dsimp only [η]
    have h2 : ((2 * N_rem / (T : ℝ)) * (Real.pi * δ) ^ 2) ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε * N_rem) =
        (4 * N_rem * x ^ 2 / (T : ℝ) ^ 2) * ((Real.pi * δ) ^ 4 / ((60 / 100 : ℝ) * ε)) := by
      field_simp [d.hT_pos.ne', d.hε0.ne', d.hNrem_pos.ne']; ring
    have hT2 : (985 / 1000 : ℝ) ^ 2 * (x ^ 2 * (n : ℝ)) ≤ (T : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by have := d.hx0; have := d.hsqrtn_pos; positivity) d.hT_ge_985 2
      have hsq : ((985 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ))) ^ 2 = (985 / 1000 : ℝ) ^ 2 * (x ^ 2 * (n : ℝ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt d.hn_pos.le]
      linarith only [this, hsq]
    have hfrac1 : 4 * N_rem * x ^ 2 / (T : ℝ) ^ 2 ≤ 5 := by
      rw [div_le_iff₀ (pow_pos d.hT_pos 2)]
      have hN : N_rem * x ^ 2 ≤ x ^ 2 * (n : ℝ) := by nlinarith only [d.hNrem_le, sq_nonneg x]
      nlinarith only [hT2, hN, d.hn_pos, sq_nonneg x]
    have hfrac2 : (Real.pi * δ) ^ 4 / ((60 / 100 : ℝ) * ε) ≤ 1 / 50000 := by
      rw [div_le_iff₀ (by have := d.hε0; positivity)]
      have hpiδ : Real.pi * δ ≤ (3.15 / 200 : ℝ) * ε := by dsimp only [δ]; nlinarith only [hpi_lt, d.hε0]
      have hpow := pow_le_pow_left₀ (by positivity) hpiδ 4
      have he3 : ε ^ 3 ≤ 1 := pow_le_one₀ d.hε0.le d.hε1
      have hpow' : ((3.15 / 200 : ℝ) * ε) ^ 4 = (3.15 / 200 : ℝ) ^ 4 * ε ^ 3 * ε := by ring
      nlinarith only [hpow, hpow', he3, d.hε0,
        show (3.15 / 200 : ℝ) ^ 4 ≤ (1 / 50000 : ℝ) * (60 / 100 : ℝ) by norm_num]
    have h3 : μ T ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε * N_rem) ≤
        ((2 * N_rem / (T : ℝ)) * (Real.pi * δ) ^ 2) ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε * N_rem) := by
      have := d.hε0; have := d.hNrem_pos; gcongr
    have h4 := mul_le_mul hfrac1 hfrac2 (by have := d.hε0; positivity) (by norm_num)
    linarith only [h3, h2, h4]
  have hM2_ge_99 : (99 / 100 : ℝ) * (n : ℝ) ≤ M2 := by
    rw [hM2_eq_1mη]; nlinarith only [hη_le, d.hNrem_ge, d.hn_pos]
  have hC_ge : (99 / 100 : ℝ) * (Real.sqrt (n : ℝ) / x) ≤ C := by
    have h1 : (99 / 100 : ℝ) * (n : ℝ) / (x * Real.sqrt (n : ℝ)) ≤ M2 / (T : ℝ) :=
      div_le_div₀ (by linarith only [hM2_ge_99, d.hn_pos]) hM2_ge_99 d.hT_pos d.hT_le_xsqrtn
    have h2 : M2 / (T : ℝ) ≤ C := by rw [div_le_iff₀ d.hT_pos]; exact hM2_le_CT
    have h3 : (99 / 100 : ℝ) * (n : ℝ) / (x * Real.sqrt (n : ℝ)) =
        (99 / 100 : ℝ) * (Real.sqrt (n : ℝ) / x) := by
      field_simp [d.hx0.ne', d.hsqrtn_pos.ne']
      rw [Real.sq_sqrt d.hn_pos.le]
    linarith only [h1, h2, h3]
  have hθ₀_le_hi : θ₀ ≤ (1 / 100 : ℝ) * δ := hθ₀_mem.2
  have hTω_le' : (T : ℝ) * ω ≤ Real.pi * (1 - δ) := d.hTω_le
  have hpi_sub_ge : 3 * δ ≤ Real.pi - (θ₀ + (T : ℝ) * ω) := by
    nlinarith only [hθ₀_le_hi, hTω_le', hδ0, hpi_gt]
  have hsinθT_ge : (18 / 10 : ℝ) * δ ≤ Real.sin (θ₀ + (T : ℝ) * ω) := by
    rw [← Real.sin_pi_sub]
    have hsub_le_pi2 : Real.pi - (θ₀ + (T : ℝ) * ω) ≤ Real.pi / 2 := by
      nlinarith only [hθT_gt, hδ1, hpi_pos]
    have h1 := Real.mul_le_sin (by linarith only [hθT_lt_pi]) hsub_le_pi2
    have hp : (2 / 3.15 : ℝ) ≤ 2 / Real.pi := div_le_div_of_nonneg_left (by norm_num) hpi_pos hpi_lt.le
    have h2 := mul_le_mul hp hpi_sub_ge (by positivity) (by positivity)
    have h3 : (2 / 3.15 : ℝ) * (3 * δ) = ((2 / 3.15 : ℝ) * 3) * δ := by ring
    nlinarith only [h1, h2, h3, hδ0, show (18 / 10 : ℝ) ≤ (2 / 3.15 : ℝ) * 3 by norm_num]
  have hμT_ge : 3 * δ ^ 2 * Real.sqrt (n : ℝ) / x ≤ μ T := by
    have h1 := mul_le_mul hC_ge (pow_le_pow_left₀ (by positivity) hsinθT_ge 2) (by positivity)
      (by have := d.hx0; have := d.hsqrtn_pos; positivity)
    have h2 : ((99 / 100 : ℝ) * (Real.sqrt (n : ℝ) / x)) * ((18 / 10 : ℝ) * δ) ^ 2 =
        ((99 / 100 : ℝ) * (18 / 10 : ℝ) ^ 2) * (δ ^ 2 * Real.sqrt (n : ℝ) / x) := by ring
    have h3 : 3 * δ ^ 2 * Real.sqrt (n : ℝ) / x = 3 * (δ ^ 2 * Real.sqrt (n : ℝ) / x) := by ring
    nlinarith only [h1, h2, h3, show (3 : ℝ) ≤ (99 / 100 : ℝ) * (18 / 10 : ℝ) ^ 2 by norm_num,
      show (0 : ℝ) ≤ δ ^ 2 * Real.sqrt (n : ℝ) / x by have := d.hx0; have := d.hsqrtn_pos; positivity]
  have hηNrem_ge : (9 / (10 : ℝ) ^ 9) * ε ^ 3 * (n : ℝ) ≤ η * N_rem := by
    rw [hη_mul]
    have hsq := pow_le_pow_left₀ (by have := d.hx0; have := d.hsqrtn_pos; positivity) hμT_ge 2
    have h1 : (3 * δ ^ 2 * Real.sqrt (n : ℝ) / x) ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) =
        (9 / (60 / 100 : ℝ) / (200 : ℝ) ^ 4) * ε ^ 3 * (n : ℝ) := by
      dsimp only [δ]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt d.hn_pos.le]
      field_simp [d.hx0.ne', d.hε0.ne']; ring
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg x))
      (by have := d.hε0; positivity : (0 : ℝ) ≤ (60 / 100 : ℝ) * ε)
    have hnum : (9 / (10 : ℝ) ^ 9 : ℝ) ≤ 9 / (60 / 100 : ℝ) / (200 : ℝ) ^ 4 := by norm_num
    nlinarith only [h1, h2, hnum, pow_pos d.hε0 3, d.hn_pos]
  have hμTh_ge : (58 / 10 : ℝ) ≤ μ T * (h : ℝ) / (η * N_rem) := by
    rw [hη_mul]
    have hsimp : μ T * (h : ℝ) / (μ T ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε)) =
        (60 / 100 : ℝ) * ε * (h : ℝ) / (μ T * x ^ 2) := by
      field_simp [hμT_pos.ne', d.hx0.ne', d.hε0.ne']
    rw [hsimp, le_div_iff₀ (by have := d.hx0; positivity)]
    have hm'T : (98 / 100 : ℝ) * (x ^ 2 * (n : ℝ)) ≤ ((m - s₀ : ℕ) : ℝ) * (T : ℝ) := by
      have h1 := mul_le_mul d.hm'_ge_995 d.hT_ge_985
        (by have := d.hx0; have := d.hsqrtn_pos; positivity)
        (by have := d.hx0; have := d.hsqrtn_pos; positivity)
      have h2 : ((995 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ))) * ((985 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ))) =
          ((995 / 1000 : ℝ) * (985 / 1000 : ℝ)) * (x ^ 2 * (n : ℝ)) := by
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt d.hn_pos.le
        calc ((995 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ))) * ((985 / 1000 : ℝ) * (x * Real.sqrt (n : ℝ)))
            = ((995 / 1000 : ℝ) * (985 / 1000 : ℝ)) * (x ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by ring
          _ = ((995 / 1000 : ℝ) * (985 / 1000 : ℝ)) * (x ^ 2 * (n : ℝ)) := by rw [hsqn]
      nlinarith only [h1, h2, show (98 / 100 : ℝ) ≤ (995 / 1000 : ℝ) * (985 / 1000 : ℝ) by norm_num,
        d.hn_pos, sq_nonneg x]
    have h1 : (58 / 10 : ℝ) * (μ T * x ^ 2) ≤
        (58 / 10 : ℝ) * ((2 * N_rem / (T : ℝ)) * (Real.pi * δ) ^ 2 * x ^ 2) := by gcongr
    have h2 : (58 / 10 : ℝ) * ((2 * N_rem / (T : ℝ)) * (Real.pi * δ) ^ 2 * x ^ 2) ≤
        (60 / 100 : ℝ) * ε * (δ * ((m - s₀ : ℕ) : ℝ)) := by
      rw [show (58 / 10 : ℝ) * ((2 * N_rem / (T : ℝ)) * (Real.pi * δ) ^ 2 * x ^ 2) =
          ((58 / 10 : ℝ) * 2 * Real.pi ^ 2 * δ ^ 2 * (N_rem * x ^ 2)) / (T : ℝ) by ring,
        div_le_iff₀ d.hT_pos]
      have hpi2 : Real.pi ^ 2 ≤ (3.15 : ℝ) ^ 2 := pow_le_pow_left₀ hpi_pos.le hpi_lt.le 2
      have hN : N_rem * x ^ 2 ≤ x ^ 2 * (n : ℝ) := by nlinarith only [d.hNrem_le, sq_nonneg x]
      have hnum : (58 / 10 : ℝ) * 2 * (3.15 : ℝ) ^ 2 ≤ (60 / 100 : ℝ) * 200 * (98 / 100 : ℝ) := by norm_num
      have h3 : (58 / 10 : ℝ) * 2 * Real.pi ^ 2 * δ ^ 2 * (N_rem * x ^ 2) ≤
          ((58 / 10 : ℝ) * 2 * (3.15 : ℝ) ^ 2) * (δ ^ 2 * (x ^ 2 * (n : ℝ))) := by
        have hm := mul_le_mul (by linarith only [hpi2] : (58 / 10 : ℝ) * 2 * Real.pi ^ 2 ≤ (58 / 10 : ℝ) * 2 * (3.15 : ℝ) ^ 2)
          (by nlinarith only [hN, sq_nonneg δ] : δ ^ 2 * (N_rem * x ^ 2) ≤ δ ^ 2 * (x ^ 2 * (n : ℝ)))
          (by have := d.hNrem_pos; positivity) (by positivity)
        linarith only [hm, show ((58 / 10 : ℝ) * 2 * Real.pi ^ 2) * (δ ^ 2 * (N_rem * x ^ 2)) =
          (58 / 10 : ℝ) * 2 * Real.pi ^ 2 * δ ^ 2 * (N_rem * x ^ 2) by ring]
      have h4 : ((60 / 100 : ℝ) * 200 * (98 / 100 : ℝ)) * (δ ^ 2 * (x ^ 2 * (n : ℝ))) ≤
          (60 / 100 : ℝ) * ε * (δ * ((m - s₀ : ℕ) : ℝ)) * (T : ℝ) := by
        have hε_eq : ε = 200 * δ := by dsimp only [δ]; ring
        rw [hε_eq, show (60 / 100 : ℝ) * (200 * δ) * (δ * ((m - s₀ : ℕ) : ℝ)) * (T : ℝ) =
            ((60 / 100 : ℝ) * 200) * (δ ^ 2 * (((m - s₀ : ℕ) : ℝ) * (T : ℝ))) by ring]
        nlinarith only [hm'T, sq_nonneg δ]
      nlinarith only [h3, h4, hnum, show (0 : ℝ) ≤ δ ^ 2 * (x ^ 2 * (n : ℝ)) by have := d.hn_pos; positivity]
    have h3 : (60 / 100 : ℝ) * ε * (δ * ((m - s₀ : ℕ) : ℝ)) ≤ (60 / 100 : ℝ) * ε * (h : ℝ) := by
      have := d.hε0; have := d.hh_ge; gcongr
    linarith only [h1, h2, h3]
  -- Bound on `D_base`
  have hD_base_le : D_base ≤ (2 * Real.pi ^ 2 + (12 / 100 : ℝ) * ε) / x ^ 2 := by
    have hsinθ₀_ge : (2 / Real.pi) * θ₀ ≤ Real.sin θ₀ := Real.mul_le_sin hθ₀_pos.le hθ₀_le_pi2
    have hω_div_sin : ω / (3 * Real.sin θ₀) ≤ ε / 10000 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (10000 : ℝ) * ω ≤ ε * θ₀ := by
        have := le_trans d.hω_tiny hθ₀_mem.1
        rw [div_le_iff₀ d.hε0] at this; linarith only [this]
      have h2 : (1 : ℝ) ≤ 3 * (2 / Real.pi) := by
        rw [show 3 * (2 / Real.pi) = 6 / Real.pi by ring, le_div_iff₀ hpi_pos]; linarith only [hpi_lt]
      have h3 : θ₀ ≤ 3 * Real.sin θ₀ := by nlinarith only [hsinθ₀_ge, h2, hθ₀_pos]
      nlinarith only [h1, h3, d.hε0]
    have hdiv_nonpos : (Real.sin (2 * (θ₀ + (T : ℝ) * ω)) - Real.sin (2 * θ₀)) / (4 * Real.sin ω) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hsigns.1 (by have := d.hsinω_pos; positivity)
    have hD1 : D_base ≤ 2 * (1 + ε / 10000) * (ω ^ 2 * M2) := by
      dsimp only [D_base]
      have ha1 : (T : ℝ) / 2 + (Real.sin (2 * (θ₀ + (T : ℝ) * ω)) - Real.sin (2 * θ₀)) / (4 * Real.sin ω) ≤
          (T : ℝ) / 2 := by linarith only [hdiv_nonpos]
      have ha2 : 2 * (1 + ω / (3 * Real.sin θ₀)) * C * ω ^ 2 *
          ((T : ℝ) / 2 + (Real.sin (2 * (θ₀ + (T : ℝ) * ω)) - Real.sin (2 * θ₀)) / (4 * Real.sin ω)) ≤
          2 * (1 + ε / 10000) * C * ω ^ 2 * ((T : ℝ) / 2) := by
        calc 2 * (1 + ω / (3 * Real.sin θ₀)) * C * ω ^ 2 *
              ((T : ℝ) / 2 + (Real.sin (2 * (θ₀ + (T : ℝ) * ω)) - Real.sin (2 * θ₀)) / (4 * Real.sin ω))
            ≤ 2 * (1 + ω / (3 * Real.sin θ₀)) * C * ω ^ 2 * ((T : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left ha1 (by have := d.hω_pos; positivity)
          _ ≤ 2 * (1 + ε / 10000) * C * ω ^ 2 * ((T : ℝ) / 2) := by have := d.hω_pos; gcongr
      have ha3 : 2 * (1 + ε / 10000) * C * ω ^ 2 * ((T : ℝ) / 2) =
          2 * (1 + ε / 10000) * (ω ^ 2 * (C * ((T : ℝ) / 2))) := by ring
      have ha4 : 2 * (1 + ε / 10000) * (ω ^ 2 * (C * ((T : ℝ) / 2))) ≤
          2 * (1 + ε / 10000) * (ω ^ 2 * M2) := by have := d.hε0; gcongr
      linarith only [ha2, ha3, ha4]
    have hω2M2 : ω ^ 2 * M2 ≤ (1 + ε / 190) * (Real.pi ^ 2 / x ^ 2) := by
      have hM2_le_n : M2 ≤ (n : ℝ) := le_trans hM2_le_Nrem d.hNrem_le
      have h1m_pos : 0 < 1 - ε / 390 := by linarith only [d.hε1]
      have h1 : ω ^ 2 * M2 ≤ (Real.pi / ((1 - ε / 390) * (x * Real.sqrt (n : ℝ)))) ^ 2 * (n : ℝ) := by
        rw [d.hω_def]
        have hω_le' : Real.pi / ((m - s₀ : ℕ) : ℝ) ≤ Real.pi / ((1 - ε / 390) * (x * Real.sqrt (n : ℝ))) :=
          div_le_div_of_nonneg_left hpi_pos.le (by have := d.hx0; have := d.hsqrtn_pos; positivity) d.hm'_ge
        exact mul_le_mul (pow_le_pow_left₀ (by have := d.hm'_pos; positivity) hω_le' 2) hM2_le_n
          (by linarith only [hM2_ge_99, d.hn_pos]) (by positivity)
      have h2 : (Real.pi / ((1 - ε / 390) * (x * Real.sqrt (n : ℝ)))) ^ 2 * (n : ℝ) =
          (1 / (1 - ε / 390) ^ 2) * (Real.pi ^ 2 / x ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt d.hn_pos.le]
        field_simp [h1m_pos.ne', d.hx0.ne', d.hn_pos.ne']
      have h3 : 1 / (1 - ε / 390) ^ 2 ≤ 1 + ε / 190 := by
        rw [div_le_iff₀ (pow_pos h1m_pos 2)]
        have hsq : 1 - ε / 195 ≤ (1 - ε / 390) ^ 2 := by nlinarith only [d.hε0]
        have hm := mul_le_mul_of_nonneg_left hsq (by have := d.hε0; positivity : (0 : ℝ) ≤ 1 + ε / 190)
        nlinarith only [hm, d.hε0, d.hε1]
      have h4 : (1 / (1 - ε / 390) ^ 2) * (Real.pi ^ 2 / x ^ 2) ≤ (1 + ε / 190) * (Real.pi ^ 2 / x ^ 2) := by
        gcongr
      linarith only [h1, h2, h4]
    have hprod : (1 + ε / 10000) * (1 + ε / 190) ≤ 1 + ε / 180 := by nlinarith only [d.hε0, d.hε1]
    have h2pi2 : 2 * Real.pi ^ 2 ≤ 20 := by nlinarith only [hpi_pos, hpi_lt]
    have hD2 : 2 * (1 + ε / 10000) * (ω ^ 2 * M2) ≤ 2 * (1 + ε / 180) * (Real.pi ^ 2 / x ^ 2) := by
      have ha : 2 * (1 + ε / 10000) * (ω ^ 2 * M2) ≤
          2 * (1 + ε / 10000) * ((1 + ε / 190) * (Real.pi ^ 2 / x ^ 2)) := by have := d.hε0; gcongr
      have hb : 2 * (1 + ε / 10000) * ((1 + ε / 190) * (Real.pi ^ 2 / x ^ 2)) =
          2 * ((1 + ε / 10000) * (1 + ε / 190)) * (Real.pi ^ 2 / x ^ 2) := by ring
      have hc : 2 * ((1 + ε / 10000) * (1 + ε / 190)) * (Real.pi ^ 2 / x ^ 2) ≤
          2 * (1 + ε / 180) * (Real.pi ^ 2 / x ^ 2) := by gcongr
      linarith only [ha, hb, hc]
    have hD3 : 2 * (1 + ε / 180) * (Real.pi ^ 2 / x ^ 2) ≤ (2 * Real.pi ^ 2 + (12 / 100 : ℝ) * ε) / x ^ 2 := by
      rw [show 2 * (1 + ε / 180) * (Real.pi ^ 2 / x ^ 2) =
          (2 * Real.pi ^ 2 + (2 * Real.pi ^ 2 / 180) * ε) / x ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [h2pi2, d.hε0]) (sq_nonneg x)
    linarith only [hD1, hD2, hD3]
  -- Bound on `p_g ≥ 1 - ε / 1000`
  have hpg_ge_eps : 1 - ε / 1000 ≤ p_g := by
    have hA_eq : A = (1 / C) * ∑ i ∈ Finset.range T, 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 := by
      dsimp only [A, μ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [show (1 + i : ℕ) = i + 1 by omega]; field_simp [hC_pos.ne']
    have hsum_inv := sum_inv_sin_sq_le hθ₀_pos d.hω_pos T hθT_lt_pi
    have h1_Cω : (Real.pi / 2) ^ 2 / (C * ω) ≤ (85 / 100 : ℝ) * x ^ 2 := by
      have hω_ge' : Real.pi / (x * Real.sqrt (n : ℝ)) ≤ ω := by
        rw [d.hω_def]; exact div_le_div_of_nonneg_left hpi_pos.le d.hm'_pos d.hm'_le
      have hCω : (99 / 100 : ℝ) * Real.pi / x ^ 2 ≤ C * ω := by
        have hm := mul_le_mul hC_ge hω_ge' (by have := d.hx0; have := d.hsqrtn_pos; positivity)
          (by have := d.hx0; have := d.hsqrtn_pos; positivity)
        have hsimp : ((99 / 100 : ℝ) * (Real.sqrt (n : ℝ) / x)) * (Real.pi / (x * Real.sqrt (n : ℝ))) =
            (99 / 100 : ℝ) * Real.pi / x ^ 2 := by field_simp [d.hx0.ne', d.hsqrtn_pos.ne']
        linarith only [hm, hsimp]
      rw [div_le_iff₀ (mul_pos hC_pos d.hω_pos)]
      have hnum : (Real.pi / 2) ^ 2 ≤ (85 / 100 : ℝ) * ((99 / 100 : ℝ) * Real.pi) := by
        nlinarith only [hpi_pos, hpi_lt]
      have h1 : (85 / 100 : ℝ) * ((99 / 100 : ℝ) * Real.pi) =
          (85 / 100 : ℝ) * x ^ 2 * ((99 / 100 : ℝ) * Real.pi / x ^ 2) := by field_simp [d.hx0.ne']
      nlinarith only [hCω, hnum, h1, sq_nonneg x]
    let q : ℝ := Real.sqrt (Real.sqrt x)
    have hθ₀_sq_ge : (2 / 10 ^ 5 : ℝ) * ε * q ^ 3 ≤ θ₀ ^ 2 := by
      have hsin_sq : (z₀ : ℝ) * (T : ℝ) / (2 * (n : ℝ)) ≤ Real.sin θ₀ ^ 2 := by
        have h1 : (z₀ : ℝ) / (2 * N_rem / (T : ℝ)) ≤ (z₀ : ℝ) / C :=
          div_le_div_of_nonneg_left d.hz₀_pos.le hC_pos hC_le
        have h2 : (z₀ : ℝ) / C = Real.sin θ₀ ^ 2 := by rw [hz₀_eq]; field_simp [hC_pos.ne']
        have h3 : (z₀ : ℝ) * (T : ℝ) / (2 * (n : ℝ)) ≤ (z₀ : ℝ) / (2 * N_rem / (T : ℝ)) := by
          rw [show (z₀ : ℝ) / (2 * N_rem / (T : ℝ)) = (z₀ : ℝ) * (T : ℝ) / (2 * N_rem) by
            field_simp [d.hT_pos.ne', d.hNrem_pos.ne']]
          exact div_le_div_of_nonneg_left (by have := d.hz₀_pos; have := d.hT_pos; positivity)
            (by have := d.hNrem_pos; positivity) (by linarith only [d.hNrem_le])
        linarith only [h1, h2, h3]
      have hsin_le : Real.sin θ₀ ^ 2 ≤ θ₀ ^ 2 := pow_le_pow_left₀ hsinθ₀_pos.le (Real.sin_le hθ₀_pos.le) 2
      linarith only [d.hz₀T_2n_lb, hsin_sq, hsin_le]
    have hinv_sum_le : 1 / θ₀ + 1 / (Real.pi - (θ₀ + (T : ℝ) * ω)) ≤ 2 / θ₀ := by
      have h1 : 1 / (Real.pi - (θ₀ + (T : ℝ) * ω)) ≤ 1 / θ₀ :=
        one_div_le_one_div_of_le hθ₀_pos (by linarith only [hθ₀_le_hi, hpi_sub_ge, hδ0])
      have h2 : 1 / θ₀ + 1 / θ₀ = 2 / θ₀ := by ring
      linarith only [h1, h2]
    have h2_μT_le : 2 / (C * Real.sin (θ₀ + (T : ℝ) * ω) ^ 2) ≤ (3 / 10 : ℝ) * x ^ 2 / θ₀ := by
      have h1 : 2 / (C * Real.sin (θ₀ + (T : ℝ) * ω) ^ 2) ≤ 2 / (3 * δ ^ 2 * Real.sqrt (n : ℝ) / x) :=
        div_le_div_of_nonneg_left (by norm_num) (by have := d.hx0; have := d.hsqrtn_pos; positivity) hμT_ge
      have h2 : 2 / (3 * δ ^ 2 * Real.sqrt (n : ℝ) / x) ≤ (3 / 10 : ℝ) * x ^ 2 / θ₀ := by
        rw [div_le_div_iff₀ (by have := d.hx0; have := d.hsqrtn_pos; positivity) hθ₀_pos]
        have hθ_le1 : θ₀ ≤ 1 := by linarith only [hθ₀_le_hi, hδ1]
        have h4 : (2 : ℝ) ≤ (3 / 10 : ℝ) * x ^ 2 * (3 * δ ^ 2 * Real.sqrt (n : ℝ) / x) := by
          have hs : (3 / 10 : ℝ) * x ^ 2 * (3 * δ ^ 2 * Real.sqrt (n : ℝ) / x) =
              (9 / 10 : ℝ) * (ε / 200) ^ 2 * (x * Real.sqrt (n : ℝ)) := by
            dsimp only [δ]; field_simp [d.hx0.ne']; ring
          rw [hs]
          have hmul := mul_le_mul_of_nonneg_left d.hxsqrtn_lb (by have := d.hε0; positivity : (0 : ℝ) ≤ (9 / 10 : ℝ) * (ε / 200) ^ 2)
          have hsimp : (9 / 10 : ℝ) * (ε / 200) ^ 2 * ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3)) =
              (9 / 10 * (10 : ℝ) ^ 8 / 40000) / (ε ^ 4 * x ^ 3) := by field_simp [d.hε0.ne', d.hx0.ne']; ring
          have hden : ε ^ 4 * x ^ 3 ≤ 1 := by
            nlinarith only [pow_le_one₀ d.hε0.le d.hε1 (n := 4), pow_le_one₀ d.hx0.le d.hx_le_1 (n := 3),
              pow_nonneg d.hx0.le 3]
          have hge : (2 : ℝ) ≤ (9 / 10 * (10 : ℝ) ^ 8 / 40000) / (ε ^ 4 * x ^ 3) := by
            rw [le_div_iff₀ (by have := d.hε0; have := d.hx0; positivity)]; nlinarith only [hden]
          linarith only [hmul, hsimp, hge]
        linarith only [hθ_le1, h4]
      linarith only [h1, h2]
    have hA_le : A ≤ 2 * x ^ 2 / θ₀ := by
      rw [hA_eq]
      have h1 := mul_le_mul_of_nonneg_left hsum_inv (div_nonneg zero_le_one hC_pos.le)
      have h2 : (1 / C) * ((Real.pi / 2) ^ 2 / ω * (1 / θ₀ + 1 / (Real.pi - (θ₀ + (T : ℝ) * ω))) +
          2 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2) =
          ((Real.pi / 2) ^ 2 / (C * ω)) * (1 / θ₀ + 1 / (Real.pi - (θ₀ + (T : ℝ) * ω))) +
          2 / (C * Real.sin (θ₀ + (T : ℝ) * ω) ^ 2) := by
        field_simp [hC_pos.ne', d.hω_pos.ne', hsinθT_pos.ne']
      have h3 := mul_le_mul h1_Cω hinv_sum_le (by positivity) (by positivity)
      linarith only [h1, h2, h3, h2_μT_le,
        show (85 / 100 : ℝ) * x ^ 2 * (2 / θ₀) + (3 / 10 : ℝ) * x ^ 2 / θ₀ = 2 * x ^ 2 / θ₀ by ring]
    have hNtol_ge : (9 / (8 * (10 : ℝ) ^ 10)) * ε ^ 4 * (n : ℝ) ≤ N_tol := by
      dsimp only [N_tol]
      have h := mul_le_mul_of_nonneg_left hηNrem_ge (by have := d.hε0; positivity : (0 : ℝ) ≤ ε / 80)
      have hs : (ε / 80) * ((9 / (10 : ℝ) ^ 9) * ε ^ 3 * (n : ℝ)) =
          (9 / (8 * (10 : ℝ) ^ 10)) * ε ^ 4 * (n : ℝ) := by ring
      linarith only [h, hs]
    have hM2_div_Ntol : M2 / N_tol ≤ (10 : ℝ) ^ 10 / ε ^ 4 := by
      have h1 : M2 / N_tol ≤ (n : ℝ) / ((9 / (8 * (10 : ℝ) ^ 10)) * ε ^ 4 * (n : ℝ)) :=
        div_le_div₀ d.hn_pos.le (le_trans hM2_le_Nrem d.hNrem_le)
          (by have := d.hε0; have := d.hn_pos; positivity) hNtol_ge
      have h2 : (n : ℝ) / ((9 / (8 * (10 : ℝ) ^ 10)) * ε ^ 4 * (n : ℝ)) =
          (8 / 9 : ℝ) * ((10 : ℝ) ^ 10 / ε ^ 4) := by field_simp [d.hε0.ne', d.hn_pos.ne']
      nlinarith only [h1, h2, show (0 : ℝ) ≤ (10 : ℝ) ^ 10 / ε ^ 4 by have := d.hε0; positivity]
    have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun i _ =>
      div_nonneg zero_le_one (mul_nonneg hC_pos.le (sq_nonneg _)))
    have hNtol_pos : 0 < N_tol := by dsimp only [N_tol]; have := d.hε0; have := d.hNrem_pos; positivity
    have hM2_pos : 0 < M2 := by linarith only [hM2_ge_99, d.hn_pos]
    have hterm2_le : M2 ^ 2 * A / N_tol ^ 2 ≤ ε / 2000 := by
      have h1 : M2 ^ 2 * A / N_tol ^ 2 ≤ ((10 : ℝ) ^ 10 / ε ^ 4) ^ 2 * (2 * x ^ 2 / θ₀) := by
        rw [show M2 ^ 2 * A / N_tol ^ 2 = (M2 / N_tol) ^ 2 * A by ring]
        exact mul_le_mul (pow_le_pow_left₀ (div_nonneg hM2_pos.le hNtol_pos.le) hM2_div_Ntol 2) hA_le hA_nn
          (by have := d.hε0; positivity)
      have h2 : ((10 : ℝ) ^ 10 / ε ^ 4) ^ 2 * (2 * x ^ 2 / θ₀) ≤ ε / 2000 := by
        rw [← sq_le_sq₀ (by have := d.hε0; positivity) (by have := d.hε0; positivity)]
        have hsq_lhs : (((10 : ℝ) ^ 10 / ε ^ 4) ^ 2 * (2 * x ^ 2 / θ₀)) ^ 2 =
            (4 * (10 : ℝ) ^ 40) * (x ^ 4 / (ε ^ 16 * θ₀ ^ 2)) := by ring
        rw [hsq_lhs]
        have hdiv : x ^ 4 / (ε ^ 16 * θ₀ ^ 2) ≤ x ^ 4 / (ε ^ 16 * ((2 / 10 ^ 5 : ℝ) * ε * q ^ 3)) :=
          div_le_div_of_nonneg_left (pow_nonneg d.hx0.le 4)
            (by have := d.hε0; have := d.hq_pos; positivity)
            (mul_le_mul_of_nonneg_left hθ₀_sq_ge (pow_nonneg d.hε0.le 16))
        have hq_simp : x ^ 4 / (ε ^ 16 * ((2 / 10 ^ 5 : ℝ) * ε * q ^ 3)) =
            ((10 : ℝ) ^ 5 / 2) * (q * x ^ 3) / ε ^ 17 := by
          have : x ^ 4 = q ^ 3 * (q * x ^ 3) := by
            calc x ^ 4 = x * x ^ 3 := by ring
              _ = q ^ 4 * x ^ 3 := by rw [d.hq4]
              _ = q ^ 3 * (q * x ^ 3) := by ring
          rw [this]; field_simp [d.hε0.ne', d.hq_pos.ne']
        have hqx3 : q * x ^ 3 ≤ (1 / 10000 : ℝ) * (ε / 200) ^ 21 := by
          have hx3 : x ^ 3 ≤ (ε / 200) ^ 21 := by
            calc x ^ 3 ≤ ((ε / 200) ^ 7) ^ 3 := pow_le_pow_left₀ d.hx0.le d.hx 3
              _ = (ε / 200) ^ 21 := by ring
          exact mul_le_mul d.hq_le hx3 (pow_nonneg d.hx0.le 3) (by norm_num)
        have h3 : ((10 : ℝ) ^ 5 / 2) * (q * x ^ 3) / ε ^ 17 ≤
            ((10 : ℝ) ^ 5 / 2 * (1 / 10000 : ℝ) / (200 : ℝ) ^ 21) * ε ^ 4 := by
          rw [div_le_iff₀ (pow_pos d.hε0 17)]
          have hpow : (ε / 200) ^ 21 = ε ^ 21 / (200 : ℝ) ^ 21 := div_pow _ _ _
          have hmul := mul_le_mul_of_nonneg_left hqx3 (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 5 / 2)
          rw [hpow] at hmul
          have heq : ((10 : ℝ) ^ 5 / 2 * (1 / 10000 : ℝ) / (200 : ℝ) ^ 21) * ε ^ 4 * ε ^ 17 =
              ((10 : ℝ) ^ 5 / 2) * ((1 / 10000 : ℝ) * (ε ^ 21 / (200 : ℝ) ^ 21)) := by ring
          linarith only [hmul, heq]
        have he4_le : ε ^ 4 ≤ ε ^ 2 := by
          have : ε ^ 2 ≤ 1 := pow_le_one₀ d.hε0.le d.hε1
          nlinarith only [this, sq_nonneg ε]
        have hnum : (4 * (10 : ℝ) ^ 40) * ((10 : ℝ) ^ 5 / 2 * (1 / 10000 : ℝ) / (200 : ℝ) ^ 21) ≤
            (1 / 2000 : ℝ) ^ 2 := by norm_num
        have h4 : (4 * (10 : ℝ) ^ 40) * (x ^ 4 / (ε ^ 16 * θ₀ ^ 2)) ≤
            ((4 * (10 : ℝ) ^ 40) * ((10 : ℝ) ^ 5 / 2 * (1 / 10000 : ℝ) / (200 : ℝ) ^ 21)) * ε ^ 4 := by
          have ha : x ^ 4 / (ε ^ 16 * θ₀ ^ 2) ≤
              ((10 : ℝ) ^ 5 / 2 * (1 / 10000 : ℝ) / (200 : ℝ) ^ 21) * ε ^ 4 :=
            le_trans hdiv (hq_simp ▸ h3)
          have hb := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 4 * (10 : ℝ) ^ 40)
          linarith only [hb, show (4 * (10 : ℝ) ^ 40) *
              (((10 : ℝ) ^ 5 / 2 * (1 / 10000 : ℝ) / (200 : ℝ) ^ 21) * ε ^ 4) =
            ((4 * (10 : ℝ) ^ 40) * ((10 : ℝ) ^ 5 / 2 * (1 / 10000 : ℝ) / (200 : ℝ) ^ 21)) * ε ^ 4 by ring]
        rw [show (ε / 2000) ^ 2 = (1 / 2000 : ℝ) ^ 2 * ε ^ 2 by ring]
        nlinarith only [h4, hnum, he4_le, sq_nonneg ε, pow_nonneg d.hε0.le 4]
      linarith only [h1, h2]
    have hterm1_le : A / (ε / 160) ^ 2 ≤ ε / 2000 := by
      have hNtol_le_M2 : N_tol / M2 ≤ ε / 160 := by
        rw [div_le_iff₀ hM2_pos]
        have h1 : N_tol ≤ (ε / 80) * ((1 / 10000 : ℝ) * (n : ℝ)) := by
          dsimp only [N_tol]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hη_le d.hNrem_le d.hNrem_pos.le (by positivity))
            (by have := d.hε0; positivity)
        nlinarith only [h1, hM2_ge_99, d.hε0, d.hn_pos]
      have hinv : 1 / (ε / 160) ^ 2 ≤ M2 ^ 2 / N_tol ^ 2 := by
        rw [show M2 ^ 2 / N_tol ^ 2 = 1 / (N_tol / M2) ^ 2 by field_simp [hM2_pos.ne', hNtol_pos.ne']]
        exact one_div_le_one_div_of_le (pow_pos (div_pos hNtol_pos hM2_pos) 2)
          (pow_le_pow_left₀ (div_nonneg hNtol_pos.le hM2_pos.le) hNtol_le_M2 2)
      have h1 : A / (ε / 160) ^ 2 ≤ M2 ^ 2 * A / N_tol ^ 2 := by
        rw [show A / (ε / 160) ^ 2 = A * (1 / (ε / 160) ^ 2) by ring,
          show M2 ^ 2 * A / N_tol ^ 2 = A * (M2 ^ 2 / N_tol ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hinv hA_nn
      linarith only [h1, hterm2_le]
    dsimp only [p_g]; linarith only [hterm1_le, hterm2_le]
  have hpg_ge_99 : (99 / 100 : ℝ) ≤ p_g := by linarith only [hpg_ge_eps, d.hε1]
  have hpg_pos : 0 < p_g := by linarith only [hpg_ge_99]
  have hD_div_pg : (D_base + 1) / p_g ≤ (2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2 := by
    have h1_le : (1 : ℝ) ≤ (1 / 1000 : ℝ) * ε / x ^ 2 := by
      rw [le_div_iff₀ (pow_pos d.hx0 2)]
      have hx2 : x ^ 2 ≤ ε ^ 2 / (200 : ℝ) ^ 14 := by
        calc x ^ 2 ≤ (ε / (200 : ℝ) ^ 7) ^ 2 := pow_le_pow_left₀ d.hx0.le d.hx_le_eps_div 2
          _ = ε ^ 2 / (200 : ℝ) ^ 14 := by rw [div_pow]; ring
      have he2 : ε ^ 2 ≤ ε := by nlinarith only [d.hε0, d.hε1]
      nlinarith only [hx2, he2, d.hε0, show (1 / (200 : ℝ) ^ 14) ≤ (1 / 1000 : ℝ) by norm_num]
    have hnum_le : D_base + 1 ≤ (2 * Real.pi ^ 2 + (121 / 1000 : ℝ) * ε) / x ^ 2 := by
      have : (2 * Real.pi ^ 2 + (12 / 100 : ℝ) * ε) / x ^ 2 + (1 / 1000 : ℝ) * ε / x ^ 2 =
          (2 * Real.pi ^ 2 + (121 / 1000 : ℝ) * ε) / x ^ 2 := by ring
      linarith only [hD_base_le, h1_le, this]
    rw [div_le_iff₀ hpg_pos]
    have h2pi2 : 2 * Real.pi ^ 2 ≤ 20 := by nlinarith only [hpi_pos, hpi_lt]
    have hmul : (2 * Real.pi ^ 2 + (121 / 1000 : ℝ) * ε) ≤
        (2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) * (1 - ε / 1000) := by
      nlinarith only [h2pi2, d.hε0, d.hε1]
    have hmul' : (2 * Real.pi ^ 2 + (121 / 1000 : ℝ) * ε) / x ^ 2 ≤
        (2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2 * (1 - ε / 1000) := by
      rw [show (2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2 * (1 - ε / 1000) =
          ((2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) * (1 - ε / 1000)) / x ^ 2 by ring]
      exact div_le_div_of_nonneg_right hmul (sq_nonneg x)
    have hpg_mul := mul_le_mul_of_nonneg_left hpg_ge_eps
      (by have := d.hε0; positivity : (0 : ℝ) ≤ (2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2)
    linarith only [hnum_le, hmul', hpg_mul]
  have hM2_Ntol : M2 + N_tol ≤ N_rem := by
    rw [hM2_eq_1mη]; dsimp only [N_tol]
    have h1 : ε / 80 ≤ 1 := by linarith only [d.hε1]
    have h2 : (ε / 80) * (η * N_rem) ≤ 1 * (η * N_rem) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hη_pos.le d.hNrem_pos.le)
    linarith only [h2]
  have hμT_le_n2 : μ T ≤ (n : ℝ) / 2 := by
    have hT_ge_100 : (100 : ℝ) ≤ (T : ℝ) := by nlinarith only [d.hT_ge_99, d.hm'_ge_1000]
    have hpiδ1 : Real.pi * δ ≤ 1 := by nlinarith only [hpi_lt, hδ1, hpi_pos]
    have hpiδ2 : (Real.pi * δ) ^ 2 ≤ 1 := by
      have := pow_le_one₀ (mul_nonneg hpi_pos.le hδ0.le) hpiδ1 (n := 2)
      exact this
    have h1 : (2 * N_rem / (T : ℝ)) * (Real.pi * δ) ^ 2 ≤ 2 * (n : ℝ) / 100 := by
      have ha : 2 * N_rem / (T : ℝ) ≤ 2 * (n : ℝ) / 100 :=
        div_le_div₀ (by have := d.hn_pos; positivity) (by linarith only [d.hNrem_le]) (by norm_num) hT_ge_100
      nlinarith only [ha, hpiδ2, d.hn_pos]
    linarith only [hμT_le, h1, d.hn_pos]
  exact ⟨hC_pos, hθ₀_pos, hθ₀_le_pi2, d.hω_pos, hθT_lt_pi, d.hsinω_pos, hz₀_eq, d.hNrem_pos, hη_pos,
    hη_le, hM2_eq_1mη, hpg_ge_99, hD_div_pg, d.hh_ge_1, hμT_ge, hμT_le, hηNrem_ge, hμTh_ge,
    hM2_Ntol, hμT_le_n2⟩

set_option maxHeartbeats 600000 in
/-- Combined Stage-2 (Lemma 7.3b) and Stage-3 (`stage3_small_eps_block_bound`) lower bound
for a fixed Stage-1 endpoint `(z₀, M₁)`. -/
private lemma stage2_and_3_block_bound {ε x : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hx0 : 0 < x) (hx : x ≤ (ε / 200) ^ 7)
    {n m s₀ T h z₀ M₁ : ℕ} {ω a : ℝ}
    (hn_lb : (10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 8) ≤ (n : ℝ))
    (hm_def : m = Nat.floor (x * Real.sqrt n))
    (hs₀_def : s₀ = Nat.floor ((ε / 400) * x * Real.sqrt n))
    (hT_def : T = Nat.floor ((1 - ε / 200) * ((m - s₀ : ℕ) : ℝ)))
    (hh_def : h = m - (s₀ + T))
    (hω_def : ω = Real.pi / ((m - s₀ : ℕ) : ℝ))
    (ha_def : a = (3 / 2 : ℝ) * Real.log (1 / x))
    (hz₀_lo : (123 / 1000 : ℝ) * ((Real.exp a - 1) / a) * (s₀ : ℝ) ≤ (z₀ : ℝ))
    (hz₀_hi : (z₀ : ℝ) ≤ (325 / 100 : ℝ) * ((Real.exp a - 1) / a) * (s₀ : ℝ))
    (hM₁_hi : (M₁ : ℝ) ≤
      ((184 / 10 : ℝ) * ((Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2) + (21 / 100 : ℝ)) *
        (s₀ : ℝ) ^ 2) :
    ∃ E_good : Finset (Fin T → ℕ),
      (∀ w₂ ∈ E_good,
        1 ≤ lastVal z₀ w₂ ∧
        M₁ + sumPre z₀ w₂ + lastVal z₀ w₂ ≤ n ∧
        let k_s := lastVal z₀ w₂
        let n' := n - (M₁ + sumPre z₀ w₂)
        ((1 / (10 * (n : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))) *
            Real.exp (-(69 / 100 : ℝ) * ε / x ^ 2) ≤
          ((k_s : ℝ) / (n' : ℝ)) * poisProb (n' : ℝ) (n' - k_s) * forestHeightLeProb k_s n' h) ∧
      (99 / 100 : ℝ) * Real.exp (-(2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2) ≤
        ∑ w₂ ∈ E_good, gwTrajProb 1 z₀ (List.ofFn w₂) := by
  have d := stage2_scale_data hε0 hε1 hx0 hx hn_lb hm_def hs₀_def hT_def hh_def hω_def ha_def
    hz₀_lo hz₀_hi hM₁_hi
  obtain ⟨θ₀, hθ₀_mem, hF_zero⟩ := stage2_ivt_existence d
  have hroot := stage2_root_estimates d hθ₀_mem hF_zero
  rcases hroot with ⟨hC_pos, hθ₀_pos, hθ₀_le_pi2, hω_pos, hθT_lt_pi, hsinω_pos, hz₀_eq,
    hNrem_pos, hη_pos, hη_le, hM2_eq_1mη, hpg_ge_99, hD_div_pg, hh_ge_1, hμT_ge, _hμT_le,
    hηNrem_ge, hμTh_ge, hM2_Ntol, hμT_le_n2⟩
  set δ : ℝ := ε / 200
  set C : ℝ := (z₀ : ℝ) / Real.sin θ₀ ^ 2
  set μ : ℕ → ℝ := fun j => C * Real.sin (θ₀ + (j : ℝ) * ω) ^ 2
  set M2 : ℝ := tailSum μ 0 T
  set N_rem : ℝ := (n : ℝ) - (M₁ : ℝ)
  set η : ℝ := μ T ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε * N_rem)
  set N_tol : ℝ := (ε / 80) * (η * N_rem)
  have hμT_pos : 0 < μ T := lt_of_lt_of_le (by have := d.hsqrtn_pos; positivity) hμT_ge
  have hNtol_pos : 0 < N_tol := by dsimp only [N_tol]; positivity
  set B_box : ℕ := 2 * n + 1
  have hB_box : ∀ w : Fin T → ℕ,
      |(lastVal z₀ w : ℝ) - C * Real.sin (θ₀ + (T : ℝ) * ω) ^ 2| ≤
        (ε / 160) * (C * Real.sin (θ₀ + (T : ℝ) * ω) ^ 2) →
      |(sumPre z₀ w : ℝ) - tailSum (fun j => C * Real.sin (θ₀ + (j : ℝ) * ω) ^ 2) 0 T| ≤ N_tol →
      ∀ i : Fin T, w i < B_box := by
    intro w h1 h2 i
    have hks_le : (lastVal z₀ w : ℝ) ≤ (n : ℝ) := by
      have habs := (abs_le.mp h1).2
      have hμ_le : (1 + ε / 160) * μ T ≤ 2 * ((n : ℝ) / 2) := by
        nlinarith only [hμT_le_n2, hμT_pos, hε1]
      linarith only [habs, hμ_le]
    have hsp_le : (sumPre z₀ w : ℝ) ≤ (n : ℝ) := by
      have habs := (abs_le.mp h2).2
      linarith only [habs, hM2_Ntol, d.hNrem_le]
    have hwi : (w i : ℝ) ≤ (sumPre z₀ w : ℝ) + (lastVal z₀ w : ℝ) := by
      exact_mod_cast coord_le_sumPre_add_lastVal z₀ w i
    have hlt : (w i : ℝ) < (B_box : ℝ) := by
      dsimp only [B_box]; push_cast; linarith only [hwi, hks_le, hsp_le]
    exact_mod_cast hlt
  have hstage2 := lemma7_3b_c0_lower_bound hC_pos hθ₀_pos hθ₀_le_pi2 hω_pos T z₀ hθT_lt_pi
    hsinω_pos hz₀_eq (by positivity : (0 : ℝ) < ε / 160) hNtol_pos B_box hB_box
    (by linarith only [hpg_ge_99])
  set E_good : Finset (Fin T → ℕ) :=
    (Fintype.piFinset (fun _ : Fin T => Finset.range B_box)).filter (fun w =>
      |(lastVal z₀ w : ℝ) - μ T| ≤ (ε / 160) * μ T ∧
      |(sumPre z₀ w : ℝ) - M2| ≤ N_tol)
  refine ⟨E_good, ?_, ?_⟩
  · intro w₂ hw₂
    have hmem := (Finset.mem_filter.mp hw₂).2
    set k_s : ℕ := lastVal z₀ w₂
    have hks_lo : (159 / 160 : ℝ) * μ T ≤ (k_s : ℝ) := by
      have h1 := (abs_le.mp hmem.1).1
      nlinarith only [h1, hε1, hμT_pos]
    have hks_hi : (k_s : ℝ) ≤ (161 / 160 : ℝ) * μ T := by
      have h1 := (abs_le.mp hmem.1).2
      nlinarith only [h1, hε1, hμT_pos]
    have hsp_le_Nrem : (sumPre z₀ w₂ : ℝ) ≤ N_rem := by
      linarith only [(abs_le.mp hmem.2).2, hM2_Ntol]
    have hM1_sp_le : M₁ + sumPre z₀ w₂ ≤ n := by
      have : ((M₁ + sumPre z₀ w₂ : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; linarith only [hsp_le_Nrem]
      exact_mod_cast this
    set n' : ℕ := n - (M₁ + sumPre z₀ w₂)
    have hn'_eq : (n' : ℝ) = N_rem - (sumPre z₀ w₂ : ℝ) := by
      dsimp only [n', N_rem]; rw [Nat.cast_sub hM1_sp_le]; push_cast; ring
    have hNrem_sub_M2 : N_rem - M2 = η * N_rem := by linarith only [hM2_eq_1mη]
    have hn'_lo : (79 / 80 : ℝ) * (η * N_rem) ≤ (n' : ℝ) := by
      have h1 := (abs_le.mp hmem.2).2
      dsimp only [N_tol] at h1
      nlinarith only [hn'_eq, hNrem_sub_M2, h1, hε1, hη_pos, hNrem_pos]
    have hn'_hi : (n' : ℝ) ≤ (81 / 80 : ℝ) * (η * N_rem) := by
      have h1 := (abs_le.mp hmem.2).1
      dsimp only [N_tol] at h1
      have hε80 : (ε / 80) * (η * N_rem) ≤ (1 / 80 : ℝ) * (η * N_rem) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε1]) (mul_nonneg hη_pos.le hNrem_pos.le)
      linarith only [hn'_eq, hNrem_sub_M2, h1, hε80]
    have hn'_pos : (0 : ℝ) < (n' : ℝ) := by nlinarith only [hn'_lo, hη_pos, hNrem_pos]
    have hμT2_div : μ T ^ 2 / (η * N_rem) = (60 / 100 : ℝ) * ε / x ^ 2 := by
      have hη_mul : η * N_rem = μ T ^ 2 * x ^ 2 / ((60 / 100 : ℝ) * ε) := by
        dsimp only [η]; field_simp [hNrem_pos.ne', hε0.ne']
      rw [hη_mul]; field_simp [hμT_pos.ne', hx0.ne', hε0.ne']
    have hks2_lo : (50 / 100 : ℝ) * ε / x ^ 2 ≤ (k_s : ℝ) ^ 2 / (n' : ℝ) := by
      have h1 : ((159 / 160 : ℝ) * μ T) ^ 2 / ((81 / 80 : ℝ) * (η * N_rem)) ≤ (k_s : ℝ) ^ 2 / (n' : ℝ) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hks_lo 2) hn'_pos hn'_hi
      have h2 : ((159 / 160 : ℝ) * μ T) ^ 2 / ((81 / 80 : ℝ) * (η * N_rem)) =
          ((159 / 160 : ℝ) ^ 2 / (81 / 80 : ℝ)) * (μ T ^ 2 / (η * N_rem)) := by ring
      rw [h2, hμT2_div] at h1
      have hnum : (50 / 100 : ℝ) ≤ ((159 / 160 : ℝ) ^ 2 / (81 / 80 : ℝ)) * (60 / 100 : ℝ) := by norm_num
      have h3 : (50 / 100 : ℝ) * ε / x ^ 2 = (50 / 100 : ℝ) * (ε / x ^ 2) := by ring
      have h4 : ((159 / 160 : ℝ) ^ 2 / (81 / 80 : ℝ)) * ((60 / 100 : ℝ) * ε / x ^ 2) =
          (((159 / 160 : ℝ) ^ 2 / (81 / 80 : ℝ)) * (60 / 100 : ℝ)) * (ε / x ^ 2) := by ring
      nlinarith only [h1, hnum, h3, h4, show (0 : ℝ) ≤ ε / x ^ 2 by positivity]
    have hks2_hi : (k_s : ℝ) ^ 2 / (n' : ℝ) ≤ (70 / 100 : ℝ) * ε / x ^ 2 := by
      have h1 : (k_s : ℝ) ^ 2 / (n' : ℝ) ≤ ((161 / 160 : ℝ) * μ T) ^ 2 / ((79 / 80 : ℝ) * (η * N_rem)) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg k_s) hks_hi 2) (by positivity) hn'_lo
      have h2 : ((161 / 160 : ℝ) * μ T) ^ 2 / ((79 / 80 : ℝ) * (η * N_rem)) =
          ((161 / 160 : ℝ) ^ 2 / (79 / 80 : ℝ)) * (μ T ^ 2 / (η * N_rem)) := by ring
      rw [h2, hμT2_div] at h1
      have hnum : ((161 / 160 : ℝ) ^ 2 / (79 / 80 : ℝ)) * (60 / 100 : ℝ) ≤ (70 / 100 : ℝ) := by norm_num
      have h3 : (70 / 100 : ℝ) * ε / x ^ 2 = (70 / 100 : ℝ) * (ε / x ^ 2) := by ring
      have h4 : ((161 / 160 : ℝ) ^ 2 / (79 / 80 : ℝ)) * ((60 / 100 : ℝ) * ε / x ^ 2) =
          (((161 / 160 : ℝ) ^ 2 / (79 / 80 : ℝ)) * (60 / 100 : ℝ)) * (ε / x ^ 2) := by ring
      nlinarith only [h1, hnum, h3, h4, show (0 : ℝ) ≤ ε / x ^ 2 by positivity]
    have hkh_lo : (52 / 10 : ℝ) ≤ (k_s : ℝ) * (h : ℝ) / (n' : ℝ) := by
      have h1 : ((159 / 160 : ℝ) * μ T) * (h : ℝ) / ((81 / 80 : ℝ) * (η * N_rem)) ≤
          (k_s : ℝ) * (h : ℝ) / (n' : ℝ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hks_lo (Nat.cast_nonneg h)) hn'_pos hn'_hi
      have h2 : ((159 / 160 : ℝ) * μ T) * (h : ℝ) / ((81 / 80 : ℝ) * (η * N_rem)) =
          ((159 / 160 : ℝ) / (81 / 80 : ℝ)) * (μ T * (h : ℝ) / (η * N_rem)) := by ring
      have h3 : ((159 / 160 : ℝ) / (81 / 80 : ℝ)) * (58 / 10 : ℝ) ≤
          ((159 / 160 : ℝ) / (81 / 80 : ℝ)) * (μ T * (h : ℝ) / (η * N_rem)) := by gcongr
      nlinarith only [h1, h2, h3, show (52 / 10 : ℝ) ≤ ((159 / 160 : ℝ) / (81 / 80 : ℝ)) * (58 / 10 : ℝ) by norm_num]
    set B : ℕ := Nat.floor ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)))
    have hB_le : (B : ℝ) ≤ (1 / 10 : ℝ) * ε / x ^ 2 := by
      have h1 : (B : ℝ) ≤ (k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)) := Nat.floor_le (by positivity)
      rw [show (k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)) = ((k_s : ℝ) ^ 2 / (n' : ℝ)) / (703 / 100 : ℝ) by ring] at h1
      have h2 : ((k_s : ℝ) ^ 2 / (n' : ℝ)) / (703 / 100 : ℝ) ≤ ((70 / 100 : ℝ) * ε / x ^ 2) / (703 / 100 : ℝ) :=
        div_le_div_of_nonneg_right hks2_hi (by norm_num)
      have hnum : (70 / 100 : ℝ) / (703 / 100 : ℝ) ≤ (1 / 10 : ℝ) := by norm_num
      nlinarith only [h1, h2, hnum, show (0 : ℝ) ≤ ε / x ^ 2 by positivity,
        show ((70 / 100 : ℝ) * ε / x ^ 2) / (703 / 100 : ℝ) = ((70 / 100 : ℝ) / (703 / 100 : ℝ)) * (ε / x ^ 2) by ring,
        show (1 / 10 : ℝ) * ε / x ^ 2 = (1 / 10 : ℝ) * (ε / x ^ 2) by ring]
    have heps_x2_ge : (10 : ℝ) ^ 20 ≤ ε / x ^ 2 := by
      rw [le_div_iff₀ (pow_pos hx0 2)]
      have hx2 : x ^ 2 ≤ ε ^ 2 / (200 : ℝ) ^ 14 := by
        calc x ^ 2 ≤ (ε / (200 : ℝ) ^ 7) ^ 2 := pow_le_pow_left₀ hx0.le d.hx_le_eps_div 2
          _ = ε ^ 2 / (200 : ℝ) ^ 14 := by rw [div_pow]; ring
      have he2 : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε1]
      nlinarith only [hx2, he2, show (10 : ℝ) ^ 20 / (200 : ℝ) ^ 14 ≤ 1 by norm_num,
        show (10 : ℝ) ^ 20 * (ε ^ 2 / (200 : ℝ) ^ 14) = ((10 : ℝ) ^ 20 / (200 : ℝ) ^ 14) * ε ^ 2 by ring]
    have hB_ge_1 : 1 ≤ B := by
      apply Nat.le_floor; push_cast
      rw [show (k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)) = ((k_s : ℝ) ^ 2 / (n' : ℝ)) / (703 / 100 : ℝ) by ring]
      nlinarith only [hks2_lo, heps_x2_ge, show (50 / 100 : ℝ) * ε / x ^ 2 = (50 / 100 : ℝ) * (ε / x ^ 2) by ring]
    have hks_ge_1000 : (1000 : ℝ) * (ε / x ^ 2) ≤ (k_s : ℝ) := by
      have h1 : (159 / 160 : ℝ) * (3 * δ ^ 2 * Real.sqrt (n : ℝ) / x) ≤ (k_s : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hμT_ge (by norm_num)) hks_lo
      have h2 : (159 / 160 : ℝ) * (3 * δ ^ 2 * Real.sqrt (n : ℝ) / x) =
          (477 / 6400000 : ℝ) * (ε ^ 2 * (x * Real.sqrt (n : ℝ))) / x ^ 2 := by
        dsimp only [δ]; field_simp [hx0.ne']; ring
      have h3 : (10 : ℝ) ^ 8 / (ε ^ 4 * x ^ 3) ≤ ε ^ 2 * (x * Real.sqrt (n : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left d.hxsqrtn_lb (sq_nonneg ε)
        have hs : ε ^ 2 * ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 3)) = (10 : ℝ) ^ 8 / (ε ^ 4 * x ^ 3) := by
          field_simp [hε0.ne', hx0.ne']
        linarith only [hm, hs]
      have h4 : (10 : ℝ) ^ 12 * ε ≤ (10 : ℝ) ^ 8 / (ε ^ 4 * x ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        have he5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε0.le hε1
        have hx3 : x ^ 3 ≤ (1 / 200 : ℝ) ^ 21 := by
          calc x ^ 3 ≤ ((1 / 200 : ℝ) ^ 7) ^ 3 := pow_le_pow_left₀ hx0.le d.hx_le_c 3
            _ = (1 / 200 : ℝ) ^ 21 := by ring
        have hden : ε ^ 5 * x ^ 3 ≤ (1 / 200 : ℝ) ^ 21 := by nlinarith only [he5, hx3, pow_nonneg hx0.le 3]
        nlinarith only [hden, show (10 : ℝ) ^ 12 * (1 / 200 : ℝ) ^ 21 ≤ (10 : ℝ) ^ 8 by norm_num,
          show (10 : ℝ) ^ 12 * ε * (ε ^ 4 * x ^ 3) = (10 : ℝ) ^ 12 * (ε ^ 5 * x ^ 3) by ring]
      have h5 : (1000 : ℝ) * (ε / x ^ 2) ≤ (477 / 6400000 : ℝ) * ((10 : ℝ) ^ 12 * ε) / x ^ 2 := by
        rw [show (1000 : ℝ) * (ε / x ^ 2) = (1000 * ε) / x ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by nlinarith only [hε0]) (sq_nonneg x)
      have h6 : (477 / 6400000 : ℝ) * ((10 : ℝ) ^ 12 * ε) / x ^ 2 ≤
          (477 / 6400000 : ℝ) * (ε ^ 2 * (x * Real.sqrt (n : ℝ))) / x ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans h4 h3) (by norm_num)) (sq_nonneg x)
      linarith only [h1, h2, h5, h6]
    have hks_ge_10000B : 10000 * B ≤ k_s := by
      have hR : ((10000 * B : ℕ) : ℝ) ≤ (k_s : ℝ) := by
        push_cast
        have h1 : (10000 : ℝ) * (B : ℝ) ≤ (10000 : ℝ) * ((1 / 10 : ℝ) * ε / x ^ 2) := by gcongr
        have h2 : (10000 : ℝ) * ((1 / 10 : ℝ) * ε / x ^ 2) = 1000 * (ε / x ^ 2) := by ring
        linarith only [h1, h2, hks_ge_1000]
      exact_mod_cast hR
    have hks_B : 10000 ≤ k_s / B := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hks_ge_1 : 1 ≤ k_s := by omega
    have h200ks_le_n' : 200 * k_s ≤ n' := by
      have hR : ((200 * k_s : ℕ) : ℝ) ≤ (n' : ℝ) := by
        push_cast
        have h1 : (k_s : ℝ) ^ 2 ≤ (70 / 100 : ℝ) * (ε / x ^ 2) * (n' : ℝ) := by
          have := (div_le_iff₀ hn'_pos).mp hks2_hi
          linarith only [this, show (70 / 100 : ℝ) * ε / x ^ 2 * (n' : ℝ) = (70 / 100 : ℝ) * (ε / x ^ 2) * (n' : ℝ) by ring]
        have h2 : (200 : ℝ) * ((70 / 100 : ℝ) * (ε / x ^ 2)) ≤ (k_s : ℝ) := by
          nlinarith only [hks_ge_1000, show (0 : ℝ) ≤ ε / x ^ 2 by positivity]
        have hks_pos : (0 : ℝ) < (k_s : ℝ) := by positivity
        nlinarith only [h1, h2, hks_pos, hn'_pos]
      exact_mod_cast hR
    have hM1_sp_ks_le : M₁ + sumPre z₀ w₂ + k_s ≤ n := by omega
    have hm0_100r : 100 * (k_s / B + 1) ≤ n' / B := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : k_s / B * B ≤ k_s := Nat.div_mul_le_self k_s B
      have h2 : B ≤ k_s := by omega
      calc 100 * (k_s / B + 1) * B = 100 * (k_s / B * B) + 100 * B := by ring
        _ ≤ 100 * k_s + 100 * k_s := by omega
        _ = 200 * k_s := by ring
        _ ≤ n' := h200ks_le_n'
    have hΔB : B - 1 ≤ Nat.floor ((4 / 100 : ℝ) * ((n' / B : ℕ) : ℝ)) := by
      apply Nat.le_floor
      have h26B2 : 26 * B ^ 2 ≤ n' := by
        have hR : ((26 * B ^ 2 : ℕ) : ℝ) ≤ (n' : ℝ) := by
          push_cast
          have hB2 : (B : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * (ε ^ 2 / x ^ 4) := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le 2
            linarith only [this, show ((1 / 10 : ℝ) * ε / x ^ 2) ^ 2 = (1 / 100 : ℝ) * (ε ^ 2 / x ^ 4) by ring]
          have hn'_lb : (8 * (10 : ℝ) ^ 7) / (ε ^ 9 * x ^ 8) ≤ (n' : ℝ) := by
            have h1 : (79 / 80 : ℝ) * ((9 / (10 : ℝ) ^ 9) * ε ^ 3 * (n : ℝ)) ≤ (n' : ℝ) :=
              le_trans (mul_le_mul_of_nonneg_left hηNrem_ge (by norm_num)) hn'_lo
            have h2 : (8 / (10 : ℝ) ^ 9) * ε ^ 3 * ((10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 8)) ≤
                (79 / 80 : ℝ) * ((9 / (10 : ℝ) ^ 9) * ε ^ 3 * (n : ℝ)) := by
              have ha : (8 / (10 : ℝ) ^ 9 : ℝ) ≤ (79 / 80 : ℝ) * (9 / (10 : ℝ) ^ 9 : ℝ) := by norm_num
              have hb : (8 / (10 : ℝ) ^ 9) * ε ^ 3 * ((10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 8)) ≤
                  (8 / (10 : ℝ) ^ 9) * ε ^ 3 * (n : ℝ) := by gcongr
              nlinarith only [ha, hb, pow_pos hε0 3, d.hn_pos]
            have h3 : (8 / (10 : ℝ) ^ 9) * ε ^ 3 * ((10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 8)) =
                (8 * (10 : ℝ) ^ 7) / (ε ^ 9 * x ^ 8) := by field_simp [hε0.ne', hx0.ne']
            linarith only [h1, h2, h3]
          have hcmp : 26 * ((1 / 100 : ℝ) * (ε ^ 2 / x ^ 4)) ≤ (8 * (10 : ℝ) ^ 7) / (ε ^ 9 * x ^ 8) := by
            rw [show 26 * ((1 / 100 : ℝ) * (ε ^ 2 / x ^ 4)) = (26 / 100 : ℝ) * ε ^ 2 / x ^ 4 by ring,
              div_le_div_iff₀ (pow_pos hx0 4) (by positivity)]
            have he11 : ε ^ 11 ≤ 1 := pow_le_one₀ hε0.le hε1
            have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ hx0.le d.hx_le_1
            have h1 : (26 / 100 : ℝ) * ε ^ 2 * (ε ^ 9 * x ^ 8) =
                (26 / 100 : ℝ) * (ε ^ 11 * x ^ 4) * x ^ 4 := by ring
            have h2 : ε ^ 11 * x ^ 4 ≤ 1 := by nlinarith only [he11, hx4, pow_nonneg hx0.le 4]
            nlinarith only [h1, h2, pow_pos hx0 4]
          nlinarith only [hB2, hn'_lb, hcmp]
        exact_mod_cast hR
      have hdiv_ge : 26 * B ≤ n' / B := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [h26B2])
      have hdivR : (26 : ℝ) * (B : ℝ) ≤ ((n' / B : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
      have hsub : ((B - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B 1
      linarith only [hdivR, hsub]
    have hstage3 := stage3_small_eps_block_bound hε0 hε1 hx0 hx hh_ge_1 hks2_lo hks2_hi hkh_lo
      hks_B hm0_100r hΔB
    have hn'_le_n : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (M₁ + sumPre z₀ w₂)
    have hpref_le : (1 / (10 * (n : ℝ))) ≤ (1 / (10 * (n' : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hn'_le_n])
    refine ⟨hks_ge_1, hM1_sp_ks_le, ?_⟩
    exact le_trans (by gcongr) hstage3
  · have hexp_le : Real.exp (-(2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2) ≤
        Real.exp (-(2 * (1 + ω / (3 * Real.sin θ₀)) * C * ω ^ 2 *
          ((T : ℝ) / 2 + (Real.sin (2 * (θ₀ + (T : ℝ) * ω)) - Real.sin (2 * θ₀)) / (4 * Real.sin ω)) + 1) /
          (1 - (∑ i ∈ Finset.range T, 1 / μ (1 + i)) / (ε / 160) ^ 2 -
            M2 ^ 2 * (∑ i ∈ Finset.range T, 1 / μ (1 + i)) / N_tol ^ 2)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]
      linarith only [hD_div_pg]
    have hmul := mul_le_mul hpg_ge_99 hexp_le (Real.exp_pos _).le (by linarith only [hpg_ge_99])
    exact le_trans hmul hstage2

set_option maxHeartbeats 800000 in
/-- Proposition 7.3(2): For every `ε ∈ (0, 1]`, `0 < y ≤ x ≤ (ε / 200)^7`, and every
integer `n ≥ N_dec^{(b)}(x, y, ε)`,
`P(E_dec(x, y)) ≥ (y_eff / x)² exp(-(2π² + 0.85 ε) / x²)`. -/
theorem prop7_3_exact_cycle_height_lower_tail {x y ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hy0 : 0 < y) (hyx : y ≤ x) (hx : x ≤ (ε / 200) ^ 7)
    (n : ℕ) [NeZero n] (hn : N_dec_b x y ε ≤ n) :
    P_lb_b x y ε ≤ (dfaProb n).prob (eventEdec n x y) := by
  classical
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
  set y_eff : ℝ := min y ((125 / 1000000 : ℝ) * ε * x) with hy_eff_def
  have hy_eff_pos : 0 < y_eff := lt_min hy0 (by positivity)
  have hy_eff_le_y : y_eff ≤ y := min_le_left _ _
  have hy_eff_le_cap : y_eff ≤ (125 / 1000000 : ℝ) * ε * x := min_le_right _ _
  have hy_eff_le_x : y_eff ≤ x := le_trans hy_eff_le_y hyx
  have hx_le_c : x ≤ (1 / 200 : ℝ) ^ 7 :=
    le_trans hx (pow_le_pow_left₀ (by positivity) (by linarith only [hε1]) 7)
  have hx_le_1 : x ≤ 1 := le_trans hx_le_c (by norm_num)
  have hn_ceil : (10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 6 * y_eff ^ 2) ≤ (n : ℝ) := by
    have h1 : (N_dec_b x y ε : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact le_trans (Nat.le_ceil _) h1
  have hn_lb : (10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 8) ≤ (n : ℝ) := by
    have hden : ε ^ 12 * x ^ 6 * y_eff ^ 2 ≤ ε ^ 12 * x ^ 8 := by
      have hy2 : y_eff ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy_eff_pos.le hy_eff_le_x 2
      have h1 := mul_le_mul_of_nonneg_left hy2 (by positivity : (0 : ℝ) ≤ ε ^ 12 * x ^ 6)
      linarith only [h1, show ε ^ 12 * x ^ 6 * x ^ 2 = ε ^ 12 * x ^ 8 by ring]
    exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) hn_ceil
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_lb
  have hn_ge_1 : 1 ≤ n := NeZero.one_le
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hyeff_sqrtn_ge : (10 : ℝ) ^ 8 ≤ y_eff * Real.sqrt (n : ℝ) := by
    have h1 : ((10 : ℝ) ^ 8) ^ 2 ≤ (y_eff * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hn_ceil (sq_nonneg y_eff)
      have hsimp : y_eff ^ 2 * ((10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 6 * y_eff ^ 2)) =
          (10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 6) := by field_simp [hε0.ne', hx0.ne', hy_eff_pos.ne']
      have hden : ε ^ 12 * x ^ 6 ≤ 1 := by
        nlinarith only [pow_le_one₀ hε0.le hε1 (n := 12), pow_le_one₀ hx0.le hx_le_1 (n := 6),
          pow_nonneg hx0.le 6]
      have hge : ((10 : ℝ) ^ 8) ^ 2 ≤ (10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 6) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [hden]
      linarith only [hmul, hsimp, hge]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
  -- Parameters
  set m : ℕ := Nat.floor (x * Real.sqrt (n : ℝ)) with hm_def
  set s₀ : ℕ := Nat.floor ((ε / 400) * x * Real.sqrt (n : ℝ)) with hs₀_def
  set T : ℕ := Nat.floor ((1 - ε / 200) * ((m - s₀ : ℕ) : ℝ)) with hT_def
  set s : ℕ := s₀ + T
  set h : ℕ := m - s with hh_def
  set ω : ℝ := Real.pi / ((m - s₀ : ℕ) : ℝ) with hω_def
  set a : ℝ := (3 / 2 : ℝ) * Real.log (1 / x) with ha_def
  -- Stage-1 parameter verification
  have hsqrt_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_x_le : Real.sqrt x ≤ (ε / 200) ^ 3 := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have h76 : (ε / 200) ^ 7 ≤ (ε / 200) ^ 6 := by
      have hle1 : ε / 200 ≤ 1 := by linarith only [hε1]
      have h7 : (ε / 200) ^ 7 = (ε / 200) ^ 6 * (ε / 200) := by ring
      nlinarith only [h7, hle1, pow_nonneg (by positivity : (0 : ℝ) ≤ ε / 200) 6]
    linarith only [hx, h76, show ((ε / 200) ^ 3) ^ 2 = (ε / 200) ^ 6 by ring]
  have ha_ge_15 : (15 : ℝ) ≤ a := by
    rw [ha_def]
    have hlog10 : (10 : ℝ) ≤ Real.log (1 / x) := by
      rw [Real.le_log_iff_exp_le (div_pos zero_lt_one hx0)]
      have he10 : Real.exp 10 ≤ (3 : ℝ) ^ 10 := by
        calc Real.exp 10 = Real.exp ((10 : ℕ) * (1 : ℝ)) := by norm_num
          _ = Real.exp 1 ^ 10 := Real.exp_nat_mul 1 10
          _ ≤ 3 ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 10
      have hinv : (200 : ℝ) ^ 7 ≤ 1 / x := by
        rw [le_div_iff₀ hx0]
        have hm := mul_le_mul_of_nonneg_left hx_le_c (by positivity : (0 : ℝ) ≤ (200 : ℝ) ^ 7)
        linarith only [hm, show (200 : ℝ) ^ 7 * (1 / 200 : ℝ) ^ 7 = 1 by norm_num]
      linarith only [he10, hinv, show (3 : ℝ) ^ 10 ≤ (200 : ℝ) ^ 7 by norm_num]
    linarith only [hlog10]
  have ha_ge_1 : (1 : ℝ) ≤ a := by linarith only [ha_ge_15]
  have ha_le_sqrt : a ≤ 3 / Real.sqrt x := by
    rw [ha_def]
    have hsq : 1 / x = (1 / Real.sqrt x) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt hx0.le]
    have h1 : Real.log (1 / x) = 2 * Real.log (1 / Real.sqrt x) := by rw [hsq, Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hsqrt_x_pos)
    have h3 : (3 / 2 : ℝ) * (2 * (1 / Real.sqrt x)) = 3 / Real.sqrt x := by ring
    linarith only [h1, h2, h3]
  have hs₀_le : (s₀ : ℝ) ≤ (ε / 400) * x * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
  have hs₀_ge : (ε / 400) * x * Real.sqrt (n : ℝ) - 1 ≤ (s₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((ε / 400) * x * Real.sqrt (n : ℝ))]
  have hβxsqrtn_ge : 20 * (y_eff * Real.sqrt (n : ℝ)) ≤ (ε / 400) * x * Real.sqrt (n : ℝ) := by
    have h1 : 20 * y_eff ≤ (ε / 400) * x := by linarith only [hy_eff_le_cap]
    have h2 := mul_le_mul_of_nonneg_right h1 hsqrtn_pos.le
    linarith only [h2, show 20 * y_eff * Real.sqrt (n : ℝ) = 20 * (y_eff * Real.sqrt (n : ℝ)) by ring,
      show (ε / 400) * x * Real.sqrt (n : ℝ) = ε / 400 * x * Real.sqrt (n : ℝ) by ring]
  have hs₀_ge_1000 : 1000 ≤ s₀ := by
    have hR : (1000 : ℝ) ≤ (s₀ : ℝ) := by linarith only [hs₀_ge, hβxsqrtn_ge, hyeff_sqrtn_ge]
    exact_mod_cast hR
  have hs₀_pos : 1 ≤ s₀ := by omega
  have hs₀_a : 200 * (a ^ 2 + 1) ≤ (s₀ : ℝ) := by
    have ha2 : a ^ 2 ≤ 9 / x := by
      have h1 := pow_le_pow_left₀ (by linarith only [ha_ge_1]) ha_le_sqrt 2
      rw [div_pow, Real.sq_sqrt hx0.le] at h1; norm_num at h1; exact h1
    have h200 : 200 * (a ^ 2 + 1) ≤ 2000 / x := by
      have hx1 : (1 : ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith only [hx_le_1]
      linarith only [ha2, hx1, show (200 : ℝ) * (9 / x + 1 / x) = 2000 / x by ring]
    have hsqrtn_lb : (10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 4) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n)]
      calc ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 4)) ^ 2 = (10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 8) := by ring
        _ ≤ (n : ℝ) := hn_lb
    have hβ_ge : 2001 / x ≤ (ε / 400) * x * Real.sqrt (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hsqrtn_lb (by positivity : (0 : ℝ) ≤ (ε / 400) * x)
      have hs : (ε / 400) * x * ((10 : ℝ) ^ 8 / (ε ^ 6 * x ^ 4)) =
          ((10 : ℝ) ^ 8 / (400 * ε ^ 5 * x ^ 2)) / x := by field_simp [hε0.ne', hx0.ne']
      have hden : ε ^ 5 * x ^ 2 ≤ 1 := by
        nlinarith only [pow_le_one₀ hε0.le hε1 (n := 5), pow_le_one₀ hx0.le hx_le_1 (n := 2), sq_nonneg x]
      have hge : (2001 : ℝ) ≤ (10 : ℝ) ^ 8 / (400 * ε ^ 5 * x ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith only [hden]
      have hge' := div_le_div_of_nonneg_right hge hx0.le
      linarith only [hm, hs, hge']
    have h1_le : (1 : ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith only [hx_le_1]
    linarith only [h200, hβ_ge, hs₀_ge, h1_le, show (2001 : ℝ) / x - 1 / x = 2000 / x by ring]
  have hs₀_le_m : s₀ ≤ m := by
    rw [hs₀_def, hm_def]
    exact Nat.floor_mono (by
      have h1 : ε / 400 ≤ 1 := by linarith only [hε1]
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hx0.le hsqrtn_pos.le)
      linarith only [h2, show (ε / 400) * (x * Real.sqrt (n : ℝ)) = ε / 400 * x * Real.sqrt (n : ℝ) by ring])
  have hT_le_m' : T ≤ m - s₀ := by
    rw [hT_def]; exact Nat.floor_le_of_le (by nlinarith only [hε0, Nat.cast_nonneg (α := ℝ) (m - s₀)])
  have hs_le_m : s ≤ m := by dsimp only [s]; omega
  have hT_ge_1 : 1 ≤ T := by
    have hm'_ge : (1000 : ℝ) ≤ ((m - s₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hs₀_le_m]
      have hm_ge : x * Real.sqrt (n : ℝ) - 1 ≤ (m : ℝ) := by linarith [Nat.lt_floor_add_one (x * Real.sqrt (n : ℝ))]
      have hxsq : (10 : ℝ) ^ 8 ≤ x * Real.sqrt (n : ℝ) :=
        le_trans hyeff_sqrtn_ge (mul_le_mul_of_nonneg_right hy_eff_le_x hsqrtn_pos.le)
      nlinarith only [hm_ge, hs₀_le, hε1, hxsq]
    apply Nat.le_floor; push_cast; nlinarith only [hm'_ge, hε1]
  have hs_ge_1 : 1 ≤ s := by dsimp only [s]; omega
  -- Define `K0` and verify `∑ k₀ ∈ K0, (k₀ : ℝ) ≥ (20 / 100) * y_eff^2 * n`
  set a₀ : ℕ := Nat.ceil ((1 / 2 : ℝ) * y_eff * Real.sqrt (n : ℝ))
  set b₀ : ℕ := Nat.floor ((99 / 100 : ℝ) * y_eff * Real.sqrt (n : ℝ))
  set K0 : Finset ℕ := Finset.Icc a₀ b₀
  have ha₀_le : (a₀ : ℝ) ≤ (51 / 100 : ℝ) * (y_eff * Real.sqrt (n : ℝ)) := by
    have h1 : (a₀ : ℝ) < (1 / 2 : ℝ) * y_eff * Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1, hyeff_sqrtn_ge]
  have ha₀_ge : (1 / 2 : ℝ) * (y_eff * Real.sqrt (n : ℝ)) ≤ (a₀ : ℝ) := by
    have := Nat.le_ceil ((1 / 2 : ℝ) * y_eff * Real.sqrt (n : ℝ))
    linarith only [this]
  have hb₀_ge : (98 / 100 : ℝ) * (y_eff * Real.sqrt (n : ℝ)) ≤ (b₀ : ℝ) := by
    have h1 : (99 / 100 : ℝ) * y_eff * Real.sqrt (n : ℝ) - 1 < (b₀ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((99 / 100 : ℝ) * y_eff * Real.sqrt (n : ℝ))]
    linarith only [h1, hyeff_sqrtn_ge]
  have hb₀_le : (b₀ : ℝ) ≤ (99 / 100 : ℝ) * (y_eff * Real.sqrt (n : ℝ)) := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (99 / 100 : ℝ) * y_eff * Real.sqrt (n : ℝ))
    linarith only [this]
  have ha₀_le_b₀ : a₀ ≤ b₀ := by
    have : (a₀ : ℝ) ≤ (b₀ : ℝ) := by linarith only [ha₀_le, hb₀_ge, hyeff_sqrtn_ge]
    exact_mod_cast this
  have hsum_K0 : (20 / 100 : ℝ) * y_eff ^ 2 * (n : ℝ) ≤ ∑ k₀ ∈ K0, (k₀ : ℝ) := by
    have hcard : (47 / 100 : ℝ) * (y_eff * Real.sqrt (n : ℝ)) ≤ (K0.card : ℝ) := by
      rw [Nat.card_Icc]
      have : ((b₀ + 1 - a₀ : ℕ) : ℝ) = (b₀ : ℝ) + 1 - (a₀ : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; linarith only [ha₀_le, hb₀_ge]
    have hpt : ∀ k₀ ∈ K0, (1 / 2 : ℝ) * (y_eff * Real.sqrt (n : ℝ)) ≤ (k₀ : ℝ) := by
      intro k₀ hk₀
      have : (a₀ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk₀).1
      linarith only [this, ha₀_ge]
    have h1 : (K0.card : ℝ) * ((1 / 2 : ℝ) * (y_eff * Real.sqrt (n : ℝ))) ≤ ∑ k₀ ∈ K0, (k₀ : ℝ) := by
      calc (K0.card : ℝ) * ((1 / 2 : ℝ) * (y_eff * Real.sqrt (n : ℝ)))
          = ∑ _k₀ ∈ K0, ((1 / 2 : ℝ) * (y_eff * Real.sqrt (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k₀ ∈ K0, (k₀ : ℝ) := Finset.sum_le_sum hpt
    have h2 : ((47 / 100 : ℝ) * (y_eff * Real.sqrt (n : ℝ))) * ((1 / 2 : ℝ) * (y_eff * Real.sqrt (n : ℝ))) =
        (47 / 200 : ℝ) * y_eff ^ 2 * (n : ℝ) := by
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc ((47 / 100 : ℝ) * (y_eff * Real.sqrt (n : ℝ))) * ((1 / 2 : ℝ) * (y_eff * Real.sqrt (n : ℝ)))
          = (47 / 200 : ℝ) * y_eff ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = (47 / 200 : ℝ) * y_eff ^ 2 * (n : ℝ) := by rw [hsqn]
    have h3 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (y_eff * Real.sqrt (n : ℝ)))
    nlinarith only [h1, h2, h3, sq_nonneg y_eff, hn_pos]
  -- Define Stage-1 sets `Ek0` and Stage-2/3 sets `Egood`
  let f_a : ℝ := (Real.exp a - 1) / a
  let s_a : ℝ := (Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2
  let Ek0 : ℕ → Finset (Fin s₀ → ℕ) := fun k₀ =>
    (Fintype.piFinset (fun _ : Fin s₀ =>
      Finset.range (Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ) + 4 * (k₀ : ℝ) * (s₀ : ℝ)) + 2))).filter
      (fun w =>
        (123 / 1000 : ℝ) * f_a * (s₀ : ℝ) ≤ (lastVal k₀ w : ℝ) ∧
        (lastVal k₀ w : ℝ) ≤ (325 / 100 : ℝ) * f_a * (s₀ : ℝ) ∧
        (sumPre k₀ w : ℝ) ≤ ((184 / 10 : ℝ) * s_a + (21 / 100 : ℝ)) * (s₀ : ℝ) ^ 2)
  let stage2_exists : ∀ (k₀ : ℕ) (w₁ : Fin s₀ → ℕ),
      w₁ ∈ Ek0 k₀ →
      ∃ E_good : Finset (Fin T → ℕ),
        (∀ w₂ ∈ E_good,
          1 ≤ lastVal (lastVal k₀ w₁) w₂ ∧
          sumPre k₀ w₁ + sumPre (lastVal k₀ w₁) w₂ + lastVal (lastVal k₀ w₁) w₂ ≤ n ∧
          let k_s := lastVal (lastVal k₀ w₁) w₂
          let n' := n - (sumPre k₀ w₁ + sumPre (lastVal k₀ w₁) w₂)
          ((1 / (10 * (n : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))) *
              Real.exp (-(69 / 100 : ℝ) * ε / x ^ 2) ≤
            ((k_s : ℝ) / (n' : ℝ)) * poisProb (n' : ℝ) (n' - k_s) * forestHeightLeProb k_s n' h) ∧
        (99 / 100 : ℝ) * Real.exp (-(2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2) ≤
          ∑ w₂ ∈ E_good, gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂) := fun k₀ w₁ hw₁ => by
    have hmem := (Finset.mem_filter.mp hw₁).2
    exact stage2_and_3_block_bound hε0 hε1 hx0 hx hn_lb hm_def hs₀_def hT_def hh_def hω_def ha_def
      hmem.1 hmem.2.1 hmem.2.2
  let Egood : ∀ (k₀ : ℕ) (w₁ : Fin s₀ → ℕ), Finset (Fin T → ℕ) := fun k₀ w₁ =>
    if hw₁ : w₁ ∈ Ek0 k₀ then (stage2_exists k₀ w₁ hw₁).choose else ∅
  have hEgood_spec : ∀ (k₀ : ℕ) (w₁ : Fin s₀ → ℕ) (hw₁ : w₁ ∈ Ek0 k₀),
      (∀ w₂ ∈ Egood k₀ w₁,
        1 ≤ lastVal (lastVal k₀ w₁) w₂ ∧
        sumPre k₀ w₁ + sumPre (lastVal k₀ w₁) w₂ + lastVal (lastVal k₀ w₁) w₂ ≤ n ∧
        let k_s := lastVal (lastVal k₀ w₁) w₂
        let n' := n - (sumPre k₀ w₁ + sumPre (lastVal k₀ w₁) w₂)
        ((1 / (10 * (n : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))) *
            Real.exp (-(69 / 100 : ℝ) * ε / x ^ 2) ≤
          ((k_s : ℝ) / (n' : ℝ)) * poisProb (n' : ℝ) (n' - k_s) * forestHeightLeProb k_s n' h) ∧
      (99 / 100 : ℝ) * Real.exp (-(2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2) ≤
        ∑ w₂ ∈ Egood k₀ w₁, gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂) := by
    intro k₀ w₁ hw₁
    simp only [Egood, hw₁, ↓reduceDIte]
    exact (stage2_exists k₀ w₁ hw₁).choose_spec
  -- Reduce `(dfaProb n).prob (eventEdec n x y)` to uniform random mapping probability
  have hdfa_eq : (dfaProb n).prob (eventEdec n x y) =
      (FinProb.uniform (Ω := Fin n → Fin n)).prob
        (fun f => ((cyclicVertices f).card : ℝ) ≤ y * Real.sqrt (n : ℝ) ∧ hasHeightLe f m) := by
    unfold eventEdec
    rw [← hm_def]
    exact dfaProb_prob_false n
      (fun f => ((cyclicVertices f).card : ℝ) ≤ y * Real.sqrt (n : ℝ) ∧ hasHeightLe f m)
  rw [hdfa_eq]
  -- Disjoint union over `S_triple = Σ k₀ ∈ K0, Σ w₁ ∈ Ek0 k₀, Egood k₀ w₁`
  let S_triple : Finset (Σ k₀ : ℕ, Σ _w₁ : Fin s₀ → ℕ, Fin T → ℕ) :=
    K0.sigma (fun k₀ => (Ek0 k₀).sigma (fun w₁ => Egood k₀ w₁))
  let E_triple : (Σ _k₀ : ℕ, Σ _w₁ : Fin s₀ → ℕ, Fin T → ℕ) → (Fin n → Fin n) → Prop :=
    fun p f => (∀ t : Fin (s + 1), (distLayer f t.1).card = concatLayerSizes p.1 p.2.1 p.2.2 t) ∧
      hasHeightLe f m
  have hdisj : Set.PairwiseDisjoint (S_triple : Set _)
      (fun p => Finset.univ.filter (E_triple p)) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    have h1 := (Finset.mem_filter.mp hf1).2.1
    have h2 := (Finset.mem_filter.mp hf2).2.1
    apply hne
    have hcl : ∀ t : Fin (s + 1), concatLayerSizes p₁.1 p₁.2.1 p₁.2.2 t =
        concatLayerSizes p₂.1 p₂.2.1 p₂.2.2 t := fun t => (h1 t).symm.trans (h2 t)
    have hk0 : p₁.1 = p₂.1 := by
      have := hcl 0
      simpa [concatLayerSizes_zero] using this
    have hw1 : p₁.2.1 = p₂.2.1 := by
      funext i
      have := hcl ⟨i.1 + 1, by dsimp only [s]; omega⟩
      simp only [concatLayerSizes, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        show i.1 + 1 ≤ s₀ by omega, Nat.add_sub_cancel] at this
      exact this
    have hw2 : p₁.2.2 = p₂.2.2 := by
      funext j
      have := hcl ⟨s₀ + j.1 + 1, by dsimp only [s]; omega⟩
      have ha : ¬ (s₀ + j.1 + 1 = 0) := by omega
      have hb : ¬ (s₀ + j.1 + 1 ≤ s₀) := by omega
      simp only [concatLayerSizes, ha, hb, ↓reduceDIte] at this
      convert this using 2 <;> exact Fin.ext (by dsimp; omega)
    rcases p₁ with ⟨k₁, w₁₁, w₁₂⟩
    rcases p₂ with ⟨k₂, w₂₁, w₂₂⟩
    dsimp only at hk0 hw1 hw2
    subst hk0; subst hw1; subst hw2; rfl
  have hsub : S_triple.biUnion (fun p => Finset.univ.filter (E_triple p)) ⊆
      Finset.univ.filter (fun f : Fin n → Fin n =>
        ((cyclicVertices f).card : ℝ) ≤ y * Real.sqrt (n : ℝ) ∧ hasHeightLe f m) := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨p, hpS, hfp⟩
    have hfp' := (Finset.mem_filter.mp hfp).2
    have hk0_mem : p.1 ∈ K0 := (Finset.mem_sigma.mp hpS).1
    have hk0_le_b0 : (p.1 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk0_mem).2
    have hcyc : (cyclicVertices f).card = p.1 := by
      rw [← distLayer_zero_eq_cyclic f]
      have := hfp'.1 0
      simpa [concatLayerSizes_zero] using this
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ f, ?_, hfp'.2⟩
    rw [hcyc]
    have h1 : (p.1 : ℝ) ≤ y_eff * Real.sqrt (n : ℝ) := by nlinarith only [hk0_le_b0, hb₀_le, hy_eff_pos, hsqrtn_pos]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hy_eff_le_y hsqrtn_pos.le)
  have hprob_sum_le : ∑ p ∈ S_triple, (FinProb.uniform (Ω := Fin n → Fin n)).prob (E_triple p) ≤
      (FinProb.uniform (Ω := Fin n → Fin n)).prob
        (fun f => ((cyclicVertices f).card : ℝ) ≤ y * Real.sqrt (n : ℝ) ∧ hasHeightLe f m) := by
    simp only [FinProb.prob, FinProb.uniform, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hcard_le
    rw [← Nat.cast_sum]
    refine Nat.cast_le.mpr (le_trans (le_of_eq ?_) (le_trans hcard_le (le_of_eq ?_)))
    · refine Finset.sum_congr rfl (fun p _ => congrArg Finset.card (by ext f; simp))
    · exact congrArg Finset.card (by ext f; simp)
  -- Expand the triple sum and apply Stages 3, 2, 1, Stirling
  set C_stirling : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ))
  set C_stage3 : ℝ := ((1 / (10 * (n : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))) *
      Real.exp (-(69 / 100 : ℝ) * ε / x ^ 2)
  set C_stage2 : ℝ := (99 / 100 : ℝ) * Real.exp (-(2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2)
  have htriple_ge : C_stirling * C_stage3 * C_stage2 *
      (∑ k₀ ∈ K0, ∑ w₁ ∈ Ek0 k₀, gwTrajProb 1 k₀ (List.ofFn w₁)) ≤
      ∑ p ∈ S_triple, (FinProb.uniform (Ω := Fin n → Fin n)).prob (E_triple p) := by
    rw [Finset.sum_sigma]
    simp only [Finset.sum_sigma]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k₀ hk₀ => ?_)
    have hk₀_pos : 1 ≤ k₀ := by
      have h1 : (1 : ℝ) ≤ (k₀ : ℝ) := by
        have := (Finset.mem_Icc.mp hk₀).1
        have hR : (a₀ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast this
        linarith only [hR, ha₀_ge, hyeff_sqrtn_ge]
      exact_mod_cast h1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun w₁ hw₁ => ?_)
    have hspec := hEgood_spec k₀ w₁ hw₁
    have hpt_w2 : ∀ w₂ ∈ Egood k₀ w₁,
        C_stirling * C_stage3 * (gwTrajProb 1 k₀ (List.ofFn w₁) * gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂)) ≤
          (FinProb.uniform (Ω := Fin n → Fin n)).prob (E_triple ⟨k₀, w₁, w₂⟩) := by
      intro w₂ hw₂
      rcases hspec.1 w₂ hw₂ with ⟨hks_pos, hsum_le, hst3⟩
      have hdecomp := randomMapping_layer_decomposition n s hs_ge_1
        (concatLayerSizes k₀ w₁ w₂)
        (by rw [concatLayerSizes_zero]; exact hk₀_pos)
        (by rw [concatLayerSizes_last hT_ge_1]; exact hks_pos)
        (by rw [concatLayerSizes_sum_castSucc hs₀_pos, concatLayerSizes_last hT_ge_1]; exact hsum_le)
        m hs_le_m
      dsimp only [E_triple]
      rw [hdecomp, concatLayerSizes_zero, concatLayerSizes_ofFn_succ, concatLayerSizes_sum_castSucc hs₀_pos,
        concatLayerSizes_last hT_ge_1, gwTrajProb_append, getLastD_ofFn_eq_lastVal]
      have hst_n := stirling_lower_sqrt n hn_ge_1
      have hgw1_nn : 0 ≤ gwTrajProb 1 k₀ (List.ofFn w₁) := gwTrajProb_nonneg zero_le_one _ _
      have hgw2_nn : 0 ≤ gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂) := gwTrajProb_nonneg zero_le_one _ _
      have hprod_le : C_stirling * (gwTrajProb 1 k₀ (List.ofFn w₁) * gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂)) *
          C_stage3 ≤
          ((n.factorial : ℝ) * Real.exp (n : ℝ) / ((n : ℝ) ^ n)) *
            (gwTrajProb 1 k₀ (List.ofFn w₁) * gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂)) *
            (((lastVal (lastVal k₀ w₁) w₂ : ℝ) / ((n - (sumPre k₀ w₁ + sumPre (lastVal k₀ w₁) w₂) : ℕ) : ℝ)) *
              poisProb ((n - (sumPre k₀ w₁ + sumPre (lastVal k₀ w₁) w₂) : ℕ) : ℝ)
                ((n - (sumPre k₀ w₁ + sumPre (lastVal k₀ w₁) w₂)) - lastVal (lastVal k₀ w₁) w₂) *
              forestHeightLeProb (lastVal (lastVal k₀ w₁) w₂)
                (n - (sumPre k₀ w₁ + sumPre (lastVal k₀ w₁) w₂)) h) := by
        have hm1 : C_stirling * (gwTrajProb 1 k₀ (List.ofFn w₁) * gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂)) ≤
            ((n.factorial : ℝ) * Real.exp (n : ℝ) / ((n : ℝ) ^ n)) *
              (gwTrajProb 1 k₀ (List.ofFn w₁) * gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂)) :=
          mul_le_mul_of_nonneg_right hst_n (mul_nonneg hgw1_nn hgw2_nn)
        exact mul_le_mul hm1 hst3 (by dsimp only [C_stage3]; positivity)
          (mul_nonneg (by positivity) (mul_nonneg hgw1_nn hgw2_nn))
      calc C_stirling * C_stage3 * (gwTrajProb 1 k₀ (List.ofFn w₁) * gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂))
          = C_stirling * (gwTrajProb 1 k₀ (List.ofFn w₁) * gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂)) *
              C_stage3 := by ring
        _ ≤ _ := hprod_le
        _ = _ := by ring
    have hsum_w2 := Finset.sum_le_sum hpt_w2
    have hfactor : ∑ w₂ ∈ Egood k₀ w₁,
        C_stirling * C_stage3 * (gwTrajProb 1 k₀ (List.ofFn w₁) * gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂)) =
        C_stirling * C_stage3 * gwTrajProb 1 k₀ (List.ofFn w₁) *
          ∑ w₂ ∈ Egood k₀ w₁, gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w₂ _ => by ring)
    rw [hfactor] at hsum_w2
    have hgw1_nn : 0 ≤ gwTrajProb 1 k₀ (List.ofFn w₁) := gwTrajProb_nonneg zero_le_one _ _
    have hst2_mul := mul_le_mul_of_nonneg_left hspec.2
      (show 0 ≤ C_stirling * C_stage3 * gwTrajProb 1 k₀ (List.ofFn w₁) by
        dsimp only [C_stirling, C_stage3]; positivity)
    calc C_stirling * C_stage3 * C_stage2 * gwTrajProb 1 k₀ (List.ofFn w₁)
        = C_stirling * C_stage3 * gwTrajProb 1 k₀ (List.ofFn w₁) * C_stage2 := by ring
      _ ≤ C_stirling * C_stage3 * gwTrajProb 1 k₀ (List.ofFn w₁) *
            ∑ w₂ ∈ Egood k₀ w₁, gwTrajProb 1 (lastVal k₀ w₁) (List.ofFn w₂) := hst2_mul
      _ ≤ ∑ w₂ ∈ Egood k₀ w₁, (FinProb.uniform (Ω := Fin n → Fin n)).prob (E_triple ⟨k₀, w₁, w₂⟩) := hsum_w2
  -- Apply Stage-1 (`lemma7_3a_k0_trees_lower`) on every `k₀ ∈ K0`
  have hstage1_sum : (44 / 100 : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ) *
      Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2)) * ((20 / 100 : ℝ) * y_eff ^ 2 * (n : ℝ)) ≤
      ∑ k₀ ∈ K0, ∑ w₁ ∈ Ek0 k₀, gwTrajProb 1 k₀ (List.ofFn w₁) := by
    have hexp1 : Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2) ≤ Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)) := by
      apply Real.exp_le_exp.mpr
      have hexp_a : Real.exp a = 1 / (x * Real.sqrt x) := by rw [ha_def]; exact exp_three_halves_log hx0
      have h1 : (325 / 100 : ℝ) * (Real.exp a - 1) ≤ (325 / 100 : ℝ) * (Real.sqrt x / x ^ 2) := by
        have hle : Real.exp a - 1 ≤ Real.sqrt x / x ^ 2 := by
          rw [hexp_a]
          have heq : 1 / (x * Real.sqrt x) = Real.sqrt x / x ^ 2 := by
            field_simp [hx0.ne', hsqrt_x_pos.ne']
            rw [Real.sq_sqrt hx0.le]
          linarith only [heq]
        linarith only [hle]
      have h2 : (325 / 100 : ℝ) * Real.sqrt x ≤ (1 / 1000 : ℝ) * ε := by
        have h3 : (ε / 200) ^ 3 ≤ ε / (200 : ℝ) ^ 3 := by
          rw [div_pow]
          have he3 : ε ^ 3 ≤ ε := by
            calc ε ^ 3 ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
              _ = ε := pow_one _
          exact div_le_div_of_nonneg_right he3 (by positivity)
        have h4 : Real.sqrt x ≤ ε / (200 : ℝ) ^ 3 := le_trans hsqrt_x_le h3
        nlinarith only [h4, hε0, show (325 / 100 : ℝ) / (200 : ℝ) ^ 3 ≤ 1 / 1000 by norm_num]
      have h3 : (325 / 100 : ℝ) * (Real.sqrt x / x ^ 2) ≤ (1 / 1000 : ℝ) * ε / x ^ 2 := by
        rw [show (325 / 100 : ℝ) * (Real.sqrt x / x ^ 2) = ((325 / 100 : ℝ) * Real.sqrt x) / x ^ 2 by ring]
        exact div_le_div_of_nonneg_right h2 (sq_nonneg x)
      have hneg : -(1 / 1000 : ℝ) * ε / x ^ 2 = -((1 / 1000 : ℝ) * ε / x ^ 2) := by ring
      linarith only [h1, h3, hneg]
    have hpt_k0 : ∀ k₀ ∈ K0,
        (44 / 100 : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2)) * (k₀ : ℝ) ≤
          ∑ w₁ ∈ Ek0 k₀, gwTrajProb 1 k₀ (List.ofFn w₁) := by
      intro k₀ hk₀
      have hk₀_pos : 1 ≤ k₀ := by
        have h1 : (1 : ℝ) ≤ (k₀ : ℝ) := by
          have hR : (a₀ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk₀).1
          linarith only [hR, ha₀_ge, hyeff_sqrtn_ge]
        exact_mod_cast h1
      have hk₀_le_s0 : (k₀ : ℝ) ≤ (5 / 100 : ℝ) * (s₀ : ℝ) := by
        have hR : (k₀ : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk₀).2
        linarith only [hR, hb₀_le, hβxsqrtn_ge, hs₀_ge, hyeff_sqrtn_ge]
      have h73a := lemma7_3a_k0_trees_lower ha_ge_1 hs₀_ge_1000 hs₀_a hk₀_pos hk₀_le_s0
      have hmul : (44 / 100 : ℝ) * (k₀ : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2)) ≤
          (44 / 100 : ℝ) * (k₀ : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1))) := by
        have : 0 ≤ (67 / 1000 : ℝ) * a / (s₀ : ℝ) := by positivity
        gcongr
      calc (44 / 100 : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2)) * (k₀ : ℝ)
          = (44 / 100 : ℝ) * (k₀ : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2)) := by ring
        _ ≤ _ := hmul
        _ ≤ ∑ w₁ ∈ Ek0 k₀, gwTrajProb 1 k₀ (List.ofFn w₁) := h73a
    have hsum := Finset.sum_le_sum hpt_k0
    rw [← Finset.mul_sum] at hsum
    exact le_trans (mul_le_mul_of_nonneg_left hsum_K0 (by positivity)) hsum
  -- Combine prefactors and exponents to finish `P_lb_b x y ε ≤ ...`
  have hfinal_chain : C_stirling * C_stage3 * C_stage2 *
      ((44 / 100 : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ) *
        Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2)) * ((20 / 100 : ℝ) * y_eff ^ 2 * (n : ℝ))) ≤
      (FinProb.uniform (Ω := Fin n → Fin n)).prob
        (fun f => ((cyclicVertices f).card : ℝ) ≤ y * Real.sqrt (n : ℝ) ∧ hasHeightLe f m) :=
    le_trans (le_trans (mul_le_mul_of_nonneg_left hstage1_sum (by dsimp only [C_stirling, C_stage3, C_stage2]; positivity))
      htriple_ge) hprob_sum_le
  refine le_trans ?_ hfinal_chain
  unfold P_lb_b
  rw [← hy_eff_def]
  -- Split into prefactor `≥ (y_eff / x)^2` and exponential `≥ exp(-(2π² + 0.85 ε) / x²)`
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hstirl_lb : (5 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ C_stirling := by
    dsimp only [C_stirling]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have h2pi : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hpi_gt]
    exact mul_le_mul_of_nonneg_right h2pi hsqrtn_pos.le
  have hsqrt_eps_lb : Real.sqrt ε / (4 * x) ≤ Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2)) := by
    rw [show (50 / 100 : ℝ) * ε / (8 * x ^ 2) = ε / (16 * x ^ 2) by ring,
      Real.sqrt_div hε0.le, show 16 * x ^ 2 = (4 * x) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hs₀_inv : 400 / (ε * x * Real.sqrt (n : ℝ)) ≤ 1 / (s₀ : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hs₀_le]
  have hpref : (y_eff / x) ^ 2 ≤
      C_stirling * ((1 / (10 * (n : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))) *
        (99 / 100 : ℝ) * ((44 / 100 : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ)) * ((20 / 100 : ℝ) * y_eff ^ 2 * (n : ℝ))) := by
    have h1 : (5 / 2 : ℝ) * Real.sqrt (n : ℝ) * ((1 / (10 * (n : ℝ))) * (Real.sqrt ε / (4 * x))) *
        (99 / 100 : ℝ) * ((44 / 100 : ℝ) * ((67 / 1000 : ℝ) * (15 * (400 / (ε * x * Real.sqrt (n : ℝ))))) *
          ((20 / 100 : ℝ) * y_eff ^ 2 * (n : ℝ))) ≤
        C_stirling * ((1 / (10 * (n : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))) *
          (99 / 100 : ℝ) * ((44 / 100 : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ)) * ((20 / 100 : ℝ) * y_eff ^ 2 * (n : ℝ))) := by
      have ha_div : 15 * (400 / (ε * x * Real.sqrt (n : ℝ))) ≤ a / (s₀ : ℝ) := by
        rw [show a / (s₀ : ℝ) = a * (1 / (s₀ : ℝ)) by ring]
        exact mul_le_mul ha_ge_15 hs₀_inv (by positivity) (by linarith only [ha_ge_15])
      rw [show (67 / 1000 : ℝ) * a / (s₀ : ℝ) = (67 / 1000 : ℝ) * (a / (s₀ : ℝ)) by ring]
      gcongr
    have h2 : (5 / 2 : ℝ) * Real.sqrt (n : ℝ) * ((1 / (10 * (n : ℝ))) * (Real.sqrt ε / (4 * x))) *
        (99 / 100 : ℝ) * ((44 / 100 : ℝ) * ((67 / 1000 : ℝ) * (15 * (400 / (ε * x * Real.sqrt (n : ℝ))))) *
          ((20 / 100 : ℝ) * y_eff ^ 2 * (n : ℝ))) =
        ((5 / 2 : ℝ) / 40 * (99 / 100 : ℝ) * (44 / 100 : ℝ) * (67 / 1000 : ℝ) * 15 * 400 * (20 / 100 : ℝ)) *
          (1 / Real.sqrt ε) * (y_eff / x) ^ 2 := by
      field_simp [hn_pos.ne', hsqrtn_pos.ne', hx0.ne', hε0.ne', (Real.sqrt_pos.mpr hε0).ne']
      rw [Real.sq_sqrt hε0.le]; ring
    have hsqrt_e_le1 : Real.sqrt ε ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hε1
    have hinv_e : (1 : ℝ) ≤ 1 / Real.sqrt ε := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0)]; linarith only [hsqrt_e_le1]
    have hconst : (1 : ℝ) ≤ (5 / 2 : ℝ) / 40 * (99 / 100 : ℝ) * (44 / 100 : ℝ) *
        (67 / 1000 : ℝ) * 15 * 400 * (20 / 100 : ℝ) := by norm_num
    have h3 : (y_eff / x) ^ 2 ≤
        ((5 / 2 : ℝ) / 40 * (99 / 100 : ℝ) * (44 / 100 : ℝ) * (67 / 1000 : ℝ) * 15 * 400 * (20 / 100 : ℝ)) *
          (1 / Real.sqrt ε) * (y_eff / x) ^ 2 := by
      have hprod : (1 : ℝ) ≤ ((5 / 2 : ℝ) / 40 * (99 / 100 : ℝ) * (44 / 100 : ℝ) *
          (67 / 1000 : ℝ) * 15 * 400 * (20 / 100 : ℝ)) * (1 / Real.sqrt ε) := by
        nlinarith only [hconst, hinv_e]
      nlinarith only [hprod, sq_nonneg (y_eff / x)]
    linarith only [h1, h2, h3]
  have hexp_total : Real.exp (-(2 * Real.pi ^ 2 + (85 / 100 : ℝ) * ε) / x ^ 2) ≤
      Real.exp (-(69 / 100 : ℝ) * ε / x ^ 2) *
        Real.exp (-(2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2) *
        Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsum : -(69 / 100 : ℝ) * ε / x ^ 2 + -(2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2 +
        -(1 / 1000 : ℝ) * ε / x ^ 2 = -(2 * Real.pi ^ 2 + (841 / 1000 : ℝ) * ε) / x ^ 2 := by ring
    rw [hsum]
    have hdiff : (841 / 1000 : ℝ) * ε ≤ (85 / 100 : ℝ) * ε := by linarith only [hε0]
    have hnum : -(2 * Real.pi ^ 2 + (85 / 100 : ℝ) * ε) ≤ -(2 * Real.pi ^ 2 + (841 / 1000 : ℝ) * ε) := by
      linarith only [hdiff]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg x)
  have hmul := mul_le_mul hpref hexp_total (Real.exp_pos _).le (by dsimp only [C_stirling]; positivity)
  have hrearr : C_stirling * ((1 / (10 * (n : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))) *
      (99 / 100 : ℝ) * ((44 / 100 : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ)) * ((20 / 100 : ℝ) * y_eff ^ 2 * (n : ℝ))) *
      (Real.exp (-(69 / 100 : ℝ) * ε / x ^ 2) *
        Real.exp (-(2 * Real.pi ^ 2 + (15 / 100 : ℝ) * ε) / x ^ 2) *
        Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2)) =
      C_stirling * C_stage3 * C_stage2 *
        ((44 / 100 : ℝ) * ((67 / 1000 : ℝ) * a / (s₀ : ℝ) *
          Real.exp (-(1 / 1000 : ℝ) * ε / x ^ 2)) * ((20 / 100 : ℝ) * y_eff ^ 2 * (n : ℝ))) := by
    dsimp only [C_stage3, C_stage2]; ring
  linarith only [hmul, hrearr]

/-- Positivity of `P_lb_b x y ε` for positive `x, y, ε`. -/
lemma P_lb_b_pos {x y ε : ℝ} (hx : 0 < x) (hy : 0 < y) (hε : 0 < ε) :
    0 < P_lb_b x y ε := by
  unfold P_lb_b
  have hy_eff : 0 < min y ((125 / 1000000 : ℝ) * ε * x) := lt_min hy (by positivity)
  positivity

/-! ## Helper Lemmas for Theorem C Small-Scale Parameters -/

private lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht.le).symm
  calc Real.log t = Real.log (Real.sqrt t ^ 2) := by rw [← hsq]
    _ = 2 * Real.log (Real.sqrt t) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt t - 1) := by linarith [Real.log_le_sub_one_of_pos hs]
    _ ≤ 2 * Real.sqrt t := by linarith

private lemma theoremC_g_upper {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (19 + K_len * Real.log (Real.exp 1 / t)) * t ≤ 400019 * Real.sqrt t := by
  have he_lt_4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
  have hlog_ey : Real.log (Real.exp 1 / t) ≤ 4 / Real.sqrt t := by
    have h1 : Real.log (Real.exp 1 / t) ≤ 2 * Real.sqrt (Real.exp 1 / t) :=
      log_le_two_sqrt (div_pos (Real.exp_pos 1) ht)
    have h2 : Real.sqrt (Real.exp 1 / t) = Real.sqrt (Real.exp 1) / Real.sqrt t :=
      Real.sqrt_div (Real.exp_pos 1).le t
    have h3 : Real.sqrt (Real.exp 1) ≤ 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [he_lt_4]⟩
    have h4 : Real.sqrt (Real.exp 1) / Real.sqrt t ≤ 2 / Real.sqrt t :=
      div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg t)
    have h5 : 2 * (2 / Real.sqrt t) = 4 / Real.sqrt t := by ring
    linarith only [h1, h2, h4, h5]
  have hsqrt_t_mul : (4 / Real.sqrt t) * t = 4 * Real.sqrt t := by
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hs]
    rw [Real.sq_sqrt ht.le]
  have ht_le_sqrt : t ≤ Real.sqrt t := by
    rw [Real.le_sqrt ht.le ht.le]; nlinarith only [ht, ht1]
  have hK : K_len = 100000 := rfl
  rw [hK]
  have hmul : (19 + 100000 * Real.log (Real.exp 1 / t)) * t ≤
      (19 + 100000 * (4 / Real.sqrt t)) * t := by gcongr
  calc (19 + 100000 * Real.log (Real.exp 1 / t)) * t
      ≤ (19 + 100000 * (4 / Real.sqrt t)) * t := hmul
    _ = 19 * t + 100000 * ((4 / Real.sqrt t) * t) := by ring
    _ = 19 * t + 400000 * Real.sqrt t := by rw [hsqrt_t_mul]; ring
    _ ≤ 400019 * Real.sqrt t := by linarith only [ht_le_sqrt]

private lemma theoremC_exp_step1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (2 * Real.pi ^ 2 + 85 / 100 * ε) / (1 - ε / 300) ^ 2 ≤ 2 * Real.pi ^ 2 + 99 / 100 * ε := by
  have h1m : 0 < 1 - ε / 300 := by linarith only [hε1]
  rw [div_le_iff₀ (pow_pos h1m 2)]
  have hpi_le : Real.pi < 3.15 := Real.pi_lt_d2
  have h2pi2_le : 2 * Real.pi ^ 2 < 20 := by nlinarith only [Real.pi_pos, hpi_le]
  have hsq : 1 - ε / 150 ≤ (1 - ε / 300) ^ 2 := by nlinarith only [hε0]
  have hpos : 0 ≤ 2 * Real.pi ^ 2 + 99 / 100 * ε := by nlinarith only [Real.pi_pos, hε0]
  have h1 : (2 * Real.pi ^ 2 + 99 / 100 * ε) * (1 - ε / 150) ≤
      (2 * Real.pi ^ 2 + 99 / 100 * ε) * (1 - ε / 300) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hpos
  have h2 : 2 * Real.pi ^ 2 + 85 / 100 * ε ≤ (2 * Real.pi ^ 2 + 99 / 100 * ε) * (1 - ε / 150) := by
    nlinarith only [h2pi2_le, hε0, hε1]
  linarith only [h1, h2]

private lemma theoremC_exp_step2 {ε c₁ x y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc1_pos : 0 < c₁) (hc1_le : c₁ ≤ (ε / 200) ^ 7)
    (hx_pos : 0 < x) (hx_le_c1 : x ≤ c₁)
    (hy_pos : 0 < y) (hy_le_one : y ≤ 1)
    (hgy : (19 + K_len * Real.log (Real.exp 1 / y)) * y = (ε / 300) * c₁) :
    let y_eff := min y ((125 / 1000000 : ℝ) * ε * x)
    c₁ ^ 2 * (Real.log 2 + 2 * Real.log (x / y_eff)) ≤ (1 / 100 : ℝ) * ε := by
  intro y_eff
  have hy_eff_pos : 0 < y_eff := lt_min hy_pos (by positivity)
  have hcap_le : (ε / 200) ^ 7 ≤ (1 / 200 : ℝ) ^ 7 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hε1]) 7
  have hsqrt_y_ge : (ε / 300) * c₁ / 400019 ≤ Real.sqrt y := by
    have hgu := theoremC_g_upper hy_pos hy_le_one
    linarith only [hgu, hgy]
  have hy_ge : ((ε / 300) * c₁ / 400019) ^ 2 ≤ y := by
    rw [← Real.sq_sqrt hy_pos.le]
    exact pow_le_pow_left₀ (by positivity) hsqrt_y_ge 2
  have hxy_le : x / y ≤ (150000000 : ℝ) ^ 2 / (ε ^ 2 * c₁) := by
    have h1 : x / y ≤ c₁ / ((ε / 300) * c₁ / 400019) ^ 2 :=
      div_le_div₀ hc1_pos.le hx_le_c1 (by positivity) hy_ge
    have h2 : c₁ / ((ε / 300) * c₁ / 400019) ^ 2 = (120005700 : ℝ) ^ 2 / (ε ^ 2 * c₁) := by
      field_simp [hε0.ne', hc1_pos.ne']; ring
    have h3 : (120005700 : ℝ) ^ 2 / (ε ^ 2 * c₁) ≤ (150000000 : ℝ) ^ 2 / (ε ^ 2 * c₁) := by
      gcongr; norm_num
    linarith only [h1, h2, h3]
  have hxeff_le : x / y_eff ≤ (150000000 : ℝ) ^ 2 / (ε ^ 2 * c₁) := by
    rcases le_total y ((125 / 1000000 : ℝ) * ε * x) with h | h
    · have : y_eff = y := min_eq_left h
      rw [this]; exact hxy_le
    · have : y_eff = (125 / 1000000 : ℝ) * ε * x := min_eq_right h
      rw [this]
      have hsimp : x / ((125 / 1000000 : ℝ) * ε * x) = 8000 / ε := by
        field_simp [hx_pos.ne', hε0.ne']; ring
      rw [hsimp, div_le_div_iff₀ hε0 (by positivity)]
      have hc1_le_1 : c₁ ≤ 1 := le_trans hc1_le (le_trans hcap_le (by norm_num))
      have hε2c1 : ε ^ 2 * c₁ ≤ ε := by nlinarith only [hε0, hε1, hc1_pos, hc1_le_1]
      nlinarith only [hε0, hε2c1]
  have hsqrt_xeff : Real.sqrt (x / y_eff) ≤ 150000000 / (ε * Real.sqrt c₁) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hc1_pos.le]
    exact hxeff_le
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_xeff : Real.log (x / y_eff) ≤ 2 * (150000000 / (ε * Real.sqrt c₁)) :=
    le_trans (log_le_two_sqrt (div_pos hx_pos hy_eff_pos)) (by linarith only [hsqrt_xeff])
  have hsqrt_c1_le : Real.sqrt c₁ ≤ (ε / 200) ^ 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h6 : (ε / 200) ^ 7 ≤ (ε / 200) ^ 6 := by
      have hle1 : ε / 200 ≤ 1 := by linarith only [hε1]
      have h7 : (ε / 200) ^ 7 = (ε / 200) ^ 6 * (ε / 200) := by ring
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ε / 200) 6]
    have hsq : ((ε / 200) ^ 3) ^ 2 = (ε / 200) ^ 6 := by ring
    linarith only [hc1_le, h6, hsq]
  have h1 : Real.log 2 + 2 * Real.log (x / y_eff) ≤ 1 + 600000000 / (ε * Real.sqrt c₁) := by
    have heq : 2 * (2 * (150000000 / (ε * Real.sqrt c₁))) = 600000000 / (ε * Real.sqrt c₁) := by ring
    linarith only [hlog2_le, hlog_xeff, heq]
  have hc1_sq_mul : c₁ ^ 2 * (600000000 / (ε * Real.sqrt c₁)) =
      600000000 * (c₁ * Real.sqrt c₁ / ε) := by
    have hs : Real.sqrt c₁ ≠ 0 := (Real.sqrt_pos.mpr hc1_pos).ne'
    field_simp [hε0.ne', hs]
    rw [Real.sq_sqrt hc1_pos.le]
  have h2 : c₁ ^ 2 * (Real.log 2 + 2 * Real.log (x / y_eff)) ≤
      c₁ ^ 2 + 600000000 * (c₁ * Real.sqrt c₁ / ε) := by
    calc c₁ ^ 2 * (Real.log 2 + 2 * Real.log (x / y_eff))
        ≤ c₁ ^ 2 * (1 + 600000000 / (ε * Real.sqrt c₁)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg c₁)
      _ = c₁ ^ 2 + c₁ ^ 2 * (600000000 / (ε * Real.sqrt c₁)) := by ring
      _ = c₁ ^ 2 + 600000000 * (c₁ * Real.sqrt c₁ / ε) := by rw [hc1_sq_mul]
  have hc1_sq_le : c₁ ^ 2 ≤ (1 / 200 : ℝ) * ε := by
    have hc1_le_small : c₁ ≤ (1 / 200 : ℝ) := le_trans hc1_le (le_trans hcap_le (by norm_num))
    have hc1_le_eps : c₁ ≤ ε := by
      have h7 : (ε / 200) ^ 7 ≤ ε / 200 := by
        calc (ε / 200) ^ 7 ≤ (ε / 200) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (by linarith only [hε1]) (by norm_num)
          _ = ε / 200 := pow_one _
      linarith only [hc1_le, h7, hε0]
    nlinarith only [hc1_pos, hc1_le_small, hc1_le_eps]
  have hprod_le : c₁ * Real.sqrt c₁ / ε ≤ ε / (200 : ℝ) ^ 10 := by
    have hmul : c₁ * Real.sqrt c₁ ≤ (ε / 200) ^ 10 := by
      have h10 : (ε / 200) ^ 7 * (ε / 200) ^ 3 = (ε / 200) ^ 10 := by ring
      rw [← h10]
      exact mul_le_mul hc1_le hsqrt_c1_le (Real.sqrt_nonneg _) (by positivity)
    have hpow : (ε / 200) ^ 10 = ε ^ 10 / (200 : ℝ) ^ 10 := div_pow ε 200 10
    have hdiv : ε ^ 10 / (200 : ℝ) ^ 10 / ε = ε ^ 9 / (200 : ℝ) ^ 10 := by
      field_simp [hε0.ne']
    have heps9 : ε ^ 9 ≤ ε := by
      calc ε ^ 9 ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
        _ = ε := pow_one _
    calc c₁ * Real.sqrt c₁ / ε
        ≤ (ε / 200) ^ 10 / ε := div_le_div_of_nonneg_right hmul hε0.le
      _ = ε ^ 9 / (200 : ℝ) ^ 10 := by rw [hpow, hdiv]
      _ ≤ ε / (200 : ℝ) ^ 10 := div_le_div_of_nonneg_right heps9 (by positivity)
  have hnum : (600000000 : ℝ) / (200 : ℝ) ^ 10 ≤ 1 / 200 := by norm_num
  have h3 : 600000000 * (c₁ * Real.sqrt c₁ / ε) ≤ (1 / 200 : ℝ) * ε := by
    calc 600000000 * (c₁ * Real.sqrt c₁ / ε)
        ≤ 600000000 * (ε / (200 : ℝ) ^ 10) := by gcongr
      _ = (600000000 / (200 : ℝ) ^ 10) * ε := by ring
      _ ≤ (1 / 200 : ℝ) * ε := by gcongr
  linarith only [h2, hc1_sq_le, h3]

/-- Existence of the Theorem C(2) scale pair `(x, y)` for any `ε ∈ (0, 1]` and
`c₁ ∈ (0, (ε / 200)^7]`: `x = (1 - ε / 300) c₁`, `0 < y < min x delta0Base`, and
`(19 + 100,000 ln(e / y)) y = (ε / 300) c₁`, together with the exponent comparison
`(1 / 2) P_lb^{(b)}(x, y, ε) ≥ exp(-(2π² + ε) / c₁²)`. -/
theorem exists_theoremC_small_params {ε c₁ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc1_pos : 0 < c₁) (hc1_le : c₁ ≤ (ε / 200) ^ 7) :
    ∃ x y : ℝ,
      x = (1 - ε / 300) * c₁ ∧
      0 < y ∧ y ≤ x ∧ y ≤ delta0Base ∧ x ≤ (ε / 200) ^ 7 ∧
      (19 + K_len * Real.log (Real.exp 1 / y)) * y = (ε / 300) * c₁ ∧
      Real.exp (-(2 * Real.pi ^ 2 + ε) / c₁ ^ 2) ≤ P_lb_b x y ε / 2 := by
  set x : ℝ := (1 - ε / 300) * c₁ with hx_def
  have h1m_pos : (299 / 300 : ℝ) ≤ 1 - ε / 300 := by linarith only [hε1]
  have h1m_lt : 1 - ε / 300 < 1 := by linarith only [hε0]
  have hx_pos : 0 < x := by rw [hx_def]; positivity
  have hx_lt_c1 : x < c₁ := by rw [hx_def]; nlinarith only [h1m_lt, hc1_pos]
  have hx_le_cap : x ≤ (ε / 200) ^ 7 := le_trans hx_lt_c1.le hc1_le
  have hcap_le_small : (ε / 200) ^ 7 ≤ (1 / 200 : ℝ) ^ 7 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hε1]) 7
  have hcap_lt_delta : (1 / 200 : ℝ) ^ 7 ≤ delta0Base := by norm_num [delta0Base]
  have hx_le_delta : x ≤ delta0Base := le_trans hx_le_cap (le_trans hcap_le_small hcap_lt_delta)
  have hx_le_one : x ≤ 1 := le_trans hx_le_delta (by norm_num [delta0Base])
  let g : ℝ → ℝ := fun t => (19 + K_len * Real.log (Real.exp 1 / t)) * t
  let y₀ : ℝ := min (x / 2) (((ε / 300) * c₁ / 400019) ^ 2)
  have hy0_pos : 0 < y₀ := lt_min (by positivity) (by positivity)
  have hy0_le_x : y₀ ≤ x := le_trans (min_le_left _ _) (by linarith only [hx_pos])
  have hy0_le_one : y₀ ≤ 1 := le_trans hy0_le_x hx_le_one
  have hg_y0 : g y₀ ≤ (ε / 300) * c₁ := by
    have h1 := theoremC_g_upper hy0_pos hy0_le_one
    have h2 : Real.sqrt y₀ ≤ (ε / 300) * c₁ / 400019 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, min_le_right _ _⟩
    dsimp only [g]
    linarith only [h1, h2]
  have hg_x : (ε / 300) * c₁ ≤ g x := by
    have hlog_ge_1 : 1 ≤ Real.log (Real.exp 1 / x) := by
      rw [Real.log_div (Real.exp_pos 1).ne' hx_pos.ne', Real.log_exp]
      have : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx_le_one
      linarith only [this]
    have hK : K_len = 100000 := rfl
    dsimp only [g]
    rw [hK]
    have h1 : (19 + 100000 * (1 : ℝ)) * x ≤ (19 + 100000 * Real.log (Real.exp 1 / x)) * x := by
      gcongr
    have h2 : (299 / 300 : ℝ) * c₁ ≤ x := by rw [hx_def]; nlinarith only [h1m_pos, hc1_pos]
    have h3 : (ε / 300) * c₁ ≤ 100019 * x := by nlinarith only [h2, hε1, hc1_pos]
    linarith only [h1, h3]
  have hg_cont : ContinuousOn g (Set.Icc y₀ x) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hy0_pos ht.1
    have hcont : ContinuousAt g t := by
      unfold g
      refine ContinuousAt.mul ?_ continuousAt_id
      refine continuousAt_const.add (continuousAt_const.mul ?_)
      exact (Real.continuousAt_log (div_pos (Real.exp_pos 1) ht_pos).ne').comp
        (continuousAt_const.div continuousAt_id ht_pos.ne')
    exact hcont.continuousWithinAt
  obtain ⟨y, hy_mem, hgy⟩ := intermediate_value_Icc hy0_le_x hg_cont ⟨hg_y0, hg_x⟩
  have hy_pos : 0 < y := lt_of_lt_of_le hy0_pos hy_mem.1
  have hy_le_x : y ≤ x := hy_mem.2
  have hy_le_delta : y ≤ delta0Base := le_trans hy_le_x hx_le_delta
  have hy_le_one : y ≤ 1 := le_trans hy_le_x hx_le_one
  refine ⟨x, y, hx_def, hy_pos, hy_le_x, hy_le_delta, hx_le_cap, hgy, ?_⟩
  unfold P_lb_b
  set y_eff := min y ((125 / 1000000 : ℝ) * ε * x)
  have hy_eff_pos : 0 < y_eff := lt_min hy_pos (by positivity)
  have hrhs_pos : 0 < (y_eff / x) ^ 2 * Real.exp (-(2 * Real.pi ^ 2 + 85 / 100 * ε) / x ^ 2) / 2 := by
    positivity
  rw [← Real.log_le_log_iff (Real.exp_pos _) hrhs_pos, Real.log_exp]
  rw [Real.log_div (by positivity) (by norm_num)]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  rw [Real.log_pow, Real.log_div hy_eff_pos.ne' hx_pos.ne']
  push_cast
  have hstep1 := theoremC_exp_step1 hε0 hε1
  have hstep2 := theoremC_exp_step2 hε0 hε1 hc1_pos hc1_le hx_pos hx_lt_c1.le hy_pos hy_le_one hgy
  have hx_sq : x ^ 2 = (1 - ε / 300) ^ 2 * c₁ ^ 2 := by rw [hx_def]; ring
  have hc1_sq_pos : 0 < c₁ ^ 2 := by positivity
  have hstep1' : (2 * Real.pi ^ 2 + 85 / 100 * ε) / x ^ 2 ≤ (2 * Real.pi ^ 2 + 99 / 100 * ε) / c₁ ^ 2 := by
    rw [hx_sq, ← div_div]
    exact div_le_div_of_nonneg_right hstep1 hc1_sq_pos.le
  have hstep2' : Real.log 2 + 2 * Real.log (x / y_eff) ≤ (1 / 100 * ε) / c₁ ^ 2 := by
    rw [le_div_iff₀ hc1_sq_pos, mul_comm]
    exact hstep2
  rw [Real.log_div hx_pos.ne' hy_eff_pos.ne'] at hstep2'
  have hsum : (2 * Real.pi ^ 2 + 99 / 100 * ε) / c₁ ^ 2 + (1 / 100 * ε) / c₁ ^ 2 =
      (2 * Real.pi ^ 2 + ε) / c₁ ^ 2 := by ring
  rw [neg_div, neg_div]
  linarith only [hstep1', hstep2', hsum]

end SzykulaAvgReset
