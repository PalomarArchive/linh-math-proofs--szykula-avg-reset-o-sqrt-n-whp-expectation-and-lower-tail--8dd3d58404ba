module

public import Phase2Prop64Defs
public import Phase2RN

@[expose] public section

/-!
# Phase2Step1Base: Proposition 6.4 Step 1 — Parameter Ledger, Trajectory Decomposition & Tape Bijection

Shared sorry-free infrastructure for Proposition 6.4 Step 1:
- Section 1: Parameter ledger and exponential inequalities for `n ≥ N₀ = 2^500`.
- Section 2: Deterministic trajectory lemmas, `patchDFA` invariance on `B ∪ U_old`,
  and the 2-case Red-only partition of `freshRemAt`.
- Section 3: Chronological reveal tape (`tapeState`) and exact uniform bijection (`tapeEquiv`).
- Section 4: Bad-tuple set definitions, `reveal_origin_decomp`, and tape counters `tapeND`/`tapeRraw`.
-/

namespace SzykulaAvgReset.Step1

open Finset BigOperators

/-! ## Section 1: Parameter Ledger & Elementary Exponential Inequalities -/

lemma log_two_gt_step1 : (693 / 1000 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith only [h]

lemma log_two_lt_step1 : Real.log 2 < (694 / 1000 : ℝ) := by
  have h := Real.log_two_lt_d9
  linarith only [h]

lemma log_le_tangent {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    Real.log y ≤ Real.log a + y / a - 1 := by
  have h1 : Real.log (y / a) ≤ y / a - 1 := Real.log_le_sub_one_of_pos (div_pos hy ha)
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt ha)] at h1
  linarith only [h1]

lemma L_max_ge_1000 {n : ℕ} (hn : N0 ≤ n) : (1000 : ℝ) ≤ (L_max n : ℝ) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hM : (1 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith only [hL])
  unfold L_max
  rw [hmax]
  have h1 : (1000 : ℝ) ≤ 175 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by
    nlinarith only [hL, hM]
  exact le_trans h1 (Nat.le_ceil _)

lemma L_max_le_poly {n : ℕ} (hn : N0 ≤ n) :
    (L_max n : ℝ) ≤ 176 * log2Real n * (Real.log (log2Real n) / Real.log 2) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hM : (1 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith only [hL])
  unfold L_max
  rw [hmax]
  have hc : (Nat.ceil (175 * log2Real n * (Real.log (log2Real n) / Real.log 2)) : ℝ) ≤
      175 * log2Real n * (Real.log (log2Real n) / Real.log 2) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hLM : 1 ≤ log2Real n * (Real.log (log2Real n) / Real.log 2) := by nlinarith only [hL, hM]
  linarith only [hc, hLM]

lemma K_pre_ge_one {n : ℕ} (hn : N0 ≤ n) : 1 ≤ K_pre n := by
  unfold K_pre
  apply Nat.ceil_pos.mpr
  have hlogn : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  positivity

lemma K_pre_le_cubic {n : ℕ} (hn : N0 ≤ n) :
    (K_pre n : ℝ) ≤ (3 / 2 : ℝ) * (L_max n : ℝ) ^ 3 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hLm : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hn
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_lt : Real.log 2 < 694 / 1000 := log_two_lt_step1
  have hlogn_eq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
    unfold log2Real; field_simp [ne_of_gt hlog2_pos]
  have hlog2_le_Lm : log2Real n ≤ (1 / 175 : ℝ) * (L_max n : ℝ) := by
    have hmax : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hL])
    have hM : (1 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos, one_mul]
      exact Real.log_le_log (by norm_num) (by linarith only [hL])
    have hc : 175 * log2Real n * (Real.log (log2Real n) / Real.log 2) ≤ (L_max n : ℝ) := by
      unfold L_max; rw [hmax]; exact Nat.le_ceil _
    nlinarith only [hL, hM, hc]
  have hinner : ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) ≤
      (745 / 1000 : ℝ) * (L_max n : ℝ) := by
    rw [hlogn_eq]
    have h1 : ((L_max n : ℝ) + 2) * Real.log 2 ≤ (696 / 1000 : ℝ) * (L_max n : ℝ) := by
      nlinarith only [hLm, hlog2_lt, hlog2_pos]
    have h2 : 11 * (log2Real n * Real.log 2) ≤ (45 / 1000 : ℝ) * (L_max n : ℝ) := by
      have h3 : log2Real n * Real.log 2 ≤ ((1 / 175 : ℝ) * (L_max n : ℝ)) * (694 / 1000 : ℝ) := by
        have hnn : 0 ≤ log2Real n := by linarith only [hL]
        nlinarith only [hlog2_le_Lm, hlog2_lt, hlog2_pos, hnn]
      nlinarith only [h3, hLm]
    linarith only [h1, h2]
  have hsq : ((L_max n : ℝ) + 1) ^ 2 ≤ (1003 / 1000 : ℝ) * (L_max n : ℝ) ^ 2 := by
    nlinarith only [hLm]
  have hprod : 2 * ((L_max n : ℝ) + 1) ^ 2 *
      (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) + 1 ≤
      (3 / 2 : ℝ) * (L_max n : ℝ) ^ 3 := by
    have hmain : 2 * ((L_max n : ℝ) + 1) ^ 2 *
        (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) ≤
        2 * ((1003 / 1000 : ℝ) * (L_max n : ℝ) ^ 2) * ((745 / 1000 : ℝ) * (L_max n : ℝ)) := by
      have h1 : 0 ≤ ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) := by
        rw [hlogn_eq]; positivity
      have h2 : 0 ≤ 2 * ((L_max n : ℝ) + 1) ^ 2 := by positivity
      calc 2 * ((L_max n : ℝ) + 1) ^ 2 *
              (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ))
          ≤ 2 * ((L_max n : ℝ) + 1) ^ 2 * ((745 / 1000 : ℝ) * (L_max n : ℝ)) :=
            mul_le_mul_of_nonneg_left hinner h2
        _ ≤ 2 * ((1003 / 1000 : ℝ) * (L_max n : ℝ) ^ 2) * ((745 / 1000 : ℝ) * (L_max n : ℝ)) := by
            gcongr
    have hcube : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (L_max n : ℝ) ^ 3 := by
      have h2 : (1000 : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLm]
      nlinarith only [hLm, h2]
    have hcube_pos : 0 ≤ (L_max n : ℝ) ^ 3 := by positivity
    linarith only [hmain, hcube, hcube_pos]
  unfold K_pre
  have hceil : (Nat.ceil (2 * ((L_max n : ℝ) + 1) ^ 2 *
        (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ))) : ℝ) ≤
      2 * ((L_max n : ℝ) + 1) ^ 2 *
        (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by rw [hlogn_eq]; positivity))
  linarith only [hceil, hprod]

lemma nine_log_L_max_le {n : ℕ} (hn : N0 ≤ n) :
    9 * Real.log (L_max n : ℝ) + 6 ≤ (3 / 8 : ℝ) * Real.log (n : ℝ) := by
  have hx : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hx_pos : 0 < log2Real n := by linarith only [hx]
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := log_two_gt_step1
  have hlog2_hi : Real.log 2 < (694 / 1000 : ℝ) := log_two_lt_step1
  have hlogn_eq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
    unfold log2Real; field_simp [ne_of_gt hlog2_pos]
  -- `Real.log 500 ≤ 9 * Real.log 2` since `500 ≤ 2^9`
  have hlog500 : Real.log (500 : ℝ) ≤ 9 * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num) (show (500 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) by norm_num)
    rw [Real.log_pow] at h1; simpa using h1
  have hlogx : Real.log (log2Real n) ≤ 9 * (694 / 1000 : ℝ) + log2Real n / 500 - 1 := by
    have ht := log_le_tangent (a := 500) (y := log2Real n) (by norm_num) hx_pos
    linarith only [ht, hlog500, hlog2_hi]
  set M : ℝ := Real.log (log2Real n) / Real.log 2
  have hM_pos : 0 < M := div_pos (Real.log_pos (by linarith only [hx])) hlog2_pos
  have hM_le : M ≤ (9 * (694 / 1000 : ℝ) + log2Real n / 500 - 1) / (693 / 1000 : ℝ) := by
    dsimp only [M]
    have h1 : Real.log (log2Real n) / Real.log 2 ≤ Real.log (log2Real n) / (693 / 1000 : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt (Real.log_pos (by linarith only [hx])))
        (by norm_num) (le_of_lt hlog2_lo)
    have h2 : Real.log (log2Real n) / (693 / 1000 : ℝ) ≤
        (9 * (694 / 1000 : ℝ) + log2Real n / 500 - 1) / (693 / 1000 : ℝ) :=
      div_le_div_of_nonneg_right hlogx (by norm_num)
    exact le_trans h1 h2
  -- `Real.log 9 ≤ (10 / 3) * Real.log 2` since `9^3 = 729 ≤ 2^10 = 1024`
  have hlog9 : Real.log (9 : ℝ) ≤ (10 / 3 : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num) (show (9 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (10 : ℕ) by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith only [h1]
  have hlogM : Real.log M ≤ (10 / 3 : ℝ) * (694 / 1000 : ℝ) + M / 9 - 1 := by
    have ht := log_le_tangent (a := 9) (y := M) (by norm_num) hM_pos
    linarith only [ht, hlog9, hlog2_hi]
  -- `Real.log 176 ≤ (15 / 2) * Real.log 2` since `176^2 = 30976 ≤ 2^15 = 32768`
  have hlog176 : Real.log (176 : ℝ) ≤ (15 / 2 : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by norm_num) (show (176 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (15 : ℕ) by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith only [h1]
  have hLm_pos : (0 : ℝ) < (L_max n : ℝ) := lt_of_lt_of_le (by norm_num) (L_max_ge_1000 hn)
  have hlogLm : Real.log (L_max n : ℝ) ≤
      (15 / 2 : ℝ) * (694 / 1000 : ℝ) + Real.log (log2Real n) + Real.log M := by
    have h1 := Real.log_le_log hLm_pos (L_max_le_poly hn)
    rw [Real.log_mul (by positivity) (ne_of_gt hM_pos),
      Real.log_mul (by norm_num) (ne_of_gt hx_pos)] at h1
    linarith only [h1, hlog176, hlog2_hi]
  have hrhs_ge : (3 / 8 : ℝ) * (693 / 1000 : ℝ) * log2Real n ≤ (3 / 8 : ℝ) * Real.log (n : ℝ) := by
    rw [hlogn_eq]
    nlinarith only [hlog2_lo, hx_pos]
  linarith only [hlogLm, hlogx, hlogM, hM_le, hx, hrhs_ge]

lemma two_hundred_L_max_pow_nine_le {n : ℕ} (hn : N0 ≤ n) :
    200 * (L_max n : ℝ) ^ 9 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h2 : 2 ≤ n := le_trans two_le_N0 hn; positivity
  have hLm_pos : (0 : ℝ) < (L_max n : ℝ) := lt_of_lt_of_le (by norm_num) (L_max_ge_1000 hn)
  have hexp6 : (200 : ℝ) ≤ Real.exp 6 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 7
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hlog200 : Real.log (200 : ℝ) ≤ 6 := by
    have h := Real.log_le_log (by norm_num) hexp6
    rwa [Real.log_exp] at h
  have h9 := nine_log_L_max_le hn
  have hlog_le : Real.log (200 * (L_max n : ℝ) ^ 9) ≤ Real.log ((n : ℝ) ^ ((3 : ℝ) / 8)) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_rpow hn_pos]
    push_cast
    linarith only [hlog200, h9]
  exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hn_pos _)).mp hlog_le

lemma J0Param_ge_one {n : ℕ} (hn : N0 ≤ n) : 1 ≤ J0Param n := by
  unfold J0Param log43Real
  apply Nat.ceil_pos.mpr
  have hlogn : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  positivity

lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound (x := x) hx (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  have h1 := (abs_le.mp hb).2
  nlinarith only [h1]

lemma sm_ge_log_n_step1 {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : Fin (M_epochs n)} :
    1000000 * Real.log (n : ℝ) ≤ sEpoch n δ₀ (m.1 + 1) := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hadm.1
  have hB : 4 * log2Real n ≤ (B_macro n : ℝ) := by unfold B_macro; exact Nat.le_ceil _
  have hLm : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hlog2_lt : Real.log 2 < 694 / 1000 := log_two_lt_step1
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hlogn_le : Real.log (n : ℝ) ≤ log2Real n := by
    have hlogn_eq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
      unfold log2Real; field_simp [ne_of_gt hlog2_pos]
    rw [hlogn_eq]
    nlinarith only [hL, hlog2_lt, hlog2_pos]
  have hsM : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
  have hsm : sEpoch n δ₀ (M_epochs n) ≤ sEpoch n δ₀ (m.1 + 1) :=
    sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
  have hcube : (1000 : ℝ) ≤ (L_max n : ℝ) ^ 3 := by
    have h2 : (1000 : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLm]
    nlinarith only [hLm, h2]
  have hB_pos : 0 ≤ (B_macro n : ℝ) := by linarith only [hL, hB]
  have h1 : 1000000 * log2Real n ≤ 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by
    have h2 : 1000000 * log2Real n ≤ 100000 * (4 * log2Real n) * 1000 := by linarith only [hL]
    have h3 : 100000 * (4 * log2Real n) * 1000 ≤ 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by
      gcongr
    exact le_trans h2 h3
  linarith only [hlogn_le, h1, hsM, hsm]

lemma eventEpre_any_len {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (v : Fin n) (u : List Bool) (hu : u.length ≤ macroBlockLen n δ₀ (m.1 + 1)) :
    open Classical in
    (Finset.univ.filter (fun x =>
      survivesInBU D.A₀ D.χ₀ D.U_old u x ∧ applyWord D.A₀ u x = v)).card ≤ K_pre n := by
  classical
  cases u with
  | nil =>
    have hsub : Finset.univ.filter (fun x =>
        survivesInBU D.A₀ D.χ₀ D.U_old [] x ∧ applyWord D.A₀ [] x = v) ⊆ {v} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_singleton.mpr hx.2.2
    exact le_trans (Finset.card_le_card hsub) (by simpa using K_pre_ge_one hadm.1)
  | cons c ws =>
    exact D.hEpre v (c :: ws) (by simp) hu

lemma exists_prefix_count_eq :
    ∀ (w : List Bool) (k : ℕ), k ≤ w.count true →
      ∃ r ≤ w.length, (w.take r).count true = k
  | [], k, hk => by
    have hk0 : k = 0 := by simpa using hk
    exact ⟨0, le_rfl, by simp [hk0]⟩
  | c :: ws, k, hk => by
    cases k with
    | zero => exact ⟨0, Nat.zero_le _, by simp⟩
    | succ k' =>
      cases c with
      | false =>
        have hk' : k' + 1 ≤ ws.count true := by simpa [List.count_cons] using hk
        obtain ⟨r, hr, hcnt⟩ := exists_prefix_count_eq ws (k' + 1) hk'
        exact ⟨r + 1, Nat.succ_le_succ hr, by simpa [List.take_succ_cons, List.count_cons] using hcnt⟩
      | true =>
        have hk' : k' ≤ ws.count true := by
          have : k' + 1 ≤ ws.count true + 1 := by simpa [List.count_cons] using hk
          omega
        obtain ⟨r, hr, hcnt⟩ := exists_prefix_count_eq ws k' hk'
        exact ⟨r + 1, Nat.succ_le_succ hr, by
          simp [List.take_succ_cons, hcnt]⟩

lemma isBlueSafe_take {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) :
    ∀ (w : List Bool) (r : ℕ) (x : Fin n),
      isBlueSafe A χ w x → isBlueSafe A χ (w.take r) x
  | [], _, _, _ => by simp [isBlueSafe]
  | _ :: _, 0, _, _ => by simp [isBlueSafe]
  | c :: ws, r + 1, x, h => by
    simp only [List.take_succ_cons, isBlueSafe] at h ⊢
    exact ⟨h.1, isBlueSafe_take A χ ws r (A c x) h.2⟩

lemma blueSafeStarts_high_card_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (W : List Bool) (hW_len : W.length ≤ L_max n) (hW_cnt : J0Param n ≤ W.count true) :
    ((blueSafeStarts D.A₀ D.χ₀ W).card : ℝ) ≤ (14 / 10 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
  have hJ1 : 1 ≤ J0Param n := J0Param_ge_one hadm.1
  obtain ⟨r, hr_le, hr_cnt⟩ := exists_prefix_count_eq W (J0Param n - 1) (by omega)
  set W' := W.take r
  have hW'_len : W'.length ≤ L_max n := by
    change (W.take r).length ≤ L_max n
    rw [List.length_take]
    exact le_trans (Nat.min_le_right _ _) hW_len
  have hW'_cnt : W'.count true < J0Param n := by omega
  have hsub : blueSafeStarts D.A₀ D.χ₀ W ⊆ blueSafeStarts D.A₀ D.χ₀ W' := by
    intro x hx
    simp only [blueSafeStarts, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact isBlueSafe_take D.A₀ D.χ₀ W r x hx
  have hcard_le : ((blueSafeStarts D.A₀ D.χ₀ W).card : ℝ) ≤ ((blueSafeStarts D.A₀ D.χ₀ W').card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hEDR := (D.hEDR W' hW'_len hW'_cnt).2.1
  rw [hr_cnt] at hEDR
  -- Bound `(3/4)^(J0 - 1) = (4/3) * (3/4)^J0 ≤ (4/3) * n^(-7/20)`
  have hpow_eq : thetaBlue ^ (J0Param n - 1) = (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ (J0Param n) := by
    unfold thetaBlue
    have hsplit : J0Param n = (J0Param n - 1) + 1 := by omega
    conv_rhs => rw [hsplit, pow_succ]
    ring
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hJ_ge : (7 / 20 : ℝ) * (Real.log (n : ℝ) / Real.log (4 / 3 : ℝ)) ≤ (J0Param n : ℝ) := by
    unfold J0Param log43Real; exact Nat.le_ceil _
  have hpow_le : (3 / 4 : ℝ) ^ (J0Param n) ≤ (n : ℝ) ^ (-(7 : ℝ) / 20) := by
    have h1 : (3 / 4 : ℝ) ^ (J0Param n) = Real.exp (-(J0Param n : ℝ) * Real.log (4 / 3 : ℝ)) := by
      have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
        rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), hlog34]
      ring_nf
    have h2 : (n : ℝ) ^ (-(7 : ℝ) / 20) = Real.exp (-(7 / 20 : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; ring_nf
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have hmul : (7 / 20 : ℝ) * Real.log (n : ℝ) ≤ (J0Param n : ℝ) * Real.log (4 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hJ_ge (le_of_lt hlog43_pos)
      rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlog43_pos)] at this
    linarith only [hmul]
  have hfinal : (104 / 100 : ℝ) * ((n : ℝ) * thetaBlue ^ (J0Param n - 1)) ≤
      (14 / 10 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
    rw [hpow_eq]
    have hnn : 0 ≤ (n : ℝ) := le_of_lt hn_pos
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(7 : ℝ) / 20) := le_of_lt (Real.rpow_pos_of_pos hn_pos _)
    calc (104 / 100 : ℝ) * ((n : ℝ) * ((4 / 3 : ℝ) * (3 / 4 : ℝ) ^ J0Param n))
        = (416 / 300 : ℝ) * (n : ℝ) * (3 / 4 : ℝ) ^ J0Param n := by ring
      _ ≤ (416 / 300 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by gcongr
      _ ≤ (14 / 10 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by nlinarith only [hnn, hrpow_nn]
  exact le_trans (le_trans hcard_le hEDR) hfinal

/-! ## Section 2: Deterministic Trajectory Structure & 2-Case Red-Only Partition -/

/-- Contiguous subword `w[a..b)`. -/
def subword (w : List Bool) (a b : ℕ) : List Bool :=
  (w.drop a).take (b - a)

lemma subword_length_le (w : List Bool) (a b : ℕ) :
    (subword w a b).length ≤ w.length := by
  unfold subword
  rw [List.length_take, List.length_drop]
  omega

lemma subword_length_eq (w : List Bool) {a b : ℕ} (hb : b ≤ w.length) :
    (subword w a b).length = b - a := by
  unfold subword
  rw [List.length_take, List.length_drop]
  omega

lemma take_eq_append_subword (w : List Bool) {a b : ℕ} (hab : a ≤ b) :
    w.take b = w.take a ++ subword w a b := by
  unfold subword
  have h1 : w = w.take a ++ w.drop a := (List.take_append_drop a w).symm
  conv_lhs => rw [h1]
  rw [List.take_append]
  have hlen : (w.take a).length ≤ b := le_trans (List.length_take_le a w) hab
  by_cases ha : a ≤ w.length
  · have ht : (w.take a).length = a := List.length_take_of_le ha
    rw [List.take_of_length_le hlen, ht]
  · have hwa : w.take a = w := List.take_of_length_le (by omega)
    have hda : w.drop a = [] := List.drop_of_length_le (by omega)
    rw [hwa, hda]
    simp [List.take_of_length_le (by omega : w.length ≤ b)]

lemma applyWord_take_succ {n : ℕ} (A : BinaryDFA n) (w : List Bool)
    {s : ℕ} {c : Bool} (hc : w[s]? = some c) (x : Fin n) :
    applyWord A (w.take (s + 1)) x = A c (applyWord A (w.take s) x) := by
  have hs : s < w.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hc
    cases hc
  have hget : w[s] = c := by
    rw [List.getElem?_eq_getElem hs] at hc
    exact Option.some.inj hc
  rw [List.take_succ_eq_append_getElem hs, hget, applyWord_append]
  rfl

lemma detRun_fst_eq_image {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (w : List Bool) :
    (detRun A χ S U w).1 = S.image (applyWord A w) := by
  induction w generalizing S U with
  | nil =>
    ext x
    simp [detRun, applyWord]
  | cons c ws ih =>
    simp only [detRun, ih]
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [applyWord_cons]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨A c x, ⟨x, hx, rfl⟩, by simp [applyWord_cons]⟩

lemma mem_detStateAt_iff {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) (z : Fin n) :
    z ∈ detStateAt A χ S₀ U₀ w τ ↔ ∃ x₀ ∈ S₀, applyWord A (w.take τ) x₀ = z := by
  unfold detStateAt
  rw [detRun_fst_eq_image, Finset.mem_image]

lemma detRevAt_succ {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} (hs : s < w.length) :
    detRevAt A χ S₀ U₀ w (s + 1) =
      if w[s] then
        detRevAt A χ S₀ U₀ w s ∪ (detStateAt A χ S₀ U₀ w s).filter (fun v => χ v = false)
      else detRevAt A χ S₀ U₀ w s := by
  unfold detRevAt detStateAt
  rw [List.take_succ_eq_append_getElem hs, detRun_append]
  simp [detRun]

lemma detStateAt_succ {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} (hs : s < w.length) :
    detStateAt A χ S₀ U₀ w (s + 1) = (detStateAt A χ S₀ U₀ w s).image (A w[s]) := by
  unfold detStateAt
  rw [List.take_succ_eq_append_getElem hs, detRun_append]
  simp [detRun]

lemma detRevAt_mono {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {a b : ℕ} (hab : a ≤ b) :
    detRevAt A χ S₀ U₀ w a ⊆ detRevAt A χ S₀ U₀ w b := by
  unfold detRevAt
  rw [take_eq_append_subword w hab, detRun_append]
  exact detRun_U_subset A χ _ _ _

lemma U₀_subset_detRevAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) :
    U₀ ⊆ detRevAt A χ S₀ U₀ w τ :=
  detRun_U_subset A χ S₀ U₀ (w.take τ)

lemma exists_red_step_of_mem_detRevAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {v : Fin n} (hv_notU0 : v ∉ U₀) :
    ∀ τ, v ∈ detRevAt A χ S₀ U₀ w τ →
      ∃ s < τ, w[s]? = some true ∧ v ∈ detStateAt A χ S₀ U₀ w s ∧ χ v = false
  | 0, hv_in => by
    simp [detRevAt, detRun] at hv_in
    exact absurd hv_in hv_notU0
  | τ + 1, hv_in => by
    by_cases hτ : τ < w.length
    · rw [detRevAt_succ A χ S₀ U₀ w hτ] at hv_in
      by_cases hwt : w[τ] = true
      · simp only [hwt] at hv_in
        rcases Finset.mem_union.mp hv_in with hprev | hnew
        · obtain ⟨s, hs, hws, hS, hχ⟩ := exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 τ hprev
          exact ⟨s, Nat.lt_succ_of_lt hs, hws, hS, hχ⟩
        · rw [Finset.mem_filter] at hnew
          exact ⟨τ, Nat.lt_succ_self τ, by rw [List.getElem?_eq_getElem hτ, hwt], hnew.1, hnew.2⟩
      · simp only [hwt] at hv_in
        obtain ⟨s, hs, hws, hS, hχ⟩ := exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 τ hv_in
        exact ⟨s, Nat.lt_succ_of_lt hs, hws, hS, hχ⟩
    · have htake : w.take (τ + 1) = w.take τ := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have hv_prev : v ∈ detRevAt A χ S₀ U₀ w τ := by
        unfold detRevAt at hv_in ⊢; rwa [htake] at hv_in
      obtain ⟨s, hs, hws, hS, hχ⟩ := exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 τ hv_prev
      exact ⟨s, Nat.lt_succ_of_lt hs, hws, hS, hχ⟩

lemma mem_detRevAt_sdiff_iff {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) (v : Fin n) :
    v ∈ detRevAt A χ S₀ U₀ w τ \ U₀ ↔
      ∃ s < τ, w[s]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w s := by
  constructor
  · intro hv
    have hv_in : v ∈ detRevAt A χ S₀ U₀ w τ := (Finset.mem_sdiff.mp hv).1
    have hv_notU0 : v ∉ U₀ := (Finset.mem_sdiff.mp hv).2
    have hex := exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 τ hv_in
    classical
    let s0 := Nat.find hex
    have hs0 := Nat.find_spec hex
    refine ⟨s0, hs0.1, hs0.2.1, ?_⟩
    unfold freshAt freshRedSet
    rw [Finset.mem_filter]
    refine ⟨hs0.2.2.1, hs0.2.2.2, ?_⟩
    intro hmemU
    obtain ⟨s', hs'_lt, hws', hS', hχ'⟩ :=
      exists_red_step_of_mem_detRevAt A χ S₀ U₀ w hv_notU0 s0 hmemU
    exact Nat.find_min hex hs'_lt ⟨lt_trans hs'_lt hs0.1, hws', hS', hχ'⟩
  · rintro ⟨s, hs, hws, hvF⟩
    unfold freshAt freshRedSet at hvF
    rw [Finset.mem_filter] at hvF
    have hs_len : s < w.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hws
      cases hws
    have hget : w[s] = true := by
      rw [List.getElem?_eq_getElem hs_len] at hws
      exact Option.some.inj hws
    have hv_notU0 : v ∉ U₀ := fun h => hvF.2.2 (U₀_subset_detRevAt A χ S₀ U₀ w s h)
    have hv_succ : v ∈ detRevAt A χ S₀ U₀ w (s + 1) := by
      rw [detRevAt_succ A χ S₀ U₀ w hs_len]
      simp only [hget, ↓reduceIte]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvF.1, hvF.2.1⟩)
    exact Finset.mem_sdiff.mpr ⟨detRevAt_mono A χ S₀ U₀ w (Nat.succ_le_of_lt hs) hv_succ, hv_notU0⟩

lemma freshAt_reveal_unique {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s₁ s₂ : ℕ} {v : Fin n}
    (h1 : w[s₁]? = some true) (hf1 : v ∈ freshAt A χ S₀ U₀ w s₁)
    (h2 : w[s₂]? = some true) (hf2 : v ∈ freshAt A χ S₀ U₀ w s₂) :
    s₁ = s₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem := (mem_detRevAt_sdiff_iff A χ S₀ U₀ w s₂ v).mpr ⟨s₁, hlt, h1, hf1⟩
    have hnot : v ∉ detRevAt A χ S₀ U₀ w s₂ := (Finset.mem_filter.mp hf2).2.2
    exact hnot (Finset.mem_sdiff.mp hmem).1
  · have hmem := (mem_detRevAt_sdiff_iff A χ S₀ U₀ w s₁ v).mpr ⟨s₂, hgt, h2, hf2⟩
    have hnot : v ∉ detRevAt A χ S₀ U₀ w s₁ := (Finset.mem_filter.mp hf1).2.2
    exact hnot (Finset.mem_sdiff.mp hmem).1

lemma detRevTime_eq_of_fresh {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} {v : Fin n}
    (hs : s < w.length) (hws : w[s]? = some true) (hf : v ∈ freshAt A χ S₀ U₀ w s) :
    detRevTime A χ S₀ U₀ w v = s := by
  classical
  unfold detRevTime
  have hex : ∃ t < w.length, w[t]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w t := ⟨s, hs, hws, hf⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex
  exact freshAt_reveal_unique A χ S₀ U₀ w hspec.2.1 hspec.2.2 hws hf

lemma detRevTime_spec_of_mem_sdiff {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {τ : ℕ} (hτ : τ ≤ w.length) {v : Fin n}
    (hv : v ∈ detRevAt A χ S₀ U₀ w τ \ U₀) :
    detRevTime A χ S₀ U₀ w v < τ ∧
    w[detRevTime A χ S₀ U₀ w v]? = some true ∧
    v ∈ freshAt A χ S₀ U₀ w (detRevTime A χ S₀ U₀ w v) := by
  obtain ⟨s, hs, hws, hfs⟩ := (mem_detRevAt_sdiff_iff A χ S₀ U₀ w τ v).mp hv
  have hs_len : s < w.length := lt_of_lt_of_le hs hτ
  have heq := detRevTime_eq_of_fresh A χ S₀ U₀ w hs_len hws hfs
  rw [heq]
  exact ⟨hs, hws, hfs⟩

lemma survivesInBlue_iff_isBlueSafe {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (w : List Bool) (x : Fin n) :
    survivesInBlue A χ w x ↔ isBlueSafe A χ w x := by
  unfold survivesInBlue
  induction w generalizing x with
  | nil => simp [survivesInBU, isBlueSafe]
  | cons c ws ih =>
    simp [survivesInBU, isBlueSafe, ih]

lemma isBlueSafe_imp_survivesInBU {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U₀ : Finset (Fin n)) (w : List Bool) (x : Fin n) :
    isBlueSafe A χ w x → survivesInBU A χ U₀ w x := by
  induction w generalizing x with
  | nil => intro _; trivial
  | cons c ws ih =>
    rintro ⟨h1, h2⟩
    exact ⟨fun hc => Or.inl (h1 hc), ih (A c x) h2⟩

lemma patchDFA_eq_on_U_old {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n) :
    ∀ u ∈ D.U_old, patchDFA D.A₀ D.R_fresh Y true u = D.A₀ true u := by
  intro u hu
  have hnot : u ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hu]
  simp [patchDFA, hnot]

lemma survivesInBU_patchDFA_congr {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n) (w : List Bool) (x : Fin n) :
    (survivesInBU (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.U_old w x ↔
      survivesInBU D.A₀ D.χ₀ D.U_old w x) ∧
    (survivesInBU D.A₀ D.χ₀ D.U_old w x →
      applyWord (patchDFA D.A₀ D.R_fresh Y) w x = applyWord D.A₀ w x) := by
  have h := survivesInBU_and_applyWord_congr_revealed (patchDFA_blueObs D Y)
    (patchDFA_eq_on_U_old D Y) w x
  exact ⟨h.1, fun hs => h.2 (h.1.mpr hs)⟩

lemma survivesInBU_subword_iff {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U₀ : Finset (Fin n)) (w : List Bool) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length)
    (x : Fin n) :
    survivesInBU A χ U₀ (subword w a b) x ↔
      ∀ r, a ≤ r → r < b → w[r]? = some true →
        χ (applyWord A (subword w a r) x) = true ∨ applyWord A (subword w a r) x ∈ U₀ := by
  -- Induct on `k = b - a`
  suffices ∀ (k : ℕ) (a : ℕ), a + k ≤ w.length → ∀ x : Fin n,
      survivesInBU A χ U₀ (subword w a (a + k)) x ↔
        ∀ r, a ≤ r → r < a + k → w[r]? = some true →
          χ (applyWord A (subword w a r) x) = true ∨ applyWord A (subword w a r) x ∈ U₀ by
    have h := this (b - a) a (by omega) x
    simpa [Nat.add_sub_cancel' hab] using h
  intro k
  induction k with
  | zero =>
    intro a _ x
    simp only [Nat.add_zero, subword, Nat.sub_self, List.take_zero, survivesInBU, true_iff]
    intro r har hr
    omega
  | succ k ih =>
    intro a hak x
    have ha_lt : a < w.length := by omega
    have hsub_cons : subword w a (a + (k + 1)) = w[a] :: subword w (a + 1) (a + 1 + k) := by
      unfold subword
      rw [show a + (k + 1) - a = k + 1 by omega, show a + 1 + k - (a + 1) = k by omega]
      rw [List.drop_eq_getElem_cons ha_lt, List.take_succ_cons]
    rw [hsub_cons, survivesInBU, ih (a + 1) (by omega) (A w[a] x)]
    constructor
    · rintro ⟨hhead, htail⟩ r har hr hwr
      by_cases hra : r = a
      · subst hra
        have hwa : w[r] = true := by
          rw [List.getElem?_eq_getElem ha_lt] at hwr
          exact Option.some.inj hwr
        simpa [subword, applyWord] using hhead hwa
      · have har' : a + 1 ≤ r := by omega
        have hsub_r : subword w a r = w[a] :: subword w (a + 1) r := by
          unfold subword
          rw [List.drop_eq_getElem_cons ha_lt]
          have h1 : r - a = (r - (a + 1)) + 1 := by omega
          rw [h1, List.take_succ_cons]
        rw [hsub_r, applyWord_cons]
        exact htail r har' (by omega) hwr
    · intro hall
      refine ⟨fun hwa => ?_, fun r har hr hwr => ?_⟩
      · have h0 := hall a le_rfl (by omega) (by rw [List.getElem?_eq_getElem ha_lt, hwa])
        simpa [subword, applyWord] using h0
      · have hsub_r : subword w a r = w[a] :: subword w (a + 1) r := by
          unfold subword
          rw [List.drop_eq_getElem_cons ha_lt]
          have h1 : r - a = (r - (a + 1)) + 1 := by omega
          rw [h1, List.take_succ_cons]
        have h0 := hall r (by omega) (by omega) hwr
        rwa [hsub_r, applyWord_cons] at h0

lemma applyWord_subword_eq {n : ℕ} (A : BinaryDFA n) (w : List Bool)
    {a b : ℕ} (hab : a ≤ b) (x₀ : Fin n) :
    applyWord A (subword w a b) (applyWord A (w.take a) x₀) = applyWord A (w.take b) x₀ := by
  rw [← applyWord_append, ← take_eq_append_subword w hab]

/-- 2-case Red-only deterministic partition of `freshRemAt`:
every state in `F_fresh^rem(t)` lies either in `A_fresh(t) ∩ R` or in `rareHopEndStates(t)`. -/
lemma freshRemAt_subset_freshBirthBlue_red_union_rareHopEndStates {n : ℕ}
    (A : BinaryDFA n) (χ : Fin n → Bool) (S₀ U₀ : Finset (Fin n)) (w : List Bool)
    {t : ℕ} (ht : t < w.length) :
    open Classical in
    freshRemAt A χ S₀ U₀ w t ⊆
      (freshBirthBlue A χ S₀ U₀ w t).filter (fun z => χ z = false) ∪
        rareHopEndStates A χ S₀ U₀ w t := by
  classical
  intro v hv
  unfold freshRemAt at hv
  rw [Finset.mem_sdiff, Finset.mem_union] at hv
  obtain ⟨hvF, hv_not⟩ := hv
  have hv_notFirst : v ∉ firstFreshAt A χ S₀ U₀ w t := fun h => hv_not (Or.inl h)
  have hv_notUold : v ∉ freshBirthUold A χ S₀ U₀ w t := fun h => hv_not (Or.inr h)
  have hvS : v ∈ detStateAt A χ S₀ U₀ w t := (Finset.mem_filter.mp hvF).1
  have hvχ : χ v = false := (Finset.mem_filter.mp hvF).2.1
  obtain ⟨x₀, hx₀, hxv⟩ := (mem_detStateAt_iff A χ S₀ U₀ w t v).mp hvS
  -- Since `v ∉ firstFreshAt ... t`, there is a prior fresh-Red `b`-step along `x₀`'s trajectory
  have hprior : ∃ s < t, w[s]? = some true ∧ applyWord A (w.take s) x₀ ∈ freshAt A χ S₀ U₀ w s := by
    by_contra hno
    push Not at hno
    apply hv_notFirst
    unfold firstFreshAt
    rw [Finset.mem_filter]
    exact ⟨hvF, x₀, hx₀, hxv, hno⟩
  let Sfresh : Finset ℕ := (Finset.range t).filter (fun s =>
    w[s]? = some true ∧ applyWord A (w.take s) x₀ ∈ freshAt A χ S₀ U₀ w s)
  have hSfresh_ne : Sfresh.Nonempty := by
    obtain ⟨s, hs, hws, hfs⟩ := hprior
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hws, hfs⟩⟩
  let s := Sfresh.max' hSfresh_ne
  have hs_mem := Finset.mem_filter.mp (Finset.max'_mem Sfresh hSfresh_ne)
  have hs_lt : s < t := Finset.mem_range.mp hs_mem.1
  have hws : w[s]? = some true := hs_mem.2.1
  set u := applyWord A (w.take s) x₀
  have huF : u ∈ freshAt A χ S₀ U₀ w s := hs_mem.2.2
  have hs_max : ∀ r, s < r → r < t → w[r]? = some true →
      applyWord A (w.take r) x₀ ∉ freshAt A χ S₀ U₀ w r := by
    intro r hsr hrt hwr hfr
    have hr_mem : r ∈ Sfresh := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrt, hwr, hfr⟩
    have hle : r ≤ s := Finset.le_max' Sfresh r hr_mem
    omega
  -- Check whether there is any `ΔU`-hit `r ∈ (s, t)` along `x₀`
  let Sdelta : Finset ℕ := (Finset.range t).filter (fun r =>
    s < r ∧ w[r]? = some true ∧ applyWord A (w.take r) x₀ ∈ detRevAt A χ S₀ U₀ w r \ U₀)
  by_cases hSd : Sdelta.Nonempty
  · -- Case 2: first `ΔU`-hit `r` gives a rare hop `(u, s) → (z_r, r)`, so `v ∈ rareHopEndStates ... t`
    apply Finset.mem_union_right
    let r := Sdelta.min' hSd
    have hr_mem := Finset.mem_filter.mp (Finset.min'_mem Sdelta hSd)
    have hr_lt : r < t := Finset.mem_range.mp hr_mem.1
    have hsr : s < r := hr_mem.2.1
    have hwr : w[r]? = some true := hr_mem.2.2.1
    set z_r := applyWord A (w.take r) x₀
    have hzr_del : z_r ∈ detRevAt A χ S₀ U₀ w r \ U₀ := hr_mem.2.2.2
    -- Prove `survivesInBU A χ U₀ (subword w (s + 1) r) (A true u)`
    have hsurv : survivesInBU A χ U₀ (subword w (s + 1) r) (A true u) := by
      rw [survivesInBU_subword_iff A χ U₀ w (by omega) (by omega)]
      intro r' hr'1 hr'2 hwr'
      have heq_r' : applyWord A (subword w (s + 1) r') (A true u) = applyWord A (w.take r') x₀ := by
        rw [← applyWord_take_succ A w hws x₀, applyWord_subword_eq A w hr'1 x₀]
      rw [heq_r']
      have hnotF := hs_max r' (by omega) (lt_trans hr'2 hr_lt) hwr'
      have hnotDel : applyWord A (w.take r') x₀ ∉ detRevAt A χ S₀ U₀ w r' \ U₀ := by
        intro hmemD
        have hr'_mem : r' ∈ Sdelta :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hr'2 hr_lt), by omega, hwr', hmemD⟩
        have hle := Finset.min'_le Sdelta r' hr'_mem
        omega
      have hS' : applyWord A (w.take r') x₀ ∈ detStateAt A χ S₀ U₀ w r' :=
        (mem_detStateAt_iff A χ S₀ U₀ w r' _).mpr ⟨x₀, hx₀, rfl⟩
      by_cases hχ' : χ (applyWord A (w.take r') x₀) = true
      · exact Or.inl hχ'
      · have hχf : χ (applyWord A (w.take r') x₀) = false := Bool.eq_false_iff.mpr hχ'
        have hU' : applyWord A (w.take r') x₀ ∈ detRevAt A χ S₀ U₀ w r' := by
          by_contra hnotU
          exact hnotF (Finset.mem_filter.mpr ⟨hS', hχf, hnotU⟩)
        by_contra hnotU0
        push Not at hnotU0
        exact hnotDel (Finset.mem_sdiff.mpr ⟨hU', hnotU0.2⟩)
    have hhop : isDeltaUHop A χ S₀ U₀ w s r u z_r := by
      refine ⟨hsr, lt_trans hr_lt ht, hws, hwr, (Finset.mem_filter.mp huF).1, ?_, hsurv, ?_, hzr_del⟩
      · exact (mem_detRevAt_sdiff_iff A χ S₀ U₀ w (s + 1) u).mpr ⟨s, Nat.lt_succ_self s, hws, huF⟩
      · change applyWord A (subword w (s + 1) r) (A true u) = z_r
        rw [← applyWord_take_succ A w hws x₀, applyWord_subword_eq A w (by omega) x₀]
    -- A hop leaving a fresh birth `s = detRevTime u` cannot be a 4b echo
    have hnotEcho : ¬ isEcho4b A χ S₀ U₀ w s r u z_r := by
      rintro ⟨s'_a, hs'_a_lt, _, _, hu_rev, _, _, hw_eq⟩
      have hta_lt : detRevTime A χ S₀ U₀ w z_r < r :=
        (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w (le_of_lt (lt_trans hr_lt ht)) hzr_del).1
      have hs_u : detRevTime A χ S₀ U₀ w u = s :=
        detRevTime_eq_of_fresh A χ S₀ U₀ w (lt_trans hs_lt ht) hws huF
      have hsu_le : detRevTime A χ S₀ U₀ w u < s'_a + 1 :=
        (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w (by omega) hu_rev).1
      have hlen1 : ((w.drop (s'_a + 1)).take (detRevTime A χ S₀ U₀ w z_r - (s'_a + 1))).length =
          detRevTime A χ S₀ U₀ w z_r - (s'_a + 1) :=
        subword_length_eq w (by omega)
      have hlen2 : ((w.drop (s + 1)).take (r - (s + 1))).length = r - (s + 1) :=
        subword_length_eq w (by omega)
      have hlen_eq : ((w.drop (s'_a + 1)).take (detRevTime A χ S₀ U₀ w z_r - (s'_a + 1))).length =
          ((w.drop (s + 1)).take (r - (s + 1))).length := congrArg List.length hw_eq
      omega
    unfold rareHopEndStates
    rw [Finset.mem_filter]
    refine ⟨hvS, s, r, u, z_r, hr_lt, ⟨hhop, hnotEcho⟩, ?_⟩
    change applyWord A (subword w r t) z_r = v
    rw [applyWord_subword_eq A w (le_of_lt hr_lt) x₀, hxv]
  · -- Case 1: no `ΔU`-hit in `(s, t)` -> `v ∈ freshBirthBlue ... t` and `χ v = false`
    apply Finset.mem_union_left
    rw [Finset.mem_filter]
    refine ⟨?_, hvχ⟩
    have hsurvBU : survivesInBU A χ U₀ (subword w (s + 1) t) (A true u) := by
      rw [survivesInBU_subword_iff A χ U₀ w (by omega) (le_of_lt ht)]
      intro r' hr'1 hr'2 hwr'
      have heq_r' : applyWord A (subword w (s + 1) r') (A true u) = applyWord A (w.take r') x₀ := by
        rw [← applyWord_take_succ A w hws x₀, applyWord_subword_eq A w hr'1 x₀]
      rw [heq_r']
      have hnotF := hs_max r' (by omega) hr'2 hwr'
      have hnotDel : applyWord A (w.take r') x₀ ∉ detRevAt A χ S₀ U₀ w r' \ U₀ := by
        intro hmemD
        exact hSd ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr'2, by omega, hwr', hmemD⟩⟩
      have hS' : applyWord A (w.take r') x₀ ∈ detStateAt A χ S₀ U₀ w r' :=
        (mem_detStateAt_iff A χ S₀ U₀ w r' _).mpr ⟨x₀, hx₀, rfl⟩
      by_cases hχ' : χ (applyWord A (w.take r') x₀) = true
      · exact Or.inl hχ'
      · have hχf : χ (applyWord A (w.take r') x₀) = false := Bool.eq_false_iff.mpr hχ'
        have hU' : applyWord A (w.take r') x₀ ∈ detRevAt A χ S₀ U₀ w r' := by
          by_contra hnotU
          exact hnotF (Finset.mem_filter.mpr ⟨hS', hχf, hnotU⟩)
        by_contra hnotU0
        push Not at hnotU0
        exact hnotDel (Finset.mem_sdiff.mpr ⟨hU', hnotU0.2⟩)
    have happly : applyWord A (subword w (s + 1) t) (A true u) = v := by
      rw [← applyWord_take_succ A w hws x₀, applyWord_subword_eq A w (by omega) x₀, hxv]
    have hsurvBlue : survivesInBlue A χ (subword w (s + 1) t) (A true u) := by
      by_contra hnotBlue
      apply hv_notUold
      unfold freshBirthUold
      rw [Finset.mem_filter]
      exact ⟨hvS, s, hs_lt, hws, u, huF, hsurvBU, hnotBlue, happly⟩
    unfold freshBirthBlue
    rw [Finset.mem_filter]
    exact ⟨hvS, s, hs_lt, hws, u, huF, hsurvBlue, happly⟩

lemma card_le_card_image_add_pairs {α β : Type*} [LinearOrder α] [DecidableEq β]
    (T : Finset α) (φ : α → β) :
    T.card ≤ (T.image φ).card +
      ((T ×ˢ T).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2)).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.image_insert]
    have hsub : (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2) ⊆
        ((insert a s) ×ˢ (insert a s)).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert] at hp ⊢
      exact ⟨⟨Or.inr hp.1.1, Or.inr hp.1.2⟩, hp.2⟩
    by_cases hmem : φ a ∈ s.image φ
    · rw [Finset.insert_eq_of_mem hmem]
      obtain ⟨b, hb, hφb⟩ := Finset.mem_image.mp hmem
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      have hnew : ∃ p ∈ ((insert a s) ×ˢ (insert a s)).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2),
          p ∉ (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2) := by
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine ⟨(a, b), ?_, ?_⟩
          · simp [hb, hlt, hφb]
          · simp [ha]
        · refine ⟨(b, a), ?_, ?_⟩
          · simp [hb, hgt, hφb]
          · simp [ha]
      obtain ⟨p, hp_in, hp_not⟩ := hnew
      have hssub : insert p ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2)) ⊆
          ((insert a s) ×ˢ (insert a s)).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2) :=
        Finset.insert_subset hp_in hsub
      have hcard_lt : ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2)).card + 1 ≤
          (((insert a s) ×ˢ (insert a s)).filter (fun p => p.1 < p.2 ∧ φ p.1 = φ p.2)).card := by
        simpa [Finset.card_insert_of_notMem hp_not] using Finset.card_le_card hssub
      omega
    · rw [Finset.card_insert_of_notMem hmem]
      have hle := Finset.card_le_card hsub
      omega

/-! ## Section 3: Chronological Reveal Tape & Exact Uniform Bijection -/

structure TapeState (n : ℕ) where
  t : ℕ
  S : Finset (Fin n)
  U : Finset (Fin n)
  revMap : Fin n → Option (Fin n)
  queue : List (Fin n)

def tapeStepB {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (revMap : Fin n → Option (Fin n)) (v : Fin n) : Fin n :=
  match revMap v with
  | some y => y
  | none => D.A₀ true v

noncomputable def advanceToNextReveal {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    ℕ → ℕ → Finset (Fin n) → Finset (Fin n) → (Fin n → Option (Fin n)) → TapeState n
  | 0, t, S, U, revMap => { t := t, S := S, U := U, revMap := revMap, queue := [] }
  | rem + 1, t, S, U, revMap =>
    if ht : t < macroBlockLen n δ₀ (m.1 + 1) then
      if w ⟨t, ht⟩ = false then
        advanceToNextReveal D w rem (t + 1) (S.image (D.A₀ false)) U revMap
      else
        let F := (freshRedSet D.χ₀ S U).sort (· ≤ ·)
        match F with
        | [] =>
          let U' := U ∪ S.filter (fun v => D.χ₀ v = false)
          advanceToNextReveal D w rem (t + 1) (S.image (tapeStepB D revMap)) U' revMap
        | v :: rest =>
          { t := t, S := S, U := U, revMap := revMap, queue := v :: rest }
    else
      { t := t, S := S, U := U, revMap := revMap, queue := [] }

noncomputable def tapeStep {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (st : TapeState n) (y_i : Fin n) : TapeState n :=
  match st.queue with
  | [] => st
  | [v] =>
    let revMap' := Function.update st.revMap v (some y_i)
    let S' := st.S.image (tapeStepB D revMap')
    let U' := st.U ∪ st.S.filter (fun u => D.χ₀ u = false)
    advanceToNextReveal D w (macroBlockLen n δ₀ (m.1 + 1) - (st.t + 1)) (st.t + 1) S' U' revMap'
  | v :: v2 :: rest =>
    { t := st.t
      S := st.S
      U := st.U
      revMap := Function.update st.revMap v (some y_i)
      queue := v2 :: rest }

noncomputable def tapeInit {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) : TapeState n :=
  advanceToNextReveal D w (macroBlockLen n δ₀ (m.1 + 1)) 0 D.S₀ D.U_old (fun _ => none)

noncomputable def tapeState {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) : ∀ (k : ℕ), k ≤ N → TapeState n
  | 0, _ => tapeInit D w
  | k + 1, hk => tapeStep D w (tapeState D w y k (Nat.le_of_succ_le hk)) (y ⟨k, hk⟩)

noncomputable def tapeStatePrefix {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    ∀ (k : ℕ), (Fin k → Fin n) → TapeState n
  | 0, _ => tapeInit D w
  | k + 1, pref =>
    tapeStep D w (tapeStatePrefix D w k (fun j => pref j.castSucc)) (pref (Fin.last k))

lemma tapeState_eq_prefix {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N),
      tapeState D w y k hk = tapeStatePrefix D w k (fun j => y ⟨j.1, lt_of_lt_of_le j.isLt hk⟩)
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [tapeState, tapeStatePrefix]
    rw [tapeState_eq_prefix D w y k (Nat.le_of_succ_le hk)]
    rfl

def tapeBasicInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (st : TapeState n) : Prop :=
  st.t ≤ macroBlockLen n δ₀ (m.1 + 1) ∧
  st.S.card ≤ D.S₀.card ∧
  D.U_old ⊆ st.U ∧
  (∀ v, st.revMap v ≠ none → v ∈ D.R_fresh) ∧
  (∀ v, st.revMap v ≠ none → v ∈ st.U ∨ (v ∈ st.S ∧ D.χ₀ v = false ∧ v ∉ st.queue)) ∧
  (∀ v ∈ st.queue, v ∈ freshRedSet D.χ₀ st.S st.U ∧ st.revMap v = none) ∧
  st.queue.Nodup ∧
  st.queue.length ≤ st.S.card ∧
  (st.queue = [] → st.t = macroBlockLen n δ₀ (m.1 + 1)) ∧
  (st.queue ≠ [] → ∃ ht : st.t < macroBlockLen n δ₀ (m.1 + 1), w ⟨st.t, ht⟩ = true)

lemma advanceToNextReveal_revMap {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    ∀ (rem t : ℕ) (S U : Finset (Fin n)) (revMap : Fin n → Option (Fin n)),
      (advanceToNextReveal D w rem t S U revMap).revMap = revMap
  | 0, _, _, _, _ => rfl
  | rem + 1, t, S, U, revMap => by
    unfold advanceToNextReveal
    split_ifs with ht hwf
    · exact advanceToNextReveal_revMap D w rem _ _ _ _
    · dsimp only
      cases hF : (freshRedSet D.χ₀ S U).sort (· ≤ ·) with
      | nil => exact advanceToNextReveal_revMap D w rem _ _ _ _
      | cons v rest => rfl
    · rfl

lemma advanceToNextReveal_t_ge {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    ∀ (rem t : ℕ) (S U : Finset (Fin n)) (revMap : Fin n → Option (Fin n)),
      t ≤ (advanceToNextReveal D w rem t S U revMap).t
  | 0, _, _, _, _ => le_rfl
  | rem + 1, t, S, U, revMap => by
    unfold advanceToNextReveal
    split_ifs with ht hwf
    · exact le_trans (Nat.le_succ t) (advanceToNextReveal_t_ge D w rem _ _ _ _)
    · dsimp only
      cases hF : (freshRedSet D.χ₀ S U).sort (· ≤ ·) with
      | nil => exact le_trans (Nat.le_succ t) (advanceToNextReveal_t_ge D w rem _ _ _ _)
      | cons v rest => exact le_rfl
    · exact le_rfl

lemma advanceToNextReveal_basicInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    ∀ (rem t : ℕ) (S U : Finset (Fin n)) (revMap : Fin n → Option (Fin n)),
      rem + t = macroBlockLen n δ₀ (m.1 + 1) →
      S.card ≤ D.S₀.card →
      D.U_old ⊆ U →
      (∀ v, revMap v ≠ none → v ∈ D.R_fresh) →
      (∀ v, revMap v ≠ none → v ∈ U) →
      tapeBasicInv D w (advanceToNextReveal D w rem t S U revMap)
  | 0, t, S, U, revMap, hsum, hS, hU, hR, hrevU => by
    have ht : t = macroBlockLen n δ₀ (m.1 + 1) := by omega
    dsimp only [advanceToNextReveal, tapeBasicInv]
    refine ⟨le_of_eq ht, hS, hU, hR, fun v hv => Or.inl (hrevU v hv),
      fun _ hv => absurd hv List.not_mem_nil, List.nodup_nil, by simp, fun _ => ht,
      fun h => absurd rfl h⟩
  | rem + 1, t, S, U, revMap, hsum, hS, hU, hR, hrevU => by
    have ht : t < macroBlockLen n δ₀ (m.1 + 1) := by omega
    unfold advanceToNextReveal
    simp only [ht, ↓reduceDIte]
    by_cases hwf : w ⟨t, ht⟩ = false
    · simp only [hwf, ↓reduceIte]
      exact advanceToNextReveal_basicInv D w rem (t + 1) (S.image (D.A₀ false)) U revMap
        (by omega) (le_trans Finset.card_image_le hS) hU hR hrevU
    · have hwt : w ⟨t, ht⟩ = true := Bool.eq_true_of_not_eq_false hwf
      simp only [hwt, Bool.true_eq_false, ↓reduceIte]
      cases hF : (freshRedSet D.χ₀ S U).sort (· ≤ ·) with
      | nil =>
        exact advanceToNextReveal_basicInv D w rem (t + 1) (S.image (tapeStepB D revMap))
          (U ∪ S.filter (fun v => D.χ₀ v = false)) revMap
          (by omega) (le_trans Finset.card_image_le hS)
          (Finset.Subset.trans hU Finset.subset_union_left)
          hR (fun v hv => Finset.mem_union_left _ (hrevU v hv))
      | cons v rest =>
        have hlen : (v :: rest).length = (freshRedSet D.χ₀ S U).card := by
          rw [← hF, Finset.length_sort]
        have hnodup : (v :: rest).Nodup := by
          rw [← hF]; exact Finset.sort_nodup _ _
        have hmem_sort : ∀ u ∈ v :: rest, u ∈ freshRedSet D.χ₀ S U := by
          intro u hu
          rw [← hF, Finset.mem_sort] at hu
          exact hu
        dsimp only [tapeBasicInv]
        refine ⟨le_of_lt ht, hS, hU, hR, fun u hu => Or.inl (hrevU u hu),
          fun u hu => ?_, hnodup, ?_, fun h => absurd h (List.cons_ne_nil _ _), fun _ => ⟨ht, hwt⟩⟩
        · have huF := hmem_sort u hu
          refine ⟨huF, ?_⟩
          by_contra hne
          have huU := hrevU u hne
          exact (Finset.mem_filter.mp huF).2.2 huU
        · rw [hlen]
          exact Finset.card_filter_le S _

lemma tapeStep_basicInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {st : TapeState n} (hinv : tapeBasicInv D w st) (y_i : Fin n) :
    tapeBasicInv D w (tapeStep D w st y_i) := by
  obtain ⟨ht_le, hS, hU, hR, hrevS, hq, hnodup, hqlen, hnil, hne⟩ := hinv
  cases hqu : st.queue with
  | nil =>
    simp only [tapeStep, hqu]
    exact ⟨ht_le, hS, hU, hR, hrevS, hq, hnodup, hqlen, hnil, hne⟩
  | cons v rest =>
    have hv_mem : v ∈ freshRedSet D.χ₀ st.S st.U ∧ st.revMap v = none :=
      hq v (by rw [hqu]; simp)
    have hv_in_R : v ∈ D.R_fresh := by
      have hf := Finset.mem_filter.mp hv_mem.1
      have hv_notU0 : v ∉ D.U_old := fun h => hf.2.2 (hU h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, hv_notU0⟩
    have hR' : ∀ u, Function.update st.revMap v (some y_i) u ≠ none → u ∈ D.R_fresh := by
      intro u hu
      by_cases huv : u = v
      · exact huv ▸ hv_in_R
      · rw [Function.update_of_ne huv] at hu
        exact hR u hu
    cases rest with
    | nil =>
      simp only [tapeStep, hqu]
      obtain ⟨ht_lt, _⟩ := hne (by rw [hqu]; simp)
      apply advanceToNextReveal_basicInv D w _ (st.t + 1) _ _ _ (by omega)
        (le_trans Finset.card_image_le hS)
        (Finset.Subset.trans hU Finset.subset_union_left)
        hR'
      intro u hu
      by_cases huv : u = v
      · subst huv
        have hf := Finset.mem_filter.mp hv_mem.1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)
      · rw [Function.update_of_ne huv] at hu
        rcases hrevS u hu with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2.1, h2.2.1⟩)
    | cons v2 rest2 =>
      simp only [tapeStep, hqu]
      rw [hqu] at hnodup hqlen
      have hv_not_tail : v ∉ v2 :: rest2 := (List.nodup_cons.mp hnodup).1
      have htail_nodup : (v2 :: rest2).Nodup := (List.nodup_cons.mp hnodup).2
      dsimp only [tapeBasicInv]
      refine ⟨ht_le, hS, hU, hR', ?_, ?_, htail_nodup, by simp at hqlen ⊢; omega,
        fun h => absurd h (List.cons_ne_nil _ _), fun _ => hne (by rw [hqu]; simp)⟩
      · intro u hu
        by_cases huv : u = v
        · subst huv
          have hf := Finset.mem_filter.mp hv_mem.1
          exact Or.inr ⟨hf.1, hf.2.1, hv_not_tail⟩
        · rw [Function.update_of_ne huv] at hu
          rcases hrevS u hu with h1 | h2
          · exact Or.inl h1
          · refine Or.inr ⟨h2.1, h2.2.1, fun hmem => h2.2.2 ?_⟩
            rw [hqu]; exact List.mem_cons_of_mem v hmem
      · intro u hu
        have huv : u ≠ v := fun h => hv_not_tail (h ▸ hu)
        have hu_old := hq u (by rw [hqu]; exact List.mem_cons_of_mem v hu)
        exact ⟨hu_old.1, by rw [Function.update_of_ne huv]; exact hu_old.2⟩

lemma tapeState_basicInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N), tapeBasicInv D w (tapeState D w y k hk)
  | 0, _ =>
    advanceToNextReveal_basicInv D w _ 0 D.S₀ D.U_old (fun _ => none)
      (by omega) le_rfl Finset.Subset.rfl (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
  | k + 1, hk =>
    tapeStep_basicInv D w (tapeState_basicInv D w y k (Nat.le_of_succ_le hk)) (y ⟨k, hk⟩)

lemma tapeStep_revMap_mono {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {st : TapeState n} (hinv : tapeBasicInv D w st) (y_i : Fin n) {u z : Fin n}
    (hu : st.revMap u = some z) :
    (tapeStep D w st y_i).revMap u = some z := by
  unfold tapeStep
  cases hqu : st.queue with
  | nil => exact hu
  | cons v rest =>
    have hv_none : st.revMap v = none := (hinv.2.2.2.2.2.1 v (by rw [hqu]; simp)).2
    have huv : u ≠ v := by intro h; subst h; rw [hv_none] at hu; cases hu
    cases rest with
    | nil =>
      rw [advanceToNextReveal_revMap]
      rw [Function.update_of_ne huv]
      exact hu
    | cons v2 rest2 =>
      dsimp only
      rw [Function.update_of_ne huv]
      exact hu

lemma tapeState_revMap_mono {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) {u z : Fin n}
    (hu : (tapeState D w y a (le_trans hab hb)).revMap u = some z) :
    (tapeState D w y b hb).revMap u = some z := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact hu
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; exact hu
    · have hab' : a ≤ b := by omega
      have hprev := ih hab' (Nat.le_of_succ_le hb) hu
      exact tapeStep_revMap_mono D w (tapeState_basicInv D w y b (Nat.le_of_succ_le hb)) _ hprev

noncomputable def tapePotential {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (st : TapeState n) : ℕ :=
  if st.queue = [] then 0
  else (macroBlockLen n δ₀ (m.1 + 1) - 1 - st.t) * D.S₀.card + st.queue.length

lemma tapePotential_step_lt {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {st : TapeState n} (hinv : tapeBasicInv D w st) (hne : st.queue ≠ []) (y_i : Fin n) :
    tapePotential D (tapeStep D w st y_i) + 1 ≤ tapePotential D st := by
  have hinv' := tapeStep_basicInv D w hinv y_i
  obtain ⟨ht_lt, _⟩ := hinv.2.2.2.2.2.2.2.2.2 hne
  unfold tapePotential
  simp only [hne, ↓reduceIte]
  cases hqu : st.queue with
  | nil => exact absurd hqu hne
  | cons v rest =>
    cases rest with
    | nil =>
      have hst_eq : tapeStep D w st y_i =
          advanceToNextReveal D w (macroBlockLen n δ₀ (m.1 + 1) - (st.t + 1)) (st.t + 1)
            (st.S.image (tapeStepB D (Function.update st.revMap v (some y_i))))
            (st.U ∪ st.S.filter (fun u => D.χ₀ u = false))
            (Function.update st.revMap v (some y_i)) := by
        simp [tapeStep, hqu]
      set st' := tapeStep D w st y_i
      by_cases hq' : st'.queue = []
      · simp only [hq', ↓reduceIte, List.length_singleton]; omega
      · simp only [hq', ↓reduceIte]
        have ht'_ge : st.t + 1 ≤ st'.t := by
          rw [show st' = _ from hst_eq]
          exact advanceToNextReveal_t_ge D w _ _ _ _ _
        have hlen' : st'.queue.length ≤ D.S₀.card :=
          le_trans hinv'.2.2.2.2.2.2.2.1 hinv'.2.1
        have hsub_le : macroBlockLen n δ₀ (m.1 + 1) - 1 - st'.t + 1 ≤
            macroBlockLen n δ₀ (m.1 + 1) - 1 - st.t := by
          obtain ⟨ht'_lt, _⟩ := hinv'.2.2.2.2.2.2.2.2.2 hq'
          omega
        have hmul : (macroBlockLen n δ₀ (m.1 + 1) - 1 - st'.t) * D.S₀.card + D.S₀.card ≤
            (macroBlockLen n δ₀ (m.1 + 1) - 1 - st.t) * D.S₀.card := by
          calc (macroBlockLen n δ₀ (m.1 + 1) - 1 - st'.t) * D.S₀.card + D.S₀.card
              = (macroBlockLen n δ₀ (m.1 + 1) - 1 - st'.t + 1) * D.S₀.card := by ring
            _ ≤ (macroBlockLen n δ₀ (m.1 + 1) - 1 - st.t) * D.S₀.card :=
              Nat.mul_le_mul_right _ hsub_le
        simp only [List.length_singleton]
        omega
    | cons v2 rest2 =>
      simp [tapeStep, hqu]

lemma tapeState_done_at_cap {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) :
    (tapeState D w y (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) le_rfl).queue = [] ∧
    (tapeState D w y (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) le_rfl).t =
      macroBlockLen n δ₀ (m.1 + 1) := by
  let Ncap := macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card
  have hpot : ∀ (k : ℕ) (hk : k ≤ Ncap),
      (tapeState D w y k hk).queue = [] ∨
      tapePotential D (tapeState D w y k hk) + k ≤ Ncap := by
    intro k
    induction k with
    | zero =>
      intro _
      by_cases hq : (tapeInit D w).queue = []
      · exact Or.inl hq
      · right
        have hinv0 := tapeState_basicInv D w y 0 (Nat.zero_le _)
        obtain ⟨ht0, _⟩ := hinv0.2.2.2.2.2.2.2.2.2 hq
        have hlen0 : (tapeInit D w).queue.length ≤ D.S₀.card :=
          le_trans hinv0.2.2.2.2.2.2.2.1 hinv0.2.1
        unfold tapePotential
        simp only [tapeState, hq, ↓reduceIte, Nat.add_zero]
        have hmul : (macroBlockLen n δ₀ (m.1 + 1) - 1 - (tapeInit D w).t) * D.S₀.card + D.S₀.card ≤
            Ncap := by
          calc (macroBlockLen n δ₀ (m.1 + 1) - 1 - (tapeInit D w).t) * D.S₀.card + D.S₀.card
              = (macroBlockLen n δ₀ (m.1 + 1) - 1 - (tapeInit D w).t + 1) * D.S₀.card := by ring
            _ ≤ macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card :=
              Nat.mul_le_mul_right _ (by omega)
        omega
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with hnil | hle
      · left
        simp [tapeState, tapeStep, hnil]
      · by_cases hq : (tapeState D w y (k + 1) hk).queue = []
        · exact Or.inl hq
        · right
          have hq_prev : (tapeState D w y k (Nat.le_of_succ_le hk)).queue ≠ [] := by
            intro hnil
            apply hq; simp [tapeState, tapeStep, hnil]
          have hstep := tapePotential_step_lt D w
            (tapeState_basicInv D w y k (Nat.le_of_succ_le hk)) hq_prev (y ⟨k, hk⟩)
          change tapePotential D (tapeState D w y (k + 1) hk) + 1 ≤
            tapePotential D (tapeState D w y k (Nat.le_of_succ_le hk)) at hstep
          omega
  have hdone : (tapeState D w y Ncap le_rfl).queue = [] := by
    rcases hpot Ncap le_rfl with hnil | hle
    · exact hnil
    · by_contra hne
      have hpos : 0 < tapePotential D (tapeState D w y Ncap le_rfl) := by
        unfold tapePotential
        simp only [hne, ↓reduceIte]
        have hlen : 0 < (tapeState D w y Ncap le_rfl).queue.length := List.length_pos_of_ne_nil hne
        omega
      omega
  exact ⟨hdone, (tapeState_basicInv D w y Ncap le_rfl).2.2.2.2.2.2.2.2.1 hdone⟩

/-- Active revealed vertex at tape index `i` (as an element of `D.R_fresh`), or `none` if done. -/
noncomputable def tapeActiveVert {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) (i : Fin N) : Option D.R_fresh :=
  match hq : (tapeState D w y i.1 (le_of_lt i.isLt)).queue with
  | [] => none
  | v :: _ =>
    have hvF := ((tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.2.2.2.1 v (by rw [hq]; simp)).1
    have hU := (tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.1
    have hf := Finset.mem_filter.mp hvF
    some ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩

lemma tapeActiveVert_eq_none {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) (i : Fin N)
    (hq : (tapeState D w y i.1 (le_of_lt i.isLt)).queue = []) :
    tapeActiveVert D w y i = none := by
  unfold tapeActiveVert
  split
  · rfl
  · rename_i v rest hq'
    rw [hq] at hq'; cases hq'

lemma tapeActiveVert_eq_some {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) (i : Fin N) {v : D.R_fresh} {rest : List (Fin n)}
    (hq : (tapeState D w y i.1 (le_of_lt i.isLt)).queue = v.1 :: rest) :
    tapeActiveVert D w y i = some v := by
  unfold tapeActiveVert
  split
  · rename_i hq'
    rw [hq] at hq'; cases hq'
  · rename_i v' rest' hq'
    rw [hq] at hq'
    have hv : v' = v.1 := (List.cons.inj hq').1.symm
    exact congrArg some (Subtype.ext hv)

lemma tapeActiveVert_inj {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (y : Fin N → Fin n) {i j : Fin N} {v : D.R_fresh}
    (hi : tapeActiveVert D w y i = some v) (hj : tapeActiveVert D w y j = some v) :
    i = j := by
  by_contra hne
  have hlt_contra : ∀ {a b : Fin N}, a < b →
      tapeActiveVert D w y a = some v → tapeActiveVert D w y b = some v → False := by
    intro a b hab ha hb
    unfold tapeActiveVert at ha hb
    split at ha
    · cases ha
    · rename_i v1 rest1 hq1
      have hv1 : v1 = v.1 := congrArg Subtype.val (Option.some.inj ha)
      subst hv1
      split at hb
      · cases hb
      · rename_i v2 rest2 hq2
        have hv2 : v2 = v.1 := congrArg Subtype.val (Option.some.inj hb)
        subst hv2
        -- After step `a`, `revMap v.1 = some (y a)`
        have hstep_some : (tapeState D w y (a.1 + 1) (Nat.succ_le_of_lt a.isLt)).revMap v.1 = some (y a) := by
          simp only [tapeState, tapeStep, hq1]
          cases rest1 with
          | nil => rw [advanceToNextReveal_revMap]; simp
          | cons _ _ => simp
        have hb_some := tapeState_revMap_mono D w y (Nat.succ_le_of_lt hab) (le_of_lt b.isLt) hstep_some
        have hb_none : (tapeState D w y b.1 (le_of_lt b.isLt)).revMap v.1 = none :=
          ((tapeState_basicInv D w y b.1 (le_of_lt b.isLt)).2.2.2.2.2.1 v.1 (by rw [hq2]; simp)).2
        rw [hb_none] at hb_some
        cases hb_some
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_contra hlt hi hj
  · exact hlt_contra hgt hj hi

/-- Generate the tape prefix and state of length `k` from `(Y_t, ξ)`. -/
noncomputable def tapeRunFromY {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : D.R_fresh → Fin n) (ξ : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N), { p : TapeState n × (Fin k → Fin n) // tapeBasicInv D w p.1 }
  | 0, _ =>
    ⟨(tapeInit D w, Fin.elim0),
      advanceToNextReveal_basicInv D w _ 0 D.S₀ D.U_old (fun _ => none)
        (by omega) le_rfl Finset.Subset.rfl (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)⟩
  | k + 1, hk =>
    let prev := tapeRunFromY D w Y_t ξ k (Nat.le_of_succ_le hk)
    let st := prev.1.1
    let pref := prev.1.2
    let yk : Fin n :=
      match hq : st.queue with
      | [] => ξ ⟨k, hk⟩
      | v :: _ =>
        have hvF := (prev.2.2.2.2.2.2.1 v (by rw [hq]; simp)).1
        have hU := prev.2.2.2.1
        have hf := Finset.mem_filter.mp hvF
        Y_t ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩
    ⟨(tapeStep D w st yk, Fin.snoc pref yk), tapeStep_basicInv D w prev.2 yk⟩

noncomputable def tapeOf {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : D.R_fresh → Fin n) (ξ : Fin N → Fin n) : Fin N → Fin n :=
  (tapeRunFromY D w Y_t ξ N le_rfl).1.2

lemma tapeRunFromY_prefix_agree {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : D.R_fresh → Fin n) (ξ : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N) (j : Fin k),
      (tapeRunFromY D w Y_t ξ k hk).1.2 j = tapeOf D w Y_t ξ ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := by
  have hstep : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (j : Fin a),
      (tapeRunFromY D w Y_t ξ a (le_trans hab hb)).1.2 j =
        (tapeRunFromY D w Y_t ξ b hb).1.2 ⟨j.1, lt_of_lt_of_le j.isLt hab⟩ := by
    intro a b hab hb j
    induction b with
    | zero => exact absurd j.isLt (by omega)
    | succ b ih =>
      by_cases hEq : a = b + 1
      · subst hEq; rfl
      · have hab' : a ≤ b := by omega
        have hprev := ih hab' (Nat.le_of_succ_le hb)
        rw [hprev]
        simp only [tapeRunFromY]
        have hcast : (⟨j.1, lt_of_lt_of_le j.isLt hab⟩ : Fin (b + 1)) =
            (⟨j.1, lt_of_lt_of_le j.isLt hab'⟩ : Fin b).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
  intro k hk j
  exact hstep k N hk le_rfl j

lemma tapeState_tapeOf_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : D.R_fresh → Fin n) (ξ : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N),
      tapeState D w (tapeOf D w Y_t ξ) k hk = (tapeRunFromY D w Y_t ξ k hk).1.1
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := tapeState_tapeOf_eq D w Y_t ξ k (Nat.le_of_succ_le hk)
    have hlast : tapeOf D w Y_t ξ ⟨k, hk⟩ = (tapeRunFromY D w Y_t ξ (k + 1) hk).1.2 (Fin.last k) := by
      exact (tapeRunFromY_prefix_agree D w Y_t ξ (k + 1) hk (Fin.last k)).symm
    simp only [tapeState, ih, hlast]
    simp only [tapeRunFromY, Fin.snoc_last]

lemma tapeOf_apply {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : D.R_fresh → Fin n) (ξ : Fin N → Fin n) (i : Fin N) :
    tapeOf D w Y_t ξ i =
      match tapeActiveVert D w (tapeOf D w Y_t ξ) i with
      | some v => Y_t v
      | none => ξ i := by
  have h1 : tapeOf D w Y_t ξ i =
      (tapeRunFromY D w Y_t ξ (i.1 + 1) (Nat.succ_le_of_lt i.isLt)).1.2 (Fin.last i.1) :=
    (tapeRunFromY_prefix_agree D w Y_t ξ (i.1 + 1) (Nat.succ_le_of_lt i.isLt) (Fin.last i.1)).symm
  rw [h1]
  simp only [tapeRunFromY, Fin.snoc_last]
  have hst := tapeState_tapeOf_eq D w Y_t ξ i.1 (le_of_lt i.isLt)
  split
  · rename_i hq
    have hq' : (tapeState D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).queue = [] := by
      rw [hst]; exact hq
    rw [tapeActiveVert_eq_none D w _ i hq']
  · rename_i v rest hq
    have hq' : (tapeState D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).queue = v :: rest := by
      rw [hst]; exact hq
    have hvF := ((tapeState_basicInv D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).2.2.2.2.2.1 v
      (by rw [hq']; simp)).1
    have hU := (tapeState_basicInv D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).2.2.1
    have hf := Finset.mem_filter.mp hvF
    let vR : D.R_fresh := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩
    rw [tapeActiveVert_eq_some D w _ i (v := vR) hq']

/-- Forward bijection `(Y_t, ξ) ↦ (y, Z)` packing the chronological reveal tape into `y`
and all unrevealed `Y_t` / unused `ξ` entries into `Z`. -/
noncomputable def tapeEquivFwd {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (N : ℕ) (p : (D.R_fresh → Fin n) × (Fin N → Fin n)) :
    (Fin N → Fin n) × (D.R_fresh → Fin n) :=
  open Classical in
  let y := tapeOf D w p.1 p.2
  (y, fun v =>
    if h : ∃ i : Fin N, tapeActiveVert D w y i = some v then p.2 (Classical.choose h) else p.1 v)

/-- Inverse bijection `(y, Z) ↦ (Y_t, ξ)`. -/
noncomputable def tapeEquivInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (N : ℕ) (q : (Fin N → Fin n) × (D.R_fresh → Fin n)) :
    (D.R_fresh → Fin n) × (Fin N → Fin n) :=
  open Classical in
  (fun v =>
    if h : ∃ i : Fin N, tapeActiveVert D w q.1 i = some v then q.1 (Classical.choose h) else q.2 v,
   fun i =>
    match tapeActiveVert D w q.1 i with
    | some v => q.2 v
    | none => q.1 i)

lemma tapeEquiv_left_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ)
    (p : (D.R_fresh → Fin n) × (Fin N → Fin n)) :
    tapeEquivInv D w N (tapeEquivFwd D w N p) = p := by
  classical
  rcases p with ⟨Y_t, ξ⟩
  unfold tapeEquivInv tapeEquivFwd
  dsimp only
  set y := tapeOf D w Y_t ξ
  apply Prod.ext
  · funext v
    by_cases h : ∃ i : Fin N, tapeActiveVert D w y i = some v
    · simp only [h, ↓reduceDIte]
      have hspec := Classical.choose_spec h
      have happ := tapeOf_apply D w Y_t ξ (Classical.choose h)
      change y (Classical.choose h) = _ at happ
      rw [hspec] at happ
      exact happ
    · simp only [h, ↓reduceDIte]
  · funext i
    dsimp only
    cases hact : tapeActiveVert D w y i with
    | none =>
      have happ := tapeOf_apply D w Y_t ξ i
      change y i = _ at happ
      rw [hact] at happ
      exact happ
    | some v =>
      have hex : ∃ j : Fin N, tapeActiveVert D w y j = some v := ⟨i, hact⟩
      simp only [hex, ↓reduceDIte]
      have huniq : Classical.choose hex = i :=
        tapeActiveVert_inj D w y (Classical.choose_spec hex) hact
      rw [huniq]

lemma tapeEquiv_right_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ)
    (q : (Fin N → Fin n) × (D.R_fresh → Fin n)) :
    tapeEquivFwd D w N (tapeEquivInv D w N q) = q := by
  classical
  rcases q with ⟨y, Z⟩
  set Y_t := (tapeEquivInv D w N (y, Z)).1
  set ξ := (tapeEquivInv D w N (y, Z)).2
  -- First prove `tapeOf D w Y_t ξ = y` by induction on prefix length `k`
  have hprefix : ∀ (k : ℕ) (hk : k ≤ N),
      (tapeRunFromY D w Y_t ξ k hk).1.1 = tapeState D w y k hk ∧
      ∀ j : Fin k, (tapeRunFromY D w Y_t ξ k hk).1.2 j = y ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨rfl, fun j => Fin.elim0 j⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihst, ihpref⟩ := ih (Nat.le_of_succ_le hk)
      -- Compute the `k`-th output of `tapeRunFromY`
      have hyk : (tapeRunFromY D w Y_t ξ (k + 1) hk).1.2 (Fin.last k) = y ⟨k, hk⟩ := by
        simp only [tapeRunFromY, Fin.snoc_last]
        split
        · rename_i hq
          have hq' : (tapeState D w y k (Nat.le_of_succ_le hk)).queue = [] := by
            rw [← ihst]; exact hq
          have hact : tapeActiveVert D w y ⟨k, hk⟩ = none :=
            tapeActiveVert_eq_none D w y ⟨k, hk⟩ hq'
          change ξ ⟨k, hk⟩ = y ⟨k, hk⟩
          dsimp only [ξ, tapeEquivInv]
          rw [hact]
        · rename_i v rest hq
          have hq' : (tapeState D w y k (Nat.le_of_succ_le hk)).queue = v :: rest := by
            rw [← ihst]; exact hq
          have hvF := ((tapeState_basicInv D w y k (Nat.le_of_succ_le hk)).2.2.2.2.2.1 v (by rw [hq']; simp)).1
          have hU := (tapeState_basicInv D w y k (Nat.le_of_succ_le hk)).2.2.1
          have hf := Finset.mem_filter.mp hvF
          let vR : D.R_fresh := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩
          have hact : tapeActiveVert D w y ⟨k, hk⟩ = some vR :=
            tapeActiveVert_eq_some D w y ⟨k, hk⟩ (v := vR) hq'
          change Y_t vR = y ⟨k, hk⟩
          have hex : ∃ i : Fin N, tapeActiveVert D w y i = some vR := ⟨⟨k, hk⟩, hact⟩
          simp only [Y_t, tapeEquivInv, hex, ↓reduceDIte]
          have huniq : Classical.choose hex = ⟨k, hk⟩ :=
            tapeActiveVert_inj D w y (Classical.choose_spec hex) hact
          rw [huniq]
      refine ⟨?_, ?_⟩
      · have hstep_eq : (tapeRunFromY D w Y_t ξ (k + 1) hk).1.1 =
            tapeStep D w (tapeRunFromY D w Y_t ξ k (Nat.le_of_succ_le hk)).1.1
              ((tapeRunFromY D w Y_t ξ (k + 1) hk).1.2 (Fin.last k)) := by
          simp [tapeRunFromY, Fin.snoc_last]
        rw [hstep_eq, ihst, hyk]
        rfl
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · exact hyk
        · intro j'
          have hsnoc : (tapeRunFromY D w Y_t ξ (k + 1) hk).1.2 j'.castSucc =
              (tapeRunFromY D w Y_t ξ k (Nat.le_of_succ_le hk)).1.2 j' := by
            simp [tapeRunFromY, Fin.snoc_castSucc]
          rw [hsnoc]
          exact ihpref j'
  have hy_eq : tapeOf D w Y_t ξ = y := by
    funext i
    exact (hprefix N le_rfl).2 i
  unfold tapeEquivFwd
  dsimp only
  change (tapeOf D w Y_t ξ,
    fun v => if h : ∃ i : Fin N, tapeActiveVert D w (tapeOf D w Y_t ξ) i = some v
      then ξ (Classical.choose h) else Y_t v) = (y, Z)
  apply Prod.ext
  · exact hy_eq
  · funext v
    dsimp only
    rw [hy_eq]
    by_cases h : ∃ i : Fin N, tapeActiveVert D w y i = some v
    · rw [dif_pos h]
      have hspec := Classical.choose_spec h
      change ξ (Classical.choose h) = Z v
      dsimp only [ξ, tapeEquivInv]
      rw [hspec]
    · rw [dif_neg h]
      change Y_t v = Z v
      dsimp only [Y_t, tapeEquivInv]
      rw [dif_neg h]

/-- Exact bijection preserving uniform product weights between `(Y_t, ξ)` and `(y, Z)`. -/
noncomputable def tapeEquiv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ) :
    ((D.R_fresh → Fin n) × (Fin N → Fin n)) ≃ ((Fin N → Fin n) × (D.R_fresh → Fin n)) where
  toFun := tapeEquivFwd D w N
  invFun := tapeEquivInv D w N
  left_inv := tapeEquiv_left_inv D w N
  right_inv := tapeEquiv_right_inv D w N

lemma pi_uniform_weight {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : α → Fin n) :
    (FinProb.pi (fun _ : α => FinProb.uniform (Ω := Fin n))).weight x =
      ((n : ℝ) ^ (Fintype.card α))⁻¹ := by
  simp [FinProb.pi, FinProb.uniform]

/-- Exact uniform tape law: for any `f : (Fin N → Fin n) → ℝ`,
`E_{Y_t, ξ}[f (tapeOf Y_t ξ)] = E_{y ~ Unif([n])^N}[f y]`. -/
lemma tapeOf_expect_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ)
    (f : (Fin N → Fin n) → ℝ) :
    ((FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))).prod
      (FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n)))).expect
      (fun p => f (tapeOf D w p.1 p.2)) =
    (FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))).expect f := by
  set PY := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
  set Pξ := FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))
  have h1 : (PY.prod Pξ).expect (fun p => f (tapeOf D w p.1 p.2)) =
      (Pξ.prod PY).expect (fun q => f q.1) := by
    unfold FinProb.expect FinProb.prod
    dsimp only
    have hcomp := Equiv.sum_comp (tapeEquiv D w N) (fun q =>
      Pξ.weight q.1 * PY.weight q.2 * f q.1)
    rw [← hcomp]
    apply Finset.sum_congr rfl
    intro p _
    have hwt : PY.weight p.1 * Pξ.weight p.2 =
        Pξ.weight (tapeEquiv D w N p).1 * PY.weight (tapeEquiv D w N p).2 := by
      simp only [PY, Pξ, pi_uniform_weight]; ring
    rw [hwt]
    rfl
  rw [h1]
  have h2 := FinProb.expect_prod_eq_mul Pξ PY f (fun _ => 1)
  simpa [FinProb.expect_const] using h2

lemma tapeOf_prob_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) (N : ℕ)
    (E : (Fin N → Fin n) → Prop) :
    ((FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))).prod
      (FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n)))).prob
      (fun p => E (tapeOf D w p.1 p.2)) =
    (FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))).prob E := by
  classical
  rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
  exact tapeOf_expect_eq D w N (fun y => if E y then 1 else 0)

/-! ### Linking `tapeState (tapeOf Y_t ξ)` to `detRun (patchDFA D.A₀ D.R_fresh Y_t)` -/

def tapeMatchInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : D.R_fresh → Fin n) (st : TapeState n) : Prop :=
  let A_t := patchDFA D.A₀ D.R_fresh Y_t
  let wL := List.ofFn w
  st.t ≤ macroBlockLen n δ₀ (m.1 + 1) ∧
  st.S = detStateAt A_t D.χ₀ D.S₀ D.U_old wL st.t ∧
  st.U = detRevAt A_t D.χ₀ D.S₀ D.U_old wL st.t ∧
  (∀ v z, st.revMap v = some z → v ∈ D.R_fresh ∧ z = A_t true v) ∧
  (∀ v ∈ st.U \ D.U_old, st.revMap v = some (A_t true v)) ∧
  (∀ v ∈ freshAt A_t D.χ₀ D.S₀ D.U_old wL st.t,
    v ∉ st.queue → st.queue ≠ [] → st.revMap v = some (A_t true v))

lemma tapeStepB_eq_patchDFA {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y_t : D.R_fresh → Fin n)
    (revMap : Fin n → Option (Fin n)) (S U : Finset (Fin n))
    (hrev_val : ∀ v z, revMap v = some z → v ∈ D.R_fresh ∧ z = patchDFA D.A₀ D.R_fresh Y_t true v)
    (hrev_U : ∀ v ∈ U \ D.U_old, revMap v = some (patchDFA D.A₀ D.R_fresh Y_t true v))
    (hrev_F : ∀ v ∈ freshRedSet D.χ₀ S U, revMap v = some (patchDFA D.A₀ D.R_fresh Y_t true v)) :
    ∀ x ∈ S, tapeStepB D revMap x = patchDFA D.A₀ D.R_fresh Y_t true x := by
  intro x hx
  unfold tapeStepB
  cases hrm : revMap x with
  | some z => exact (hrev_val x z hrm).2
  | none =>
    by_cases hR : x ∈ D.R_fresh
    · have hRf := Finset.mem_filter.mp hR
      by_cases hxU : x ∈ U
      · have := hrev_U x (Finset.mem_sdiff.mpr ⟨hxU, hRf.2.2⟩)
        rw [hrm] at this; cases this
      · have := hrev_F x (Finset.mem_filter.mpr ⟨hx, hRf.2.1, hxU⟩)
        rw [hrm] at this; cases this
    · simp [patchDFA, hR]

lemma advanceToNextReveal_matchInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : D.R_fresh → Fin n) :
    ∀ (rem t : ℕ) (S U : Finset (Fin n)) (revMap : Fin n → Option (Fin n)),
      rem + t = macroBlockLen n δ₀ (m.1 + 1) →
      S = detStateAt (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t →
      U = detRevAt (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t →
      (∀ v z, revMap v = some z → v ∈ D.R_fresh ∧ z = patchDFA D.A₀ D.R_fresh Y_t true v) →
      (∀ v ∈ U \ D.U_old, revMap v = some (patchDFA D.A₀ D.R_fresh Y_t true v)) →
      tapeMatchInv D w Y_t (advanceToNextReveal D w rem t S U revMap)
  | 0, t, S, U, revMap, hsum, hS, hU, hval, hrevU => by
    dsimp only [advanceToNextReveal, tapeMatchInv]
    refine ⟨by omega, hS, hU, hval, hrevU, fun _ _ _ hne => absurd rfl hne⟩
  | rem + 1, t, S, U, revMap, hsum, hS, hU, hval, hrevU => by
    have ht : t < macroBlockLen n δ₀ (m.1 + 1) := by omega
    have htL : t < (List.ofFn w).length := by simpa [List.length_ofFn] using ht
    let A_t := patchDFA D.A₀ D.R_fresh Y_t
    let wL := List.ofFn w
    unfold advanceToNextReveal
    simp only [ht, ↓reduceDIte]
    by_cases hwf : w ⟨t, ht⟩ = false
    · simp only [hwf, ↓reduceIte]
      have hwget : wL[t] = false := by simp [wL, hwf]
      have hS' : S.image (D.A₀ false) = detStateAt A_t D.χ₀ D.S₀ D.U_old wL (t + 1) := by
        rw [detStateAt_succ A_t D.χ₀ D.S₀ D.U_old wL htL, hwget, ← hS]
        rfl
      have hU' : U = detRevAt A_t D.χ₀ D.S₀ D.U_old wL (t + 1) := by
        rw [detRevAt_succ A_t D.χ₀ D.S₀ D.U_old wL htL, hwget, ← hU]
        simp
      exact advanceToNextReveal_matchInv D w Y_t rem (t + 1) _ _ revMap (by omega) hS' hU' hval hrevU
    · have hwt : w ⟨t, ht⟩ = true := Bool.eq_true_of_not_eq_false hwf
      simp only [hwt, Bool.true_eq_false, ↓reduceIte]
      have hwget : wL[t] = true := by simp [wL, hwt]
      cases hF : (freshRedSet D.χ₀ S U).sort (· ≤ ·) with
      | nil =>
        have hFempty : freshRedSet D.χ₀ S U = ∅ := by
          apply Finset.card_eq_zero.mp
          rw [← Finset.length_sort (· ≤ ·), hF]; rfl
        have hstepB : ∀ x ∈ S, tapeStepB D revMap x = A_t true x :=
          tapeStepB_eq_patchDFA D Y_t revMap S U hval hrevU (by rw [hFempty]; simp)
        have hS' : S.image (tapeStepB D revMap) = detStateAt A_t D.χ₀ D.S₀ D.U_old wL (t + 1) := by
          rw [detStateAt_succ A_t D.χ₀ D.S₀ D.U_old wL htL, hwget, ← hS]
          exact Finset.image_congr hstepB
        have hU_eq : U ∪ S.filter (fun v => D.χ₀ v = false) = U := by
          apply Finset.union_eq_left.mpr
          intro v hv
          rw [Finset.mem_filter] at hv
          by_contra hvU
          have : v ∈ freshRedSet D.χ₀ S U := Finset.mem_filter.mpr ⟨hv.1, hv.2, hvU⟩
          rw [hFempty] at this; exact Finset.notMem_empty v this
        have hU' : U ∪ S.filter (fun v => D.χ₀ v = false) = detRevAt A_t D.χ₀ D.S₀ D.U_old wL (t + 1) := by
          rw [detRevAt_succ A_t D.χ₀ D.S₀ D.U_old wL htL, hwget, ← hS, ← hU]
          simp
        exact advanceToNextReveal_matchInv D w Y_t rem (t + 1) _ _ revMap (by omega) hS' hU' hval
          (by rw [hU_eq]; exact hrevU)
      | cons v rest =>
        dsimp only [tapeMatchInv]
        refine ⟨le_of_lt ht, hS, hU, hval, hrevU, fun u hu hnot _ => ?_⟩
        exfalso
        apply hnot
        rw [← hF, Finset.mem_sort]
        simpa [freshAt, hS, hU] using hu

lemma tapeState_tapeOf_matchInv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : D.R_fresh → Fin n) (ξ : Fin N → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ N),
      tapeMatchInv D w Y_t (tapeState D w (tapeOf D w Y_t ξ) k hk)
  | 0, _ =>
    advanceToNextReveal_matchInv D w Y_t _ 0 D.S₀ D.U_old (fun _ => none) (by omega)
      (by simp [detStateAt, detRun]) (by simp [detRevAt, detRun])
      (fun _ _ h => by cases h) (fun v hv => by simp at hv)
  | k + 1, hk => by
    set y := tapeOf D w Y_t ξ
    set A_t := patchDFA D.A₀ D.R_fresh Y_t
    set wL := List.ofFn w
    have hprev := tapeState_tapeOf_matchInv D w Y_t ξ k (Nat.le_of_succ_le hk)
    have hbinv := tapeState_basicInv D w y k (Nat.le_of_succ_le hk)
    obtain ⟨ht_le, hS, hU, hval, hrevU, hrevF⟩ := hprev
    let st := tapeState D w y k (Nat.le_of_succ_le hk)
    change tapeMatchInv D w Y_t (tapeStep D w st (y ⟨k, hk⟩))
    cases hqu : st.queue with
    | nil =>
      simp only [tapeStep, hqu]
      exact ⟨ht_le, hS, hU, hval, hrevU, fun _ _ _ hne => absurd hqu hne⟩
    | cons v rest =>
      have hvF : v ∈ freshRedSet D.χ₀ st.S st.U :=
        (hbinv.2.2.2.2.2.1 v (by rw [hqu]; simp)).1
      have hU0 : D.U_old ⊆ st.U := hbinv.2.2.1
      have hvf := Finset.mem_filter.mp hvF
      let vR : D.R_fresh := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvf.2.1, fun h => hvf.2.2 (hU0 h)⟩⟩
      have hact : tapeActiveVert D w y ⟨k, hk⟩ = some vR :=
        tapeActiveVert_eq_some D w y ⟨k, hk⟩ (v := vR) hqu
      have hyk_eq : y ⟨k, hk⟩ = A_t true v := by
        have happ := tapeOf_apply D w Y_t ξ ⟨k, hk⟩
        change y ⟨k, hk⟩ = _ at happ
        rw [hact] at happ
        rw [happ]
        have hvR : v ∈ D.R_fresh := vR.2
        simp [A_t, patchDFA, hvR, vR]
      have hval' : ∀ u z, Function.update st.revMap v (some (y ⟨k, hk⟩)) u = some z →
          u ∈ D.R_fresh ∧ z = A_t true u := by
        intro u z huz
        by_cases huv : u = v
        · subst huv
          rw [Function.update_self] at huz
          exact ⟨vR.2, (Option.some.inj huz).symm.trans hyk_eq⟩
        · rw [Function.update_of_ne huv] at huz
          exact hval u z huz
      cases rest with
      | nil =>
        simp only [tapeStep, hqu]
        obtain ⟨ht_lt, hwt⟩ := hbinv.2.2.2.2.2.2.2.2.2 (by rw [hqu]; simp)
        have htL : st.t < wL.length := by simpa [wL, List.length_ofFn] using ht_lt
        have hwget : wL[st.t] = true := by rw [List.getElem_ofFn]; exact hwt
        have hrevF' : ∀ u ∈ freshRedSet D.χ₀ st.S st.U,
            Function.update st.revMap v (some (y ⟨k, hk⟩)) u = some (A_t true u) := by
          intro u hu
          by_cases huv : u = v
          · subst huv; rw [Function.update_self, hyk_eq]
          · rw [Function.update_of_ne huv]
            apply hrevF u (by simpa [freshAt, ← hS, ← hU] using hu)
            · rw [hqu]; simp [huv]
            · rw [hqu]; simp
        have hrevU' : ∀ u ∈ st.U \ D.U_old,
            Function.update st.revMap v (some (y ⟨k, hk⟩)) u = some (A_t true u) := by
          intro u hu
          have huv : u ≠ v := fun h => hvf.2.2 (h ▸ (Finset.mem_sdiff.mp hu).1)
          rw [Function.update_of_ne huv]
          exact hrevU u hu
        have hstepB : ∀ x ∈ st.S,
            tapeStepB D (Function.update st.revMap v (some (y ⟨k, hk⟩))) x = A_t true x :=
          tapeStepB_eq_patchDFA D Y_t _ st.S st.U hval' hrevU' hrevF'
        have hS' : st.S.image (tapeStepB D (Function.update st.revMap v (some (y ⟨k, hk⟩)))) =
            detStateAt A_t D.χ₀ D.S₀ D.U_old wL (st.t + 1) := by
          rw [detStateAt_succ A_t D.χ₀ D.S₀ D.U_old wL htL, hwget, ← hS]
          exact Finset.image_congr hstepB
        have hU' : st.U ∪ st.S.filter (fun u => D.χ₀ u = false) =
            detRevAt A_t D.χ₀ D.S₀ D.U_old wL (st.t + 1) := by
          rw [detRevAt_succ A_t D.χ₀ D.S₀ D.U_old wL htL, hwget, ← hS, ← hU]
          simp only [↓reduceIte]; rfl
        have ht_lt' : st.t < macroBlockLen n δ₀ (m.1 + 1) := ht_lt
        apply advanceToNextReveal_matchInv D w Y_t _ (st.t + 1) _ _ _ (by omega) hS' hU' hval'
        intro u hu
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter] at hu
        rcases hu.1 with huU | ⟨huS, huχ⟩
        · exact hrevU' u (Finset.mem_sdiff.mpr ⟨huU, hu.2⟩)
        · by_cases huU : u ∈ st.U
          · exact hrevU' u (Finset.mem_sdiff.mpr ⟨huU, hu.2⟩)
          · exact hrevF' u (Finset.mem_filter.mpr ⟨huS, huχ, huU⟩)
      | cons v2 rest2 =>
        simp only [tapeStep, hqu]
        dsimp only [tapeMatchInv]
        refine ⟨ht_le, hS, hU, hval', ?_, ?_⟩
        · intro u hu
          have huv : u ≠ v := fun h => hvf.2.2 (h ▸ (Finset.mem_sdiff.mp hu).1)
          rw [Function.update_of_ne huv]
          exact hrevU u hu
        · intro u hu hnot _
          by_cases huv : u = v
          · subst huv; rw [Function.update_self, hyk_eq]
          · rw [Function.update_of_ne huv]
            apply hrevF u hu
            · rw [hqu]; intro hmem
              rcases List.mem_cons.mp hmem with rfl | htail
              · exact huv rfl
              · exact hnot htail
            · rw [hqu]; simp

/-- Every active tape step `i` under `y = tapeOf Y_t ξ` reveals a fresh vertex `v` at time `t_i`,
with `y i = A_t true v`. -/
lemma tapeOf_active_spec {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    {N : ℕ} (Y_t : D.R_fresh → Fin n) (ξ : Fin N → Fin n) (i : Fin N) (v : D.R_fresh)
    (hact : tapeActiveVert D w (tapeOf D w Y_t ξ) i = some v) :
    let y := tapeOf D w Y_t ξ
    let st := tapeState D w y i.1 (le_of_lt i.isLt)
    let A_t := patchDFA D.A₀ D.R_fresh Y_t
    let wL := List.ofFn w
    st.t < macroBlockLen n δ₀ (m.1 + 1) ∧
    wL[st.t]? = some true ∧
    v.1 ∈ freshAt A_t D.χ₀ D.S₀ D.U_old wL st.t ∧
    detRevTime A_t D.χ₀ D.S₀ D.U_old wL v.1 = st.t ∧
    y i = A_t true v.1 := by
  let y := tapeOf D w Y_t ξ
  let st := tapeState D w y i.1 (le_of_lt i.isLt)
  let A_t := patchDFA D.A₀ D.R_fresh Y_t
  let wL := List.ofFn w
  have hbinv := tapeState_basicInv D w y i.1 (le_of_lt i.isLt)
  have hminv := tapeState_tapeOf_matchInv D w Y_t ξ i.1 (le_of_lt i.isLt)
  have hact_orig : tapeActiveVert D w y i = some v := hact
  unfold tapeActiveVert at hact
  split at hact
  · cases hact
  · rename_i v0 rest hq
    have hv0 : v0 = v.1 := congrArg Subtype.val (Option.some.inj hact)
    subst hv0
    obtain ⟨ht_lt, hwt⟩ := hbinv.2.2.2.2.2.2.2.2.2 (by rw [hq]; simp)
    have htL : st.t < wL.length := by simpa [wL, List.length_ofFn] using ht_lt
    have hws : wL[st.t]? = some true := by
      rw [List.getElem?_eq_getElem htL]
      exact congrArg some (by rw [List.getElem_ofFn]; exact hwt)
    have hvF : v.1 ∈ freshAt A_t D.χ₀ D.S₀ D.U_old wL st.t := by
      have h1 := (hbinv.2.2.2.2.2.1 v.1 (by rw [hq]; simp)).1
      change v.1 ∈ freshRedSet D.χ₀ st.S st.U at h1
      have hS_eq : st.S = detStateAt A_t D.χ₀ D.S₀ D.U_old wL st.t := hminv.2.1
      have hU_eq : st.U = detRevAt A_t D.χ₀ D.S₀ D.U_old wL st.t := hminv.2.2.1
      unfold freshAt
      rw [← hS_eq, ← hU_eq]
      exact h1
    have hrevT := detRevTime_eq_of_fresh A_t D.χ₀ D.S₀ D.U_old wL htL hws hvF
    have hyi : y i = A_t true v.1 := by
      have happ := tapeOf_apply D w Y_t ξ i
      change y i = _ at happ
      rw [hact_orig] at happ
      rw [happ]; simp [A_t, patchDFA, v.2]
    exact ⟨ht_lt, hws, hvF, hrevT, hyi⟩

/-- Completeness of the chronological tape at `N_cap = L * |S₀|`: every fresh reveal `(t, v)`
occurs at a unique active tape index `i : Fin N_cap` with `(tapeState y i).t = t` and `y i = A_t true v`. -/
lemma tapeOf_exists_active_of_fresh {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : D.R_fresh → Fin n) (ξ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n)
    {t : ℕ} (ht : t < macroBlockLen n δ₀ (m.1 + 1)) {v : Fin n}
    (hwt : (List.ofFn w)[t]? = some true)
    (hvF : v ∈ freshAt (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t) :
    ∃ (i : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card)) (vR : D.R_fresh),
      vR.1 = v ∧
      tapeActiveVert D w (tapeOf D w Y_t ξ) i = some vR ∧
      (tapeState D w (tapeOf D w Y_t ξ) i.1 (le_of_lt i.isLt)).t = t ∧
      tapeOf D w Y_t ξ i = patchDFA D.A₀ D.R_fresh Y_t true v := by
  let Ncap := macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card
  let y := tapeOf D w Y_t ξ
  let A_t := patchDFA D.A₀ D.R_fresh Y_t
  let wL := List.ofFn w
  have hdone := tapeState_done_at_cap D w y
  have hminvN := tapeState_tapeOf_matchInv D w Y_t ξ Ncap le_rfl
  have hv_in_UN : v ∈ (tapeState D w y Ncap le_rfl).U \ D.U_old := by
    rw [hminvN.2.2.1, hdone.2]
    exact (mem_detRevAt_sdiff_iff A_t D.χ₀ D.S₀ D.U_old wL (macroBlockLen n δ₀ (m.1 + 1)) v).mpr
      ⟨t, ht, hwt, hvF⟩
  have hsomeN : (tapeState D w y Ncap le_rfl).revMap v = some (A_t true v) :=
    hminvN.2.2.2.2.1 v hv_in_UN
  have hnone0 : (tapeState D w y 0 (Nat.zero_le _)).revMap v = none := by
    simp [tapeState, tapeInit, advanceToNextReveal_revMap]
  -- Find the step `i < Ncap` where `revMap v` changes from `none` to `some`
  have hex_change : ∀ (k : ℕ) (hk : k ≤ Ncap),
      (tapeState D w y k hk).revMap v ≠ none →
      ∃ i : Fin Ncap, i.1 < k ∧
        (tapeState D w y i.1 (le_of_lt i.isLt)).revMap v = none ∧
        (tapeState D w y (i.1 + 1) (Nat.succ_le_of_lt i.isLt)).revMap v ≠ none := by
    intro k
    induction k with
    | zero => intro _ hne; exact absurd hnone0 hne
    | succ k ih =>
      intro hk hne
      by_cases hprev : (tapeState D w y k (Nat.le_of_succ_le hk)).revMap v = none
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hprev, hne⟩
      · obtain ⟨i, hik, h1, h2⟩ := ih (Nat.le_of_succ_le hk) hprev
        exact ⟨i, Nat.lt_succ_of_lt hik, h1, h2⟩
  obtain ⟨i, _, hi_none, hi_some⟩ := hex_change Ncap le_rfl (by rw [hsomeN]; simp)
  -- At step `i`, `queue` must be `v :: rest` (otherwise `revMap v` would stay `none`)
  have hq_head : ∃ rest, (tapeState D w y i.1 (le_of_lt i.isLt)).queue = v :: rest := by
    cases hq : (tapeState D w y i.1 (le_of_lt i.isLt)).queue with
    | nil =>
      exfalso; apply hi_some
      simp [tapeState, tapeStep, hq, hi_none]
    | cons u rest =>
      by_cases huv : u = v
      · exact ⟨rest, by rw [huv]⟩
      · exfalso; apply hi_some
        simp only [tapeState, tapeStep, hq]
        cases rest with
        | nil => rw [advanceToNextReveal_revMap, Function.update_of_ne (Ne.symm huv)]; exact hi_none
        | cons _ _ => dsimp only; rw [Function.update_of_ne (Ne.symm huv)]; exact hi_none
  obtain ⟨rest, hq⟩ := hq_head
  have hvR_mem : v ∈ D.R_fresh := by
    have h1 := ((tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.2.2.2.1 v (by rw [hq]; simp)).1
    have hU := (tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.1
    have hf := Finset.mem_filter.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf.2.1, fun h => hf.2.2 (hU h)⟩
  let vR : D.R_fresh := ⟨v, hvR_mem⟩
  have hact : tapeActiveVert D w y i = some vR :=
    tapeActiveVert_eq_some D w y i (v := vR) hq
  obtain ⟨_, hwi, hviF, _, hyi⟩ := tapeOf_active_spec D w Y_t ξ i vR hact
  have ht_eq : (tapeState D w y i.1 (le_of_lt i.isLt)).t = t :=
    freshAt_reveal_unique A_t D.χ₀ D.S₀ D.U_old wL hwi hviF hwt hvF
  exact ⟨i, vR, rfl, hact, ht_eq, hyi⟩

/-! ## Section 4: Tape Probabilistic Bounds & Two-Sided Exponential Supermartingale -/

lemma uniform_pi_coord_prob {n N : ℕ} [NeZero n]
    (i : Fin N) (S : Finset (Fin n)) :
    (FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))).prob (fun y => y i ∈ S) =
      (S.card : ℝ) / (n : ℝ) := by
  classical
  let P := FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))
  let f : Fin N → Fin n → ℝ := fun k x => if k = i then (if x ∈ S then 1 else 0) else 1
  have hprod : ∀ y : Fin N → Fin n,
      (if y i ∈ S then (1 : ℝ) else 0) = ∏ k : Fin N, f k (y k) := by
    intro y
    rw [Finset.prod_eq_single i]
    · simp [f]
    · intro k _ hk; simp [f, hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hexp : P.expect (fun y => if y i ∈ S then (1 : ℝ) else 0) =
      ∏ k : Fin N, (FinProb.uniform (Ω := Fin n)).expect (f k) := by
    conv_lhs =>
      arg 2; ext y; rw [hprod y]
    exact FinProb.expect_pi_prod _ f
  have hbridge : (FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))).prob (fun y => y i ∈ S) =
      P.expect (fun y => if y i ∈ S then (1 : ℝ) else 0) := by
    rw [FinProb.prob_eq_expect_indicator]
    unfold FinProb.expect
    apply Finset.sum_congr rfl; intro y _
    by_cases h : y i ∈ S <;> simp [h, P]
  rw [hbridge, hexp, Finset.prod_eq_single i]
  · simp only [f, ↓reduceIte, FinProb.expect, FinProb.uniform, Fintype.card_fin]
    rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    ring
  · intro k _ hk
    simp only [f, hk, ↓reduceIte, FinProb.expect_const]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma uniform_pi_pair_prob_le {n N : ℕ} [NeZero n]
    {i j : Fin N} (hij : i ≠ j) (R : Fin n → Fin n → Prop) {K : ℕ}
    (hK : open Classical in ∀ b : Fin n, (Finset.univ.filter (fun a => R a b)).card ≤ K) :
    (FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))).prob (fun y => R (y i) (y j)) ≤
      (K : ℝ) / (n : ℝ) := by
  classical
  let P := FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))
  rw [FinProb.prob_eq_expect_indicator]
  have hsum_ind : ∀ y : Fin N → Fin n,
      (if R (y i) (y j) then (1 : ℝ) else 0) =
        ∑ b : Fin n, (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0) := by
    intro y
    rw [Finset.sum_eq_single (y j)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ (y j)) h
  have hexp_eq : P.expect (fun y => if R (y i) (y j) then (1 : ℝ) else 0) =
      ∑ b : Fin n, P.expect (fun y =>
        (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0)) := by
    conv_lhs =>
      arg 2; ext y; rw [hsum_ind y]
    exact FinProb.expect_sum P Finset.univ _
  rw [hexp_eq]
  have hterm : ∀ b : Fin n,
      P.expect (fun y => (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0)) ≤
        (1 / (n : ℝ)) * ((K : ℝ) / (n : ℝ)) := by
    intro b
    let f : Fin N → Fin n → ℝ := fun k x =>
      if k = j then (if x = b then 1 else 0)
      else if k = i then (if R x b then 1 else 0)
      else 1
    have hprod : ∀ y : Fin N → Fin n,
        (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0) =
          ∏ k : Fin N, f k (y k) := by
      intro y
      have hsplit : ∏ k : Fin N, f k (y k) =
          f j (y j) * ∏ k ∈ Finset.univ.erase j, f k (y k) :=
        (Finset.mul_prod_erase Finset.univ (fun k => f k (y k)) (Finset.mem_univ j)).symm
      rw [hsplit]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      rw [Finset.prod_eq_single i]
      · simp [f, hij]
      · intro k hk hki
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [f, hkj, hki]
      · intro h; exact absurd hi_mem h
    have hexp_b : P.expect (fun y =>
        (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0)) =
        ∏ k : Fin N, (FinProb.uniform (Ω := Fin n)).expect (f k) := by
      conv_lhs => arg 2; ext y; rw [hprod y]
      exact FinProb.expect_pi_prod _ f
    rw [hexp_b]
    have hsplit : ∏ k : Fin N, (FinProb.uniform (Ω := Fin n)).expect (f k) =
        (FinProb.uniform (Ω := Fin n)).expect (f j) *
          ∏ k ∈ Finset.univ.erase j, (FinProb.uniform (Ω := Fin n)).expect (f k) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit]
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [Finset.prod_eq_single i]
    · have hj_val : (FinProb.uniform (Ω := Fin n)).expect (f j) = 1 / (n : ℝ) := by
        simp only [f, ↓reduceIte, FinProb.expect, FinProb.uniform, Fintype.card_fin]
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hxb; simp [hxb]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hi_val : (FinProb.uniform (Ω := Fin n)).expect (f i) ≤ (K : ℝ) / (n : ℝ) := by
        simp only [f, hij, ↓reduceIte, FinProb.expect, FinProb.uniform, Fintype.card_fin]
        rw [← Finset.mul_sum, Finset.sum_boole]
        have hcard : ((Finset.univ.filter (fun x : Fin n => R x b)).card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast hK b
        have hnn : (0 : ℝ) ≤ ((n : ℝ))⁻¹ := by positivity
        calc ((n : ℝ))⁻¹ * ((Finset.univ.filter (fun x : Fin n => R x b)).card : ℝ)
            ≤ ((n : ℝ))⁻¹ * (K : ℝ) := mul_le_mul_of_nonneg_left hcard hnn
          _ = (K : ℝ) / (n : ℝ) := by ring
      rw [hj_val]
      exact mul_le_mul_of_nonneg_left hi_val (by positivity)
    · intro k hk hki
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp only [f, hkj, hki, ↓reduceIte, FinProb.expect_const]
    · intro h; exact absurd hi_mem h
  calc ∑ b : Fin n, P.expect (fun y =>
          (if y j = b then (1 : ℝ) else 0) * (if R (y i) b then (1 : ℝ) else 0))
      ≤ ∑ _b : Fin n, (1 / (n : ℝ)) * ((K : ℝ) / (n : ℝ)) :=
        Finset.sum_le_sum (fun b _ => hterm b)
    _ = (n : ℝ) * ((1 / (n : ℝ)) * ((K : ℝ) / (n : ℝ))) := by simp
    _ = (K : ℝ) / (n : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        field_simp [hn0]


/-! ### Bad-Tuple Sets & Tape Expectation Bounds -/

noncomputable def badASet {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) :
    Finset (Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1)) × Fin (macroBlockLen n δ₀ (m.1 + 1) + 1) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1)) × D.S₀) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, s, τ, t_a, x₀) := p
    s.1 < τ.1 ∧ t_a.1 < τ.1 ∧
    survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s.1 + 1) τ.1) (y i) ∧
    applyWord D.A₀ (subword wL (s.1 + 1) τ.1) (y i) = applyWord D.A₀ (wL.take t_a.1) x₀.1)

noncomputable def badB1Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) :
    Finset (Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1)) × Fin (macroBlockLen n δ₀ (m.1 + 1) + 1) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1)) × Fin (macroBlockLen n δ₀ (m.1 + 1))) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, j, s, τ, s_a, t_a) := p
    i ≠ j ∧ s.1 < τ.1 ∧ s_a.1 < t_a.1 ∧ t_a.1 < τ.1 ∧
    survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s.1 + 1) τ.1) (y i) ∧
    survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s_a.1 + 1) t_a.1) (y j) ∧
    applyWord D.A₀ (subword wL (s.1 + 1) τ.1) (y i) =
      applyWord D.A₀ (subword wL (s_a.1 + 1) t_a.1) (y j))

noncomputable def badB2Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) :
    Finset (Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1)) × Fin (macroBlockLen n δ₀ (m.1 + 1) + 1) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1)) × Fin (macroBlockLen n δ₀ (m.1 + 1))) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, s, τ, s_a, t_a) := p
    s.1 < τ.1 ∧ s_a.1 < t_a.1 ∧ t_a.1 < τ.1 ∧
    subword wL (s.1 + 1) τ.1 ≠ subword wL (s_a.1 + 1) t_a.1 ∧
    survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s.1 + 1) τ.1) (y i) ∧
    survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s_a.1 + 1) t_a.1) (y i) ∧
    applyWord D.A₀ (subword wL (s.1 + 1) τ.1) (y i) =
      applyWord D.A₀ (subword wL (s_a.1 + 1) t_a.1) (y i))

noncomputable def badRepSet {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) :
    Finset (Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1)) × Fin (macroBlockLen n δ₀ (m.1 + 1)) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1) + 1)) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, j, s₁, s₂, τ) := p
    i < j ∧ s₁.1 < τ.1 ∧ s₂.1 < τ.1 ∧
    y i ∈ blueSafeStarts D.A₀ D.χ₀ (subword wL (s₁.1 + 1) τ.1) ∧
    y j ∈ blueSafeStarts D.A₀ D.χ₀ (subword wL (s₂.1 + 1) τ.1) ∧
    applyWord D.A₀ (subword wL (s₁.1 + 1) τ.1) (y i) =
      applyWord D.A₀ (subword wL (s₂.1 + 1) τ.1) (y j))

noncomputable def badHighSet {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (y : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) :
    Finset (Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) ×
      Fin (macroBlockLen n δ₀ (m.1 + 1)) × Fin (macroBlockLen n δ₀ (m.1 + 1) + 1)) :=
  open Classical in
  let wL := List.ofFn w
  Finset.univ.filter (fun p =>
    let (i, s, τ) := p
    s.1 < τ.1 ∧ J0Param n ≤ (subword wL (s.1 + 1) τ.1).count true ∧
    y i ∈ blueSafeStarts D.A₀ D.χ₀ (subword wL (s.1 + 1) τ.1))

lemma expect_finset_card_eq_sum_prob {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FinProb Ω) (F : Ω → Finset ι) :
    P.expect (fun ω => ((F ω).card : ℝ)) = ∑ a : ι, P.prob (fun ω => a ∈ F ω) := by
  classical
  have hcard : ∀ ω : Ω, ((F ω).card : ℝ) = ∑ a : ι, if a ∈ F ω then (1 : ℝ) else 0 := by
    intro ω
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  conv_lhs => arg 2; ext ω; rw [hcard ω]
  rw [FinProb.expect_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [FinProb.prob_eq_expect_indicator]
  unfold FinProb.expect
  apply Finset.sum_congr rfl; intro ω _
  by_cases h : a ∈ F ω <;> simp [h]


/-! ### Deterministic Domination of `rareHopEndStates` & `freshBlueHitDeltaU` -/

/-- Decompose a state `v ∈ ΔU(τ)` reached at its reveal time `t_a = detRevTime(v) < τ` into either
a `B ∪ U_old`-surviving path from `S₀` (Case A) or a `B ∪ U_old`-surviving hop from a prior
`ΔU`-state `u'` at `s'_a < t_a` (Case B). -/
lemma reveal_origin_decomp {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : D.R_fresh → Fin n)
    {τ : ℕ} (hτ : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    {v : Fin n} (hv : v ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) τ \ D.U_old) :
    let A_t := patchDFA D.A₀ D.R_fresh Y_t
    let wL := List.ofFn w
    let t_a := detRevTime A_t D.χ₀ D.S₀ D.U_old wL v
    t_a < τ ∧
    ((∃ x₀ ∈ D.S₀, survivesInBU D.A₀ D.χ₀ D.U_old (wL.take t_a) x₀ ∧
        applyWord D.A₀ (wL.take t_a) x₀ = v) ∨
     (∃ s_a < t_a, wL[s_a]? = some true ∧
        ∃ u' : Fin n,
          u' ∈ detStateAt A_t D.χ₀ D.S₀ D.U_old wL s_a ∧
          u' ∈ detRevAt A_t D.χ₀ D.S₀ D.U_old wL (s_a + 1) \ D.U_old ∧
          survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s_a + 1) t_a) (A_t true u') ∧
          applyWord D.A₀ (subword wL (s_a + 1) t_a) (A_t true u') = v)) := by
  classical
  let A_t := patchDFA D.A₀ D.R_fresh Y_t
  let wL := List.ofFn w
  have hwL_len : wL.length = macroBlockLen n δ₀ (m.1 + 1) := List.length_ofFn
  have hspec := detRevTime_spec_of_mem_sdiff A_t D.χ₀ D.S₀ D.U_old wL (by rw [hwL_len]; exact hτ) hv
  set t_a := detRevTime A_t D.χ₀ D.S₀ D.U_old wL v
  have hta_lt : t_a < τ := hspec.1
  have hvS : v ∈ detStateAt A_t D.χ₀ D.S₀ D.U_old wL t_a := (Finset.mem_filter.mp hspec.2.2).1
  obtain ⟨x₀, hx₀, hxv⟩ := (mem_detStateAt_iff A_t D.χ₀ D.S₀ D.U_old wL t_a v).mp hvS
  refine ⟨hta_lt, ?_⟩
  let Srev : Finset ℕ := (Finset.range t_a).filter (fun r =>
    wL[r]? = some true ∧
    applyWord A_t (wL.take r) x₀ ∈ detRevAt A_t D.χ₀ D.S₀ D.U_old wL (r + 1) \ D.U_old)
  by_cases hne : Srev.Nonempty
  · right
    let s_a := Srev.max' hne
    have hsa_mem := Finset.mem_filter.mp (Finset.max'_mem Srev hne)
    have hsa_lt : s_a < t_a := Finset.mem_range.mp hsa_mem.1
    have hwsa : wL[s_a]? = some true := hsa_mem.2.1
    set u' := applyWord A_t (wL.take s_a) x₀
    have hu'_rev : u' ∈ detRevAt A_t D.χ₀ D.S₀ D.U_old wL (s_a + 1) \ D.U_old := hsa_mem.2.2
    have hu'_S : u' ∈ detStateAt A_t D.χ₀ D.S₀ D.U_old wL s_a :=
      (mem_detStateAt_iff A_t D.χ₀ D.S₀ D.U_old wL s_a u').mpr ⟨x₀, hx₀, rfl⟩
    have hsurv_At : survivesInBU A_t D.χ₀ D.U_old (subword wL (s_a + 1) t_a) (A_t true u') := by
      rw [survivesInBU_subword_iff A_t D.χ₀ D.U_old wL (by omega) (by omega)]
      intro r hr1 hr2 hwr
      have heq_r : applyWord A_t (subword wL (s_a + 1) r) (A_t true u') = applyWord A_t (wL.take r) x₀ := by
        rw [← applyWord_take_succ A_t wL hwsa x₀, applyWord_subword_eq A_t wL hr1 x₀]
      rw [heq_r]
      by_cases hχr : D.χ₀ (applyWord A_t (wL.take r) x₀) = true
      · exact Or.inl hχr
      · right
        have hχf : D.χ₀ (applyWord A_t (wL.take r) x₀) = false := Bool.eq_false_iff.mpr hχr
        by_contra hnotU0
        have hr_ltL : r < wL.length := by omega
        have hwr_get : wL[r] = true := by
          rw [List.getElem?_eq_getElem hr_ltL] at hwr; exact Option.some.inj hwr
        have hSr : applyWord A_t (wL.take r) x₀ ∈ detStateAt A_t D.χ₀ D.S₀ D.U_old wL r :=
          (mem_detStateAt_iff A_t D.χ₀ D.S₀ D.U_old wL r _).mpr ⟨x₀, hx₀, rfl⟩
        have hUr1 : applyWord A_t (wL.take r) x₀ ∈ detRevAt A_t D.χ₀ D.S₀ D.U_old wL (r + 1) := by
          rw [detRevAt_succ A_t D.χ₀ D.S₀ D.U_old wL hr_ltL, hwr_get]
          simp only [↓reduceIte]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSr, hχf⟩)
        have hr_in : r ∈ Srev := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hr2, hwr, Finset.mem_sdiff.mpr ⟨hUr1, hnotU0⟩⟩
        have hle := Finset.le_max' Srev r hr_in
        omega
    have hcongr := survivesInBU_patchDFA_congr D Y_t (subword wL (s_a + 1) t_a) (A_t true u')
    have hsurv_A0 : survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s_a + 1) t_a) (A_t true u') :=
      hcongr.1.mp hsurv_At
    have happ_At : applyWord A_t (subword wL (s_a + 1) t_a) (A_t true u') = v := by
      rw [← applyWord_take_succ A_t wL hwsa x₀, applyWord_subword_eq A_t wL (by omega) x₀, hxv]
    have happ_A0 : applyWord D.A₀ (subword wL (s_a + 1) t_a) (A_t true u') = v :=
      (hcongr.2 hsurv_A0).symm.trans happ_At
    exact ⟨s_a, hsa_lt, hwsa, u', hu'_S, hu'_rev, hsurv_A0, happ_A0⟩
  · left
    have hsurv_At : survivesInBU A_t D.χ₀ D.U_old (wL.take t_a) x₀ := by
      have hsub_eq : wL.take t_a = subword wL 0 t_a := by simp [subword]
      rw [hsub_eq, survivesInBU_subword_iff A_t D.χ₀ D.U_old wL (Nat.zero_le _) (by omega)]
      intro r _ hr2 hwr
      have hsub_r : subword wL 0 r = wL.take r := by simp [subword]
      rw [hsub_r]
      by_cases hχr : D.χ₀ (applyWord A_t (wL.take r) x₀) = true
      · exact Or.inl hχr
      · right
        have hχf : D.χ₀ (applyWord A_t (wL.take r) x₀) = false := Bool.eq_false_iff.mpr hχr
        by_contra hnotU0
        have hr_ltL : r < wL.length := by omega
        have hwr_get : wL[r] = true := by
          rw [List.getElem?_eq_getElem hr_ltL] at hwr; exact Option.some.inj hwr
        have hSr : applyWord A_t (wL.take r) x₀ ∈ detStateAt A_t D.χ₀ D.S₀ D.U_old wL r :=
          (mem_detStateAt_iff A_t D.χ₀ D.S₀ D.U_old wL r _).mpr ⟨x₀, hx₀, rfl⟩
        have hUr1 : applyWord A_t (wL.take r) x₀ ∈ detRevAt A_t D.χ₀ D.S₀ D.U_old wL (r + 1) := by
          rw [detRevAt_succ A_t D.χ₀ D.S₀ D.U_old wL hr_ltL, hwr_get]
          simp only [↓reduceIte]
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSr, hχf⟩)
        exact hne ⟨r, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hr2, hwr, Finset.mem_sdiff.mpr ⟨hUr1, hnotU0⟩⟩⟩
    have hcongr := survivesInBU_patchDFA_congr D Y_t (wL.take t_a) x₀
    have hsurv_A0 : survivesInBU D.A₀ D.χ₀ D.U_old (wL.take t_a) x₀ := hcongr.1.mp hsurv_At
    have happ_A0 : applyWord D.A₀ (wL.take t_a) x₀ = v := (hcongr.2 hsurv_A0).symm.trans hxv
    exact ⟨x₀, hx₀, hsurv_A0, happ_A0⟩


/-! ### Tape Counts `N_D`, `R_raw`, `N_{D,high}` & Two-Sided Supermartingale -/

noncomputable def tapeLowActive {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (τ : ℕ) (st : TapeState n) : Prop :=
  st.queue ≠ [] ∧ st.t < τ ∧ (subword (List.ofFn w) (st.t + 1) τ).count true < J0Param n

noncomputable def tapeND {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (τ : ℕ) (y : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) : ℝ :=
  open Classical in
  ∑ i : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card),
    let st := tapeState D w y i.1 (le_of_lt i.isLt)
    if tapeLowActive D w τ st ∧ y i ∈ blueSafeStarts D.A₀ D.χ₀ (subword (List.ofFn w) (st.t + 1) τ)
    then (1 : ℝ) else 0

noncomputable def tapeRraw {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (τ : ℕ) (y : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) : ℝ :=
  open Classical in
  ∑ i : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card),
    let st := tapeState D w y i.1 (le_of_lt i.isLt)
    if tapeLowActive D w τ st ∧ y i ∈ blueSafeRedEnds D.A₀ D.χ₀ (subword (List.ofFn w) (st.t + 1) τ)
    then (1 : ℝ) else 0


end SzykulaAvgReset.Step1
