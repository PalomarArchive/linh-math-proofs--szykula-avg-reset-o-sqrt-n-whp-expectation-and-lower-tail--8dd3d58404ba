module

public import Phase2Prop64Defs
public import Phase2RN
public import Phase2Step1Base
public import Phase2Step1BadSets
public import Phase2Step1Martingale

@[expose] public section

/-!
# Phase2Step1: Proposition 6.4 Step 1 — Fixed-Word Failure Bound, Clean RN Transfer & `E[|F_fresh^rem(t)|] ≤ 0.58 s_m`

Assembles the fixed-word failure bound `fixed_word_goodTildeBlock_fail_prob_le`, the clean RN
transfer `step1_goodTildeBlock_prob_le` (`≤ 0.004`), and the Step-1 expectation bound
`step1_Ffresh_rem_expect_le` (`E[|F_fresh^rem(t)|] ≤ 0.58 s_m`).
-/

namespace SzykulaAvgReset

open Finset BigOperators Step1

/-! ## Section 5: Fixed-Word Failure Bound, Clean RN Transfer & Step-1 Expectation Bound -/

private lemma n_ge_two_pow_500_real {n : ℕ} (hn : N0 ≤ n) :
    (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by
  have h : (2 ^ 500 : ℕ) ≤ n := hn
  exact_mod_cast h

private lemma two_pow_50_le_n_rpow_one_tenth {n : ℕ} (hn : N0 ≤ n) :
    (2 : ℝ) ^ (50 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
  have hnR : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := n_ge_two_pow_500_real hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ))
    (Real.rpow_nonneg hn_nn _) (by norm_num : (10 : ℕ) ≠ 0)]
  rw [← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul hn_nn]
  norm_num
  exact hnR

private lemma two_pow_125_le_n_rpow_quarter {n : ℕ} (hn : N0 ≤ n) :
    (2 : ℝ) ^ (125 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hnR : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := n_ge_two_pow_500_real hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (125 : ℕ))
    (Real.rpow_nonneg hn_nn _) (by norm_num : (4 : ℕ) ≠ 0)]
  rw [← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hn_nn]
  norm_num
  exact hnR

private lemma c_cyc_le_two_rpow_quarter {n : ℕ} (hn : N0 ≤ n) :
    (c_cyc n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hq : (2 : ℝ) ^ (125 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := two_pow_125_le_n_rpow_quarter hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := le_trans (by norm_num) hq
  have hc : (c_cyc n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  linarith only [hc, h1]

private lemma L_max_cube_le_n_rpow_eighth {n : ℕ} (hn : N0 ≤ n) :
    (L_max n : ℝ) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
  have hL9 : 200 * (L_max n : ℝ) ^ 9 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := two_hundred_L_max_pow_nine_le hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ (L_max n : ℝ) ^ 3)
    (Real.rpow_nonneg hn_nn _) (by norm_num : (3 : ℕ) ≠ 0)]
  rw [← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 8)) 3, ← Real.rpow_mul hn_nn]
  norm_num
  have hnn : (0 : ℝ) ≤ (L_max n : ℝ) ^ 9 := by positivity
  linarith only [hL9, hnn]

private lemma sEpoch_le_half_delta0Base_rpow_half {n : ℕ} {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} :
    sEpoch n δ₀ (m.1 + 1) ≤ (241 / 20000000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  unfold sEpoch
  have h2pow : (2 : ℝ) ^ (-((m.1 + 1 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) := by
    rw [zpow_neg, zpow_natCast]
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (m.1 + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_pos m.1)
    have h2 : (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 : ℕ))⁻¹ := by norm_num
    rw [h2]
    exact inv_anti₀ (by norm_num) h1
  have hδ0_pos : 0 < δ₀ := hadm.2.1
  have hδ0_le : δ₀ ≤ (241 / 10000000 : ℝ) := hadm.2.2.1
  have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (n : ℝ)
  rw [hsqrt]
  have hprod : (2 : ℝ) ^ (-((m.1 + 1 : ℕ) : ℤ)) * δ₀ ≤ (241 / 20000000 : ℝ) := by
    calc (2 : ℝ) ^ (-((m.1 + 1 : ℕ) : ℤ)) * δ₀
        ≤ (1 / 2 : ℝ) * (241 / 10000000 : ℝ) := by
          exact mul_le_mul h2pow hδ0_le (le_of_lt hδ0_pos) (by norm_num)
      _ = (241 / 20000000 : ℝ) := by norm_num
  exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma goodTildeBlock_of_not_bad_tape {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : D.R_fresh → Fin n)
    (ξ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) :
    let L := macroBlockLen n δ₀ (m.1 + 1)
    let sm := sEpoch n δ₀ (m.1 + 1)
    let y := tapeOf D w Y_t ξ
    ¬ (((badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card : ℝ) >
        (1 / 1000 : ℝ) * sm) →
    ¬ (((badRepSet D w y).card : ℝ) > (1 / 1000 : ℝ) * sm) →
    ¬ (((badHighSet D w y).card : ℝ) > (1 / 1000 : ℝ) * sm) →
    ¬ (∃ τ : Fin (L + 1),
        tapeRraw D w τ.1 y - (275 / 1000 : ℝ) * tapeND D w τ.1 y > (15 / 1000 : ℝ) * sm) →
    ¬ (∃ τ : Fin (L + 1),
        (215 / 1000 : ℝ) * tapeND D w τ.1 y - tapeRraw D w τ.1 y > (3 / 1000 : ℝ) * sm) →
    goodTildeBlock D w Y_t := by
  classical
  intro L sm y hrare hrep hhigh hhi hlo
  push Not at hrare hrep hhigh hhi hlo
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have := hadm.2.1; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht_le : t ≤ L := le_of_lt ht
    have ht_len : t < (List.ofFn w).length := by simpa [L] using ht
    have hsub := freshRemAt_subset_freshBirthBlue_red_union_rareHopEndStates
      (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) ht_len
    have hcard_nat : (freshRemAt (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t).card ≤
        ((freshBirthBlue (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t).filter
          (fun z => D.χ₀ z = false)).card +
        (rareHopEndStates (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcard : ((freshRemAt (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t).card : ℝ) ≤
        (((freshBirthBlue (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t).filter
          (fun z => D.χ₀ z = false)).card : ℝ) +
        ((rareHopEndStates (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t).card : ℝ) := by
      exact_mod_cast hcard_nat
    have htb := freshBirthBlue_tape_bounds D w Y_t ξ ht_le
    have htb_R : (((freshBirthBlue (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t).filter
          (fun z => D.χ₀ z = false)).card : ℝ) ≤ tapeRraw D w t y + ((badHighSet D w y).card : ℝ) := htb.2.1
    have htb_ND : tapeND D w t y ≤ (D.S₀.card : ℝ) + ((badRepSet D w y).card : ℝ) := htb.2.2.1
    have hS0 : (D.S₀.card : ℝ) ≤ 2 * sm := D.hS0
    have hhi_t : tapeRraw D w t y - (275 / 1000 : ℝ) * tapeND D w t y ≤ (15 / 1000 : ℝ) * sm :=
      hhi ⟨t, Nat.lt_succ_of_le ht_le⟩
    have hrare_t : ((rareHopEndStates (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) t).card : ℝ) ≤
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ) := by
      exact_mod_cast rareHopEndStates_card_le_bad D w Y_t ξ ht_le
    linarith only [hcard, htb_R, htb_ND, hS0, hhi_t, hrare_t, hrare, hrep, hhigh, hsm_nn]
  · intro τ hτ
    have hrare_τ : ((rareHopEndStates (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) τ).card : ℝ) ≤
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ) := by
      exact_mod_cast rareHopEndStates_card_le_bad D w Y_t ξ hτ
    linarith only [hrare_τ, hrare]
  · intro τ hτ
    have hhit_τ : ((freshBlueHitDeltaU (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) τ).card : ℝ) ≤
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ) := by
      exact_mod_cast freshBlueHitDeltaU_card_le_bad D w Y_t ξ hτ
    linarith only [hhit_τ, hrare]
  · intro τ hτ
    have htb := freshBirthBlue_tape_bounds D w Y_t ξ hτ
    have htb_Af : ((freshBirthBlue (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) τ).card : ℝ) ≤
        tapeND D w τ y + ((badHighSet D w y).card : ℝ) := htb.1
    have htb_Rlo : tapeRraw D w τ y ≤
        (((freshBirthBlue (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old (List.ofFn w) τ).filter
          (fun z => D.χ₀ z = false)).card : ℝ) + ((badRepSet D w y).card : ℝ) := htb.2.2.2
    have hlo_τ : (215 / 1000 : ℝ) * tapeND D w τ y - tapeRraw D w τ y ≤ (3 / 1000 : ℝ) * sm :=
      hlo ⟨τ, Nat.lt_succ_of_le hτ⟩
    linarith only [htb_Af, htb_Rlo, hlo_τ, hrep, hhigh, hsm_nn]

private lemma supermartingale_union_prob_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    {c : ℝ} (hc : (12 / 100000 : ℝ) ≤ c)
    (X : ℕ → (Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n) → ℝ)
    (hmgf : ∀ τ : ℕ,
      (FinProb.pi (fun _ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) =>
        FinProb.uniform (Ω := Fin n))).expect
        (fun y => Real.exp ((4 / 100 : ℝ) * X τ y)) ≤ 1) :
    let L := macroBlockLen n δ₀ (m.1 + 1)
    let sm := sEpoch n δ₀ (m.1 + 1)
    (FinProb.pi (fun _ : Fin (L * D.S₀.card) => FinProb.uniform (Ω := Fin n))).prob
      (fun y => ∃ τ : Fin (L + 1), (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤
      (1 / 10000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
  classical
  intro L sm
  let Pξ := FinProb.pi (fun _ : Fin (L * D.S₀.card) => FinProb.uniform (Ω := Fin n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_pos
  have hsm_log : 1000000 * Real.log (n : ℝ) ≤ sm := sm_ge_log_n_step1 hadm
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have h1 : (1 : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le (one_lt_pow₀ (by norm_num) (by norm_num)) (n_ge_two_pow_500_real hadm.1)
    exact Real.log_pos h1
  have hsm_pos : 0 < sm := by linarith only [hsm_log, hlog_pos]
  have hcs_ge : 2 * Real.log (n : ℝ) ≤ c * sm := by
    calc 2 * Real.log (n : ℝ)
        ≤ (12 / 100000 : ℝ) * (1000000 * Real.log (n : ℝ)) := by linarith only [hlog_pos]
      _ ≤ (12 / 100000 : ℝ) * sm := mul_le_mul_of_nonneg_left hsm_log (by norm_num)
      _ ≤ c * sm := mul_le_mul_of_nonneg_right hc (le_of_lt hsm_pos)
  have hexp_le : Real.exp (-(c * sm)) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
    calc Real.exp (-(c * sm))
        ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hcs_ge])
      _ = Real.exp (Real.log (n : ℝ) * (-(2 : ℝ))) := by congr 1; ring
      _ = (n : ℝ) ^ (-(2 : ℝ)) := (Real.rpow_def_of_pos hn_pos (-(2 : ℝ))).symm
  have hterm : ∀ τ : Fin (L + 1),
      Pξ.prob (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
    intro τ
    have hmono : Pξ.prob (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤
        Pξ.prob (fun y => Real.exp (c * sm) ≤ Real.exp ((4 / 100 : ℝ) * X τ.1 y)) :=
      Pξ.prob_mono (fun y hy => Real.exp_le_exp.mpr (le_of_lt hy))
    have hmk := Pξ.markov (f := fun y => Real.exp ((4 / 100 : ℝ) * X τ.1 y))
      (fun _ => le_of_lt (Real.exp_pos _)) (Real.exp_pos (c * sm))
    calc Pξ.prob (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm)
        ≤ Pξ.expect (fun y => Real.exp ((4 / 100 : ℝ) * X τ.1 y)) / Real.exp (c * sm) :=
          le_trans hmono hmk
      _ ≤ 1 / Real.exp (c * sm) := div_le_div_of_nonneg_right (hmgf τ.1) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(c * sm)) := by rw [one_div, Real.exp_neg]
      _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := hexp_le
  have hunion : Pξ.prob (fun y => ∃ τ : Fin (L + 1), (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤
      ∑ τ : Fin (L + 1), Pξ.prob (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) := by
    calc Pξ.prob (fun y => ∃ τ : Fin (L + 1), (4 / 100 : ℝ) * X τ.1 y > c * sm)
        ≤ Pξ.prob (fun y => ∃ τ ∈ (Finset.univ : Finset (Fin (L + 1))),
            (4 / 100 : ℝ) * X τ.1 y > c * sm) :=
          Pξ.prob_mono (fun y ⟨τ, hτ⟩ => ⟨τ, Finset.mem_univ τ, hτ⟩)
      _ ≤ ∑ τ : Fin (L + 1), Pξ.prob (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) :=
          Pξ.prob_exists_finset_le Finset.univ _
  have hsum : ∑ τ : Fin (L + 1), Pξ.prob (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm) ≤
      ((L : ℝ) + 1) * (n : ℝ) ^ (-(2 : ℝ)) := by
    calc ∑ τ : Fin (L + 1), Pξ.prob (fun y => (4 / 100 : ℝ) * X τ.1 y > c * sm)
        ≤ ∑ _τ : Fin (L + 1), (n : ℝ) ^ (-(2 : ℝ)) := Finset.sum_le_sum (fun τ _ => hterm τ)
      _ = ((L + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((L : ℝ) + 1) * (n : ℝ) ^ (-(2 : ℝ)) := by push_cast; ring
  have hL_le : (L : ℝ) ≤ (L_max n : ℝ) := by
    exact_mod_cast le_trans (macroBlockLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
  have hLmax_ge : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hL1_le : (L : ℝ) + 1 ≤ (1 / 100 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8) := by
    have h1 : (L : ℝ) + 1 ≤ 2 * (L_max n : ℝ) := by linarith only [hL_le, hLmax_ge]
    have h2 : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 9 := by
      simpa using (pow_le_pow_right₀ (by linarith only [hLmax_ge] : (1 : ℝ) ≤ (L_max n : ℝ))
        (by norm_num : (1 : ℕ) ≤ 9))
    have hL9 : 200 * (L_max n : ℝ) ^ 9 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := two_hundred_L_max_pow_nine_le hadm.1
    linarith only [h1, h2, hL9]
  have hn_rpow_32 : (100 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hnR : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := n_ge_two_pow_500_real hadm.1
    have h1 : (100 : ℝ) ≤ (n : ℝ) :=
      le_trans (le_trans (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ))
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 7 ≤ 500))) hnR
    have h2 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [h1]) (by norm_num)
    rw [Real.rpow_one] at h2
    exact le_trans h1 h2
  have hn_inv_32 : (n : ℝ) ^ (-(3 : ℝ) / 2) ≤ (1 / 100 : ℝ) := by
    rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hn_nn]
    rw [inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
    linarith only [hn_rpow_32]
  calc Pξ.prob (fun y => ∃ τ : Fin (L + 1), (4 / 100 : ℝ) * X τ.1 y > c * sm)
      ≤ ((L : ℝ) + 1) * (n : ℝ) ^ (-(2 : ℝ)) := le_trans hunion hsum
    _ ≤ ((1 / 100 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8)) * (n : ℝ) ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL1_le (Real.rpow_nonneg hn_nn _)
    _ = (1 / 100 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 8) * (n : ℝ) ^ (-(2 : ℝ))) := by ring
    _ = (1 / 100 : ℝ) * (n : ℝ) ^ (-(13 : ℝ) / 8) := by
        rw [← Real.rpow_add hn_pos]; norm_num
    _ = (1 / 100 : ℝ) * ((n : ℝ) ^ (-(3 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
    _ ≤ (1 / 100 : ℝ) * ((1 / 100 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hn_inv_32 (Real.rpow_nonneg hn_nn _)
    _ = (1 / 10000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by ring

private lemma fixed_word_goodTildeBlock_fail_prob_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))).prob
      (fun Y_t => ¬ goodTildeBlock D w Y_t) ≤
      (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
  classical
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let sm := sEpoch n δ₀ (m.1 + 1)
  let N := L * D.S₀.card
  let PY := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
  let Pξ := FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))
  let Erare : (Fin N → Fin n) → Prop := fun y =>
    ((badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card : ℝ) >
      (1 / 1000 : ℝ) * sm
  let Erep : (Fin N → Fin n) → Prop := fun y =>
    ((badRepSet D w y).card : ℝ) > (1 / 1000 : ℝ) * sm
  let Ehigh : (Fin N → Fin n) → Prop := fun y =>
    ((badHighSet D w y).card : ℝ) > (1 / 1000 : ℝ) * sm
  let EsupHi : (Fin N → Fin n) → Prop := fun y =>
    ∃ τ : Fin (L + 1),
      tapeRraw D w τ.1 y - (275 / 1000 : ℝ) * tapeND D w τ.1 y > (15 / 1000 : ℝ) * sm
  let EsupLo : (Fin N → Fin n) → Prop := fun y =>
    ∃ τ : Fin (L + 1),
      (215 / 1000 : ℝ) * tapeND D w τ.1 y - tapeRraw D w τ.1 y > (3 / 1000 : ℝ) * sm
  -- Step 1: Lift PY to PY.prod Pξ
  have hlift : PY.prob (fun Y_t => ¬ goodTildeBlock D w Y_t) =
      (PY.prod Pξ).prob (fun p => ¬ goodTildeBlock D w p.1) := by
    rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
    have h := FinProb.expect_prod_eq_mul PY Pξ
      (fun Y_t => if ¬ goodTildeBlock D w Y_t then (1 : ℝ) else 0) (fun _ => 1)
    rw [FinProb.expect_const, mul_one] at h
    calc _ = PY.expect (fun Y_t => if ¬ goodTildeBlock D w Y_t then (1 : ℝ) else 0) := by
          unfold FinProb.expect; apply Finset.sum_congr rfl; intro Y_t _
          by_cases hG : goodTildeBlock D w Y_t <;> simp [hG]
      _ = (PY.prod Pξ).expect (fun p =>
            (if ¬ goodTildeBlock D w p.1 then (1 : ℝ) else 0) * 1) := h.symm
      _ = _ := by
          unfold FinProb.expect; apply Finset.sum_congr rfl; intro p _
          by_cases hG : goodTildeBlock D w p.1 <;> simp [hG]
  -- Step 2: Deterministic implication + tape transfer + union bound
  have hdet : ∀ p : (D.R_fresh → Fin n) × (Fin N → Fin n),
      ¬ goodTildeBlock D w p.1 →
      let y := tapeOf D w p.1 p.2
      Erare y ∨ Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y := by
    intro p hnot
    by_contra hall
    dsimp only at hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3, h4, h5⟩
    exact hnot (goodTildeBlock_of_not_bad_tape hadm D w p.1 p.2 h1 h2 h3 h4 h5)
  have htransfer : (PY.prod Pξ).prob (fun p => ¬ goodTildeBlock D w p.1) ≤
      Pξ.prob Erare + Pξ.prob Erep + Pξ.prob Ehigh + Pξ.prob EsupHi + Pξ.prob EsupLo := by
    calc (PY.prod Pξ).prob (fun p => ¬ goodTildeBlock D w p.1)
        ≤ (PY.prod Pξ).prob (fun p =>
            let y := tapeOf D w p.1 p.2
            Erare y ∨ Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y) :=
          (PY.prod Pξ).prob_mono hdet
      _ = Pξ.prob (fun y => Erare y ∨ Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y) :=
          tapeOf_prob_eq D w N (fun y => Erare y ∨ Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y)
      _ ≤ Pξ.prob Erare + Pξ.prob (fun y => Erep y ∨ Ehigh y ∨ EsupHi y ∨ EsupLo y) :=
          Pξ.prob_or_le _ _
      _ ≤ Pξ.prob Erare + (Pξ.prob Erep + Pξ.prob (fun y => Ehigh y ∨ EsupHi y ∨ EsupLo y)) := by
          linarith only [Pξ.prob_or_le Erep (fun y => Ehigh y ∨ EsupHi y ∨ EsupLo y)]
      _ ≤ Pξ.prob Erare + Pξ.prob Erep + (Pξ.prob Ehigh + Pξ.prob (fun y => EsupHi y ∨ EsupLo y)) := by
          linarith only [Pξ.prob_or_le Ehigh (fun y => EsupHi y ∨ EsupLo y)]
      _ ≤ Pξ.prob Erare + Pξ.prob Erep + Pξ.prob Ehigh + Pξ.prob EsupHi + Pξ.prob EsupLo := by
          linarith only [Pξ.prob_or_le EsupHi EsupLo]
  -- Shared parameter facts
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_pos
  have hsm_pos : 0 < sm := by
    unfold sm sEpoch
    have hδ : 0 < δ₀ := hadm.2.1
    positivity
  have hsm_le : sm ≤ (241 / 20000000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
    sEpoch_le_half_delta0Base_rpow_half hadm
  have hLmax_ge : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hK_le : (K_pre n : ℝ) ≤ (3 / 2 : ℝ) * (L_max n : ℝ) ^ 3 := K_pre_le_cubic hadm.1
  have hL9 : 200 * (L_max n : ℝ) ^ 9 ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := two_hundred_L_max_pow_nine_le hadm.1
  have hL9_le : (L_max n : ℝ) ^ 9 ≤ (1 / 200 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8) := by
    linarith only [hL9]
  have hccyc : (c_cyc n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := c_cyc_le_two_rpow_quarter hadm.1
  have hrpow_half_neg : (n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) =
      (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    rw [show (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, div_eq_mul_inv]]
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    norm_num
  have hL6K_sm_div_n : (L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ)) ≤
      (723 / 8000000000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    calc (L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))
        ≤ (L_max n : ℝ) ^ 6 * ((241 / 20000000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) *
            (((3 / 2 : ℝ) * (L_max n : ℝ) ^ 3) / (n : ℝ)) := by
          gcongr
      _ = (723 / 40000000 : ℝ) * (L_max n : ℝ) ^ 9 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) := by
          ring
      _ ≤ (723 / 40000000 : ℝ) * ((1 / 200 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8)) *
            ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ)) := by
          gcongr
      _ = (723 / 8000000000 : ℝ) * ((n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ))) := by
          ring
      _ = (723 / 8000000000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by rw [hrpow_half_neg]
  -- Bound 1: Pξ.prob Erare ≤ (1 / 2500) * n^(-1/8)
  have hP_rare : Pξ.prob Erare ≤ (1 / 2500 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hmk := Pξ.markov (f := fun y =>
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ))
      (fun _ => by positivity) (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)
    have hmono : Pξ.prob Erare ≤ Pξ.prob (fun y =>
        (1 / 1000 : ℝ) * sm ≤
          ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ)) :=
      Pξ.prob_mono (fun y hy => le_of_lt (by simpa [Erare] using hy))
    have hexp_sum : Pξ.expect (fun y =>
        ((badASet D w y).card : ℝ) + ((badB1Set D w y).card : ℝ) + ((badB2Set D w y).card : ℝ)) =
        Pξ.expect (fun y => ((badASet D w y).card : ℝ)) +
        Pξ.expect (fun y => ((badB1Set D w y).card : ℝ)) +
        Pξ.expect (fun y => ((badB2Set D w y).card : ℝ)) := by
      rw [FinProb.expect_add, FinProb.expect_add]
    have hA := badASet_expect_le hadm D w
    have hB1 := badB1Set_expect_le hadm D w
    have hB2 := badB2Set_expect_le hadm D w
    have hL4_le_L6 : (L_max n : ℝ) ^ 4 ≤ (1 / 1000000 : ℝ) * (L_max n : ℝ) ^ 6 := by
      have hsq : (1000000 : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLmax_ge]
      have h1 : (1000000 : ℝ) * (L_max n : ℝ) ^ 4 ≤ (L_max n : ℝ) ^ 2 * (L_max n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      have h2 : (L_max n : ℝ) ^ 2 * (L_max n : ℝ) ^ 4 = (L_max n : ℝ) ^ 6 := by ring
      linarith only [h1, h2]
    have hA_div : Pξ.expect (fun y => ((badASet D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        (4 / 1000 : ℝ) * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
      calc Pξ.expect (fun y => ((badASet D w y).card : ℝ))
          ≤ 4 * (L_max n : ℝ) ^ 4 * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := hA
        _ ≤ 4 * ((1 / 1000000 : ℝ) * (L_max n : ℝ) ^ 6) * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
            gcongr
        _ = (4 / 1000 : ℝ) * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) *
              ((1 / 1000 : ℝ) * sm) := by ring
    have hB1_div : Pξ.expect (fun y => ((badB1Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        4000 * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
      calc Pξ.expect (fun y => ((badB1Set D w y).card : ℝ))
          ≤ 4 * (L_max n : ℝ) ^ 6 * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := hB1
        _ = 4000 * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) *
              ((1 / 1000 : ℝ) * sm) := by ring
    have hB2_div : Pξ.expect (fun y => ((badB2Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        (1 / 100000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
      have hq : (2 : ℝ) ^ (125 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := two_pow_125_le_n_rpow_quarter hadm.1
      have hinvq : (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ (1 / 6000000 : ℝ) := by
        rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring, Real.rpow_neg hn_nn]
        rw [inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
        exact le_trans (by norm_num) hq
      have hrpow_b2 : (n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ)) =
          (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
        rw [show (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-1 : ℝ) by
          rw [Real.rpow_neg_one, div_eq_mul_inv]]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        norm_num
      have hB2_1 : Pξ.expect (fun y => ((badB2Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
          4000 * (L_max n : ℝ) ^ 6 * ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
        calc Pξ.expect (fun y => ((badB2Set D w y).card : ℝ))
            ≤ 4 * (L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := hB2
          _ = 4000 * (L_max n : ℝ) ^ 6 * ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) *
                ((1 / 1000 : ℝ) * sm) := by ring
      calc Pξ.expect (fun y => ((badB2Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm)
          ≤ 4000 * (L_max n : ℝ) ^ 6 * ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := hB2_1
        _ ≤ 4000 * (L_max n : ℝ) ^ 6 *
              (((3 / 2 : ℝ) * (L_max n : ℝ) ^ 3) * (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) / (n : ℝ)) := by
            gcongr
        _ = 12000 * (L_max n : ℝ) ^ 9 * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ)) := by ring
        _ ≤ 12000 * ((1 / 200 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8)) *
              ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ)) := by gcongr
        _ = 60 * ((n : ℝ) ^ ((3 : ℝ) / 8) * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ))) := by ring
        _ = 60 * ((n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by rw [hrpow_b2]
        _ ≤ 60 * ((1 / 6000000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hinvq (Real.rpow_nonneg hn_nn _)
        _ = (1 / 100000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by ring
    have hsplit : Pξ.prob Erare ≤
        Pξ.expect (fun y => ((badASet D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) +
        Pξ.expect (fun y => ((badB1Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) +
        Pξ.expect (fun y => ((badB2Set D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) := by
      have h0 := le_trans hmono hmk
      rw [hexp_sum, add_div, add_div] at h0
      exact h0
    have hn_rpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 8) := Real.rpow_nonneg hn_nn _
    linarith only [hsplit, hA_div, hB1_div, hB2_div, hL6K_sm_div_n, hn_rpow_nn]
  -- Bound 2: Pξ.prob Erep ≤ (1 / 5000) * n^(-1/8)
  have hP_rep : Pξ.prob Erep ≤ (1 / 5000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hmk := Pξ.markov (f := fun y => ((badRepSet D w y).card : ℝ))
      (fun _ => by positivity) (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)
    have hmono : Pξ.prob Erep ≤ Pξ.prob (fun y => (1 / 1000 : ℝ) * sm ≤ ((badRepSet D w y).card : ℝ)) :=
      Pξ.prob_mono (fun y hy => le_of_lt (by simpa [Erep] using hy))
    have hRep := badRepSet_expect_le hadm D w
    have hL5_le_L6 : (L_max n : ℝ) ^ 5 ≤ (1 / 1000 : ℝ) * (L_max n : ℝ) ^ 6 := by
      have h1 : (1000 : ℝ) * (L_max n : ℝ) ^ 5 ≤ (L_max n : ℝ) * (L_max n : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_right hLmax_ge (by positivity)
      have h2 : (L_max n : ℝ) * (L_max n : ℝ) ^ 5 = (L_max n : ℝ) ^ 6 := by ring
      linarith only [h1, h2]
    have hdiv : Pξ.expect (fun y => ((badRepSet D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        4 * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
      calc Pξ.expect (fun y => ((badRepSet D w y).card : ℝ))
          ≤ 4 * (L_max n : ℝ) ^ 5 * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := hRep
        _ ≤ 4 * ((1 / 1000 : ℝ) * (L_max n : ℝ) ^ 6) * sm ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
            gcongr
        _ = 4 * ((L_max n : ℝ) ^ 6 * sm * ((K_pre n : ℝ) / (n : ℝ))) *
              ((1 / 1000 : ℝ) * sm) := by ring
    have hn_rpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 : ℝ) / 8) := Real.rpow_nonneg hn_nn _
    linarith only [hmono, hmk, hdiv, hL6K_sm_div_n, hn_rpow_nn]
  -- Bound 3: Pξ.prob Ehigh ≤ (1 / 5000) * n^(-1/8)
  have hP_high : Pξ.prob Ehigh ≤ (1 / 5000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have hmk := Pξ.markov (f := fun y => ((badHighSet D w y).card : ℝ))
      (fun _ => by positivity) (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)
    have hmono : Pξ.prob Ehigh ≤ Pξ.prob (fun y => (1 / 1000 : ℝ) * sm ≤ ((badHighSet D w y).card : ℝ)) :=
      Pξ.prob_mono (fun y hy => le_of_lt (by simpa [Ehigh] using hy))
    have hHigh := badHighSet_expect_le hadm D w
    have hdiv : Pξ.expect (fun y => ((badHighSet D w y).card : ℝ)) / ((1 / 1000 : ℝ) * sm) ≤
        2800 * (L_max n : ℝ) ^ 3 * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * sm)]
      calc Pξ.expect (fun y => ((badHighSet D w y).card : ℝ))
          ≤ (28 / 10 : ℝ) * (L_max n : ℝ) ^ 3 * sm * (n : ℝ) ^ (-(7 : ℝ) / 20) := hHigh
        _ = 2800 * (L_max n : ℝ) ^ 3 * (n : ℝ) ^ (-(7 : ℝ) / 20) * ((1 / 1000 : ℝ) * sm) := by ring
    have hL3 : (L_max n : ℝ) ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := L_max_cube_le_n_rpow_eighth hadm.1
    have h50 : (2 : ℝ) ^ (50 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := two_pow_50_le_n_rpow_one_tenth hadm.1
    have hinv10 : (n : ℝ) ^ (-(1 : ℝ) / 10) ≤ (1 / 14000000 : ℝ) := by
      rw [show (-(1 : ℝ) / 10) = -((1 : ℝ) / 10) by ring, Real.rpow_neg hn_nn]
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num)]
      exact le_trans (by norm_num) h50
    have hrpow_high : (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(7 : ℝ) / 20) =
        (n : ℝ) ^ (-(1 : ℝ) / 10) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      norm_num
    calc Pξ.prob Ehigh
        ≤ 2800 * (L_max n : ℝ) ^ 3 * (n : ℝ) ^ (-(7 : ℝ) / 20) := le_trans (le_trans hmono hmk) hdiv
      _ ≤ 2800 * (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by gcongr
      _ = 2800 * ((n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(7 : ℝ) / 20)) := by ring
      _ = 2800 * ((n : ℝ) ^ (-(1 : ℝ) / 10) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by rw [hrpow_high]
      _ ≤ 2800 * ((1 / 14000000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hinv10 (Real.rpow_nonneg hn_nn _)
      _ = (1 / 5000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by ring
  -- Bound 4: Pξ.prob EsupHi ≤ (1 / 10000) * n^(-1/8)
  have hP_hi : Pξ.prob EsupHi ≤ (1 / 10000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have h := supermartingale_union_prob_le hadm D (c := (6 / 10000 : ℝ)) (by norm_num)
      (fun τ y => tapeRraw D w τ y - (275 / 1000 : ℝ) * tapeND D w τ y)
      (fun τ => supermartingale_upper_mgf_le_one hadm D w τ)
    refine le_trans (Pξ.prob_mono (fun y ⟨τ, hτ⟩ => ⟨τ, ?_⟩)) h
    linarith only [hτ]
  -- Bound 5: Pξ.prob EsupLo ≤ (1 / 10000) * n^(-1/8)
  have hP_lo : Pξ.prob EsupLo ≤ (1 / 10000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    have h := supermartingale_union_prob_le hadm D (c := (12 / 100000 : ℝ)) (by norm_num)
      (fun τ y => (215 / 1000 : ℝ) * tapeND D w τ y - tapeRraw D w τ y)
      (fun τ => supermartingale_lower_mgf_le_one hadm D w τ)
    refine le_trans (Pξ.prob_mono (fun y ⟨τ, hτ⟩ => ⟨τ, ?_⟩)) h
    linarith only [hτ]
  -- Combine all 5 bounds
  linarith only [hlift, htransfer, hP_rare, hP_rep, hP_high, hP_hi, hP_lo]

/-- Under `localExtProb D`, `goodTildeBlock` fails with probability at most `0.004`. -/
theorem step1_goodTildeBlock_prob_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    (localExtProb D).prob (fun z =>
      ¬ goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) ≤
      (4 / 1000 : ℝ) := by
  classical
  have hrn := clean_rn_transfer hadm D (fun w Y_t => ¬ goodTildeBlock D w Y_t)
  have hind : (localIndProb D).prob (fun p => ¬ goodTildeBlock D p.1 p.2) ≤
      (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
    let Pw := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one
      (macroBlockLen n δ₀ (m.1 + 1))
    let PY := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
    have hbridge : (localIndProb D).prob (fun p => ¬ goodTildeBlock D p.1 p.2) =
        (Pw.prod PY).expect (fun p => if ¬ goodTildeBlock D p.1 p.2 then (1 : ℝ) else 0) := by
      rw [FinProb.prob_eq_expect_indicator]
      unfold localIndProb FinProb.expect FinProb.prod
      apply Finset.sum_congr rfl; intro p _
      by_cases h : goodTildeBlock D p.1 p.2 <;> simp [h, Pw, PY]
    rw [hbridge]
    unfold FinProb.expect FinProb.prod
    dsimp only
    rw [Fintype.sum_prod_type]
    calc ∑ w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool,
            ∑ Y_t : D.R_fresh → Fin n,
              Pw.weight w * PY.weight Y_t * (if ¬ goodTildeBlock D w Y_t then (1 : ℝ) else 0)
        = ∑ w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool,
            Pw.weight w * PY.prob (fun Y_t => ¬ goodTildeBlock D w Y_t) := by
          apply Finset.sum_congr rfl; intro w _
          rw [FinProb.prob_eq_expect_indicator, FinProb.expect, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro Y_t _; ring
      _ ≤ ∑ w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool,
            Pw.weight w * ((1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
          apply Finset.sum_le_sum; intro w _
          exact mul_le_mul_of_nonneg_left (fixed_word_goodTildeBlock_fail_prob_le hadm D w) (Pw.nonneg w)
      _ = (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
          rw [← Finset.sum_mul, Pw.sum_one, one_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hcancel : (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 8) = 1 := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hmul : 2 * (n : ℝ) ^ ((1 : ℝ) / 8) * (localIndProb D).prob (fun p => ¬ goodTildeBlock D p.1 p.2) ≤
      (2 / 1000 : ℝ) := by
    calc 2 * (n : ℝ) ^ ((1 : ℝ) / 8) * (localIndProb D).prob (fun p => ¬ goodTildeBlock D p.1 p.2)
        ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 8) * ((1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
          apply mul_le_mul_of_nonneg_left hind (by positivity)
      _ = (2 / 1000 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by ring
      _ = (2 / 1000 : ℝ) := by rw [hcancel, mul_one]
  linarith only [hrn, hmul]

/-- Proposition 6.4 Step 1 expectation bound: for every `t < L`,
`E_{localProb D}[|F_fresh^rem(t)|] ≤ 0.58 s_m`. -/
theorem step1_Ffresh_rem_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t : ℕ) (ht : t < macroBlockLen n δ₀ (m.1 + 1)) :
    (localProb D).expect (fun z =>
      ((freshRemAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
        (localWord D z.1 z.2) t).card : ℝ)) ≤
      (58 / 100 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let sm := sEpoch n δ₀ (m.1 + 1)
  let f : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) → ℝ := fun z =>
    ((freshRemAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
      (localWord D z.1 z.2) t).card : ℝ)
  let G : (((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) × (D.R_fresh → Fin n)) → Prop :=
    fun z => goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)
  have hlift : (localProb D).expect f = (localExtProb D).expect (fun z => f z.1) := by
    unfold localExtProb
    have h := FinProb.expect_prod_eq_mul (localProb D)
      (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))) f (fun _ => 1)
    simpa [FinProb.expect_const] using h.symm
  have hL_le : (L : ℝ) ≤ (L_max n : ℝ) := by
    exact_mod_cast le_trans (macroBlockLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
  have h5BL3 : (5 * (B_macro n : ℝ) * (L : ℝ) ^ 3) ≤ (1 / 10000 : ℝ) * sm := by
    have h1 : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have h3 : 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 ≤ 5 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by gcongr
    have hnn : 0 ≤ (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by positivity
    linarith only [h1, h2, h3, hnn]
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have := hadm.2.1; positivity
  have hpt : ∀ z, f z.1 ≤ (5701 / 10000 : ℝ) * sm + (2 * sm) * (if ¬ G z then (1 : ℝ) else 0) := by
    intro z
    by_cases hG : G z
    · simp only [hG, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
      have hdiff := (local_vs_tilde_diff hadm D z.1.1 z.2 z.1.2).2.2.2.1 t ht
      have hdiffR : f z.1 ≤
          ((freshRemAt (patchDFA D.A₀ D.R_fresh (tildeY D z.1.1 z.2 z.1.2)) D.χ₀ D.S₀ D.U_old
            (localWord D z.1.1 z.1.2) t).card : ℝ) + 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
        dsimp only [f]
        exact_mod_cast hdiff
      have hg1 := hG.1 t ht
      rw [list_ofFn_localWordFn] at hg1
      linarith only [hdiffR, hg1, h5BL3]
    · simp only [hG, not_false_eq_true, ↓reduceIte, mul_one]
      have hsub1 : freshRemAt (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old (localWord D z.1.1 z.1.2) t ⊆
          detStateAt (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old (localWord D z.1.1 z.1.2) t :=
        Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)
      have hcard_le : f z.1 ≤ (D.S₀.card : ℝ) := by
        dsimp only [f]
        exact_mod_cast le_trans (Finset.card_le_card hsub1)
          (detRun_S_card_le (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old _)
      have hS0 : (D.S₀.card : ℝ) ≤ 2 * sm := D.hS0
      linarith only [hcard_le, hS0, hsm_nn]
  have hprob := step1_goodTildeBlock_prob_le hadm D
  calc (localProb D).expect f
      = (localExtProb D).expect (fun z => f z.1) := hlift
    _ ≤ (localExtProb D).expect (fun z =>
          (5701 / 10000 : ℝ) * sm + (2 * sm) * (if ¬ G z then (1 : ℝ) else 0)) :=
        FinProb.expect_mono _ hpt
    _ = (5701 / 10000 : ℝ) * sm +
          (2 * sm) * (localExtProb D).prob (fun z => ¬ G z) := by
        rw [FinProb.expect_add, FinProb.expect_const, FinProb.expect_const_mul,
          FinProb.prob_eq_expect_indicator]
        congr 1; congr 1
        unfold FinProb.expect
        apply Finset.sum_congr rfl; intro z _
        by_cases h : G z <;> simp [h]
    _ ≤ (5701 / 10000 : ℝ) * sm + (2 * sm) * (4 / 1000 : ℝ) := by
        gcongr
    _ ≤ (58 / 100 : ℝ) * sm := by linarith only [hsm_nn]

end SzykulaAvgReset
