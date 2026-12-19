module

public import Phase2Step1Base

@[expose] public section

/-!
# Phase2Step1BadSets: Proposition 6.4 Step 1 — Bad-Tuple Expectations & Deterministic Domination

Bounds expectations of `badASet`, `badB1Set`, `badB2Set`, `badRepSet`, `badHighSet` under the
independent uniform tape law, and dominates `rareHopEndStates` and `freshBlueHitDeltaU` by
`badASet + badB1Set + badB2Set`.
-/

namespace SzykulaAvgReset.Step1

open Finset BigOperators

private lemma macroBlockLen_succ_le_L_max {n : ℕ} {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) (m : Fin (M_epochs n)) :
    macroBlockLen n δ₀ (m.1 + 1) + 1 ≤ L_max n := by
  have hsub := macroBlockLen_le_L_max_sub_one hadm (show m.1 + 1 ≤ M_epochs n by omega)
  have hL : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hL1 : 1 ≤ L_max n := by
    have : (1 : ℝ) ≤ (L_max n : ℝ) := by linarith
    exact_mod_cast this
  omega

private lemma prob_of_forall_not {Ω : Type*} [Fintype Ω] (P : FinProb Ω)
    {E : Ω → Prop} (hE : ∀ ω, ¬ E ω) : P.prob E = 0 := by
  classical
  rw [FinProb.prob_eq_expect_indicator]
  simp [FinProb.expect, hE]

private lemma sEpoch_nonneg_of_data {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) :
    0 ≤ sEpoch n δ₀ (m.1 + 1) := by
  have h0 : (0 : ℝ) ≤ (D.S₀.card : ℝ) := Nat.cast_nonneg _
  linarith [D.hS0]

lemma badASet_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    (FinProb.pi (fun _ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) =>
      FinProb.uniform (Ω := Fin n))).expect (fun y => ((badASet D w y).card : ℝ)) ≤
      4 * (L_max n : ℝ) ^ 4 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
  classical
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let P := FinProb.pi (fun _ : Fin (L * D.S₀.card) => FinProb.uniform (Ω := Fin n))
  let wL := List.ofFn w
  change P.expect (fun y => ((badASet D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hterm : ∀ p : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × D.S₀,
      P.prob (fun y => p ∈ badASet D w y) ≤ (K_pre n : ℝ) / (n : ℝ) := by
    rintro ⟨i, s, τ, t_a, x₀⟩
    by_cases hcond : s.1 < τ.1 ∧ t_a.1 < τ.1
    · let S : Finset (Fin n) := Finset.univ.filter (fun x =>
        survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s.1 + 1) τ.1) x ∧
        applyWord D.A₀ (subword wL (s.1 + 1) τ.1) x = applyWord D.A₀ (wL.take t_a.1) x₀.1)
      have heq : P.prob (fun y => (i, s, τ, t_a, x₀) ∈ badASet D w y) =
          P.prob (fun y => y i ∈ S) := by
        congr 1; ext y
        simp only [badASet, S, wL, Finset.mem_filter, Finset.mem_univ, true_and, hcond.1, hcond.2]
      rw [heq, uniform_pi_coord_prob]
      have hlen : (subword wL (s.1 + 1) τ.1).length ≤ L := by
        have := subword_length_le wL (s.1 + 1) τ.1
        simpa [wL, List.length_ofFn] using this
      have hcard : S.card ≤ K_pre n := by
        convert eventEpre_any_len hadm D (applyWord D.A₀ (wL.take t_a.1) x₀.1)
          (subword wL (s.1 + 1) τ.1) hlen using 1
      have hcardR : (S.card : ℝ) ≤ (K_pre n : ℝ) := Nat.cast_le.mpr hcard
      gcongr
    · have hzero : P.prob (fun y => (i, s, τ, t_a, x₀) ∈ badASet D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badASet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × D.S₀,
      P.prob (fun y => p ∈ badASet D w y) ≤
      ∑ _p : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × D.S₀,
        ((K_pre n : ℝ) / (n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast macroBlockLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.S₀.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.hS0
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hK : 0 ≤ (K_pre n : ℝ) / (n : ℝ) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  calc ((L : ℝ) * (D.S₀.card : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) * ((L : ℝ) * (D.S₀.card : ℝ))))) *
          ((K_pre n : ℝ) / (n : ℝ))
      = (L : ℝ) ^ 3 * ((L : ℝ) + 1) * (D.S₀.card : ℝ) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring
    _ ≤ (L_max n : ℝ) ^ 3 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) ^ 2 *
          ((K_pre n : ℝ) / (n : ℝ)) := by gcongr
    _ = 4 * (L_max n : ℝ) ^ 4 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring

lemma badB1Set_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    (FinProb.pi (fun _ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) =>
      FinProb.uniform (Ω := Fin n))).expect (fun y => ((badB1Set D w y).card : ℝ)) ≤
      4 * (L_max n : ℝ) ^ 6 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
  classical
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let P := FinProb.pi (fun _ : Fin (L * D.S₀.card) => FinProb.uniform (Ω := Fin n))
  let wL := List.ofFn w
  change P.expect (fun y => ((badB1Set D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hterm : ∀ p : Fin (L * D.S₀.card) × Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
      P.prob (fun y => p ∈ badB1Set D w y) ≤ (K_pre n : ℝ) / (n : ℝ) := by
    rintro ⟨i, j, s, τ, s_a, t_a⟩
    by_cases hcond : i ≠ j ∧ s.1 < τ.1 ∧ s_a.1 < t_a.1 ∧ t_a.1 < τ.1
    · let w₁ := subword wL (s.1 + 1) τ.1
      let w₂ := subword wL (s_a.1 + 1) t_a.1
      let R : Fin n → Fin n → Prop := fun a b =>
        survivesInBU D.A₀ D.χ₀ D.U_old w₁ a ∧
        survivesInBU D.A₀ D.χ₀ D.U_old w₂ b ∧
        applyWord D.A₀ w₁ a = applyWord D.A₀ w₂ b
      have heq : P.prob (fun y => (i, j, s, τ, s_a, t_a) ∈ badB1Set D w y) =
          P.prob (fun y => R (y i) (y j)) := by
        congr 1; ext y
        simp only [badB1Set, R, w₁, w₂, wL, Finset.mem_filter, Finset.mem_univ, true_and,
          hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, ne_eq, not_false_eq_true]
      rw [heq]
      apply uniform_pi_pair_prob_le hcond.1 R
      intro b
      have hlen : w₁.length ≤ L := by
        have := subword_length_le wL (s.1 + 1) τ.1
        simpa [w₁, wL, List.length_ofFn] using this
      refine le_trans (Finset.card_le_card ?_)
        (eventEpre_any_len hadm D (applyWord D.A₀ w₂ b) w₁ hlen)
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at ha ⊢
      exact ⟨ha.1, ha.2.2⟩
    · have hzero : P.prob (fun y => (i, j, s, τ, s_a, t_a) ∈ badB1Set D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badB1Set, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.S₀.card) × Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
      P.prob (fun y => p ∈ badB1Set D w y) ≤
      ∑ _p : Fin (L * D.S₀.card) × Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
        ((K_pre n : ℝ) / (n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast macroBlockLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.S₀.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.hS0
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hK : 0 ≤ (K_pre n : ℝ) / (n : ℝ) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc ((L : ℝ) * (D.S₀.card : ℝ) * ((L : ℝ) * (D.S₀.card : ℝ) *
          ((L : ℝ) * (((L : ℝ) + 1) * ((L : ℝ) * (L : ℝ)))))) * ((K_pre n : ℝ) / (n : ℝ))
      = (L : ℝ) ^ 5 * ((L : ℝ) + 1) * (D.S₀.card : ℝ) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring
    _ ≤ (L_max n : ℝ) ^ 5 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) ^ 2 *
          ((K_pre n : ℝ) / (n : ℝ)) := by gcongr
    _ = 4 * (L_max n : ℝ) ^ 6 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring

lemma badB2Set_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    (FinProb.pi (fun _ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) =>
      FinProb.uniform (Ω := Fin n))).expect (fun y => ((badB2Set D w y).card : ℝ)) ≤
      4 * (L_max n : ℝ) ^ 6 * sEpoch n δ₀ (m.1 + 1) *
        ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := by
  classical
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let P := FinProb.pi (fun _ : Fin (L * D.S₀.card) => FinProb.uniform (Ω := Fin n))
  let wL := List.ofFn w
  change P.expect (fun y => ((badB2Set D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hterm : ∀ p : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
      P.prob (fun y => p ∈ badB2Set D w y) ≤
        (2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ) := by
    rintro ⟨i, s, τ, s_a, t_a⟩
    let w₁ := subword wL (s.1 + 1) τ.1
    let w₂ := subword wL (s_a.1 + 1) t_a.1
    by_cases hcond : s.1 < τ.1 ∧ s_a.1 < t_a.1 ∧ t_a.1 < τ.1 ∧ w₁ ≠ w₂
    · let S : Finset (Fin n) := Finset.univ.filter (fun x =>
        survivesInBU D.A₀ D.χ₀ D.U_old w₁ x ∧
        survivesInBU D.A₀ D.χ₀ D.U_old w₂ x ∧
        applyWord D.A₀ w₁ x = applyWord D.A₀ w₂ x)
      have heq : P.prob (fun y => (i, s, τ, s_a, t_a) ∈ badB2Set D w y) =
          P.prob (fun y => y i ∈ S) := by
        congr 1; ext y
        simp only [badB2Set, S, w₁, w₂, wL, Finset.mem_filter, Finset.mem_univ, true_and,
          hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, ne_eq, not_false_eq_true]
      rw [heq, uniform_pi_coord_prob]
      have hlen1 : w₁.length ≤ L := by
        have := subword_length_le wL (s.1 + 1) τ.1
        simpa [w₁, wL, List.length_ofFn] using this
      have hlen2 : w₂.length ≤ L := by
        have := subword_length_le wL (s_a.1 + 1) t_a.1
        simpa [w₂, wL, List.length_ofFn] using this
      have hcard : S.card ≤ 2 * L_max n * K_pre n * c_cyc n := by
        convert D.hEcoll w₁ w₂ hcond.2.2.2 hlen1 hlen2 using 1
      have hcardR : (S.card : ℝ) ≤ 2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ) := by
        exact_mod_cast hcard
      gcongr
    · have hzero : P.prob (fun y => (i, s, τ, s_a, t_a) ∈ badB2Set D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badB2Set, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
      P.prob (fun y => p ∈ badB2Set D w y) ≤
      ∑ _p : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L,
        ((2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast macroBlockLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.S₀.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.hS0
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hK : 0 ≤ (2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc ((L : ℝ) * (D.S₀.card : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) * ((L : ℝ) * (L : ℝ))))) *
          ((2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ))
      = (L : ℝ) ^ 4 * ((L : ℝ) + 1) * (D.S₀.card : ℝ) *
          ((2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ)) := by ring
    _ ≤ (L_max n : ℝ) ^ 4 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) *
          ((2 * (L_max n : ℝ) * (K_pre n : ℝ) * (c_cyc n : ℝ)) / (n : ℝ)) := by gcongr
    _ = 4 * (L_max n : ℝ) ^ 6 * sEpoch n δ₀ (m.1 + 1) *
          ((K_pre n : ℝ) * (c_cyc n : ℝ) / (n : ℝ)) := by ring

lemma badRepSet_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    (FinProb.pi (fun _ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) =>
      FinProb.uniform (Ω := Fin n))).expect (fun y => ((badRepSet D w y).card : ℝ)) ≤
      4 * (L_max n : ℝ) ^ 5 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by
  classical
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let P := FinProb.pi (fun _ : Fin (L * D.S₀.card) => FinProb.uniform (Ω := Fin n))
  let wL := List.ofFn w
  change P.expect (fun y => ((badRepSet D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hterm : ∀ p : Fin (L * D.S₀.card) × Fin (L * D.S₀.card) × Fin L × Fin L × Fin (L + 1),
      P.prob (fun y => p ∈ badRepSet D w y) ≤ (K_pre n : ℝ) / (n : ℝ) := by
    rintro ⟨i, j, s₁, s₂, τ⟩
    by_cases hcond : i < j ∧ s₁.1 < τ.1 ∧ s₂.1 < τ.1
    · let w₁ := subword wL (s₁.1 + 1) τ.1
      let w₂ := subword wL (s₂.1 + 1) τ.1
      let R : Fin n → Fin n → Prop := fun a b =>
        a ∈ blueSafeStarts D.A₀ D.χ₀ w₁ ∧
        b ∈ blueSafeStarts D.A₀ D.χ₀ w₂ ∧
        applyWord D.A₀ w₁ a = applyWord D.A₀ w₂ b
      have heq : P.prob (fun y => (i, j, s₁, s₂, τ) ∈ badRepSet D w y) =
          P.prob (fun y => R (y i) (y j)) := by
        congr 1; ext y
        simp only [badRepSet, R, w₁, w₂, wL, Finset.mem_filter, Finset.mem_univ, true_and,
          hcond.1, hcond.2.1, hcond.2.2]
      rw [heq]
      apply uniform_pi_pair_prob_le (ne_of_lt hcond.1) R
      intro b
      have hlen : w₁.length ≤ L := by
        have := subword_length_le wL (s₁.1 + 1) τ.1
        simpa [w₁, wL, List.length_ofFn] using this
      refine le_trans (Finset.card_le_card ?_)
        (eventEpre_any_len hadm D (applyWord D.A₀ w₂ b) w₁ hlen)
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at ha ⊢
      have hblue : isBlueSafe D.A₀ D.χ₀ w₁ a := by
        simpa [blueSafeStarts] using ha.1
      exact ⟨isBlueSafe_imp_survivesInBU D.A₀ D.χ₀ D.U_old w₁ a hblue, ha.2.2⟩
    · have hzero : P.prob (fun y => (i, j, s₁, s₂, τ) ∈ badRepSet D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badRepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1, hy.2.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.S₀.card) × Fin (L * D.S₀.card) × Fin L × Fin L × Fin (L + 1),
      P.prob (fun y => p ∈ badRepSet D w y) ≤
      ∑ _p : Fin (L * D.S₀.card) × Fin (L * D.S₀.card) × Fin L × Fin L × Fin (L + 1),
        ((K_pre n : ℝ) / (n : ℝ)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast macroBlockLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.S₀.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.hS0
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hK : 0 ≤ (K_pre n : ℝ) / (n : ℝ) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc ((L : ℝ) * (D.S₀.card : ℝ) * ((L : ℝ) * (D.S₀.card : ℝ) *
          ((L : ℝ) * ((L : ℝ) * ((L : ℝ) + 1))))) * ((K_pre n : ℝ) / (n : ℝ))
      = (L : ℝ) ^ 4 * ((L : ℝ) + 1) * (D.S₀.card : ℝ) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring
    _ ≤ (L_max n : ℝ) ^ 4 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) ^ 2 *
          ((K_pre n : ℝ) / (n : ℝ)) := by gcongr
    _ = 4 * (L_max n : ℝ) ^ 5 * (sEpoch n δ₀ (m.1 + 1)) ^ 2 * ((K_pre n : ℝ) / (n : ℝ)) := by ring

lemma badHighSet_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    (FinProb.pi (fun _ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) =>
      FinProb.uniform (Ω := Fin n))).expect (fun y => ((badHighSet D w y).card : ℝ)) ≤
      (28 / 10 : ℝ) * (L_max n : ℝ) ^ 3 * sEpoch n δ₀ (m.1 + 1) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
  classical
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let P := FinProb.pi (fun _ : Fin (L * D.S₀.card) => FinProb.uniform (Ω := Fin n))
  let wL := List.ofFn w
  change P.expect (fun y => ((badHighSet D w y).card : ℝ)) ≤ _
  rw [expect_finset_card_eq_sum_prob]
  have hL_le : L ≤ L_max n := Nat.le_of_succ_le (macroBlockLen_succ_le_L_max hadm m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hterm : ∀ p : Fin (L * D.S₀.card) × Fin L × Fin (L + 1),
      P.prob (fun y => p ∈ badHighSet D w y) ≤ (14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
    rintro ⟨i, s, τ⟩
    let w₁ := subword wL (s.1 + 1) τ.1
    by_cases hcond : s.1 < τ.1 ∧ J0Param n ≤ w₁.count true
    · have heq : P.prob (fun y => (i, s, τ) ∈ badHighSet D w y) =
          P.prob (fun y => y i ∈ blueSafeStarts D.A₀ D.χ₀ w₁) := by
        congr 1; ext y
        simp only [badHighSet, w₁, wL, Finset.mem_filter, Finset.mem_univ, true_and,
          hcond.1, hcond.2]
      rw [heq, uniform_pi_coord_prob]
      have hlen : w₁.length ≤ L_max n := by
        have h1 : w₁.length ≤ L := by
          have := subword_length_le wL (s.1 + 1) τ.1
          simpa [w₁, wL, List.length_ofFn] using this
        exact le_trans h1 hL_le
      have hcard := blueSafeStarts_high_card_le hadm D w₁ hlen hcond.2
      calc ((blueSafeStarts D.A₀ D.χ₀ w₁).card : ℝ) / (n : ℝ)
          ≤ ((14 / 10 : ℝ) * (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20)) / (n : ℝ) := by gcongr
        _ = (14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
            have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
            field_simp [hn0]
    · have hzero : P.prob (fun y => (i, s, τ) ∈ badHighSet D w y) = 0 := by
        apply prob_of_forall_not
        intro y hy
        simp only [badHighSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact hcond ⟨hy.1, hy.2.1⟩
      rw [hzero]; positivity
  have hsum : ∑ p : Fin (L * D.S₀.card) × Fin L × Fin (L + 1),
      P.prob (fun y => p ∈ badHighSet D w y) ≤
      ∑ _p : Fin (L * D.S₀.card) × Fin L × Fin (L + 1),
        ((14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20)) :=
    Finset.sum_le_sum (fun p _ => hterm p)
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL1 : (L : ℝ) + 1 ≤ (L_max n : ℝ) := by
    exact_mod_cast macroBlockLen_succ_le_L_max hadm m
  have hL : (L : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hS0 : (D.S₀.card : ℝ) ≤ 2 * sEpoch n δ₀ (m.1 + 1) := D.hS0
  have hsm : 0 ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_nonneg_of_data D
  have hpow : 0 ≤ (14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc ((L : ℝ) * (D.S₀.card : ℝ) * ((L : ℝ) * ((L : ℝ) + 1))) *
          ((14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20))
      = (L : ℝ) ^ 2 * ((L : ℝ) + 1) * (D.S₀.card : ℝ) *
          ((14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20)) := by ring
    _ ≤ (L_max n : ℝ) ^ 2 * (L_max n : ℝ) * (2 * sEpoch n δ₀ (m.1 + 1)) *
          ((14 / 10 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20)) := by gcongr
    _ = (28 / 10 : ℝ) * (L_max n : ℝ) ^ 3 * sEpoch n δ₀ (m.1 + 1) *
          (n : ℝ) ^ (-(7 : ℝ) / 20) := by ring


lemma rareHopEndStates_card_le_bad {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : D.R_fresh → Fin n) (ξ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n)
    {τ : ℕ} (hτ : τ ≤ macroBlockLen n δ₀ (m.1 + 1)) :
    let y := tapeOf D w Y_t ξ
    let A_t := patchDFA D.A₀ D.R_fresh Y_t
    let wL := List.ofFn w
    (rareHopEndStates A_t D.χ₀ D.S₀ D.U_old wL τ).card ≤
      (badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card := by
  classical
  have _ := hτ
  dsimp only
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let y := tapeOf D w Y_t ξ
  let A_t := patchDFA D.A₀ D.R_fresh Y_t
  let wL := List.ofFn w
  have hwL_len : wL.length = L := List.length_ofFn
  let fA : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × D.S₀ → Fin n :=
    fun p => applyWord A_t ((wL.drop p.2.2.1.1).take (τ - p.2.2.1.1))
      (applyWord D.A₀ (subword wL (p.2.1.1 + 1) p.2.2.1.1) (y p.1))
  let fB1 : Fin (L * D.S₀.card) × Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L → Fin n :=
    fun p => applyWord A_t ((wL.drop p.2.2.2.1.1).take (τ - p.2.2.2.1.1))
      (applyWord D.A₀ (subword wL (p.2.2.1.1 + 1) p.2.2.2.1.1) (y p.1))
  let fB2 : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L → Fin n :=
    fun p => applyWord A_t ((wL.drop p.2.2.1.1).take (τ - p.2.2.1.1))
      (applyWord D.A₀ (subword wL (p.2.1.1 + 1) p.2.2.1.1) (y p.1))
  have hsub : rareHopEndStates A_t D.χ₀ D.S₀ D.U_old wL τ ⊆
      (badASet D w y).image fA ∪ (badB1Set D w y).image fB1 ∪ (badB2Set D w y).image fB2 := by
    intro z hz
    simp only [rareHopEndStates, Finset.mem_filter] at hz
    obtain ⟨_, s, t, u, v, htτ, ⟨hhop, hnecho⟩, hzv⟩ := hz
    obtain ⟨hst, htL, hws, hwt, huS, huRev, hsurv_At, happ_At, hvRev⟩ := hhop
    have htL' : t < L := by omega
    have hsL : s < L := lt_trans hst htL'
    -- Trace `u` to its active tape index `i`
    obtain ⟨s_u, hsu_lt, hwsu, huF⟩ :=
      (mem_detRevAt_sdiff_iff A_t D.χ₀ D.S₀ D.U_old wL (s + 1) u).mp huRev
    have hsu_L : s_u < L := by omega
    obtain ⟨i, uR, huR_eq, hi_act, _, hyi⟩ :=
      tapeOf_exists_active_of_fresh D w Y_t ξ hsu_L hwsu huF
    change y i = A_t true u at hyi
    have hcongr := survivesInBU_patchDFA_congr D Y_t (subword wL (s + 1) t) (A_t true u)
    have hsurv_A0 : survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s + 1) t) (y i) := by
      rw [hyi]; exact hcongr.1.mp hsurv_At
    have happ_A0 : applyWord D.A₀ (subword wL (s + 1) t) (y i) = v := by
      rw [hyi]; exact (hcongr.2 (hcongr.1.mp hsurv_At)).symm.trans happ_At
    -- Decompose `v ∈ ΔU(t)` via `reveal_origin_decomp`
    obtain ⟨hta_lt, hdecomp⟩ := reveal_origin_decomp D w Y_t (le_of_lt htL') hvRev
    set t_a := detRevTime A_t D.χ₀ D.S₀ D.U_old wL v
    have hta_L : t_a < L := lt_trans hta_lt htL'
    rcases hdecomp with ⟨x₀, hx₀, _, happ_x₀⟩ | ⟨s_a, hsa_lt, hwsa, u', hu'S, hu'Rev, hsurv_u', happ_u'⟩
    · -- Case A
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(i, ⟨s, hsL⟩, ⟨t, Nat.lt_succ_of_le (le_of_lt htL')⟩, ⟨t_a, hta_L⟩, ⟨x₀, hx₀⟩), ?_, ?_⟩
      · simp only [badASet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hst, hta_lt, hsurv_A0, happ_A0.trans happ_x₀.symm⟩
      · dsimp only [fA]
        rw [happ_A0]; exact hzv
    · -- Case B: trace `u'` to its active tape index `j`
      have hsa_L : s_a < L := lt_trans hsa_lt hta_L
      obtain ⟨s_u', hsu'_lt, hwsu', hu'F⟩ :=
        (mem_detRevAt_sdiff_iff A_t D.χ₀ D.S₀ D.U_old wL (s_a + 1) u').mp hu'Rev
      have hsu'_L : s_u' < L := by omega
      obtain ⟨j, u'R, hu'R_eq, hj_act, _, hyj⟩ :=
        tapeOf_exists_active_of_fresh D w Y_t ξ hsu'_L hwsu' hu'F
      change y j = A_t true u' at hyj
      by_cases hij : i = j
      · -- Case B2 (`i = j`, so `u = u'`, and `¬ isEcho4b` forces distinct subwords)
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        have hu_eq : u = u' := by
          subst hij
          have hsome : some uR = some u'R := hi_act.symm.trans hj_act
          have hR := Option.some.inj hsome
          exact huR_eq.symm.trans ((congrArg Subtype.val hR).trans hu'R_eq)
        have hne_word : subword wL (s + 1) t ≠ subword wL (s_a + 1) t_a := by
          intro hweq
          apply hnecho
          refine ⟨s_a, hsa_lt, hwsa, hu_eq ▸ hu'S, hu_eq ▸ hu'Rev, ?_, ?_, hweq.symm⟩
          · have hc' := survivesInBU_patchDFA_congr D Y_t (subword wL (s_a + 1) t_a) (A_t true u')
            rw [hu_eq]
            exact hc'.1.mpr hsurv_u'
          · have hc' := survivesInBU_patchDFA_congr D Y_t (subword wL (s_a + 1) t_a) (A_t true u')
            rw [hu_eq]
            exact (hc'.2 hsurv_u').trans happ_u'
        refine ⟨(i, ⟨s, hsL⟩, ⟨t, Nat.lt_succ_of_le (le_of_lt htL')⟩, ⟨s_a, hsa_L⟩, ⟨t_a, hta_L⟩), ?_, ?_⟩
        · simp only [badB2Set, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hst, hsa_lt, hta_lt, hne_word, hsurv_A0, ?_, ?_⟩
          · rw [hij, hyj]; exact hsurv_u'
          · calc applyWord D.A₀ (subword wL (s + 1) t) (y i)
                = v := happ_A0
              _ = applyWord D.A₀ (subword wL (s_a + 1) t_a) (A_t true u') := happ_u'.symm
              _ = applyWord D.A₀ (subword wL (s_a + 1) t_a) (y i) := by rw [hij, hyj]
        · dsimp only [fB2]
          rw [happ_A0]; exact hzv
      · -- Case B1 (`i ≠ j`)
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨(i, j, ⟨s, hsL⟩, ⟨t, Nat.lt_succ_of_le (le_of_lt htL')⟩, ⟨s_a, hsa_L⟩, ⟨t_a, hta_L⟩), ?_, ?_⟩
        · simp only [badB1Set, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hij, hst, hsa_lt, hta_lt, hsurv_A0, ?_, ?_⟩
          · rw [hyj]; exact hsurv_u'
          · rw [hyj]; exact happ_A0.trans happ_u'.symm
        · dsimp only [fB1]
          rw [happ_A0]; exact hzv
  calc (rareHopEndStates A_t D.χ₀ D.S₀ D.U_old wL τ).card
      ≤ ((badASet D w y).image fA ∪ (badB1Set D w y).image fB1 ∪ (badB2Set D w y).image fB2).card :=
        Finset.card_le_card hsub
    _ ≤ ((badASet D w y).image fA ∪ (badB1Set D w y).image fB1).card +
          ((badB2Set D w y).image fB2).card := Finset.card_union_le _ _
    _ ≤ ((badASet D w y).image fA).card + ((badB1Set D w y).image fB1).card +
          ((badB2Set D w y).image fB2).card := by
        have := Finset.card_union_le ((badASet D w y).image fA) ((badB1Set D w y).image fB1)
        omega
    _ ≤ (badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card := by
        have h1 := Finset.card_image_le (f := fA) (s := badASet D w y)
        have h2 := Finset.card_image_le (f := fB1) (s := badB1Set D w y)
        have h3 := Finset.card_image_le (f := fB2) (s := badB2Set D w y)
        omega

lemma freshBlueHitDeltaU_card_le_bad {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : D.R_fresh → Fin n) (ξ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n)
    {τ : ℕ} (hτ : τ ≤ macroBlockLen n δ₀ (m.1 + 1)) :
    let y := tapeOf D w Y_t ξ
    let A_t := patchDFA D.A₀ D.R_fresh Y_t
    let wL := List.ofFn w
    (freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old wL τ).card ≤
      (badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card := by
  classical
  dsimp only
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let y := tapeOf D w Y_t ξ
  let A_t := patchDFA D.A₀ D.R_fresh Y_t
  let wL := List.ofFn w
  have hwL_len : wL.length = L := List.length_ofFn
  let gA : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × D.S₀ → Fin n :=
    fun p => applyWord D.A₀ (subword wL (p.2.1.1 + 1) p.2.2.1.1) (y p.1)
  let gB1 : Fin (L * D.S₀.card) × Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L → Fin n :=
    fun p => applyWord D.A₀ (subword wL (p.2.2.1.1 + 1) p.2.2.2.1.1) (y p.1)
  let gB2 : Fin (L * D.S₀.card) × Fin L × Fin (L + 1) × Fin L × Fin L → Fin n :=
    fun p => applyWord D.A₀ (subword wL (p.2.1.1 + 1) p.2.2.1.1) (y p.1)
  have hsub : freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old wL τ ⊆
      (badASet D w y).image gA ∪ (badB1Set D w y).image gB1 ∪ (badB2Set D w y).image gB2 := by
    intro v hv
    simp only [freshBlueHitDeltaU, freshBirthBlue, Finset.mem_filter] at hv
    obtain ⟨⟨_, s, hsτ, hws, u, huF, hblue, happ_At⟩, hvRev⟩ := hv
    have hsL : s < L := lt_of_lt_of_le hsτ hτ
    -- Trace `u` to its active tape index `i` (with `(tapeState y i).t = s`)
    obtain ⟨i, uR, _, _, hi_t, hyi⟩ :=
      tapeOf_exists_active_of_fresh D w Y_t ξ hsL hws huF
    change y i = A_t true u at hyi
    have hsurv_At : survivesInBU A_t D.χ₀ D.U_old (subword wL (s + 1) τ) (A_t true u) :=
      isBlueSafe_imp_survivesInBU A_t D.χ₀ D.U_old _ _
        ((survivesInBlue_iff_isBlueSafe A_t D.χ₀ _ _).mp hblue)
    have hcongr := survivesInBU_patchDFA_congr D Y_t (subword wL (s + 1) τ) (A_t true u)
    have hsurv_A0 : survivesInBU D.A₀ D.χ₀ D.U_old (subword wL (s + 1) τ) (y i) := by
      rw [hyi]; exact hcongr.1.mp hsurv_At
    have happ_A0 : applyWord D.A₀ (subword wL (s + 1) τ) (y i) = v := by
      rw [hyi]; exact (hcongr.2 (hcongr.1.mp hsurv_At)).symm.trans happ_At
    -- Decompose `v ∈ ΔU(τ)` via `reveal_origin_decomp`
    obtain ⟨hta_lt, hdecomp⟩ := reveal_origin_decomp D w Y_t hτ hvRev
    set t_a := detRevTime A_t D.χ₀ D.S₀ D.U_old wL v
    have hta_L : t_a < L := lt_of_lt_of_le hta_lt hτ
    rcases hdecomp with ⟨x₀, hx₀, _, happ_x₀⟩ | ⟨s_a, hsa_lt, _, u', _, hu'Rev, hsurv_u', happ_u'⟩
    · -- Case A
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨(i, ⟨s, hsL⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩, ⟨t_a, hta_L⟩, ⟨x₀, hx₀⟩), ?_, ?_⟩
      · simp only [badASet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hsτ, hta_lt, hsurv_A0, happ_A0.trans happ_x₀.symm⟩
      · exact happ_A0
    · -- Case B: trace `u'` to its active tape index `j`
      have hsa_L : s_a < L := lt_trans hsa_lt hta_L
      obtain ⟨s_u', hsu'_lt, hwsu', hu'F⟩ :=
        (mem_detRevAt_sdiff_iff A_t D.χ₀ D.S₀ D.U_old wL (s_a + 1) u').mp hu'Rev
      have hsu'_L : s_u' < L := by omega
      obtain ⟨j, u'R, _, _, hj_t, hyj⟩ :=
        tapeOf_exists_active_of_fresh D w Y_t ξ hsu'_L hwsu' hu'F
      change y j = A_t true u' at hyj
      by_cases hij : i = j
      · -- Case B2 (`i = j`, so `s = s_u' ≤ s_a < t_a < τ`, forcing strictly longer subword)
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        have hs_le_sa : s ≤ s_a := by
          subst hij
          have hteq : s = s_u' := hi_t.symm.trans hj_t
          omega
        have hne_word : subword wL (s + 1) τ ≠ subword wL (s_a + 1) t_a := by
          intro hweq
          have hlen1 := subword_length_eq wL (a := s + 1) (b := τ) (by omega)
          have hlen2 := subword_length_eq wL (a := s_a + 1) (b := t_a) (by omega)
          have hlen_eq : (subword wL (s + 1) τ).length = (subword wL (s_a + 1) t_a).length :=
            congrArg List.length hweq
          omega
        refine ⟨(i, ⟨s, hsL⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩, ⟨s_a, hsa_L⟩, ⟨t_a, hta_L⟩), ?_, ?_⟩
        · simp only [badB2Set, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hsτ, hsa_lt, hta_lt, hne_word, hsurv_A0, ?_, ?_⟩
          · rw [hij, hyj]; exact hsurv_u'
          · calc applyWord D.A₀ (subword wL (s + 1) τ) (y i)
                = v := happ_A0
              _ = applyWord D.A₀ (subword wL (s_a + 1) t_a) (A_t true u') := happ_u'.symm
              _ = applyWord D.A₀ (subword wL (s_a + 1) t_a) (y i) := by rw [hij, hyj]
        · exact happ_A0
      · -- Case B1 (`i ≠ j`)
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨(i, j, ⟨s, hsL⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩, ⟨s_a, hsa_L⟩, ⟨t_a, hta_L⟩), ?_, ?_⟩
        · simp only [badB1Set, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hij, hsτ, hsa_lt, hta_lt, hsurv_A0, ?_, ?_⟩
          · rw [hyj]; exact hsurv_u'
          · rw [hyj]; exact happ_A0.trans happ_u'.symm
        · exact happ_A0
  calc (freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old wL τ).card
      ≤ ((badASet D w y).image gA ∪ (badB1Set D w y).image gB1 ∪ (badB2Set D w y).image gB2).card :=
        Finset.card_le_card hsub
    _ ≤ ((badASet D w y).image gA ∪ (badB1Set D w y).image gB1).card +
          ((badB2Set D w y).image gB2).card := Finset.card_union_le _ _
    _ ≤ ((badASet D w y).image gA).card + ((badB1Set D w y).image gB1).card +
          ((badB2Set D w y).image gB2).card := by
        have := Finset.card_union_le ((badASet D w y).image gA) ((badB1Set D w y).image gB1)
        omega
    _ ≤ (badASet D w y).card + (badB1Set D w y).card + (badB2Set D w y).card := by
        have h1 := Finset.card_image_le (f := gA) (s := badASet D w y)
        have h2 := Finset.card_image_le (f := gB1) (s := badB1Set D w y)
        have h3 := Finset.card_image_le (f := gB2) (s := badB2Set D w y)
        omega


end SzykulaAvgReset.Step1
