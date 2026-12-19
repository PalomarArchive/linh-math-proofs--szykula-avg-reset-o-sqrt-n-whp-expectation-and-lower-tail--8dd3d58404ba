module

public import Phase2Prop64Defs
public import Phase2RN
public import Phase2Step1
public import Phase2Step2
public import Phase2Step3Base

@[expose] public section

/-!
# Phase2Step3: Proposition 6.4 Step 3 — Starvation Expectation Bound (`E[Y_q] ≤ 0.58 B_macro`)

Assembles Proposition 6.4(2) from `Phase2Step3Base`, `Phase2Step1`, and `Phase2Step2`:
- Section 1: `hitUoldEvent` and `muHitUold` bounds (`muHitUold_le_lt_Dnu`, `muHitUold_le_ge_Dnu`,
  `sum_muHitUold_le`).
- Section 2: Adaptation, `tPad`-split `firstFreshAt` tail expectation, and the bound
  `E[|A_fresh(τ) ∩ U_old|] ≤ 0.0144 s_m` for all `τ ∈ [L_macro, L]`.
- Section 3: Deterministic non-starvation on good events via `trajectory_cover_of_monotoneLagFree`
  and Markov / union bound yielding `step3_local_starvation_expect_le`.
-/

namespace SzykulaAvgReset

open Finset BigOperators Step3

/-! ## Section 1: `hitUoldEvent` & `muHitUold` Bounds -/

private lemma matMB_nonneg_s3 {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (x y : Fin n) :
    0 ≤ matMB A χ x y := by
  unfold matMB
  have h0 : 0 ≤ alphaTilt := alphaTilt_nonneg
  have h1 : 0 ≤ 1 - alphaTilt := sub_nonneg.mpr alphaTilt_le_one
  exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)

private lemma matPow_nonneg_s3 {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hM : ∀ x y, 0 ≤ M x y) : ∀ r x y, 0 ≤ matPow M r x y
  | 0, x, y => by simp [matPow]; split_ifs <;> norm_num
  | r + 1, x, y => by
      unfold matPow matMul
      exact Finset.sum_nonneg fun z _ => mul_nonneg (matPow_nonneg_s3 hM r x z) (hM z y)

private lemma rowSum_matMB_le_one {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (x : Fin n) :
    rowSum (matMB A χ) x ≤ 1 := by
  unfold rowSum matMB
  rw [Finset.sum_add_distrib]
  have h1 : ∑ y : Fin n, (if A false x = y then 1 - alphaTilt else 0) = 1 - alphaTilt := by
    simp
  have h2 : ∑ y : Fin n, (if χ x = true ∧ A true x = y then alphaTilt else 0) ≤ alphaTilt := by
    by_cases hχ : χ x = true
    · simp [hχ]
    · simp [hχ, alphaTilt_nonneg]
  linarith

/-- Event that a walk starting at `y` along `w_suf` stays strictly in Blue (`B`) and ends in `U_old`. -/
private def hitUoldEvent {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (y : Fin n) (w_suf : List Bool) : Prop :=
  survivesInBlue D.A₀ D.χ₀ w_suf y ∧ applyWord D.A₀ w_suf y ∈ D.U_old

/-- Uniform-start `d`-step probability of `hitUoldEvent D`. -/
private noncomputable def muHitUold {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) : ℝ :=
  open Classical in
  (FinProb.uniform (Ω := Fin n)).expect (fun y =>
    (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
      if hitUoldEvent D y (List.ofFn u) then (1 : ℝ) else 0))

private lemma wordDist_expect_hitUold {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) :
    ∀ (d : ℕ) (y : Fin n),
      open Classical in
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
        if hitUoldEvent D y (List.ofFn u) then (1 : ℝ) else 0) =
      ∑ z ∈ D.U_old, matPow (matMB D.A₀ D.χ₀) d y z
  | 0, y => by
      classical
      have hnil : ∀ u : Fin 0 → Bool, List.ofFn u = [] := fun u => by simp
      simp only [hnil, hitUoldEvent, survivesInBlue, survivesInBU, applyWord_nil, true_and,
        FinProb.expect_const, matPow, Finset.sum_ite_eq]
  | d + 1, y => by
      classical
      rw [wordDist_expect_cons]
      have hfalse : ∀ u : Fin d → Bool,
          hitUoldEvent D y (List.ofFn (Fin.cons false u)) ↔
            hitUoldEvent D (D.A₀ false y) (List.ofFn u) := by
        intro u
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hitUoldEvent,
          survivesInBlue, survivesInBU, Bool.false_eq_true, IsEmpty.forall_iff, true_and,
          applyWord, List.foldl_cons]
      have htrue : ∀ u : Fin d → Bool,
          hitUoldEvent D y (List.ofFn (Fin.cons true u)) ↔
            D.χ₀ y = true ∧ hitUoldEvent D (D.A₀ true y) (List.ofFn u) := by
        intro u
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hitUoldEvent,
          survivesInBlue, survivesInBU, Finset.notMem_empty, or_false, true_implies,
          applyWord, List.foldl_cons, and_assoc]
      simp_rw [hfalse, htrue]
      rw [wordDist_expect_hitUold D d (D.A₀ false y)]
      have htrue_eval :
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
            if D.χ₀ y = true ∧ hitUoldEvent D (D.A₀ true y) (List.ofFn u) then (1 : ℝ) else 0) =
          if D.χ₀ y = true then ∑ z ∈ D.U_old, matPow (matMB D.A₀ D.χ₀) d (D.A₀ true y) z else 0 := by
        by_cases hχ : D.χ₀ y = true
        · simp only [hχ, true_and, ↓reduceIte]
          exact wordDist_expect_hitUold D d (D.A₀ true y)
        · simp [hχ, FinProb.expect_const]
      rw [htrue_eval]
      have hrhs : ∑ z ∈ D.U_old, matPow (matMB D.A₀ D.χ₀) (d + 1) y z =
          (1 - alphaTilt) * (∑ z ∈ D.U_old, matPow (matMB D.A₀ D.χ₀) d (D.A₀ false y) z) +
          alphaTilt * (if D.χ₀ y = true then ∑ z ∈ D.U_old, matPow (matMB D.A₀ D.χ₀) d (D.A₀ true y) z else 0) := by
        have hstep : ∀ z : Fin n,
            matPow (matMB D.A₀ D.χ₀) (d + 1) y z =
              (1 - alphaTilt) * matPow (matMB D.A₀ D.χ₀) d (D.A₀ false y) z +
              (if D.χ₀ y = true then alphaTilt * matPow (matMB D.A₀ D.χ₀) d (D.A₀ true y) z else 0) := by
          intro z
          set M := matMB D.A₀ D.χ₀
          rw [matPow_succ_left_local M d y z]
          unfold matMul
          have hM : ∀ x : Fin n, M y x =
              (if D.A₀ false y = x then 1 - alphaTilt else 0) +
              (if D.χ₀ y = true ∧ D.A₀ true y = x then alphaTilt else 0) := fun _ => rfl
          simp_rw [hM, add_mul, ite_mul, zero_mul]
          rw [Finset.sum_add_distrib]
          have ha : ∑ x : Fin n, (if D.A₀ false y = x then (1 - alphaTilt) * matPow M d x z else 0) =
              (1 - alphaTilt) * matPow M d (D.A₀ false y) z := by
            simp
          have hb : ∑ x : Fin n, (if D.χ₀ y = true ∧ D.A₀ true y = x then alphaTilt * matPow M d x z else 0) =
              if D.χ₀ y = true then alphaTilt * matPow M d (D.A₀ true y) z else 0 := by
            by_cases hχ : D.χ₀ y = true <;> simp [hχ]
          rw [ha, hb]
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        by_cases hχ : D.χ₀ y = true <;> simp [hχ, ← Finset.mul_sum]
      linarith

private lemma muHitUold_eq_sum_nuDist {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    muHitUold D d = ∑ z ∈ D.U_old, nuDist D.A₀ D.χ₀ d z := by
  classical
  unfold muHitUold
  simp_rw [wordDist_expect_hitUold D d]
  unfold FinProb.expect FinProb.uniform nuDist
  simp only [Fintype.card_fin]
  rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_div, inv_mul_eq_div]

private lemma muHitUold_nonneg {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    0 ≤ muHitUold D d := by
  rw [muHitUold_eq_sum_nuDist]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine Finset.sum_nonneg fun z _ => ?_
  unfold nuDist
  exact div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg_s3 (matMB_nonneg_s3 D.A₀ D.χ₀) d x z) hn_pos.le

private lemma sum_nuDist_le_of_eventEnu {n : ℕ} [NeZero n] {A : BinaryDFA n}
    {χ : Fin n → Bool} {d : ℕ} (hEnu : eventEnu n A χ) (hd : d < D_nu)
    {U : Finset (Fin n)} {ε : ℝ} (hε : 0 ≤ ε) (hU : (U.card : ℝ) ≤ ε * (n : ℝ)) :
    ∑ z ∈ U, nuDist A χ d z ≤ Real.sqrt (260 / 100 : ℝ) * Real.sqrt ε * ((91 / 100 : ℝ) ^ d) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnu_nn : ∀ z, 0 ≤ nuDist A χ d z := fun z =>
    div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg_s3 (matMB_nonneg_s3 A χ) d x z) hn_pos.le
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

private lemma muHitUold_le_lt_Dnu {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) {d : ℕ} (hd : d < D_nu) :
    muHitUold D d ≤ (44 / 10000 : ℝ) * ((91 / 100 : ℝ) ^ d) := by
  rw [muHitUold_eq_sum_nuDist]
  have h1 := sum_nuDist_le_of_eventEnu D.hEnu hd epsRev_nonneg D.hU0
  have hcoef : Real.sqrt (260 / 100 : ℝ) * Real.sqrt epsRev ≤ (44 / 10000 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    have hsq : (260 / 100 : ℝ) * epsRev ≤ (44 / 10000 : ℝ) ^ 2 := by
      unfold epsRev; norm_num
    calc Real.sqrt ((260 / 100 : ℝ) * epsRev)
        ≤ Real.sqrt ((44 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (44 / 10000 : ℝ) := Real.sqrt_sq (by norm_num)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hcoef (by positivity))

private lemma sum_nuDist_succ_le {n : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ) :
    ∑ z : Fin n, nuDist A χ (d + 1) z ≤ ∑ z : Fin n, nuDist A χ d z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold nuDist
  rw [← Finset.sum_div, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  rw [Finset.sum_comm]
  calc ∑ x : Fin n, ∑ y : Fin n, matPow (matMB A χ) (d + 1) x y
      = ∑ x : Fin n, ∑ z : Fin n, matPow (matMB A χ) d x z * rowSum (matMB A χ) z := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [matPow, matMul, rowSum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum]
    _ ≤ ∑ x : Fin n, ∑ z : Fin n, matPow (matMB A χ) d x z * 1 := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
          exact mul_le_mul_of_nonneg_left (rowSum_matMB_le_one A χ z)
            (matPow_nonneg_s3 (matMB_nonneg_s3 A χ) d x z)
    _ = ∑ z : Fin n, ∑ x : Fin n, matPow (matMB A χ) d x z := by
          simp only [mul_one]
          exact Finset.sum_comm

private lemma sum_nuDist_antitone {n : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool)
    {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ∑ z : Fin n, nuDist A χ d₂ z ≤ ∑ z : Fin n, nuDist A χ d₁ z := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans (sum_nuDist_succ_le A χ k) ih

private lemma muHitUold_le_ge_Dnu {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) {d : ℕ} (hd : D_nu ≤ d) :
    muHitUold D d ≤ (6 / 100000 : ℝ) := by
  rw [muHitUold_eq_sum_nuDist]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnu_nn : ∀ z, 0 ≤ nuDist D.A₀ D.χ₀ d z := fun z =>
    div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg_s3 (matMB_nonneg_s3 D.A₀ D.χ₀) d x z) hn_pos.le
  have h1 : ∑ z ∈ D.U_old, nuDist D.A₀ D.χ₀ d z ≤ ∑ z : Fin n, nuDist D.A₀ D.χ₀ d z :=
    Finset.sum_le_univ_sum_of_nonneg hnu_nn
  have h2 : ∑ z : Fin n, nuDist D.A₀ D.χ₀ d z ≤ ∑ z : Fin n, nuDist D.A₀ D.χ₀ 109 z :=
    sum_nuDist_antitone D.A₀ D.χ₀ (by unfold D_nu at hd; omega)
  have h3 : ∑ z : Fin n, nuDist D.A₀ D.χ₀ 109 z ≤
      Real.sqrt (260 / 100 : ℝ) * Real.sqrt 1 * ((91 / 100 : ℝ) ^ 109) :=
    sum_nuDist_le_of_eventEnu D.hEnu (by unfold D_nu; omega) (by norm_num) (by simp)
  have h4 : Real.sqrt (260 / 100 : ℝ) * Real.sqrt 1 * ((91 / 100 : ℝ) ^ 109) ≤ (6 / 100000 : ℝ) := by
    rw [Real.sqrt_one, mul_one]
    have hsqrt : Real.sqrt (260 / 100 : ℝ) ≤ (162 / 100 : ℝ) := by
      calc Real.sqrt (260 / 100 : ℝ)
          ≤ Real.sqrt ((162 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = (162 / 100 : ℝ) := Real.sqrt_sq (by norm_num)
    have hpow : ((91 / 100 : ℝ) ^ 109) ≤ (35 / 1000000 : ℝ) := by norm_num
    nlinarith [Real.sqrt_nonneg (260 / 100 : ℝ)]
  linarith

private lemma muHitUold_le_44e4 {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    muHitUold D d ≤ (44 / 10000 : ℝ) := by
  by_cases hd : d < D_nu
  · have h1 := muHitUold_le_lt_Dnu D hd
    have hpow : ((91 / 100 : ℝ) ^ d) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  · have h1 := muHitUold_le_ge_Dnu D (Nat.le_of_not_lt hd)
    linarith

private lemma muHitUold_le_sqrt_Zd2 {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    muHitUold D d ≤ Real.sqrt (Z_d2 D.A₀ D.χ₀ d) := by
  rw [muHitUold_eq_sum_nuDist]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnu_nn : ∀ z, 0 ≤ nuDist D.A₀ D.χ₀ d z := fun z =>
    div_nonneg (Finset.sum_nonneg fun x _ => matPow_nonneg_s3 (matMB_nonneg_s3 D.A₀ D.χ₀) d x z) hn_pos.le
  have h1 : ∑ z ∈ D.U_old, nuDist D.A₀ D.χ₀ d z ≤ ∑ z : Fin n, nuDist D.A₀ D.χ₀ d z :=
    Finset.sum_le_univ_sum_of_nonneg hnu_nn
  have hsum_eq : ∑ z : Fin n, nuDist D.A₀ D.χ₀ d z =
      (∑ x : Fin n, rowSum (matPow (matMB D.A₀ D.χ₀) d) x) / (n : ℝ) := by
    simp only [nuDist, rowSum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  have hcs : (∑ x : Fin n, rowSum (matPow (matMB D.A₀ D.χ₀) d) x) ^ 2 ≤
      (n : ℝ) * ∑ x : Fin n, rowSum (matPow (matMB D.A₀ D.χ₀) d) x ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun x => rowSum (matPow (matMB D.A₀ D.χ₀) d) x)
    simpa [one_mul, one_pow] using h
  have hsq : ((∑ x : Fin n, rowSum (matPow (matMB D.A₀ D.χ₀) d) x) / (n : ℝ)) ^ 2 ≤
      Z_d2 D.A₀ D.χ₀ d := by
    rw [Z_d2, div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    calc (∑ x : Fin n, rowSum (matPow (matMB D.A₀ D.χ₀) d) x) ^ 2 * (n : ℝ)
        ≤ ((n : ℝ) * ∑ x : Fin n, rowSum (matPow (matMB D.A₀ D.χ₀) d) x ^ 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hn_pos.le
      _ = (∑ x : Fin n, rowSum (matPow (matMB D.A₀ D.χ₀) d) x ^ 2) * (n : ℝ) ^ 2 := by ring
  have hnn : 0 ≤ (∑ x : Fin n, rowSum (matPow (matMB D.A₀ D.χ₀) d) x) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => matPow_nonneg_s3 (matMB_nonneg_s3 D.A₀ D.χ₀) d x y) hn_pos.le
  have h2 : (∑ x : Fin n, rowSum (matPow (matMB D.A₀ D.χ₀) d) x) / (n : ℝ) ≤
      Real.sqrt (Z_d2 D.A₀ D.χ₀ d) := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  linarith

private lemma sum_muHitUold_le {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) {τ : ℕ} (hτ : τ ≤ L_max n) :
    ∑ d ∈ Finset.range τ, muHitUold D d ≤ (493 / 10000 : ℝ) := by
  classical
  have hsplit : ∑ d ∈ Finset.range τ, muHitUold D d =
      (∑ d ∈ (Finset.range τ).filter (· < D_nu), muHitUold D d) +
      (∑ d ∈ (Finset.range τ).filter (fun d => ¬ d < D_nu), muHitUold D d) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range τ) (· < D_nu) (muHitUold D)).symm
  rw [hsplit]
  have hpart1 : ∑ d ∈ (Finset.range τ).filter (· < D_nu), muHitUold D d ≤ (44 / 900 : ℝ) := by
    have hsub : (Finset.range τ).filter (· < D_nu) ⊆ Finset.range D_nu := by
      intro d hd; exact Finset.mem_range.mpr (Finset.mem_filter.mp hd).2
    calc ∑ d ∈ (Finset.range τ).filter (· < D_nu), muHitUold D d
        ≤ ∑ d ∈ Finset.range D_nu, muHitUold D d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => muHitUold_nonneg D d
      _ ≤ ∑ d ∈ Finset.range D_nu, (44 / 10000 : ℝ) * ((91 / 100 : ℝ) ^ d) :=
          Finset.sum_le_sum fun d hd => muHitUold_le_lt_Dnu D (Finset.mem_range.mp hd)
      _ = (44 / 10000 : ℝ) * ∑ d ∈ Finset.range D_nu, ((91 / 100 : ℝ) ^ d) := by
          rw [← Finset.mul_sum]
      _ = (44 / 10000 : ℝ) * ((1 - (91 / 100 : ℝ) ^ D_nu) / (1 - (91 / 100 : ℝ))) := by
          rw [geom_sum_eq (by norm_num)]; ring
      _ ≤ (44 / 10000 : ℝ) * (1 / (1 - (91 / 100 : ℝ))) := by
          gcongr
          have : (0 : ℝ) ≤ (91 / 100 : ℝ) ^ D_nu := by positivity
          linarith
      _ = (44 / 900 : ℝ) := by norm_num
  have hpart2 : ∑ d ∈ (Finset.range τ).filter (fun d => ¬ d < D_nu), muHitUold D d ≤
      (4 / 10000 : ℝ) := by
    have hsub : (Finset.range τ).filter (fun d => ¬ d < D_nu) ⊆ Finset.Icc D_nu (L_max n) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hr, hge⟩
      exact Finset.mem_Icc.mpr ⟨Nat.le_of_not_lt hge, by have := Finset.mem_range.mp hr; omega⟩
    calc ∑ d ∈ (Finset.range τ).filter (fun d => ¬ d < D_nu), muHitUold D d
        ≤ ∑ d ∈ Finset.Icc D_nu (L_max n), muHitUold D d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => muHitUold_nonneg D d
      _ ≤ ∑ d ∈ Finset.Icc D_nu (L_max n), Real.sqrt (Z_d2 D.A₀ D.χ₀ d) :=
          Finset.sum_le_sum fun d _ => muHitUold_le_sqrt_Zd2 D d
      _ ≤ 12 * ((91 / 100 : ℝ) ^ D_nu) := D.hEZ2.2
      _ ≤ (4 / 10000 : ℝ) := by unfold D_nu; norm_num
  linarith

/-! ## Section 2: Adaptation, `tPad`-Split Tail & `E[|A_fresh(τ) ∩ U_old|] ≤ 0.0144 s_m` -/

private lemma survivesInBU_congr {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ : Fin n → Bool}
    {U : Finset (Fin n)} (ha : A₁ false = A₂ false)
    (hb : ∀ v, χ v = true ∨ v ∈ U → A₁ true v = A₂ true v) :
    ∀ (w : List Bool) (x : Fin n),
      (survivesInBU A₁ χ U w x ↔ survivesInBU A₂ χ U w x) ∧
      (survivesInBU A₁ χ U w x → applyWord A₁ w x = applyWord A₂ w x)
  | [], _ => ⟨Iff.rfl, fun _ => rfl⟩
  | c :: ws, x => by
      cases c
      · have ih := survivesInBU_congr ha hb ws (A₁ false x)
        have hstep : A₁ false x = A₂ false x := congrFun ha x
        refine ⟨?_, ?_⟩
        · simp only [survivesInBU, Bool.false_eq_true, IsEmpty.forall_iff, true_and, ← hstep]
          exact ih.1
        · intro h
          simp only [applyWord, List.foldl_cons]
          rw [← hstep]
          exact ih.2 h.2
      · refine ⟨?_, ?_⟩
        · constructor
          · intro h
            have hstep : A₁ true x = A₂ true x := hb x (h.1 rfl)
            refine ⟨h.1, ?_⟩
            rw [← hstep]
            exact (survivesInBU_congr ha hb ws (A₁ true x)).1.mp h.2
          · intro h
            have hstep : A₁ true x = A₂ true x := hb x (h.1 rfl)
            refine ⟨h.1, ?_⟩
            rw [hstep]
            exact (survivesInBU_congr ha hb ws (A₂ true x)).1.mpr h.2
        · intro h
          have hstep : A₁ true x = A₂ true x := hb x (h.1 rfl)
          simp only [applyWord, List.foldl_cons]
          rw [← hstep]
          exact (survivesInBU_congr ha hb ws (A₁ true x)).2 h.2

private lemma survivesInBlue_congr {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ : Fin n → Bool}
    (ha : A₁ false = A₂ false)
    (hb : ∀ v, χ v = true → A₁ true v = A₂ true v)
    (w : List Bool) (x : Fin n) :
    (survivesInBlue A₁ χ w x ↔ survivesInBlue A₂ χ w x) ∧
    (survivesInBlue A₁ χ w x → applyWord A₁ w x = applyWord A₂ w x) :=
  survivesInBU_congr ha (fun v hv => hb v (hv.resolve_right (by simp))) w x

private lemma detRun_congr_of_take_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool) (t : ℕ)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : D.R_fresh,
      v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) :
    ∀ s ≤ t,
      detRun (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old (w₁.take s) =
        detRun (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old (w₂.take s) ∧
      ∀ x₀ ∈ D.S₀,
        applyWord (patchDFA D.A₀ D.R_fresh Y₁) (w₁.take s) x₀ =
          applyWord (patchDFA D.A₀ D.R_fresh Y₂) (w₂.take s) x₀ := by
  set A₁ := patchDFA D.A₀ D.R_fresh Y₁
  set A₂ := patchDFA D.A₀ D.R_fresh Y₂
  intro s hs
  induction s with
  | zero => simp [detRun, applyWord_nil]
  | succ s ih =>
      obtain ⟨hdet, happ⟩ := ih (Nat.le_of_succ_le hs)
      have hlen_eq : min t w₁.length = min t w₂.length := by
        simpa [List.length_take] using congrArg List.length hw
      by_cases hslen : s < w₁.length
      · have hslen2 : s < w₂.length := by omega
        have hget : w₁[s] = w₂[s] := by
          have h1 : (w₁.take t)[s]'(by simp; omega) = (w₂.take t)[s]'(by simp; omega) := by
            simp [hw]
          simpa [List.getElem_take] using h1
        have hstep_eq : ∀ x ∈ detStateAt A₁ D.χ₀ D.S₀ D.U_old w₁ s,
            A₁ w₁[s] x = A₂ w₂[s] x := by
          intro x hx
          rw [← hget]
          cases hws : w₁[s]
          · exact congrFun ((patchDFA_agrees_on_BU D Y₁).1.trans (patchDFA_agrees_on_BU D Y₂).1.symm) x
          · by_cases hBU : D.χ₀ x = true ∨ x ∈ D.U_old
            · exact ((patchDFA_agrees_on_BU D Y₁).2 x hBU).trans
                ((patchDFA_agrees_on_BU D Y₂).2 x hBU).symm
            · push Not at hBU
              have hR : x ∈ D.R_fresh := by
                unfold MacroGoodData.R_fresh
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hBU.1, hBU.2⟩
              have hrev : x ∈ detRevAt A₁ D.χ₀ D.S₀ D.U_old w₁ (s + 1) := by
                rw [mem_detRevAt_succ_iff A₁ D.χ₀ D.S₀ D.U_old w₁ hslen x]
                right
                refine ⟨by rw [List.getElem?_eq_getElem hslen, hws], hx, Bool.eq_false_iff.mpr hBU.1⟩
              have hrev_t : x ∈ detRevAt A₁ D.χ₀ D.S₀ D.U_old w₁ t :=
                detRevAt_mono A₁ D.χ₀ D.S₀ D.U_old w₁ hs hrev
              have hYeq : Y₁ ⟨x, hR⟩ = Y₂ ⟨x, hR⟩ := hY ⟨x, hR⟩ hrev_t
              simp [A₁, A₂, patchDFA, hR, hYeq]
        constructor
        · rw [list_take_succ_of_lt hslen, list_take_succ_of_lt hslen2,
            detRun_append, detRun_append, ← hdet, ← hget]
          have himg : (detRun A₁ D.χ₀ D.S₀ D.U_old (w₁.take s)).1.image (A₁ w₁[s]) =
              (detRun A₁ D.χ₀ D.S₀ D.U_old (w₁.take s)).1.image (A₂ w₁[s]) := by
            refine Finset.image_congr fun x hx => ?_
            have := hstep_eq x hx
            rwa [← hget] at this
          cases hws : w₁[s]
          · rw [hws] at himg; simp [detRun, himg]
          · rw [hws] at himg; simp [detRun, himg]
        · intro x₀ hx₀
          have happ_sing : ∀ (A : BinaryDFA n) (c : Bool) (x : Fin n), applyWord A [c] x = A c x :=
            fun _ _ _ => rfl
          rw [list_take_succ_of_lt hslen, list_take_succ_of_lt hslen2,
            applyWord_append, applyWord_append, happ_sing, happ_sing, ← happ x₀ hx₀]
          exact hstep_eq _ (applyWord_mem_detStateAt A₁ D.χ₀ D.S₀ D.U_old w₁ s hx₀)
      · have hslen2 : ¬ s < w₂.length := by omega
        have ht1 : w₁.take (s + 1) = w₁.take s := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        have ht2 : w₂.take (s + 1) = w₂.take s := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [ht1, ht2]
        exact ⟨hdet, happ⟩

private lemma freshAt_adapted {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : D.R_fresh,
      v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) :
    ∀ s ≤ t,
      freshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ s =
        freshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ s := by
  intro s hs
  have hdet := (detRun_congr_of_take_eq D Y₁ Y₂ w₁ w₂ t hw hY s hs).1
  unfold freshAt detStateAt detRevAt
  rw [hdet]

private lemma firstFreshAt_adapted {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : D.R_fresh,
      v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) :
    firstFreshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
      firstFreshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
  classical
  have hcongr := detRun_congr_of_take_eq D Y₁ Y₂ w₁ w₂ t hw hY
  have hfr := freshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY
  have hget : ∀ s < t, w₁[s]? = w₂[s]? := by
    intro s hs
    have h1 : (w₁.take t)[s]? = (w₂.take t)[s]? := congrArg (·[s]?) hw
    rwa [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs] at h1
  unfold firstFreshAt
  rw [hfr t le_rfl]
  refine Finset.filter_congr fun v _ => ?_
  constructor
  · rintro ⟨x₀, hx₀, happ, hno⟩
    refine ⟨x₀, hx₀, (hcongr t le_rfl).2 x₀ hx₀ ▸ happ, fun s hs hws => ?_⟩
    rw [← (hcongr s (le_of_lt hs)).2 x₀ hx₀, ← hfr s (le_of_lt hs)]
    exact hno s hs (by rwa [hget s hs])
  · rintro ⟨x₀, hx₀, happ, hno⟩
    refine ⟨x₀, hx₀, (hcongr t le_rfl).2 x₀ hx₀ |>.trans happ, fun s hs hws => ?_⟩
    rw [(hcongr s (le_of_lt hs)).2 x₀ hx₀, hfr s (le_of_lt hs)]
    exact hno s hs (by rwa [← hget s hs])

private lemma freshBirthUold_adapted {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : D.R_fresh,
      v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) :
    freshBirthUold (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
      freshBirthUold (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
  classical
  set A₁ := patchDFA D.A₀ D.R_fresh Y₁
  set A₂ := patchDFA D.A₀ D.R_fresh Y₂
  have hcongr := detRun_congr_of_take_eq D Y₁ Y₂ w₁ w₂ t hw hY
  have hfr := freshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY
  have hget : ∀ s < t, w₁[s]? = w₂[s]? := by
    intro s hs
    have h1 : (w₁.take t)[s]? = (w₂.take t)[s]? := congrArg (·[s]?) hw
    rwa [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs] at h1
  have hslice : ∀ s < t, (w₁.drop (s + 1)).take (t - (s + 1)) = (w₂.drop (s + 1)).take (t - (s + 1)) := by
    intro s hs
    have h1 : ∀ l : List Bool, (l.drop (s + 1)).take (t - (s + 1)) = (l.take t).drop (s + 1) := by
      intro l
      rw [List.drop_take]
    rw [h1, h1, hw]
  have hBU : A₁ false = A₂ false ∧ ∀ v, D.χ₀ v = true ∨ v ∈ D.U_old → A₁ true v = A₂ true v :=
    ⟨(patchDFA_agrees_on_BU D Y₁).1.trans (patchDFA_agrees_on_BU D Y₂).1.symm,
     fun v hv => ((patchDFA_agrees_on_BU D Y₁).2 v hv).trans ((patchDFA_agrees_on_BU D Y₂).2 v hv).symm⟩
  have hstep_v : ∀ s < t, w₁[s]? = some true → ∀ v ∈ freshAt A₁ D.χ₀ D.S₀ D.U_old w₁ s,
      A₁ true v = A₂ true v := by
    intro s hs hws v hv
    have hmemS : v ∈ detStateAt A₁ D.χ₀ D.S₀ D.U_old w₁ s := (Finset.mem_filter.mp hv).1
    have hred : D.χ₀ v = false := (Finset.mem_filter.mp hv).2.1
    have hnrev : v ∉ detRevAt A₁ D.χ₀ D.S₀ D.U_old w₁ s := (Finset.mem_filter.mp hv).2.2
    have hnU0 : v ∉ D.U_old := fun h => hnrev (detRun_U_subset A₁ D.χ₀ D.S₀ D.U_old _ h)
    have hR : v ∈ D.R_fresh := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hred, hnU0⟩
    have hslen : s < w₁.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hws
      cases hws
    have hrev : v ∈ detRevAt A₁ D.χ₀ D.S₀ D.U_old w₁ (s + 1) := by
      rw [mem_detRevAt_succ_iff A₁ D.χ₀ D.S₀ D.U_old w₁ hslen v]
      exact Or.inr ⟨hws, hmemS, hred⟩
    have hrev_t : v ∈ detRevAt A₁ D.χ₀ D.S₀ D.U_old w₁ t :=
      detRevAt_mono A₁ D.χ₀ D.S₀ D.U_old w₁ hs hrev
    have hYeq : Y₁ ⟨v, hR⟩ = Y₂ ⟨v, hR⟩ := hY ⟨v, hR⟩ hrev_t
    simp [A₁, A₂, patchDFA, hR, hYeq]
  unfold freshBirthUold
  have hS : detStateAt A₁ D.χ₀ D.S₀ D.U_old w₁ t = detStateAt A₂ D.χ₀ D.S₀ D.U_old w₂ t := by
    unfold detStateAt; rw [(hcongr t le_rfl).1]
  rw [hS]
  refine Finset.filter_congr fun z _ => ?_
  constructor
  · rintro ⟨s, hs, hws, v, hv, hsurv, hnb, happ⟩
    refine ⟨s, hs, by rwa [← hget s hs], v, by rwa [← hfr s (le_of_lt hs)], ?_, ?_, ?_⟩
    · rw [← hslice s hs, ← hstep_v s hs hws v hv]
      exact (survivesInBU_congr hBU.1 hBU.2 _ _).1.mp hsurv
    · rw [← hslice s hs, ← hstep_v s hs hws v hv]
      intro hb
      exact hnb ((survivesInBlue_congr hBU.1 (fun x hx => hBU.2 x (Or.inl hx)) _ _).1.mpr hb)
    · rw [← hslice s hs, ← hstep_v s hs hws v hv]
      exact ((survivesInBU_congr hBU.1 hBU.2 _ _).2 hsurv).symm.trans happ
  · rintro ⟨s, hs, hws, v, hv, hsurv, hnb, happ⟩
    have hws1 : w₁[s]? = some true := by rwa [hget s hs]
    have hv1 : v ∈ freshAt A₁ D.χ₀ D.S₀ D.U_old w₁ s := by rwa [hfr s (le_of_lt hs)]
    have hstep := hstep_v s hs hws1 v hv1
    have hsurv1 : survivesInBU A₁ D.χ₀ D.U_old ((w₁.drop (s + 1)).take (t - (s + 1))) (A₁ true v) := by
      rw [hslice s hs, hstep]
      exact (survivesInBU_congr hBU.1 hBU.2 _ _).1.mpr hsurv
    refine ⟨s, hs, hws1, v, hv1, hsurv1, ?_, ?_⟩
    · intro hb
      apply hnb
      rw [← hslice s hs, ← hstep]
      exact (survivesInBlue_congr hBU.1 (fun x hx => hBU.2 x (Or.inl hx)) _ _).1.mp hb
    · rw [hslice s hs, hstep] at hsurv1 ⊢
      exact ((survivesInBU_congr hBU.1 hBU.2 _ _).2 hsurv1).trans happ

private lemma freshRemAt_adapted {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : D.R_fresh,
      v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) :
    freshRemAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
      freshRemAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
  unfold freshRemAt
  rw [freshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY t le_rfl,
      firstFreshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY,
      freshBirthUold_adapted D t Y₁ Y₂ w₁ w₂ hw hY]

/-- Deterministically, the sum of `1[w[t]=b] |firstFreshAt(t)|` over any set of times `I` is at most `|S₀|`. -/
private lemma sum_firstFreshAt_le_S0 {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (I : Finset ℕ) :
    ∑ t ∈ I, (if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) ≤ S₀.card := by
  classical
  let P : Finset (ℕ × Fin n) :=
    I.biUnion (fun t =>
      if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).map ⟨fun v => (t, v), fun _ _ h => (Prod.mk.inj h).2⟩
      else ∅)
  have hcard_P : P.card =
      ∑ t ∈ I, (if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      split_ifs at hp1 hp2
      · rcases Finset.mem_map.mp hp1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨v₂, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
      · simp at hp2
      · simp at hp1
      · simp at hp1
  rw [← hcard_P]
  have hmemP : ∀ p ∈ P, w[p.1]? = some true ∧ p.2 ∈ firstFreshAt A χ S₀ U₀ w p.1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨t, _, hpt⟩
    by_cases hwt : w[t]? = some true
    · simp only [hwt, ↓reduceIte] at hpt
      rcases Finset.mem_map.mp hpt with ⟨v, hv, rfl⟩
      exact ⟨hwt, hv⟩
    · simp only [hwt, ↓reduceIte] at hpt; simp at hpt
  have hwit : ∀ p : P, ∃ x₀ ∈ S₀,
      applyWord A (w.take p.1.1) x₀ = p.1.2 ∧
      ∀ s < p.1.1, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s := by
    intro p
    exact (Finset.mem_filter.mp (hmemP p.1 p.2).2).2
  choose f hfS hfapp hfno using hwit
  have hinj : Function.Injective f := by
    intro p₁ p₂ heq
    apply Subtype.ext
    have h1 := hmemP p₁.1 p₁.2
    have h2 := hmemP p₂.1 p₂.2
    have hfr1 : p₁.1.2 ∈ freshAt A χ S₀ U₀ w p₁.1.1 := (Finset.mem_filter.mp h1.2).1
    have hfr2 : p₂.1.2 ∈ freshAt A χ S₀ U₀ w p₂.1.1 := (Finset.mem_filter.mp h2.2).1
    rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | hteq | hgt
    · exfalso
      have := hfno p₂ p₁.1.1 hlt h1.1
      rw [← heq, hfapp p₁] at this
      exact this hfr1
    · apply Prod.ext hteq
      rw [← hfapp p₁, ← hfapp p₂, heq, hteq]
    · exfalso
      have := hfno p₁ p₂.1.1 hgt h2.1
      rw [heq, hfapp p₂] at this
      exact this hfr2
  have hcard := Fintype.card_le_of_injective (fun p : P => (⟨f p, hfS p⟩ : S₀))
    (fun p₁ p₂ h => hinj (congrArg Subtype.val h))
  simpa using hcard

/-- Across `t < τ ≤ w.length`, the sets `{v ∈ freshAt(t) | w[t] = b}` are pairwise disjoint,
so `∑_{t < τ} 1[w[t]=b] |freshAt(t) ∩ W| ≤ |W|`. -/
private lemma sum_freshAt_inter_le {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ W : Finset (Fin n)) (w : List Bool) {τ : ℕ} (hτ : τ ≤ w.length) :
    ∑ t ∈ Finset.range τ,
      (if w[t]? = some true then (freshAt A χ S₀ U₀ w t ∩ W).card else 0) ≤ W.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range τ) : Set ℕ) (fun t =>
      if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅) := by
    intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    by_cases hw1 : w[t₁]? = some true
    · simp only [hw1, ↓reduceIte] at hv₁
      by_cases hw2 : w[t₂]? = some true
      · simp only [hw2, ↓reduceIte] at hv₂
        have hf1 := (Finset.mem_inter.mp hv₁).1
        have hf2 := (Finset.mem_inter.mp hv₂).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlen1 : t₁ < w.length := lt_of_lt_of_le (Finset.mem_range.mp ht₁) hτ
          have hrev1 : v ∈ detRevAt A χ S₀ U₀ w (t₁ + 1) := by
            rw [mem_detRevAt_succ_iff A χ S₀ U₀ w hlen1 v]
            exact Or.inr ⟨hw1, (Finset.mem_filter.mp hf1).1, (Finset.mem_filter.mp hf1).2.1⟩
          have hrev2 : v ∈ detRevAt A χ S₀ U₀ w t₂ := detRevAt_mono A χ S₀ U₀ w hlt hrev1
          exact (Finset.mem_filter.mp hf2).2.2 hrev2
        · have hlen2 : t₂ < w.length := lt_of_lt_of_le (Finset.mem_range.mp ht₂) hτ
          have hrev2 : v ∈ detRevAt A χ S₀ U₀ w (t₂ + 1) := by
            rw [mem_detRevAt_succ_iff A χ S₀ U₀ w hlen2 v]
            exact Or.inr ⟨hw2, (Finset.mem_filter.mp hf2).1, (Finset.mem_filter.mp hf2).2.1⟩
          have hrev1 : v ∈ detRevAt A χ S₀ U₀ w t₁ := detRevAt_mono A χ S₀ U₀ w hgt hrev2
          exact (Finset.mem_filter.mp hf1).2.2 hrev1
      · simp only [hw2, ↓reduceIte] at hv₂; simp at hv₂
    · simp only [hw1, ↓reduceIte] at hv₁; simp at hv₁
  calc ∑ t ∈ Finset.range τ,
        (if w[t]? = some true then (freshAt A χ S₀ U₀ w t ∩ W).card else 0)
      = ∑ t ∈ Finset.range τ, (if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅).card := by
          refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
    _ = ((Finset.range τ).biUnion (fun t =>
          if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ W.card := by
          refine Finset.card_le_card ?_
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨t, _, hvt⟩
          split_ifs at hvt
          · exact (Finset.mem_inter.mp hvt).2
          · simp at hvt

/-- Abstract injective map for `firstFreshAt` at times `t ∈ [t₀, τ)`: if every `x₀ ∈ S₀` with
no fresh-Red `b`-step in `[0, t₀)` lands in `T` at time `t₀`, then
`∑_{t ∈ [t₀, τ)} 1[w[t]=b] |firstFreshAt(t)| ≤ |T|`. -/
private lemma sum_firstFreshAt_tail_le_abstract {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ T : Finset (Fin n)) (w : List Bool) (t₀ τ : ℕ)
    (hcover : ∀ x₀ ∈ S₀,
      (∀ s < t₀, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s) →
      applyWord A (w.take t₀) x₀ ∈ T) :
    ∑ t ∈ Finset.Ico t₀ τ,
      (if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) ≤ T.card := by
  classical
  let P : Finset (ℕ × Fin n) :=
    (Finset.Ico t₀ τ).biUnion (fun t =>
      if w[t]? = some true then
        (firstFreshAt A χ S₀ U₀ w t).map ⟨fun v => (t, v), fun _ _ h => (Prod.mk.inj h).2⟩
      else ∅)
  have hcard_P : P.card =
      ∑ t ∈ Finset.Ico t₀ τ,
        (if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      split_ifs at hp1 hp2
      · rcases Finset.mem_map.mp hp1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨v₂, _, h2⟩
        exact hne (Prod.mk.inj h2).1.symm
      · simp at hp2
      · simp at hp1
      · simp at hp1
  have hmemP : ∀ p ∈ P, t₀ ≤ p.1 ∧ w[p.1]? = some true ∧ p.2 ∈ firstFreshAt A χ S₀ U₀ w p.1 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨t, ht, hpt⟩
    by_cases hwt : w[t]? = some true
    · simp only [hwt, ↓reduceIte] at hpt
      rcases Finset.mem_map.mp hpt with ⟨v, hv, rfl⟩
      exact ⟨(Finset.mem_Ico.mp ht).1, hwt, hv⟩
    · simp only [hwt, ↓reduceIte] at hpt; simp at hpt
  have hwit : ∀ p : P, ∃ x₀ ∈ S₀,
      applyWord A (w.take p.1.1) x₀ = p.1.2 ∧
      ∀ s < p.1.1, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s := by
    intro p
    exact (Finset.mem_filter.mp (hmemP p.1 p.2).2.2).2
  choose x0 hx0S hx0app hx0no using hwit
  let φ : P → Fin n := fun p => applyWord A (w.take t₀) (x0 p)
  have hφ_mem : ∀ p : P, φ p ∈ T := fun p =>
    hcover (x0 p) (hx0S p) (fun s hs => hx0no p s (lt_of_lt_of_le hs (hmemP p.1 p.2).1))
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ heq
    apply Subtype.ext
    have h1 := hmemP p₁.1 p₁.2
    have h2 := hmemP p₂.1 p₂.2
    have hsame : ∀ s, t₀ ≤ s → applyWord A (w.take s) (x0 p₁) = applyWord A (w.take s) (x0 p₂) := by
      intro s hs
      dsimp only [φ] at heq
      rw [applyWord_take_split A w hs (x0 p₁), applyWord_take_split A w hs (x0 p₂), heq]
    have hfr1 : p₁.1.2 ∈ freshAt A χ S₀ U₀ w p₁.1.1 := (Finset.mem_filter.mp h1.2.2).1
    have hfr2 : p₂.1.2 ∈ freshAt A χ S₀ U₀ w p₂.1.1 := (Finset.mem_filter.mp h2.2.2).1
    rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | hteq | hgt
    · exfalso
      have := hx0no p₂ p₁.1.1 hlt h1.2.1
      rw [← hsame p₁.1.1 h1.1, hx0app p₁] at this
      exact this hfr1
    · apply Prod.ext hteq
      rw [← hx0app p₁, ← hx0app p₂, hteq, hsame p₂.1.1 h2.1]
    · exfalso
      have := hx0no p₁ p₂.1.1 hgt h2.2.1
      rw [hsame p₂.1.1 h2.1, hx0app p₂] at this
      exact this hfr2
  rw [← hcard_P]
  have hcard := Fintype.card_le_of_injective (fun p : P => (⟨φ p, hφ_mem p⟩ : T))
    (fun p₁ p₂ h => hφ_inj (congrArg Subtype.val h))
  simpa using hcard

set_option linter.constructorNameAsVariable false in
private lemma tildeY_eq_on_pad_rev {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y Y_res : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) (v : D.R_fresh)
    (hv : v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (localWord D Y mb) (L_macro n)) :
    Y v = tildeY D Y Y_res mb v := by
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  rw [← hLm] at hv
  have hL_le : Lm ≤ macroBlockLen n δ₀ (m.1 + 1) := by rw [hLm]; unfold macroBlockLen; omega
  have hUeq : (localRun D Y mb Lm).U =
      detRevAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (localWord D Y mb) Lm :=
    (localRun_eq_detRun_localWord D Y mb Lm hL_le).2
  have hnotWin : v.1 ∉ localWinners D Y mb := by
    intro hwin
    have h1 := ((localWinners_spec D Y mb).2 v.1 hwin).2.1
    rw [← hLm, hUeq] at h1
    exact h1 hv
  simp [tildeY, hnotWin]

/-- On `monotoneLagFree`, every `(t, v)` with `tPad ≤ t < τ`, `w[t] = b`, `v ∈ firstFreshAt(t)`
maps injectively to its `tPad`-state in `HqSet ∪ rareHopEndStates ∪ surv1.image ∪ surv2.image`. -/
private lemma sum_firstFreshAt_tail_le_of_monotoneLagFree {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (Z : Finset (Fin n)) (Y Y_res : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    {τ : ℕ} (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (hmon : monotoneLagFree (tEarly n) (localWord D Y mb)) :
    ∑ t ∈ Finset.Ico (tPad n) τ,
      (if (localWord D Y mb)[t]? = some true then
        (firstFreshAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (localWord D Y mb) t).card
      else 0) ≤
      (HqSet (patchDFA D.A₀ D.R_fresh (tildeY D Y Y_res mb)) D.χ₀ D.S₀ D.U_old Z
        (localWord D Y mb) (tPad n)).card +
      (rareHopEndStates (patchDFA D.A₀ D.R_fresh (tildeY D Y Y_res mb)) D.χ₀ D.S₀ D.U_old
        (localWord D Y mb) (tPad n)).card +
      (surv1Set D Z mb).card +
      (surv2Set D Z Y mb).card := by
  classical
  have _ := hτ_le
  obtain ⟨tp, htp⟩ : ∃ x : ℕ, x = tPad n := ⟨_, rfl⟩
  rw [← htp]
  have hY_pad := tildeY_eq_on_pad_rev D Y Y_res mb
  have hcongr_pad := detRun_congr_of_take_eq D Y (tildeY D Y Y_res mb)
    (localWord D Y mb) (localWord D Y mb) (L_macro n) rfl hY_pad
  have hfr_pad := freshAt_adapted D (L_macro n) Y (tildeY D Y Y_res mb)
    (localWord D Y mb) (localWord D Y mb) rfl hY_pad
  have htPad_le_Lm : tp ≤ L_macro n := by rw [htp]; unfold L_macro; omega
  have htPad_le_w : tp ≤ (localWord D Y mb).length := by
    rw [localWord_length, htp]; unfold macroBlockLen L_macro; omega
  have hdiff_late :
      detStateAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (localWord D Y mb) (tLate n) =
      detStateAt (patchDFA D.A₀ D.R_fresh (tildeY D Y Y_res mb)) D.χ₀ D.S₀ D.U_old
        (localWord D Y mb) (tLate n) :=
    ((local_vs_tilde_diff hadm D Y Y_res mb).1 (tLate n) (by unfold L_macro tPad tLate; omega)).1
  let A_t := patchDFA D.A₀ D.R_fresh (tildeY D Y Y_res mb)
  let w := localWord D Y mb
  let T : Finset (Fin n) :=
    HqSet A_t D.χ₀ D.S₀ D.U_old Z w tp ∪
    rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w tp ∪
    (surv1Set D Z mb).image (applyWord A_t (w.take tp)) ∪
    (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (tp - tLate n)))
  have hstep1 : ∑ t ∈ Finset.Ico tp τ,
      (if w[t]? = some true then
        (firstFreshAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old w t).card
      else 0) ≤ T.card := by
    refine sum_firstFreshAt_tail_le_abstract (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old T w
      tp τ fun x₀ hx₀ hno => ?_
    rw [(hcongr_pad tp htPad_le_Lm).2 x₀ hx₀]
    have hcov := trajectory_cover_of_monotoneLagFree D Z Y (tildeY D Y Y_res mb) mb w tp
      (le_of_eq htp.symm) htPad_le_w (fun k hk => localWord_take_pad D Y mb hk) hmon hdiff_late x₀ hx₀
    dsimp only at hcov
    dsimp only [T, A_t]
    rcases hcov with h1 | h2 | h3 | h4 | h5
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3)
    · exact Finset.mem_union_right _ h4
    · exfalso
      rcases h5 with ⟨s, hs, hws, hfr_t, _⟩
      have hs_le : s ≤ L_macro n := le_trans (le_of_lt hs) htPad_le_Lm
      rw [← (hcongr_pad s hs_le).2 x₀ hx₀, ← hfr_pad s hs_le] at hfr_t
      exact hno s hs hws hfr_t
  have hT_le : T.card ≤
      (HqSet A_t D.χ₀ D.S₀ D.U_old Z w tp).card +
      (rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w tp).card +
      (surv1Set D Z mb).card +
      (surv2Set D Z Y mb).card := by
    have h1 := Finset.card_union_le
      (HqSet A_t D.χ₀ D.S₀ D.U_old Z w tp ∪
        rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w tp ∪
        (surv1Set D Z mb).image (applyWord A_t (w.take tp)))
      ((surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (tp - tLate n))))
    have h2 := Finset.card_union_le
      (HqSet A_t D.χ₀ D.S₀ D.U_old Z w tp ∪
        rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w tp)
      ((surv1Set D Z mb).image (applyWord A_t (w.take tp)))
    have h3 := Finset.card_union_le
      (HqSet A_t D.χ₀ D.S₀ D.U_old Z w tp)
      (rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w tp)
    have h4 : ((surv1Set D Z mb).image (applyWord A_t (w.take tp))).card ≤ (surv1Set D Z mb).card :=
      Finset.card_image_le
    have h5 : ((surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (tp - tLate n)))).card ≤
        (surv2Set D Z Y mb).card :=
      Finset.card_image_le
    dsimp only [T]
    omega
  exact le_trans hstep1 hT_le

private lemma n_zpow_neg12_le {n : ℕ} (hn : N0 ≤ n) :
    (n : ℝ) ^ (-(12 : ℤ)) ≤ (1 / 100000 : ℝ) := by
  have hn_ge : (100 : ℝ) ≤ (n : ℝ) := by
    have h1 : 100 ≤ N0 := by
      have h7 : 100 ≤ 2 ^ 7 := by decide
      have h2 : 1 ≤ 2 := by decide
      have h7500 : 7 ≤ 500 := by decide
      exact le_trans h7 (Nat.pow_le_pow_right h2 h7500)
    exact_mod_cast le_trans h1 hn
  rw [show (-(12 : ℤ)) = -((12 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hpow : (100000 : ℝ) ≤ (n : ℝ) ^ 12 := by
    calc (100000 : ℝ) ≤ (100 : ℝ) ^ 12 := by norm_num
      _ ≤ (n : ℝ) ^ 12 := by gcongr
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hpow

private lemma prob_not_monotoneLagFree_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    (localExtProb D).prob (fun z => ¬ monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2)) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  classical
  have hlift : (localExtProb D).prob (fun z => ¬ monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2)) =
      (localProb D).prob (fun z => ¬ monotoneLagFree (tEarly n) (List.ofFn (localWordFn D z.1 z.2))) := by
    unfold localExtProb
    simp_rw [FinProb.prob_eq_expect_indicator]
    have h := FinProb.expect_prod_eq_mul (localProb D)
      (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n)))
      (fun z => if ¬ monotoneLagFree (tEarly n) (localWord D z.1 z.2) then (1 : ℝ) else 0)
      (fun _ => 1)
    simp only [FinProb.expect_const, mul_one] at h
    trans (localProb D).expect (fun z =>
      if ¬ monotoneLagFree (tEarly n) (localWord D z.1 z.2) then (1 : ℝ) else 0)
    · rw [← h]
      refine Finset.sum_congr rfl fun z _ => congrArg ((localExtProb D).weight z * ·) ?_
      dsimp only; split_ifs <;> rfl
    · refine Finset.sum_congr rfl fun z _ => congrArg ((localProb D).weight z * ·) ?_
      dsimp only
      simp only [list_ofFn_localWordFn]
  rw [hlift, localWord_law hadm D (fun w => ¬ monotoneLagFree (tEarly n) (List.ofFn w))]
  have hL : 8 * tEarly n ≤ macroBlockLen n δ₀ (m.1 + 1) := by
    unfold macroBlockLen L_macro tPad; omega
  exact lemma6_3_monotone_lag n (macroBlockLen n δ₀ (m.1 + 1)) hadm.1 hL

private lemma expect_sum_firstFreshAt_tail_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    {τ : ℕ} (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1)) :
    (localProb D).expect (fun z =>
      (∑ t ∈ Finset.Ico (tPad n) τ,
        if (localWord D z.1 z.2)[t]? = some true then
          ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
            (localWord D z.1 z.2) t).card : ℝ)
        else 0)) ≤
      (335 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  obtain ⟨Z, hZcard, hZrow⟩ := D.hEpad
  set L := macroBlockLen n δ₀ (m.1 + 1)
  set sm := sEpoch n δ₀ (m.1 + 1)
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have := hadm.2.1; positivity
  let f : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) → ℝ := fun z =>
    ∑ t ∈ Finset.Ico (tPad n) τ,
      if (localWord D z.1 z.2)[t]? = some true then
        ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
          (localWord D z.1 z.2) t).card : ℝ)
      else 0
  let G1 : (((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) × (D.R_fresh → Fin n)) → Prop :=
    fun z => goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)
  let G2 : (((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) × (D.R_fresh → Fin n)) → Prop :=
    fun z => monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2)
  have hlift : ∀ g : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) → ℝ,
      (localProb D).expect g = (localExtProb D).expect (fun z => g z.1) := by
    intro g
    unfold localExtProb
    have h := FinProb.expect_prod_eq_mul (localProb D)
      (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))) g (fun _ => 1)
    simpa [FinProb.expect_const] using h.symm
  have hHq_le : ((tPad n + 1 : ℕ) : ℝ) * (Z.card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
    have h1 : 1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ) ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have htPad_Lmax : tPad n ≤ L_max n := by
      have hL_le := le_trans (macroBlockLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
      unfold macroBlockLen L_macro at hL_le; omega
    have h3 : ((tPad n + 1 : ℕ) : ℝ) * (Z.card : ℝ) ≤ ((L_max n : ℝ) + 1) * (K_Z n : ℝ) := by
      push_cast
      gcongr
    linarith
  have hpt : ∀ z, f z.1 ≤
      (2 / 1000 : ℝ) * sm +
      ((surv1Set D Z z.1.2).card : ℝ) +
      ((surv2Set D Z z.1.1 z.1.2).card : ℝ) +
      (2 * sm) * (if ¬ G1 z then (1 : ℝ) else 0) +
      (2 * sm) * (if ¬ G2 z then (1 : ℝ) else 0) := by
    intro z
    have hs1_nn : (0 : ℝ) ≤ ((surv1Set D Z z.1.2).card : ℝ) := Nat.cast_nonneg _
    have hs2_nn : (0 : ℝ) ≤ ((surv2Set D Z z.1.1 z.1.2).card : ℝ) := Nat.cast_nonneg _
    by_cases hG1 : G1 z
    · by_cases hG2 : G2 z
      · simp only [hG1, hG2, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
        have hcov := sum_firstFreshAt_tail_le_of_monotoneLagFree hadm D Z z.1.1 z.2 z.1.2 hτ_le hG2
        have hf_cast : f z.1 = ((∑ t ∈ Finset.Ico (tPad n) τ,
            if (localWord D z.1.1 z.1.2)[t]? = some true then
              (firstFreshAt (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1.1 z.1.2) t).card
            else 0 : ℕ) : ℝ) := by
          dsimp only [f]
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
        have hcovR : f z.1 ≤
            ((HqSet (patchDFA D.A₀ D.R_fresh (tildeY D z.1.1 z.2 z.1.2)) D.χ₀ D.S₀ D.U_old Z
              (localWord D z.1.1 z.1.2) (tPad n)).card : ℝ) +
            ((rareHopEndStates (patchDFA D.A₀ D.R_fresh (tildeY D z.1.1 z.2 z.1.2)) D.χ₀ D.S₀ D.U_old
              (localWord D z.1.1 z.1.2) (tPad n)).card : ℝ) +
            ((surv1Set D Z z.1.2).card : ℝ) +
            ((surv2Set D Z z.1.1 z.1.2).card : ℝ) := by
          rw [hf_cast]; exact_mod_cast hcov
        have hHq : ((HqSet (patchDFA D.A₀ D.R_fresh (tildeY D z.1.1 z.2 z.1.2)) D.χ₀ D.S₀ D.U_old Z
            (localWord D z.1.1 z.1.2) (tPad n)).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
          have h0 := HqSet_card_le (patchDFA D.A₀ D.R_fresh (tildeY D z.1.1 z.2 z.1.2))
            D.χ₀ D.S₀ D.U_old Z (localWord D z.1.1 z.1.2) (tPad n)
          exact le_trans (by exact_mod_cast h0) hHq_le
        have hrare : ((rareHopEndStates (patchDFA D.A₀ D.R_fresh (tildeY D z.1.1 z.2 z.1.2)) D.χ₀ D.S₀ D.U_old
            (localWord D z.1.1 z.1.2) (tPad n)).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
          have htPad_le_L : tPad n ≤ L := by unfold L macroBlockLen L_macro; omega
          have h0 := hG1.2.1 (tPad n) htPad_le_L
          rwa [list_ofFn_localWordFn] at h0
        linarith
      · have hle : f z.1 ≤ (D.S₀.card : ℝ) := by
          have h0 := sum_firstFreshAt_le_S0 (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old
            (localWord D z.1.1 z.1.2) (Finset.Ico (tPad n) τ)
          have hf_cast : f z.1 = ((∑ t ∈ Finset.Ico (tPad n) τ,
              if (localWord D z.1.1 z.1.2)[t]? = some true then
                (firstFreshAt (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1.1 z.1.2) t).card
              else 0 : ℕ) : ℝ) := by
            dsimp only [f]; rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
          rw [hf_cast]; exact_mod_cast h0
        simp only [hG1, hG2, not_true_eq_false, not_false_eq_true, ↓reduceIte, mul_zero, mul_one, add_zero]
        linarith [D.hS0]
    · have hle : f z.1 ≤ (D.S₀.card : ℝ) := by
        have h0 := sum_firstFreshAt_le_S0 (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old
          (localWord D z.1.1 z.1.2) (Finset.Ico (tPad n) τ)
        have hf_cast : f z.1 = ((∑ t ∈ Finset.Ico (tPad n) τ,
            if (localWord D z.1.1 z.1.2)[t]? = some true then
              (firstFreshAt (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1.1 z.1.2) t).card
            else 0 : ℕ) : ℝ) := by
          dsimp only [f]; rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
        rw [hf_cast]; exact_mod_cast h0
      have hG2_nn : 0 ≤ (2 * sm) * (if ¬ G2 z then (1 : ℝ) else 0) := by split_ifs <;> positivity
      simp only [hG1, not_false_eq_true, ↓reduceIte, mul_one]
      linarith [D.hS0]
  have hs1 := expect_surv1_le D Z hZrow
  have hs2 := expect_surv2_le D Z hZrow
  have hp1 := step1_goodTildeBlock_prob_le hadm D
  have hp2 := le_trans (prob_not_monotoneLagFree_le hadm D) (n_zpow_neg12_le hadm.1)
  have hRHS := (localExtProb D).expect_mono hpt
  rw [hlift f]
  have hexp : (localExtProb D).expect (fun z =>
        (2 / 1000 : ℝ) * sm +
        ((surv1Set D Z z.1.2).card : ℝ) +
        ((surv2Set D Z z.1.1 z.1.2).card : ℝ) +
        (2 * sm) * (if ¬ G1 z then (1 : ℝ) else 0) +
        (2 * sm) * (if ¬ G2 z then (1 : ℝ) else 0)) =
      (2 / 1000 : ℝ) * sm +
      (localProb D).expect (fun z => ((surv1Set D Z z.2).card : ℝ)) +
      (localProb D).expect (fun z => ((surv2Set D Z z.1 z.2).card : ℝ)) +
      (2 * sm) * (localExtProb D).prob (fun z => ¬ G1 z) +
      (2 * sm) * (localExtProb D).prob (fun z => ¬ G2 z) := by
    simp only [FinProb.expect_add, FinProb.expect_const, FinProb.expect_const_mul,
      FinProb.prob_eq_expect_indicator]
    rw [← hlift (fun z => ((surv1Set D Z z.2).card : ℝ)),
        ← hlift (fun z => ((surv2Set D Z z.1 z.2).card : ℝ))]
    refine congrArg₂ (· + ·)
      (congrArg₂ (· + ·) rfl (congrArg _ (Finset.sum_congr rfl fun z _ => congrArg _ (by dsimp only; split_ifs <;> rfl))))
      (congrArg _ (Finset.sum_congr rfl fun z _ => congrArg _ (by dsimp only; split_ifs <;> rfl)))
  rw [hexp] at hRHS
  have hcomb :
      (2 / 1000 : ℝ) * sm +
      (localProb D).expect (fun z => ((surv1Set D Z z.2).card : ℝ)) +
      (localProb D).expect (fun z => ((surv2Set D Z z.1 z.2).card : ℝ)) +
      (2 * sm) * (localExtProb D).prob (fun z => ¬ G1 z) +
      (2 * sm) * (localExtProb D).prob (fun z => ¬ G2 z) ≤
      (2 / 1000 : ℝ) * sm +
      2 * (58 / 10000 : ℝ) * sm +
      2 * (58 / 10000 : ℝ) * sm +
      (2 * sm) * (4 / 1000 : ℝ) +
      (2 * sm) * (1 / 100000 : ℝ) := by
    gcongr
  linarith

/-- Key Step-3 expectation bound: for all `τ ∈ [L_macro, L]`,
`E_{localProb D}[|A_fresh(τ) ∩ U_old|] ≤ 0.0144 s_m`. -/
private lemma expect_freshBirthBlue_inter_Uold_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    {τ : ℕ} (hτ_ge : L_macro n ≤ τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1)) :
    (localProb D).expect (fun z =>
      open Classical in
      (((freshBirthBlue (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
        (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.U_old)).card : ℝ)) ≤
      (144 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  set L := macroBlockLen n δ₀ em
  set sm := sEpoch n δ₀ em
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have := hadm.2.1; positivity
  have hL_le_Lmax : L ≤ L_max n :=
    le_trans (macroBlockLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
  have hτ_le_Lmax : τ ≤ L_max n := le_trans hτ_le hL_le_Lmax
  -- Step A: Pointwise decomposition over birth times `t < τ`
  let exclAt : (D.R_fresh → Fin n) → MacroBlockAux n δ₀ em → ℕ → Finset (Fin n) :=
    fun Y mb t =>
      if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dm) = 0 then localWinners D Y mb else ∅
  let hitTerm : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) → ℕ → ℝ := fun z t =>
    if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
      (((freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old (localWord D z.1 z.2) t).filter (fun v =>
        hitUoldEvent D (patchDFA D.A₀ D.R_fresh z.1 true v)
          (((localWord D z.1 z.2).drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
    else 0
  let nonHitTerm : (BinaryDFA n → List Bool → ℕ → Finset (Fin n)) →
      ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) → ℕ → ℝ := fun F_sub z t =>
    if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
      ((((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t) \ exclAt z.1 z.2 t).filter (fun v =>
        hitUoldEvent D (patchDFA D.A₀ D.R_fresh z.1 true v)
          (((localWord D z.1 z.2).drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
    else 0
  let F_first : BinaryDFA n → List Bool → ℕ → Finset (Fin n) := fun A w t =>
    firstFreshAt A D.χ₀ D.S₀ D.U_old w t
  let F_uold : BinaryDFA n → List Bool → ℕ → Finset (Fin n) := fun A w t =>
    freshAt A D.χ₀ D.S₀ D.U_old w t ∩ freshBirthUold A D.χ₀ D.S₀ D.U_old w t
  let F_rem : BinaryDFA n → List Bool → ℕ → Finset (Fin n) := fun A w t =>
    freshRemAt A D.χ₀ D.S₀ D.U_old w t
  have hpt : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ em,
      (((freshBirthBlue (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
        (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.U_old)).card : ℝ) ≤
      (∑ t ∈ Finset.range τ, hitTerm z t) +
      (2 * (B_macro n : ℝ)) +
      (∑ t ∈ Finset.range τ, nonHitTerm F_uold z t) +
      (∑ t ∈ Finset.range τ, nonHitTerm F_rem z t) +
      (∑ t ∈ Finset.range τ, nonHitTerm F_first z t) := by
    intro z
    set A := patchDFA D.A₀ D.R_fresh z.1
    set w := localWord D z.1 z.2
    have hcongr := patchDFA_agrees_on_BU D z.1
    have hcover : (freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old) ⊆
        (Finset.range τ).biUnion (fun t =>
          if w[t]? = some true then
            let w_suf := (w.drop (t + 1)).take (τ - (t + 1))
            ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
              hitUoldEvent D (A true v) w_suf)).image (fun v => applyWord A w_suf (A true v))
          else ∅) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hfb, huU⟩
      rcases (Finset.mem_filter.mp hfb).2 with ⟨t, ht, hwt, v, hv, hsurv, happ⟩
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, ?_⟩
      simp only [hwt, ↓reduceIte]
      have hbl := survivesInBlue_congr hcongr.1 (fun x hx => hcongr.2 x (Or.inl hx))
        ((w.drop (t + 1)).take (τ - (t + 1))) (A true v)
      have hhit : hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))) := by
        refine ⟨hbl.1.mp hsurv, ?_⟩
        rw [← hbl.2 hsurv, happ]
        exact huU
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hhit⟩, happ⟩
    have hcard1 : ((freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card ≤
        ∑ t ∈ Finset.range τ,
          if w[t]? = some true then
            ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
              hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card
          else 0 := by
      calc ((freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card
          ≤ _ := Finset.card_le_card hcover
        _ ≤ ∑ t ∈ Finset.range τ, _ := Finset.card_biUnion_le
        _ ≤ _ := by
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs
            · exact Finset.card_image_le
            · simp
    have hsplit_t : ∀ t ∈ Finset.range τ,
        (if w[t]? = some true then
          (((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
        else 0) ≤
        hitTerm z t +
        (if w[t]? = some true then ((freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card : ℝ) else 0) +
        nonHitTerm F_uold z t + nonHitTerm F_rem z t + nonHitTerm F_first z t := by
      intro t _
      dsimp only [hitTerm, nonHitTerm]
      change (if w[t]? = some true then _ else 0) ≤
        (if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          (((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ) else 0) +
        (if w[t]? = some true then ((freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card : ℝ) else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          ((((F_uold A w t) \ exclAt z.1 z.2 t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ) else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          ((((F_rem A w t) \ exclAt z.1 z.2 t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ) else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          ((((F_first A w t) \ exclAt z.1 z.2 t).filter (fun v =>
            hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ) else 0)
      by_cases hwt : w[t]? = some true
      · by_cases hhit : isHitStepAt D z.1 z.2 t
        · have hnn1 : 0 ≤ ((freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card : ℝ) := Nat.cast_nonneg _
          simp only [hwt, hhit, not_true_eq_false, false_and, and_self, ↓reduceIte, add_zero]
          linarith only [hnn1]
        · simp only [hwt, hhit, not_false_eq_true, false_and, true_and, ↓reduceIte, zero_add]
          set w_suf := (w.drop (t + 1)).take (τ - (t + 1))
          set P_ev : Fin n → Prop := fun v => hitUoldEvent D (A true v) w_suf
          have hsub : (freshAt A D.χ₀ D.S₀ D.U_old w t).filter P_ev ⊆
              (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2) ∪
              ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev) ∪
              ((F_rem A w t \ exclAt z.1 z.2 t).filter P_ev) ∪
              ((F_first A w t \ exclAt z.1 z.2 t).filter P_ev) := by
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hfr, hP⟩
            by_cases hex : v ∈ exclAt z.1 z.2 t
            · have hwin : v ∈ localWinners D z.1 z.2 := by
                dsimp only [exclAt] at hex; split_ifs at hex; exact hex; simp at hex
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨hfr, hwin⟩)))
            · by_cases h1 : v ∈ firstFreshAt A D.χ₀ D.S₀ D.U_old w t
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h1, hex⟩, hP⟩)
              · by_cases h2 : v ∈ freshBirthUold A D.χ₀ D.S₀ D.U_old w t
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hfr, h2⟩, hex⟩, hP⟩)))
                · have h3 : v ∈ freshRemAt A D.χ₀ D.S₀ D.U_old w t :=
                    Finset.mem_sdiff.mpr ⟨hfr, by simp [h1, h2]⟩
                  exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h3, hex⟩, hP⟩))
          have hcard_le : ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter P_ev).card ≤
              (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card +
              ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev).card +
              ((F_rem A w t \ exclAt z.1 z.2 t).filter P_ev).card +
              ((F_first A w t \ exclAt z.1 z.2 t).filter P_ev).card := by
            calc ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter P_ev).card
                ≤ _ := Finset.card_le_card hsub
              _ ≤ _ := by
                  have c1 := Finset.card_union_le
                    ((freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2) ∪
                      ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev) ∪
                      ((F_rem A w t \ exclAt z.1 z.2 t).filter P_ev))
                    ((F_first A w t \ exclAt z.1 z.2 t).filter P_ev)
                  have c2 := Finset.card_union_le
                    ((freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2) ∪
                      ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev))
                    ((F_rem A w t \ exclAt z.1 z.2 t).filter P_ev)
                  have c3 := Finset.card_union_le
                    (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2)
                    ((F_uold A w t \ exclAt z.1 z.2 t).filter P_ev)
                  omega
          exact_mod_cast hcard_le
      · simp only [hwt, and_false, ↓reduceIte, add_zero, le_refl]
    have hwin_sum : (∑ t ∈ Finset.range τ,
        if w[t]? = some true then ((freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card : ℝ) else 0) ≤
        2 * (B_macro n : ℝ) := by
      have h1 := sum_freshAt_inter_le A D.χ₀ D.S₀ D.U_old (localWinners D z.1 z.2) w (τ := τ)
        (by rw [localWord_length]; exact hτ_le)
      have h2 := (localWinners_spec D z.1 z.2).1
      have hcast : (∑ t ∈ Finset.range τ,
          if w[t]? = some true then ((freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card : ℝ) else 0) =
          ((∑ t ∈ Finset.range τ,
            if w[t]? = some true then (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card else 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
      rw [hcast]
      exact_mod_cast le_trans h1 h2
    have hcard1R : (((freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card : ℝ) ≤
        ∑ t ∈ Finset.range τ,
          if w[t]? = some true then
            (((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
              hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
          else 0 := by
      have hcast : (∑ t ∈ Finset.range τ,
          if w[t]? = some true then
            (((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
              hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card : ℝ)
          else 0) =
          ((∑ t ∈ Finset.range τ,
            if w[t]? = some true then
              ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
                hitUoldEvent D (A true v) ((w.drop (t + 1)).take (τ - (t + 1))))).card
            else 0 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
      rw [hcast]; exact_mod_cast hcard1
    have hsum_le := Finset.sum_le_sum hsplit_t
    simp only [Finset.sum_add_distrib] at hsum_le
    linarith
  -- Step B: Take expectations of each of the 5 sums
  have hE_le := (localProb D).expect_mono hpt
  simp only [FinProb.expect_add, FinProb.expect_const, FinProb.expect_sum] at hE_le
  -- Reindexing helper: ∑_{t < τ} muHitUold D (τ - (t + 1)) = ∑_{d < τ} muHitUold D d
  have hsum_mu_reindex : ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) =
      ∑ d ∈ Finset.range τ, muHitUold D d := by
    refine Finset.sum_nbij (fun t => τ - (t + 1)) ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
    · intro t₁ ht₁ t₂ ht₂ h
      dsimp only at h
      have h1 := Finset.mem_range.mp ht₁
      have h2 := Finset.mem_range.mp ht₂
      omega
    · intro d hd
      have hd' := Finset.mem_range.mp hd
      exact ⟨τ - 1 - d, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro _ _; rfl
  have hsum_mu : ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) ≤ (493 / 10000 : ℝ) := by
    rw [hsum_mu_reindex]
    exact sum_muHitUold_le D hτ_le_Lmax
  -- Term 1: Hit
  have hE_hit : ∑ t ∈ Finset.range τ, (localProb D).expect (fun z => hitTerm z t) ≤
      2 * alphaTilt ^ 2 * M_ub * sm * (493 / 10000 : ℝ) := by
    calc ∑ t ∈ Finset.range τ, (localProb D).expect (fun z => hitTerm z t)
        ≤ ∑ t ∈ Finset.range τ, 2 * alphaTilt ^ 2 * M_ub * sm * muHitUold D (τ - (t + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          exact birth_subprob_domination_hit hadm D t τ (Finset.mem_range.mp ht) hτ_le (hitUoldEvent D)
      _ = 2 * alphaTilt ^ 2 * M_ub * sm * ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * alphaTilt ^ 2 * M_ub * sm * (493 / 10000 : ℝ) := by
          have hM : 0 ≤ M_ub := by unfold M_ub; norm_num
          have hα : 0 ≤ alphaTilt := alphaTilt_nonneg
          gcongr
  -- Term 2: Pos-B excl ≤ 2 * B_macro ≤ 0.00002 * sm
  have h2B : 2 * (B_macro n : ℝ) ≤ (2 / 100000 : ℝ) * sm := by
    have h1 : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have hL1 : (1 : ℝ) ≤ (L_max n : ℝ) := by
      have := Step1.L_max_ge_1000 hadm.1; linarith
    have hL3 : (1 : ℝ) ≤ (L_max n : ℝ) ^ 3 := one_le_pow₀ hL1
    have hB_nn : (0 : ℝ) ≤ (B_macro n : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Term 3: freshBirthUold
  have hE_uold : ∑ t ∈ Finset.range τ, (localProb D).expect (fun z => nonHitTerm F_uold z t) ≤
      Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm) * (493 / 10000 : ℝ) := by
    have hL2_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; norm_num
    have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
    calc ∑ t ∈ Finset.range τ, (localProb D).expect (fun z => nonHitTerm F_uold z t)
        ≤ ∑ t ∈ Finset.range τ, Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm) * muHitUold D (τ - (t + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_lt : t < τ := Finset.mem_range.mp ht
          have hdom := birth_subprob_domination_nonHit_uncond hadm D t τ ht_lt hτ_le F_uold
            (fun Y mb => Finset.inter_subset_left)
            (fun Y₁ Y₂ w₁ w₂ hw hY => by
              dsimp only [F_uold]
              rw [freshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY t le_rfl,
                  freshBirthUold_adapted D t Y₁ Y₂ w₁ w₂ hw hY])
            (hitUoldEvent D)
          have hcard_le : (localProb D).expect (fun z =>
              ((F_uold (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) ≤
              (1003 / 10000 : ℝ) * sm := by
            calc (localProb D).expect (fun z =>
                  ((F_uold (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ))
                ≤ (localProb D).expect (fun z =>
                    ((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                      (localWord D z.1 z.2) t).card : ℝ)) := by
                  refine (localProb D).expect_mono fun z => ?_
                  exact_mod_cast Finset.card_le_card Finset.inter_subset_right
              _ ≤ (1003 / 10000 : ℝ) * sm :=
                  step2_Abirth_Uold_expect_le hadm D t (le_trans (le_of_lt ht_lt) hτ_le)
          have hμ_nn := muHitUold_nonneg D (τ - (t + 1))
          exact le_trans hdom (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_le (mul_nonneg hL2_nn hα_nn)) hμ_nn)
      _ = Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm) *
            ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm) * (493 / 10000 : ℝ) := by
          gcongr
  -- Term 4: freshRemAt
  have hE_rem : ∑ t ∈ Finset.range τ, (localProb D).expect (fun z => nonHitTerm F_rem z t) ≤
      Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * (493 / 10000 : ℝ) := by
    have hL2_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; norm_num
    have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
    calc ∑ t ∈ Finset.range τ, (localProb D).expect (fun z => nonHitTerm F_rem z t)
        ≤ ∑ t ∈ Finset.range τ, Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * muHitUold D (τ - (t + 1)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_lt : t < τ := Finset.mem_range.mp ht
          have hdom := birth_subprob_domination_nonHit_uncond hadm D t τ ht_lt hτ_le F_rem
            (fun Y mb => Finset.sdiff_subset)
            (fun Y₁ Y₂ w₁ w₂ hw hY => freshRemAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY)
            (hitUoldEvent D)
          have hstep1 := step1_Ffresh_rem_expect_le hadm D t (lt_of_lt_of_le ht_lt hτ_le)
          have hμ_nn := muHitUold_nonneg D (τ - (t + 1))
          exact le_trans hdom (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hL2_nn hα_nn)) hμ_nn)
      _ = Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) *
            ∑ t ∈ Finset.range τ, muHitUold D (τ - (t + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * (493 / 10000 : ℝ) := by
          gcongr
  -- Term 5: firstFreshAt split at `tPad n`
  have hE_first : ∑ t ∈ Finset.range τ, (localProb D).expect (fun z => nonHitTerm F_first z t) ≤
      Lambda2 * (6 / 100000 : ℝ) * (2 * sm) +
      Lambda2 * (44 / 10000 : ℝ) * ((335 / 10000 : ℝ) * sm) := by
    have hL2_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; norm_num
    have htPad_le_τ : tPad n ≤ τ := le_trans (by unfold L_macro; omega) hτ_ge
    have hsplit : Finset.range τ = Finset.range (tPad n) ∪ Finset.Ico (tPad n) τ := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (tPad n)) (Finset.Ico (tPad n) τ) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := Finset.mem_range.mp ht1
      have h2 := (Finset.mem_Ico.mp ht2).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfirst_term : ∀ t < τ,
        (localProb D).expect (fun z => nonHitTerm F_first z t) ≤
          Lambda2 *
            (localProb D).expect (fun z =>
              if (localWord D z.1 z.2)[t]? = some true then
                ((F_first (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
              else 0) * muHitUold D (τ - (t + 1)) := by
      intro t ht_lt
      exact birth_subprob_domination_nonHit_cond hadm D t τ ht_lt hτ_le F_first
        (fun Y mb => Finset.filter_subset _ _)
        (fun Y₁ Y₂ w₁ w₂ hw hY => firstFreshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY)
        (hitUoldEvent D)
    have hpart_early : ∑ t ∈ Finset.range (tPad n), (localProb D).expect (fun z => nonHitTerm F_first z t) ≤
        Lambda2 * (6 / 100000 : ℝ) * (2 * sm) := by
      calc ∑ t ∈ Finset.range (tPad n), (localProb D).expect (fun z => nonHitTerm F_first z t)
          ≤ ∑ t ∈ Finset.range (tPad n),
              Lambda2 * (6 / 100000 : ℝ) *
                (localProb D).expect (fun z =>
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((F_first (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_pad : t < tPad n := Finset.mem_range.mp ht
            have ht_lt : t < τ := lt_of_lt_of_le ht_pad htPad_le_τ
            have hd_ge : D_nu ≤ τ - (t + 1) := by unfold L_macro at hτ_ge; omega
            have hmu := muHitUold_le_ge_Dnu D hd_ge
            have hnn : 0 ≤ (localProb D).expect (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((F_first (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
                else 0) :=
              Finset.sum_nonneg fun z _ => mul_nonneg ((localProb D).nonneg z) (by dsimp only; split_ifs <;> positivity)
            calc (localProb D).expect (fun z => nonHitTerm F_first z t)
                ≤ Lambda2 * _ * muHitUold D (τ - (t + 1)) := hfirst_term t ht_lt
              _ ≤ Lambda2 * _ * (6 / 100000 : ℝ) := by gcongr
              _ = Lambda2 * (6 / 100000 : ℝ) * _ := by ring
        _ = Lambda2 * (6 / 100000 : ℝ) *
              (localProb D).expect (fun z =>
                ∑ t ∈ Finset.range (tPad n),
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((F_first (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by
            rw [← Finset.mul_sum, FinProb.expect_sum]
        _ ≤ Lambda2 * (6 / 100000 : ℝ) * (2 * sm) := by
            gcongr
            calc (localProb D).expect _
                ≤ (localProb D).expect (fun _ => (D.S₀.card : ℝ)) := by
                  refine (localProb D).expect_mono fun z => ?_
                  have h0 := sum_firstFreshAt_le_S0 (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) (Finset.range (tPad n))
                  have hcast : (∑ t ∈ Finset.range (tPad n),
                      if (localWord D z.1 z.2)[t]? = some true then
                        ((F_first (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
                      else 0) =
                      ((∑ t ∈ Finset.range (tPad n),
                        if (localWord D z.1 z.2)[t]? = some true then
                          (F_first (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card
                        else 0 : ℕ) : ℝ) := by
                    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> simp
                  rw [hcast]; exact_mod_cast h0
              _ = (D.S₀.card : ℝ) := FinProb.expect_const _ _
              _ ≤ 2 * sm := D.hS0
    have hpart_late : ∑ t ∈ Finset.Ico (tPad n) τ, (localProb D).expect (fun z => nonHitTerm F_first z t) ≤
        Lambda2 * (44 / 10000 : ℝ) * ((335 / 10000 : ℝ) * sm) := by
      calc ∑ t ∈ Finset.Ico (tPad n) τ, (localProb D).expect (fun z => nonHitTerm F_first z t)
          ≤ ∑ t ∈ Finset.Ico (tPad n) τ,
              Lambda2 * (44 / 10000 : ℝ) *
                (localProb D).expect (fun z =>
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((F_first (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht_lt : t < τ := (Finset.mem_Ico.mp ht).2
            have hmu := muHitUold_le_44e4 D (τ - (t + 1))
            have hnn : 0 ≤ (localProb D).expect (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((F_first (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
                else 0) :=
              Finset.sum_nonneg fun z _ => mul_nonneg ((localProb D).nonneg z) (by dsimp only; split_ifs <;> positivity)
            calc (localProb D).expect (fun z => nonHitTerm F_first z t)
                ≤ Lambda2 * _ * muHitUold D (τ - (t + 1)) := hfirst_term t ht_lt
              _ ≤ Lambda2 * _ * (44 / 10000 : ℝ) := by gcongr
              _ = Lambda2 * (44 / 10000 : ℝ) * _ := by ring
        _ = Lambda2 * (44 / 10000 : ℝ) *
              (localProb D).expect (fun z =>
                ∑ t ∈ Finset.Ico (tPad n) τ,
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((F_first (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by
            rw [← Finset.mul_sum, FinProb.expect_sum]
        _ ≤ Lambda2 * (44 / 10000 : ℝ) * ((335 / 10000 : ℝ) * sm) := by
            gcongr
            exact expect_sum_firstFreshAt_tail_le hadm D hτ_le
    linarith
  -- Combine all 5 bounds numerically
  have hnum :
      2 * alphaTilt ^ 2 * M_ub * (493 / 10000 : ℝ) +
      (2 / 100000 : ℝ) +
      Lambda2 * alphaTilt * (1003 / 10000 : ℝ) * (493 / 10000 : ℝ) +
      Lambda2 * alphaTilt * (58 / 100 : ℝ) * (493 / 10000 : ℝ) +
      Lambda2 * (6 / 100000 : ℝ) * 2 +
      Lambda2 * (44 / 10000 : ℝ) * (335 / 10000 : ℝ) ≤ (144 / 10000 : ℝ) := by
    unfold Lambda2 alphaTilt M_ub; norm_num
  have hcomb :
      (localProb D).expect (fun z =>
        (((freshBirthBlue (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
          (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.U_old)).card : ℝ)) ≤
      (2 * alphaTilt ^ 2 * M_ub * (493 / 10000 : ℝ) +
        (2 / 100000 : ℝ) +
        Lambda2 * alphaTilt * (1003 / 10000 : ℝ) * (493 / 10000 : ℝ) +
        Lambda2 * alphaTilt * (58 / 100 : ℝ) * (493 / 10000 : ℝ) +
        Lambda2 * (6 / 100000 : ℝ) * 2 +
        Lambda2 * (44 / 10000 : ℝ) * (335 / 10000 : ℝ)) * sm := by
    linarith
  exact le_trans hcomb (mul_le_mul_of_nonneg_right hnum hsm_nn)

/-! ## Section 3: Deterministic Non-Starvation & `step3_local_starvation_expect_le` -/

/-- Deterministic non-starvation on the 5 good events at checkpoint `k`. -/
private lemma not_starved_of_good_events {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (Z : Finset (Fin n)) (hZcard : Z.card ≤ K_Z n)
    (Y Y_res : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    (k : Fin (B_macro n))
    (hG1 : goodTildeBlock D (localWordFn D Y mb) (tildeY D Y Y_res mb))
    (hG2 : monotoneLagFree (tEarly n) (localWord D Y mb))
    (hB1 : ((surv1Set D Z mb).card : ℝ) + ((surv2Set D Z Y mb).card : ℝ) ≤
      (20 / 100 : ℝ) * sEpoch n δ₀ (m.1 + 1))
    (hB2 : ((freshBirthUold (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old
      (localWord D Y mb) (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))).card : ℝ) ≤
      (41 / 100 : ℝ) * sEpoch n δ₀ (m.1 + 1))
    (hB3 : open Classical in
      (((freshBirthBlue (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old
        (localWord D Y mb) (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))).filter
        (fun v => v ∈ D.U_old)).card : ℝ) ≤
      (70 / 1000 : ℝ) * sEpoch n δ₀ (m.1 + 1)) :
    let st := localRun D Y mb (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
    ¬ (sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
       (freshRedSet D.χ₀ st.S st.U).card < rEpoch n δ₀ (m.1 + 1)) := by
  classical
  intro st ⟨hS_gt, hfr_lt⟩
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let L := macroBlockLen n δ₀ em
  let sm := sEpoch n δ₀ em
  let τ := L_macro n + k.1 * (1 + dm)
  let A := patchDFA D.A₀ D.R_fresh Y
  let Y_t := tildeY D Y Y_res mb
  let A_t := patchDFA D.A₀ D.R_fresh Y_t
  let w := localWord D Y mb
  have hτ_le_L : τ ≤ L := by
    unfold τ L macroBlockLen
    have hk := k.isLt
    nlinarith
  have hτ_ge_tPad : tPad n ≤ τ := by unfold τ L_macro; omega
  have hτ_le_w : τ ≤ w.length := by rw [localWord_length]; exact hτ_le_L
  have hL_le_Lmax : L ≤ L_max n :=
    le_trans (macroBlockLen_le_L_max_sub_one hadm (Nat.succ_le_of_lt m.isLt)) (Nat.sub_le _ _)
  have hsm_ge_4e7 : (40000000 : ℝ) ≤ sm :=
    le_trans (le_trans (le_max_left _ _) hadm.2.2.2.2.2)
      (sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt))
  have h5BL3 : 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 ≤ (1 / 10000 : ℝ) * sm := by
    have h1 : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have h3 : 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 ≤ 5 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by
      gcongr
    have hnn : 0 ≤ (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 := by positivity
    linarith only [h1, h2, h3, hnn]
  have hHq_le : ((HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
    have h0 := HqSet_card_le A_t D.χ₀ D.S₀ D.U_old Z w τ
    have h1 : 1000 * ((L_max n : ℝ) + 1) * (K_Z n : ℝ) ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm :=
      sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt)
    have h3 : ((τ + 1 : ℕ) : ℝ) * (Z.card : ℝ) ≤ ((L_max n : ℝ) + 1) * (K_Z n : ℝ) := by
      push_cast; gcongr
      exact_mod_cast le_trans hτ_le_L hL_le_Lmax
    have h0R : ((HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ).card : ℝ) ≤ ((τ + 1 : ℕ) : ℝ) * (Z.card : ℝ) := by
      exact_mod_cast h0
    linarith only [h0R, h1, h2, h3]
  have hdiff := local_vs_tilde_diff hadm D Y Y_res mb
  have hst_eq := localRun_eq_detRun_localWord D Y mb τ hτ_le_L
  -- Step 1: `|S̃(τ)| ≥ 0.9999 s_m`
  have hS_tilde_ge : (9999 / 10000 : ℝ) * sm < ((detStateAt A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) := by
    have hcard_sdiff : (detStateAt A D.χ₀ D.S₀ D.U_old w τ).card ≤
        (detStateAt A_t D.χ₀ D.S₀ D.U_old w τ).card +
        (detStateAt A D.χ₀ D.S₀ D.U_old w τ \ detStateAt A_t D.χ₀ D.S₀ D.U_old w τ).card := by
      have hsub : detStateAt A D.χ₀ D.S₀ D.U_old w τ ⊆
          detStateAt A_t D.χ₀ D.S₀ D.U_old w τ ∪
          (detStateAt A D.χ₀ D.S₀ D.U_old w τ \ detStateAt A_t D.χ₀ D.S₀ D.U_old w τ) := by
        intro x hx; by_cases h : x ∈ detStateAt A_t D.χ₀ D.S₀ D.U_old w τ <;> simp [hx, h]
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h4BL : (detStateAt A D.χ₀ D.S₀ D.U_old w τ \ detStateAt A_t D.χ₀ D.S₀ D.U_old w τ).card ≤
        4 * B_macro n * L := (hdiff.2.1 τ hτ_le_L).1
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
      have : 1 ≤ D_nu := by unfold D_nu; omega
      have : D_nu ≤ L := by unfold L macroBlockLen L_macro; omega
      exact_mod_cast le_trans ‹1 ≤ D_nu› ‹D_nu ≤ L›
    have h4BL_le : 4 * (B_macro n : ℝ) * (L : ℝ) ≤ 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
      have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL1]
      have hL3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by nlinarith only [hL1, hL2]
      have hB_nn : (0 : ℝ) ≤ (B_macro n : ℝ) := Nat.cast_nonneg _
      nlinarith only [hL1, hL3, hB_nn]
    have hS_A : sm < ((detStateAt A D.χ₀ D.S₀ D.U_old w τ).card : ℝ) := by
      unfold detStateAt
      rw [← hst_eq.1]
      exact hS_gt
    have hcard_R : ((detStateAt A D.χ₀ D.S₀ D.U_old w τ).card : ℝ) ≤
        ((detStateAt A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) + 4 * (B_macro n : ℝ) * (L : ℝ) := by
      exact_mod_cast le_trans hcard_sdiff (Nat.add_le_add_left h4BL _)
    linarith only [hS_A, hcard_R, h4BL_le, h5BL3]
  -- Step 2: Covering `S̃(τ)` via `trajectory_cover_of_monotoneLagFree`
  have hcover_S : detStateAt A_t D.χ₀ D.S₀ D.U_old w τ ⊆
      HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ ∪
      rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ ∪
      (surv1Set D Z mb).image (applyWord A_t (w.take τ)) ∪
      (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))) ∪
      freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ ∪
      freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ := by
    intro z hz
    have hz_img : z ∈ D.S₀.image (applyWord A_t (w.take τ)) := by
      unfold detStateAt at hz; rwa [detRun_S_eq_image] at hz
    rcases Finset.mem_image.mp hz_img with ⟨x₀, hx₀, rfl⟩
    have hdiff_late : detStateAt A D.χ₀ D.S₀ D.U_old w (tLate n) =
        detStateAt A_t D.χ₀ D.S₀ D.U_old w (tLate n) :=
      (hdiff.1 (tLate n) (by unfold L_macro tPad tLate; omega)).1
    have hcov := trajectory_cover_of_monotoneLagFree D Z Y Y_t mb w τ hτ_ge_tPad hτ_le_w
      (fun j hj => localWord_take_pad D Y mb hj) hG2 hdiff_late x₀ hx₀
    rcases hcov with h1 | h2 | h3 | h4 | h5
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h1))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ h2))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ h3)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h4))
    · rcases h5 with ⟨t, ht, hwt, hfr, hsurvBU⟩
      have ht_len : t < w.length := lt_of_lt_of_le ht hτ_le_w
      have hwt_val : w[t] = true := by
        have := List.getElem?_eq_getElem ht_len
        rw [this] at hwt; exact Option.some.inj hwt
      have happ_split : applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1)))
          (A_t true (applyWord A_t (w.take t) x₀)) = applyWord A_t (w.take τ) x₀ := by
        have htake : w.take τ = (w.take t ++ [w[t]]) ++ (w.drop (t + 1)).take (τ - (t + 1)) := by
          rw [list_take_eq_take_append_slice (Nat.succ_le_of_lt ht), list_take_succ_of_lt ht_len]
        have happ_sing : ∀ (c : Bool) (x : Fin n), applyWord A_t [c] x = A_t c x := fun _ _ => rfl
        rw [htake, applyWord_append, applyWord_append, happ_sing, hwt_val]
      by_cases hbl : survivesInBlue A_t D.χ₀ ((w.drop (t + 1)).take (τ - (t + 1)))
          (A_t true (applyWord A_t (w.take t) x₀))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hz, t, ht, hwt, applyWord A_t (w.take t) x₀, hfr, hbl, happ_split⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hz, t, ht, hwt, applyWord A_t (w.take t) x₀, hfr, hsurvBU, hbl, happ_split⟩))
  have hS_tilde_le : ((detStateAt A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) ≤
      ((HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ).card : ℝ) +
      ((rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) +
      ((surv1Set D Z mb).card : ℝ) +
      ((surv2Set D Z Y mb).card : ℝ) +
      ((freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) +
      ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) := by
    have hnat : (detStateAt A_t D.χ₀ D.S₀ D.U_old w τ).card ≤
        (HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ).card +
        (rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ).card +
        (surv1Set D Z mb).card +
        (surv2Set D Z Y mb).card +
        (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ).card +
        (freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).card := by
      have c0 := Finset.card_le_card hcover_S
      have c1 := Finset.card_union_le
        (HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ ∪
          rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ ∪
          (surv1Set D Z mb).image (applyWord A_t (w.take τ)) ∪
          (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))) ∪
          freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ)
        (freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ)
      have c2 := Finset.card_union_le
        (HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ ∪
          rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ ∪
          (surv1Set D Z mb).image (applyWord A_t (w.take τ)) ∪
          (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))))
        (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ)
      have c3 := Finset.card_union_le
        (HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ ∪
          rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ ∪
          (surv1Set D Z mb).image (applyWord A_t (w.take τ)))
        ((surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))))
      have c4 := Finset.card_union_le
        (HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ ∪
          rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ)
        ((surv1Set D Z mb).image (applyWord A_t (w.take τ)))
      have c5 := Finset.card_union_le
        (HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ)
        (rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ)
      have i1 : ((surv1Set D Z mb).image (applyWord A_t (w.take τ))).card ≤ (surv1Set D Z mb).card :=
        Finset.card_image_le
      have i2 : ((surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n)))).card ≤
          (surv2Set D Z Y mb).card := Finset.card_image_le
      omega
    exact_mod_cast hnat
  have hrare : ((rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
    have h0 := hG1.2.1 τ hτ_le_L; rwa [list_ofFn_localWordFn] at h0
  have huold_tilde : ((freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) ≤ (4101 / 10000 : ℝ) * sm := by
    have h0 : ((freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) ≤
        ((freshBirthUold A D.χ₀ D.S₀ D.U_old w τ).card : ℝ) + 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
      exact_mod_cast hdiff.2.2.2.2.2.1 τ hτ_le_L
    linarith only [h0, hB2, h5BL3]
  have hAfresh_ge : (3878 / 10000 : ℝ) * sm < ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) := by
    linarith only [hS_tilde_ge, hS_tilde_le, hHq_le, hrare, hB1, huold_tilde]
  -- Step 3: `goodTildeBlock` clause 4 gives `|Ã_fresh(τ) ∩ R| ≥ 0.0783 s_m`
  have hAfresh_red : (783 / 10000 : ℝ) * sm ≤
      (((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => D.χ₀ v = false)).card : ℝ) := by
    have h0 := hG1.2.2.2 τ hτ_le_L
    rw [list_ofFn_localWordFn] at h0
    linarith only [h0, hAfresh_ge]
  -- Step 4: Subtract `ΔŨ` and `U_old` to get `|freshAt A τ| ≥ 0.007 s_m > r_m`
  have hred_cover : (freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => D.χ₀ v = false) ⊆
      freshAt A_t D.χ₀ D.S₀ D.U_old w τ ∪
      freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old w τ ∪
      (freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hfb, hred⟩
    have hmemS : v ∈ detStateAt A_t D.χ₀ D.S₀ D.U_old w τ := (Finset.mem_filter.mp hfb).1
    by_cases hU0 : v ∈ D.U_old
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfb, hU0⟩)
    · by_cases hrev : v ∈ detRevAt A_t D.χ₀ D.S₀ D.U_old w τ
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hfb, Finset.mem_sdiff.mpr ⟨hrev, hU0⟩⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hmemS, hred, hrev⟩))
  have hred_le : (((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => D.χ₀ v = false)).card : ℝ) ≤
      ((freshAt A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) +
      ((freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) +
      (((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card : ℝ) := by
    have hnat : ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => D.χ₀ v = false)).card ≤
        (freshAt A_t D.χ₀ D.S₀ D.U_old w τ).card +
        (freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old w τ).card +
        ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card := by
      have c0 := Finset.card_le_card hred_cover
      have c1 := Finset.card_union_le
        (freshAt A_t D.χ₀ D.S₀ D.U_old w τ ∪ freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old w τ)
        ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old))
      have c2 := Finset.card_union_le
        (freshAt A_t D.χ₀ D.S₀ D.U_old w τ)
        (freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old w τ)
      omega
    exact_mod_cast hnat
  have hhitDU : ((freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm := by
    have h0 := hG1.2.2.1 τ hτ_le_L; rwa [list_ofFn_localWordFn] at h0
  have hfbU_tilde : (((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card : ℝ) ≤
      (701 / 10000 : ℝ) * sm := by
    have h0 : (((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card : ℝ) ≤
        (((freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card : ℝ) +
        5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
      exact_mod_cast hdiff.2.2.2.2.2.2 τ hτ_le_L
    linarith only [h0, hB3, h5BL3]
  have hfr_diff : ((freshAt A_t D.χ₀ D.S₀ D.U_old w τ).card : ℝ) ≤
      ((freshAt A D.χ₀ D.S₀ D.U_old w τ).card : ℝ) + 5 * (B_macro n : ℝ) * (L : ℝ) ^ 3 := by
    exact_mod_cast hdiff.2.2.2.2.1 τ hτ_le_L
  have hfr_A_ge : (71 / 10000 : ℝ) * sm ≤ ((freshAt A D.χ₀ D.S₀ D.U_old w τ).card : ℝ) := by
    linarith only [hAfresh_red, hred_le, hhitDU, hfbU_tilde, hfr_diff, h5BL3]
  have hrm_le : (rEpoch n δ₀ em : ℝ) ≤ (26 / 10000 : ℝ) * sm := by
    unfold rEpoch
    have hceil : (Nat.ceil (sm / 400) : ℝ) < sm / 400 + 1 := Nat.ceil_lt_add_one (by linarith only [hsm_ge_4e7])
    linarith only [hceil, hsm_ge_4e7]
  have hfr_eq : freshRedSet D.χ₀ st.S st.U = freshAt A D.χ₀ D.S₀ D.U_old w τ := by
    unfold freshAt detStateAt detRevAt
    rw [← hst_eq.1, ← hst_eq.2]
  have hfr_ltR : ((freshAt A D.χ₀ D.S₀ D.U_old w τ).card : ℝ) < (rEpoch n δ₀ em : ℝ) := by
    rw [← hfr_eq]; exact_mod_cast hfr_lt
  linarith only [hfr_A_ge, hrm_le, hfr_ltR, hsm_ge_4e7]

/-- Per-checkpoint starvation probability bound: `P(starved at k) ≤ 0.58`. -/
private lemma prob_starved_at_k_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k : Fin (B_macro n)) :
    (localProb D).prob (fun z =>
      let st := localRun D z.1 z.2 (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
      sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
      (freshRedSet D.χ₀ st.S st.U).card < rEpoch n δ₀ (m.1 + 1)) ≤
      (58 / 100 : ℝ) := by
  classical
  obtain ⟨Z, hZcard, hZrow⟩ := D.hEpad
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  set τ := L_macro n + k.1 * (1 + dm)
  set sm := sEpoch n δ₀ em
  have hτ_ge : L_macro n ≤ τ := by unfold τ; omega
  have hτ_le : τ ≤ macroBlockLen n δ₀ em := by
    unfold τ macroBlockLen; have := k.isLt; nlinarith
  have hsm_pos : 0 < sm := by
    have h1 : (40000000 : ℝ) ≤ sm :=
      le_trans (le_trans (le_max_left _ _) hadm.2.2.2.2.2)
        (sEpoch_antitone n (le_of_lt hadm.2.1) (Nat.succ_le_of_lt m.isLt))
    linarith
  -- Lift probability to `localExtProb D`
  have hlift_prob : ∀ E : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) → Prop,
      (localProb D).prob E = (localExtProb D).prob (fun z => E z.1) := by
    intro E
    unfold localExtProb
    simp_rw [FinProb.prob_eq_expect_indicator]
    have h := FinProb.expect_prod_eq_mul (localProb D)
      (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n)))
      (fun z => if E z then (1 : ℝ) else 0) (fun _ => 1)
    simpa [FinProb.expect_const] using h.symm
  rw [hlift_prob]
  let E1 : (((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n)) → Prop :=
    fun z => ¬ goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)
  let E2 : (((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n)) → Prop :=
    fun z => ¬ monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2)
  let E3 : (((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n)) → Prop :=
    fun z => (20 / 100 : ℝ) * sm ≤ ((surv1Set D Z z.1.2).card : ℝ) + ((surv2Set D Z z.1.1 z.1.2).card : ℝ)
  let E4 : (((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n)) → Prop :=
    fun z => (41 / 100 : ℝ) * sm ≤
      ((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old
        (localWord D z.1.1 z.1.2) τ).card : ℝ)
  let E5 : (((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n)) → Prop :=
    fun z => (70 / 1000 : ℝ) * sm ≤
      (((freshBirthBlue (patchDFA D.A₀ D.R_fresh z.1.1) D.χ₀ D.S₀ D.U_old
        (localWord D z.1.1 z.1.2) τ).filter (fun v => v ∈ D.U_old)).card : ℝ)
  have hsub : (localExtProb D).prob (fun z =>
      let st := localRun D z.1.1 z.1.2 τ
      sm < (st.S.card : ℝ) ∧ (freshRedSet D.χ₀ st.S st.U).card < rEpoch n δ₀ em) ≤
      (localExtProb D).prob (fun z => E1 z ∨ E2 z ∨ E3 z ∨ E4 z ∨ E5 z) := by
    refine (localExtProb D).prob_mono fun z hst => ?_
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4, h5⟩
    dsimp only [E1, E2, E3, E4, E5] at h1 h2 h3 h4 h5
    push Not at h3 h4 h5
    have h1' : goodTildeBlock D (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2) :=
      not_not.mp h1
    have h2' : monotoneLagFree (tEarly n) (localWord D z.1.1 z.1.2) := not_not.mp h2
    exact not_starved_of_good_events hadm D Z hZcard z.1.1 z.2 z.1.2 k
      h1' h2' (le_of_lt h3) (le_of_lt h4) (le_of_lt h5) hst
  have hunion : (localExtProb D).prob (fun z => E1 z ∨ E2 z ∨ E3 z ∨ E4 z ∨ E5 z) ≤
      (localExtProb D).prob E1 + (localExtProb D).prob E2 + (localExtProb D).prob E3 +
      (localExtProb D).prob E4 + (localExtProb D).prob E5 := by
    have u1 := (localExtProb D).prob_or_le E1 (fun z => E2 z ∨ E3 z ∨ E4 z ∨ E5 z)
    have u2 := (localExtProb D).prob_or_le E2 (fun z => E3 z ∨ E4 z ∨ E5 z)
    have u3 := (localExtProb D).prob_or_le E3 (fun z => E4 z ∨ E5 z)
    have u4 := (localExtProb D).prob_or_le E4 E5
    linarith
  have hp1 : (localExtProb D).prob E1 ≤ (4 / 1000 : ℝ) := step1_goodTildeBlock_prob_le hadm D
  have hp2 : (localExtProb D).prob E2 ≤ (1 / 100000 : ℝ) :=
    le_trans (prob_not_monotoneLagFree_le hadm D) (n_zpow_neg12_le hadm.1)
  have hp3 : (localExtProb D).prob E3 ≤ (4 * (58 / 10000 : ℝ)) / (20 / 100 : ℝ) := by
    rw [← hlift_prob (fun z => (20 / 100 : ℝ) * sm ≤ ((surv1Set D Z z.2).card : ℝ) + ((surv2Set D Z z.1 z.2).card : ℝ))]
    have hm := (localProb D).markov
      (f := fun z => ((surv1Set D Z z.2).card : ℝ) + ((surv2Set D Z z.1 z.2).card : ℝ))
      (fun z => by positivity) (t := (20 / 100 : ℝ) * sm) (by positivity)
    have hE : (localProb D).expect (fun z => ((surv1Set D Z z.2).card : ℝ) + ((surv2Set D Z z.1 z.2).card : ℝ)) ≤
        4 * (58 / 10000 : ℝ) * sm := by
      rw [FinProb.expect_add]
      linarith [expect_surv1_le D Z hZrow, expect_surv2_le D Z hZrow]
    calc (localProb D).prob _
        ≤ (localProb D).expect _ / ((20 / 100 : ℝ) * sm) := hm
      _ ≤ (4 * (58 / 10000 : ℝ) * sm) / ((20 / 100 : ℝ) * sm) := by gcongr
      _ = (4 * (58 / 10000 : ℝ)) / (20 / 100 : ℝ) := by field_simp [hsm_pos.ne']
  have hp4 : (localExtProb D).prob E4 ≤ (1003 / 10000 : ℝ) / (41 / 100 : ℝ) := by
    rw [← hlift_prob (fun z => (41 / 100 : ℝ) * sm ≤
      ((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old (localWord D z.1 z.2) τ).card : ℝ))]
    have hm := (localProb D).markov
      (f := fun z => ((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old (localWord D z.1 z.2) τ).card : ℝ))
      (fun z => Nat.cast_nonneg _) (t := (41 / 100 : ℝ) * sm) (by positivity)
    have hE := step2_Abirth_Uold_expect_le hadm D τ hτ_le
    calc (localProb D).prob _
        ≤ (localProb D).expect _ / ((41 / 100 : ℝ) * sm) := hm
      _ ≤ ((1003 / 10000 : ℝ) * sm) / ((41 / 100 : ℝ) * sm) := by gcongr
      _ = (1003 / 10000 : ℝ) / (41 / 100 : ℝ) := by field_simp [hsm_pos.ne']
  have hp5 : (localExtProb D).prob E5 ≤ (144 / 10000 : ℝ) / (70 / 1000 : ℝ) := by
    rw [← hlift_prob (fun z => (70 / 1000 : ℝ) * sm ≤
      (((freshBirthBlue (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
        (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.U_old)).card : ℝ))]
    have hm := (localProb D).markov
      (f := fun z => (((freshBirthBlue (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
        (localWord D z.1 z.2) τ).filter (fun v => v ∈ D.U_old)).card : ℝ))
      (fun z => Nat.cast_nonneg _) (t := (70 / 1000 : ℝ) * sm) (by positivity)
    have hE := expect_freshBirthBlue_inter_Uold_le hadm D hτ_ge hτ_le
    calc (localProb D).prob _
        ≤ (localProb D).expect _ / ((70 / 1000 : ℝ) * sm) := hm
      _ ≤ ((144 / 10000 : ℝ) * sm) / ((70 / 1000 : ℝ) * sm) := by gcongr
      _ = (144 / 10000 : ℝ) / (70 / 1000 : ℝ) := by field_simp [hsm_pos.ne']
  have hnum : (4 / 1000 : ℝ) + (1 / 100000 : ℝ) +
      (4 * (58 / 10000 : ℝ)) / (20 / 100 : ℝ) +
      (1003 / 10000 : ℝ) / (41 / 100 : ℝ) +
      (144 / 10000 : ℝ) / (70 / 1000 : ℝ) ≤ (58 / 100 : ℝ) := by norm_num
  linarith

/-- Proposition 6.4(2) local bound: `E_{localProb D}[Y_q] ≤ 0.58 B_macro`. -/
theorem step3_local_starvation_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    (localProb D).expect (fun z => (localStarvedCount D z.1 z.2 : ℝ)) ≤
      (58 / 100 : ℝ) * (B_macro n : ℝ) := by
  classical
  have hcount : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
      (localStarvedCount D z.1 z.2 : ℝ) =
      ∑ k : Fin (B_macro n),
        if (let st := localRun D z.1 z.2 (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
            sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
            (freshRedSet D.χ₀ st.S st.U).card < rEpoch n δ₀ (m.1 + 1)) then (1 : ℝ) else 0 := by
    intro z
    unfold localStarvedCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [hcount]
  rw [FinProb.expect_sum]
  calc ∑ k : Fin (B_macro n),
        (localProb D).expect (fun z =>
          if (let st := localRun D z.1 z.2 (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
              sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
              (freshRedSet D.χ₀ st.S st.U).card < rEpoch n δ₀ (m.1 + 1)) then (1 : ℝ) else 0)
      = ∑ k : Fin (B_macro n),
          (localProb D).prob (fun z =>
            let st := localRun D z.1 z.2 (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
            sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
            (freshRedSet D.χ₀ st.S st.U).card < rEpoch n δ₀ (m.1 + 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [FinProb.prob_eq_expect_indicator]
          refine Finset.sum_congr rfl fun z _ => ?_
          congr 1; dsimp only; split_ifs <;> rfl
    _ ≤ ∑ _k : Fin (B_macro n), (58 / 100 : ℝ) :=
          Finset.sum_le_sum fun k _ => prob_starved_at_k_le hadm D k
    _ = (58 / 100 : ℝ) * (B_macro n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end SzykulaAvgReset
