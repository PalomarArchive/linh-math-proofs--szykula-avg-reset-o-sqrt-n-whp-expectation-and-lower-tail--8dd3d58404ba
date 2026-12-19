module

public import Phase2Prop64Defs
public import Phase2Step1
public import Phase2Step2Base
public import Phase2Step2DomHit
public import Phase2Step2DomNonHit

@[expose] public section

/-!
# Phase2Step2: Proposition 6.4 Step 2 — Fixed-Point Lineage Bound & Red-Only Reveal Budget

Assembles Proposition 6.4(1) from `Phase2Step1`, `Phase2Step2Base`, `Phase2Step2DomHit`, and
`Phase2Step2DomNonHit`:
- Section 1: Survival-to-`U_old` event `E_Uold`, exact matrix-power identity for its `ℙ_α`-measure
  `μ_{E_Uold}(d)`, sum bound `∑_{d < τ} μ_{E_Uold}(d) ≤ 0.2123`, and pointwise bound
  `μ_{E_Uold}(d) ≤ 0.01777`.
- Section 2: Adaptedness (`hadapt`) of `firstFreshAt`, `freshBirthUold ∩ freshAt`, and `freshRemAt`,
  plus deterministic counting bounds for first-time reveals and excluded hit winners.
- Section 3: Main theorems `step2_Abirth_Uold_expect_le` (`E[|A_{birth → U_old}(τ)|] ≤ 0.1003 s_m`)
  and `step2_local_reveal_expect_le` (`E[|ΔU_q|] ≤ 0.286 L s_m`).
-/

namespace SzykulaAvgReset

open Finset BigOperators Step2 Step1

/-! ## Section 1: Survival-to-`U_old` Probabilities (`μ_{E_Uold}(d)`) -/

/-- Suffix survival event `E_{U_old}(y, w_suf)`: survives in `B ∪ U_old` and hits `U_old` on at
least one `b`-step. -/
private def E_Uold {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (y : Fin n) (w_suf : List Bool) : Prop :=
  survivesInBU D.A₀ D.χ₀ D.U_old w_suf y ∧ ¬ survivesInBlue D.A₀ D.χ₀ w_suf y

/-- `ℙ_α × Unif([n])` probability of `E_Uold` at suffix length `d`. -/
private noncomputable def muEUold {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) : ℝ :=
  open Classical in
  (FinProb.uniform (Ω := Fin n)).expect (fun y =>
    (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
      if E_Uold D y (List.ofFn u) then (1 : ℝ) else 0))

private lemma matMul_assoc_step2 {n : ℕ} (M₁ M₂ M₃ : Fin n → Fin n → ℝ) (x y : Fin n) :
    matMul (matMul M₁ M₂) M₃ x y = matMul M₁ (matMul M₂ M₃) x y := by
  unfold matMul
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma matPow_succ_left_step2 {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∀ (d : ℕ) (x y : Fin n), matPow M (d + 1) x y = matMul M (matPow M d) x y
  | 0, x, y => by
      simp [matPow, matMul]
  | d + 1, x, y => by
      change matMul (matPow M (d + 1)) M x y = matMul M (matMul (matPow M d) M) x y
      rw [← matMul_assoc_step2]
      unfold matMul
      apply Finset.sum_congr rfl; intro z _
      rw [matPow_succ_left_step2 M d x z]
      rfl

private lemma rowSum_matMul_step2 {n : ℕ} (M N : Fin n → Fin n → ℝ) (x : Fin n) :
    rowSum (matMul M N) x = ∑ z : Fin n, M x z * rowSum N z := by
  unfold rowSum matMul
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.mul_sum]

private lemma wordDist_expect_survivesInBU {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) :
    ∀ (d : ℕ) (x : Fin n),
      open Classical in
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect
        (fun u => if survivesInBU A χ U (List.ofFn u) x then (1 : ℝ) else 0) =
        rowSum (matPow (matQU A χ U) d) x
  | 0, x => by
      classical
      have h1 : ∀ u : Fin 0 → Bool,
          (if survivesInBU A χ U (List.ofFn u) x then (1 : ℝ) else 0) = 1 := by
        intro u; simp [survivesInBU]
      simp_rw [h1, FinProb.expect_const]
      simp [rowSum, matPow]
  | d + 1, x => by
      classical
      obtain ⟨e, he_ofFn, he_w⟩ := wordDist_split_at (N := d + 1) (t := 0) (Nat.succ_pos d)
      let P_bit := FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one
      let P_suf := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d
      have hsplit :
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (d + 1)).expect
            (fun u => if survivesInBU A χ U (List.ofFn u) x then (1 : ℝ) else 0) =
          P_bit.expect (fun c => P_suf.expect (fun u' =>
            if survivesInBU A χ U (c :: List.ofFn u') x then (1 : ℝ) else 0)) := by
        unfold FinProb.expect
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun u _ => (e u).2)
          (fun _ _ => Finset.mem_univ _)
          (fun u₁ _ u₂ _ h => by
            apply e.injective
            apply Prod.ext
            · funext i; exact Fin.elim0 i
            · exact h)
          (fun p _ => ⟨e.symm (Fin.elim0, p), Finset.mem_univ _, by
            have := e.apply_symm_apply (Fin.elim0, p)
            exact congrArg Prod.snd this⟩) ?_
        intro u _
        have hnil : List.ofFn (e u).1 = [] := List.ofFn_zero
        have hlen0 : (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one 0).weight (e u).1 = 1 := by
          simp [FinProb.wordDist, FinProb.pi]
        rw [he_w u, hlen0, one_mul, he_ofFn u, hnil, List.nil_append, mul_assoc]
        rfl
      rw [hsplit]
      have hbit :
          P_bit.expect (fun c => P_suf.expect (fun u' =>
            if survivesInBU A χ U (c :: List.ofFn u') x then (1 : ℝ) else 0)) =
          (1 - alphaTilt) * P_suf.expect (fun u' =>
            if survivesInBU A χ U (List.ofFn u') (A false x) then (1 : ℝ) else 0) +
          (if χ x = true ∨ x ∈ U then alphaTilt else 0) * P_suf.expect (fun u' =>
            if survivesInBU A χ U (List.ofFn u') (A true x) then (1 : ℝ) else 0) := by
        unfold FinProb.expect
        rw [Fintype.sum_bool]
        simp only [P_bit, FinProb.bernoulli, survivesInBU, Bool.false_eq_true, false_implies,
          true_and, true_implies, ↓reduceIte]
        by_cases hcond : χ x = true ∨ x ∈ U
        · simp only [hcond, true_and, ↓reduceIte]
          ring
        · have hz : ∀ u' : Fin d → Bool,
              (if (χ x = true ∨ x ∈ U) ∧ survivesInBU A χ U (List.ofFn u') (A true x)
                then (1 : ℝ) else 0) = 0 := fun u' => by simp [hcond]
          simp_rw [hz, mul_zero, Finset.sum_const_zero]
          simp only [hcond, ↓reduceIte]
          ring
      rw [hbit, wordDist_expect_survivesInBU A χ U d (A false x),
        wordDist_expect_survivesInBU A χ U d (A true x)]
      have hrow : rowSum (matPow (matQU A χ U) (d + 1)) x =
          ∑ z : Fin n, matQU A χ U x z * rowSum (matPow (matQU A χ U) d) z := by
        have h1 : matPow (matQU A χ U) (d + 1) = matMul (matQU A χ U) (matPow (matQU A χ U) d) := by
          funext a b; exact matPow_succ_left_step2 (matQU A χ U) d a b
        rw [h1, rowSum_matMul_step2]
      rw [hrow]
      unfold matQU
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      by_cases hcond : χ x = true ∨ x ∈ U
      · simp [hcond]
      · simp [hcond]

private lemma matQU_empty_eq_matMB {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) :
    matQU A χ ∅ = matMB A χ := by
  funext x y
  simp [matQU, matMB]

private lemma muEUold_eq_matPow_diff {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    muEUold D d =
      (∑ x : Fin n,
        (rowSum (matPow (matQU D.A₀ D.χ₀ D.U_old) d) x -
         rowSum (matPow (matMB D.A₀ D.χ₀) d) x)) / (n : ℝ) := by
  classical
  unfold muEUold
  have hpoint : ∀ x : Fin n,
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
        if E_Uold D x (List.ofFn u) then (1 : ℝ) else 0) =
      rowSum (matPow (matQU D.A₀ D.χ₀ D.U_old) d) x -
        rowSum (matPow (matMB D.A₀ D.χ₀) d) x := by
    intro x
    have hind : ∀ u : Fin d → Bool,
        (if E_Uold D x (List.ofFn u) then (1 : ℝ) else 0) =
        (if survivesInBU D.A₀ D.χ₀ D.U_old (List.ofFn u) x then (1 : ℝ) else 0) -
        (if survivesInBlue D.A₀ D.χ₀ (List.ofFn u) x then (1 : ℝ) else 0) := by
      intro u
      unfold E_Uold
      by_cases hB : survivesInBlue D.A₀ D.χ₀ (List.ofFn u) x
      · have hBU : survivesInBU D.A₀ D.χ₀ D.U_old (List.ofFn u) x :=
          isBlueSafe_imp_survivesInBU D.A₀ D.χ₀ D.U_old (List.ofFn u) x
            ((survivesInBlue_iff_isBlueSafe D.A₀ D.χ₀ (List.ofFn u) x).mp hB)
        simp [hB, hBU]
      · by_cases hBU : survivesInBU D.A₀ D.χ₀ D.U_old (List.ofFn u) x
        · simp [hB, hBU]
        · simp [hB, hBU]
    simp_rw [hind]
    rw [FinProb.expect_sub, wordDist_expect_survivesInBU D.A₀ D.χ₀ D.U_old d x]
    have hblue := wordDist_expect_survivesInBU D.A₀ D.χ₀ ∅ d x
    rw [matQU_empty_eq_matMB] at hblue
    exact congrArg (rowSum (matPow (matQU D.A₀ D.χ₀ D.U_old) d) x - ·) hblue
  simp_rw [hpoint]
  unfold FinProb.expect FinProb.uniform
  simp only [Fintype.card_fin]
  rw [← Finset.mul_sum, inv_mul_eq_div]

private lemma muEUold_nonneg {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (d : ℕ) :
    0 ≤ muEUold D d := by
  classical
  unfold muEUold
  exact expect_nonneg _ _ fun y => expect_nonneg _ _ fun u => by split_ifs <;> norm_num

private lemma muEUold_sum_le {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (τ : ℕ) (hτ : τ ≤ macroBlockLen n δ₀ (m.1 + 1)) :
    ∑ d ∈ Finset.range τ, muEUold D d ≤ (2123 / 10000 : ℝ) := by
  set L := macroBlockLen n δ₀ (m.1 + 1)
  have hsub : ∑ d ∈ Finset.range τ, muEUold D d ≤ ∑ d ∈ Finset.range (L + 2), muEUold D d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun d _ _ => muEUold_nonneg D d)
  have hsum_eq : ∑ d ∈ Finset.range (L + 2), muEUold D d =
      (∑ x : Fin n, deltaPsiU D.A₀ D.χ₀ D.U_old (L + 1) x) / (n : ℝ) := by
    simp_rw [muEUold_eq_matPow_diff D]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    simp [deltaPsiU, psiU, psiB, Finset.sum_sub_distrib]
  have hsqrt : 78 * Real.sqrt epsRev ≤ (2122 / 10000 : ℝ) := by
    have hsq : (78 * Real.sqrt epsRev) ^ 2 ≤ (2122 / 10000 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by unfold epsRev; positivity)]
      unfold epsRev
      norm_num
    nlinarith [Real.sqrt_nonneg epsRev]
  have hΔψ := D.hΔψ
  calc ∑ d ∈ Finset.range τ, muEUold D d
      ≤ ∑ d ∈ Finset.range (L + 2), muEUold D d := hsub
    _ = (∑ x : Fin n, deltaPsiU D.A₀ D.χ₀ D.U_old (L + 1) x) / (n : ℝ) := hsum_eq
    _ ≤ 78 * Real.sqrt epsRev + 1 / 10000 := hΔψ
    _ ≤ (2123 / 10000 : ℝ) := by linarith only [hsqrt]

private lemma muEUold_pointwise_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (d : ℕ) (hd : d ≤ macroBlockLen n δ₀ (m.1 + 1)) :
    muEUold D d ≤ (1777 / 100000 : ℝ) := by
  set L := macroBlockLen n δ₀ (m.1 + 1)
  have hL_le : L ≤ L_max n :=
    le_trans (macroBlockLen_le_L_max_sub_one hadm m.isLt) (Nat.sub_le _ _)
  have htel := lemma5_1_telescoping D.hEnu D.hEZ2 hL_le (by unfold epsRev; positivity) D.hU0 d hd
  rw [← muEUold_eq_matPow_diff D d] at htel
  have hsqrt : 18 * Real.sqrt epsRev ≤ (4897 / 100000 : ℝ) := by
    have hsq : (18 * Real.sqrt epsRev) ^ 2 ≤ (4897 / 100000 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by unfold epsRev; positivity)]
      unfold epsRev
      norm_num
    nlinarith [Real.sqrt_nonneg epsRev]
  have hpow : 12 * ((91 / 100 : ℝ) ^ D_nu) ≤ (39 / 100000 : ℝ) := by
    unfold D_nu
    norm_num
  have hα : alphaTilt = (9 / 25 : ℝ) := rfl
  have hcomb : alphaTilt * (18 * Real.sqrt epsRev + 12 * ((91 / 100 : ℝ) ^ D_nu)) ≤
      (1777 / 100000 : ℝ) := by
    rw [hα]
    linarith only [hsqrt, hpow]
  exact le_trans htel hcomb

/-! ## Section 2: Adaptedness & Deterministic Counting Bounds -/

private lemma survivesInBlue_patchDFA_congr {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n) (w : List Bool) (x : Fin n) :
    survivesInBlue (patchDFA D.A₀ D.R_fresh Y) D.χ₀ w x ↔ survivesInBlue D.A₀ D.χ₀ w x := by
  unfold survivesInBlue
  exact (survivesInBU_and_applyWord_congr_revealed (patchDFA_blueObs D Y)
    (fun _ h => absurd h (Finset.notMem_empty _)) w x).1

private lemma detRun_congr_prefix_step2 {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool) (t : ℕ)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : D.R_fresh,
      v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v)
    (s : ℕ) (hs : s ≤ t) :
    detRun (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old (w₁.take s) =
      detRun (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old (w₂.take s) := by
  have htake : w₁.take s = w₂.take s := by
    have h1 : (w₁.take t).take s = w₁.take s := by rw [List.take_take, Nat.min_eq_left hs]
    have h2 : (w₂.take t).take s = w₂.take s := by rw [List.take_take, Nat.min_eq_left hs]
    rw [← h1, hw, h2]
  rw [← htake]
  refine (detRun_congr_on_U_end
    (A₁ := patchDFA D.A₀ D.R_fresh Y₂) (A₂ := patchDFA D.A₀ D.R_fresh Y₁)
    (funext fun _ => rfl)
    (fun v hv => by
      have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
      simp [patchDFA, hnotR])
    D.S₀ D.U_old (w₁.take s) ?_).symm
  intro v hv
  simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
  split_ifs with hvR
  · exact (hY ⟨v, hvR⟩ (detRevAt_mono _ _ _ _ _ hs hv)).symm
  · rfl

private lemma applyWord_congr_prefix_step2 {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool) (t : ℕ)
    (hw : w₁.take t = w₂.take t)
    (hY : ∀ v : D.R_fresh,
      v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) :
    ∀ s ≤ t, ∀ x₀ ∈ D.S₀,
      applyWord (patchDFA D.A₀ D.R_fresh Y₁) (w₁.take s) x₀ =
        applyWord (patchDFA D.A₀ D.R_fresh Y₂) (w₂.take s) x₀ := by
  intro s
  induction s with
  | zero =>
      intro _ x₀ _
      simp [applyWord]
  | succ s ih =>
      intro hs x₀ hx₀
      have htake_s1 : w₁.take (s + 1) = w₂.take (s + 1) := by
        have h1 : (w₁.take t).take (s + 1) = w₁.take (s + 1) := by
          rw [List.take_take, Nat.min_eq_left hs]
        have h2 : (w₂.take t).take (s + 1) = w₂.take (s + 1) := by
          rw [List.take_take, Nat.min_eq_left hs]
        rw [← h1, hw, h2]
      by_cases hlen : s < w₁.length
      · have hlen2 : s < w₂.length := by
          have := congrArg List.length htake_s1
          simp only [List.length_take] at this
          omega
        have hget : w₁[s] = w₂[s] := by
          have h := congrArg (fun l => l[s]?) htake_s1
          rw [List.getElem?_take_of_lt (Nat.lt_succ_self s),
            List.getElem?_take_of_lt (Nat.lt_succ_self s),
            List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hlen2] at h
          exact Option.some.inj h
        rw [applyWord_take_succ _ w₁ (List.getElem?_eq_getElem hlen),
          applyWord_take_succ _ w₂ (List.getElem?_eq_getElem hlen2), ← hget,
          ← ih (Nat.le_of_succ_le hs) x₀ hx₀]
        set u := applyWord (patchDFA D.A₀ D.R_fresh Y₁) (w₁.take s) x₀
        cases hw_s : w₁[s]
        · rfl
        · simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with huR
          · have huS : u ∈ detStateAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ s :=
              (mem_detStateAt_iff _ _ _ _ _ _ _).mpr ⟨x₀, hx₀, rfl⟩
            have huχ : D.χ₀ u = false := (Finset.mem_filter.mp huR).2.1
            have huU : u ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ (s + 1) := by
              rw [detRevAt_succ _ _ _ _ _ hlen, hw_s]
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huS, huχ⟩)
            exact hY ⟨u, huR⟩ (detRevAt_mono _ _ _ _ _ hs huU)
          · rfl
      · have hlen2 : ¬ s < w₂.length := by
          have := congrArg List.length htake_s1
          simp only [List.length_take] at this
          omega
        have h1 : w₁.take (s + 1) = w₁.take s := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        have h2 : w₂.take (s + 1) = w₂.take s := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [h1, h2]
        exact ih (Nat.le_of_succ_le hs) x₀ hx₀

private lemma getElem?_eq_of_take_eq {w₁ w₂ : List Bool} {t s : ℕ}
    (hw : w₁.take t = w₂.take t) (hs : s < t) : w₁[s]? = w₂[s]? := by
  have h := congrArg (fun l => l[s]?) hw
  rwa [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs] at h

private lemma subword_eq_of_take_eq {w₁ w₂ : List Bool} {t a : ℕ}
    (hw : w₁.take t = w₂.take t) :
    (w₁.drop a).take (t - a) = (w₂.drop a).take (t - a) := by
  have h : ∀ w : List Bool, (w.drop a).take (t - a) = (w.take t).drop a := by
    intro w; rw [List.drop_take]
  rw [h w₁, h w₂, hw]

private lemma firstFreshAt_adapted {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      firstFreshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
        firstFreshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
  classical
  intro Y₁ Y₂ w₁ w₂ hw hY
  have hfresh : ∀ s ≤ t,
      freshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ s =
        freshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ s := by
    intro s hs
    have hdet := detRun_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY s hs
    unfold freshAt detStateAt detRevAt
    rw [hdet]
  have happ := applyWord_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY
  unfold firstFreshAt
  rw [hfresh t le_rfl]
  apply Finset.filter_congr
  intro v _
  constructor <;> rintro ⟨x₀, hx₀, heq, hno⟩
  · refine ⟨x₀, hx₀, by rw [← happ t le_rfl x₀ hx₀]; exact heq, ?_⟩
    intro s hs hws2
    rw [← happ s (le_of_lt hs) x₀ hx₀, ← hfresh s (le_of_lt hs)]
    exact hno s hs ((getElem?_eq_of_take_eq hw hs).trans hws2)
  · refine ⟨x₀, hx₀, by rw [happ t le_rfl x₀ hx₀]; exact heq, ?_⟩
    intro s hs hws1
    rw [happ s (le_of_lt hs) x₀ hx₀, hfresh s (le_of_lt hs)]
    exact hno s hs ((getElem?_eq_of_take_eq hw hs).symm.trans hws1)

private lemma freshBirthUold_adapted {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      freshBirthUold (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
        freshBirthUold (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
  classical
  intro Y₁ Y₂ w₁ w₂ hw hY
  have hdet : ∀ s ≤ t,
      detRun (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old (w₁.take s) =
        detRun (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old (w₂.take s) :=
    detRun_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY
  have hfresh : ∀ s ≤ t,
      freshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ s =
        freshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ s := by
    intro s hs; unfold freshAt detStateAt detRevAt; rw [hdet s hs]
  have hAtrue : ∀ s < t, w₁[s]? = some true →
      ∀ v ∈ freshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ s,
        patchDFA D.A₀ D.R_fresh Y₁ true v = patchDFA D.A₀ D.R_fresh Y₂ true v := by
    intro s hs hws v hv
    have hvU : v ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t :=
      (Finset.mem_sdiff.mp ((mem_detRevAt_sdiff_iff _ _ _ _ _ t v).mpr ⟨s, hs, hws, hv⟩)).1
    simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
    split_ifs with hvR
    · exact hY ⟨v, hvR⟩ hvU
    · rfl
  unfold freshBirthUold
  have hS : detStateAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
      detStateAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
    unfold detStateAt; rw [hdet t le_rfl]
  rw [hS]
  apply Finset.filter_congr
  intro z _
  constructor
  · rintro ⟨s, hs, hws1, v, hv1, hBU1, hnotB1, happ1⟩
    have hws2 : w₂[s]? = some true := (getElem?_eq_of_take_eq hw hs).symm.trans hws1
    have hv2 : v ∈ freshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ s := by
      rwa [← hfresh s (le_of_lt hs)]
    have hsub : (w₁.drop (s + 1)).take (t - (s + 1)) = (w₂.drop (s + 1)).take (t - (s + 1)) :=
      subword_eq_of_take_eq hw
    have hAv := hAtrue s hs hws1 v hv1
    refine ⟨s, hs, hws2, v, hv2, ?_, ?_, ?_⟩
    · rw [← hsub, ← hAv]
      exact (survivesInBU_patchDFA_congr D Y₂ _ _).1.mpr ((survivesInBU_patchDFA_congr D Y₁ _ _).1.mp hBU1)
    · rw [← hsub, ← hAv]
      intro hB2
      exact hnotB1 ((survivesInBlue_patchDFA_congr D Y₁ _ _).mpr ((survivesInBlue_patchDFA_congr D Y₂ _ _).mp hB2))
    · rw [← hsub, ← hAv]
      have hBU0 := (survivesInBU_patchDFA_congr D Y₁ _ _).1.mp hBU1
      rw [(survivesInBU_patchDFA_congr D Y₂ _ _).2 hBU0, ← (survivesInBU_patchDFA_congr D Y₁ _ _).2 hBU0]
      exact happ1
  · rintro ⟨s, hs, hws2, v, hv2, hBU2, hnotB2, happ2⟩
    have hws1 : w₁[s]? = some true := (getElem?_eq_of_take_eq hw hs).trans hws2
    have hv1 : v ∈ freshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ s := by
      rwa [hfresh s (le_of_lt hs)]
    have hsub : (w₁.drop (s + 1)).take (t - (s + 1)) = (w₂.drop (s + 1)).take (t - (s + 1)) :=
      subword_eq_of_take_eq hw
    have hAv := hAtrue s hs hws1 v hv1
    refine ⟨s, hs, hws1, v, hv1, ?_, ?_, ?_⟩
    · rw [hsub, hAv]
      exact (survivesInBU_patchDFA_congr D Y₁ _ _).1.mpr ((survivesInBU_patchDFA_congr D Y₂ _ _).1.mp hBU2)
    · rw [hsub, hAv]
      intro hB1
      exact hnotB2 ((survivesInBlue_patchDFA_congr D Y₂ _ _).mpr ((survivesInBlue_patchDFA_congr D Y₁ _ _).mp hB1))
    · rw [hsub, hAv]
      have hBU0 := (survivesInBU_patchDFA_congr D Y₂ _ _).1.mp hBU2
      rw [(survivesInBU_patchDFA_congr D Y₁ _ _).2 hBU0, ← (survivesInBU_patchDFA_congr D Y₂ _ _).2 hBU0]
      exact happ2

private lemma freshBirthUold_inter_adapted {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      (freshBirthUold (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t ∩
        freshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t) =
      (freshBirthUold (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t ∩
        freshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t) := by
  intro Y₁ Y₂ w₁ w₂ hw hY
  have h1 := freshBirthUold_adapted D t Y₁ Y₂ w₁ w₂ hw hY
  have h2 : freshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
      freshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
    unfold freshAt detStateAt detRevAt
    rw [detRun_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY t le_rfl]
  rw [h1, h2]

private lemma freshRemAt_adapted {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      freshRemAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
        freshRemAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
  intro Y₁ Y₂ w₁ w₂ hw hY
  unfold freshRemAt
  have h0 : freshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
      freshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
    unfold freshAt detStateAt detRevAt
    rw [detRun_congr_prefix_step2 D Y₁ Y₂ w₁ w₂ t hw hY t le_rfl]
  rw [h0, firstFreshAt_adapted D t Y₁ Y₂ w₁ w₂ hw hY, freshBirthUold_adapted D t Y₁ Y₂ w₁ w₂ hw hY]

/-- Deterministic bound: the sum of `|firstFreshAt t|` over all `b`-steps `t < τ` is at most `|S₀|`. -/
private lemma sum_firstFreshAt_card_le {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) :
    (∑ t ∈ Finset.range τ,
      if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0) ≤ S₀.card := by
  classical
  let G : Finset (Σ _ : ℕ, Fin n) :=
    (Finset.range τ).sigma (fun t => if w[t]? = some true then firstFreshAt A χ S₀ U₀ w t else ∅)
  have hcardG : G.card =
      ∑ t ∈ Finset.range τ,
        if w[t]? = some true then (firstFreshAt A χ S₀ U₀ w t).card else 0 := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl; intro t _
    split_ifs <;> simp
  rw [← hcardG]
  have hmem : ∀ p ∈ G,
      ∃ x₀ ∈ S₀, applyWord A (w.take p.1) x₀ = p.2 ∧
        ∀ s < p.1, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
    split_ifs at hp2 with hwt
    · exact (Finset.mem_filter.mp hp2).2
    · exact absurd hp2 (Finset.notMem_empty _)
  let f : (Σ _ : ℕ, Fin n) → Fin n := fun p =>
    if hp : p ∈ G then (hmem p hp).choose else p.2
  refine Finset.card_le_card_of_injOn f (fun p hp => by
      have hp' : p ∈ G := Finset.mem_coe.mp hp
      simp only [f, hp', ↓reduceDIte]
      exact (hmem p hp').choose_spec.1) ?_
  intro p₁ hp₁ p₂ hp₂ hfeq
  have hp₁' : p₁ ∈ G := Finset.mem_coe.mp hp₁
  have hp₂' : p₂ ∈ G := Finset.mem_coe.mp hp₂
  simp only [f, hp₁', hp₂', ↓reduceDIte] at hfeq
  have hs₁ := (hmem p₁ hp₁').choose_spec
  have hs₂ := (hmem p₂ hp₂').choose_spec
  have hw₁ : w[p₁.1]? = some true ∧ p₁.2 ∈ freshAt A χ S₀ U₀ w p₁.1 := by
    have h2 := (Finset.mem_sigma.mp hp₁').2
    split_ifs at h2 with hwt
    · exact ⟨hwt, (Finset.mem_filter.mp h2).1⟩
    · exact absurd h2 (Finset.notMem_empty _)
  have hw₂ : w[p₂.1]? = some true ∧ p₂.2 ∈ freshAt A χ S₀ U₀ w p₂.1 := by
    have h2 := (Finset.mem_sigma.mp hp₂').2
    split_ifs at h2 with hwt
    · exact ⟨hwt, (Finset.mem_filter.mp h2).1⟩
    · exact absurd h2 (Finset.notMem_empty _)
  have ht_eq : p₁.1 = p₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hs₂.2.2 p₁.1 hlt hw₁.1
      rw [← hfeq, hs₁.2.1] at h1
      exact h1 hw₁.2
    · have h2 := hs₁.2.2 p₂.1 hgt hw₂.1
      rw [hfeq, hs₂.2.1] at h2
      exact h2 hw₂.2
  cases p₁ with | mk t₁ v₁ =>
  cases p₂ with | mk t₂ v₂ =>
  dsimp only at ht_eq hs₁ hs₂ hfeq
  subst ht_eq
  have hv_eq : v₁ = v₂ := by rw [← hs₁.2.1, hfeq, hs₂.2.1]
  subst hv_eq
  rfl

/-- Deterministic bound: summing `|freshAt t ∩ W|` over all `b`-steps `t < τ` is at most `|W|`. -/
private lemma sum_freshAt_inter_card_le {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ W : Finset (Fin n)) (w : List Bool) (τ : ℕ) :
    (∑ t ∈ Finset.range τ,
      if w[t]? = some true then (freshAt A χ S₀ U₀ w t ∩ W).card else 0) ≤ W.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range τ) : Set ℕ)
      (fun t => if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    split_ifs at hv₁ with h1
    · split_ifs at hv₂ with h2
      · exact hne (freshAt_reveal_unique A χ S₀ U₀ w h1 (Finset.mem_inter.mp hv₁).1
          h2 (Finset.mem_inter.mp hv₂).1)
      · exact absurd hv₂ (Finset.notMem_empty _)
    · exact absurd hv₁ (Finset.notMem_empty _)
  have hcard :
      ((Finset.range τ).biUnion
        (fun t => if w[t]? = some true then freshAt A χ S₀ U₀ w t ∩ W else ∅)).card =
      ∑ t ∈ Finset.range τ,
        if w[t]? = some true then (freshAt A χ S₀ U₀ w t ∩ W).card else 0 := by
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl; intro t _
    split_ifs <;> simp
  rw [← hcard]
  refine Finset.card_le_card ?_
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨t, _, hvt⟩
  split_ifs at hvt with ht
  · exact (Finset.mem_inter.mp hvt).2
  · exact absurd hvt (Finset.notMem_empty _)

/-- Exact reveal count identity: `|U(L) \ U_old| = ∑_{t < L} 1[w[t]=b] |F_fresh(t)|`. -/
private lemma detRevAt_sdiff_card_eq_sum_freshAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (L : ℕ) :
    (detRevAt A χ S₀ U₀ w L \ U₀).card =
      ∑ t ∈ Finset.range L,
        if w[t]? = some true then (freshAt A χ S₀ U₀ w t).card else 0 := by
  classical
  have hset : detRevAt A χ S₀ U₀ w L \ U₀ =
      (Finset.range L).biUnion (fun t => if w[t]? = some true then freshAt A χ S₀ U₀ w t else ∅) := by
    ext v
    rw [mem_detRevAt_sdiff_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨t, ht, hwt, hvf⟩
      exact ⟨t, Finset.mem_range.mpr ht, by simp [hwt, hvf]⟩
    · rintro ⟨t, ht, hv⟩
      split_ifs at hv with hwt
      · exact ⟨t, Finset.mem_range.mp ht, hwt, hv⟩
      · exact absurd hv (Finset.notMem_empty _)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range L) : Set ℕ)
      (fun t => if w[t]? = some true then freshAt A χ S₀ U₀ w t else ∅) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    split_ifs at hv₁ with h1
    · split_ifs at hv₂ with h2
      · exact hne (freshAt_reveal_unique A χ S₀ U₀ w h1 hv₁ h2 hv₂)
      · exact absurd hv₂ (Finset.notMem_empty _)
    · exact absurd hv₁ (Finset.notMem_empty _)
  rw [hset, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl; intro t _
  split_ifs <;> simp

private lemma sEpoch_mono_step2 {n : ℕ} {δ₀ : ℝ} (hδ : 0 < δ₀) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    sEpoch n δ₀ m₂ ≤ sEpoch n δ₀ m₁ := by
  unfold sEpoch
  have hpow : (2 : ℝ) ^ (-(m₂ : ℤ)) ≤ (2 : ℝ) ^ (-(m₁ : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hmul : 0 ≤ δ₀ * Real.sqrt (n : ℝ) := by positivity
  nlinarith

private lemma two_B_macro_le_sEpoch {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    {m : Fin (M_epochs n)} :
    2 * (B_macro n : ℝ) ≤ (2 / 100000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  have h1 : 100000 * (B_macro n : ℝ) * (L_max n : ℝ) ^ 3 ≤ sEpoch n δ₀ (M_epochs n) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
  have h2 : sEpoch n δ₀ (M_epochs n) ≤ sEpoch n δ₀ (m.1 + 1) :=
    sEpoch_mono_step2 hadm.2.1 m.isLt
  have hL : (1000 : ℝ) ≤ (L_max n : ℝ) := L_max_ge_1000 hadm.1
  have hL3 : (1 : ℝ) ≤ (L_max n : ℝ) ^ 3 :=
    one_le_pow₀ (by linarith only [hL] : (1 : ℝ) ≤ (L_max n : ℝ))
  have hB_nn : (0 : ℝ) ≤ (B_macro n : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma macroBlockLen_ge_32240 (n : ℕ) (δ₀ : ℝ) (em : ℕ) :
    32240 ≤ macroBlockLen n δ₀ em := by
  unfold macroBlockLen L_macro tPad tEarly tStar R0Param s2Param h2Param D_nu
  omega

private lemma freshAt_subset_three_parts {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (t : ℕ) :
    freshAt A χ S₀ U₀ w t ⊆
      firstFreshAt A χ S₀ U₀ w t ∪
        ((freshBirthUold A χ S₀ U₀ w t ∩ freshAt A χ S₀ U₀ w t) ∪
          freshRemAt A χ S₀ U₀ w t) := by
  intro v hv
  by_cases h1 : v ∈ firstFreshAt A χ S₀ U₀ w t
  · exact Finset.mem_union_left _ h1
  · by_cases h2 : v ∈ freshBirthUold A χ S₀ U₀ w t
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, hv⟩))
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      unfold freshRemAt
      exact Finset.mem_sdiff.mpr ⟨hv, fun h => by
        rcases Finset.mem_union.mp h with ha | hb
        · exact h1 ha
        · exact h2 hb⟩

/-! ## Section 3: Main Theorems — Fixed-Point Lineage Bound & Red-Only Reveal Budget -/

/-- Fixed-point lineage bound: `∀ τ ≤ L`, `E_{localProb D}[|A_{birth → U_old}(τ)|] ≤ 0.1003 s_m`. -/
theorem step2_Abirth_Uold_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (τ : ℕ) (hτ : τ ≤ macroBlockLen n δ₀ (m.1 + 1)) :
    (localProb D).expect (fun z =>
      ((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
        (localWord D z.1 z.2) τ).card : ℝ)) ≤
      (1003 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  set L := macroBlockLen n δ₀ (m.1 + 1)
  set sm := sEpoch n δ₀ (m.1 + 1)
  let a : ℕ → ℝ := fun τ' =>
    (localProb D).expect (fun z =>
      ((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
        (localWord D z.1 z.2) τ').card : ℝ))
  have hne : (Finset.range (L + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩
  set a_max : ℝ := (Finset.range (L + 1)).sup' hne a
  have ha_le_max : ∀ τ' ≤ L, a τ' ≤ a_max := fun τ' hτ' =>
    Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hτ'))
  have ha_nonneg : ∀ τ', 0 ≤ a τ' := fun τ' =>
    expect_nonneg _ _ fun _ => Nat.cast_nonneg _
  have ha_max_nn : 0 ≤ a_max := le_trans (ha_nonneg 0) (ha_le_max 0 (Nat.zero_le L))
  -- Core one-step inequality for any `τ' ≤ L`
  have hstep : ∀ τ' ≤ L,
      a τ' ≤
        (2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) +
          (2 / 100000 : ℝ) +
          Lambda2 * (1777 / 100000 : ℝ) * 2 +
          Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ)) * sm +
        (Lambda2 * alphaTilt * (2123 / 10000 : ℝ)) * a_max := by
    intro τ' hτ'
    -- Deterministic upper bound on `|freshBirthUold(τ')|`
    have hdet_ub : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
        ((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
            (localWord D z.1 z.2) τ').card : ℝ) ≤
        (∑ t ∈ Finset.range τ',
          if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t).filter (fun v =>
              E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
          else 0) +
        (2 * (B_macro n : ℝ)) +
        (∑ t ∈ Finset.range τ',
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t \ excl).filter (fun v =>
              E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
          else 0) +
        (∑ t ∈ Finset.range τ',
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t ∩
                freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t) \ excl).filter (fun v =>
              E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
          else 0) +
        (∑ t ∈ Finset.range τ',
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((freshRemAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t \ excl).filter (fun v =>
              E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
          else 0) := by
      intro z
      set A := patchDFA D.A₀ D.R_fresh z.1
      set w := localWord D z.1 z.2
      -- Step 1: union bound over `t < τ'`
      have hunion :
          (freshBirthUold A D.χ₀ D.S₀ D.U_old w τ').card ≤
            ∑ t ∈ Finset.range τ',
              if w[t]? = some true then
                ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
                  E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
              else 0 := by
        have hsub : freshBirthUold A D.χ₀ D.S₀ D.U_old w τ' ⊆
            (Finset.range τ').biUnion (fun t =>
              if w[t]? = some true then
                ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
                  E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).image
                  (fun v => applyWord A ((w.drop (t + 1)).take (τ' - (t + 1))) (A true v))
              else ∅) := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨t, ht, hwt, v, hv, hBU, hnotB, happ⟩
          rw [Finset.mem_biUnion]
          refine ⟨t, Finset.mem_range.mpr ht, ?_⟩
          simp only [hwt, ↓reduceIte, Finset.mem_image]
          refine ⟨v, Finset.mem_filter.mpr ⟨hv, ?_⟩, happ⟩
          exact ⟨(survivesInBU_patchDFA_congr D z.1 _ _).1.mp hBU,
            fun hB => hnotB ((survivesInBlue_patchDFA_congr D z.1 _ _).mpr hB)⟩
        refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
        apply Finset.sum_le_sum; intro t _
        split_ifs
        · exact Finset.card_image_le
        · simp
      -- Step 2: for each `t < τ'`, split into Hit, `¬Hit ∧ excl`, and the 3 non-Hit non-excl parts
      have hsplit_t : ∀ t ∈ Finset.range τ',
          (if w[t]? = some true then
            ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) ≤
          (if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) +
          (if w[t]? = some true then (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card else 0) +
          (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((firstFreshAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) +
          (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) +
          (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter (fun v =>
              E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
          else 0) := by
        intro t _
        by_cases hwt : w[t]? = some true
        · by_cases hhit : isHitStepAt D z.1 z.2 t
          · simp [hwt, hhit]
          · simp only [hwt, hhit, not_false_eq_true, and_self, ↓reduceIte, false_and, zero_add]
            set excl : Finset (Fin n) :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            have hexcl_sub : excl ⊆ localWinners D z.1 z.2 := by
              dsimp only [excl]; split_ifs; exact Finset.Subset.refl _; exact Finset.empty_subset _
            set P : Fin n → Prop := fun v => E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1)))
            have hcov : (freshAt A D.χ₀ D.S₀ D.U_old w t).filter P ⊆
                (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2) ∪
                ((firstFreshAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter P ∪
                 (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl).filter P ∪
                  (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter P)) := by
              intro v hv
              obtain ⟨hvF, hvP⟩ := Finset.mem_filter.mp hv
              by_cases hve : v ∈ excl
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvF, hexcl_sub hve⟩)
              · refine Finset.mem_union_right _ ?_
                have h3 := freshAt_subset_three_parts A D.χ₀ D.S₀ D.U_old w t hvF
                rcases Finset.mem_union.mp h3 with h1 | h23
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h1, hve⟩, hvP⟩)
                · rcases Finset.mem_union.mp h23 with h2 | h3'
                  · exact Finset.mem_union_right _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h2, hve⟩, hvP⟩))
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h3', hve⟩, hvP⟩))
            have hcard := Finset.card_le_card hcov
            have h1 := Finset.card_union_le
              (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2)
              ((firstFreshAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter P ∪
                (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl).filter P ∪
                 (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter P))
            have h2 := Finset.card_union_le
              ((firstFreshAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter P)
              (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl).filter P ∪
                (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter P)
            have h3 := Finset.card_union_le
              (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl).filter P)
              ((freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter P)
            dsimp only [P] at hcard h1 h2 h3
            omega
        · simp [hwt]
      have hwin : (∑ t ∈ Finset.range τ',
          if w[t]? = some true then (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card else 0) ≤
          2 * B_macro n :=
        le_trans (sum_freshAt_inter_card_le A D.χ₀ D.S₀ D.U_old (localWinners D z.1 z.2) w τ')
          (localWinners_spec D z.1 z.2).1
      have hnat : (freshBirthUold A D.χ₀ D.S₀ D.U_old w τ').card ≤
          (∑ t ∈ Finset.range τ',
            if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
              ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
                E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
            else 0) +
          2 * B_macro n +
          (∑ t ∈ Finset.range τ',
            if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((firstFreshAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter (fun v =>
                E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
            else 0) +
          (∑ t ∈ Finset.range τ',
            if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl).filter (fun v =>
                E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
            else 0) +
          (∑ t ∈ Finset.range τ',
            if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter (fun v =>
                E_Uold D (A true v) ((w.drop (t + 1)).take (τ' - (t + 1))))).card
            else 0) := by
        have hsum := Finset.sum_le_sum hsplit_t
        simp only [Finset.sum_add_distrib] at hsum
        dsimp only at hsum ⊢
        omega
      have hcast : ((freshBirthUold A D.χ₀ D.S₀ D.U_old w τ').card : ℝ) ≤ _ :=
        Nat.cast_le.mpr hnat
      push_cast at hcast
      exact hcast
    -- Take expectations and bound each of the 5 terms
    have hexp_le := FinProb.expect_mono (localProb D) hdet_ub
    simp only [FinProb.expect_add, FinProb.expect_const, FinProb.expect_sum] at hexp_le
    -- Helper: reversing `t ↦ τ' - (t + 1)` on `Finset.range τ'`
    have hsum_mu : ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) ≤ (2123 / 10000 : ℝ) := by
      have hbij : ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) =
          ∑ d ∈ Finset.range τ', muEUold D d := by
        refine Finset.sum_bij (fun t _ => τ' - (t + 1))
          (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
          (fun t₁ ht₁ t₂ ht₂ h => by
            have := Finset.mem_range.mp ht₁; have := Finset.mem_range.mp ht₂; omega)
          (fun d hd => ⟨τ' - (d + 1), Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega),
            by have := Finset.mem_range.mp hd; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      exact muEUold_sum_le D τ' hτ'
    have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have hδ := hadm.2.1; positivity
    have hΛ_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; positivity
    have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
    -- Term 1: Hit steps
    have hT1 :
        (∑ t ∈ Finset.range τ',
          (localProb D).expect (fun z =>
            if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              (((freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t).filter (fun v =>
                E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0)) ≤
        2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) * sm := by
      calc _ ≤ ∑ t ∈ Finset.range τ', 2 * alphaTilt ^ 2 * M_ub * sm * muEUold D (τ' - (t + 1)) := by
            apply Finset.sum_le_sum; intro t ht
            exact birth_subprob_domination_hit hadm D t τ' (Finset.mem_range.mp ht) hτ' (E_Uold D)
        _ = 2 * alphaTilt ^ 2 * M_ub * sm * ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * alphaTilt ^ 2 * M_ub * sm * (2123 / 10000 : ℝ) := by
            have hcoeff : 0 ≤ 2 * alphaTilt ^ 2 * M_ub * sm := by unfold M_ub; positivity
            exact mul_le_mul_of_nonneg_left hsum_mu hcoeff
        _ = 2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) * sm := by ring
    -- Term 2: Excluded hit winners
    have hT2 : 2 * (B_macro n : ℝ) ≤ (2 / 100000 : ℝ) * sm := two_B_macro_le_sEpoch hadm
    -- Term 3: First-time fresh Red reveals
    have hT3 :
        (∑ t ∈ Finset.range τ',
          (localProb D).expect (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t \ excl).filter (fun v =>
                E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0)) ≤
        Lambda2 * (1777 / 100000 : ℝ) * 2 * sm := by
      have hper : ∀ t ∈ Finset.range τ',
          (localProb D).expect (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t \ excl).filter (fun v =>
                E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0) ≤
          Lambda2 * (1777 / 100000 : ℝ) *
            (localProb D).expect (fun z =>
              if (localWord D z.1 z.2)[t]? = some true then
                ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t).card : ℝ)
              else 0) := by
        intro t ht
        have hdom := birth_subprob_domination_nonHit_cond hadm D t τ' (Finset.mem_range.mp ht) hτ'
          (fun A w s => firstFreshAt A D.χ₀ D.S₀ D.U_old w s)
          (fun Y mb => Finset.filter_subset _ _)
          (firstFreshAt_adapted D t) (E_Uold D)
        have hmu := muEUold_pointwise_le hadm D (τ' - (t + 1)) (by omega)
        have hexp_nn : 0 ≤ (localProb D).expect (fun z =>
            if (localWord D z.1 z.2)[t]? = some true then
              ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t).card : ℝ)
            else 0) := expect_nonneg _ _ fun z => by split_ifs <;> positivity
        calc _ ≤ Lambda2 * (localProb D).expect (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) t).card : ℝ)
                else 0) * muEUold D (τ' - (t + 1)) := hdom
          _ ≤ Lambda2 * (localProb D).expect (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) t).card : ℝ)
                else 0) * (1777 / 100000 : ℝ) :=
              mul_le_mul_of_nonneg_left hmu (mul_nonneg hΛ_nn hexp_nn)
          _ = Lambda2 * (1777 / 100000 : ℝ) * (localProb D).expect (fun z =>
                if (localWord D z.1 z.2)[t]? = some true then
                  ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) t).card : ℝ)
                else 0) := by ring
      have hsum_first :
          (localProb D).expect (fun z =>
            ∑ t ∈ Finset.range τ',
              if (localWord D z.1 z.2)[t]? = some true then
                ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t).card : ℝ)
              else 0) ≤ 2 * sm := by
        calc _ ≤ (localProb D).expect (fun _ => (D.S₀.card : ℝ)) := by
              apply FinProb.expect_mono; intro z
              have hle := sum_firstFreshAt_card_le (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) τ'
              have hcast : ((∑ t ∈ Finset.range τ',
                  if (localWord D z.1 z.2)[t]? = some true then
                    (firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                      (localWord D z.1 z.2) t).card
                  else 0 : ℕ) : ℝ) ≤ (D.S₀.card : ℝ) := Nat.cast_le.mpr hle
              simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using hcast
          _ = (D.S₀.card : ℝ) := FinProb.expect_const _ _
          _ ≤ 2 * sm := D.hS0
      calc _ ≤ ∑ t ∈ Finset.range τ',
              Lambda2 * (1777 / 100000 : ℝ) *
                (localProb D).expect (fun z =>
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                      (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := Finset.sum_le_sum hper
        _ = Lambda2 * (1777 / 100000 : ℝ) *
              (localProb D).expect (fun z =>
                ∑ t ∈ Finset.range τ',
                  if (localWord D z.1 z.2)[t]? = some true then
                    ((firstFreshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                      (localWord D z.1 z.2) t).card : ℝ)
                  else 0) := by rw [← Finset.mul_sum, FinProb.expect_sum]
        _ ≤ Lambda2 * (1777 / 100000 : ℝ) * (2 * sm) :=
              mul_le_mul_of_nonneg_left hsum_first (by positivity)
        _ = Lambda2 * (1777 / 100000 : ℝ) * 2 * sm := by ring
    -- Term 4: `freshBirthUold ∩ freshAt` (self-reference bounded by `a_max`)
    have hT4 :
        (∑ t ∈ Finset.range τ',
          (localProb D).expect (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) t ∩
                  freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) t) \ excl).filter (fun v =>
                E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0)) ≤
        Lambda2 * alphaTilt * (2123 / 10000 : ℝ) * a_max := by
      have hper : ∀ t ∈ Finset.range τ',
          (localProb D).expect (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              ((((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) t ∩
                  freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) t) \ excl).filter (fun v =>
                E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0) ≤
          Lambda2 * alphaTilt * a_max * muEUold D (τ' - (t + 1)) := by
        intro t ht
        have ht_lt : t < τ' := Finset.mem_range.mp ht
        have hdom := birth_subprob_domination_nonHit_uncond hadm D t τ' ht_lt hτ'
          (fun A w s => freshBirthUold A D.χ₀ D.S₀ D.U_old w s ∩ freshAt A D.χ₀ D.S₀ D.U_old w s)
          (fun Y mb => Finset.inter_subset_right)
          (freshBirthUold_inter_adapted D t) (E_Uold D)
        have hinter_le :
            (localProb D).expect (fun z =>
              (((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t ∩
                freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t).card : ℝ))) ≤ a_max :=
          le_trans (FinProb.expect_mono _ fun z =>
            Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
            (ha_le_max t (le_trans (le_of_lt ht_lt) hτ'))
        exact le_trans hdom (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinter_le (mul_nonneg hΛ_nn hα_nn))
          (muEUold_nonneg D (τ' - (t + 1))))
      calc _ ≤ ∑ t ∈ Finset.range τ', Lambda2 * alphaTilt * a_max * muEUold D (τ' - (t + 1)) :=
            Finset.sum_le_sum hper
        _ = Lambda2 * alphaTilt * a_max * ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) := by
            rw [← Finset.mul_sum]
        _ ≤ Lambda2 * alphaTilt * a_max * (2123 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_mu (mul_nonneg (mul_nonneg hΛ_nn hα_nn) ha_max_nn)
        _ = Lambda2 * alphaTilt * (2123 / 10000 : ℝ) * a_max := by ring
    -- Term 5: `freshRemAt` (bounded by Step 1: `≤ 0.58 s_m`)
    have hT5 :
        (∑ t ∈ Finset.range τ',
          (localProb D).expect (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((freshRemAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t \ excl).filter (fun v =>
                E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0)) ≤
        Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ) * sm := by
      have hper : ∀ t ∈ Finset.range τ',
          (localProb D).expect (fun z =>
            if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
              let excl :=
                if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                  localWinners D z.1 z.2
                else ∅
              (((freshRemAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t \ excl).filter (fun v =>
                E_Uold D (patchDFA D.A₀ D.R_fresh z.1 true v)
                  (((localWord D z.1 z.2).drop (t + 1)).take (τ' - (t + 1))))).card : ℝ)
            else 0) ≤
          Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * muEUold D (τ' - (t + 1)) := by
        intro t ht
        have ht_lt : t < τ' := Finset.mem_range.mp ht
        have hdom := birth_subprob_domination_nonHit_uncond hadm D t τ' ht_lt hτ'
          (fun A w s => freshRemAt A D.χ₀ D.S₀ D.U_old w s)
          (fun Y mb => Finset.sdiff_subset)
          (freshRemAt_adapted D t) (E_Uold D)
        have hrem := step1_Ffresh_rem_expect_le hadm D t (lt_of_lt_of_le ht_lt hτ')
        exact le_trans hdom (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrem (mul_nonneg hΛ_nn hα_nn))
          (muEUold_nonneg D (τ' - (t + 1))))
      calc _ ≤ ∑ t ∈ Finset.range τ',
              Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * muEUold D (τ' - (t + 1)) :=
            Finset.sum_le_sum hper
        _ = Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) *
              ∑ t ∈ Finset.range τ', muEUold D (τ' - (t + 1)) := by rw [← Finset.mul_sum]
        _ ≤ Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm) * (2123 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_mu (by positivity)
        _ = Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ) * sm := by ring
    linarith only [hexp_le, hT1, hT2, hT3, hT4, hT5]
  -- Take `sup'` over `τ' ≤ L` and solve the linear fixed-point inequality
  have hmax_le :
      a_max ≤
        (2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) +
          (2 / 100000 : ℝ) +
          Lambda2 * (1777 / 100000 : ℝ) * 2 +
          Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ)) * sm +
        (Lambda2 * alphaTilt * (2123 / 10000 : ℝ)) * a_max :=
    Finset.sup'_le hne a (fun τ' hτ' => hstep τ' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ')))
  have hnum :
      2 * alphaTilt ^ 2 * M_ub * (2123 / 10000 : ℝ) +
        (2 / 100000 : ℝ) +
        Lambda2 * (1777 / 100000 : ℝ) * 2 +
        Lambda2 * alphaTilt * (58 / 100 : ℝ) * (2123 / 10000 : ℝ) ≤
      (1003 / 10000 : ℝ) * (1 - Lambda2 * alphaTilt * (2123 / 10000 : ℝ)) := by
    unfold Lambda2 M_ub alphaTilt
    norm_num
  have hdenom : 0 < 1 - Lambda2 * alphaTilt * (2123 / 10000 : ℝ) := by
    unfold Lambda2 M_ub alphaTilt
    norm_num
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have hδ := hadm.2.1; positivity
  have ha_max_bound : a_max ≤ (1003 / 10000 : ℝ) * sm := by
    nlinarith only [hmax_le, hnum, hdenom, hsm_nn]
  exact le_trans (ha_le_max τ hτ) ha_max_bound

/-- Proposition 6.4(1) local bound: `E_{localProb D}[|ΔU_q|] ≤ 0.286 L s_m`. -/
theorem step2_local_reveal_expect_le {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m) :
    (localProb D).expect (fun z =>
      (((localRun D z.1 z.2 (macroBlockLen n δ₀ (m.1 + 1))).U \ D.U_old).card : ℝ)) ≤
      (286 / 1000 : ℝ) * (macroBlockLen n δ₀ (m.1 + 1) : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  set L := macroBlockLen n δ₀ (m.1 + 1)
  set sm := sEpoch n δ₀ (m.1 + 1)
  let E_triv : Fin n → List Bool → Prop := fun _ _ => True
  -- Deterministic upper bound on `|(localRun ... L).U \ D.U_old|`
  have hdet_ub : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
      (((localRun D z.1 z.2 L).U \ D.U_old).card : ℝ) ≤
      (D.S₀.card : ℝ) + (2 * (B_macro n : ℝ)) +
      (∑ t ∈ Finset.range L,
        if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          (((freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
              (localWord D z.1 z.2) t).filter (fun v =>
            E_triv (patchDFA D.A₀ D.R_fresh z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
        else 0) +
      (∑ t ∈ Finset.range L,
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          ((((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t ∩
              freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t) \ excl).filter (fun v =>
            E_triv (patchDFA D.A₀ D.R_fresh z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
        else 0) +
      (∑ t ∈ Finset.range L,
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          (((freshRemAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
              (localWord D z.1 z.2) t \ excl).filter (fun v =>
            E_triv (patchDFA D.A₀ D.R_fresh z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
        else 0) := by
    intro z
    set A := patchDFA D.A₀ D.R_fresh z.1
    set w := localWord D z.1 z.2
    have hUeq : (localRun D z.1 z.2 L).U = detRevAt A D.χ₀ D.S₀ D.U_old w L :=
      (localRun_eq_detRun_localWord D z.1 z.2 L le_rfl).2
    have hcard_eq : ((localRun D z.1 z.2 L).U \ D.U_old).card =
        ∑ t ∈ Finset.range L,
          if w[t]? = some true then (freshAt A D.χ₀ D.S₀ D.U_old w t).card else 0 := by
      rw [hUeq]; exact detRevAt_sdiff_card_eq_sum_freshAt A D.χ₀ D.S₀ D.U_old w L
    have hsplit_t : ∀ t ∈ Finset.range L,
        (if w[t]? = some true then (freshAt A D.χ₀ D.S₀ D.U_old w t).card else 0) ≤
        (if w[t]? = some true then (firstFreshAt A D.χ₀ D.S₀ D.U_old w t).card else 0) +
        (if w[t]? = some true then (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card else 0) +
        (if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
            E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
        else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl).filter (fun v =>
            E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
        else 0) +
        (if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          ((freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter (fun v =>
            E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
        else 0) := by
      intro t _
      by_cases hwt : w[t]? = some true
      · by_cases hhit : isHitStepAt D z.1 z.2 t
        · simp [hwt, hhit, E_triv]
        · simp only [hwt, hhit, not_false_eq_true, and_self, ↓reduceIte, false_and, add_zero, E_triv,
            Finset.filter_true]
          set excl : Finset (Fin n) :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          have hexcl_sub : excl ⊆ localWinners D z.1 z.2 := by
            dsimp only [excl]; split_ifs; exact Finset.Subset.refl _; exact Finset.empty_subset _
          have hcov : freshAt A D.χ₀ D.S₀ D.U_old w t ⊆
              firstFreshAt A D.χ₀ D.S₀ D.U_old w t ∪
              ((freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2) ∪
               (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl) ∪
                (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl))) := by
            intro v hvF
            have h3 := freshAt_subset_three_parts A D.χ₀ D.S₀ D.U_old w t hvF
            rcases Finset.mem_union.mp h3 with h1 | h23
            · exact Finset.mem_union_left _ h1
            · refine Finset.mem_union_right _ ?_
              by_cases hve : v ∈ excl
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvF, hexcl_sub hve⟩)
              · refine Finset.mem_union_right _ ?_
                rcases Finset.mem_union.mp h23 with h2 | h3'
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2, hve⟩)
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h3', hve⟩)
          have hcard := Finset.card_le_card hcov
          have h1 := Finset.card_union_le (firstFreshAt A D.χ₀ D.S₀ D.U_old w t)
            ((freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2) ∪
              (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl) ∪
               (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl)))
          have h2 := Finset.card_union_le (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2)
            (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl) ∪
              (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl))
          have h3 := Finset.card_union_le
            ((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl)
            (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl)
          omega
      · simp [hwt]
    have hfirst := sum_firstFreshAt_card_le A D.χ₀ D.S₀ D.U_old w L
    have hwin : (∑ t ∈ Finset.range L,
        if w[t]? = some true then (freshAt A D.χ₀ D.S₀ D.U_old w t ∩ localWinners D z.1 z.2).card else 0) ≤
        2 * B_macro n :=
      le_trans (sum_freshAt_inter_card_le A D.χ₀ D.S₀ D.U_old (localWinners D z.1 z.2) w L)
        (localWinners_spec D z.1 z.2).1
    have hnat : ((localRun D z.1 z.2 L).U \ D.U_old).card ≤
        D.S₀.card + 2 * B_macro n +
        (∑ t ∈ Finset.range L,
          if isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            ((freshAt A D.χ₀ D.S₀ D.U_old w t).filter (fun v =>
              E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
          else 0) +
        (∑ t ∈ Finset.range L,
          if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((freshBirthUold A D.χ₀ D.S₀ D.U_old w t ∩ freshAt A D.χ₀ D.S₀ D.U_old w t) \ excl).filter (fun v =>
              E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
          else 0) +
        (∑ t ∈ Finset.range L,
          if ¬ isHitStepAt D z.1 z.2 t ∧ w[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((freshRemAt A D.χ₀ D.S₀ D.U_old w t \ excl).filter (fun v =>
              E_triv (A true v) ((w.drop (t + 1)).take (t + 1 - (t + 1))))).card
          else 0) := by
      have hsum := Finset.sum_le_sum hsplit_t
      simp only [Finset.sum_add_distrib] at hsum
      dsimp only at hsum ⊢
      omega
    have hcast : (((localRun D z.1 z.2 L).U \ D.U_old).card : ℝ) ≤ _ := Nat.cast_le.mpr hnat
    push_cast at hcast
    exact hcast
  have hexp_le := FinProb.expect_mono (localProb D) hdet_ub
  simp only [FinProb.expect_add, FinProb.expect_const, FinProb.expect_sum] at hexp_le
  have hΛ_nn : 0 ≤ Lambda2 := by unfold Lambda2 M_ub; positivity
  have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
  -- Bound the three `∑ t ∈ range L` sums
  have hHit :
      (∑ t ∈ Finset.range L,
        (localProb D).expect (fun z =>
          if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t).filter (fun v =>
              E_triv (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (2 * alphaTilt ^ 2 * M_ub * sm) := by
    calc _ ≤ ∑ t ∈ Finset.range L, (2 * alphaTilt ^ 2 * M_ub * sm) := by
          apply Finset.sum_le_sum; intro t ht
          have h := birth_subprob_domination_hit hadm D t (t + 1) (Nat.lt_succ_self t)
            (Nat.succ_le_of_lt (Finset.mem_range.mp ht)) E_triv
          simp only [E_triv, ↓reduceIte, FinProb.expect_const, mul_one] at h
          exact h
      _ = (L : ℝ) * (2 * alphaTilt ^ 2 * M_ub * sm) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hUold :
      (∑ t ∈ Finset.range L,
        (localProb D).expect (fun z =>
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            ((((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t ∩
                freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                  (localWord D z.1 z.2) t) \ excl).filter (fun v =>
              E_triv (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm)) := by
    calc _ ≤ ∑ t ∈ Finset.range L, (Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm)) := by
          apply Finset.sum_le_sum; intro t ht
          have ht_lt : t < L := Finset.mem_range.mp ht
          have hdom := birth_subprob_domination_nonHit_uncond hadm D t (t + 1) (Nat.lt_succ_self t)
            (Nat.succ_le_of_lt ht_lt)
            (fun A w s => freshBirthUold A D.χ₀ D.S₀ D.U_old w s ∩ freshAt A D.χ₀ D.S₀ D.U_old w s)
            (fun Y mb => Finset.inter_subset_right)
            (freshBirthUold_inter_adapted D t) E_triv
          simp only [E_triv, ↓reduceIte, FinProb.expect_const, mul_one] at hdom
          have hstep2 := step2_Abirth_Uold_expect_le hadm D t (le_of_lt ht_lt)
          have hinter_le :
              (localProb D).expect (fun z =>
                (((freshBirthUold (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) t ∩
                  freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                    (localWord D z.1 z.2) t).card : ℝ))) ≤
              (1003 / 10000 : ℝ) * sm :=
            le_trans (FinProb.expect_mono _ fun z =>
              Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) hstep2
          exact le_trans hdom (mul_le_mul_of_nonneg_left hinter_le (mul_nonneg hΛ_nn hα_nn))
      _ = (L : ℝ) * (Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hRem :
      (∑ t ∈ Finset.range L,
        (localProb D).expect (fun z =>
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            let excl :=
              if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D z.1 z.2
              else ∅
            (((freshRemAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t \ excl).filter (fun v =>
              E_triv (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take (t + 1 - (t + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm)) := by
    calc _ ≤ ∑ t ∈ Finset.range L, (Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm)) := by
          apply Finset.sum_le_sum; intro t ht
          have ht_lt : t < L := Finset.mem_range.mp ht
          have hdom := birth_subprob_domination_nonHit_uncond hadm D t (t + 1) (Nat.lt_succ_self t)
            (Nat.succ_le_of_lt ht_lt)
            (fun A w s => freshRemAt A D.χ₀ D.S₀ D.U_old w s)
            (fun Y mb => Finset.sdiff_subset)
            (freshRemAt_adapted D t) E_triv
          simp only [E_triv, ↓reduceIte, FinProb.expect_const, mul_one] at hdom
          exact le_trans hdom (mul_le_mul_of_nonneg_left (step1_Ffresh_rem_expect_le hadm D t ht_lt)
            (mul_nonneg hΛ_nn hα_nn))
      _ = (L : ℝ) * (Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hS0 : (D.S₀.card : ℝ) ≤ 2 * sm := D.hS0
  have hWin : 2 * (B_macro n : ℝ) ≤ (2 / 100000 : ℝ) * sm := two_B_macro_le_sEpoch (m := m) hadm
  have hL_ge : (32240 : ℝ) ≤ (L : ℝ) := by exact_mod_cast macroBlockLen_ge_32240 n δ₀ (m.1 + 1)
  have hsm_nn : 0 ≤ sm := by unfold sm sEpoch; have hδ := hadm.2.1; positivity
  have hconst_le : (2 + 2 / 100000 : ℝ) * sm ≤ (1 / 10000 : ℝ) * (L : ℝ) * sm := by
    nlinarith only [hL_ge, hsm_nn]
  have hcoeff :
      (1 / 10000 : ℝ) +
        2 * alphaTilt ^ 2 * M_ub +
        Lambda2 * alphaTilt * (1003 / 10000 : ℝ) +
        Lambda2 * alphaTilt * (58 / 100 : ℝ) ≤
      (286 / 1000 : ℝ) := by
    unfold Lambda2 M_ub alphaTilt
    norm_num
  have hLsm_nn : 0 ≤ (L : ℝ) * sm := mul_nonneg (Nat.cast_nonneg L) hsm_nn
  have hUold' :
      (∑ i ∈ Finset.range L,
        (localProb D).expect (fun ω =>
          if ¬ isHitStepAt D ω.1 ω.2 i ∧ (localWord D ω.1 ω.2)[i]? = some true then
            ((((freshBirthUold (patchDFA D.A₀ D.R_fresh ω.1) D.χ₀ D.S₀ D.U_old
                  (localWord D ω.1 ω.2) i ∩
                freshAt (patchDFA D.A₀ D.R_fresh ω.1) D.χ₀ D.S₀ D.U_old
                  (localWord D ω.1 ω.2) i) \
              (if L_macro n ≤ i ∧ (i - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D ω.1 ω.2 else ∅)).filter (fun v =>
              E_triv (patchDFA D.A₀ D.R_fresh ω.1 true v)
                (((localWord D ω.1 ω.2).drop (i + 1)).take (i + 1 - (i + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (Lambda2 * alphaTilt * ((1003 / 10000 : ℝ) * sm)) := hUold
  have hRem' :
      (∑ i ∈ Finset.range L,
        (localProb D).expect (fun ω =>
          if ¬ isHitStepAt D ω.1 ω.2 i ∧ (localWord D ω.1 ω.2)[i]? = some true then
            (((freshRemAt (patchDFA D.A₀ D.R_fresh ω.1) D.χ₀ D.S₀ D.U_old
                (localWord D ω.1 ω.2) i \
              (if L_macro n ≤ i ∧ (i - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
                localWinners D ω.1 ω.2 else ∅)).filter (fun v =>
              E_triv (patchDFA D.A₀ D.R_fresh ω.1 true v)
                (((localWord D ω.1 ω.2).drop (i + 1)).take (i + 1 - (i + 1))))).card : ℝ)
          else 0)) ≤
      (L : ℝ) * (Lambda2 * alphaTilt * ((58 / 100 : ℝ) * sm)) := hRem
  nlinarith only [hexp_le, hS0, hWin, hHit, hUold', hRem', hconst_le, hcoeff, hLsm_nn]

end SzykulaAvgReset
