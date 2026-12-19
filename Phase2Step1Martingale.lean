module

public import Phase2Step1Base

@[expose] public section

/-!
# Phase2Step1Martingale: Proposition 6.4 Step 1 — Two-Sided Supermartingale & Tape Cardinality Bounds

Proves the predictable supermartingale MGF lemma on `Unif(Fin n)^{Fin N}`, the upper/lower
exponential supermartingale MGF bounds for `tapeRraw` vs `tapeND`, and the deterministic
sandwich bounds linking `freshBirthBlue` to `tapeND`, `tapeRraw`, `badRepSet`, and `badHighSet`.
-/

namespace SzykulaAvgReset.Step1

open Finset BigOperators

/-- General predictable supermartingale MGF bound on `Unif(Fin n)^{Fin N}`. -/
lemma uniform_pi_predictable_prod_le_one {n : ℕ} [NeZero n] :
    ∀ (N : ℕ) (g : ∀ k : Fin N, (Fin k.1 → Fin n) → Fin n → ℝ),
      (∀ k pref x, 0 ≤ g k pref x) →
      (∀ k pref, (∑ x : Fin n, g k pref x) / (n : ℝ) ≤ 1) →
      (FinProb.pi (fun _ : Fin N => FinProb.uniform (Ω := Fin n))).expect
        (fun y => ∏ k : Fin N, g k (fun j => y ⟨j.1, lt_trans j.isLt k.isLt⟩) (y k)) ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro g _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, FinProb.expect_const, le_refl]
  | succ N ih =>
    intro g hg_nonneg hg_avg
    let e : ((Fin N → Fin n) × Fin n) ≃ (Fin (N + 1) → Fin n) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Fin n) p.1 p.2
        invFun := fun y => (Fin.init y, y (Fin.last N))
        left_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => Fin n) p.2 p.1) (Fin.snoc_last (α := fun _ => Fin n) p.2 p.1)
        right_inv := fun y => Fin.snoc_init_self y }
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    unfold FinProb.expect FinProb.pi FinProb.uniform
    simp only [Fintype.card_fin]
    rw [← Equiv.sum_comp e]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (pref : Fin N → Fin n),
        (∑ x : Fin n,
          (∏ _ : Fin (N + 1), (n : ℝ)⁻¹) *
            ∏ k : Fin (N + 1), g k
              (fun j => Fin.snoc (α := fun _ => Fin n) pref x ⟨j.1, lt_trans j.isLt k.isLt⟩)
              (Fin.snoc (α := fun _ => Fin n) pref x k)) =
        ((∏ _ : Fin N, (n : ℝ)⁻¹) *
          ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k)) *
          ((∑ x : Fin n, g (Fin.last N) pref x) / (n : ℝ)) := by
      intro pref
      have hterm : ∀ x : Fin n,
          (∏ _ : Fin (N + 1), (n : ℝ)⁻¹) *
            ∏ k : Fin (N + 1), g k
              (fun j => Fin.snoc (α := fun _ => Fin n) pref x ⟨j.1, lt_trans j.isLt k.isLt⟩)
              (Fin.snoc (α := fun _ => Fin n) pref x k) =
          (((∏ _ : Fin N, (n : ℝ)⁻¹) *
            ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k)) *
            (n : ℝ)⁻¹) * g (Fin.last N) pref x := by
        intro x
        rw [Fin.prod_univ_castSucc (f := fun _ : Fin (N + 1) => (n : ℝ)⁻¹)]
        rw [Fin.prod_univ_castSucc]
        have hlast_pref :
            (fun j : Fin (Fin.last N).1 =>
              Fin.snoc (α := fun _ => Fin n) pref x ⟨j.1, lt_trans j.isLt (Fin.last N).isLt⟩) =
            pref := by
          funext j
          have hj : (⟨j.1, lt_trans j.isLt (Fin.last N).isLt⟩ : Fin (N + 1)) = j.castSucc := rfl
          rw [hj, Fin.snoc_castSucc (α := fun _ => Fin n)]
        have hlast_val : Fin.snoc (α := fun _ => Fin n) pref x (Fin.last N) = x :=
          Fin.snoc_last (α := fun _ => Fin n) x pref
        have hcast_prod :
            (∏ k : Fin N, g k.castSucc
              (fun j => Fin.snoc (α := fun _ => Fin n) pref x
                ⟨j.1, lt_trans j.isLt k.castSucc.isLt⟩)
              (Fin.snoc (α := fun _ => Fin n) pref x k.castSucc)) =
            ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k) := by
          apply Finset.prod_congr rfl
          intro k _
          have hk_val : Fin.snoc (α := fun _ => Fin n) pref x k.castSucc = pref k :=
            Fin.snoc_castSucc (α := fun _ => Fin n) x pref k
          have hk_pref :
              (fun j : Fin k.castSucc.1 =>
                Fin.snoc (α := fun _ => Fin n) pref x ⟨j.1, lt_trans j.isLt k.castSucc.isLt⟩) =
              fun j : Fin k.1 => pref ⟨j.1, lt_trans j.isLt k.isLt⟩ := by
            funext j
            have hj : (⟨j.1, lt_trans j.isLt k.castSucc.isLt⟩ : Fin (N + 1)) =
                (⟨j.1, lt_trans j.isLt k.isLt⟩ : Fin N).castSucc := rfl
            rw [hj, Fin.snoc_castSucc (α := fun _ => Fin n)]
          exact congrArg₂ (g k.castSucc) hk_pref hk_val
        rw [hlast_pref, hlast_val, hcast_prod]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [div_eq_mul_inv]
      ring
    simp_rw [hsplit]
    calc
      ∑ pref : Fin N → Fin n,
          ((∏ _ : Fin N, (n : ℝ)⁻¹) *
            ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k)) *
            ((∑ x : Fin n, g (Fin.last N) pref x) / (n : ℝ))
        ≤ ∑ pref : Fin N → Fin n,
          (∏ _ : Fin N, (n : ℝ)⁻¹) *
            ∏ k : Fin N, g k.castSucc (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k) := by
            apply Finset.sum_le_sum
            intro pref _
            have hnonneg :
                0 ≤ (∏ _ : Fin N, (n : ℝ)⁻¹) *
                  ∏ k : Fin N, g k.castSucc
                    (fun j => pref ⟨j.1, lt_trans j.isLt k.isLt⟩) (pref k) :=
              mul_nonneg
                (Finset.prod_nonneg (fun _ _ => inv_nonneg.mpr hn_pos.le))
                (Finset.prod_nonneg (fun k _ => hg_nonneg k.castSucc _ _))
            exact mul_le_of_le_one_right hnonneg (hg_avg (Fin.last N) pref)
      _ ≤ 1 := by
            have hih := ih (fun k => g k.castSucc)
              (fun k pref x => hg_nonneg k.castSucc pref x)
              (fun k pref => hg_avg k.castSucc pref)
            unfold FinProb.expect FinProb.pi FinProb.uniform at hih
            simpa [Fintype.card_fin] using hih

private lemma blueSafeRedEnds_subset_blueSafeStarts {n : ℕ}
    (A : BinaryDFA n) (χ : Fin n → Bool) (w : List Bool) :
    blueSafeRedEnds A χ w ⊆ blueSafeStarts A χ w := by
  classical
  intro x hx
  exact (Finset.mem_filter.mp hx).1

private lemma sum_three_way_bound {n : ℕ} [NeZero n]
    (S R : Finset (Fin n)) (hRS : R ⊆ S) (f : Fin n → ℝ)
    {cR cS : ℝ}
    (hfR : ∀ x ∈ R, f x ≤ cR)
    (hfS : ∀ x ∈ S \ R, f x ≤ cS)
    (hfO : ∀ x ∉ S, f x ≤ 1) :
    (∑ x : Fin n, f x) ≤
      (n : ℝ) + (R.card : ℝ) * (cR - cS) + (S.card : ℝ) * (cS - 1) := by
  classical
  have hpart1 : (∑ x : Fin n, f x) = (∑ x ∈ S, f x) + (∑ x ∈ Finset.univ \ S, f x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    ext x; simp
  have hpart2 : (∑ x ∈ S, f x) = (∑ x ∈ R, f x) + (∑ x ∈ S \ R, f x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    exact (Finset.union_sdiff_of_subset hRS).symm
  have h1 : ∑ x ∈ R, f x ≤ (R.card : ℝ) * cR := by
    calc ∑ x ∈ R, f x ≤ ∑ _x ∈ R, cR := Finset.sum_le_sum (fun x hx => hfR x hx)
      _ = (R.card : ℝ) * cR := by simp
  have h2 : ∑ x ∈ S \ R, f x ≤ ((S \ R).card : ℝ) * cS := by
    calc ∑ x ∈ S \ R, f x ≤ ∑ _x ∈ S \ R, cS := Finset.sum_le_sum (fun x hx => hfS x hx)
      _ = ((S \ R).card : ℝ) * cS := by simp
  have h3 : ∑ x ∈ Finset.univ \ S, f x ≤ ((Finset.univ \ S).card : ℝ) * 1 := by
    calc ∑ x ∈ Finset.univ \ S, f x ≤ ∑ _x ∈ Finset.univ \ S, (1 : ℝ) :=
          Finset.sum_le_sum (fun x hx => hfO x (Finset.mem_sdiff.mp hx).2)
      _ = ((Finset.univ \ S).card : ℝ) * 1 := by simp
  have hcardSR : ((S \ R).card : ℝ) = (S.card : ℝ) - (R.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hRS, Nat.cast_sub (Finset.card_le_card hRS)]
  have hcardUS : ((Finset.univ \ S).card : ℝ) = (n : ℝ) - (S.card : ℝ) := by
    have hle : S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ S)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Nat.cast_sub hle, Finset.card_univ, Fintype.card_fin]
  rw [hcardSR] at h2
  rw [hcardUS] at h3
  rw [hpart1, hpart2]
  linarith

lemma supermartingale_upper_mgf_le_one {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) (τ : ℕ) :
    (FinProb.pi (fun _ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) =>
      FinProb.uniform (Ω := Fin n))).expect
      (fun y => Real.exp ((4 / 100 : ℝ) * (tapeRraw D w τ y - (275 / 1000 : ℝ) * tapeND D w τ y))) ≤ 1 := by
  classical
  let N := macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card
  let g : ∀ k : Fin N, (Fin k.1 → Fin n) → Fin n → ℝ := fun k pref x =>
    let st := tapeStatePrefix D w k.1 pref
    let W := subword (List.ofFn w) (st.t + 1) τ
    Real.exp ((4 / 100 : ℝ) *
      ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
        (275 / 1000 : ℝ) *
          (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0)))
  have hfunc : ∀ y : Fin N → Fin n,
      Real.exp ((4 / 100 : ℝ) * (tapeRraw D w τ y - (275 / 1000 : ℝ) * tapeND D w τ y)) =
      ∏ k : Fin N, g k (fun j => y ⟨j.1, lt_trans j.isLt k.isLt⟩) (y k) := by
    intro y
    unfold tapeRraw tapeND
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    dsimp only [g]
    rw [tapeState_eq_prefix D w y k.1 (le_of_lt k.isLt)]
  simp_rw [hfunc]
  apply uniform_pi_predictable_prod_le_one N g
  · intro k pref x
    exact (Real.exp_pos _).le
  · intro k pref
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [div_le_one hn_pos]
    let st := tapeStatePrefix D w k.1 pref
    let W := subword (List.ofFn w) (st.t + 1) τ
    by_cases hact : tapeLowActive D w τ st
    · have hW_len : W.length ≤ L_max n := by
        have hLm : macroBlockLen n δ₀ (m.1 + 1) ≤ L_max n :=
          le_trans (macroBlockLen_le_L_max_sub_one hadm m.isLt) (Nat.sub_le _ _)
        calc W.length ≤ (List.ofFn w).length := subword_length_le _ _ _
          _ = macroBlockLen n δ₀ (m.1 + 1) := List.length_ofFn
          _ ≤ L_max n := hLm
      have hW_cnt : W.count true < J0Param n := hact.2.2
      have hEDR := D.hEDR W hW_len hW_cnt
      have hRS : blueSafeRedEnds D.A₀ D.χ₀ W ⊆ blueSafeStarts D.A₀ D.χ₀ W :=
        blueSafeRedEnds_subset_blueSafeStarts D.A₀ D.χ₀ W
      have hsum_le := sum_three_way_bound
        (blueSafeStarts D.A₀ D.χ₀ W) (blueSafeRedEnds D.A₀ D.χ₀ W) hRS (g k pref)
        (cR := 1 + (29 / 1000 : ℝ) + (29 / 1000 : ℝ) ^ 2)
        (cS := 1 + (-(11 / 1000 : ℝ)) + (-(11 / 1000 : ℝ)) ^ 2)
        (by
          intro x hxR
          have hxS := hRS hxR
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
              (275 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0))) ≤ _
          simp only [hact, hxR, hxS, and_self, ↓reduceIte]
          have harg : (4 / 100 : ℝ) * ((1 : ℝ) - (275 / 1000 : ℝ) * 1) = (29 / 1000 : ℝ) := by norm_num
          rw [harg]
          exact exp_le_one_add_add_sq (by norm_num))
        (by
          intro x hxSR
          obtain ⟨hxS, hxnotR⟩ := Finset.mem_sdiff.mp hxSR
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
              (275 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0))) ≤ _
          simp only [hact, hxS, hxnotR, and_false, and_self, ↓reduceIte]
          have harg : (4 / 100 : ℝ) * ((0 : ℝ) - (275 / 1000 : ℝ) * 1) = -(11 / 1000 : ℝ) := by norm_num
          rw [harg]
          exact exp_le_one_add_add_sq (by norm_num))
        (by
          intro x hxnotS
          have hxnotR : x ∉ blueSafeRedEnds D.A₀ D.χ₀ W := fun h => hxnotS (hRS h)
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
              (275 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0))) ≤ _
          simp only [hxnotR, hxnotS, and_false, ↓reduceIte]
          norm_num)
      have hR_ub : ((blueSafeRedEnds D.A₀ D.χ₀ W).card : ℝ) ≤
          (105 / 100 : ℝ) * (1 / 4 : ℝ) * ((blueSafeStarts D.A₀ D.χ₀ W).card : ℝ) := by
        simpa [pRed] using hEDR.2.2.2
      have hS_nonneg : (0 : ℝ) ≤ ((blueSafeStarts D.A₀ D.χ₀ W).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hconst : ∀ x : Fin n, g k pref x = 1 := by
        intro x
        dsimp only [g]
        change Real.exp ((4 / 100 : ℝ) *
          ((if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
            (275 / 1000 : ℝ) *
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0))) = 1
        simp only [hact, false_and, ↓reduceIte]
        norm_num
      simp [hconst]

lemma supermartingale_lower_mgf_le_one {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) (τ : ℕ) :
    (FinProb.pi (fun _ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) =>
      FinProb.uniform (Ω := Fin n))).expect
      (fun y => Real.exp ((4 / 100 : ℝ) * ((215 / 1000 : ℝ) * tapeND D w τ y - tapeRraw D w τ y))) ≤ 1 := by
  classical
  let N := macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card
  let g : ∀ k : Fin N, (Fin k.1 → Fin n) → Fin n → ℝ := fun k pref x =>
    let st := tapeStatePrefix D w k.1 pref
    let W := subword (List.ofFn w) (st.t + 1) τ
    Real.exp ((4 / 100 : ℝ) *
      ((215 / 1000 : ℝ) *
          (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
        (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0)))
  have hfunc : ∀ y : Fin N → Fin n,
      Real.exp ((4 / 100 : ℝ) * ((215 / 1000 : ℝ) * tapeND D w τ y - tapeRraw D w τ y)) =
      ∏ k : Fin N, g k (fun j => y ⟨j.1, lt_trans j.isLt k.isLt⟩) (y k) := by
    intro y
    unfold tapeRraw tapeND
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    dsimp only [g]
    rw [tapeState_eq_prefix D w y k.1 (le_of_lt k.isLt)]
  simp_rw [hfunc]
  apply uniform_pi_predictable_prod_le_one N g
  · intro k pref x
    exact (Real.exp_pos _).le
  · intro k pref
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [div_le_one hn_pos]
    let st := tapeStatePrefix D w k.1 pref
    let W := subword (List.ofFn w) (st.t + 1) τ
    by_cases hact : tapeLowActive D w τ st
    · have hW_len : W.length ≤ L_max n := by
        have hLm : macroBlockLen n δ₀ (m.1 + 1) ≤ L_max n :=
          le_trans (macroBlockLen_le_L_max_sub_one hadm m.isLt) (Nat.sub_le _ _)
        calc W.length ≤ (List.ofFn w).length := subword_length_le _ _ _
          _ = macroBlockLen n δ₀ (m.1 + 1) := List.length_ofFn
          _ ≤ L_max n := hLm
      have hW_cnt : W.count true < J0Param n := hact.2.2
      have hEDR := D.hEDR W hW_len hW_cnt
      have hRS : blueSafeRedEnds D.A₀ D.χ₀ W ⊆ blueSafeStarts D.A₀ D.χ₀ W :=
        blueSafeRedEnds_subset_blueSafeStarts D.A₀ D.χ₀ W
      have hsum_le := sum_three_way_bound
        (blueSafeStarts D.A₀ D.χ₀ W) (blueSafeRedEnds D.A₀ D.χ₀ W) hRS (g k pref)
        (cR := 1 + (-(314 / 10000 : ℝ)) + (-(314 / 10000 : ℝ)) ^ 2)
        (cS := 1 + (86 / 10000 : ℝ) + (86 / 10000 : ℝ) ^ 2)
        (by
          intro x hxR
          have hxS := hRS hxR
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((215 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0))) ≤ _
          simp only [hact, hxS, hxR, and_self, ↓reduceIte]
          have harg : (4 / 100 : ℝ) * ((215 / 1000 : ℝ) * 1 - (1 : ℝ)) = -(314 / 10000 : ℝ) := by norm_num
          rw [harg]
          exact exp_le_one_add_add_sq (by norm_num))
        (by
          intro x hxSR
          obtain ⟨hxS, hxnotR⟩ := Finset.mem_sdiff.mp hxSR
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((215 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0))) ≤ _
          simp only [hact, hxS, hxnotR, and_false, and_self, ↓reduceIte]
          have harg : (4 / 100 : ℝ) * ((215 / 1000 : ℝ) * 1 - (0 : ℝ)) = (86 / 10000 : ℝ) := by norm_num
          rw [harg]
          exact exp_le_one_add_add_sq (by norm_num))
        (by
          intro x hxnotS
          have hxnotR : x ∉ blueSafeRedEnds D.A₀ D.χ₀ W := fun h => hxnotS (hRS h)
          dsimp only [g]
          change Real.exp ((4 / 100 : ℝ) *
            ((215 / 1000 : ℝ) *
                (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0))) ≤ _
          simp only [hxnotS, hxnotR, and_false, ↓reduceIte]
          norm_num)
      have hR_lb : (90 / 100 : ℝ) * (1 / 4 : ℝ) * ((blueSafeStarts D.A₀ D.χ₀ W).card : ℝ) ≤
          ((blueSafeRedEnds D.A₀ D.χ₀ W).card : ℝ) := by
        simpa [pRed] using hEDR.2.2.1
      have hS_nonneg : (0 : ℝ) ≤ ((blueSafeStarts D.A₀ D.χ₀ W).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hconst : ∀ x : Fin n, g k pref x = 1 := by
        intro x
        dsimp only [g]
        change Real.exp ((4 / 100 : ℝ) *
          ((215 / 1000 : ℝ) *
              (if tapeLowActive D w τ st ∧ x ∈ blueSafeStarts D.A₀ D.χ₀ W then (1 : ℝ) else 0) -
            (if tapeLowActive D w τ st ∧ x ∈ blueSafeRedEnds D.A₀ D.χ₀ W then (1 : ℝ) else 0))) = 1
        simp only [hact, false_and, ↓reduceIte]
        norm_num
      simp [hconst]

/-! ### Linking `freshBirthBlue` Cardinalities to `tapeND`, `tapeRraw`, `badRepSet`, `badHighSet` -/

private lemma isBlueSafe_patchDFA_congr {n : ℕ} {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n) :
    ∀ (w : List Bool) (x : Fin n),
      (isBlueSafe (patchDFA D.A₀ D.R_fresh Y) D.χ₀ w x ↔ isBlueSafe D.A₀ D.χ₀ w x) ∧
      (isBlueSafe D.A₀ D.χ₀ w x → applyWord (patchDFA D.A₀ D.R_fresh Y) w x = applyWord D.A₀ w x)
  | [], _ => ⟨Iff.rfl, fun _ => rfl⟩
  | c :: ws, x => by
    have hstep : (c = true → D.χ₀ x = true) → patchDFA D.A₀ D.R_fresh Y c x = D.A₀ c x := by
      intro hc
      cases c with
      | false => rfl
      | true =>
        have hblue : D.χ₀ x = true := hc rfl
        have hnot : x ∉ D.R_fresh := by
          simp [MacroGoodData.R_fresh, hblue]
        simp [patchDFA, hnot]
    constructor
    · constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hstep h1] at h2
        exact (isBlueSafe_patchDFA_congr D Y ws (D.A₀ c x)).1.mp h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hstep h1]
        exact (isBlueSafe_patchDFA_congr D Y ws (D.A₀ c x)).1.mpr h2
    · rintro ⟨h1, h2⟩
      simp only [applyWord_cons, hstep h1]
      exact (isBlueSafe_patchDFA_congr D Y ws (D.A₀ c x)).2 h2

lemma freshBirthBlue_tape_bounds {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool)
    (Y_t : D.R_fresh → Fin n) (ξ : Fin (macroBlockLen n δ₀ (m.1 + 1) * D.S₀.card) → Fin n)
    {τ : ℕ} (hτ : τ ≤ macroBlockLen n δ₀ (m.1 + 1)) :
    let y := tapeOf D w Y_t ξ
    let A_t := patchDFA D.A₀ D.R_fresh Y_t
    let wL := List.ofFn w
    let Af := freshBirthBlue A_t D.χ₀ D.S₀ D.U_old wL τ
    let AfR := Af.filter (fun z => D.χ₀ z = false)
    (Af.card : ℝ) ≤ tapeND D w τ y + (badHighSet D w y).card ∧
    (AfR.card : ℝ) ≤ tapeRraw D w τ y + (badHighSet D w y).card ∧
    tapeND D w τ y ≤ (D.S₀.card : ℝ) + (badRepSet D w y).card ∧
    tapeRraw D w τ y ≤ (AfR.card : ℝ) + (badRepSet D w y).card := by
  classical
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let Ncap := L * D.S₀.card
  let y := tapeOf D w Y_t ξ
  let A_t := patchDFA D.A₀ D.R_fresh Y_t
  let wL := List.ofFn w
  let Af := freshBirthBlue A_t D.χ₀ D.S₀ D.U_old wL τ
  let AfR := Af.filter (fun z => D.χ₀ z = false)
  let st : Fin Ncap → TapeState n := fun i => tapeState D w y i.1 (le_of_lt i.isLt)
  let I_low : Finset (Fin Ncap) :=
    Finset.univ.filter (fun i =>
      tapeLowActive D w τ (st i) ∧ y i ∈ blueSafeStarts D.A₀ D.χ₀ (subword wL ((st i).t + 1) τ))
  let I_red : Finset (Fin Ncap) :=
    Finset.univ.filter (fun i =>
      tapeLowActive D w τ (st i) ∧ y i ∈ blueSafeRedEnds D.A₀ D.χ₀ (subword wL ((st i).t + 1) τ))
  have htapeND : tapeND D w τ y = (I_low.card : ℝ) := by
    unfold tapeND
    simp only [Finset.sum_boole, Nat.cast_inj]
    congr 1
  have htapeRraw : tapeRraw D w τ y = (I_red.card : ℝ) := by
    unfold tapeRraw
    simp only [Finset.sum_boole, Nat.cast_inj]
    congr 1
  let φ_low : Fin Ncap → Fin n := fun i => applyWord D.A₀ (subword wL ((st i).t + 1) τ) (y i)
  let φ_high : (Fin Ncap × Fin L × Fin (L + 1)) → Fin n :=
    fun p => applyWord D.A₀ (subword wL (p.2.1.1 + 1) p.2.2.1) (y p.1)
  -- Helper: any z ∈ Af comes from either I_low or badHighSet (and if χ₀ z = false, from I_red or badHighSet).
  have hAf_decomp : ∀ z ∈ Af,
      (∃ i ∈ I_low, φ_low i = z ∧ (D.χ₀ z = false → i ∈ I_red)) ∨
      (∃ p ∈ badHighSet D w y, φ_high p = z) := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    rcases hz'.2 with ⟨t, ht_lt_τ, hwt, v, hvF, hsurvBlue, happly⟩
    have ht_lt_L : t < L := lt_of_lt_of_le ht_lt_τ hτ
    obtain ⟨i, vR, hvR_eq, hact, hst_t, hyi⟩ :=
      tapeOf_exists_active_of_fresh D w Y_t ξ ht_lt_L hwt hvF
    change (st i).t = t at hst_t
    change y i = A_t true v at hyi
    have hq_ne : (st i).queue ≠ [] := by
      intro hq
      have hnone := tapeActiveVert_eq_none D w y i hq
      rw [hnone] at hact
      cases hact
    have hW_eq : (wL.drop (t + 1)).take (τ - (t + 1)) = subword wL (t + 1) τ := rfl
    rw [hW_eq, ← hyi] at hsurvBlue happly
    have hbs_At : isBlueSafe A_t D.χ₀ (subword wL (t + 1) τ) (y i) :=
      (survivesInBlue_iff_isBlueSafe A_t D.χ₀ _ _).mp hsurvBlue
    have hcongr := isBlueSafe_patchDFA_congr D Y_t (subword wL (t + 1) τ) (y i)
    have hbs_A0 : isBlueSafe D.A₀ D.χ₀ (subword wL (t + 1) τ) (y i) := hcongr.1.mp hbs_At
    have happly_A0 : applyWord D.A₀ (subword wL (t + 1) τ) (y i) = z :=
      (hcongr.2 hbs_A0).symm.trans happly
    have hyi_starts : y i ∈ blueSafeStarts D.A₀ D.χ₀ (subword wL (t + 1) τ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbs_A0⟩
    by_cases hcnt : (subword wL (t + 1) τ).count true < J0Param n
    · left
      have hlow : tapeLowActive D w τ (st i) := ⟨hq_ne, by rw [hst_t]; exact ht_lt_τ, by rw [hst_t]; exact hcnt⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow, by rw [hst_t]; exact hyi_starts⟩,
        by dsimp only [φ_low]; rw [hst_t]; exact happly_A0, ?_⟩
      intro hχz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow, ?_⟩
      rw [hst_t]
      exact Finset.mem_filter.mpr ⟨hyi_starts, by rw [happly_A0]; exact hχz⟩
    · right
      have hge : J0Param n ≤ (subword wL (t + 1) τ).count true := not_lt.mp hcnt
      let p : Fin Ncap × Fin L × Fin (L + 1) := (i, ⟨t, ht_lt_L⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩)
      refine ⟨p, ?_, happly_A0⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_lt_τ, hge, hyi_starts⟩
  -- 1. Af.card ≤ I_low.card + (badHighSet D w y).card
  have h1_nat : Af.card ≤ I_low.card + (badHighSet D w y).card := by
    have hsub : Af ⊆ I_low.image φ_low ∪ (badHighSet D w y).image φ_high := by
      intro z hz
      rcases hAf_decomp z hz with ⟨i, hi, hφ, _⟩ | ⟨p, hp, hφ⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, hφ⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, hφ⟩)
    calc Af.card ≤ (I_low.image φ_low ∪ (badHighSet D w y).image φ_high).card := Finset.card_le_card hsub
      _ ≤ (I_low.image φ_low).card + ((badHighSet D w y).image φ_high).card := Finset.card_union_le _ _
      _ ≤ I_low.card + (badHighSet D w y).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  -- 2. AfR.card ≤ I_red.card + (badHighSet D w y).card
  have h2_nat : AfR.card ≤ I_red.card + (badHighSet D w y).card := by
    have hsub : AfR ⊆ I_red.image φ_low ∪ (badHighSet D w y).image φ_high := by
      intro z hz
      obtain ⟨hzAf, hχz⟩ := Finset.mem_filter.mp hz
      rcases hAf_decomp z hzAf with ⟨i, _, hφ, hired⟩ | ⟨p, hp, hφ⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hired hχz, hφ⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, hφ⟩)
    calc AfR.card ≤ (I_red.image φ_low ∪ (badHighSet D w y).image φ_high).card := Finset.card_le_card hsub
      _ ≤ (I_red.image φ_low).card + ((badHighSet D w y).image φ_high).card := Finset.card_union_le _ _
      _ ≤ I_red.card + (badHighSet D w y).card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  -- Helper for (3) and (4): every i ∈ I_low maps under φ_low into Af (hence into detStateAt).
  have hI_low_mem_Af : ∀ i ∈ I_low, φ_low i ∈ Af := by
    intro i hi
    obtain ⟨_, hlow, hyi_starts⟩ := Finset.mem_filter.mp hi
    have hq_ne : (st i).queue ≠ [] := hlow.1
    cases hq : (st i).queue with
    | nil => exact absurd hq hq_ne
    | cons v0 rest =>
      have hv0F := ((tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.2.2.2.1 v0 (by rw [hq]; simp)).1
      have hU := (tapeState_basicInv D w y i.1 (le_of_lt i.isLt)).2.2.1
      have hf := Finset.mem_filter.mp hv0F
      let vR : D.R_fresh := ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hf.2.1, fun h => hf.2.2 (hU h)⟩⟩
      have hact : tapeActiveVert D w y i = some vR := tapeActiveVert_eq_some D w y i (v := vR) hq
      obtain ⟨_, hwt, hvF, _, hyi⟩ := tapeOf_active_spec D w Y_t ξ i vR hact
      change y i = A_t true vR.1 at hyi
      have hbs_A0 : isBlueSafe D.A₀ D.χ₀ (subword wL ((st i).t + 1) τ) (y i) :=
        (Finset.mem_filter.mp hyi_starts).2
      have hcongr := isBlueSafe_patchDFA_congr D Y_t (subword wL ((st i).t + 1) τ) (y i)
      have hbs_At : isBlueSafe A_t D.χ₀ (subword wL ((st i).t + 1) τ) (A_t true vR.1) := by
        rw [← hyi]; exact hcongr.1.mpr hbs_A0
      have hsurvBlue : survivesInBlue A_t D.χ₀ (subword wL ((st i).t + 1) τ) (A_t true vR.1) :=
        (survivesInBlue_iff_isBlueSafe A_t D.χ₀ _ _).mpr hbs_At
      have happly_At : applyWord A_t (subword wL ((st i).t + 1) τ) (A_t true vR.1) = φ_low i := by
        rw [← hyi]; exact hcongr.2 hbs_A0
      have hmem_det : φ_low i ∈ detStateAt A_t D.χ₀ D.S₀ D.U_old wL τ := by
        have hv_det : vR.1 ∈ detStateAt A_t D.χ₀ D.S₀ D.U_old wL (st i).t :=
          (Finset.mem_filter.mp hvF).1
        obtain ⟨x₀, hx₀, hx₀_eq⟩ := (mem_detStateAt_iff A_t D.χ₀ D.S₀ D.U_old wL (st i).t vR.1).mp hv_det
        refine (mem_detStateAt_iff A_t D.χ₀ D.S₀ D.U_old wL τ (φ_low i)).mpr ⟨x₀, hx₀, ?_⟩
        rw [← applyWord_subword_eq A_t wL (Nat.succ_le_of_lt hlow.2.1) x₀,
          applyWord_take_succ A_t wL hwt x₀, hx₀_eq, happly_At]
      exact Finset.mem_filter.mpr ⟨hmem_det, (st i).t, hlow.2.1, hwt, vR.1, hvF, hsurvBlue, happly_At⟩
  -- Helper for (3) and (4): colliding pairs in I_low inject into badRepSet.
  have hpairs_le :
      ((I_low ×ˢ I_low).filter (fun p => p.1 < p.2 ∧ φ_low p.1 = φ_low p.2)).card ≤
        (badRepSet D w y).card := by
    let P_low := (I_low ×ˢ I_low).filter (fun p => p.1 < p.2 ∧ φ_low p.1 = φ_low p.2)
    by_cases hLpos : 0 < L
    · let ψ : Fin Ncap × Fin Ncap → Fin Ncap × Fin Ncap × Fin L × Fin L × Fin (L + 1) :=
        fun p => (p.1, p.2, ⟨(st p.1).t % L, Nat.mod_lt _ hLpos⟩,
          ⟨(st p.2).t % L, Nat.mod_lt _ hLpos⟩, ⟨τ, Nat.lt_succ_of_le hτ⟩)
      apply Finset.card_le_card_of_injOn ψ
      · intro p hp
        obtain ⟨hp_prod, hij, hφeq⟩ := Finset.mem_filter.mp hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
        obtain ⟨_, hlow_i, hyi_s⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, hlow_j, hyj_s⟩ := Finset.mem_filter.mp hj
        have hti_lt : (st p.1).t < L := lt_of_lt_of_le hlow_i.2.1 hτ
        have htj_lt : (st p.2).t < L := lt_of_lt_of_le hlow_j.2.1 hτ
        have hti_mod : (st p.1).t % L = (st p.1).t := Nat.mod_eq_of_lt hti_lt
        have htj_mod : (st p.2).t % L = (st p.2).t := Nat.mod_eq_of_lt htj_lt
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [ψ]
        rw [hti_mod, htj_mod]
        exact ⟨hij, hlow_i.2.1, hlow_j.2.1, hyi_s, hyj_s, hφeq⟩
      · intro p₁ _ p₂ _ heq
        dsimp only [ψ] at heq
        have h1 : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
        have h2 : p₁.2 = p₂.2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        exact Prod.ext h1 h2
    · have hPempty : P_low = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        have hi := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hti := (Finset.mem_filter.mp hi).2.1.2.1
        omega
      change P_low.card ≤ _
      rw [hPempty, Finset.card_empty]
      exact Nat.zero_le _
  -- 3. I_low.card ≤ D.S₀.card + (badRepSet D w y).card
  have h3_nat : I_low.card ≤ D.S₀.card + (badRepSet D w y).card := by
    have hcard := card_le_card_image_add_pairs I_low φ_low
    have himg : (I_low.image φ_low).card ≤ D.S₀.card := by
      have hsub : I_low.image φ_low ⊆ detStateAt A_t D.χ₀ D.S₀ D.U_old wL τ := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp (hI_low_mem_Af i hi)).1
      calc (I_low.image φ_low).card
          ≤ (detStateAt A_t D.χ₀ D.S₀ D.U_old wL τ).card := Finset.card_le_card hsub
        _ = (D.S₀.image (applyWord A_t (wL.take τ))).card := by
            unfold detStateAt; rw [detRun_fst_eq_image]
        _ ≤ D.S₀.card := Finset.card_image_le
    exact le_trans hcard (Nat.add_le_add himg hpairs_le)
  -- 4. I_red.card ≤ AfR.card + (badRepSet D w y).card
  have h4_nat : I_red.card ≤ AfR.card + (badRepSet D w y).card := by
    have hcard := card_le_card_image_add_pairs I_red φ_low
    have hI_red_sub : I_red ⊆ I_low := by
      intro i hi
      obtain ⟨_, hlow, hyi_r⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlow, blueSafeRedEnds_subset_blueSafeStarts D.A₀ D.χ₀ _ hyi_r⟩
    have himg : (I_red.image φ_low).card ≤ AfR.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hmemAf := hI_low_mem_Af i (hI_red_sub hi)
      have hyi_r := (Finset.mem_filter.mp hi).2.2
      have hχ : D.χ₀ (φ_low i) = false := (Finset.mem_filter.mp hyi_r).2
      exact Finset.mem_filter.mpr ⟨hmemAf, hχ⟩
    have hpairs_red :
        ((I_red ×ˢ I_red).filter (fun p => p.1 < p.2 ∧ φ_low p.1 = φ_low p.2)).card ≤
          (badRepSet D w y).card := by
      refine le_trans (Finset.card_le_card ?_) hpairs_le
      intro p hp
      obtain ⟨hp_prod, hrest⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI_red_sub hi, hI_red_sub hj⟩, hrest⟩
    exact le_trans hcard (Nat.add_le_add himg hpairs_red)
  dsimp only
  rw [htapeND, htapeRraw]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (by first | exact h1_nat | exact h2_nat | exact h3_nat | exact h4_nat)


end SzykulaAvgReset.Step1
