module

public import Phase2Prop64Defs

@[expose] public section

/-!
# Phase2RN: Exact-`ℙ_α` Local Word Law, Clean RN Coupling & `A` vs `Ã` Comparison

Formalizes the coupling and deterministic perturbation layer of Proposition 6.4:
- `localWord_law`: exact `ℙ_α^{\otimes L}` marginal distribution of `localWordFn`.
- `clean_rn_transfer`: Theorem 6.2(2) clean Radon–Nikodym transfer from `(W_alg, Ỹ)` to
  the independent space `localIndProb D` with error `≤ 5/10000` and factor `2 n^{1/8}`.
- `local_vs_tilde_diff`: deterministic bounds comparing `detRun` under `Y` vs `tildeY`
  (identical on `[0, L_macro]`, `≤ 4 B_macro L` state difference, `≤ 4 B_macro L²` reveal
  difference, and `≤ 5 B_macro L³` trajectory-set difference).
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-- Pointwise exact-`ℙ_α` mass of `localWordFn`. -/
private lemma localWord_point_prob {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) :
    (localProb D).prob (fun z => localWordFn D z.1 z.2 = w) =
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one
        (macroBlockLen n δ₀ (m.1 + 1))).weight w := by
  classical
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let Lm := L_macro n
  let Bm := B_macro n
  let L := macroBlockLen n δ₀ em
  let w_pad : Fin Lm → Bool := fun i =>
    w ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right Lm (Bm * (1 + dm)))⟩
  let w_steps : List Bool := (List.ofFn w).drop Lm
  have hw_len : (List.ofFn w).length = L := List.length_ofFn
  have hw_pad_len : (List.ofFn w_pad).length = Lm := List.length_ofFn
  have hw_steps_len : w_steps.length = Bm * (1 + dm) := by
    rw [show w_steps.length = (List.ofFn w).length - Lm from List.length_drop, hw_len]
    change (Lm + Bm * (1 + dm)) - Lm = Bm * (1 + dm)
    omega
  have hw_split : List.ofFn w = List.ofFn w_pad ++ w_steps := by
    have htake : (List.ofFn w).take Lm = List.ofFn w_pad := by
      apply List.ext_getElem
      · rw [List.length_take, hw_len, hw_pad_len]
        exact min_eq_left (Nat.le_add_right Lm (Bm * (1 + dm)))
      · intro i h1 h2
        simp [w_pad]
    rw [← htake]
    exact (List.take_append_drop Lm (List.ofFn w)).symm
  let P_Y0 := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
  let P_pad := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one Lm
  let P_st := FinProb.pi (fun _ : Fin Bm => stepAuxProb n δ₀ em)
  -- Characterize `localWordFn D Y mb = w` in terms of `mb.1 = w_pad` and `stepsRun`
  have hiff : ∀ (Y : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ em),
      localWordFn D Y mb = w ↔
        mb.1 = w_pad ∧
        (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm mb.2
          (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
          (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.1 = w_steps := by
    intro Y mb
    constructor
    · intro h
      have hlist : localWord D Y mb = List.ofFn w := by
        rw [← list_ofFn_localWordFn, h]
      unfold localWord localWordAndWinners at hlist
      dsimp only at hlist
      rw [hw_split] at hlist
      have hlen : (List.ofFn mb.1).length = (List.ofFn w_pad).length := by
        simp [Lm]
      obtain ⟨hp, hs⟩ := List.append_inj hlist hlen
      have hmb1 : mb.1 = w_pad := by
        funext i
        have := congrArg (fun l => l[i.1]?) hp
        exact (by simpa [Lm] using this : i.1 < Lm ∧ _).2
      refine ⟨hmb1, ?_⟩
      simpa [hmb1, Bm] using hs
    · rintro ⟨hmb1, hst⟩
      have hlist : localWord D Y mb = List.ofFn w := by
        unfold localWord localWordAndWinners
        dsimp only
        rw [hw_split, hmb1]
        exact congrArg (List.ofFn w_pad ++ ·) hst
      funext i
      have hi : i.1 < L := i.isLt
      have hget := congrArg (fun l => l[i.1]?) hlist
      have h1 : (localWord D Y mb)[i.1]? = some (localWordFn D Y mb i) := by
        simp [localWordFn, localWord_length, hi, L, em]
      have h2 : (List.ofFn w)[i.1]? = some (w i) := by
        simp [hi, L, em]
      rw [h1, h2] at hget
      exact Option.some.inj hget
  -- Rewrite LHS as `P_pad.weight w_pad * P_Y0.expect (fun Y => P_st.expect ...)`
  have hlhs : (localProb D).prob (fun z => localWordFn D z.1 z.2 = w) =
      P_pad.weight w_pad *
        P_Y0.expect (fun Y => P_st.expect (fun st =>
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
          if (stepsRun D A Bm st r_pad.1 r_pad.2).2.2.1 = w_steps then (1 : ℝ) else 0)) := by
    rw [FinProb.prob_eq_expect_indicator]
    unfold localProb macroBlockAuxProb FinProb.expect
    simp_rw [FinProb.prod]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (∑ Y : D.R_fresh → Fin n, ∑ st : Fin Bm → StepAux n δ₀ em,
      P_Y0.weight Y * (P_pad.weight w_pad * P_st.weight st) *
        (if (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
              (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
              (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.1 = w_steps
         then (1 : ℝ) else 0))
    · apply Finset.sum_congr rfl; intro Y _
      rw [Finset.sum_eq_single w_pad]
      · apply Finset.sum_congr rfl; intro st _
        by_cases h : localWordFn D Y (w_pad, st) = w
        · simp [h, ((hiff Y (w_pad, st)).mp h).2]; rfl
        · have hns : (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
              (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
              (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.1 ≠ w_steps :=
            fun hs => h ((hiff Y (w_pad, st)).mpr ⟨rfl, hs⟩)
          simp [h, hns]
      · intro b _ hb
        apply Finset.sum_eq_zero; intro st _
        have hne : localWordFn D Y (b, st) ≠ w := fun h => hb ((hiff Y (b, st)).mp h).1
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ w_pad) h
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro Y _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro st _
      ring
  rw [hlhs]
  -- Evaluate the inner expectation via `detRun_expect_const` + `stepsRun_word_prob`
  have hinner : P_Y0.expect (fun Y => P_st.expect (fun st =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
      if (stepsRun D A Bm st r_pad.1 r_pad.2).2.2.1 = w_steps then (1 : ℝ) else 0)) =
      wordProbAlpha alphaTilt w_steps := by
    let eFresh : D.R_fresh ≃ {v : D.R_fresh // v.1 ∉ D.U_old} :=
      { toFun := fun v => ⟨v, (Finset.mem_filter.mp v.2).2.2⟩
        invFun := fun v => v.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eY : (D.R_fresh → Fin n) ≃ ({v : D.R_fresh // v.1 ∉ D.U_old} → Fin n) :=
      Equiv.arrowCongr eFresh (Equiv.refl (Fin n))
    let Y_bg0 : D.R_fresh → Fin n := fun _ => 0
    have hover : ∀ Y : D.R_fresh → Fin n, overrideY D.U_old Y_bg0 (eY Y) = Y := by
      intro Y; funext v
      have hv : v.1 ∉ D.U_old := (Finset.mem_filter.mp v.2).2.2
      simp [overrideY, hv, eY, eFresh]
    have hcard : Fintype.card D.R_fresh = Fintype.card {v : D.R_fresh // v.1 ∉ D.U_old} :=
      Fintype.card_congr eFresh
    have hreidx : P_Y0.expect (fun Y => P_st.expect (fun st =>
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
        if (stepsRun D A Bm st r_pad.1 r_pad.2).2.2.1 = w_steps then (1 : ℝ) else 0)) =
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ D.U_old} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem =>
          let Y := overrideY D.U_old Y_bg0 Y_rem
          let r_pad := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
          P_st.expect (fun st =>
            if (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st r_pad.1 r_pad.2).2.2.1 = w_steps
            then (1 : ℝ) else 0)) := by
      unfold FinProb.expect
      refine Finset.sum_bij (fun Y _ => eY Y) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eY.injective h)
        (fun Y_rem _ => ⟨eY.symm Y_rem, Finset.mem_univ _, eY.apply_symm_apply Y_rem⟩) ?_
      intro Y _
      dsimp only
      rw [hover Y]
      have hw_eq : P_Y0.weight Y =
          (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ D.U_old} => FinProb.uniform (Ω := Fin n))).weight (eY Y) := by
        simp only [P_Y0, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, hcard]
      rw [hw_eq]
    rw [hreidx]
    exact detRun_expect_const D (wordProbAlpha alphaTilt w_steps)
      (fun S' U' Y' => P_st.expect (fun st =>
        if (stepsRun D (patchDFA D.A₀ D.R_fresh Y') Bm st S' U').2.2.1 = w_steps
        then (1 : ℝ) else 0))
      (fun S' U' Y_bg' hU' => by
        have hstep := stepsRun_word_prob hadm D Bm S' U' Y_bg' w_steps hU' hw_steps_len
        dsimp only at hstep
        rw [FinProb.prob_eq_expect_indicator] at hstep
        unfold FinProb.expect at hstep ⊢
        rw [Fintype.sum_prod_type] at hstep
        simp_rw [Finset.mul_sum]
        simpa [FinProb.prod, mul_assoc, P_st, Bm, em] using hstep)
      (List.ofFn w_pad) D.S₀ D.U_old Y_bg0 Finset.Subset.rfl
  rw [hinner, ← wordProbAlpha_eq_wordDist_weight w_pad, ← wordProbAlpha_append, ← hw_split,
    wordProbAlpha_eq_wordDist_weight w]

/-- Under `localProb D`, the emitted length-`L` word `localWordFn` has exact law `ℙ_α^{\otimes L}`. -/
theorem localWord_law {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (E : (Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) → Prop) :
    (localProb D).prob (fun z => E (localWordFn D z.1 z.2)) =
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one
        (macroBlockLen n δ₀ (m.1 + 1))).prob E := by
  classical
  set P_w := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one
    (macroBlockLen n δ₀ (m.1 + 1))
  trans (∑ w ∈ Finset.univ.filter E, (localProb D).prob (fun z => localWordFn D z.1 z.2 = w))
  · unfold FinProb.prob
    have hdisj : Finset.univ.filter (fun z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1) =>
          E (localWordFn D z.1 z.2)) =
        (Finset.univ.filter E).biUnion (fun w =>
          Finset.univ.filter (fun z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1) =>
            localWordFn D z.1 z.2 = w)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨localWordFn D z.1 z.2, h, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact hw
    have hpw : (↑(Finset.univ.filter E) : Set _).PairwiseDisjoint (fun w =>
        Finset.univ.filter (fun z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1) =>
          localWordFn D z.1 z.2 = w)) := by
      intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
    trans (∑ ω ∈ Finset.univ.filter (fun z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1) =>
          E (localWordFn D z.1 z.2)), (localProb D).weight ω)
    · apply Finset.sum_congr _ (fun _ _ => rfl); ext z; simp
    · rw [hdisj, Finset.sum_biUnion hpw]
      apply Finset.sum_congr _ (fun w _ => by apply Finset.sum_congr _ (fun _ _ => rfl); ext z; simp)
      ext w; simp
  · simp_rw [localWord_point_prob hadm D]
    rfl

/-! ## Section 2: Clean RN Transfer (Theorem 6.2(2)) -/

private lemma one_le_LambdaRN : (1 : ℝ) ≤ LambdaRN := by
  norm_num [LambdaRN, M_ub]

private lemma LambdaRN_pos : (0 : ℝ) < LambdaRN := lt_of_lt_of_le zero_lt_one one_le_LambdaRN

/-- Independence of uniform product coordinates on a subset `M₀ ⊆ R`: fixing coordinates in `M₀`
to `y_tilde` pulls out factor `n^{-|M₀|}` when `f` ignores coordinates in `M₀`. -/
private lemma pi_uniform_indep_subset {n : ℕ} [NeZero n] {R : Finset (Fin n)}
    (M₀ : Finset (Fin n)) (hM₀ : M₀ ⊆ R) (y_tilde : R → Fin n)
    (f : (R → Fin n) → ℝ)
    (hf : ∀ Y₁ Y₂ : R → Fin n, (∀ v : R, v.1 ∉ M₀ → Y₁ v = Y₂ v) → f Y₁ = f Y₂) :
    (FinProb.pi (fun _ : R => FinProb.uniform (Ω := Fin n))).expect
      (fun Y => if (∀ v : R, v.1 ∈ M₀ → Y v = y_tilde v) then f Y else 0) =
      ((n : ℝ)⁻¹) ^ M₀.card *
        (FinProb.pi (fun _ : R => FinProb.uniform (Ω := Fin n))).expect f := by
  classical
  obtain ⟨e, he1, he2, _, _, hew⟩ :=
    pi_uniform_split_pred (α := R) (n := n) (fun v : R => v.1 ∈ M₀)
  let P_all := FinProb.pi (fun _ : R => FinProb.uniform (Ω := Fin n))
  let P_in := FinProb.pi (fun _ : {v : R // v.1 ∈ M₀} => FinProb.uniform (Ω := Fin n))
  let P_out := FinProb.pi (fun _ : {v : R // v.1 ∉ M₀} => FinProb.uniform (Ω := Fin n))
  let y_in : {v : R // v.1 ∈ M₀} → Fin n := fun v => y_tilde v.1
  have hcard_in : Fintype.card {v : R // v.1 ∈ M₀} = M₀.card := by
    have eM : {v : R // v.1 ∈ M₀} ≃ M₀ :=
      { toFun := fun v => ⟨v.1.1, v.2⟩
        invFun := fun v => ⟨⟨v.1, hM₀ v.2⟩, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eM, Fintype.card_coe]
  have hw_in : P_in.weight y_in = ((n : ℝ)⁻¹) ^ M₀.card := by
    simp only [P_in, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hcard_in]
  have hreidx : ∀ G : (R → Fin n) → ℝ,
      P_all.expect G = P_in.expect (fun g => P_out.expect (fun h => G (e.symm (g, h)))) := by
    intro G
    unfold FinProb.expect
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun Y _ => e Y) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.injective h)
      (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
    intro Y _
    rw [hew Y, e.symm_apply_apply, mul_assoc]
  have hf_indep : ∀ g₁ g₂ h, f (e.symm (g₁, h)) = f (e.symm (g₂, h)) := by
    intro g₁ g₂ h
    apply hf
    intro v hv
    have h1 := he2 (e.symm (g₁, h)) ⟨v, hv⟩
    have h2 := he2 (e.symm (g₂, h)) ⟨v, hv⟩
    rw [e.apply_symm_apply] at h1 h2
    exact h1.symm.trans h2
  rw [hreidx, hreidx f]
  have hlhs : P_in.expect (fun g => P_out.expect (fun h =>
      if (∀ v : R, v.1 ∈ M₀ → e.symm (g, h) v = y_tilde v) then f (e.symm (g, h)) else 0)) =
      P_in.weight y_in * P_out.expect (fun h => f (e.symm (y_in, h))) := by
    unfold FinProb.expect
    dsimp only
    rw [Finset.sum_eq_single y_in]
    · congr 1
      apply Finset.sum_congr rfl; intro h _
      have hall : ∀ v : R, v.1 ∈ M₀ → e.symm (y_in, h) v = y_tilde v := by
        intro v hv
        have := he1 (e.symm (y_in, h)) ⟨v, hv⟩
        rw [e.apply_symm_apply] at this
        exact this.symm
      rw [if_pos hall]
    · intro g _ hg
      have hzero : ∀ h, ¬ (∀ v : R, v.1 ∈ M₀ → e.symm (g, h) v = y_tilde v) := by
        intro h hall; apply hg; funext v
        have h1 := he1 (e.symm (g, h)) v
        rw [e.apply_symm_apply] at h1
        exact h1.trans (hall v.1 v.2)
      have hsum0 : ∑ h : {v : R // v.1 ∉ M₀} → Fin n, P_out.weight h *
          (if (∀ v : R, v.1 ∈ M₀ → e.symm (g, h) v = y_tilde v) then f (e.symm (g, h)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro h _; rw [if_neg (hzero h), mul_zero]
      rw [hsum0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ y_in) h
  have hrhs : P_in.expect (fun g => P_out.expect (fun h => f (e.symm (g, h)))) =
      P_out.expect (fun h => f (e.symm (y_in, h))) := by
    have hconst : ∀ g, P_out.expect (fun h => f (e.symm (g, h))) =
        P_out.expect (fun h => f (e.symm (y_in, h))) := by
      intro g; unfold FinProb.expect; dsimp only
      apply Finset.sum_congr rfl; intro h _
      rw [hf_indep g y_in h]
    simp_rw [hconst]
    exact P_in.expect_const _
  rw [hlhs, hrhs, hw_in]

/-- RN-mass propagation across a deterministic word `w`: requiring `Y = y_tilde` on all newly
revealed states `r.2 \ U` preserves the `C * n^{-|R_fresh \ U|}` upper bound. -/
private lemma detRun_expect_rn_le {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (y_tilde : D.R_fresh → Fin n) (C : ℝ)
    (h : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ)
    (hbase : ∀ (S' U' : Finset (Fin n)) (Y_bg' : D.R_fresh → Fin n),
      D.U_old ⊆ U' →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h S' U' (overrideY U' Y_bg' Y_rem)) ≤
        C * ((n : ℝ)⁻¹) ^ (D.R_fresh \ U').card) :
    ∀ (w : List Bool) (S U : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n),
      D.U_old ⊆ U →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U w
          if (∀ v : D.R_fresh, v.1 ∉ U → v.1 ∈ r.2 → Y v = y_tilde v) then h r.1 r.2 Y else 0) ≤
        C * ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card := by
  intro w
  induction w with
  | nil =>
      intro S U Y_bg hU
      have hvac : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
          (if (∀ v : D.R_fresh, v.1 ∉ U → v.1 ∈ (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ S U []).2 →
            overrideY U Y_bg Y_rem v = y_tilde v)
           then h (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ S U []).1
                  (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ S U []).2
                  (overrideY U Y_bg Y_rem)
           else 0) = h S U (overrideY U Y_bg Y_rem) := by
        intro Y_rem
        split_ifs with hcond
        · rfl
        · exfalso; exact hcond (fun v hnotU hU' => absurd hU' hnotU)
      simp_rw [hvac]
      exact hbase S U Y_bg hU
  | cons c ws ih =>
      intro S U Y_bg hU
      cases c
      · have hstep : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ S U (false :: ws) =
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀
              (S.image (D.A₀ false)) U ws := fun _ => rfl
        simp_rw [hstep]
        exact ih (S.image (D.A₀ false)) U Y_bg hU
      · classical
        set U' : Finset (Fin n) := U ∪ S.filter (fun v => D.χ₀ v = false)
        have hU_sub : U ⊆ U' := Finset.subset_union_left
        have hU'_old : D.U_old ⊆ U' := Finset.Subset.trans hU hU_sub
        obtain ⟨e, he0, _, he1, he2, hew⟩ :=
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
        let yd0 : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U'} → Fin n := fun v => y_tilde v.1.1
        have hcard_split : (D.R_fresh \ U).card =
            Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U'} + (D.R_fresh \ U').card := by
          have h1 := Fintype.card_subtype_compl (fun v : {v : D.R_fresh // v.1 ∉ U} => v.1.1 ∈ U')
          have h2 := Fintype.card_subtype_le (fun v : {v : D.R_fresh // v.1 ∉ U} => v.1.1 ∈ U')
          have h3 : Fintype.card {v : D.R_fresh // v.1 ∉ U} = (D.R_fresh \ U).card :=
            card_subtype_not_mem_eq D.R_fresh U
          have h4 : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U'} = (D.R_fresh \ U').card := by
            rw [Fintype.card_congr eRest, card_subtype_not_mem_eq]
          omega
        have hreidx : ∀ F : ({v : D.R_fresh // v.1 ∉ U} → Fin n) → ℝ,
            P_all.expect F = P_d.expect (fun yd => P_r.expect (fun yr => F (e.symm (yd, yr)))) := by
          intro F
          unfold FinProb.expect
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => e f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => e.injective h)
            (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
          intro f _
          rw [hew f, e.symm_apply_apply, mul_assoc]
        rw [hreidx]
        -- Only `yd = yd0` can satisfy `∀ v, v.1 ∉ U → v.1 ∈ r.2 → Y v = y_tilde v` (since `U' ⊆ r.2`)
        have hsum_single : P_d.expect (fun yd => P_r.expect (fun yr =>
            let Y := overrideY U Y_bg (e.symm (yd, yr))
            let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U (true :: ws)
            if (∀ v : D.R_fresh, v.1 ∉ U → v.1 ∈ r.2 → Y v = y_tilde v) then h r.1 r.2 Y else 0)) =
            P_d.weight yd0 * P_r.expect (fun yr =>
              let Y := overrideY U Y_bg (e.symm (yd0, yr))
              let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U (true :: ws)
              if (∀ v : D.R_fresh, v.1 ∉ U → v.1 ∈ r.2 → Y v = y_tilde v) then h r.1 r.2 Y else 0) := by
          unfold FinProb.expect
          dsimp only
          rw [Finset.sum_eq_single yd0]
          · intro yd _ hyd
            have hzero : ∀ yr, ¬ (∀ v : D.R_fresh, v.1 ∉ U →
                v.1 ∈ (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd, yr)))) D.χ₀ S U (true :: ws)).2 →
                overrideY U Y_bg (e.symm (yd, yr)) v = y_tilde v) := by
              intro yr hall
              apply hyd; funext x
              have hU'_sub_r2 : U' ⊆ (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd, yr))))
                  D.χ₀ S U (true :: ws)).2 := by
                simp only [detRun, ↓reduceIte]
                exact detRun_U_subset _ _ _ U' ws
              have hv := hall x.1.1 x.1.2 (hU'_sub_r2 x.2)
              rw [overrideY_eq_on_not_mem U Y_bg _ x.1.1 x.1.2, he1 yd yr x.1 x.2] at hv
              exact hv
            have hinner0 : ∑ yr : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U'} → Fin n,
                P_r.weight yr * (if (∀ v : D.R_fresh, v.1 ∉ U →
                  v.1 ∈ (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd, yr)))) D.χ₀ S U (true :: ws)).2 →
                  overrideY U Y_bg (e.symm (yd, yr)) v = y_tilde v) then
                  h (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd, yr)))) D.χ₀ S U (true :: ws)).1
                    (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd, yr)))) D.χ₀ S U (true :: ws)).2
                    (overrideY U Y_bg (e.symm (yd, yr)))
                else 0) = 0 := by
              apply Finset.sum_eq_zero; intro yr _; rw [if_neg (hzero yr), mul_zero]
            rw [hinner0, mul_zero]
          · intro h0; exact absurd (Finset.mem_univ yd0) h0
        rw [hsum_single]
        let Y_bg' : D.R_fresh → Fin n := fun v =>
          if hv : v.1 ∉ U then
            if hv' : v.1 ∈ U' then yd0 ⟨⟨v, hv⟩, hv'⟩ else Y_bg v
          else Y_bg v
        have hY_eq : ∀ yr, overrideY U Y_bg (e.symm (yd0, yr)) = overrideY U' Y_bg' (eFun yr) := by
          intro yr; funext v
          by_cases hv : v.1 ∉ U
          · by_cases hv' : v.1 ∈ U'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg']
              exact he1 yd0 yr ⟨v, hv⟩ hv'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
                Equiv.coe_fn_mk, Equiv.refl_apply, eRest]
              exact he2 yd0 yr ⟨v, hv⟩ hv'
          · have hv' : v.1 ∈ U' := hU_sub (not_not.mp hv)
            simp [overrideY, hv, hv', Y_bg']
        have hS'_eq : ∀ yr, S.image (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd0, yr))) true) =
            S.image (patchDFA D.A₀ D.R_fresh Y_bg' true) := by
          intro yr
          apply Finset.image_congr; intro x hx
          rw [hY_eq yr]
          simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hxR
          · have hxU' : x ∈ U' :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
            simp [overrideY, hxU']
          · rfl
        have hdet_eq : ∀ yr,
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd0, yr)))) D.χ₀ S U (true :: ws) =
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' (eFun yr))) D.χ₀
              (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws := by
          intro yr
          simp only [detRun, ↓reduceIte]
          rw [hS'_eq yr, hY_eq yr]
        have hcond_iff : ∀ yr,
            (∀ v : D.R_fresh, v.1 ∉ U →
              v.1 ∈ (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd0, yr)))) D.χ₀ S U (true :: ws)).2 →
              overrideY U Y_bg (e.symm (yd0, yr)) v = y_tilde v) ↔
            (∀ v : D.R_fresh, v.1 ∉ U' →
              v.1 ∈ (detRun (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' (eFun yr))) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws).2 →
              overrideY U' Y_bg' (eFun yr) v = y_tilde v) := by
          intro yr
          rw [hdet_eq yr, hY_eq yr]
          constructor
          · intro hall v hv' hr2
            exact hall v (fun hv => hv' (hU_sub hv)) hr2
          · intro hall v hv hr2
            by_cases hv' : v.1 ∈ U'
            · simp [overrideY, hv, hv', Y_bg', yd0]
            · exact hall v hv' hr2
        have hrew : ∀ yr,
            (let Y := overrideY U Y_bg (e.symm (yd0, yr))
             let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U (true :: ws)
             if (∀ v : D.R_fresh, v.1 ∉ U → v.1 ∈ r.2 → Y v = y_tilde v) then h r.1 r.2 Y else 0) =
            (let Y := overrideY U' Y_bg' (eFun yr)
             let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
               (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws
             if (∀ v : D.R_fresh, v.1 ∉ U' → v.1 ∈ r.2 → Y v = y_tilde v) then h r.1 r.2 Y else 0) := by
          intro yr; dsimp only
          by_cases hc : ∀ v : D.R_fresh, v.1 ∉ U →
              v.1 ∈ (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd0, yr)))) D.χ₀ S U (true :: ws)).2 →
              overrideY U Y_bg (e.symm (yd0, yr)) v = y_tilde v
          · rw [if_pos hc, if_pos ((hcond_iff yr).mp hc), hdet_eq yr, hY_eq yr]
          · rw [if_neg hc, if_neg (mt (hcond_iff yr).mpr hc)]
        simp_rw [hrew]
        have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U'} =
            Fintype.card {v : D.R_fresh // v.1 ∉ U'} := Fintype.card_congr eRest
        have hPr_eq : ∀ F : ({v : D.R_fresh // v.1 ∉ U'} → Fin n) → ℝ,
            P_r.expect (fun yr => F (eFun yr)) = P_u'.expect F := by
          intro F; unfold FinProb.expect
          refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eFun.injective h)
            (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
          intro yr _
          have hw_eq : P_r.weight yr = P_u'.weight (eFun yr) := by
            simp only [P_r, P_u', FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, hcard_eq]
          rw [hw_eq]
        rw [hPr_eq (fun y' =>
          let Y := overrideY U' Y_bg' y'
          let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
            (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws
          if (∀ v : D.R_fresh, v.1 ∉ U' → v.1 ∈ r.2 → Y v = y_tilde v) then h r.1 r.2 Y else 0)]
        have hih := ih (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' Y_bg' hU'_old
        have hwd_nn : 0 ≤ P_d.weight yd0 := P_d.nonneg yd0
        have hwd_eq : P_d.weight yd0 = ((n : ℝ)⁻¹) ^ Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U'} := by
          simp only [P_d, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc P_d.weight yd0 * P_u'.expect _
            ≤ P_d.weight yd0 * (C * ((n : ℝ)⁻¹) ^ (D.R_fresh \ U').card) :=
              mul_le_mul_of_nonneg_left hih hwd_nn
          _ = C * (((n : ℝ)⁻¹) ^ Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U'} *
                ((n : ℝ)⁻¹) ^ (D.R_fresh \ U').card) := by rw [hwd_eq]; ring
          _ = C * ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card := by rw [← pow_add, ← hcard_split]

private lemma card_fin_lt_pairs (r : ℕ) :
    (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).card = r.choose 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hsplit : Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) => p.1 < p.2) =
          (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
          (Finset.univ : Finset (Fin r)).image (fun i => (i.castSucc, Fin.last r)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · intro hab
          by_cases hb : b = Fin.last r
          · right
            refine ⟨⟨a.1, by rw [hb] at hab; exact hab⟩, Fin.ext rfl, hb.symm⟩
          · left
            have hb_lt : b.1 < r := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (fun h => hb (Fin.ext h))
            have ha_lt : a.1 < r := lt_trans hab hb_lt
            exact ⟨(⟨a.1, ha_lt⟩, ⟨b.1, hb_lt⟩), hab, Fin.ext rfl, Fin.ext rfl⟩
        · rintro (⟨p, hp, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
          · exact hp
          · exact i.isLt
      have hdisj : Disjoint
          ((Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).image (fun p => (p.1.castSucc, p.2.castSucc)))
          ((Finset.univ : Finset (Fin r)).image (fun i => (i.castSucc, Fin.last r))) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i, _, h⟩
        have hb : p.2.castSucc = Fin.last r := (Prod.mk.inj h).2.symm
        exact absurd (congrArg Fin.val hb) (ne_of_lt p.2.isLt)
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hinj1 : Function.Injective (fun p : Fin r × Fin r => (p.1.castSucc, p.2.castSucc)) := by
        intro p₁ p₂ h
        exact Prod.ext (Fin.castSucc_injective r (Prod.mk.inj h).1) (Fin.castSucc_injective r (Prod.mk.inj h).2)
      have hinj2 : Function.Injective (fun i : Fin r => (i.castSucc, Fin.last r)) := by
        intro i₁ i₂ h
        exact Fin.castSucc_injective r (Prod.mk.inj h).1
      rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2, ih,
        Finset.card_univ, Fintype.card_fin, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Single good-`b`-step RN mass bound combining Miss (`qMiss`) and Hit (`minLexCell`) via
`Phase2Algorithm.theorem6_2_step_rn_bound`. -/
private lemma good_step_rn_sum {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    {U U1 : Finset (Fin n)} (F' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n)
    (hF'_inj : Function.Injective F')
    (hF'_mem : ∀ i, F' i ∈ D.R_fresh ∧ F' i ∉ U ∧ F' i ∈ U1)
    (u0 : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) (y_tilde : D.R_fresh → Fin n) :
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let rm := rEpoch n δ₀ em
    let αIdx := {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1}
    let P_d := FinProb.pi (fun _ : αIdx => FinProb.uniform (Ω := Fin n))
    let P_us := (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
      (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
    let idxF' : Fin rm → αIdx :=
      fun i => ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
    let HitPred : (Fin rm → Fin n) → Prop := fun Y' =>
      mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
      ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
        ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
         (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u))
    P_us.expect (fun us => P_d.expect (fun yd =>
      let Y' : Fin rm → Fin n := fun i => yd (idxF' i)
      let u_chosen : Fin dm → Bool :=
        if hhit : HitPred Y' then Classical.choose hhit.2
        else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2
      let M_win0 : Finset (Fin n) :=
        if hhit : HitPred Y' then
          let hpair := Classical.choose_spec hhit.2
          {F' (Classical.choose hpair), F' (Classical.choose (Classical.choose_spec hpair))}
        else ∅
      if u_chosen = u0 ∧ (∀ x : αIdx, x.1.1.1 ∉ M_win0 → yd x = y_tilde x.1.1) then
        ((n : ℝ)⁻¹) ^ M_win0.card
      else 0)) ≤
      LambdaRN * wordProbAlpha alphaTilt (List.ofFn u0) * ((n : ℝ)⁻¹) ^ Fintype.card αIdx := by
  classical
  have _ := hadm
  dsimp only
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let αIdx := {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1}
  let P_d := FinProb.pi (fun _ : αIdx => FinProb.uniform (Ω := Fin n))
  let P_us := (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
    (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
  let idxF' : Fin rm → αIdx :=
    fun i => ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
  have hidxF'_inj : Function.Injective idxF' := fun i j hij =>
    hF'_inj (congrArg (fun x => x.1.1.1) hij)
  let HitPred : (Fin rm → Fin n) → Prop := fun Y' =>
    mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
    ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u))
  have hdm1 : 1 ≤ dm := dEpoch_pos hadm m.isLt
  have hdm2 : dm ≤ D_max n δ₀ := dEpoch_le_D_max hadm m.isLt
  have hrm100k : 100000 ≤ rm := rEpoch_ge_100000 hadm m.isLt
  have hrm4 : 4000 ≤ rm := le_trans (by norm_num) hrm100k
  have hbeta := dEpoch_beta_bounds hadm m.isLt
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hw_const : ∀ yd : αIdx → Fin n, P_d.weight yd = ((n : ℝ)⁻¹) ^ Fintype.card αIdx := fun yd => by
    simp only [P_d, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Swap `P_us` and `P_d`
  have hswap : ∀ G : ((Fin dm → Bool) × Fin (missSamplerDenom n dm rm)) → (αIdx → Fin n) → ℝ,
      P_us.expect (fun us => P_d.expect (fun yd => G us yd)) =
      P_d.expect (fun yd => P_us.expect (fun us => G us yd)) := by
    intro G; unfold FinProb.expect; dsimp only
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro yd _
    apply Finset.sum_congr rfl; intro us _; ring
  rw [hswap]
  -- Split `P_d` expectation into Miss (`¬ HitPred`) and Hit (`HitPred`)
  let yd0 : αIdx → Fin n := fun x => y_tilde x.1.1
  let MissTerm : (αIdx → Fin n) → ℝ := fun yd =>
    if ¬ HitPred (fun i => yd (idxF' i)) ∧ yd = yd0 then qMiss D.A₀ D.χ₀ rm u0 else 0
  let HitSet : Finset (αIdx → Fin n) :=
    ((Finset.univ.filter (fun p : Fin rm × Fin rm => p.1 < p.2)) ×ˢ
      (minLexCell D.A₀ D.χ₀ u0 ∪ (minLexCell D.A₀ D.χ₀ u0).image Prod.swap)).image
      (fun pq => fun x : αIdx =>
        if x = idxF' pq.1.1 then pq.2.1 else if x = idxF' pq.1.2 then pq.2.2 else y_tilde x.1.1)
  let HitTerm : (αIdx → Fin n) → ℝ := fun yd =>
    if yd ∈ HitSet then ((n : ℝ)⁻¹) ^ 2 else 0
  have hpt : ∀ yd : αIdx → Fin n,
      P_us.expect (fun us =>
        let Y' : Fin rm → Fin n := fun i => yd (idxF' i)
        let u_chosen : Fin dm → Bool :=
          if hhit : HitPred Y' then Classical.choose hhit.2
          else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2
        let M_win0 : Finset (Fin n) :=
          if hhit : HitPred Y' then
            let hpair := Classical.choose_spec hhit.2
            {F' (Classical.choose hpair), F' (Classical.choose (Classical.choose_spec hpair))}
          else ∅
        if u_chosen = u0 ∧ (∀ x : αIdx, x.1.1.1 ∉ M_win0 → yd x = y_tilde x.1.1) then
          ((n : ℝ)⁻¹) ^ M_win0.card
        else 0) ≤ MissTerm yd + HitTerm yd := by
    intro yd
    dsimp only
    by_cases hhit : HitPred (fun i => yd (idxF' i))
    · -- Hit branch: `MissTerm yd = 0`; check whether `u_chosen = u0` and `yd = yd0` off `M_win0`
      simp only [hhit, ↓reduceDIte]
      set hpair := Classical.choose_spec hhit.2
      set i0 := Classical.choose hpair
      set hj_ex := Classical.choose_spec hpair
      set j0 := Classical.choose hj_ex
      have hij_spec := Classical.choose_spec hj_ex
      have hij : i0 < j0 := hij_spec.1
      have hne_F : F' i0 ≠ F' j0 := fun h => ne_of_lt hij (hF'_inj h)
      have hcard2 : ({F' i0, F' j0} : Finset (Fin n)).card = 2 := Finset.card_pair hne_F
      rw [P_us.expect_const]
      have hmiss0 : MissTerm yd = 0 := by simp [MissTerm, hhit]
      rw [hmiss0, zero_add]
      by_cases hcond : Classical.choose hhit.2 = u0 ∧
          (∀ x : αIdx, x.1.1.1 ∉ ({F' i0, F' j0} : Finset (Fin n)) → yd x = y_tilde x.1.1)
      · rw [if_pos hcond, hcard2]
        have hmem_Hit : yd ∈ HitSet := by
          apply Finset.mem_image.mpr
          refine ⟨((i0, j0), (yd (idxF' i0), yd (idxF' j0))), ?_, ?_⟩
          · rw [Finset.mem_product]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
            rw [Finset.mem_union]
            have hcell : (yd (idxF' i0) < yd (idxF' j0) ∧ (yd (idxF' i0), yd (idxF' j0)) ∈ minLexCell D.A₀ D.χ₀ u0) ∨
                (yd (idxF' j0) < yd (idxF' i0) ∧ (yd (idxF' j0), yd (idxF' i0)) ∈ minLexCell D.A₀ D.χ₀ u0) := by
              rw [← hcond.1]
              exact hij_spec.2
            rcases hcell with ⟨_, hm⟩ | ⟨_, hm⟩
            · exact Or.inl hm
            · exact Or.inr (Finset.mem_image.mpr ⟨(yd (idxF' j0), yd (idxF' i0)), hm, rfl⟩)
          · funext x
            by_cases hx1 : x = idxF' i0
            · simp [hx1]
            · by_cases hx2 : x = idxF' j0
              · have hne_idx : idxF' j0 ≠ idxF' i0 := fun h => ne_of_lt hij (hidxF'_inj h).symm
                simp [hx2, hne_idx]
              · simp only [hx1, hx2, ↓reduceIte]
                have hnotM : x.1.1.1 ∉ ({F' i0, F' j0} : Finset (Fin n)) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h => hx1 (Subtype.ext (Subtype.ext (Subtype.ext h))),
                         fun h => hx2 (Subtype.ext (Subtype.ext (Subtype.ext h)))⟩
                exact (hcond.2 x hnotM).symm
        simp [HitTerm, hmem_Hit]
      · rw [if_neg hcond]
        dsimp only [HitTerm]; split_ifs <;> positivity
    · -- Miss branch: `M_win0 = ∅`
      simp only [hhit, ↓reduceDIte, Finset.notMem_empty, not_false_eq_true, forall_const,
        Finset.card_empty, pow_zero]
      have hhit_nn : 0 ≤ HitTerm yd := by dsimp only [HitTerm]; split_ifs <;> positivity
      by_cases hyd : yd = yd0
      · have hmiss_eq : MissTerm yd = qMiss D.A₀ D.χ₀ rm u0 := by
          dsimp only [MissTerm]; rw [if_pos ⟨hhit, hyd⟩]
        have hall : ∀ x : αIdx, yd x = y_tilde x.1.1 := fun x => congrFun hyd x
        have hexp : P_us.expect (fun us =>
            if sampleMiss (blueObs D.A₀ D.χ₀) rm us.2 = u0 ∧ (∀ x : αIdx, yd x = y_tilde x.1.1)
            then (1 : ℝ) else 0) = qMiss D.A₀ D.χ₀ rm u0 := by
          have hq := qMiss_prob_sampleMiss D.hblue hdm1 hdm2 hrm4 hbeta u0
          rw [FinProb.prob_eq_expect_indicator] at hq
          have hprod := FinProb.expect_prod_eq_mul
            (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm)
            (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
            (fun _ => (1 : ℝ))
            (fun s => if sampleMiss (blueObs D.A₀ D.χ₀) rm s = u0 then (1 : ℝ) else 0)
          simp only [one_mul, FinProb.expect_const] at hprod
          trans (P_us.expect (fun us =>
              if sampleMiss (blueObs D.A₀ D.χ₀) rm us.2 = u0 then (1 : ℝ) else 0))
          · unfold FinProb.expect; apply Finset.sum_congr rfl; intro us _
            simp [hall]
          · rw [hprod, ← hq]
            congr 1; funext s; split_ifs <;> rfl
        rw [hexp, hmiss_eq]; linarith
      · have hnot : ¬ (∀ x : αIdx, yd x = y_tilde x.1.1) := fun hall => hyd (funext hall)
        have hzero : P_us.expect (fun us =>
            if sampleMiss (blueObs D.A₀ D.χ₀) rm us.2 = u0 ∧ (∀ x : αIdx, yd x = y_tilde x.1.1)
            then (1 : ℝ) else 0) = 0 := by
          simp [hnot, FinProb.expect]
        have hmiss0 : MissTerm yd = 0 := by simp [MissTerm, hyd]
        rw [hzero, hmiss0, zero_add]; exact hhit_nn
  -- Bound `P_d.expect MissTerm` and `P_d.expect HitTerm`
  have hmiss_bd : P_d.expect MissTerm ≤ qMiss D.A₀ D.χ₀ rm u0 * ((n : ℝ)⁻¹) ^ Fintype.card αIdx := by
    have hq_nn : 0 ≤ qMiss D.A₀ D.χ₀ rm u0 := by
      rw [← qMiss_prob_sampleMiss D.hblue hdm1 hdm2 hrm4 hbeta u0]
      exact FinProb.prob_nonneg _ _
    unfold FinProb.expect
    rw [Finset.sum_eq_single yd0]
    · rw [hw_const yd0]; dsimp only [MissTerm]
      split_ifs
      · rw [mul_comm]
      · rw [mul_zero]; exact mul_nonneg hq_nn (by positivity)
    · intro yd _ hyd; simp [MissTerm, hyd]
    · intro h0; exact absurd (Finset.mem_univ yd0) h0
  have hhit_bd : P_d.expect HitTerm ≤
      (((rm.choose 2 : ℝ) * (2 * ((minLexCell D.A₀ D.χ₀ u0).card : ℝ))) / ((n : ℝ) ^ 2)) *
        ((n : ℝ)⁻¹) ^ Fintype.card αIdx := by
    have hcard_Hit : (HitSet.card : ℝ) ≤ (rm.choose 2 : ℝ) * (2 * ((minLexCell D.A₀ D.χ₀ u0).card : ℝ)) := by
      have h1 : HitSet.card ≤ ((Finset.univ.filter (fun p : Fin rm × Fin rm => p.1 < p.2)) ×ˢ
          (minLexCell D.A₀ D.χ₀ u0 ∪ (minLexCell D.A₀ D.χ₀ u0).image Prod.swap)).card :=
        Finset.card_image_le
      have h2 : ((Finset.univ.filter (fun p : Fin rm × Fin rm => p.1 < p.2)) ×ˢ
          (minLexCell D.A₀ D.χ₀ u0 ∪ (minLexCell D.A₀ D.χ₀ u0).image Prod.swap)).card ≤
          rm.choose 2 * (2 * (minLexCell D.A₀ D.χ₀ u0).card) := by
        rw [Finset.card_product, card_fin_lt_pairs]
        apply Nat.mul_le_mul_left
        calc (minLexCell D.A₀ D.χ₀ u0 ∪ (minLexCell D.A₀ D.χ₀ u0).image Prod.swap).card
            ≤ (minLexCell D.A₀ D.χ₀ u0).card + ((minLexCell D.A₀ D.χ₀ u0).image Prod.swap).card :=
              Finset.card_union_le _ _
          _ ≤ (minLexCell D.A₀ D.χ₀ u0).card + (minLexCell D.A₀ D.χ₀ u0).card :=
              Nat.add_le_add_left Finset.card_image_le _
          _ = 2 * (minLexCell D.A₀ D.χ₀ u0).card := by ring
      exact_mod_cast le_trans h1 h2
    have hsum_eq : P_d.expect HitTerm =
        (HitSet.card : ℝ) * ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ)⁻¹) ^ Fintype.card αIdx := by
      unfold FinProb.expect; dsimp only [HitTerm]
      simp_rw [hw_const, mul_ite, mul_zero, ← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (αIdx → Fin n)).filter (fun yd => yd ∈ HitSet) = HitSet := by
        ext yd; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_eq, div_eq_mul_inv, inv_pow]
    have hmul := mul_le_mul_of_nonneg_right hcard_Hit
      (by positivity : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ)⁻¹) ^ Fintype.card αIdx)
    simpa [mul_assoc] using hmul
  have hrn := theorem6_2_step_rn_bound D.hblue hdm1 hdm2 hrm100k hbeta u0
  dsimp only at hrn
  have hexp_le : P_d.expect (fun yd => P_us.expect (fun us =>
      let Y' : Fin rm → Fin n := fun i => yd (idxF' i)
      let u_chosen : Fin dm → Bool :=
        if hhit : HitPred Y' then Classical.choose hhit.2
        else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2
      let M_win0 : Finset (Fin n) :=
        if hhit : HitPred Y' then
          let hpair := Classical.choose_spec hhit.2
          {F' (Classical.choose hpair), F' (Classical.choose (Classical.choose_spec hpair))}
        else ∅
      if u_chosen = u0 ∧ (∀ x : αIdx, x.1.1.1 ∉ M_win0 → yd x = y_tilde x.1.1) then
        ((n : ℝ)⁻¹) ^ M_win0.card
      else 0)) ≤ P_d.expect MissTerm + P_d.expect HitTerm := by
    rw [← FinProb.expect_add]
    exact FinProb.expect_mono P_d hpt
  calc _ ≤ P_d.expect MissTerm + P_d.expect HitTerm := hexp_le
    _ ≤ (qMiss D.A₀ D.χ₀ rm u0 +
          ((rm.choose 2 : ℝ) * (2 * ((minLexCell D.A₀ D.χ₀ u0).card : ℝ))) / ((n : ℝ) ^ 2)) *
          ((n : ℝ)⁻¹) ^ Fintype.card αIdx := by linarith
    _ ≤ LambdaRN * wordProbAlpha alphaTilt (List.ofFn u0) * ((n : ℝ)⁻¹) ^ Fintype.card αIdx := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hrn

set_option maxHeartbeats 400000 in
/-- Inductive RN-mass bound for `stepsRun`: for any fixed word `w` of length `rem * (1 + d_m)`
and target assignment `y_tilde : D.R_fresh → Fin n`, the joint mass that `stepsRun` emits `w`
and the resampled assignment agrees with `y_tilde` off `U` is at most
`LambdaRN^{stepHeadBCount dm rem w} * ℙ_α(w) * n^{-|R_fresh \ U|}`. -/
private lemma stepsRun_rn_mass {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (y_tilde : D.R_fresh → Fin n) :
    ∀ (rem : ℕ) (S U : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n) (w : List Bool),
      D.U_old ⊆ U →
      w.length = rem * (1 + dEpoch n δ₀ (m.1 + 1)) →
      let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
      let P_st := FinProb.pi (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
      let P_res := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
      P_Y.expect (fun Y_rem => P_st.expect (fun st => P_res.expect (fun Y_res =>
        let Y := overrideY U Y_bg Y_rem
        let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) rem st S U
        if r.2.2.1 = w ∧
           (∀ v : D.R_fresh, v.1 ∉ U →
             (if v.1 ∈ r.2.2.2 then Y_res v else Y v) = y_tilde v)
        then (1 : ℝ) else 0))) ≤
        LambdaRN ^ (stepHeadBCount (dEpoch n δ₀ (m.1 + 1)) rem w) *
          wordProbAlpha alphaTilt w * ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card := by
  classical
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let P_res := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
  intro rem
  induction rem with
  | zero =>
      intro S U Y_bg w _ hw
      dsimp only
      have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
      subst hwnil
      let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
      let P_st := FinProb.pi (fun _ : Fin 0 => stepAuxProb n δ₀ em)
      let y_rem0 : {v : D.R_fresh // v.1 ∉ U} → Fin n := fun v => y_tilde v.1
      have hinner : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
          P_st.expect (fun st => P_res.expect (fun Y_res =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) 0 st S U
            if r.2.2.1 = [] ∧
               (∀ v : D.R_fresh, v.1 ∉ U →
                 (if v.1 ∈ r.2.2.2 then Y_res v else Y v) = y_tilde v)
            then (1 : ℝ) else 0)) =
          if Y_rem = y_rem0 then (1 : ℝ) else 0 := by
        intro Y_rem
        have hiff : (∀ v : D.R_fresh, v.1 ∉ U → overrideY U Y_bg Y_rem v = y_tilde v) ↔ Y_rem = y_rem0 := by
          constructor
          · intro hall; funext x
            have := hall x.1 x.2
            rwa [overrideY_eq_on_not_mem U Y_bg Y_rem x.1 x.2] at this
          · intro heq v hv
            rw [heq, overrideY_eq_on_not_mem U Y_bg y_rem0 v hv]
        by_cases h : Y_rem = y_rem0
        · have hall := hiff.mpr h
          have h1 : ∀ (st : Fin 0 → StepAux n δ₀ em) (Y_res : D.R_fresh → Fin n),
              (if (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) 0 st S U).2.2.1 = [] ∧
                  (∀ v : D.R_fresh, v.1 ∉ U →
                    (if v.1 ∈ (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) 0 st S U).2.2.2
                     then Y_res v else overrideY U Y_bg Y_rem v) = y_tilde v)
               then (1 : ℝ) else 0) = 1 := by
            intro st Y_res
            rw [if_pos ⟨rfl, fun v hv => by simpa [stepsRun] using hall v hv⟩]
          simp_rw [h1, P_res.expect_const, P_st.expect_const]
          simp [h]
        · have hnhall : ¬ (∀ v : D.R_fresh, v.1 ∉ U → overrideY U Y_bg Y_rem v = y_tilde v) :=
            mt hiff.mp h
          have h0 : ∀ (st : Fin 0 → StepAux n δ₀ em) (Y_res : D.R_fresh → Fin n),
              (if (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) 0 st S U).2.2.1 = [] ∧
                  (∀ v : D.R_fresh, v.1 ∉ U →
                    (if v.1 ∈ (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) 0 st S U).2.2.2
                     then Y_res v else overrideY U Y_bg Y_rem v) = y_tilde v)
               then (1 : ℝ) else 0) = 0 := by
            intro st Y_res
            rw [if_neg (fun h' => hnhall (fun v hv => by simpa [stepsRun] using h'.2 v hv))]
          simp_rw [h0, P_res.expect_const, P_st.expect_const]
          simp [h]
      have hlhs : P_Y.expect (fun Y_rem => P_st.expect (fun st => P_res.expect (fun Y_res =>
          let Y := overrideY U Y_bg Y_rem
          let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) 0 st S U
          if r.2.2.1 = [] ∧
             (∀ v : D.R_fresh, v.1 ∉ U →
               (if v.1 ∈ r.2.2.2 then Y_res v else Y v) = y_tilde v)
          then (1 : ℝ) else 0))) = ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card := by
        simp_rw [hinner]
        unfold FinProb.expect
        rw [Finset.sum_eq_single y_rem0]
        · simp only [↓reduceIte, mul_one, P_Y, FinProb.pi, FinProb.uniform, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, card_subtype_not_mem_eq]
        · intro b _ hb; simp [hb]
        · intro h0; exact absurd (Finset.mem_univ y_rem0) h0
      rw [hlhs]
      simp [stepHeadBCount, wordProbAlpha]
  | succ rem ih =>
      intro S U Y_bg w hUold hw
      dsimp only
      have hw' : w.length = (rem + 1) * (1 + dm) := hw
      have hw_pos : 1 + dm ≤ w.length := by rw [hw', add_mul, one_mul]; omega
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
            rw [List.cons_append]; congr 1
            have hdrop : (c :: ws).drop (1 + dm) = ws.drop dm := by
              rw [add_comm, List.drop_succ_cons]
            rw [hdrop]; exact (List.take_append_drop dm ws).symm
      have hw_rest_len : w_rest.length = rem * (1 + dm) := by
        simp only [w_rest, List.length_drop, hw', add_mul, one_mul]; omega
      have hprob_split : wordProbAlpha alphaTilt w =
          (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
          wordProbAlpha alphaTilt (List.ofFn u0) * wordProbAlpha alphaTilt w_rest := by
        conv_lhs => rw [hw_split]
        rw [wordProbAlpha_append, wordProbAlpha_cons]
      have hcount_split : stepHeadBCount dm (rem + 1) w =
          (if c0 = true then 1 else 0) + stepHeadBCount dm rem w_rest := rfl
      let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
      let P_sa := stepAuxProb n δ₀ em
      let P_sr := FinProb.pi (fun _ : Fin rem => stepAuxProb n δ₀ em)
      let P_us := (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
        (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
      let eSt : (Fin (rem + 1) → StepAux n δ₀ em) ≃ StepAux n δ₀ em × (Fin rem → StepAux n δ₀ em) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p i => Fin.cases p.1 p.2 i
          left_inv := fun f => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
      have heSt_w : ∀ f, (FinProb.pi (fun _ : Fin (rem + 1) => P_sa)).weight f =
          P_sa.weight (eSt f).1 * P_sr.weight (eSt f).2 := fun f => Fin.prod_univ_succ _
      -- Peel `sa0` to outer expectation
      have hrewrite :
          P_Y.expect (fun Y_rem => (FinProb.pi (fun _ : Fin (rem + 1) => P_sa)).expect (fun st => P_res.expect (fun Y_res =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) (rem + 1) st S U
            if r.2.2.1 = w ∧
               (∀ v : D.R_fresh, v.1 ∉ U → (if v.1 ∈ r.2.2.2 then Y_res v else Y v) = y_tilde v)
            then (1 : ℝ) else 0))) =
          (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
            P_us.expect (fun us => P_Y.expect (fun Y_rem => P_sr.expect (fun sr => P_res.expect (fun Y_res =>
              let Y := overrideY U Y_bg Y_rem
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                 (∀ v : D.R_fresh, v.1 ∉ U →
                   (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
              then (1 : ℝ) else 0)))) := by
        have hstep_reidx : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
            (FinProb.pi (fun _ : Fin (rem + 1) => P_sa)).expect (fun st => P_res.expect (fun Y_res =>
              let Y := overrideY U Y_bg Y_rem
              let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) (rem + 1) st S U
              if r.2.2.1 = w ∧
                 (∀ v : D.R_fresh, v.1 ∉ U → (if v.1 ∈ r.2.2.2 then Y_res v else Y v) = y_tilde v)
              then (1 : ℝ) else 0)) =
            P_sa.expect (fun sa0 => P_sr.expect (fun sr => P_res.expect (fun Y_res =>
              let Y := overrideY U Y_bg Y_rem
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if sa0.1 = c0 ∧ res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                 (∀ v : D.R_fresh, v.1 ∉ U →
                   (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
              then (1 : ℝ) else 0))) := by
          intro Y_rem
          let G1 : (Fin (rem + 1) → StepAux n δ₀ em) → ℝ := fun st => P_res.expect (fun Y_res =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) (rem + 1) st S U
            if r.2.2.1 = w ∧
               (∀ v : D.R_fresh, v.1 ∉ U → (if v.1 ∈ r.2.2.2 then Y_res v else Y v) = y_tilde v)
            then (1 : ℝ) else 0)
          let G2 : StepAux n δ₀ em → (Fin rem → StepAux n δ₀ em) → ℝ := fun sa0 sr => P_res.expect (fun Y_res =>
            let Y := overrideY U Y_bg Y_rem
            let A := patchDFA D.A₀ D.R_fresh Y
            let res1 := localOneStep D A sa0 S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if sa0.1 = c0 ∧ res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
               (∀ v : D.R_fresh, v.1 ∉ U →
                 (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
            then (1 : ℝ) else 0)
          change (FinProb.pi (fun _ : Fin (rem + 1) => P_sa)).expect G1 =
            P_sa.expect (fun sa0 => P_sr.expect (fun sr => G2 sa0 sr))
          unfold FinProb.expect; dsimp only
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => eSt f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eSt.injective h)
            (fun p _ => ⟨eSt.symm p, Finset.mem_univ _, eSt.apply_symm_apply p⟩) ?_
          intro f _
          rw [heSt_w f, mul_assoc]
          apply congrArg (fun x => P_sa.weight (eSt f).1 * (P_sr.weight (eSt f).2 * x))
          dsimp only [G1, G2]; unfold FinProb.expect
          apply Finset.sum_congr rfl; intro Y_res _
          have hiff_w : (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (rem + 1) f S U).2.2.1 = w ↔
              (eSt f).1.1 = c0 ∧
              (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.2.1 = u0 ∧
              (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem (eSt f).2
                (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).1
                (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.1).2.2.1 = w_rest := by
            dsimp only [stepsRun, eSt, Equiv.coe_fn_mk]
            rw [hw_split, List.cons_append, List.cons_append]
            constructor
            · intro h
              have hc : (f 0).1 = c0 := (List.cons.inj h).1
              have htail := (List.cons.inj h).2
              have hlen1 : (List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (f 0) S U).2.2.1).length =
                  (List.ofFn u0).length := by simp [dm, em]
              obtain ⟨hu_l, hwr⟩ := List.append_inj htail hlen1
              refine ⟨hc, ?_, hwr⟩
              funext i
              have := congrArg (fun l => l[i.1]?) hu_l
              exact (by simpa [dm, em] using this : i.1 < dm ∧ _).2
            · rintro ⟨hc, hu, hwr⟩; rw [hc, hu, hwr]
          have hwin_eq : (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (rem + 1) f S U).2.2.2 =
              (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.2.2 ∪
              (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem (eSt f).2
                (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).1
                (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.1).2.2.2 := rfl
          apply congrArg (fun x => P_res.weight Y_res * x)
          dsimp only
          by_cases h1 : (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (rem + 1) f S U).2.2.1 = w ∧
              (∀ v : D.R_fresh, v.1 ∉ U →
                (if v.1 ∈ (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (rem + 1) f S U).2.2.2
                 then Y_res v else overrideY U Y_bg Y_rem v) = y_tilde v)
          · have h2 : (eSt f).1.1 = c0 ∧
                (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.2.1 = u0 ∧
                (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem (eSt f).2
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).1
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.1).2.2.1 = w_rest ∧
                (∀ v : D.R_fresh, v.1 ∉ U →
                  (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.2.2 ∪
                    (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem (eSt f).2
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).1
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.1).2.2.2
                   then Y_res v else overrideY U Y_bg Y_rem v) = y_tilde v) := by
              obtain ⟨hc, hu, hwr⟩ := hiff_w.mp h1.1
              exact ⟨hc, hu, hwr, hwin_eq ▸ h1.2⟩
            rw [if_pos h1, if_pos h2]
          · have h2 : ¬ ((eSt f).1.1 = c0 ∧
                (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.2.1 = u0 ∧
                (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem (eSt f).2
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).1
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.1).2.2.1 = w_rest ∧
                (∀ v : D.R_fresh, v.1 ∉ U →
                  (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.2.2 ∪
                    (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem (eSt f).2
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).1
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (eSt f).1 S U).2.1).2.2.2
                   then Y_res v else overrideY U Y_bg Y_rem v) = y_tilde v)) := by
              rintro ⟨hc, hu, hwr, hv⟩
              exact h1 ⟨hiff_w.mpr ⟨hc, hu, hwr⟩, hwin_eq.symm ▸ hv⟩
            rw [if_neg h1, if_neg h2]
        simp_rw [hstep_reidx]
        have hswap_Y_sa : ∀ G : ({v : D.R_fresh // v.1 ∉ U} → Fin n) → StepAux n δ₀ em → ℝ,
            P_Y.expect (fun Y_rem => P_sa.expect (fun sa0 => G Y_rem sa0)) =
            P_sa.expect (fun sa0 => P_Y.expect (fun Y_rem => G Y_rem sa0)) := by
          intro G; unfold FinProb.expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro sa0 _; apply Finset.sum_congr rfl; intro Y_rem _; ring
        rw [hswap_Y_sa]
        unfold P_sa stepAuxProb FinProb.expect; dsimp only
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c0]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro us _
          dsimp only [FinProb.prod]
          rw [mul_assoc]
          apply congrArg (fun x => (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
            (P_us.weight us * x))
          apply Finset.sum_congr rfl; intro Y_rem _
          apply congrArg (fun x => P_Y.weight Y_rem * x)
          apply Finset.sum_congr rfl; intro sr _
          apply congrArg (fun x => P_sr.weight sr * x)
          apply Finset.sum_congr rfl; intro Y_res _
          simp
        · intro b _ hb
          apply Finset.sum_eq_zero; intro us _
          have h0 : ∑ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n, P_Y.weight Y_rem *
              ∑ sr : Fin rem → StepAux n δ₀ em, P_sr.weight sr *
              ∑ Y_res : D.R_fresh → Fin n, P_res.weight Y_res *
              (if b = c0 ∧
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.2.1 = u0 ∧
                  (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem sr
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).1
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.1).2.2.1 = w_rest ∧
                  (∀ v : D.R_fresh, v.1 ∉ U →
                    (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.2.2 ∪
                      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem sr
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).1
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.1).2.2.2
                     then Y_res v else overrideY U Y_bg Y_rem v) = y_tilde v)
               then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro Y_rem _
            have h1 : ∑ sr : Fin rem → StepAux n δ₀ em, P_sr.weight sr *
                ∑ Y_res : D.R_fresh → Fin n, P_res.weight Y_res *
                (if b = c0 ∧
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.2.1 = u0 ∧
                    (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem sr
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).1
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.1).2.2.1 = w_rest ∧
                    (∀ v : D.R_fresh, v.1 ∉ U →
                      (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.2.2 ∪
                        (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem sr
                          (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).1
                          (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.1).2.2.2
                       then Y_res v else overrideY U Y_bg Y_rem v) = y_tilde v)
                 then (1 : ℝ) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro sr _
              have h2 : ∑ Y_res : D.R_fresh → Fin n, P_res.weight Y_res *
                  (if b = c0 ∧
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.2.1 = u0 ∧
                      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem sr
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).1
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.1).2.2.1 = w_rest ∧
                      (∀ v : D.R_fresh, v.1 ∉ U →
                        (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.2.2 ∪
                          (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem sr
                            (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).1
                            (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (b, us) S U).2.1).2.2.2
                         then Y_res v else overrideY U Y_bg Y_rem v) = y_tilde v)
                   then (1 : ℝ) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro Y_res _; simp [hb]
              rw [h2, mul_zero]
            rw [h1, mul_zero]
          rw [h0, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ c0) h0
      rw [hrewrite, hprob_split]
      -- Helper: deterministic propagation of IH across any word `w_det` from `(S1, U1)`
      have hdet_rest : ∀ (w_det : List Bool) (S1 U1 : Finset (Fin n)) (Y_bg1 : D.R_fresh → Fin n),
          D.U_old ⊆ U1 →
          (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))).expect
            (fun Y_rem1 =>
              let Y := overrideY U1 Y_bg1 Y_rem1
              let A := patchDFA D.A₀ D.R_fresh Y
              let r := detRun A D.χ₀ S1 U1 w_det
              if (∀ v : D.R_fresh, v.1 ∉ U1 → v.1 ∈ r.2 → Y v = y_tilde v) then
                P_sr.expect (fun sr => P_res.expect (fun Y_res =>
                  let res2 := stepsRun D A rem sr r.1 r.2
                  if res2.2.2.1 = w_rest ∧
                     (∀ v : D.R_fresh, v.1 ∉ r.2 →
                       (if v.1 ∈ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
                  then (1 : ℝ) else 0))
              else 0) ≤
            LambdaRN ^ (stepHeadBCount dm rem w_rest) * wordProbAlpha alphaTilt w_rest *
              ((n : ℝ)⁻¹) ^ (D.R_fresh \ U1).card := by
        intro w_det S1 U1 Y_bg1 hU1
        exact detRun_expect_rn_le D y_tilde
          (LambdaRN ^ (stepHeadBCount dm rem w_rest) * wordProbAlpha alphaTilt w_rest)
          (fun S' U' Y' => P_sr.expect (fun sr => P_res.expect (fun Y_res =>
            let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y') rem sr S' U'
            if res2.2.2.1 = w_rest ∧
               (∀ v : D.R_fresh, v.1 ∉ U' →
                 (if v.1 ∈ res2.2.2.2 then Y_res v else Y' v) = y_tilde v)
            then (1 : ℝ) else 0)))
          (fun S' U' Y_bg' hU' => ih S' U' Y_bg' w_rest hU' hw_rest_len)
          w_det S1 U1 Y_bg1 hU1
      have hbern_nn : 0 ≤ (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 :=
        (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).nonneg c0
      set F := freshRedSet D.χ₀ S U
      by_cases hgood_cond : sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ F.card ∧ c0 = true
      · -- Good `b`-step!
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
        let αIdx := {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1}
        obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
          pi_uniform_split_pred (α := {v : D.R_fresh // v.1 ∉ U}) (n := n) (fun v => v.1.1 ∈ U1)
        let P_d := FinProb.pi (fun _ : αIdx => FinProb.uniform (Ω := Fin n))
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
        let idxF' : Fin rm → αIdx :=
          fun i => ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
        let HitPred : (Fin rm → Fin n) → Prop := fun Y' =>
          mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
          ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
            ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
             (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u))
        have hcard_split : (D.R_fresh \ U).card = Fintype.card αIdx + (D.R_fresh \ U1).card := by
          have h1 := Fintype.card_subtype_compl (fun v : {v : D.R_fresh // v.1 ∉ U} => v.1.1 ∈ U1)
          have h2 := Fintype.card_subtype_le (fun v : {v : D.R_fresh // v.1 ∉ U} => v.1.1 ∈ U1)
          have h3 : Fintype.card {v : D.R_fresh // v.1 ∉ U} = (D.R_fresh \ U).card :=
            card_subtype_not_mem_eq D.R_fresh U
          have h4 : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U1} = (D.R_fresh \ U1).card := by
            rw [Fintype.card_congr eRest, card_subtype_not_mem_eq]
          change (D.R_fresh \ U).card =
            Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} + (D.R_fresh \ U1).card
          omega
        have hreidx_Y : ∀ us, P_Y.expect (fun Y_rem => P_sr.expect (fun sr => P_res.expect (fun Y_res =>
            let Y := overrideY U Y_bg Y_rem
            let A := patchDFA D.A₀ D.R_fresh Y
            let res1 := localOneStep D A (c0, us) S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
               (∀ v : D.R_fresh, v.1 ∉ U →
                 (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
            then (1 : ℝ) else 0))) =
            P_d.expect (fun yd => P_r.expect (fun yr => P_sr.expect (fun sr => P_res.expect (fun Y_res =>
              let Y := overrideY U Y_bg (eU.symm (yd, yr))
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                 (∀ v : D.R_fresh, v.1 ∉ U →
                   (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
              then (1 : ℝ) else 0)))) := by
          intro us
          let G : ({v : D.R_fresh // v.1 ∉ U} → Fin n) → ℝ := fun Y_rem => P_sr.expect (fun sr => P_res.expect (fun Y_res =>
            let Y := overrideY U Y_bg Y_rem
            let A := patchDFA D.A₀ D.R_fresh Y
            let res1 := localOneStep D A (c0, us) S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
               (∀ v : D.R_fresh, v.1 ∉ U →
                 (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
            then (1 : ℝ) else 0))
          change P_Y.expect G = P_d.expect (fun yd => P_r.expect (fun yr => G (eU.symm (yd, yr))))
          unfold FinProb.expect; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eU.injective h)
            (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
          intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
        have hstep_good : ∀ (us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm)) (yd : αIdx → Fin n),
            let Y' : Fin rm → Fin n := fun i => yd (idxF' i)
            let u_chosen : Fin dm → Bool :=
              if hhit : HitPred Y' then Classical.choose hhit.2
              else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2
            let M_win0 : Finset (Fin n) :=
              if hhit : HitPred Y' then
                let hpair := Classical.choose_spec hhit.2
                {F' (Classical.choose hpair), F' (Classical.choose (Classical.choose_spec hpair))}
              else ∅
            P_r.expect (fun yr => P_sr.expect (fun sr => P_res.expect (fun Y_res =>
              let Y := overrideY U Y_bg (eU.symm (yd, yr))
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                 (∀ v : D.R_fresh, v.1 ∉ U →
                   (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
              then (1 : ℝ) else 0))) ≤
            (if u_chosen = u0 ∧ (∀ x : αIdx, x.1.1.1 ∉ M_win0 → yd x = y_tilde x.1.1) then
              ((n : ℝ)⁻¹) ^ M_win0.card else 0) *
              (LambdaRN ^ (stepHeadBCount dm rem w_rest) * wordProbAlpha alphaTilt w_rest *
                ((n : ℝ)⁻¹) ^ (D.R_fresh \ U1).card) := by
          intro us yd
          dsimp only
          let Y_bg1 : D.R_fresh → Fin n := fun v =>
            if hv : v.1 ∉ U then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
          let Y' : Fin rm → Fin n := fun i => yd (idxF' i)
          let u_chosen : Fin dm → Bool :=
            if hhit : HitPred Y' then Classical.choose hhit.2
            else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2
          let M_win0 : Finset (Fin n) :=
            if hhit : HitPred Y' then
              let hpair := Classical.choose_spec hhit.2
              {F' (Classical.choose hpair), F' (Classical.choose (Classical.choose_spec hpair))}
            else ∅
          have hM0_sub : M_win0 ⊆ D.R_fresh ∧ ∀ v ∈ M_win0, v ∉ U ∧ v ∈ U1 := by
            dsimp only [M_win0]
            split_ifs with hhit
            · constructor
              · intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl <;> exact (hF'_mem _).1
              · intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl <;> exact ⟨(hF'_mem _).2.1, (hF'_mem _).2.2⟩
            · exact ⟨Finset.empty_subset _, fun _ h => by simp at h⟩
          have hres1_eq : ∀ yr,
              let Y_full := overrideY U Y_bg (eU.symm (yd, yr))
              let A := patchDFA D.A₀ D.R_fresh Y_full
              let res1 := localOneStep D A (c0, us) S U
              Y_full = overrideY U1 Y_bg1 (eFun yr) ∧
              res1.2.2.1 = u_chosen ∧
              res1.2.2.2 = M_win0 ∧
              (res1.1, res1.2.1) = detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen) := by
            intro yr
            set Y_full := overrideY U Y_bg (eU.symm (yd, yr))
            set A := patchDFA D.A₀ D.R_fresh Y_full
            have hY_eq : Y_full = overrideY U1 Y_bg1 (eFun yr) := by
              funext v
              by_cases hv : v.1 ∉ U
              · by_cases hv' : v.1 ∈ U1
                · simp only [Y_full, overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
                  exact heU1 yd yr ⟨v, hv⟩ hv'
                · simp only [Y_full, overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun,
                    Equiv.arrowCongr, Equiv.coe_fn_mk, eRest]
                  exact heU2 yd yr ⟨v, hv⟩ hv'
              · have hv' : v.1 ∈ U1 := hU_sub (not_not.mp hv)
                simp [Y_full, overrideY, hv, hv', Y_bg1]
            have hboA : blueObs A D.χ₀ = blueObs D.A₀ D.χ₀ := patchDFA_blueObs D Y_full
            have hbgA := blueGraph_congr_blueObs hboA
            have hgoodA : goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧ sEpoch n δ₀ em < (S.card : ℝ) ∧
                rm ≤ F.card ∧ c0 = true :=
              ⟨(hbgA.2.2.2.2.2 (D_max n δ₀)).mpr D.hblue, hgood_cond⟩
            have hYA : (fun i : Fin rm => A true (F' i)) = Y' := by
              funext i
              simp only [A, patchDFA, Bool.true_eq_false, ↓reduceIte, (hF'_mem i).1, ↓reduceDIte,
                Y_full, overrideY, (hF'_mem i).2.1]
              exact heU1 yd yr ⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩ (hF'_mem i).2.2
            have hYA_pt : ∀ i : Fin rm, A true (F' i) = Y' i := fun i => congrFun hYA i
            have hhit_iff_A :
                (mergePairCount A D.χ₀ dm (fun i => A true (firstKFinset F rm hgoodA.2.2.1 i)) = 1 ∧
                  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                    ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                      (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
                     (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
                      (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u))) ↔
                HitPred Y' := by
              have hF'_eq : firstKFinset F rm hgoodA.2.2.1 = F' := rfl
              rw [hF'_eq, hYA, hbgA.2.2.2.2.1]
              simp_rw [hYA_pt, hbgA.2.2.2.1]; rfl
            have huM_eq : (localOneStep D A (c0, us) S U).2.2.1 = u_chosen ∧
                (localOneStep D A (c0, us) S U).2.2.2 = M_win0 := by
              unfold localOneStep; dsimp only
              rw [dif_pos hgoodA]
              dsimp only [u_chosen, M_win0]
              by_cases hhit : HitPred Y'
              · have hhitA := hhit_iff_A.mpr hhit
                rw [dif_pos hhitA, dif_pos hhit, dif_pos hhit]
                have hF'_eq : firstKFinset F rm hgoodA.2.2.1 = F' := rfl
                have hcc_both : ∀ (P₁ P₂ : (Fin dm → Bool) → (Fin rm → Fin rm → Prop))
                    (hP : P₁ = P₂)
                    (h₁ : ∃ u, ∃ i j, P₁ u i j) (h₂ : ∃ u, ∃ i j, P₂ u i j),
                    Classical.choose h₁ = Classical.choose h₂ ∧
                    ({F' (Classical.choose (Classical.choose_spec h₁)),
                      F' (Classical.choose (Classical.choose_spec (Classical.choose_spec h₁)))} : Finset (Fin n)) =
                    {F' (Classical.choose (Classical.choose_spec h₂)),
                     F' (Classical.choose (Classical.choose_spec (Classical.choose_spec h₂)))} := by
                  intro P₁ P₂ hP h₁ h₂; subst hP; exact ⟨rfl, rfl⟩
                have hP2 :
                    (fun (u : Fin dm → Bool) (i j : Fin rm) => i < j ∧
                      ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
                       (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
                        (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u))) =
                    (fun (u : Fin dm → Bool) (i j : Fin rm) => i < j ∧
                      ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                       (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u))) := by
                  funext u i j; exact propext (by rw [hF'_eq]; simp_rw [hYA_pt, hbgA.2.2.2.1])
                have hres := hcc_both _ _ hP2 hhitA.2 hhit.2
                exact ⟨hres.1, hres.2⟩
              · have hnhitA := mt hhit_iff_A.mp hhit
                rw [dif_neg hnhitA, dif_neg hhit, dif_neg hhit]
                exact ⟨by rw [hboA], rfl⟩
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
            refine ⟨hY_eq, huM_eq.1, huM_eq.2, ?_⟩
            rw [hdet, huM_eq.1]
            simp only [detRun]
            rw [hS1_eq, hgood_cond.2.2]
            simp only [↓reduceIte]
            rw [show A = patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr)) by simp [A, hY_eq]]
          by_cases hcond : u_chosen = u0 ∧ (∀ x : αIdx, x.1.1.1 ∉ M_win0 → yd x = y_tilde x.1.1)
          · rw [if_pos hcond]
            have hrew_yr : ∀ yr, P_sr.expect (fun sr => P_res.expect (fun Y_res =>
                let Y := overrideY U Y_bg (eU.symm (yd, yr))
                let A := patchDFA D.A₀ D.R_fresh Y
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                   (∀ v : D.R_fresh, v.1 ∉ U →
                     (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
                then (1 : ℝ) else 0)) =
              ((n : ℝ)⁻¹) ^ M_win0.card *
                (let Y := overrideY U1 Y_bg1 (eFun yr)
                 let A := patchDFA D.A₀ D.R_fresh Y
                 let r := detRun A D.χ₀ (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u0)
                 if (∀ v : D.R_fresh, v.1 ∉ U1 → v.1 ∈ r.2 → Y v = y_tilde v) then
                   P_sr.expect (fun sr => P_res.expect (fun Y_res =>
                     let res2 := stepsRun D A rem sr r.1 r.2
                     if res2.2.2.1 = w_rest ∧
                        (∀ v : D.R_fresh, v.1 ∉ r.2 →
                          (if v.1 ∈ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
                     then (1 : ℝ) else 0))
                 else 0) := by
              intro yr
              obtain ⟨hY_eq, hu1, hM1, hd1⟩ := hres1_eq yr
              set Y1 := overrideY U1 Y_bg1 (eFun yr)
              set A1 := patchDFA D.A₀ D.R_fresh Y1
              set r1 := detRun A1 D.χ₀ (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u0)
              have hU1_sub_r2 : U1 ⊆ r1.2 := detRun_U_subset A1 D.χ₀ _ U1 (List.ofFn u0)
              have hS1_eq : (localOneStep D A1 (c0, us) S U).1 = r1.1 := by
                have := congrArg Prod.fst hd1
                simpa [A1, Y1, hY_eq, r1, hcond.1] using this
              have hU1_eq : (localOneStep D A1 (c0, us) S U).2.1 = r1.2 := by
                have := congrArg Prod.snd hd1
                simpa [A1, Y1, hY_eq, r1, hcond.1] using this
              have hrew_sr : ∀ sr, P_res.expect (fun Y_res =>
                  let Y := overrideY U Y_bg (eU.symm (yd, yr))
                  let A := patchDFA D.A₀ D.R_fresh Y
                  let res1 := localOneStep D A (c0, us) S U
                  let res2 := stepsRun D A rem sr res1.1 res1.2.1
                  if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                     (∀ v : D.R_fresh, v.1 ∉ U →
                       (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
                  then (1 : ℝ) else 0) =
                ((n : ℝ)⁻¹) ^ M_win0.card *
                  (if (∀ v : D.R_fresh, v.1 ∉ U1 → v.1 ∈ r1.2 → Y1 v = y_tilde v) then
                    P_res.expect (fun Y_res =>
                      let res2 := stepsRun D A1 rem sr r1.1 r1.2
                      if res2.2.2.1 = w_rest ∧
                         (∀ v : D.R_fresh, v.1 ∉ r1.2 →
                           (if v.1 ∈ res2.2.2.2 then Y_res v else Y1 v) = y_tilde v)
                      then (1 : ℝ) else 0)
                  else 0) := by
                intro sr
                set res2 := stepsRun D A1 rem sr r1.1 r1.2
                have hres2_spec := stepsRun_spec D A1 rem sr r1.1 r1.2 (Finset.Subset.trans hU1_old hU1_sub_r2)
                have hcond_eq : ∀ Y_res : D.R_fresh → Fin n,
                    (let Y := overrideY U Y_bg (eU.symm (yd, yr))
                     let A := patchDFA D.A₀ D.R_fresh Y
                     let res1 := localOneStep D A (c0, us) S U
                     let res2' := stepsRun D A rem sr res1.1 res1.2.1
                     if res1.2.2.1 = u0 ∧ res2'.2.2.1 = w_rest ∧
                        (∀ v : D.R_fresh, v.1 ∉ U →
                          (if v.1 ∈ res1.2.2.2 ∪ res2'.2.2.2 then Y_res v else Y v) = y_tilde v)
                     then (1 : ℝ) else 0) =
                    (if (∀ v : D.R_fresh, v.1 ∈ M_win0 → Y_res v = y_tilde v) then
                      (if (∀ v : D.R_fresh, v.1 ∉ U1 → v.1 ∈ r1.2 → Y1 v = y_tilde v) ∧
                          res2.2.2.1 = w_rest ∧
                          (∀ v : D.R_fresh, v.1 ∉ r1.2 →
                            (if v.1 ∈ res2.2.2.2 then Y_res v else Y1 v) = y_tilde v)
                       then (1 : ℝ) else 0)
                     else 0) := by
                  intro Y_res; dsimp only
                  have hiff_all :
                      ((localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.2.1 = u0 ∧
                        (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                          (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                          (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1).2.2.1 = w_rest ∧
                        (∀ v : D.R_fresh, v.1 ∉ U →
                          (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.2.2 ∪
                            (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                              (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                              (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1).2.2.2
                           then Y_res v else overrideY U Y_bg (eU.symm (yd, yr)) v) = y_tilde v)) ↔
                      ((∀ v : D.R_fresh, v.1 ∈ M_win0 → Y_res v = y_tilde v) ∧
                        (∀ v : D.R_fresh, v.1 ∉ U1 → v.1 ∈ r1.2 → Y1 v = y_tilde v) ∧
                        res2.2.2.1 = w_rest ∧
                        (∀ v : D.R_fresh, v.1 ∉ r1.2 →
                          (if v.1 ∈ res2.2.2.2 then Y_res v else Y1 v) = y_tilde v)) := by
                    rw [hu1, hM1, hY_eq]
                    change (u_chosen = u0 ∧ (stepsRun D A1 rem sr (localOneStep D A1 (c0, us) S U).1
                        (localOneStep D A1 (c0, us) S U).2.1).2.2.1 = w_rest ∧
                      (∀ v : D.R_fresh, v.1 ∉ U →
                        (if v.1 ∈ M_win0 ∪ (stepsRun D A1 rem sr (localOneStep D A1 (c0, us) S U).1
                          (localOneStep D A1 (c0, us) S U).2.1).2.2.2 then Y_res v else Y1 v) = y_tilde v)) ↔ _
                    rw [hS1_eq, hU1_eq]
                    change (u_chosen = u0 ∧ res2.2.2.1 = w_rest ∧
                      (∀ v : D.R_fresh, v.1 ∉ U →
                        (if v.1 ∈ M_win0 ∪ res2.2.2.2 then Y_res v else Y1 v) = y_tilde v)) ↔ _
                    constructor
                    · rintro ⟨_, hwr, hall⟩
                      refine ⟨?_, ?_, hwr, ?_⟩
                      · intro v hvM
                        have h1 := hall v (hM0_sub.2 v.1 hvM).1
                        simpa [Finset.mem_union, hvM] using h1
                      · intro v hv1 hvr2
                        have hnotM : v.1 ∉ M_win0 := fun hM => hv1 (hM0_sub.2 v.1 hM).2
                        have hnotM2 : v.1 ∉ res2.2.2.2 := fun hM2 => (hres2_spec.2.2.2 v.1 hM2).2.1 hvr2
                        have h1 := hall v (fun h => hv1 (hU_sub h))
                        simpa [Finset.mem_union, hnotM, hnotM2] using h1
                      · intro v hvr2
                        have hnotM : v.1 ∉ M_win0 := fun hM => hvr2 (hU1_sub_r2 (hM0_sub.2 v.1 hM).2)
                        have h1 := hall v (fun h => hvr2 (hU1_sub_r2 (hU_sub h)))
                        simpa [Finset.mem_union, hnotM] using h1
                    · rintro ⟨hMres, hU1r2, hwr, hr2⟩
                      refine ⟨hcond.1, hwr, fun v hvU => ?_⟩
                      by_cases hvU1 : v.1 ∈ U1
                      · by_cases hvM : v.1 ∈ M_win0
                        · simp only [Finset.mem_union, hvM, true_or, ↓reduceIte]
                          exact hMres v hvM
                        · have hnotM2 : v.1 ∉ res2.2.2.2 :=
                            fun hM2 => (hres2_spec.2.2.2 v.1 hM2).2.1 (hU1_sub_r2 hvU1)
                          simp only [Finset.mem_union, hvM, hnotM2, or_self, ↓reduceIte]
                          have h1 := hcond.2 ⟨⟨v, hvU⟩, hvU1⟩ hvM
                          simpa [Y1, overrideY, hvU1, Y_bg1, hvU] using h1
                      · by_cases hvr2 : v.1 ∈ r1.2
                        · have hnotM : v.1 ∉ M_win0 := fun hM => hvU1 (hM0_sub.2 v.1 hM).2
                          have hnotM2 : v.1 ∉ res2.2.2.2 := fun hM2 => (hres2_spec.2.2.2 v.1 hM2).2.1 hvr2
                          simp only [Finset.mem_union, hnotM, hnotM2, or_self, ↓reduceIte]
                          exact hU1r2 v hvU1 hvr2
                        · have hnotM : v.1 ∉ M_win0 := fun hM => hvU1 (hM0_sub.2 v.1 hM).2
                          simp only [Finset.mem_union, hnotM, false_or]
                          exact hr2 v hvr2
                  by_cases hL : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.2.1 = u0 ∧
                      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1).2.2.1 = w_rest ∧
                      (∀ v : D.R_fresh, v.1 ∉ U →
                        (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.2.2 ∪
                          (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                            (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                            (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1).2.2.2
                         then Y_res v else overrideY U Y_bg (eU.symm (yd, yr)) v) = y_tilde v)
                  · have hR := hiff_all.mp hL
                    rw [if_pos hL, if_pos hR.1, if_pos hR.2]
                  · rw [if_neg hL]
                    by_cases hMres : ∀ v : D.R_fresh, v.1 ∈ M_win0 → Y_res v = y_tilde v
                    · rw [if_pos hMres, if_neg (fun hR2 => hL (hiff_all.mpr ⟨hMres, hR2⟩))]
                    · rw [if_neg hMres]
                simp_rw [hcond_eq]
                rw [pi_uniform_indep_subset M_win0 hM0_sub.1 y_tilde _ (fun Y₁ Y₂ hagree => by
                  have h2_iff : (∀ v : D.R_fresh, v.1 ∉ r1.2 →
                      (if v.1 ∈ res2.2.2.2 then Y₁ v else Y1 v) = y_tilde v) ↔
                    (∀ v : D.R_fresh, v.1 ∉ r1.2 →
                      (if v.1 ∈ res2.2.2.2 then Y₂ v else Y1 v) = y_tilde v) := by
                    constructor <;> intro h v hv <;> have h' := h v hv
                    · have hnotM : v.1 ∉ M_win0 := fun hM => hv (hU1_sub_r2 (hM0_sub.2 v.1 hM).2)
                      simpa [hagree v hnotM] using h'
                    · have hnotM : v.1 ∉ M_win0 := fun hM => hv (hU1_sub_r2 (hM0_sub.2 v.1 hM).2)
                      simpa [← hagree v hnotM] using h'
                  by_cases hA : (∀ v : D.R_fresh, v.1 ∉ U1 → v.1 ∈ r1.2 → Y1 v = y_tilde v) ∧ res2.2.2.1 = w_rest
                  · by_cases hB : ∀ v : D.R_fresh, v.1 ∉ r1.2 → (if v.1 ∈ res2.2.2.2 then Y₁ v else Y1 v) = y_tilde v
                    · rw [if_pos ⟨hA.1, hA.2, hB⟩, if_pos ⟨hA.1, hA.2, h2_iff.mp hB⟩]
                    · rw [if_neg (fun h => hB h.2.2), if_neg (fun h => hB (h2_iff.mpr h.2.2))]
                  · rw [if_neg (fun h => hA ⟨h.1, h.2.1⟩), if_neg (fun h => hA ⟨h.1, h.2.1⟩)])]
                congr 1
                by_cases hU1r2 : ∀ v : D.R_fresh, v.1 ∉ U1 → v.1 ∈ r1.2 → Y1 v = y_tilde v
                · rw [if_pos hU1r2]; unfold FinProb.expect; dsimp only
                  apply Finset.sum_congr rfl; intro Y_res _
                  by_cases h2 : res2.2.2.1 = w_rest ∧
                      (∀ v : D.R_fresh, v.1 ∉ r1.2 → (if v.1 ∈ res2.2.2.2 then Y_res v else Y1 v) = y_tilde v)
                  · rw [if_pos ⟨hU1r2, h2⟩, if_pos h2]
                  · rw [if_neg (fun h => h2 h.2), if_neg h2]
                · rw [if_neg hU1r2]; unfold FinProb.expect; dsimp only
                  apply Finset.sum_eq_zero; intro Y_res _
                  rw [if_neg (fun h => hU1r2 h.1), mul_zero]
              simp_rw [hrew_sr]
              rw [FinProb.expect_const_mul]
              congr 1
              by_cases hU1r2 : ∀ v : D.R_fresh, v.1 ∉ U1 → v.1 ∈ r1.2 → Y1 v = y_tilde v
              · rw [if_pos hU1r2]; unfold FinProb.expect; dsimp only
                apply Finset.sum_congr rfl; intro sr _; rw [if_pos hU1r2]
              · rw [if_neg hU1r2]; unfold FinProb.expect; dsimp only
                apply Finset.sum_eq_zero; intro sr _; rw [if_neg hU1r2, mul_zero]
            simp_rw [hrew_yr]
            rw [FinProb.expect_const_mul]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U1} =
                Fintype.card {v : D.R_fresh // v.1 ∉ U1} := Fintype.card_congr eRest
            have hPr_eq : ∀ G : ({v : D.R_fresh // v.1 ∉ U1} → Fin n) → ℝ,
                P_r.expect (fun yr => G (eFun yr)) =
                (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))).expect G := by
              intro G; unfold FinProb.expect
              refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => eFun.injective h)
                (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
              intro yr _
              have hw_eq : P_r.weight yr =
                  (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))).weight (eFun yr) := by
                simp only [P_r, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, hcard_eq]
              rw [hw_eq]
            rw [hPr_eq (fun y' =>
              let Y := overrideY U1 Y_bg1 y'
              let A := patchDFA D.A₀ D.R_fresh Y
              let r := detRun A D.χ₀ (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u0)
              if (∀ v : D.R_fresh, v.1 ∉ U1 → v.1 ∈ r.2 → Y v = y_tilde v) then
                P_sr.expect (fun sr => P_res.expect (fun Y_res =>
                  let res2 := stepsRun D A rem sr r.1 r.2
                  if res2.2.2.1 = w_rest ∧
                     (∀ v : D.R_fresh, v.1 ∉ r.2 →
                       (if v.1 ∈ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
                  then (1 : ℝ) else 0))
              else 0)]
            exact hdet_rest (List.ofFn u0) (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 Y_bg1 hU1_old
          · rw [if_neg hcond, zero_mul]
            have hzero : ∀ yr, P_sr.expect (fun sr => P_res.expect (fun Y_res =>
                let Y := overrideY U Y_bg (eU.symm (yd, yr))
                let A := patchDFA D.A₀ D.R_fresh Y
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                   (∀ v : D.R_fresh, v.1 ∉ U →
                     (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
                then (1 : ℝ) else 0)) = 0 := by
              intro yr
              obtain ⟨hY_eq, hu1, hM1, hd1⟩ := hres1_eq yr
              have hnot_ev : ∀ (sr : Fin rem → StepAux n δ₀ em) (Y_res : D.R_fresh → Fin n),
                  ¬ ((localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.2.1 = u0 ∧
                  (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1).2.2.1 = w_rest ∧
                  (∀ v : D.R_fresh, v.1 ∉ U →
                    (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.2.2 ∪
                      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1).2.2.2
                     then Y_res v else overrideY U Y_bg (eU.symm (yd, yr)) v) = y_tilde v)) := by
                intro sr Y_res ⟨hu, _, hall⟩
                apply hcond; refine ⟨hu1.symm.trans hu, fun x hxM => ?_⟩
                have h1 := hall x.1.1 x.1.2
                have hU1_sub_res1 : U1 ⊆ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1 := by
                  have hd1' : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1 =
                      (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
                        (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)).2 :=
                    congrArg Prod.snd hd1
                  rw [hd1']; exact detRun_U_subset _ _ _ U1 _
                have hres2_spec := stepsRun_spec D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1
                  (Finset.Subset.trans hU1_old hU1_sub_res1)
                have hnotM2 : x.1.1.1 ∉ (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1).2.2.2 :=
                  fun hM2 => (hres2_spec.2.2.2 x.1.1.1 hM2).2.1 (hU1_sub_res1 x.2)
                rw [hM1] at h1
                simp only [Finset.mem_union, hxM, hnotM2, or_self, ↓reduceIte] at h1
                rw [overrideY_eq_on_not_mem U Y_bg _ x.1.1 x.1.2, heU1 yd yr x.1 x.2] at h1
                exact h1
              unfold FinProb.expect; dsimp only
              apply Finset.sum_eq_zero; intro sr _
              have h0 : ∑ Y_res : D.R_fresh → Fin n, P_res.weight Y_res *
                  (if (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.2.1 = u0 ∧
                    (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1).2.2.1 = w_rest ∧
                    (∀ v : D.R_fresh, v.1 ∉ U →
                      (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.2.2 ∪
                        (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) rem sr
                          (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).1
                          (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) (c0, us) S U).2.1).2.2.2
                       then Y_res v else overrideY U Y_bg (eU.symm (yd, yr)) v) = y_tilde v)
                   then (1 : ℝ) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro Y_res _; rw [if_neg (hnot_ev sr Y_res), mul_zero]
              rw [h0, mul_zero]
            simp_rw [hzero]; simp [FinProb.expect]
        simp_rw [hreidx_Y]
        let stepFn : ((Fin dm → Bool) × Fin (missSamplerDenom n dm rm)) → (αIdx → Fin n) → ℝ := fun us yd =>
          let Y' : Fin rm → Fin n := fun i => yd (idxF' i)
          let u_chosen : Fin dm → Bool :=
            if hhit : HitPred Y' then Classical.choose hhit.2
            else sampleMiss (blueObs D.A₀ D.χ₀) rm us.2
          let M_win0 : Finset (Fin n) :=
            if hhit : HitPred Y' then
              let hpair := Classical.choose_spec hhit.2
              {F' (Classical.choose hpair), F' (Classical.choose (Classical.choose_spec hpair))}
            else ∅
          if u_chosen = u0 ∧ (∀ x : αIdx, x.1.1.1 ∉ M_win0 → yd x = y_tilde x.1.1) then
            ((n : ℝ)⁻¹) ^ M_win0.card else 0
        let C_rem : ℝ := LambdaRN ^ (stepHeadBCount dm rem w_rest) * wordProbAlpha alphaTilt w_rest *
          ((n : ℝ)⁻¹) ^ (D.R_fresh \ U1).card
        have hsum_step := good_step_rn_sum hadm D F' hF'_inj hF'_mem u0 y_tilde
        dsimp only at hsum_step
        have hsum_step' : P_us.expect (fun us => P_d.expect (fun yd => stepFn us yd)) ≤
            LambdaRN * wordProbAlpha alphaTilt (List.ofFn u0) * ((n : ℝ)⁻¹) ^ Fintype.card αIdx := by
          refine le_trans (le_of_eq ?_) hsum_step
          unfold FinProb.expect
          apply Finset.sum_congr rfl; intro us _
          apply congrArg (fun x => P_us.weight us * x)
          apply Finset.sum_congr rfl; intro yd _
          apply congrArg (fun x => P_d.weight yd * x)
          dsimp only [stepFn]
        have hrem_nn : 0 ≤ C_rem := by
          have hL := le_of_lt LambdaRN_pos
          have hw_nn : 0 ≤ wordProbAlpha alphaTilt w_rest := by
            unfold wordProbAlpha; have := alphaTilt_nonneg; have := alphaTilt_le_one; positivity
          dsimp only [C_rem]; positivity
        have houter : P_us.expect (fun us => P_d.expect (fun yd => P_r.expect (fun yr =>
            P_sr.expect (fun sr => P_res.expect (fun Y_res =>
              let Y := overrideY U Y_bg (eU.symm (yd, yr))
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                 (∀ v : D.R_fresh, v.1 ∉ U →
                   (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
              then (1 : ℝ) else 0))))) ≤
            LambdaRN * wordProbAlpha alphaTilt (List.ofFn u0) * ((n : ℝ)⁻¹) ^ Fintype.card αIdx * C_rem := by
          calc _ ≤ P_us.expect (fun us => P_d.expect (fun yd => stepFn us yd * C_rem)) :=
                FinProb.expect_mono P_us (fun us => FinProb.expect_mono P_d (fun yd => hstep_good us yd))
            _ = P_us.expect (fun us => P_d.expect (fun yd => stepFn us yd)) * C_rem := by
                simp_rw [mul_comm _ C_rem, FinProb.expect_const_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right hsum_step' hrem_nn
        calc (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 * _
            ≤ (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
                (LambdaRN * wordProbAlpha alphaTilt (List.ofFn u0) * ((n : ℝ)⁻¹) ^ Fintype.card αIdx *
                  (LambdaRN ^ (stepHeadBCount dm rem w_rest) * wordProbAlpha alphaTilt w_rest *
                    ((n : ℝ)⁻¹) ^ (D.R_fresh \ U1).card)) :=
              mul_le_mul_of_nonneg_left houter hbern_nn
          _ = LambdaRN ^ (stepHeadBCount dm (rem + 1) w) *
                ((FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
                  wordProbAlpha alphaTilt (List.ofFn u0) * wordProbAlpha alphaTilt w_rest) *
                ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card := by
              rw [hcount_split, hgood_cond.2.2, if_pos rfl, pow_add, pow_one, hcard_split, pow_add]
              ring
      · -- Not a good `b`-step: `M_win0 = ∅`, `u_chosen = us.1` independently of `Y`!
        have hstep_ng : ∀ us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
            P_Y.expect (fun Y_rem => P_sr.expect (fun sr => P_res.expect (fun Y_res =>
              let Y := overrideY U Y_bg Y_rem
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A (c0, us) S U
              let res2 := stepsRun D A rem sr res1.1 res1.2.1
              if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                 (∀ v : D.R_fresh, v.1 ∉ U →
                   (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
              then (1 : ℝ) else 0))) ≤
            if us.1 = u0 then
              LambdaRN ^ (stepHeadBCount dm rem w_rest) * wordProbAlpha alphaTilt w_rest *
                ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card
            else 0 := by
          intro us
          have hres1_ng : ∀ Y_rem,
              let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
              let res1 := localOneStep D A (c0, us) S U
              res1.2.2.1 = us.1 ∧ res1.2.2.2 = ∅ ∧
              (res1.1, res1.2.1) = detRun A D.χ₀ S U (c0 :: List.ofFn us.1) := by
            intro Y_rem
            set A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
            have hngA : ¬ (goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧ sEpoch n δ₀ em < (S.card : ℝ) ∧
                rm ≤ F.card ∧ c0 = true) := fun h => hgood_cond h.2
            have hspec := (localOneStep_winners_spec D A (c0, us) S U hUold).1
            unfold localOneStep at hspec ⊢; dsimp only at hspec ⊢
            rw [dif_neg hngA] at hspec ⊢
            exact ⟨rfl, rfl, hspec⟩
          by_cases hu : us.1 = u0
          · rw [if_pos hu]
            have hrew : ∀ Y_rem, P_sr.expect (fun sr => P_res.expect (fun Y_res =>
                let Y := overrideY U Y_bg Y_rem
                let A := patchDFA D.A₀ D.R_fresh Y
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                   (∀ v : D.R_fresh, v.1 ∉ U →
                     (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
                then (1 : ℝ) else 0)) =
                (let Y := overrideY U Y_bg Y_rem
                 let A := patchDFA D.A₀ D.R_fresh Y
                 let r := detRun A D.χ₀ S U (c0 :: List.ofFn u0)
                 if (∀ v : D.R_fresh, v.1 ∉ U → v.1 ∈ r.2 → Y v = y_tilde v) then
                   P_sr.expect (fun sr => P_res.expect (fun Y_res =>
                     let res2 := stepsRun D A rem sr r.1 r.2
                     if res2.2.2.1 = w_rest ∧
                        (∀ v : D.R_fresh, v.1 ∉ r.2 →
                          (if v.1 ∈ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
                     then (1 : ℝ) else 0))
                 else 0) := by
              intro Y_rem
              obtain ⟨hu1, hM1, hd1⟩ := hres1_ng Y_rem
              set Y := overrideY U Y_bg Y_rem
              set A := patchDFA D.A₀ D.R_fresh Y
              set r1 := detRun A D.χ₀ S U (c0 :: List.ofFn u0)
              have hS1_eq : (localOneStep D A (c0, us) S U).1 = r1.1 := by
                have := congrArg Prod.fst hd1; simpa [r1, hu] using this
              have hU1_eq : (localOneStep D A (c0, us) S U).2.1 = r1.2 := by
                have := congrArg Prod.snd hd1; simpa [r1, hu] using this
              have hU_sub_r2 : U ⊆ r1.2 := detRun_U_subset A D.χ₀ S U _
              have hpt_eq : ∀ (sr : Fin rem → StepAux n δ₀ em) (Y_res : D.R_fresh → Fin n),
                  (if (localOneStep D A (c0, us) S U).2.2.1 = u0 ∧
                      (stepsRun D A rem sr (localOneStep D A (c0, us) S U).1
                        (localOneStep D A (c0, us) S U).2.1).2.2.1 = w_rest ∧
                      (∀ v : D.R_fresh, v.1 ∉ U →
                        (if v.1 ∈ (localOneStep D A (c0, us) S U).2.2.2 ∪
                          (stepsRun D A rem sr (localOneStep D A (c0, us) S U).1
                            (localOneStep D A (c0, us) S U).2.1).2.2.2
                         then Y_res v else Y v) = y_tilde v)
                   then (1 : ℝ) else 0) =
                  (if (∀ v : D.R_fresh, v.1 ∉ U → v.1 ∈ r1.2 → Y v = y_tilde v) ∧
                      (stepsRun D A rem sr r1.1 r1.2).2.2.1 = w_rest ∧
                      (∀ v : D.R_fresh, v.1 ∉ r1.2 →
                        (if v.1 ∈ (stepsRun D A rem sr r1.1 r1.2).2.2.2 then Y_res v else Y v) = y_tilde v)
                   then (1 : ℝ) else 0) := by
                intro sr Y_res
                have hres2_spec := stepsRun_spec D A rem sr r1.1 r1.2 (Finset.Subset.trans hUold hU_sub_r2)
                rw [hu1, hM1, hS1_eq, hU1_eq, Finset.empty_union, hu]
                have hiff : (∀ v : D.R_fresh, v.1 ∉ U →
                      (if v.1 ∈ (stepsRun D A rem sr r1.1 r1.2).2.2.2 then Y_res v else Y v) = y_tilde v) ↔
                    ((∀ v : D.R_fresh, v.1 ∉ U → v.1 ∈ r1.2 → Y v = y_tilde v) ∧
                     (∀ v : D.R_fresh, v.1 ∉ r1.2 →
                      (if v.1 ∈ (stepsRun D A rem sr r1.1 r1.2).2.2.2 then Y_res v else Y v) = y_tilde v)) := by
                  constructor
                  · intro hall
                    refine ⟨fun v hvU hvr2 => ?_, fun v hvr2 => hall v (fun h => hvr2 (hU_sub_r2 h))⟩
                    have hnotM2 : v.1 ∉ (stepsRun D A rem sr r1.1 r1.2).2.2.2 :=
                      fun hM2 => (hres2_spec.2.2.2 v.1 hM2).2.1 hvr2
                    simpa [hnotM2] using hall v hvU
                  · rintro ⟨h1, h2⟩ v hvU
                    by_cases hvr2 : v.1 ∈ r1.2
                    · have hnotM2 : v.1 ∉ (stepsRun D A rem sr r1.1 r1.2).2.2.2 :=
                        fun hM2 => (hres2_spec.2.2.2 v.1 hM2).2.1 hvr2
                      simpa [hnotM2] using h1 v hvU hvr2
                    · exact h2 v hvr2
                by_cases h1 : (stepsRun D A rem sr r1.1 r1.2).2.2.1 = w_rest ∧
                    (∀ v : D.R_fresh, v.1 ∉ U →
                      (if v.1 ∈ (stepsRun D A rem sr r1.1 r1.2).2.2.2 then Y_res v else Y v) = y_tilde v)
                · rw [if_pos ⟨rfl, h1.1, h1.2⟩, if_pos ⟨(hiff.mp h1.2).1, h1.1, (hiff.mp h1.2).2⟩]
                · rw [if_neg (fun h => h1 ⟨h.2.1, h.2.2⟩), if_neg (fun h => h1 ⟨h.2.1, hiff.mpr ⟨h.1, h.2.2⟩⟩)]
              dsimp only
              by_cases hUr2 : ∀ v : D.R_fresh, v.1 ∉ U → v.1 ∈ r1.2 → Y v = y_tilde v
              · rw [if_pos hUr2]
                unfold FinProb.expect; dsimp only
                apply Finset.sum_congr rfl; intro sr _
                congr 1; apply Finset.sum_congr rfl; intro Y_res _
                congr 1; rw [hpt_eq sr Y_res]
                by_cases h2 : (stepsRun D A rem sr r1.1 r1.2).2.2.1 = w_rest ∧
                    (∀ v : D.R_fresh, v.1 ∉ r1.2 →
                      (if v.1 ∈ (stepsRun D A rem sr r1.1 r1.2).2.2.2 then Y_res v else Y v) = y_tilde v)
                · rw [if_pos ⟨hUr2, h2⟩, if_pos h2]
                · rw [if_neg (fun h => h2 h.2), if_neg h2]
              · rw [if_neg hUr2]
                unfold FinProb.expect; dsimp only
                apply Finset.sum_eq_zero; intro sr _
                have h0 : ∑ Y_res : D.R_fresh → Fin n, P_res.weight Y_res *
                    (if (localOneStep D A (c0, us) S U).2.2.1 = u0 ∧
                        (stepsRun D A rem sr (localOneStep D A (c0, us) S U).1
                          (localOneStep D A (c0, us) S U).2.1).2.2.1 = w_rest ∧
                        (∀ v : D.R_fresh, v.1 ∉ U →
                          (if v.1 ∈ (localOneStep D A (c0, us) S U).2.2.2 ∪
                            (stepsRun D A rem sr (localOneStep D A (c0, us) S U).1
                              (localOneStep D A (c0, us) S U).2.1).2.2.2
                           then Y_res v else Y v) = y_tilde v)
                     then (1 : ℝ) else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro Y_res _
                  rw [hpt_eq sr Y_res, if_neg (fun h => hUr2 h.1), mul_zero]
                rw [h0, mul_zero]
            simp_rw [hrew]
            exact hdet_rest (c0 :: List.ofFn u0) S U Y_bg hUold
          · rw [if_neg hu]
            have hzero : ∀ Y_rem, P_sr.expect (fun sr => P_res.expect (fun Y_res =>
                let Y := overrideY U Y_bg Y_rem
                let A := patchDFA D.A₀ D.R_fresh Y
                let res1 := localOneStep D A (c0, us) S U
                let res2 := stepsRun D A rem sr res1.1 res1.2.1
                if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
                   (∀ v : D.R_fresh, v.1 ∉ U →
                     (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
                then (1 : ℝ) else 0)) = 0 := by
              intro Y_rem
              obtain ⟨hu1, _, _⟩ := hres1_ng Y_rem
              have hne : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (c0, us) S U).2.2.1 ≠ u0 :=
                hu1.symm ▸ hu
              unfold FinProb.expect; dsimp only
              apply Finset.sum_eq_zero; intro sr _
              have h0 : ∑ Y_res : D.R_fresh → Fin n, P_res.weight Y_res *
                  (if (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (c0, us) S U).2.2.1 = u0 ∧
                      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem sr
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (c0, us) S U).1
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (c0, us) S U).2.1).2.2.1 = w_rest ∧
                      (∀ v : D.R_fresh, v.1 ∉ U →
                        (if v.1 ∈ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (c0, us) S U).2.2.2 ∪
                          (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) rem sr
                            (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (c0, us) S U).1
                            (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) (c0, us) S U).2.1).2.2.2
                         then Y_res v else overrideY U Y_bg Y_rem v) = y_tilde v)
                   then (1 : ℝ) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro Y_res _; simp [hne]
              rw [h0, mul_zero]
            simp_rw [hzero]; simp [FinProb.expect]
        have houter : P_us.expect (fun us => P_Y.expect (fun Y_rem => P_sr.expect (fun sr => P_res.expect (fun Y_res =>
            let Y := overrideY U Y_bg Y_rem
            let A := patchDFA D.A₀ D.R_fresh Y
            let res1 := localOneStep D A (c0, us) S U
            let res2 := stepsRun D A rem sr res1.1 res1.2.1
            if res1.2.2.1 = u0 ∧ res2.2.2.1 = w_rest ∧
               (∀ v : D.R_fresh, v.1 ∉ U →
                 (if v.1 ∈ res1.2.2.2 ∪ res2.2.2.2 then Y_res v else Y v) = y_tilde v)
            then (1 : ℝ) else 0)))) ≤
            wordProbAlpha alphaTilt (List.ofFn u0) *
              (LambdaRN ^ (stepHeadBCount dm rem w_rest) * wordProbAlpha alphaTilt w_rest *
                ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card) := by
          calc _ ≤ P_us.expect (fun us => if us.1 = u0 then
                LambdaRN ^ (stepHeadBCount dm rem w_rest) * wordProbAlpha alphaTilt w_rest *
                  ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card else 0) :=
                FinProb.expect_mono P_us hstep_ng
            _ = _ := by
                unfold P_us FinProb.expect; dsimp only; rw [Fintype.sum_prod_type]
                simp_rw [FinProb.prod]
                rw [Finset.sum_eq_single u0]
                · simp only [↓reduceIte, ← wordProbAlpha_eq_wordDist_weight u0]
                  simp_rw [mul_assoc, ← Finset.mul_sum]
                  congr 1
                  rw [show (∑ s : Fin (missSamplerDenom n dm rm),
                      (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).weight s *
                        (LambdaRN ^ stepHeadBCount dm rem w_rest * (wordProbAlpha alphaTilt w_rest *
                          ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card))) =
                      (∑ s : Fin (missSamplerDenom n dm rm),
                        (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).weight s) *
                        (LambdaRN ^ stepHeadBCount dm rem w_rest * (wordProbAlpha alphaTilt w_rest *
                          ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card)) from (Finset.sum_mul _ _ _).symm,
                    FinProb.sum_one, one_mul]
                · intro u _ hu; apply Finset.sum_eq_zero; intro s _; simp [hu]
                · intro h0; exact absurd (Finset.mem_univ u0) h0
        have hpow_le : LambdaRN ^ (stepHeadBCount dm rem w_rest) ≤ LambdaRN ^ (stepHeadBCount dm (rem + 1) w) := by
          rw [hcount_split]
          exact pow_le_pow_right₀ one_le_LambdaRN (Nat.le_add_left _ _)
        have hfac_nn : 0 ≤ (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
            wordProbAlpha alphaTilt (List.ofFn u0) * wordProbAlpha alphaTilt w_rest *
            ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card := by
          have hw1 : 0 ≤ wordProbAlpha alphaTilt (List.ofFn u0) := by
            unfold wordProbAlpha; have := alphaTilt_nonneg; have := alphaTilt_le_one; positivity
          have hw2 : 0 ≤ wordProbAlpha alphaTilt w_rest := by
            unfold wordProbAlpha; have := alphaTilt_nonneg; have := alphaTilt_le_one; positivity
          positivity
        calc (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 * _
            ≤ (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
                (wordProbAlpha alphaTilt (List.ofFn u0) *
                  (LambdaRN ^ (stepHeadBCount dm rem w_rest) * wordProbAlpha alphaTilt w_rest *
                    ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card)) :=
              mul_le_mul_of_nonneg_left houter hbern_nn
          _ = LambdaRN ^ (stepHeadBCount dm rem w_rest) *
                ((FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
                  wordProbAlpha alphaTilt (List.ofFn u0) * wordProbAlpha alphaTilt w_rest *
                  ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card) := by ring
          _ ≤ LambdaRN ^ (stepHeadBCount dm (rem + 1) w) *
                ((FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c0 *
                  wordProbAlpha alphaTilt (List.ofFn u0) * wordProbAlpha alphaTilt w_rest *
                  ((n : ℝ)⁻¹) ^ (D.R_fresh \ U).card) :=
              mul_le_mul_of_nonneg_right hpow_le hfac_nn
          _ = _ := by ring

set_option linter.constructorNameAsVariable false in
/-- Pointwise RN-mass bound for `(localWordFn, tildeY)` under `localExtProb D`. -/
private lemma localWord_tildeY_point_prob {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) (y_tilde : D.R_fresh → Fin n) :
    (localExtProb D).prob (fun z => localWordFn D z.1.1 z.1.2 = w ∧ tildeY D z.1.1 z.2 z.1.2 = y_tilde) ≤
      LambdaRN ^ (stepHeadBCount (dEpoch n δ₀ (m.1 + 1)) (B_macro n) ((List.ofFn w).drop (L_macro n))) *
        (localIndProb D).weight (w, y_tilde) := by
  classical
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let Lm := L_macro n
  let Bm := B_macro n
  let L := macroBlockLen n δ₀ em
  let w_pad : Fin Lm → Bool := fun i =>
    w ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right Lm (Bm * (1 + dm)))⟩
  let w_steps : List Bool := (List.ofFn w).drop Lm
  have hw_len : (List.ofFn w).length = L := List.length_ofFn
  have hw_pad_len : (List.ofFn w_pad).length = Lm := List.length_ofFn
  have hw_steps_len : w_steps.length = Bm * (1 + dm) := by
    rw [show w_steps.length = (List.ofFn w).length - Lm from List.length_drop, hw_len]
    change (Lm + Bm * (1 + dm)) - Lm = Bm * (1 + dm); omega
  have hw_split : List.ofFn w = List.ofFn w_pad ++ w_steps := by
    have htake : (List.ofFn w).take Lm = List.ofFn w_pad := by
      apply List.ext_getElem
      · rw [List.length_take, hw_len, hw_pad_len]
        exact min_eq_left (Nat.le_add_right Lm (Bm * (1 + dm)))
      · intro i _ _; simp [w_pad]
    rw [← htake]; exact (List.take_append_drop Lm (List.ofFn w)).symm
  let P_Y0 := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
  let P_pad := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one Lm
  let P_st := FinProb.pi (fun _ : Fin Bm => stepAuxProb n δ₀ em)
  have hiff : ∀ (Y Y_res : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ em),
      (localWordFn D Y mb = w ∧ tildeY D Y Y_res mb = y_tilde) ↔
        mb.1 = w_pad ∧
        (let A := patchDFA D.A₀ D.R_fresh Y
         let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
         let r_st := stepsRun D A Bm mb.2 r_pad.1 r_pad.2
         (∀ v : D.R_fresh, v.1 ∉ D.U_old → v.1 ∈ r_pad.2 → Y v = y_tilde v) ∧
         r_st.2.2.1 = w_steps ∧
         (∀ v : D.R_fresh, v.1 ∉ r_pad.2 →
           (if v.1 ∈ r_st.2.2.2 then Y_res v else Y v) = y_tilde v)) := by
    intro Y Y_res mb
    have hw_iff : localWordFn D Y mb = w ↔
        mb.1 = w_pad ∧
        (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm mb.2
          (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
          (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.1 = w_steps := by
      constructor
      · intro h
        have hlist : localWord D Y mb = List.ofFn w := by rw [← list_ofFn_localWordFn, h]
        unfold localWord localWordAndWinners at hlist; dsimp only at hlist
        rw [hw_split] at hlist
        obtain ⟨hp, hs⟩ := List.append_inj hlist (by simp [Lm])
        have hmb1 : mb.1 = w_pad := by
          funext i
          have := congrArg (fun l => l[i.1]?) hp
          exact (by simpa [Lm] using this : i.1 < Lm ∧ _).2
        exact ⟨hmb1, by simpa [hmb1, Bm] using hs⟩
      · rintro ⟨hmb1, hst⟩
        have hlist : localWord D Y mb = List.ofFn w := by
          unfold localWord localWordAndWinners; dsimp only
          rw [hw_split, hmb1]; exact congrArg (List.ofFn w_pad ++ ·) hst
        funext i
        have hi : i.1 < L := i.isLt
        have hget := congrArg (fun l => l[i.1]?) hlist
        have h1 : (localWord D Y mb)[i.1]? = some (localWordFn D Y mb i) := by
          simp [localWordFn, localWord_length, hi, L, em]
        have h2 : (List.ofFn w)[i.1]? = some (w i) := by simp [hi, L, em]
        rw [h1, h2] at hget; exact Option.some.inj hget
    constructor
    · rintro ⟨hw_eq, hty_eq⟩
      obtain ⟨hmb1, hst_w⟩ := hw_iff.mp hw_eq
      obtain ⟨wp, hwp⟩ : ∃ l : List Bool, l = List.ofFn w_pad := ⟨_, rfl⟩
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old wp
      have hUpad : D.U_old ⊆ r_pad.2 := detRun_U_subset A D.χ₀ D.S₀ D.U_old wp
      have hwin : localWinners D Y mb = (stepsRun D A Bm mb.2 r_pad.1 r_pad.2).2.2.2 := by
        unfold localWinners localWordAndWinners; dsimp only; rw [hmb1, ← hwp]
      have hspec := (stepsRun_spec D A Bm mb.2 r_pad.1 r_pad.2 hUpad).2.2.2
      refine ⟨hmb1, ?_, hst_w, ?_⟩
      · intro v _ hv_pad
        rw [← hwp] at hv_pad
        have hnotW : v.1 ∉ localWinners D Y mb := by
          rw [hwin]; intro hM; exact (hspec v.1 hM).2.1 hv_pad
        have hval := congrFun hty_eq v
        simpa [tildeY, hnotW] using hval
      · intro v _
        have hval := congrFun hty_eq v
        dsimp only [tildeY] at hval
        rw [hwin] at hval
        rw [← hwp]; exact hval
    · rintro ⟨hmb1, hpad_y, hst_w, hst_y⟩
      obtain ⟨wp, hwp⟩ : ∃ l : List Bool, l = List.ofFn w_pad := ⟨_, rfl⟩
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old wp
      have hUpad : D.U_old ⊆ r_pad.2 := detRun_U_subset A D.χ₀ D.S₀ D.U_old wp
      have hwin : localWinners D Y mb = (stepsRun D A Bm mb.2 r_pad.1 r_pad.2).2.2.2 := by
        unfold localWinners localWordAndWinners; dsimp only; rw [hmb1, ← hwp]
      have hspec := (stepsRun_spec D A Bm mb.2 r_pad.1 r_pad.2 hUpad).2.2.2
      rw [← hwp] at hpad_y hst_y
      refine ⟨hw_iff.mpr ⟨hmb1, hst_w⟩, funext fun v => ?_⟩
      dsimp only [tildeY]; rw [hwin]
      by_cases hv_pad : v.1 ∈ r_pad.2
      · have hnotW : v.1 ∉ (stepsRun D A Bm mb.2 r_pad.1 r_pad.2).2.2.2 :=
          fun hM => (hspec v.1 hM).2.1 hv_pad
        rw [if_neg hnotW]
        exact hpad_y v (Finset.mem_filter.mp v.2).2.2 hv_pad
      · exact hst_y v hv_pad
  have hlhs : (localExtProb D).prob (fun z => localWordFn D z.1.1 z.1.2 = w ∧ tildeY D z.1.1 z.2 z.1.2 = y_tilde) =
      P_pad.weight w_pad *
        P_Y0.expect (fun Y =>
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
          if (∀ v : D.R_fresh, v.1 ∉ D.U_old → v.1 ∈ r_pad.2 → Y v = y_tilde v) then
            P_st.expect (fun st => P_Y0.expect (fun Y_res =>
              let r_st := stepsRun D A Bm st r_pad.1 r_pad.2
              if r_st.2.2.1 = w_steps ∧
                 (∀ v : D.R_fresh, v.1 ∉ r_pad.2 →
                   (if v.1 ∈ r_st.2.2.2 then Y_res v else Y v) = y_tilde v)
              then (1 : ℝ) else 0))
          else 0) := by
    rw [FinProb.prob_eq_expect_indicator]
    unfold localExtProb localProb macroBlockAuxProb FinProb.expect
    simp_rw [FinProb.prod]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    trans (∑ Y : D.R_fresh → Fin n, ∑ st : Fin Bm → StepAux n δ₀ em, ∑ Y_res : D.R_fresh → Fin n,
      P_Y0.weight Y * (P_pad.weight w_pad * P_st.weight st) * P_Y0.weight Y_res *
        (let A := patchDFA D.A₀ D.R_fresh Y
         let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
         let r_st := stepsRun D A Bm st r_pad.1 r_pad.2
         if (∀ v : D.R_fresh, v.1 ∉ D.U_old → v.1 ∈ r_pad.2 → Y v = y_tilde v) ∧
            r_st.2.2.1 = w_steps ∧
            (∀ v : D.R_fresh, v.1 ∉ r_pad.2 →
              (if v.1 ∈ r_st.2.2.2 then Y_res v else Y v) = y_tilde v)
         then (1 : ℝ) else 0))
    · apply Finset.sum_congr rfl; intro Y _
      rw [Finset.sum_eq_single w_pad]
      · apply Finset.sum_congr rfl; intro st _
        apply Finset.sum_congr rfl; intro Y_res _
        dsimp only
        by_cases h : localWordFn D Y (w_pad, st) = w ∧ tildeY D Y Y_res (w_pad, st) = y_tilde
        · have h2 := ((hiff Y Y_res (w_pad, st)).mp h).2
          rw [if_pos h, if_pos h2]
        · have h2 : ¬ ((∀ v : D.R_fresh, v.1 ∉ D.U_old →
              v.1 ∈ (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2 → Y v = y_tilde v) ∧
              (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
                (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
                (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.1 = w_steps ∧
              (∀ v : D.R_fresh, v.1 ∉ (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2 →
                (if v.1 ∈ (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
                  (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
                  (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.2
                 then Y_res v else Y v) = y_tilde v)) :=
            fun h' => h ((hiff Y Y_res (w_pad, st)).mpr ⟨rfl, h'⟩)
          rw [if_neg h, if_neg h2, mul_zero]
      · intro b _ hb
        apply Finset.sum_eq_zero; intro st _
        apply Finset.sum_eq_zero; intro Y_res _
        have hne : ¬ (localWordFn D Y (b, st) = w ∧ tildeY D Y Y_res (b, st) = y_tilde) :=
          fun h => hb ((hiff Y Y_res (b, st)).mp h).1
        rw [if_neg hne, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ w_pad) h0
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro Y _
      dsimp only
      by_cases hpad_y : ∀ v : D.R_fresh, v.1 ∉ D.U_old →
          v.1 ∈ (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2 → Y v = y_tilde v
      · rw [if_pos hpad_y, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro st _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro Y_res _
        have hif : (if (∀ v : D.R_fresh, v.1 ∉ D.U_old →
              v.1 ∈ (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2 → Y v = y_tilde v) ∧
              (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
                (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
                (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.1 = w_steps ∧
              (∀ v : D.R_fresh, v.1 ∉ (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2 →
                (if v.1 ∈ (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
                  (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
                  (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.2
                 then Y_res v else Y v) = y_tilde v) then (1 : ℝ) else 0) =
            (if (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
                (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
                (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.1 = w_steps ∧
              (∀ v : D.R_fresh, v.1 ∉ (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2 →
                (if v.1 ∈ (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
                  (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
                  (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.2
                 then Y_res v else Y v) = y_tilde v) then (1 : ℝ) else 0) := by
          by_cases hr : (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
                (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
                (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.1 = w_steps ∧
              (∀ v : D.R_fresh, v.1 ∉ (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2 →
                (if v.1 ∈ (stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st
                  (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).1
                  (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)).2).2.2.2
                 then Y_res v else Y v) = y_tilde v)
          · rw [if_pos ⟨hpad_y, hr⟩, if_pos hr]
          · rw [if_neg (fun h => hr h.2), if_neg hr]
        rw [hif]; ring
      · rw [if_neg hpad_y, mul_zero, mul_zero]
        apply Finset.sum_eq_zero; intro st _
        apply Finset.sum_eq_zero; intro Y_res _
        rw [if_neg (fun h => hpad_y h.1), mul_zero]
  rw [hlhs]
  have hinner : P_Y0.expect (fun Y =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
      if (∀ v : D.R_fresh, v.1 ∉ D.U_old → v.1 ∈ r_pad.2 → Y v = y_tilde v) then
        P_st.expect (fun st => P_Y0.expect (fun Y_res =>
          let r_st := stepsRun D A Bm st r_pad.1 r_pad.2
          if r_st.2.2.1 = w_steps ∧
             (∀ v : D.R_fresh, v.1 ∉ r_pad.2 →
               (if v.1 ∈ r_st.2.2.2 then Y_res v else Y v) = y_tilde v)
          then (1 : ℝ) else 0))
      else 0) ≤
      LambdaRN ^ (stepHeadBCount dm Bm w_steps) * wordProbAlpha alphaTilt w_steps *
        ((n : ℝ)⁻¹) ^ (D.R_fresh \ D.U_old).card := by
    let eFresh : D.R_fresh ≃ {v : D.R_fresh // v.1 ∉ D.U_old} :=
      { toFun := fun v => ⟨v, (Finset.mem_filter.mp v.2).2.2⟩
        invFun := fun v => v.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eY : (D.R_fresh → Fin n) ≃ ({v : D.R_fresh // v.1 ∉ D.U_old} → Fin n) :=
      Equiv.arrowCongr eFresh (Equiv.refl (Fin n))
    let Y_bg0 : D.R_fresh → Fin n := fun _ => 0
    have hover : ∀ Y : D.R_fresh → Fin n, overrideY D.U_old Y_bg0 (eY Y) = Y := by
      intro Y; funext v
      have hv : v.1 ∉ D.U_old := (Finset.mem_filter.mp v.2).2.2
      simp [overrideY, hv, eY, eFresh]
    have hcard : Fintype.card D.R_fresh = Fintype.card {v : D.R_fresh // v.1 ∉ D.U_old} :=
      Fintype.card_congr eFresh
    have hreidx : P_Y0.expect (fun Y =>
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
        if (∀ v : D.R_fresh, v.1 ∉ D.U_old → v.1 ∈ r_pad.2 → Y v = y_tilde v) then
          P_st.expect (fun st => P_Y0.expect (fun Y_res =>
            let r_st := stepsRun D A Bm st r_pad.1 r_pad.2
            if r_st.2.2.1 = w_steps ∧
               (∀ v : D.R_fresh, v.1 ∉ r_pad.2 →
                 (if v.1 ∈ r_st.2.2.2 then Y_res v else Y v) = y_tilde v)
            then (1 : ℝ) else 0))
        else 0) =
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ D.U_old} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem =>
          let Y := overrideY D.U_old Y_bg0 Y_rem
          let r_pad := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w_pad)
          if (∀ v : D.R_fresh, v.1 ∉ D.U_old → v.1 ∈ r_pad.2 → Y v = y_tilde v) then
            P_st.expect (fun st => P_Y0.expect (fun Y_res =>
              let r_st := stepsRun D (patchDFA D.A₀ D.R_fresh Y) Bm st r_pad.1 r_pad.2
              if r_st.2.2.1 = w_steps ∧
                 (∀ v : D.R_fresh, v.1 ∉ r_pad.2 →
                   (if v.1 ∈ r_st.2.2.2 then Y_res v else Y v) = y_tilde v)
              then (1 : ℝ) else 0))
          else 0) := by
      unfold FinProb.expect
      refine Finset.sum_bij (fun Y _ => eY Y) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eY.injective h)
        (fun Y_rem _ => ⟨eY.symm Y_rem, Finset.mem_univ _, eY.apply_symm_apply Y_rem⟩) ?_
      intro Y _; dsimp only; rw [hover Y]
      have hw_eq : P_Y0.weight Y =
          (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ D.U_old} => FinProb.uniform (Ω := Fin n))).weight (eY Y) := by
        simp only [P_Y0, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, hcard]
      rw [hw_eq]
    rw [hreidx]
    exact detRun_expect_rn_le D y_tilde
      (LambdaRN ^ (stepHeadBCount dm Bm w_steps) * wordProbAlpha alphaTilt w_steps)
      (fun S' U' Y' => P_st.expect (fun st => P_Y0.expect (fun Y_res =>
        let r_st := stepsRun D (patchDFA D.A₀ D.R_fresh Y') Bm st S' U'
        if r_st.2.2.1 = w_steps ∧
           (∀ v : D.R_fresh, v.1 ∉ U' →
             (if v.1 ∈ r_st.2.2.2 then Y_res v else Y' v) = y_tilde v)
        then (1 : ℝ) else 0)))
      (fun S' U' Y_bg' hU' => stepsRun_rn_mass hadm D y_tilde Bm S' U' Y_bg' w_steps hU' hw_steps_len)
      (List.ofFn w_pad) D.S₀ D.U_old Y_bg0 Finset.Subset.rfl
  have hsdiff_eq : D.R_fresh \ D.U_old = D.R_fresh := by
    ext v; simp [MacroGoodData.R_fresh]
  have hY0_w : P_Y0.weight y_tilde = ((n : ℝ)⁻¹) ^ (D.R_fresh \ D.U_old).card := by
    rw [hsdiff_eq]
    simp only [P_Y0, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_coe]
  calc P_pad.weight w_pad * _
      ≤ P_pad.weight w_pad * (LambdaRN ^ (stepHeadBCount dm Bm w_steps) * wordProbAlpha alphaTilt w_steps *
          ((n : ℝ)⁻¹) ^ (D.R_fresh \ D.U_old).card) :=
        mul_le_mul_of_nonneg_left hinner (P_pad.nonneg w_pad)
    _ = LambdaRN ^ (stepHeadBCount dm Bm w_steps) *
          ((wordProbAlpha alphaTilt (List.ofFn w_pad) * wordProbAlpha alphaTilt w_steps) * P_Y0.weight y_tilde) := by
        rw [← wordProbAlpha_eq_wordDist_weight w_pad, hY0_w]; ring
    _ = LambdaRN ^ (stepHeadBCount dm Bm w_steps) * (localIndProb D).weight (w, y_tilde) := by
        rw [← wordProbAlpha_append, ← hw_split, wordProbAlpha_eq_wordDist_weight w]
        rfl

private lemma stepHeadBCount_eq_card {L Lm Bm dm : ℕ} (hL : L = Lm + Bm * (1 + dm))
    (w : Fin L → Bool) :
    stepHeadBCount dm Bm ((List.ofFn w).drop Lm) =
      (Finset.univ.filter (fun k : Fin Bm =>
        w ⟨Lm + k.1 * (1 + dm), by have := k.isLt; nlinarith⟩ = true)).card := by
  have hgen : ∀ (rem off : ℕ) (hbound : off + rem * (1 + dm) ≤ L),
      stepHeadBCount dm rem ((List.ofFn w).drop off) =
        (Finset.univ.filter (fun k : Fin rem =>
          w ⟨off + k.1 * (1 + dm), by have := k.isLt; nlinarith⟩ = true)).card := by
    intro rem
    induction rem with
    | zero => intro off _; simp [stepHeadBCount]
    | succ rem ih =>
        intro off hbound
        have hoff_lt : off < L := by nlinarith
        have hhead : ((List.ofFn w).drop off).headD false = w ⟨off, hoff_lt⟩ := by
          rw [list_drop_headD false _ off (by simpa [List.length_ofFn] using hoff_lt)]
          simp
        have hdrop : ((List.ofFn w).drop off).drop (1 + dm) = (List.ofFn w).drop (off + (1 + dm)) := by
          rw [List.drop_drop, add_comm]
        have hih := ih (off + (1 + dm)) (by nlinarith)
        unfold stepHeadBCount
        rw [hhead, hdrop, hih]
        have hsplit : Finset.univ.filter (fun k : Fin (rem + 1) =>
              w ⟨off + k.1 * (1 + dm), by have := k.isLt; nlinarith⟩ = true) =
            (if w ⟨off, hoff_lt⟩ = true then {(0 : Fin (rem + 1))} else ∅) ∪
            (Finset.univ.filter (fun k : Fin rem =>
              w ⟨off + (1 + dm) + k.1 * (1 + dm), by have := k.isLt; nlinarith⟩ = true)).image Fin.succ := by
          ext k
          refine Fin.cases ?_ (fun j => ?_) k
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, zero_mul, add_zero,
              Finset.mem_union, Finset.mem_image, Fin.succ_ne_zero, and_false, exists_false, or_false]
            split_ifs with h0 <;> simp [h0]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Fin.succ_inj, exists_eq_right]
            have hne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
            have h0_mem : j.succ ∉ (if w ⟨off, hoff_lt⟩ = true then ({(0 : Fin (rem + 1))} : Finset (Fin (rem + 1))) else ∅) := by
              split_ifs <;> simp [hne0]
            simp only [h0_mem, false_or]
            have hidx : (⟨off + j.succ.1 * (1 + dm), by have := j.succ.isLt; nlinarith⟩ : Fin L) =
                ⟨off + (1 + dm) + j.1 * (1 + dm), by have := j.isLt; nlinarith⟩ := by
              apply Fin.ext; dsimp only [Fin.val_succ]; ring
            rw [hidx]
        have hdisj : Disjoint
            (if w ⟨off, hoff_lt⟩ = true then {(0 : Fin (rem + 1))} else ∅)
            ((Finset.univ.filter (fun k : Fin rem =>
              w ⟨off + (1 + dm) + k.1 * (1 + dm), by have := k.isLt; nlinarith⟩ = true)).image Fin.succ) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
          split_ifs at hx1 <;> simp [Fin.succ_ne_zero] at hx1
        rw [hsplit, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (Fin.succ_injective rem)]
        split_ifs <;> simp
  exact hgen Bm Lm (by omega)

/-- Marginal distribution of any injective coordinate projection under `FinProb.wordDist` is
`FinProb.wordDist` on the projected length. -/
private lemma wordDist_inj_marginal {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {L B : ℕ} (f : Fin B → Fin L) (hf : Function.Injective f)
    (P : (Fin B → Bool) → Prop) :
    (FinProb.wordDist α h0 h1 L).prob (fun w => P (fun k => w (f k))) =
      (FinProb.wordDist α h0 h1 B).prob P := by
  classical
  let V : Finset (Fin L) := Finset.univ.image f
  let eF : Fin B ≃ {i : Fin L // i ∈ V} :=
    { toFun := fun k => ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩
      invFun := fun i => Classical.choose (Finset.mem_image.mp i.2)
      left_inv := fun k => hf (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ k)))).2
      right_inv := fun i => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp i.2)).2 }
  let e : (Fin L → Bool) ≃ (Fin B → Bool) × ({i : Fin L // i ∉ V} → Bool) :=
    { toFun := fun w => (fun k => w (f k), fun i => w i.1)
      invFun := fun p i => if hi : i ∈ V then p.1 (eF.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩
      left_inv := fun w => funext fun i => by
        by_cases hi : i ∈ V
        · simp only [hi, ↓reduceDIte]
          have hfe := congrArg Subtype.val (eF.apply_symm_apply ⟨i, hi⟩)
          exact congrArg w hfe
        · simp [hi]
      right_inv := fun p => Prod.ext
        (funext fun k => by
          have hk : f k ∈ V := Finset.mem_image_of_mem f (Finset.mem_univ k)
          simp only [hk, ↓reduceDIte]
          exact congrArg p.1 (eF.symm_apply_apply k))
        (funext fun i => by simp [i.2]) }
  let P_c := FinProb.pi (fun _ : {i : Fin L // i ∉ V} => FinProb.bernoulli α h0 h1)
  have hew : ∀ w : Fin L → Bool,
      (FinProb.wordDist α h0 h1 L).weight w =
        (FinProb.wordDist α h0 h1 B).weight (e w).1 * P_c.weight (e w).2 := by
    intro w
    dsimp only [FinProb.wordDist, FinProb.pi, P_c, e, Equiv.coe_fn_mk]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L => i ∈ V)]
    congr 1
    · refine (Finset.prod_bij (fun k _ => f k)
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩)
        (fun _ _ _ _ h => hf h)
        (fun i hi => by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).2 with ⟨k, _, rfl⟩
          exact ⟨k, Finset.mem_univ k, rfl⟩)
        (fun _ _ => rfl)).symm
    · refine (Finset.prod_bij (fun i _ => i.1)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
  rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
  unfold FinProb.expect
  trans (∑ p : (Fin B → Bool) × ({i : Fin L // i ∉ V} → Bool),
      ((FinProb.wordDist α h0 h1 B).weight p.1 * P_c.weight p.2) * (if P p.1 then (1 : ℝ) else 0))
  · refine Finset.sum_bij (fun w _ => e w) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.injective h)
      (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
    intro w _; rw [hew w]; rfl
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [show (∑ i : {i : Fin L // i ∉ V} → Bool, P_c.weight i * (if P c then (1 : ℝ) else 0)) =
        (∑ i : {i : Fin L // i ∉ V} → Bool, P_c.weight i) * (if P c then (1 : ℝ) else 0) from
      (Finset.sum_mul _ _ _).symm, FinProb.sum_one, one_mul]

/-- Clean RN transfer (Theorem 6.2(2)): for every event `E(w, Ỹ)` on the macro-block word
and resampled fresh Red targets,
`P_ext(E(W_alg, Ỹ)) ≤ 5/10000 + 2 n^{1/8} P_ind(E)`. -/
theorem clean_rn_transfer {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (E : (Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) → (D.R_fresh → Fin n) → Prop) :
    (localExtProb D).prob (fun z => E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) ≤
      (5 / 10000 : ℝ) + 2 * (n : ℝ) ^ ((1 : ℝ) / 8) *
        (localIndProb D).prob (fun p => E p.1 p.2) := by
  classical
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let Lm := L_macro n
  let Bm := B_macro n
  let L := macroBlockLen n δ₀ em
  let headIdx : Fin Bm → Fin L := fun k =>
    ⟨Lm + k.1 * (1 + dm), by have := k.isLt; change Lm + k.1 * (1 + dm) < Lm + Bm * (1 + dm); nlinarith⟩
  have hhead_inj : Function.Injective headIdx := by
    intro k₁ k₂ h
    have hval := congrArg Fin.val h
    dsimp only [headIdx] at hval
    have hmul : k₁.1 * (1 + dm) = k₂.1 * (1 + dm) := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < 1 + dm) hmul)
  let BadW : (Fin L → Bool) → Prop := fun w =>
    (405 / 1000 : ℝ) * (Bm : ℝ) <
      ((Finset.univ.filter (fun k : Fin Bm => w (headIdx k) = true)).card : ℝ)
  have hsplit : (localExtProb D).prob (fun z => E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) ≤
      (localExtProb D).prob (fun z => BadW (localWordFn D z.1.1 z.1.2)) +
      (localExtProb D).prob (fun z => ¬ BadW (localWordFn D z.1.1 z.1.2) ∧
        E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) := by
    have himp : ∀ z : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n),
        E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2) →
        BadW (localWordFn D z.1.1 z.1.2) ∨
        (¬ BadW (localWordFn D z.1.1 z.1.2) ∧ E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) := by
      intro z hz; by_cases hb : BadW (localWordFn D z.1.1 z.1.2)
      · exact Or.inl hb
      · exact Or.inr ⟨hb, hz⟩
    exact le_trans (FinProb.prob_mono (localExtProb D) himp) (FinProb.prob_or_le _ _ _)
  have hWb := theorem6_2_Wb_bounds n hadm.1
  have hbad_le : (localExtProb D).prob (fun z => BadW (localWordFn D z.1.1 z.1.2)) ≤ 5 / 10000 := by
    have hmarg : (localExtProb D).prob (fun z => BadW (localWordFn D z.1.1 z.1.2)) =
        (localProb D).prob (fun z => BadW (localWordFn D z.1 z.2)) := by
      rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
      unfold localExtProb FinProb.expect
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro z _
      simp_rw [FinProb.prod, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [show (∑ i : D.R_fresh → Fin n, (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))).weight i *
          (if BadW (localWordFn D z.1 z.2) then (1 : ℝ) else 0)) =
          (∑ i : D.R_fresh → Fin n, (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))).weight i) *
          (if BadW (localWordFn D z.1 z.2) then (1 : ℝ) else 0) from (Finset.sum_mul _ _ _).symm,
        FinProb.sum_one, one_mul]
    rw [hmarg, localWord_law hadm D BadW]
    have hproj := wordDist_inj_marginal alphaTilt_nonneg alphaTilt_le_one headIdx hhead_inj
      (fun c : Fin Bm → Bool => (405 / 1000 : ℝ) * (Bm : ℝ) < ((Finset.univ.filter (fun k => c k = true)).card : ℝ))
    rw [hproj]
    exact le_of_lt hWb.1
  have hgood_le : (localExtProb D).prob (fun z => ¬ BadW (localWordFn D z.1.1 z.1.2) ∧
        E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) ≤
      2 * (n : ℝ) ^ ((1 : ℝ) / 8) * (localIndProb D).prob (fun p => E p.1 p.2) := by
    set S_ev : Finset ((Fin L → Bool) × (D.R_fresh → Fin n)) :=
      Finset.univ.filter (fun p => ¬ BadW p.1 ∧ E p.1 p.2)
    have hdisj : Finset.univ.filter (fun z : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n) =>
          ¬ BadW (localWordFn D z.1.1 z.1.2) ∧ E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) =
        S_ev.biUnion (fun p =>
          Finset.univ.filter (fun z : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n) =>
            localWordFn D z.1.1 z.1.2 = p.1 ∧ tildeY D z.1.1 z.2 z.1.2 = p.2)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_ev]
      constructor
      · intro h; exact ⟨(localWordFn D z.1.1 z.1.2, tildeY D z.1.1 z.2 z.1.2), h, rfl, rfl⟩
      · rintro ⟨p, hp, h1, h2⟩; rwa [h1, h2]
    have hpw : (↑S_ev : Set ((Fin L → Bool) × (D.R_fresh → Fin n))).PairwiseDisjoint
        (fun p : (Fin L → Bool) × (D.R_fresh → Fin n) =>
          Finset.univ.filter (fun z : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n) =>
            localWordFn D z.1.1 z.1.2 = p.1 ∧ tildeY D z.1.1 z.2 z.1.2 = p.2)) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    have hsum_eq : (localExtProb D).prob (fun z => ¬ BadW (localWordFn D z.1.1 z.1.2) ∧
          E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)) =
        ∑ p ∈ S_ev, (localExtProb D).prob (fun z => localWordFn D z.1.1 z.1.2 = p.1 ∧ tildeY D z.1.1 z.2 z.1.2 = p.2) := by
      unfold FinProb.prob
      trans (∑ z ∈ Finset.univ.filter (fun z : ((D.R_fresh → Fin n) × MacroBlockAux n δ₀ em) × (D.R_fresh → Fin n) =>
          ¬ BadW (localWordFn D z.1.1 z.1.2) ∧ E (localWordFn D z.1.1 z.1.2) (tildeY D z.1.1 z.2 z.1.2)),
          (localExtProb D).weight z)
      · apply Finset.sum_congr _ (fun _ _ => rfl); ext z; simp
      · rw [hdisj, Finset.sum_biUnion hpw]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr _ (fun _ _ => rfl); ext z; simp
    rw [hsum_eq]
    calc ∑ p ∈ S_ev, (localExtProb D).prob (fun z => localWordFn D z.1.1 z.1.2 = p.1 ∧ tildeY D z.1.1 z.2 z.1.2 = p.2)
        ≤ ∑ p ∈ S_ev, (2 * (n : ℝ) ^ ((1 : ℝ) / 8)) * (localIndProb D).weight p := by
          apply Finset.sum_le_sum; intro p hp
          have hnbad : ¬ BadW p.1 := (Finset.mem_filter.mp hp).2.1
          have hcnt_le : ((stepHeadBCount dm Bm ((List.ofFn p.1).drop Lm) : ℕ) : ℝ) ≤ (405 / 1000 : ℝ) * (Bm : ℝ) := by
            rw [stepHeadBCount_eq_card (rfl : L = Lm + Bm * (1 + dm)) p.1]
            exact not_lt.mp hnbad
          have hpow_le : LambdaRN ^ (stepHeadBCount dm Bm ((List.ofFn p.1).drop Lm)) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
            calc LambdaRN ^ (stepHeadBCount dm Bm ((List.ofFn p.1).drop Lm))
                = LambdaRN ^ ((stepHeadBCount dm Bm ((List.ofFn p.1).drop Lm) : ℕ) : ℝ) :=
                  (Real.rpow_natCast _ _).symm
              _ ≤ LambdaRN ^ ((405 / 1000 : ℝ) * (Bm : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_LambdaRN hcnt_le
              _ ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 8) := le_of_lt hWb.2
          exact le_trans (localWord_tildeY_point_prob hadm D p.1 p.2)
            (mul_le_mul_of_nonneg_right hpow_le ((localIndProb D).nonneg p))
      _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 8) * ∑ p ∈ S_ev, (localIndProb D).weight p := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 8) * (localIndProb D).prob (fun p => E p.1 p.2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          unfold FinProb.prob
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
          · intro p _ _; exact (localIndProb D).nonneg p
  linarith

/-! ## Section 3: Deterministic `A` vs `Ã` Comparison -/

private lemma detRun_fst_eq_image {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S U : Finset (Fin n)) (w : List Bool) :
    (detRun A χ S U w).1 = S.image (applyWord A w) := by
  induction w generalizing S U with
  | nil => ext y; simp [detRun, applyWord]
  | cons c ws ih =>
      rw [detRun, ih]
      ext y
      simp only [Finset.mem_image, applyWord, List.foldl_cons]
      constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨A c x, ⟨x, hx, rfl⟩, rfl⟩

private lemma detStateAt_sdiff_card_le {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ : Fin n → Bool}
    {S₀ U₀ M : Finset (Fin n)} {w : List Bool}
    (hfa : A₁ false = A₂ false) (hoff : ∀ v, v ∉ M → A₁ true v = A₂ true v) :
    ∀ τ ≤ w.length,
      (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).card ≤ M.card * τ := by
  intro τ hτ
  induction τ with
  | zero => simp [detStateAt, detRun]
  | succ τ ih =>
      have hτ_lt : τ < w.length := Nat.lt_of_succ_le hτ
      have htake : w.take (τ + 1) = w.take τ ++ [w[τ]] := List.take_succ_eq_append_getElem hτ_lt
      have hS1 : detStateAt A₁ χ S₀ U₀ w (τ + 1) = (detStateAt A₁ χ S₀ U₀ w τ).image (A₁ w[τ]) := by
        rw [detStateAt, htake, detRun_append]; rfl
      have hS2 : detStateAt A₂ χ S₀ U₀ w (τ + 1) = (detStateAt A₂ χ S₀ U₀ w τ).image (A₂ w[τ]) := by
        rw [detStateAt, htake, detRun_append]; rfl
      rw [hS1, hS2]
      cases hc : w[τ]
      · have hsub : (detStateAt A₁ χ S₀ U₀ w τ).image (A₁ false) \
            (detStateAt A₂ χ S₀ U₀ w τ).image (A₂ false) ⊆
            (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).image (A₁ false) := by
          intro y hy
          rw [Finset.mem_sdiff, Finset.mem_image] at hy
          rcases hy.1 with ⟨x, hx1, rfl⟩
          apply Finset.mem_image.mpr
          refine ⟨x, Finset.mem_sdiff.mpr ⟨hx1, fun hx2 => hy.2 ?_⟩, rfl⟩
          rw [← hfa]
          exact Finset.mem_image_of_mem _ hx2
        calc ((detStateAt A₁ χ S₀ U₀ w τ).image (A₁ false) \
              (detStateAt A₂ χ S₀ U₀ w τ).image (A₂ false)).card
            ≤ ((detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).image (A₁ false)).card :=
              Finset.card_le_card hsub
          _ ≤ (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).card := Finset.card_image_le
          _ ≤ M.card * τ := ih (Nat.le_of_succ_le hτ)
          _ ≤ M.card * (τ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ τ)
      · have hsub : (detStateAt A₁ χ S₀ U₀ w τ).image (A₁ true) \
            (detStateAt A₂ χ S₀ U₀ w τ).image (A₂ true) ⊆
            (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).image (A₁ true) ∪
              M.image (A₁ true) := by
          intro y hy
          rw [Finset.mem_sdiff, Finset.mem_image] at hy
          rcases hy.1 with ⟨x, hx1, rfl⟩
          rw [Finset.mem_union]
          by_cases hxM : x ∈ M
          · exact Or.inr (Finset.mem_image_of_mem _ hxM)
          · left
            apply Finset.mem_image.mpr
            refine ⟨x, Finset.mem_sdiff.mpr ⟨hx1, fun hx2 => hy.2 ?_⟩, rfl⟩
            rw [hoff x hxM]
            exact Finset.mem_image_of_mem _ hx2
        calc ((detStateAt A₁ χ S₀ U₀ w τ).image (A₁ true) \
              (detStateAt A₂ χ S₀ U₀ w τ).image (A₂ true)).card
            ≤ ((detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).image (A₁ true) ∪
                M.image (A₁ true)).card := Finset.card_le_card hsub
          _ ≤ ((detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).image (A₁ true)).card +
                (M.image (A₁ true)).card := Finset.card_union_le _ _
          _ ≤ (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).card + M.card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ M.card * τ + M.card := Nat.add_le_add_right (ih (Nat.le_of_succ_le hτ)) _
          _ = M.card * (τ + 1) := by ring

private lemma detRevAt_sdiff_card_le {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ : Fin n → Bool}
    {S₀ U₀ M : Finset (Fin n)} {w : List Bool}
    (hfa : A₁ false = A₂ false) (hoff : ∀ v, v ∉ M → A₁ true v = A₂ true v) :
    ∀ τ ≤ w.length,
      (detRevAt A₁ χ S₀ U₀ w τ \ detRevAt A₂ χ S₀ U₀ w τ).card ≤ M.card * w.length * τ := by
  intro τ hτ
  induction τ with
  | zero => simp [detRevAt, detRun]
  | succ τ ih =>
      have hτ_lt : τ < w.length := Nat.lt_of_succ_le hτ
      have htake : w.take (τ + 1) = w.take τ ++ [w[τ]] := List.take_succ_eq_append_getElem hτ_lt
      have hU1 : detRevAt A₁ χ S₀ U₀ w (τ + 1) =
          if w[τ] then detRevAt A₁ χ S₀ U₀ w τ ∪ (detStateAt A₁ χ S₀ U₀ w τ).filter (fun v => χ v = false)
          else detRevAt A₁ χ S₀ U₀ w τ := by
        rw [detRevAt, htake, detRun_append]; rfl
      have hU2 : detRevAt A₂ χ S₀ U₀ w (τ + 1) =
          if w[τ] then detRevAt A₂ χ S₀ U₀ w τ ∪ (detStateAt A₂ χ S₀ U₀ w τ).filter (fun v => χ v = false)
          else detRevAt A₂ χ S₀ U₀ w τ := by
        rw [detRevAt, htake, detRun_append]; rfl
      rw [hU1, hU2]
      cases hc : w[τ]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact le_trans (ih (Nat.le_of_succ_le hτ)) (Nat.mul_le_mul_left _ (Nat.le_succ τ))
      · simp only [↓reduceIte]
        have hsub : (detRevAt A₁ χ S₀ U₀ w τ ∪ (detStateAt A₁ χ S₀ U₀ w τ).filter (fun v => χ v = false)) \
            (detRevAt A₂ χ S₀ U₀ w τ ∪ (detStateAt A₂ χ S₀ U₀ w τ).filter (fun v => χ v = false)) ⊆
            (detRevAt A₁ χ S₀ U₀ w τ \ detRevAt A₂ χ S₀ U₀ w τ) ∪
              (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ) := by
          intro v hv
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or] at hv ⊢
          rcases hv with ⟨h1 | ⟨hS1, hχ⟩, hnotU2, hnotS2⟩
          · exact Or.inl ⟨h1, hnotU2⟩
          · exact Or.inr ⟨hS1, fun hS2 => hnotS2 ⟨hS2, hχ⟩⟩
        have hS_bd : (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).card ≤ M.card * w.length :=
          le_trans (detStateAt_sdiff_card_le hfa hoff τ (Nat.le_of_succ_le hτ))
            (Nat.mul_le_mul_left _ (Nat.le_of_succ_le hτ))
        calc ((detRevAt A₁ χ S₀ U₀ w τ ∪ (detStateAt A₁ χ S₀ U₀ w τ).filter (fun v => χ v = false)) \
              (detRevAt A₂ χ S₀ U₀ w τ ∪ (detStateAt A₂ χ S₀ U₀ w τ).filter (fun v => χ v = false))).card
            ≤ ((detRevAt A₁ χ S₀ U₀ w τ \ detRevAt A₂ χ S₀ U₀ w τ) ∪
                (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ)).card := Finset.card_le_card hsub
          _ ≤ (detRevAt A₁ χ S₀ U₀ w τ \ detRevAt A₂ χ S₀ U₀ w τ).card +
                (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).card := Finset.card_union_le _ _
          _ ≤ M.card * w.length * τ + M.card * w.length :=
                Nat.add_le_add (ih (Nat.le_of_succ_le hτ)) hS_bd
          _ = M.card * w.length * (τ + 1) := by ring

private lemma freshAt_sdiff_card_le {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ : Fin n → Bool}
    {S₀ U₀ M : Finset (Fin n)} {w : List Bool}
    (hfa : A₁ false = A₂ false) (hoff : ∀ v, v ∉ M → A₁ true v = A₂ true v)
    (τ : ℕ) (hτ : τ ≤ w.length) :
    (freshAt A₁ χ S₀ U₀ w τ \ freshAt A₂ χ S₀ U₀ w τ).card ≤
      M.card * w.length + M.card * w.length ^ 2 := by
  have hsub : freshAt A₁ χ S₀ U₀ w τ \ freshAt A₂ χ S₀ U₀ w τ ⊆
      (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ) ∪
      (detRevAt A₂ χ S₀ U₀ w τ \ detRevAt A₁ χ S₀ U₀ w τ) := by
    intro v hv
    simp only [freshAt, freshRedSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union] at hv ⊢
    rcases hv with ⟨⟨hS1, hχ, hnotU1⟩, hnot2⟩
    by_cases hS2 : v ∈ detStateAt A₂ χ S₀ U₀ w τ
    · right
      refine ⟨?_, hnotU1⟩
      by_contra hnotU2
      exact hnot2 ⟨hS2, hχ, hnotU2⟩
    · exact Or.inl ⟨hS1, hS2⟩
  have hS := le_trans
    (detStateAt_sdiff_card_le (A₁ := A₁) (A₂ := A₂) (χ := χ) (S₀ := S₀) (U₀ := U₀) (M := M) (w := w) hfa hoff τ hτ)
    (Nat.mul_le_mul_left _ hτ)
  have hU := le_trans
    (detRevAt_sdiff_card_le (A₁ := A₂) (A₂ := A₁) (χ := χ) (S₀ := S₀) (U₀ := U₀) (M := M) (w := w)
      hfa.symm (fun v hv => (hoff v hv).symm) τ hτ)
    (Nat.mul_le_mul_left _ hτ)
  calc (freshAt A₁ χ S₀ U₀ w τ \ freshAt A₂ χ S₀ U₀ w τ).card
      ≤ ((detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ) ∪
          (detRevAt A₂ χ S₀ U₀ w τ \ detRevAt A₁ χ S₀ U₀ w τ)).card := Finset.card_le_card hsub
    _ ≤ (detStateAt A₁ χ S₀ U₀ w τ \ detStateAt A₂ χ S₀ U₀ w τ).card +
          (detRevAt A₂ χ S₀ U₀ w τ \ detRevAt A₁ χ S₀ U₀ w τ).card := Finset.card_union_le _ _
    _ ≤ M.card * w.length + M.card * w.length * w.length := Nat.add_le_add hS hU
    _ = M.card * w.length + M.card * w.length ^ 2 := by ring

private lemma list_take_split {α : Type*} (w : List α) {t τ : ℕ} (h : t < τ) :
    w.take τ = w.take t ++ ((w.drop t).take (τ - t)) := by
  have h1 : w.take t ++ (w.drop t).take (τ - t) = w.take (t + (τ - t)) := by
    rw [← List.take_add]
  rw [h1, Nat.add_sub_of_le (le_of_lt h)]

private lemma list_take_split_succ {α : Type*} (w : List α) {t τ : ℕ} (ht : t < τ) (hlt : t < w.length) :
    w.take τ = (w.take t ++ [w[t]]) ++ (w.drop (t + 1)).take (τ - (t + 1)) := by
  rw [← List.take_succ_eq_append_getElem hlt]
  have h1 : w.take (t + 1) ++ (w.drop (t + 1)).take (τ - (t + 1)) = w.take ((t + 1) + (τ - (t + 1))) := by
    rw [← List.take_add]
  rw [h1, Nat.add_sub_of_le ht]

/-- Deterministic comparison between the original `Y` and resampled `tildeY` trajectories:
identical across `[0, L_macro]`, and bounded by `4 B_macro L`, `4 B_macro L²`, and
`5 B_macro L³` across `[0, L]`. -/
theorem local_vs_tilde_diff {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (Y Y_res : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    let L := macroBlockLen n δ₀ (m.1 + 1)
    let A := patchDFA D.A₀ D.R_fresh Y
    let A_t := patchDFA D.A₀ D.R_fresh (tildeY D Y Y_res mb)
    let w := localWord D Y mb
    (∀ τ ≤ L_macro n,
      detStateAt A D.χ₀ D.S₀ D.U_old w τ = detStateAt A_t D.χ₀ D.S₀ D.U_old w τ ∧
      detRevAt A D.χ₀ D.S₀ D.U_old w τ = detRevAt A_t D.χ₀ D.S₀ D.U_old w τ) ∧
    (∀ τ ≤ L,
      (detStateAt A D.χ₀ D.S₀ D.U_old w τ \ detStateAt A_t D.χ₀ D.S₀ D.U_old w τ).card ≤
        4 * B_macro n * L ∧
      (detStateAt A_t D.χ₀ D.S₀ D.U_old w τ \ detStateAt A D.χ₀ D.S₀ D.U_old w τ).card ≤
        4 * B_macro n * L) ∧
    (∀ τ ≤ L,
      (detRevAt A D.χ₀ D.S₀ D.U_old w τ \ detRevAt A_t D.χ₀ D.S₀ D.U_old w τ).card ≤
        4 * B_macro n * L ^ 2 ∧
      (detRevAt A_t D.χ₀ D.S₀ D.U_old w τ \ detRevAt A D.χ₀ D.S₀ D.U_old w τ).card ≤
        4 * B_macro n * L ^ 2) ∧
    (∀ t < L,
      (freshRemAt A D.χ₀ D.S₀ D.U_old w t).card ≤
        (freshRemAt A_t D.χ₀ D.S₀ D.U_old w t).card + 5 * B_macro n * L ^ 3) ∧
    (∀ τ ≤ L,
      (freshAt A_t D.χ₀ D.S₀ D.U_old w τ).card ≤
        (freshAt A D.χ₀ D.S₀ D.U_old w τ).card + 5 * B_macro n * L ^ 3) ∧
    (∀ τ ≤ L,
      (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ).card ≤
        (freshBirthUold A D.χ₀ D.S₀ D.U_old w τ).card + 5 * B_macro n * L ^ 3) ∧
    (∀ τ ≤ L,
      open Classical in
      ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card ≤
        ((freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card +
          5 * B_macro n * L ^ 3) := by
  classical
  have _ := hadm
  dsimp only
  have hM_spec := localWinners_spec D Y mb
  have hloc_Lm := (localRun_eq_detRun_localWord D Y mb (L_macro n) (Nat.le_add_right _ _)).2
  generalize hw_def : localWord D Y mb = w
  rw [hw_def] at hloc_Lm
  generalize hU_Lm : (localRun D Y mb (L_macro n)).U = U_Lm
  rw [hU_Lm] at hM_spec hloc_Lm
  set L := macroBlockLen n δ₀ (m.1 + 1)
  set A := patchDFA D.A₀ D.R_fresh Y
  set A_t := patchDFA D.A₀ D.R_fresh (tildeY D Y Y_res mb)
  generalize hM_def : localWinners D Y mb = M
  rw [hM_def] at hM_spec
  have hw_len : w.length = L := by rw [← hw_def]; exact localWord_length D Y mb
  have hM_card : M.card ≤ 2 * B_macro n := hM_spec.1
  have hL_ge_Lm : L_macro n ≤ L := Nat.le_add_right _ _
  have hL_ge_110 : 110 ≤ L := by
    have h1 : D_nu ≤ L_macro n := Nat.le_add_left _ _
    have h2 : D_nu = 110 := rfl
    omega
  have hA_fa : A false = A_t false := rfl
  have hA_off : ∀ v, v ∉ M → A true v = A_t true v := by
    intro v hv
    simp only [A, A_t, patchDFA, Bool.true_eq_false, ↓reduceIte]
    split_ifs with hvR
    · have hv' : v ∉ localWinners D Y mb := by rwa [hM_def]
      simp [tildeY, hv']
    · rfl
  have hbo : blueObs A_t D.χ₀ = blueObs A D.χ₀ :=
    (patchDFA_blueObs D (tildeY D Y Y_res mb)).trans (patchDFA_blueObs D Y).symm
  have hrev_Uold : ∀ u ∈ D.U_old, A_t true u = A true u := by
    intro u hu
    have huM : u ∉ M := fun hM =>
      (Finset.mem_filter.mp (hM_spec.2 u hM).1).2.2 hu
    exact (hA_off u huM).symm
  have hsurv_BU := survivesInBU_and_applyWord_congr_revealed hbo hrev_Uold
  have hsurv_B := survivesInBU_and_applyWord_congr_revealed (U := ∅) hbo (fun _ h => by simp at h)
  -- Helper: `(freshAt A_t \ freshAt A).card ≤ 2 B L + 2 B L²` and symmetrically
  have hF_t_A : ∀ s ≤ L,
      (freshAt A_t D.χ₀ D.S₀ D.U_old w s \ freshAt A D.χ₀ D.S₀ D.U_old w s).card ≤
        2 * B_macro n * L + 2 * B_macro n * L ^ 2 := by
    intro s hs
    have h1 := freshAt_sdiff_card_le (A₁ := A_t) (A₂ := A) (χ := D.χ₀) (S₀ := D.S₀) (U₀ := D.U_old)
      (M := M) (w := w) hA_fa.symm (fun v hv => (hA_off v hv).symm) s (hw_len.symm ▸ hs)
    rw [hw_len] at h1
    exact le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right L hM_card) (Nat.mul_le_mul_right (L ^ 2) hM_card))
  have hF_A_t : ∀ s ≤ L,
      (freshAt A D.χ₀ D.S₀ D.U_old w s \ freshAt A_t D.χ₀ D.S₀ D.U_old w s).card ≤
        2 * B_macro n * L + 2 * B_macro n * L ^ 2 := by
    intro s hs
    have h1 := freshAt_sdiff_card_le (A₁ := A) (A₂ := A_t) (χ := D.χ₀) (S₀ := D.S₀) (U₀ := D.U_old)
      (M := M) (w := w) hA_fa hA_off s (hw_len.symm ▸ hs)
    rw [hw_len] at h1
    exact le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right L hM_card) (Nat.mul_le_mul_right (L ^ 2) hM_card))
  -- Helper for (6) and (4): bound `freshBirthUold A_t \ freshBirthUold A`
  have hBU_diff : ∀ τ ≤ L,
      (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ \ freshBirthUold A D.χ₀ D.S₀ D.U_old w τ).card ≤
        2 * B_macro n * L + 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by
    intro τ hτ
    set G1 : Finset (Fin n) := (Finset.range τ).biUnion (fun t =>
      M.image (fun v => applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1))) (A_t true v)))
    set G2 : Finset (Fin n) := (Finset.range τ).biUnion (fun t =>
      (freshAt A_t D.χ₀ D.S₀ D.U_old w t \ freshAt A D.χ₀ D.S₀ D.U_old w t).image
        (fun v => applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1))) (A_t true v)))
    have hsub : freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ \ freshBirthUold A D.χ₀ D.S₀ D.U_old w τ ⊆ G1 ∪ G2 := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      obtain ⟨hz_t, hz_nA⟩ := hz
      simp only [freshBirthUold, Finset.mem_filter] at hz_t
      obtain ⟨_, t, ht_lt, hwt, v, hv_Ft, hsurv_t, hnsurvB_t, happ_t⟩ := hz_t
      rw [Finset.mem_union]
      by_cases hvM : v ∈ M
      · left
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_image.mpr ⟨v, hvM, happ_t⟩⟩
      · by_cases hvF : v ∈ freshAt A D.χ₀ D.S₀ D.U_old w t
        · exfalso
          apply hz_nA
          have hAtv : A_t true v = A true v := (hA_off v hvM).symm
          have hsurv_A : survivesInBU A D.χ₀ D.U_old ((w.drop (t + 1)).take (τ - (t + 1))) (A true v) := by
            rw [← hAtv]; exact (hsurv_BU _ _).1.mp hsurv_t
          have hnsurvB_A : ¬ survivesInBlue A D.χ₀ ((w.drop (t + 1)).take (τ - (t + 1))) (A true v) := by
            rw [← hAtv]; intro h; exact hnsurvB_t ((hsurv_B _ _).1.mpr h)
          have happ_A : applyWord A ((w.drop (t + 1)).take (τ - (t + 1))) (A true v) = z := by
            rw [← hAtv, ← (hsurv_BU _ _).2 hsurv_t, happ_t]
          have hz_S : z ∈ detStateAt A D.χ₀ D.S₀ D.U_old w τ := by
            have hvS : v ∈ detStateAt A D.χ₀ D.S₀ D.U_old w t := (Finset.mem_filter.mp hvF).1
            have ht_w : t < w.length := lt_of_lt_of_le ht_lt (hw_len.symm ▸ hτ)
            have hwt_val : w[t] = true := by
              rw [List.getElem?_eq_getElem ht_w] at hwt; exact Option.some.inj hwt
            have hvS1 : A true v ∈ detStateAt A D.χ₀ D.S₀ D.U_old w (t + 1) := by
              have htake1 : w.take (t + 1) = w.take t ++ [w[t]] := List.take_succ_eq_append_getElem ht_w
              rw [detStateAt, htake1, detRun_append, hwt_val]
              exact Finset.mem_image_of_mem _ hvS
            have htake_τ : w.take τ = w.take (t + 1) ++ (w.drop (t + 1)).take (τ - (t + 1)) := by
              have h := list_take_split_succ w ht_lt ht_w
              rwa [← List.take_succ_eq_append_getElem ht_w] at h
            rw [detStateAt, htake_τ, detRun_append, detRun_fst_eq_image]
            exact Finset.mem_image.mpr ⟨A true v, hvS1, happ_A⟩
          simp only [freshBirthUold, Finset.mem_filter]
          exact ⟨hz_S, t, ht_lt, hwt, v, hvF, hsurv_A, hnsurvB_A, happ_A⟩
        · right
          exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt,
            Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_Ft, hvF⟩, happ_t⟩⟩
    have hG1 : G1.card ≤ 2 * B_macro n * L := by
      calc G1.card
          ≤ ∑ t ∈ Finset.range τ, (M.image (fun v => applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1))) (A_t true v))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.range τ, M.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = τ * M.card := by simp
        _ ≤ L * (2 * B_macro n) := Nat.mul_le_mul hτ hM_card
        _ = 2 * B_macro n * L := by ring
    have hG2 : G2.card ≤ 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by
      calc G2.card
          ≤ ∑ t ∈ Finset.range τ, ((freshAt A_t D.χ₀ D.S₀ D.U_old w t \ freshAt A D.χ₀ D.S₀ D.U_old w t).image
              (fun v => applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1))) (A_t true v))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.range τ, (freshAt A_t D.χ₀ D.S₀ D.U_old w t \ freshAt A D.χ₀ D.S₀ D.U_old w t).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _t ∈ Finset.range τ, (2 * B_macro n * L + 2 * B_macro n * L ^ 2) := by
            apply Finset.sum_le_sum; intro t ht
            exact hF_t_A t (le_trans (le_of_lt (Finset.mem_range.mp ht)) hτ)
        _ = τ * (2 * B_macro n * L + 2 * B_macro n * L ^ 2) := by simp
        _ ≤ L * (2 * B_macro n * L + 2 * B_macro n * L ^ 2) := Nat.mul_le_mul_right _ hτ
        _ = 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by ring
    calc (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ \ freshBirthUold A D.χ₀ D.S₀ D.U_old w τ).card
        ≤ (G1 ∪ G2).card := Finset.card_le_card hsub
      _ ≤ G1.card + G2.card := Finset.card_union_le _ _
      _ ≤ 2 * B_macro n * L + (2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3) := Nat.add_le_add hG1 hG2
      _ = 2 * B_macro n * L + 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by ring
  -- Now prove all 7 conjuncts!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Identical across `[0, L_macro n]`
    intro τ hτ
    have hdet : detRun A_t D.χ₀ D.S₀ D.U_old (w.take τ) = detRun A D.χ₀ D.S₀ D.U_old (w.take τ) := by
      apply detRun_congr_on_U_end hA_fa.symm
      · intro v hv
        have hvM : v ∉ M := fun hM => by
          have hR := (Finset.mem_filter.mp (hM_spec.2 v hM).1).2.1
          rw [hv] at hR; exact Bool.noConfusion hR
        exact (hA_off v hvM).symm
      · intro v hv
        have hU_sub : (detRun A D.χ₀ D.S₀ D.U_old (w.take τ)).2 ⊆
            (detRun A D.χ₀ D.S₀ D.U_old (w.take (L_macro n))).2 := by
          by_cases heq : τ = L_macro n
          · subst heq; exact Finset.Subset.rfl
          · have htake : w.take (L_macro n) = w.take τ ++ (w.drop τ).take (L_macro n - τ) :=
              list_take_split w (Nat.lt_of_le_of_ne hτ heq)
            rw [htake, detRun_append]
            exact detRun_U_subset A D.χ₀ _ _ _
        have hv_Lm : v ∈ U_Lm := by
          rw [hloc_Lm]
          exact hU_sub hv
        have hvM : v ∉ M := fun hM => (hM_spec.2 v hM).2.1 hv_Lm
        exact (hA_off v hvM).symm
    exact ⟨(congrArg Prod.fst hdet).symm, (congrArg Prod.snd hdet).symm⟩
  · -- (2) State difference `≤ 4 B_macro L`
    intro τ hτ
    constructor
    · have h1 := detStateAt_sdiff_card_le (A₁ := A) (A₂ := A_t) (χ := D.χ₀) (S₀ := D.S₀) (U₀ := D.U_old)
        (M := M) (w := w) hA_fa hA_off τ (hw_len.symm ▸ hτ)
      calc _ ≤ M.card * τ := h1
        _ ≤ (2 * B_macro n) * L := Nat.mul_le_mul hM_card hτ
        _ ≤ 4 * B_macro n * L := by nlinarith
    · have h1 := detStateAt_sdiff_card_le (A₁ := A_t) (A₂ := A) (χ := D.χ₀) (S₀ := D.S₀) (U₀ := D.U_old)
        (M := M) (w := w) hA_fa.symm (fun v hv => (hA_off v hv).symm) τ (hw_len.symm ▸ hτ)
      calc _ ≤ M.card * τ := h1
        _ ≤ (2 * B_macro n) * L := Nat.mul_le_mul hM_card hτ
        _ ≤ 4 * B_macro n * L := by nlinarith
  · -- (3) Reveal difference `≤ 4 B_macro L²`
    intro τ hτ
    constructor
    · have h1 := detRevAt_sdiff_card_le (A₁ := A) (A₂ := A_t) (χ := D.χ₀) (S₀ := D.S₀) (U₀ := D.U_old)
        (M := M) (w := w) hA_fa hA_off τ (hw_len.symm ▸ hτ)
      rw [hw_len] at h1
      calc _ ≤ M.card * L * τ := h1
        _ ≤ (2 * B_macro n) * L * L := Nat.mul_le_mul (Nat.mul_le_mul_right L hM_card) hτ
        _ ≤ 4 * B_macro n * L ^ 2 := by nlinarith
    · have h1 := detRevAt_sdiff_card_le (A₁ := A_t) (A₂ := A) (χ := D.χ₀) (S₀ := D.S₀) (U₀ := D.U_old)
        (M := M) (w := w) hA_fa.symm (fun v hv => (hA_off v hv).symm) τ (hw_len.symm ▸ hτ)
      rw [hw_len] at h1
      calc _ ≤ M.card * L * τ := h1
        _ ≤ (2 * B_macro n) * L * L := Nat.mul_le_mul (Nat.mul_le_mul_right L hM_card) hτ
        _ ≤ 4 * B_macro n * L ^ 2 := by nlinarith
  · -- (4) Remainder fresh-Red difference `≤ 5 B_macro L³`
    intro t ht
    have ht_le : t ≤ L := le_of_lt ht
    have hrem_sub : freshRemAt A D.χ₀ D.S₀ D.U_old w t \ freshRemAt A_t D.χ₀ D.S₀ D.U_old w t ⊆
        (freshAt A D.χ₀ D.S₀ D.U_old w t \ freshAt A_t D.χ₀ D.S₀ D.U_old w t) ∪
        ((firstFreshAt A_t D.χ₀ D.S₀ D.U_old w t \ firstFreshAt A D.χ₀ D.S₀ D.U_old w t) ∪
         (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w t \ freshBirthUold A D.χ₀ D.S₀ D.U_old w t)) := by
      intro v hv
      simp only [freshRemAt, Finset.mem_sdiff, Finset.mem_union, not_and, not_or, not_not] at hv ⊢
      rcases hv with ⟨⟨hvF, hnot1, hnotU⟩, h2⟩
      by_cases hvFt : v ∈ freshAt A_t D.χ₀ D.S₀ D.U_old w t
      · right
        by_cases hv1t : v ∈ firstFreshAt A_t D.χ₀ D.S₀ D.U_old w t
        · exact Or.inl ⟨hv1t, hnot1⟩
        · exact Or.inr ⟨h2 hvFt hv1t, hnotU⟩
      · exact Or.inl ⟨hvF, hvFt⟩
    -- Bound `firstFreshAt A_t t \ firstFreshAt A t`
    have hfirst_diff : (firstFreshAt A_t D.χ₀ D.S₀ D.U_old w t \ firstFreshAt A D.χ₀ D.S₀ D.U_old w t).card ≤
        4 * B_macro n * L + 4 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by
      set H0 := freshAt A_t D.χ₀ D.S₀ D.U_old w t \ freshAt A D.χ₀ D.S₀ D.U_old w t
      set H1 := (Finset.range t).biUnion (fun s =>
        M.image (fun u => applyWord A_t ((w.drop (s + 1)).take (t - (s + 1))) (A_t true u)))
      set H2 := (Finset.range t).biUnion (fun s =>
        (freshAt A D.χ₀ D.S₀ D.U_old w s \ freshAt A_t D.χ₀ D.S₀ D.U_old w s).image
          (fun u => applyWord A ((w.drop s).take (t - s)) u))
      have hsub1 : firstFreshAt A_t D.χ₀ D.S₀ D.U_old w t \ firstFreshAt A D.χ₀ D.S₀ D.U_old w t ⊆
          H0 ∪ (H1 ∪ H2) := by
        intro v hv
        rw [Finset.mem_sdiff] at hv
        obtain ⟨hv1t, hnv1A⟩ := hv
        simp only [firstFreshAt, Finset.mem_filter] at hv1t
        obtain ⟨hvFt, x₀, hx₀, happ_t, hno_t⟩ := hv1t
        rw [Finset.mem_union]
        by_cases hvF : v ∈ freshAt A D.χ₀ D.S₀ D.U_old w t
        · right; rw [Finset.mem_union]
          by_cases hhitM : ∃ s < t, w[s]? = some true ∧ applyWord A_t (w.take s) x₀ ∈ M
          · left
            rcases hhitM with ⟨s, hs_lt, hws, huM⟩
            have hs_w : s < w.length := lt_of_lt_of_le hs_lt (hw_len.symm ▸ ht_le)
            have hws_val : w[s] = true := by
              rw [List.getElem?_eq_getElem hs_w] at hws; exact Option.some.inj hws
            have hsplit : w.take t = (w.take s ++ [w[s]]) ++ (w.drop (s + 1)).take (t - (s + 1)) :=
              list_take_split_succ w hs_lt hs_w
            have happ_eq : applyWord A_t ((w.drop (s + 1)).take (t - (s + 1)))
                (A_t true (applyWord A_t (w.take s) x₀)) = v := by
              rw [← happ_t, hsplit, applyWord_append, applyWord_append, hws_val]
              rfl
            exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs_lt,
              Finset.mem_image.mpr ⟨applyWord A_t (w.take s) x₀, huM, happ_eq⟩⟩
          · right
            push Not at hhitM
            have hpath_eq : ∀ r ≤ t, applyWord A_t (w.take r) x₀ = applyWord A (w.take r) x₀ := by
              intro r hr
              induction r with
              | zero => simp [applyWord]
              | succ r ihr =>
                  have hr_lt : r < t := Nat.lt_of_succ_le hr
                  have hr_w : r < w.length := lt_of_lt_of_le hr_lt (hw_len.symm ▸ ht_le)
                  have htake : w.take (r + 1) = w.take r ++ [w[r]] := List.take_succ_eq_append_getElem hr_w
                  rw [htake, applyWord_append, applyWord_append]
                  have hprev := ihr (Nat.le_of_succ_le hr)
                  cases hwr : w[r]
                  · change A_t false (applyWord A_t (w.take r) x₀) = A false (applyWord A (w.take r) x₀)
                    rw [hprev, hA_fa]
                  · have hwr_q : w[r]? = some true := by rw [List.getElem?_eq_getElem hr_w, hwr]
                    have hnotM := hhitM r hr_lt hwr_q
                    change A_t true (applyWord A_t (w.take r) x₀) = A true (applyWord A (w.take r) x₀)
                    rw [← hA_off _ hnotM, hprev]
            have happ_A : applyWord A (w.take t) x₀ = v := (hpath_eq t le_rfl).symm.trans happ_t
            have hfail : ¬ (∀ s < t, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A D.χ₀ D.S₀ D.U_old w s) := by
              intro hall
              apply hnv1A
              simp only [firstFreshAt, Finset.mem_filter]
              exact ⟨hvF, x₀, hx₀, happ_A, hall⟩
            push Not at hfail
            rcases hfail with ⟨s, hs_lt, hws, huF⟩
            have hu_notFt : applyWord A (w.take s) x₀ ∉ freshAt A_t D.χ₀ D.S₀ D.U_old w s := by
              rw [← hpath_eq s (le_of_lt hs_lt)]; exact hno_t s hs_lt hws
            have hsplit : w.take t = w.take s ++ (w.drop s).take (t - s) := list_take_split w hs_lt
            have happ_suf : applyWord A ((w.drop s).take (t - s)) (applyWord A (w.take s) x₀) = v := by
              rw [← applyWord_append, ← hsplit, happ_A]
            exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs_lt,
              Finset.mem_image.mpr ⟨applyWord A (w.take s) x₀, Finset.mem_sdiff.mpr ⟨huF, hu_notFt⟩, happ_suf⟩⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvFt, hvF⟩)
      have hH0 : H0.card ≤ 2 * B_macro n * L + 2 * B_macro n * L ^ 2 := hF_t_A t ht_le
      have hH1 : H1.card ≤ 2 * B_macro n * L := by
        calc H1.card
            ≤ ∑ s ∈ Finset.range t, (M.image (fun u => applyWord A_t ((w.drop (s + 1)).take (t - (s + 1))) (A_t true u))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _s ∈ Finset.range t, M.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = t * M.card := by simp
          _ ≤ L * (2 * B_macro n) := Nat.mul_le_mul ht_le hM_card
          _ = 2 * B_macro n * L := by ring
      have hH2 : H2.card ≤ 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by
        calc H2.card
            ≤ ∑ s ∈ Finset.range t, ((freshAt A D.χ₀ D.S₀ D.U_old w s \ freshAt A_t D.χ₀ D.S₀ D.U_old w s).image
                (fun u => applyWord A ((w.drop s).take (t - s)) u)).card := Finset.card_biUnion_le
          _ ≤ ∑ s ∈ Finset.range t, (freshAt A D.χ₀ D.S₀ D.U_old w s \ freshAt A_t D.χ₀ D.S₀ D.U_old w s).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _s ∈ Finset.range t, (2 * B_macro n * L + 2 * B_macro n * L ^ 2) := by
              apply Finset.sum_le_sum; intro s hs
              exact hF_A_t s (le_trans (le_of_lt (Finset.mem_range.mp hs)) ht_le)
          _ = t * (2 * B_macro n * L + 2 * B_macro n * L ^ 2) := by simp
          _ ≤ L * (2 * B_macro n * L + 2 * B_macro n * L ^ 2) := Nat.mul_le_mul_right _ ht_le
          _ = 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by ring
      calc (firstFreshAt A_t D.χ₀ D.S₀ D.U_old w t \ firstFreshAt A D.χ₀ D.S₀ D.U_old w t).card
          ≤ (H0 ∪ (H1 ∪ H2)).card := Finset.card_le_card hsub1
        _ ≤ H0.card + (H1 ∪ H2).card := Finset.card_union_le _ _
        _ ≤ H0.card + (H1.card + H2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ (2 * B_macro n * L + 2 * B_macro n * L ^ 2) +
              (2 * B_macro n * L + (2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3)) :=
            Nat.add_le_add hH0 (Nat.add_le_add hH1 hH2)
        _ = 4 * B_macro n * L + 4 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by ring
    have hrem_diff : (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ freshRemAt A_t D.χ₀ D.S₀ D.U_old w t).card ≤
        5 * B_macro n * L ^ 3 := by
      have h1 := hF_A_t t ht_le
      have h2 := hBU_diff t ht_le
      have hsum : (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ freshRemAt A_t D.χ₀ D.S₀ D.U_old w t).card ≤
          8 * B_macro n * L + 8 * B_macro n * L ^ 2 + 4 * B_macro n * L ^ 3 := by
        calc (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ freshRemAt A_t D.χ₀ D.S₀ D.U_old w t).card
            ≤ ((freshAt A D.χ₀ D.S₀ D.U_old w t \ freshAt A_t D.χ₀ D.S₀ D.U_old w t) ∪
                ((firstFreshAt A_t D.χ₀ D.S₀ D.U_old w t \ firstFreshAt A D.χ₀ D.S₀ D.U_old w t) ∪
                 (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w t \ freshBirthUold A D.χ₀ D.S₀ D.U_old w t))).card :=
              Finset.card_le_card hrem_sub
          _ ≤ (freshAt A D.χ₀ D.S₀ D.U_old w t \ freshAt A_t D.χ₀ D.S₀ D.U_old w t).card +
                ((firstFreshAt A_t D.χ₀ D.S₀ D.U_old w t \ firstFreshAt A D.χ₀ D.S₀ D.U_old w t).card +
                 (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w t \ freshBirthUold A D.χ₀ D.S₀ D.U_old w t).card) :=
              le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
          _ ≤ (2 * B_macro n * L + 2 * B_macro n * L ^ 2) +
                ((4 * B_macro n * L + 4 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3) +
                 (2 * B_macro n * L + 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3)) :=
              Nat.add_le_add h1 (Nat.add_le_add hfirst_diff h2)
          _ = 8 * B_macro n * L + 8 * B_macro n * L ^ 2 + 4 * B_macro n * L ^ 3 := by ring
      have hpoly : 8 * L + 8 * L ^ 2 ≤ L ^ 3 := by nlinarith
      have hmul : B_macro n * (8 * L + 8 * L ^ 2) ≤ B_macro n * L ^ 3 := Nat.mul_le_mul_left _ hpoly
      linarith
    calc (freshRemAt A D.χ₀ D.S₀ D.U_old w t).card
        ≤ (freshRemAt A D.χ₀ D.S₀ D.U_old w t \ freshRemAt A_t D.χ₀ D.S₀ D.U_old w t).card +
            (freshRemAt A_t D.χ₀ D.S₀ D.U_old w t).card := Finset.card_le_card_sdiff_add_card
      _ ≤ 5 * B_macro n * L ^ 3 + (freshRemAt A_t D.χ₀ D.S₀ D.U_old w t).card :=
            Nat.add_le_add_right hrem_diff _
      _ = (freshRemAt A_t D.χ₀ D.S₀ D.U_old w t).card + 5 * B_macro n * L ^ 3 := Nat.add_comm _ _
  · -- (5) Fresh-Red set `freshAt A_t ≤ freshAt A + 5 B L³`
    intro τ hτ
    have hdiff : (freshAt A_t D.χ₀ D.S₀ D.U_old w τ \ freshAt A D.χ₀ D.S₀ D.U_old w τ).card ≤
        5 * B_macro n * L ^ 3 := by
      have h1 := hF_t_A τ hτ
      have hpoly : 2 * L + 2 * L ^ 2 ≤ 5 * L ^ 3 := by nlinarith
      have hmul : B_macro n * (2 * L + 2 * L ^ 2) ≤ B_macro n * (5 * L ^ 3) := Nat.mul_le_mul_left _ hpoly
      linarith
    calc (freshAt A_t D.χ₀ D.S₀ D.U_old w τ).card
        ≤ (freshAt A_t D.χ₀ D.S₀ D.U_old w τ \ freshAt A D.χ₀ D.S₀ D.U_old w τ).card +
            (freshAt A D.χ₀ D.S₀ D.U_old w τ).card := Finset.card_le_card_sdiff_add_card
      _ ≤ 5 * B_macro n * L ^ 3 + (freshAt A D.χ₀ D.S₀ D.U_old w τ).card := Nat.add_le_add_right hdiff _
      _ = (freshAt A D.χ₀ D.S₀ D.U_old w τ).card + 5 * B_macro n * L ^ 3 := Nat.add_comm _ _
  · -- (6) `freshBirthUold A_t ≤ freshBirthUold A + 5 B L³`
    intro τ hτ
    have hdiff : (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ \ freshBirthUold A D.χ₀ D.S₀ D.U_old w τ).card ≤
        5 * B_macro n * L ^ 3 := by
      have h1 := hBU_diff τ hτ
      have hpoly : 2 * L + 2 * L ^ 2 + 2 * L ^ 3 ≤ 5 * L ^ 3 := by nlinarith
      have hmul : B_macro n * (2 * L + 2 * L ^ 2 + 2 * L ^ 3) ≤ B_macro n * (5 * L ^ 3) :=
        Nat.mul_le_mul_left _ hpoly
      linarith
    calc (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ).card
        ≤ (freshBirthUold A_t D.χ₀ D.S₀ D.U_old w τ \ freshBirthUold A D.χ₀ D.S₀ D.U_old w τ).card +
            (freshBirthUold A D.χ₀ D.S₀ D.U_old w τ).card := Finset.card_le_card_sdiff_add_card
      _ ≤ 5 * B_macro n * L ^ 3 + (freshBirthUold A D.χ₀ D.S₀ D.U_old w τ).card := Nat.add_le_add_right hdiff _
      _ = (freshBirthUold A D.χ₀ D.S₀ D.U_old w τ).card + 5 * B_macro n * L ^ 3 := Nat.add_comm _ _
  · -- (7) `freshBirthBlue A_t ∩ U_old ≤ freshBirthBlue A ∩ U_old + 5 B L³`
    intro τ hτ
    set G1 : Finset (Fin n) := (Finset.range τ).biUnion (fun t =>
      M.image (fun v => applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1))) (A_t true v)))
    set G2 : Finset (Fin n) := (Finset.range τ).biUnion (fun t =>
      (freshAt A_t D.χ₀ D.S₀ D.U_old w t \ freshAt A D.χ₀ D.S₀ D.U_old w t).image
        (fun v => applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1))) (A_t true v)))
    have hsub : (freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old) \
        (freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old) ⊆ G1 ∪ G2 := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      obtain ⟨hz_t, hz_nA⟩ := hz
      simp only [Finset.mem_filter, freshBirthBlue] at hz_t
      obtain ⟨⟨_, t, ht_lt, hwt, v, hv_Ft, hsurv_t, happ_t⟩, hzU⟩ := hz_t
      rw [Finset.mem_union]
      by_cases hvM : v ∈ M
      · left
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_image.mpr ⟨v, hvM, happ_t⟩⟩
      · by_cases hvF : v ∈ freshAt A D.χ₀ D.S₀ D.U_old w t
        · exfalso
          apply hz_nA
          have hAtv : A_t true v = A true v := (hA_off v hvM).symm
          have hsurv_A : survivesInBlue A D.χ₀ ((w.drop (t + 1)).take (τ - (t + 1))) (A true v) := by
            rw [← hAtv]; exact (hsurv_B _ _).1.mp hsurv_t
          have happ_A : applyWord A ((w.drop (t + 1)).take (τ - (t + 1))) (A true v) = z := by
            rw [← hAtv, ← (hsurv_B _ _).2 hsurv_t, happ_t]
          have hz_S : z ∈ detStateAt A D.χ₀ D.S₀ D.U_old w τ := by
            have hvS : v ∈ detStateAt A D.χ₀ D.S₀ D.U_old w t := (Finset.mem_filter.mp hvF).1
            have ht_w : t < w.length := lt_of_lt_of_le ht_lt (hw_len.symm ▸ hτ)
            have hwt_val : w[t] = true := by
              rw [List.getElem?_eq_getElem ht_w] at hwt; exact Option.some.inj hwt
            have hvS1 : A true v ∈ detStateAt A D.χ₀ D.S₀ D.U_old w (t + 1) := by
              have htake1 : w.take (t + 1) = w.take t ++ [w[t]] := List.take_succ_eq_append_getElem ht_w
              rw [detStateAt, htake1, detRun_append, hwt_val]
              exact Finset.mem_image_of_mem _ hvS
            have htake_τ : w.take τ = w.take (t + 1) ++ (w.drop (t + 1)).take (τ - (t + 1)) := by
              have h := list_take_split_succ w ht_lt ht_w
              rwa [← List.take_succ_eq_append_getElem ht_w] at h
            rw [detStateAt, htake_τ, detRun_append, detRun_fst_eq_image]
            exact Finset.mem_image.mpr ⟨A true v, hvS1, happ_A⟩
          simp only [Finset.mem_filter, freshBirthBlue]
          exact ⟨⟨hz_S, t, ht_lt, hwt, v, hvF, hsurv_A, happ_A⟩, hzU⟩
        · right
          exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt,
            Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv_Ft, hvF⟩, happ_t⟩⟩
    have hG1 : G1.card ≤ 2 * B_macro n * L := by
      calc G1.card
          ≤ ∑ t ∈ Finset.range τ, (M.image (fun v => applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1))) (A_t true v))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.range τ, M.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = τ * M.card := by simp
        _ ≤ L * (2 * B_macro n) := Nat.mul_le_mul hτ hM_card
        _ = 2 * B_macro n * L := by ring
    have hG2 : G2.card ≤ 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by
      calc G2.card
          ≤ ∑ t ∈ Finset.range τ, ((freshAt A_t D.χ₀ D.S₀ D.U_old w t \ freshAt A D.χ₀ D.S₀ D.U_old w t).image
              (fun v => applyWord A_t ((w.drop (t + 1)).take (τ - (t + 1))) (A_t true v))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.range τ, (freshAt A_t D.χ₀ D.S₀ D.U_old w t \ freshAt A D.χ₀ D.S₀ D.U_old w t).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _t ∈ Finset.range τ, (2 * B_macro n * L + 2 * B_macro n * L ^ 2) := by
            apply Finset.sum_le_sum; intro t ht
            exact hF_t_A t (le_trans (le_of_lt (Finset.mem_range.mp ht)) hτ)
        _ = τ * (2 * B_macro n * L + 2 * B_macro n * L ^ 2) := by simp
        _ ≤ L * (2 * B_macro n * L + 2 * B_macro n * L ^ 2) := Nat.mul_le_mul_right _ hτ
        _ = 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by ring
    have hdiff : ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old) \
        (freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card ≤
        5 * B_macro n * L ^ 3 := by
      have hpoly : 2 * L + 2 * L ^ 2 + 2 * L ^ 3 ≤ 5 * L ^ 3 := by nlinarith
      have hmul : B_macro n * (2 * L + 2 * L ^ 2 + 2 * L ^ 3) ≤ B_macro n * (5 * L ^ 3) :=
        Nat.mul_le_mul_left _ hpoly
      have h1 : ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old) \
          (freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card ≤
          2 * B_macro n * L + 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by
        calc _ ≤ (G1 ∪ G2).card := Finset.card_le_card hsub
          _ ≤ G1.card + G2.card := Finset.card_union_le _ _
          _ ≤ 2 * B_macro n * L + (2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3) := Nat.add_le_add hG1 hG2
          _ = 2 * B_macro n * L + 2 * B_macro n * L ^ 2 + 2 * B_macro n * L ^ 3 := by ring
      linarith
    calc ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card
        ≤ ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old) \
            (freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card +
            ((freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card :=
          Finset.card_le_card_sdiff_add_card
      _ ≤ 5 * B_macro n * L ^ 3 +
            ((freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card :=
          Nat.add_le_add_right hdiff _
      _ = ((freshBirthBlue A D.χ₀ D.S₀ D.U_old w τ).filter (fun v => v ∈ D.U_old)).card +
            5 * B_macro n * L ^ 3 := Nat.add_comm _ _

end SzykulaAvgReset
