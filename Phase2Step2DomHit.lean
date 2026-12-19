module

public import Phase2Prop64Defs
public import Phase2Step1
public import Phase2Step2Base

@[expose] public section

/-!
# Phase2Step2DomHit: Proposition 6.4 Step 2 — Hit-Step Birth Domination

Proves `step_k_hit_bound` and `birth_subprob_domination_hit` (`2 α² M_ub s_m μ_E`)
using the peeling and Pos-C evaluation infrastructure from `Phase2Step2Base`.
-/

namespace SzykulaAvgReset

open Finset BigOperators Step2

/-- Predicate that a sample `Y' : Fin rm → Fin n` triggers a unique merge hit. -/
private def HitPred {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (dm rm : ℕ)
    (Y' : Fin rm → Fin n) : Prop :=
  mergePairCount A χ dm Y' = 1 ∧
  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A χ u) ∨
     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A χ u))

/-- Predicate that a sample `Y' : Fin rm → Fin n` triggers a unique merge hit with witness `u0`. -/
private def HitU {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (dm rm : ℕ)
    (u0 : Fin dm → Bool) (Y' : Fin rm → Fin n) : Prop :=
  mergePairCount A χ dm Y' = 1 ∧
  ∃ i j : Fin rm, i < j ∧
    ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A χ u0) ∨
     (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A χ u0))

/-- Adaptation of `freshAt` to `(w.take t, detRevAt ... t)`. -/
private lemma freshAt_adapt {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) :
    ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      freshAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t =
      freshAt (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old w₂ t := by
  intro Y₁ Y₂ w₁ w₂ htake hagree
  unfold freshAt detStateAt detRevAt
  rw [← htake]
  have hdet : detRun (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old (w₁.take t) =
      detRun (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old (w₁.take t) := by
    apply detRun_congr_on_U_end
    · rfl
    · intro v hv
      have hnot : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
      simp [patchDFA, hnot]
    · intro v hv
      by_cases hR : v ∈ D.R_fresh
      · simp only [patchDFA, Bool.true_eq_false, ↓reduceIte, hR, ↓reduceDIte]
        exact (hagree ⟨v, hR⟩ hv).symm
      · simp [patchDFA, hR]
  rw [hdet]

/-- On `goodBlueEvent`, the chosen witness word `Classical.choose h.2` equals `u0` iff `HitU u0 Y'`. -/
private lemma hitPred_choose_iff_hitU {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (u0 : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) (Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n) :
    (∃ h : HitPred D.A₀ D.χ₀ (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)) Y',
      Classical.choose h.2 = u0) ↔
    HitU D.A₀ D.χ₀ (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)) u0 Y' := by
  classical
  let dm := dEpoch n δ₀ (m.1 + 1)
  let rm := rEpoch n δ₀ (m.1 + 1)
  have hprops := prunedBlue_props_of_goodBlueEvent D.hblue
    (dEpoch_pos hadm m.isLt) (dEpoch_le_D_max hadm m.isLt)
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨h.1, ?_⟩
    rw [← hu]
    exact Classical.choose_spec h.2
  · intro hu
    have hp : HitPred D.A₀ D.χ₀ dm rm Y' := ⟨hu.1, u0, hu.2⟩
    refine ⟨hp, ?_⟩
    rcases Classical.choose_spec hp.2 with ⟨i1, j1, hij1, he1⟩
    rcases hu.2 with ⟨i2, j2, hij2, he2⟩
    have hmem1 : (i1, j1) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
        p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
        ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.A₀ D.χ₀ dm) ∨
         (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.A₀ D.χ₀ dm))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he1 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
      · exact ⟨hij1, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
      · exact ⟨hij1, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
    have hmem2 : (i2, j2) ∈ Finset.univ.filter (fun p : Fin rm × Fin rm =>
        p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
        ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.A₀ D.χ₀ dm) ∨
         (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.A₀ D.χ₀ dm))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases he2 with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
      · exact ⟨hij2, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
      · exact ⟨hij2, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
    have hcard_le1 : (Finset.univ.filter (fun p : Fin rm × Fin rm =>
        p.1 < p.2 ∧ Y' p.1 ≠ Y' p.2 ∧
        ((Y' p.1 < Y' p.2 ∧ (Y' p.1, Y' p.2) ∈ prunedBlueEdges D.A₀ D.χ₀ dm) ∨
         (Y' p.2 < Y' p.1 ∧ (Y' p.2, Y' p.1) ∈ prunedBlueEdges D.A₀ D.χ₀ dm)))).card ≤ 1 := by
      have h1 := hu.1
      unfold mergePairCount at h1
      exact le_of_eq (by convert h1)
    have heq_p : (i1, j1) = (i2, j2) :=
      Finset.card_le_one.mp hcard_le1 (i1, j1) hmem1 (i2, j2) hmem2
    have hi : i1 = i2 := congrArg Prod.fst heq_p
    have hj : j1 = j2 := congrArg Prod.snd heq_p
    subst hi; subst hj
    rcases he1 with ⟨hlt1, hm1⟩ | ⟨hlt1, hm1⟩ <;> rcases he2 with ⟨hlt2, hm2⟩ | ⟨hlt2, hm2⟩
    · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
        ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm
    · exact absurd hlt2 (not_lt_of_gt hlt1)
    · exact absurd hlt2 (not_lt_of_gt hlt1)
    · exact (hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm1 |>.trans
        ((hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1).choose_spec.2 _ hm2).symm

/-- Integrating the Hit-word tail expectation over i.i.d. uniform `Y' : Fin rm → Fin n` yields
at most `M_ub * (alphaTilt * μ_E)`. -/
private lemma hit_expect_le_M_ub_alpha_mu {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (r d : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (E : Fin n → List Bool → Prop) :
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let rm := rEpoch n δ₀ em
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    (FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n))).expect (fun Y' =>
      if hhit : HitPred D.A₀ D.χ₀ dm rm Y' then
        if (Classical.choose hhit.2) ⟨r - 1, by dsimp only [dm, em]; omega⟩ = true then
          (FinProb.uniform (Ω := Fin n)).expect (fun y =>
            tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
        else 0
      else 0) ≤
    M_ub * (alphaTilt * μ_E) := by
  classical
  intro em dm rm μ_E
  have hr2' : r ≤ dm := hr2
  set P_rm := FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n))
  let g : (Fin dm → Bool) → ℝ := fun u =>
    if u ⟨r - 1, by omega⟩ = true then
      (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r))
    else 0
  have hg_nn : ∀ u, 0 ≤ g u := by
    intro u; dsimp only [g]; split_ifs
    · exact expect_nonneg _ _ fun y => tailExpect_nonneg E d y _
    · exact le_rfl
  have hpoint : ∀ Y' : Fin rm → Fin n,
      (if hhit : HitPred D.A₀ D.χ₀ dm rm Y' then g (Classical.choose hhit.2) else 0) =
      ∑ u : Fin dm → Bool, if HitU D.A₀ D.χ₀ dm rm u Y' then g u else 0 := by
    intro Y'
    by_cases hhit : HitPred D.A₀ D.χ₀ dm rm Y'
    · rw [dif_pos hhit]
      set u0 := Classical.choose hhit.2
      have huniq : ∀ u : Fin dm → Bool, HitU D.A₀ D.χ₀ dm rm u Y' ↔ u = u0 := by
        intro u
        rw [← hitPred_choose_iff_hitU hadm D u Y']
        constructor
        · rintro ⟨h', hu'⟩; exact hu'.symm
        · intro hu'; exact ⟨hhit, hu'.symm⟩
      simp_rw [huniq]
      rw [Finset.sum_ite_eq' Finset.univ u0]
      simp
    · rw [dif_neg hhit]
      symm
      apply Finset.sum_eq_zero
      intro u _
      have hnu : ¬ HitU D.A₀ D.χ₀ dm rm u Y' := by
        intro hu; exact hhit ⟨hu.1, u, hu.2⟩
      simp [hnu]
  change P_rm.expect (fun Y' => if hhit : HitPred D.A₀ D.χ₀ dm rm Y' then g (Classical.choose hhit.2) else 0) ≤ _
  simp_rw [hpoint]
  rw [FinProb.expect_sum]
  have hterm : ∀ u : Fin dm → Bool,
      P_rm.expect (fun Y' => if HitU D.A₀ D.χ₀ dm rm u Y' then g u else 0) =
      qMerge D.A₀ D.χ₀ rm u * g u := by
    intro u
    have h1 : ∀ Y', (if HitU D.A₀ D.χ₀ dm rm u Y' then g u else 0) =
        g u * (if HitU D.A₀ D.χ₀ dm rm u Y' then (1 : ℝ) else 0) := by
      intro Y'; split_ifs <;> ring
    simp_rw [h1]
    rw [FinProb.expect_const_mul, mul_comm]
    congr 1
    unfold qMerge FinProb.prob FinProb.expect HitU P_rm
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> rfl
  simp_rw [hterm]
  have h61 := lemma6_1_merge_rate D.hblue (dEpoch_pos hadm m.isLt) (dEpoch_le_D_max hadm m.isLt)
    (le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)) (dEpoch_beta_bounds hadm m.isLt)
  calc ∑ u : Fin dm → Bool, qMerge D.A₀ D.χ₀ rm u * g u
      ≤ ∑ u : Fin dm → Bool, (M_ub * wordProbAlpha alphaTilt (List.ofFn u)) * g u := by
        apply Finset.sum_le_sum; intro u _
        exact mul_le_mul_of_nonneg_right (h61.1 u) (hg_nn u)
    _ = M_ub * ∑ u : Fin dm → Bool,
          (if u ⟨r - 1, by omega⟩ = true then
            wordProbAlpha alphaTilt (List.ofFn u) *
              (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r))
          else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        dsimp only [g]; split_ifs <;> ring
    _ = M_ub * (alphaTilt * μ_E) := by
        rw [wordDist_sum_bit_tailExpect dm r d hr1 hr2' E]

/-- Local step-`k` Hit-step bound (Pos C, `1 ≤ r ≤ dm`): at fixed `(S_k, U_k, w_pre, Y_bg)`,
the Hit-step birth expectation is at most `2 α² M_ub s_m μ_E`. -/
private lemma step_k_hit_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k r t τ : ℕ) (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (E : Fin n → List Bool → Prop)
    (S_k U_k : Finset (Fin n)) (w_pre : List Bool) (Y_bg : D.R_fresh → Fin n)
    (hUk : D.U_old ⊆ U_k)
    (hw_pre : w_pre.length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))
    (hdet_k : detRun (patchDFA D.A₀ D.R_fresh Y_bg) D.χ₀ D.S₀ D.U_old w_pre = (S_k, U_k)) :
    let d := τ - (t + 1)
    let em := m.1 + 1
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_k} => FinProb.uniform (Ω := Fin n))
    let P_sa := stepAuxProb n δ₀ em
    let P_suf := FinProb.pi (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
    open Classical in
    P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
      let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
        (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
          E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0))) ≤
      2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E := by
  classical
  intro d em μ_E P_Y P_sa P_suf
  set dm := dEpoch n δ₀ em
  set rm := rEpoch n δ₀ em
  set F := freshRedSet D.χ₀ S_k U_k
  have hμ_nn : 0 ≤ μ_E :=
    expect_nonneg _ _ fun y => expect_nonneg _ _ fun u => by split_ifs <;> norm_num
  have hs_nn : 0 ≤ sEpoch n δ₀ em := by unfold sEpoch; have hδ := hadm.2.1; positivity
  have hM_nn : 0 ≤ M_ub := by unfold M_ub; norm_num
  have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
  have hRHS_nn : 0 ≤ 2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E := by positivity
  by_cases hgood_cond : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card
  · -- Good step: split `Y_rem` into `yd` on `U1 \ U_k` and `yr` on `∉ U1`
    set U1 : Finset (Fin n) := U_k ∪ S_k.filter (fun v => D.χ₀ v = false)
    have hU_sub : U_k ⊆ U1 := Finset.subset_union_left
    have hU1_old : D.U_old ⊆ U1 := Finset.Subset.trans hUk hU_sub
    let F' : Fin rm → Fin n := firstKFinset F rm hgood_cond.2
    have hF'_inj : Function.Injective F' := firstKFinset_injective F rm hgood_cond.2
    have hF'_mem : ∀ i, F' i ∈ D.R_fresh ∧ F' i ∉ U_k ∧ F' i ∈ U1 := by
      intro i
      have hmem := firstKFinset_mem F rm hgood_cond.2 i
      simp only [F, freshRedSet, Finset.mem_filter] at hmem
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.1, fun hu => hmem.2.2 (hUk hu)⟩,
        hmem.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1⟩)⟩
    obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
      pi_uniform_split_pred (α := {v : D.R_fresh // v.1 ∉ U_k}) (n := n) (fun v => v.1.1 ∈ U1)
    let P_d := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∈ U1} =>
      FinProb.uniform (Ω := Fin n))
    let P_r := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} =>
      FinProb.uniform (Ω := Fin n))
    let eRest : {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} ≃ {v : D.R_fresh // v.1 ∉ U1} :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU_sub h)⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eFun : ({v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} → Fin n) ≃
        ({v : D.R_fresh // v.1 ∉ U1} → Fin n) :=
      Equiv.arrowCongr eRest (Equiv.refl (Fin n))
    let idxF' : Fin rm → {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∈ U1} :=
      fun i => ⟨⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩, (hF'_mem i).2.2⟩
    have hidxF'_inj : Function.Injective idxF' := by
      intro i j hij
      exact hF'_inj (congrArg (fun x => x.1.1.1) hij)
    -- Rewrite `P_Y.expect` as `P_d.expect (fun yd => P_r.expect (fun yr => ...))`
    have hsplit_Y : ∀ f : ({v : D.R_fresh // v.1 ∉ U_k} → Fin n) → ℝ,
        P_Y.expect f = P_d.expect (fun yd => P_r.expect (fun yr => f (eU.symm (yd, yr)))) := by
      intro f
      unfold FinProb.expect
      rw [← Equiv.sum_comp eU.symm]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro yd _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro yr _
      rw [heUw (eU.symm (yd, yr)), eU.apply_symm_apply]
      ring
    rw [hsplit_Y]
    -- Bound the inner `P_r.expect (fun yr => P_sa.expect ...)` for each fixed `yd`
    have hinner_le : ∀ yd : {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∈ U1} → Fin n,
        P_r.expect (fun yr => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
          let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
          let r_k := localOneStep D A sa_k S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
          if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
            (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
              E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0))) ≤
        alphaTilt * ((2 * sEpoch n δ₀ em) *
          (if hhit : HitPred D.A₀ D.χ₀ dm rm (fun i => yd (idxF' i)) then
            if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
              (FinProb.uniform (Ω := Fin n)).expect (fun y =>
                tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
            else 0
          else 0)) := by
      intro yd
      set Y' : Fin rm → Fin n := fun i => yd (idxF' i)
      let Y_bg1 : D.R_fresh → Fin n := fun v =>
        if hv : v.1 ∉ U_k then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
      set w_pre1 : List Bool := w_pre ++ [true]
      set S1 : Finset (Fin n) := S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)
      have hY_eq : ∀ yr, overrideY U_k Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
        intro yr; funext v
        by_cases hv : v.1 ∉ U_k
        · by_cases hv1 : v.1 ∈ U1
          · simp only [overrideY, hv, ↓reduceDIte, hv1, Y_bg1, not_true_eq_false]
            exact heU1 yd yr ⟨v, hv⟩ hv1
          · simp only [overrideY, hv, hv1, eFun, Equiv.arrowCongr_apply, eRest]
            exact heU2 yd yr ⟨v, hv⟩ hv1
        · have hv1 : v.1 ∈ U1 := hU_sub (by push_neg at hv; exact hv)
          simp [overrideY, hv, hv1, Y_bg1]
      have hdet1 : detRun (patchDFA D.A₀ D.R_fresh Y_bg1) D.χ₀ D.S₀ D.U_old w_pre1 = (S1, U1) := by
        have hpre_eq : detRun (patchDFA D.A₀ D.R_fresh Y_bg1) D.χ₀ D.S₀ D.U_old w_pre = (S_k, U_k) := by
          rw [← hdet_k]
          apply detRun_congr_on_U_end
          · rfl
          · intro v hv
            have hnot : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
            simp [patchDFA, hnot]
          · intro v hv
            have hvUk : v ∈ U_k := by rw [hdet_k] at hv; exact hv
            by_cases hR : v ∈ D.R_fresh
            · simp [patchDFA, hR, Y_bg1, hvUk]
            · simp [patchDFA, hR]
        rw [detRun_append, hpre_eq]
        rfl
      have hstep_sim : ∀ yr (sa_k : StepAux n δ₀ em),
          let Y_full := overrideY U_k Y_bg (eU.symm (yd, yr))
          let A := patchDFA D.A₀ D.R_fresh Y_full
          let r_k := localOneStep D A sa_k S_k U_k
          (r_k.2.2.2.Nonempty ↔ sa_k.1 = true ∧ HitPred D.A₀ D.χ₀ dm rm Y') ∧
          (∀ hhit : HitPred D.A₀ D.χ₀ dm rm Y', sa_k.1 = true →
            r_k.2.2.1 = Classical.choose hhit.2 ∧
            (r_k.1, r_k.2.1) = detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn (Classical.choose hhit.2))) := by
        intro yr sa_k
        set Y_full := overrideY U_k Y_bg (eU.symm (yd, yr))
        set A := patchDFA D.A₀ D.R_fresh Y_full
        have hboA : blueObs A D.χ₀ = blueObs D.A₀ D.χ₀ := patchDFA_blueObs D Y_full
        have hbgA := blueGraph_congr_blueObs hboA
        have hYA : (fun i : Fin rm => A true (F' i)) = Y' := by
          funext i
          simp only [A, patchDFA, Bool.true_eq_false, ↓reduceIte, (hF'_mem i).1, ↓reduceDIte,
            Y_full, overrideY, (hF'_mem i).2.1]
          exact heU1 yd yr ⟨⟨F' i, (hF'_mem i).1⟩, (hF'_mem i).2.1⟩ (hF'_mem i).2.2
        have hYA_pt : ∀ i : Fin rm, A true (F' i) = Y' i := fun i => congrFun hYA i
        have hhit_iff_A : ∀ (hcard : rm ≤ F.card),
            (mergePairCount A D.χ₀ dm (fun i => A true (firstKFinset F rm hcard i)) = 1 ∧
              ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                ((A true (firstKFinset F rm hcard i) < A true (firstKFinset F rm hcard j) ∧
                  (A true (firstKFinset F rm hcard i), A true (firstKFinset F rm hcard j)) ∈ minLexCell A D.χ₀ u) ∨
                 (A true (firstKFinset F rm hcard j) < A true (firstKFinset F rm hcard i) ∧
                  (A true (firstKFinset F rm hcard j), A true (firstKFinset F rm hcard i)) ∈ minLexCell A D.χ₀ u))) ↔
            HitPred D.A₀ D.χ₀ dm rm Y' := by
          intro hcard
          have hF'_eq : firstKFinset F rm hcard = F' := rfl
          unfold HitPred
          rw [hF'_eq, hYA, hbgA.2.2.2.2.1]
          simp_rw [hYA_pt, hbgA.2.2.2.1]
        constructor
        · unfold localOneStep; dsimp only
          by_cases hc : sa_k.1 = true
          · have hgoodA : goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧
                sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card ∧ sa_k.1 = true :=
              ⟨(hbgA.2.2.2.2.2 (D_max n δ₀)).mpr D.hblue, hgood_cond.1, hgood_cond.2, hc⟩
            rw [dif_pos hgoodA]
            by_cases hhit : HitPred D.A₀ D.χ₀ dm rm Y'
            · rw [dif_pos ((hhit_iff_A hgoodA.2.2.1).mpr hhit)]
              simp [hc, hhit]
            · rw [dif_neg (mt (hhit_iff_A hgoodA.2.2.1).mp hhit)]
              simp [hc, hhit]
          · have hngoodA : ¬ (goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧
                sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card ∧ sa_k.1 = true) :=
              fun h => hc h.2.2.2
            rw [dif_neg hngoodA]
            simp [hc]
        · intro hhit hc
          have hgoodA : goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧
              sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card ∧ sa_k.1 = true :=
            ⟨(hbgA.2.2.2.2.2 (D_max n δ₀)).mpr D.hblue, hgood_cond.1, hgood_cond.2, hc⟩
          have hhitA := (hhit_iff_A hgoodA.2.2.1).mpr hhit
          have hu_eq : (localOneStep D A sa_k S_k U_k).2.2.1 = Classical.choose hhit.2 := by
            unfold localOneStep; dsimp only
            rw [dif_pos hgoodA, dif_pos hhitA]; dsimp only
            have hF'_eq : firstKFinset F rm hgoodA.2.2.1 = F' := rfl
            have hpred_eq :
                (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                  ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                    (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
                   (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
                    (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u))) =
                (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                  ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell D.A₀ D.χ₀ u) ∨
                   (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell D.A₀ D.χ₀ u))) := by
              funext u
              exact propext (by rw [hF'_eq]; simp_rw [hYA_pt, hbgA.2.2.2.1])
            have hcc : ∀ (P₁ P₂ : (Fin dm → Bool) → Prop) (hP : P₁ = P₂)
                (h₁ : ∃ u, P₁ u) (h₂ : ∃ u, P₂ u), Classical.choose h₁ = Classical.choose h₂ := by
              intro P₁ P₂ hP h₁ h₂; subst hP; rfl
            exact hcc _ _ hpred_eq hhitA.2 hhit.2
          refine ⟨hu_eq, ?_⟩
          have hspec1 := (localOneStep_winners_spec D A sa_k S_k U_k hUk).1
          rw [hspec1, hc, hu_eq]
          have hpre_A : detRun A D.χ₀ D.S₀ D.U_old w_pre = (S_k, U_k) := by
            rw [← hdet_k]
            apply detRun_congr_on_U_end
            · rfl
            · intro v hv
              have hnot : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
              simp [A, patchDFA, hnot]
            · intro v hv
              have hvUk : v ∈ U_k := by rw [hdet_k] at hv; exact hv
              by_cases hR : v ∈ D.R_fresh
              · simp [A, patchDFA, hR, Y_full, overrideY, hvUk]
              · simp [A, patchDFA, hR]
          rw [show w_pre1 ++ List.ofFn (Classical.choose hhit.2) =
              w_pre ++ (true :: List.ofFn (Classical.choose hhit.2)) by simp [w_pre1],
            detRun_append, hpre_A]
      -- Case split on whether `HitPred Y'` holds and `u_k[r-1] = true`
      by_cases hhit : HitPred D.A₀ D.χ₀ dm rm Y'
      · rw [dif_pos hhit]
        set u_k := Classical.choose hhit.2
        by_cases hu_r : u_k ⟨r - 1, by omega⟩ = true
        · rw [if_pos hu_r]
          -- Evaluate `P_sa` first: only `sa_k.1 = true` contributes, independent of `sa_k.2`
          have hpeel_sa : ∀ yr,
              P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
                let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
                let r_k := localOneStep D A sa_k S_k U_k
                let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
                let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
                if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                  (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                    E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
                else 0)) =
              alphaTilt * P_suf.expect (fun st_suf =>
                let Y := overrideY U1 Y_bg1 (eFun yr)
                let A := patchDFA D.A₀ D.R_fresh Y
                let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)
                let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
                (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                  E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)) := by
            intro yr
            set c_val : ℝ := P_suf.expect (fun st_suf =>
              let Y := overrideY U1 Y_bg1 (eFun yr)
              let A := patchDFA D.A₀ D.R_fresh Y
              let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)
              let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
              (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ))
            have hsa_eq : ∀ sa_k : StepAux n δ₀ em,
                P_suf.expect (fun st_suf =>
                  let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
                  let r_k := localOneStep D A sa_k S_k U_k
                  let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
                  let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
                  if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                    (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                      E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
                  else 0) =
                if sa_k.1 = true then c_val else 0 := by
              intro sa_k
              obtain ⟨hne_iff, hhit_eq⟩ := hstep_sim yr sa_k
              by_cases hc : sa_k.1 = true
              · rw [if_pos hc]
                obtain ⟨hu_eq, hdet_eq⟩ := hhit_eq hhit hc
                have hne : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty :=
                  hne_iff.mpr ⟨hc, hhit⟩
                dsimp only [c_val]
                congr 1; funext st_suf
                have hA_eq : patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))) =
                    patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr)) := by
                  rw [hY_eq yr]
                have hrk1 : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1 =
                    (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)).1 := by
                  rw [← hA_eq]; exact congrArg Prod.fst hdet_eq
                have hrk2 : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1 =
                    (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)).2 := by
                  rw [← hA_eq]; exact congrArg Prod.snd hdet_eq
                have hw_eq : w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                    (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1) =
                    w_pre1 ++ (List.ofFn u_k ++ (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
                      (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)).1
                      (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)).2).2.2.1) := by
                  rw [hc, hu_eq, hrk1, hrk2, hA_eq]
                  simp [w_pre1, List.append_assoc, u_k]
                have hwt : (w_pre1 ++ (List.ofFn u_k ++ (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
                      (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)).1
                      (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)).2).2.2.1))[t]? = some true := by
                  have hlen1 : w_pre1.length = L_macro n + k * (1 + dm) + 1 := by simp [w_pre1, hw_pre]
                  rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by simp only [List.length_ofFn]; omega)]
                  have hlt : t - w_pre1.length < (List.ofFn u_k).length := by simp only [List.length_ofFn]; omega
                  rw [List.getElem?_eq_getElem hlt, List.getElem_ofFn]
                  have hidx : (⟨t - w_pre1.length, by omega⟩ : Fin dm) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hidx, hu_r]
                rw [hw_eq, if_pos ⟨hne, hwt⟩, hA_eq]
              · rw [if_neg hc]
                have hnne : ¬ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty :=
                  fun h => hc (hne_iff.mp h).1
                have h0 : ∀ st_suf, (if (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty ∧
                    (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1))[t]? = some true then
                    (((freshAt (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) D.χ₀ D.S₀ D.U_old
                      (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                        (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                          (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                          (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1)) t).filter
                      (fun v => E (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))) true v)
                        (((w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                          (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                            (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                            (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1)).drop (t + 1)).take d))).card : ℝ)
                  else 0) = 0 := fun _ => by simp [hnne]
                simp_rw [h0]; exact FinProb.expect_const _ 0
            simp_rw [hsa_eq]
            let P_us := (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
              (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
            change ((FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).prod P_us).expect
              (fun sa_k => if sa_k.1 = true then c_val else 0) = alphaTilt * c_val
            unfold FinProb.expect FinProb.prod
            rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_zero,
              Finset.sum_const_zero, add_zero]
            simp only [FinProb.bernoulli, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
            rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
          simp_rw [hpeel_sa]
          rw [FinProb.expect_const_mul]
          apply mul_le_mul_of_nonneg_left _ hα_nn
          -- Change variables `yr ↦ eFun yr` and apply `posC_fixed_u_eval`
          set P_Y1 := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))
          have hchange_r : ∀ g : ({v : D.R_fresh // v.1 ∉ U1} → Fin n) → ℝ,
              P_r.expect (fun yr => g (eFun yr)) = P_Y1.expect g := by
            intro g
            unfold FinProb.expect
            refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => eFun.injective h)
              (fun y1 _ => ⟨eFun.symm y1, Finset.mem_univ _, eFun.apply_symm_apply y1⟩) ?_
            intro yr _
            congr 1
            have hcard : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} =
                Fintype.card {v : D.R_fresh // v.1 ∉ U1} := Fintype.card_congr eRest
            simp [P_r, P_Y1, FinProb.pi, FinProb.uniform, hcard]
          rw [hchange_r (fun Y_rem1 => P_suf.expect (fun st_suf =>
            let Y := overrideY U1 Y_bg1 Y_rem1
            let A := patchDFA D.A₀ D.R_fresh Y
            let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)
            let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
            (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
              E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)))]
          have hw_pre1 : w_pre1.length = L_macro n + k * (1 + dm) + 1 := by simp [w_pre1, hw_pre]
          have hsub_u : ∀ (S_t U_t : Finset (Fin n)) (Y_bg_t : D.R_fresh → Fin n),
              D.U_old ⊆ U_t →
              detRun (patchDFA D.A₀ D.R_fresh Y_bg_t) D.χ₀ D.S₀ D.U_old (w_pre1 ++ (List.ofFn u_k).take (r - 1)) = (S_t, U_t) →
              freshAt (patchDFA D.A₀ D.R_fresh Y_bg_t) D.χ₀ D.S₀ D.U_old (w_pre1 ++ (List.ofFn u_k).take (r - 1)) t ⊆
                freshRedSet D.χ₀ S_t U_t := by
            intro S_t U_t Y_bg_t _ hdet_t
            have hlen : (w_pre1 ++ (List.ofFn u_k).take (r - 1)).length = t := by
              rw [List.length_append, hw_pre1, List.length_take, List.length_ofFn]; omega
            unfold freshAt detStateAt detRevAt
            rw [List.take_of_length_le (le_of_eq hlen), hdet_t]
          have hposC := posC_fixed_u_eval hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
            (fun A w t => freshAt A D.χ₀ D.S₀ D.U_old w t) (freshAt_adapt D t)
            E S1 U1 w_pre1 Y_bg1 hU1_old hw_pre1 hdet1 u_k hu_r hsub_u
          rw [hposC]
          apply mul_le_mul_of_nonneg_right
          · calc P_Y1.expect (fun Y_rem1 =>
                  ((freshAt (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 Y_rem1)) D.χ₀ D.S₀ D.U_old
                    (w_pre1 ++ (List.ofFn u_k).take (r - 1)) t).card : ℝ))
                ≤ P_Y1.expect (fun _ => (2 * sEpoch n δ₀ em)) := by
                  apply FinProb.expect_mono
                  intro Y_rem1
                  have hcard_le : (freshAt (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 Y_rem1))
                      D.χ₀ D.S₀ D.U_old (w_pre1 ++ (List.ofFn u_k).take (r - 1)) t).card ≤ D.S₀.card := by
                    calc (freshAt _ D.χ₀ D.S₀ D.U_old _ t).card
                        ≤ (detStateAt _ D.χ₀ D.S₀ D.U_old _ t).card := Finset.card_le_card (Finset.filter_subset _ _)
                      _ ≤ D.S₀.card := detRun_S_card_le _ _ _ _ _
                  exact le_trans (Nat.cast_le.mpr hcard_le) D.hS0
              _ = 2 * sEpoch n δ₀ em := FinProb.expect_const _ _
          · exact expect_nonneg _ _ fun y => tailExpect_nonneg E d y _
        · rw [if_neg hu_r]
          have h0 : ∀ yr, P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
              let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
              let r_k := localOneStep D A sa_k S_k U_k
              let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
              let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
              if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                  E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
              else 0)) = 0 := by
            intro yr
            have h0sa : ∀ sa_k, P_suf.expect (fun st_suf =>
                let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
                let r_k := localOneStep D A sa_k S_k U_k
                let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
                let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
                if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                  (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                    E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
                else 0) = 0 := by
              intro sa_k
              obtain ⟨hne_iff, hhit_eq⟩ := hstep_sim yr sa_k
              have h0st : ∀ st_suf,
                  let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
                  let r_k := localOneStep D A sa_k S_k U_k
                  let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
                  let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
                  (if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                    (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                      E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
                  else 0) = 0 := by
                intro st_suf
                by_cases hc : sa_k.1 = true
                · obtain ⟨hu_eq, _⟩ := hhit_eq hhit hc
                  have hu_eq' : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1 = u_k := hu_eq
                  have hwt_ne : (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1))[t]? ≠ some true := by
                    rw [hu_eq']
                    set suf_w := (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1
                    rw [show w_pre ++ ((sa_k.1 :: List.ofFn u_k) ++ suf_w) =
                        (w_pre ++ [sa_k.1]) ++ (List.ofFn u_k ++ suf_w) by simp [List.append_assoc]]
                    have hlen1 : (w_pre ++ [sa_k.1]).length = L_macro n + k * (1 + dm) + 1 := by simp [hw_pre]
                    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by simp only [List.length_ofFn]; omega)]
                    have hlt : t - (w_pre ++ [sa_k.1]).length < (List.ofFn u_k).length := by simp only [List.length_ofFn]; omega
                    rw [List.getElem?_eq_getElem hlt, List.getElem_ofFn]
                    have hidx : (⟨t - (w_pre ++ [sa_k.1]).length, by omega⟩ : Fin dm) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [hidx]; intro h; exact hu_r (Option.some.inj h)
                  exact if_neg (fun h => hwt_ne h.2)
                · have hnne : ¬ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty :=
                    fun h => hc (hne_iff.mp h).1
                  simp [hnne]
              simp_rw [h0st]; exact FinProb.expect_const _ 0
            simp_rw [h0sa]; exact FinProb.expect_const _ 0
          simp_rw [h0]; rw [FinProb.expect_const]; simp
      · rw [dif_neg hhit]
        have h0 : ∀ yr, P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
            let r_k := localOneStep D A sa_k S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
            if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
              (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
            else 0)) = 0 := by
          intro yr
          have h0sa : ∀ sa_k, P_suf.expect (fun st_suf =>
              let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
              let r_k := localOneStep D A sa_k S_k U_k
              let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
              let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
              if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
                (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                  E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
              else 0) = 0 := by
            intro sa_k
            have hnne : ¬ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty :=
              fun h => hhit ((hstep_sim yr sa_k).1.mp h).2
            have h0st : ∀ st_suf, (if (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.2.Nonempty ∧
                (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                  (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                    (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1))[t]? = some true then
                (((freshAt (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) D.χ₀ D.S₀ D.U_old
                  (w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                    (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                      (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1)) t).filter
                  (fun v => E (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))) true v)
                    (((w_pre ++ ((sa_k.1 :: List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.2.1) ++
                      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).1
                        (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) sa_k S_k U_k).2.1).2.2.1)).drop (t + 1)).take d))).card : ℝ)
              else 0) = 0 := fun _ => by simp [hnne]
            simp_rw [h0st]; exact FinProb.expect_const _ 0
          simp_rw [h0sa]; exact FinProb.expect_const _ 0
        simp_rw [h0]; rw [FinProb.expect_const]; simp
    -- Integrate over `yd` via `pi_uniform_expect_injective_marginal` and `hit_expect_le_M_ub_alpha_mu`
    calc P_d.expect (fun yd => P_r.expect (fun yr => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
            let r_k := localOneStep D A sa_k S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
            if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
              (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
                E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
            else 0))))
        ≤ P_d.expect (fun yd => alphaTilt * ((2 * sEpoch n δ₀ em) *
            (if hhit : HitPred D.A₀ D.χ₀ dm rm (fun i => yd (idxF' i)) then
              if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
                (FinProb.uniform (Ω := Fin n)).expect (fun y =>
                  tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
              else 0
            else 0))) := FinProb.expect_mono _ hinner_le
      _ = alphaTilt * ((2 * sEpoch n δ₀ em) *
            P_d.expect (fun yd =>
              if hhit : HitPred D.A₀ D.χ₀ dm rm (fun i => yd (idxF' i)) then
                if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
                  (FinProb.uniform (Ω := Fin n)).expect (fun y =>
                    tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
                else 0
              else 0)) := by
          rw [FinProb.expect_const_mul, FinProb.expect_const_mul]
      _ = alphaTilt * ((2 * sEpoch n δ₀ em) *
            (FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n))).expect (fun Y' =>
              if hhit : HitPred D.A₀ D.χ₀ dm rm Y' then
                if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
                  (FinProb.uniform (Ω := Fin n)).expect (fun y =>
                    tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
                else 0
              else 0)) := by
          congr 2
          exact pi_uniform_expect_injective_marginal idxF' hidxF'_inj (fun Y' =>
            if hhit : HitPred D.A₀ D.χ₀ dm rm Y' then
              if (Classical.choose hhit.2) ⟨r - 1, by omega⟩ = true then
                (FinProb.uniform (Ω := Fin n)).expect (fun y =>
                  tailExpect E d y ((List.ofFn (Classical.choose hhit.2)).drop r))
              else 0
            else 0)
      _ ≤ alphaTilt * ((2 * sEpoch n δ₀ em) * (M_ub * (alphaTilt * μ_E))) := by
          apply mul_le_mul_of_nonneg_left _ hα_nn
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hit_expect_le_M_ub_alpha_mu hadm D r d hr1 hr2 E
      _ = 2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E := by ring
  · -- Not a good step: `localOneStep` always returns `∅` winners, so integrand is `0`
    have h0 : ∀ Y_rem sa_k st_suf,
        let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
        let r_k := localOneStep D A sa_k S_k U_k
        let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
        let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
        (if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
          (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
            E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
        else 0) = 0 := by
      intro Y_rem sa_k st_suf
      have hnne : ¬ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) sa_k S_k U_k).2.2.2.Nonempty := by
        unfold localOneStep; dsimp only
        have hng : ¬ (goodBlueEvent n (D_max n δ₀) (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ ∧
            sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card ∧ sa_k.1 = true) :=
          fun h => hgood_cond ⟨h.2.1, h.2.2.1⟩
        rw [dif_neg hng]; simp
      simp [hnne]
    simp_rw [h0]
    simp only [FinProb.expect_const]
    exact hRHS_nn

/-- Pointwise identification of the Hit-step integrand with the step-`k` split observable `H₁`. -/
private lemma birth_hit_lhs_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t d k r : ℕ)
    (hpad : ¬ t < L_macro n)
    (hk_def : k = (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)))
    (hr_def : r = (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)))
    (hk : k < B_macro n) (hr0 : r ≠ 0)
    (E : Fin n → List Bool → Prop)
    (z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1))
    (w_pad : List Bool) (hw_pad : w_pad = List.ofFn z.2.1) :
    let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := m.1 + 1) hk).choose
    let A := patchDFA D.A₀ D.R_fresh z.1
    let r_pad := detRun A D.χ₀ D.S₀ D.U_old w_pad
    let p := eSt z.2.2
    let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
    let r_k := localOneStep D A p.2.1 r_pre.1 r_pre.2.1
    let r_suf := stepsRun D A (B_macro n - k - 1) p.2.2 r_k.1 r_k.2.1
    let w_full := (w_pad ++ r_pre.2.2.1) ++ ((p.2.1.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
    open Classical in
    (if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
      (((freshAt A D.χ₀ D.S₀ D.U_old (localWord D z.1 z.2) t).filter (fun v =>
        E (A true v) (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
    else 0) =
    if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
      (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
        E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
    else 0 := by
  classical
  intro eSt A r_pad p r_pre r_k r_suf w_full
  have heSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := m.1 + 1) hk).choose_spec
  have hp1 : p.1 = fun i : Fin k => z.2.2 ⟨i.1, Nat.lt_trans i.isLt hk⟩ :=
    funext fun i => heSt.1 z.2.2 i
  have hp21 : p.2.1 = z.2.2 ⟨k, hk⟩ := heSt.2.1 z.2.2
  have hp22 : p.2.2 = fun j : Fin (B_macro n - k - 1) => z.2.2 ⟨k + 1 + j.1, by omega⟩ :=
    funext fun j => heSt.2.2.1 z.2.2 j
  have hsplit := (stepsRun_split_at_k D A k hk z.2.2 r_pad.1 r_pad.2).1
  have hw_full_eq : localWord D z.1 z.2 = w_full := by
    unfold localWord localWordAndWinners
    dsimp only
    rw [← hw_pad]
    change w_pad ++ (stepsRun D A (B_macro n) z.2.2 r_pad.1 r_pad.2).2.2.1 = w_full
    rw [hsplit]
    simp only [w_full, r_pre, r_k, r_suf, hp1, hp21, hp22, List.append_assoc]
  have hhit_iff : isHitStepAt D z.1 z.2 t ↔ r_k.2.2.2.Nonempty := by
    unfold isHitStepAt; dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h hpad)]
    rw [← hk_def, ← hr_def]
    simp only [hk, ↓reduceDIte, hr0, ne_eq, not_false_eq_true, true_and]
    have hchk_le : L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) ≤ macroBlockLen n δ₀ (m.1 + 1) := by
      have hLdef : macroBlockLen n δ₀ (m.1 + 1) = L_macro n + B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) := rfl
      have hmul : k * (1 + dEpoch n δ₀ (m.1 + 1)) ≤ B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) :=
        Nat.mul_le_mul_right _ (le_of_lt hk)
      omega
    have hloc := localRun_eq_detRun_localWord D z.1 z.2 (L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1))) hchk_le
    have hUpad : D.U_old ⊆ r_pad.2 := detRun_U_subset A D.χ₀ D.S₀ D.U_old w_pad
    have hspec_pre := stepsRun_spec D A k p.1 r_pad.1 r_pad.2 hUpad
    have hpre_len : (w_pad ++ r_pre.2.2.1).length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) := by
      rw [List.length_append, hw_pad, List.length_ofFn, hspec_pre.1]
    have htake : (localWord D z.1 z.2).take (L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1))) =
        w_pad ++ r_pre.2.2.1 := by
      rw [hw_full_eq]; dsimp only [w_full]; rw [← hpre_len, List.take_left]
    have hdet_pre : detRun A D.χ₀ D.S₀ D.U_old (w_pad ++ r_pre.2.2.1) = (r_pre.1, r_pre.2.1) := by
      rw [detRun_append]; exact hspec_pre.2.1.symm
    have hS_eq : (localRun D z.1 z.2 (L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))).S = r_pre.1 := by
      rw [hloc.1, htake, hdet_pre]
    have hU_eq : (localRun D z.1 z.2 (L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))).U = r_pre.2.1 := by
      rw [hloc.2, htake, hdet_pre]
    rw [hS_eq, hU_eq, ← hp21]
  refine ite_congr (propext (and_congr hhit_iff (by rw [hw_full_eq])))
    (fun _ => by rw [hw_full_eq]) (fun _ => rfl)

/-- Unified Hit-step birth contribution on `freshAt` at any `t < τ ≤ L`:
`E[1[Hit ∧ w[t]=b] |{v ∈ F_fresh(t) : E(δ_b(v), w_suf)}|] ≤ 2 α² M_ub s_m μ_E`. -/
theorem birth_subprob_domination_hit {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    (localProb D).expect (fun z =>
      if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
        (((freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
            (localWord D z.1 z.2) t).filter (fun v =>
          E (patchDFA D.A₀ D.R_fresh z.1 true v)
            (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
      else 0) ≤
      2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ (m.1 + 1) * μ_E := by
  classical
  intro d μ_E
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  have hμ_nn : 0 ≤ μ_E :=
    expect_nonneg _ _ fun y => expect_nonneg _ _ fun u => by split_ifs <;> norm_num
  have hs_nn : 0 ≤ sEpoch n δ₀ em := by unfold sEpoch; have hδ := hadm.2.1; positivity
  have hRHS_nn : 0 ≤ 2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E := by
    have hM_nn : 0 ≤ M_ub := by unfold M_ub; norm_num
    have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
    positivity
  by_cases hpad : t < L_macro n
  · have hzero : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ em,
        (if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          (((freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
              (localWord D z.1 z.2) t).filter (fun v =>
            E (patchDFA D.A₀ D.R_fresh z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0) = 0 := by intro z; simp [isHitStepAt, hpad]
    simp_rw [hzero]; rw [FinProb.expect_const]; exact hRHS_nn
  · have ht_ge : L_macro n ≤ t := Nat.le_of_not_lt hpad
    set off := t - L_macro n
    set k := off / (1 + dm)
    set r := off % (1 + dm)
    have hk : k < B_macro n := by
      have hoff_lt : off < B_macro n * (1 + dm) := by
        have hLdef : macroBlockLen n δ₀ em = L_macro n + B_macro n * (1 + dm) := rfl
        omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff_lt)
    by_cases hr0 : r = 0
    · have hzero : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ em,
          (if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t).filter (fun v =>
              E (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
          else 0) = 0 := by
        intro z
        have hnh : ¬ isHitStepAt D z.1 z.2 t := by
          unfold isHitStepAt; dsimp only; rw [if_neg hpad]
          by_cases hk' : k < B_macro n
          · rw [dif_pos hk']; rintro ⟨hrne, _⟩; exact hrne hr0
          · rw [dif_neg hk']; exact not_false
        simp [hnh]
      simp_rw [hzero]; rw [FinProb.expect_const]; exact hRHS_nn
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr2 : r ≤ dm := by have hlt := Nat.mod_lt off (by omega : 0 < 1 + dm); omega
      have ht_eq : t = L_macro n + k * (1 + dm) + r := by
        have hdiv := Nat.div_add_mod off (1 + dm)
        have hcomm : (1 + dm) * k = k * (1 + dm) := Nat.mul_comm _ _
        change (1 + dm) * k + r = off at hdiv; rw [hcomm] at hdiv; omega
      let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose
      have heSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose_spec
      let C_rhs : ℝ := 2 * alphaTilt ^ 2 * M_ub * sEpoch n δ₀ em * μ_E
      let H₁ : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) →
          StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
        fun S_k U_k w_pre Y sa_k st_suf =>
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_k := localOneStep D A sa_k S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
          if r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
            (((freshAt A D.χ₀ D.S₀ D.U_old w_full t).filter (fun v =>
              E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0
      let H₂ : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) →
          StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
        fun _ _ _ _ _ _ => C_rhs
      have hLHS_eq : (localProb D).expect (fun z =>
          if isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((freshAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (localWord D z.1 z.2) t).filter (fun v =>
              E (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
          else 0) =
          (localProb D).expect (fun z =>
            let A := patchDFA D.A₀ D.R_fresh z.1
            let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
            let p := eSt z.2.2
            let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
            H₁ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
        congr 1; funext z
        obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn z.2.1 := ⟨_, rfl⟩
        have h := birth_hit_lhs_eq D t d k r hpad rfl rfl hk hr0 E z w_pad hw_pad
        simpa only [hw_pad] using h
      rw [hLHS_eq]
      have hRHS_eq : C_rhs = (localProb D).expect (fun z =>
          let A := patchDFA D.A₀ D.R_fresh z.1
          let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
          let p := eSt z.2.2
          let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
          H₂ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
        dsimp only [H₂]; exact (FinProb.expect_const _ _).symm
      change _ ≤ C_rhs
      rw [hRHS_eq]
      refine localProb_peel_to_step_k D k hk H₁ H₂ ?_
      intro S_k U_k w_pre Y_bg hUk hw_pre hdet_k
      have hRHS_loc : (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_k} => FinProb.uniform (Ω := Fin n))).expect
          (fun Y_rem => (stepAuxProb n δ₀ em).expect (fun sa_k =>
            (FinProb.pi (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)).expect (fun st_suf =>
              H₂ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) = C_rhs := by
        dsimp only [H₂]; simp [FinProb.expect_const]
      rw [hRHS_loc]
      exact step_k_hit_bound hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le E S_k U_k w_pre Y_bg hUk hw_pre hdet_k


end SzykulaAvgReset
