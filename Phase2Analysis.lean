module

public import Phase2Core
public import Phase2Prop64Defs
public import Phase2Step2
public import Phase2Step3

@[expose] public section

/-!
# Phase2Analysis: Proposition 6.4 Assembly, Epoch Azuma Concentration & Phase 2 Contraction

Assembles Proposition 6.4(1)–(2) (`prop6_4_reveal_expect`, `prop6_4_starvation_expect`)
from `Phase2Step2` and `Phase2Step3` via `condExpect_macroBlock_reduce`, combines them with
epoch Azuma–Hoeffding concentration (`good_step_merge_condExpect_le_zero`, `epoch_reveal_azuma`,
`epoch_starvation_azuma`, `epoch_merge_azuma`), and proves the end-to-end `phase2_contraction`
theorem.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-- Proposition 6.4(1) (Macro-block Red-only reveal expectation): on `F_{t_macro}`,
`E[|ΔU_q| 1_{E_q} | F_{t_macro}] ≤ 0.286 L s_m`. -/
private theorem prop6_4_reveal_expect {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    let S := phase2Schedule δ₀ V_used S₀ hS₀_local
    let t0 : Fin (phase2TotalLen n δ₀ + 1) :=
      ⟨macroStartTime n δ₀ m q.1, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩
    open Classical in
    S.jointProb.condExpect (S.obs t0)
      (fun ω' => if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω' then
        (macroRevealCard δ₀ V_used S₀ m q ω' : ℝ) else 0) ω ≤
      (286 / 1000 : ℝ) * (macroBlockLen n δ₀ (m.1 + 1) : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  have hsm_nn : 0 ≤ sEpoch n δ₀ (m.1 + 1) := by
    unfold sEpoch; have := hadm.2.1; positivity
  refine condExpect_macroBlock_reduce hadm V_used S₀ hS₀_local m q ω
    (fun ω' => (macroRevealCard δ₀ V_used S₀ m q ω' : ℝ))
    ((286 / 1000 : ℝ) * (macroBlockLen n δ₀ (m.1 + 1) : ℝ) * sEpoch n δ₀ (m.1 + 1))
    (by positivity) ?_
  intro D
  refine ⟨fun z => (((localRun D z.1 z.2 (macroBlockLen n δ₀ (m.1 + 1))).U \ D.U_old).card : ℝ),
    ?_, step2_local_reveal_expect_le hadm D⟩
  intro ω' Y hA hχ hS0 hU0
  have hrun := phase2Run_eq_localRun_on_fiber V_used S₀ m q D ω' Y hA hχ hS0 hU0
    (macroBlockLen n δ₀ (m.1 + 1)) le_rfl
  unfold macroRevealCard
  rw [macroStartTime_succ, hrun.2.1, hU0]

/-- Proposition 6.4(2) (Macro-block starvation expectation): on `F_{t_macro}`,
`E[Y_q 1_{E_q} | F_{t_macro}] ≤ 0.58 B_macro`. -/
private theorem prop6_4_starvation_expect {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    let S := phase2Schedule δ₀ V_used S₀ hS₀_local
    let t0 : Fin (phase2TotalLen n δ₀ + 1) :=
      ⟨macroStartTime n δ₀ m q.1, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩
    open Classical in
    S.jointProb.condExpect (S.obs t0)
      (fun ω' => if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω' then
        (macroStarvedCount δ₀ V_used S₀ m q ω' : ℝ) else 0) ω ≤
      (58 / 100 : ℝ) * (B_macro n : ℝ) := by
  refine condExpect_macroBlock_reduce hadm V_used S₀ hS₀_local m q ω
    (fun ω' => (macroStarvedCount δ₀ V_used S₀ m q ω' : ℝ))
    ((58 / 100 : ℝ) * (B_macro n : ℝ))
    (by positivity) ?_
  intro D
  refine ⟨fun z => (localStarvedCount D z.1 z.2 : ℝ), ?_, step3_local_starvation_expect_le hadm D⟩
  intro ω' Y hA hχ hS0 hU0
  classical
  apply congrArg (Nat.cast (R := ℝ))
  unfold macroStarvedCount localStarvedCount
  apply congrArg Finset.card
  ext k
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, isStarvedStep]
  have hτ_le : L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)) ≤ macroBlockLen n δ₀ (m.1 + 1) := by
    unfold macroBlockLen
    have hk : k.1 ≤ B_macro n := le_of_lt k.isLt
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
  have hrun := phase2Run_eq_localRun_on_fiber V_used S₀ m q D ω' Y hA hχ hS0 hU0
    (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1))) hτ_le
  have ht_eq : stepStartTime n δ₀ m q.1 k.1 =
      macroStartTime n δ₀ m q.1 + (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1))) := by
    unfold stepStartTime; omega
  rw [ht_eq, hrun.1, hrun.2.1, hχ]

/-- Lemma 6.1 applied to `phase2Schedule`: at every step `j < Q_m B_macro` in epoch `m`,
the good-step merge drift `(0.0083 - 1_{merge}) 1_{good}` is a supermartingale difference. -/
private theorem good_step_merge_condExpect_le_zero {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) (j : Fin (QEpoch n δ₀ (m.1 + 1) * B_macro n))
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) :
    let S := phase2Schedule δ₀ V_used S₀ hS₀_local
    let tj : Fin (phase2TotalLen n δ₀ + 1) :=
      ⟨epochStepStartTime n δ₀ m j.1, Nat.lt_succ_of_le (le_trans
        (epochStepStartTime_mono n δ₀ m (le_of_lt j.isLt))
        (by simp only [epochStepStartTime, lt_self_iff_false, ↓reduceIte]
            exact le_trans (epochStartTime_mono n δ₀ m.isLt) (le_of_eq (epochStartTime_M n δ₀))))⟩
    open Classical in
    S.jointProb.condExpect (S.obs tj)
      (fun ω' =>
        if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω' then
          (83 / 10000 : ℝ) -
            (if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω' then (1 : ℝ) else 0)
        else 0) ω ≤ 0 := by
  classical
  set S := phase2Schedule δ₀ V_used S₀ hS₀_local
  have hB_pos : 0 < B_macro n := by
    have hlog2 := log2Real_ge_500 hadm.1
    have h1 : (1 : ℝ) ≤ (B_macro n : ℝ) := le_trans (by linarith only [hlog2]) (Nat.le_ceil _)
    exact_mod_cast (show (0 : ℝ) < (B_macro n : ℝ) by linarith only [h1])
  set qVal := j.1 / B_macro n
  set kVal := j.1 % B_macro n
  have hq_lt : qVal < QEpoch n δ₀ (m.1 + 1) :=
    Nat.div_lt_of_lt_mul (mul_comm (QEpoch n δ₀ (m.1 + 1)) (B_macro n) ▸ j.isLt)
  have hk_lt : kVal < B_macro n := Nat.mod_lt j.1 hB_pos
  set tj : Fin (phase2TotalLen n δ₀ + 1) :=
    ⟨epochStepStartTime n δ₀ m j.1, Nat.lt_succ_of_le (le_trans
      (epochStepStartTime_mono n δ₀ m (le_of_lt j.isLt))
      (by simp only [epochStepStartTime, lt_self_iff_false, ↓reduceIte]
          exact le_trans (epochStartTime_mono n δ₀ m.isLt) (le_of_eq (epochStartTime_M n δ₀))))⟩
  have ht_eq : tj.1 = stepStartTime n δ₀ m qVal kVal := by
    change epochStepStartTime n δ₀ m j.1 = _
    unfold epochStepStartTime
    rw [ite_eq_left_iff.mpr (fun h => absurd j.isLt h)]
  -- `isGoodStep` is `S.obs tj`-measurable
  have hgood_meas : ∀ ω', S.obs tj ω' = S.obs tj ω →
      (isGoodStep δ₀ V_used S₀ m qVal kVal ω' ↔ isGoodStep δ₀ V_used S₀ m qVal kVal ω) := by
    intro ω' hobs
    have hobs0 : phase2Obs δ₀ V_used S₀ 0 ω' = phase2Obs δ₀ V_used S₀ 0 ω :=
      phase2Obs_refining_le δ₀ V_used S₀ (Nat.zero_le _) hobs
    have hbo : blueObs ω'.1 ω'.2.1 = blueObs ω.1 ω.2.1 := congrArg Prod.fst hobs0
    have hχ : ω'.2.1 = ω.2.1 := (blueObs_eq_iff.mp hbo).2.1
    have hgb : goodBlueEvent n (D_max n δ₀) ω'.1 ω'.2.1 ↔
        goodBlueEvent n (D_max n δ₀) ω.1 ω.2.1 := (blueGraph_congr_blueObs hbo).2.2.2.2.2 _
    have hst : phase2Run δ₀ V_used S₀ ω' (stepStartTime n δ₀ m qVal kVal) =
        phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m qVal kVal) := by
      have h1 : phase2ObsState (phase2Obs δ₀ V_used S₀ tj.1 ω') =
          phase2ObsState (phase2Obs δ₀ V_used S₀ tj.1 ω) := congrArg phase2ObsState hobs
      rw [phase2ObsState_eq, phase2ObsState_eq, ht_eq] at h1
      exact h1
    unfold isGoodStep
    dsimp only
    rw [hst, hgb, hχ]
  -- Case 1: `¬ isGoodStep ω` -> integrand is identically `0` on the fiber
  by_cases hgood : isGoodStep δ₀ V_used S₀ m qVal kVal ω
  swap
  · dsimp only [FinProb.condExpect]
    by_cases h0 : ∑ ω' ∈ Finset.univ.filter (fun ω' => S.obs tj ω' = S.obs tj ω), S.jointProb.weight ω' = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
      have hnum : ∑ ω' ∈ Finset.univ.filter (fun ω' => S.obs tj ω' = S.obs tj ω),
          S.jointProb.weight ω' *
            (if isGoodStep δ₀ V_used S₀ m qVal kVal ω' then
              (83 / 10000 : ℝ) -
                (if isMergeStep δ₀ V_used S₀ m qVal kVal ω' then (1 : ℝ) else 0)
            else 0) = 0 := by
        apply Finset.sum_eq_zero; intro ω' hω'
        have hng : ¬ isGoodStep δ₀ V_used S₀ m qVal kVal ω' :=
          fun h => hgood ((hgood_meas ω' (Finset.mem_filter.mp hω').2).mp h)
        simp [hng]
      rw [hnum, zero_div]
  -- Case 2: `isGoodStep ω` -> factor out `(c_k, (δ_b(F' i))_{i < r_m})`
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  set rm := rEpoch n δ₀ em
  let qFin : Fin (QEpoch n δ₀ em) := ⟨qVal, hq_lt⟩
  let kFin : Fin (B_macro n) := ⟨kVal, hk_lt⟩
  have hqf_val : qFin.1 = qVal := rfl
  have hkf_val : kFin.1 = kVal := rfl
  set st0 := phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m qVal kVal)
  set F0 := freshRedSet ω.2.1 st0.S st0.U
  let F' : Fin rm → Fin n := firstKFinset F0 rm hgood.2.2
  have hF'_inj : Function.Injective F' := firstKFinset_injective F0 rm hgood.2.2
  have hF'_mem : ∀ i, F' i ∈ F0 := firstKFinset_mem F0 rm hgood.2.2
  obtain ⟨Ω_dfa, instDFA, P_dfa, eDFA, _, heDFA_at, heDFA_a, heDFA_ne, heDFA_w⟩ :=
    dfaProb_split_inj F' hF'_inj
  obtain ⟨Ω_aux, instAux, P_aux, eAux, _, heAux_at, heAux_neM, heAux_neQ, heAux_pad, heAux_neK, heAux_w⟩ :=
    phase2Aux_split_stepCoin n δ₀ m qFin kFin
  let P_bg := P_dfa.prod ((FinProb.pi (fun _ : Fin n =>
    FinProb.bernoulli thetaBlue thetaBlue_nonneg thetaBlue_le_one)).prod P_aux)
  let P_fresh :=
    (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).prod
      (FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n)))
  let eFull : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) ≃
      (Ω_dfa × (Fin n → Bool) × Ω_aux) × (Bool × (Fin rm → Fin n)) :=
    { toFun := fun x =>
        (((eDFA x.1).1, x.2.1, (eAux x.2.2).1), ((eAux x.2.2).2, (eDFA x.1).2))
      invFun := fun p =>
        (eDFA.symm (p.1.1, p.2.2), p.1.2.1, eAux.symm (p.1.2.2, p.2.1))
      left_inv := fun x => by simp
      right_inv := fun p => by simp }
  have heFull_weight : ∀ x, S.jointProb.weight x = P_bg.weight (eFull x).1 * P_fresh.weight (eFull x).2 := by
    intro x
    change ((dfaProb n).weight x.1 *
      (FinProb.pi (fun _ : Fin n => FinProb.bernoulli thetaBlue thetaBlue_nonneg thetaBlue_le_one)).weight x.2.1) *
      (phase2AuxProb n δ₀).weight x.2.2 =
      (P_dfa.weight (eDFA x.1).1 *
        ((FinProb.pi (fun _ : Fin n => FinProb.bernoulli thetaBlue thetaBlue_nonneg thetaBlue_le_one)).weight x.2.1 *
          P_aux.weight (eAux x.2.2).1)) *
      ((FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight (eAux x.2.2).2 *
        (FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n))).weight (eDFA x.1).2)
    rw [heDFA_w x.1, heAux_w x.2.2]
    ring
  -- Fiber independence of `S.obs tj` from `z = (c, Y)`
  have hindep : ∀ bg z₁ z₂,
      S.obs tj (eFull.symm (bg, z₁)) = S.obs tj ω →
      S.obs tj (eFull.symm (bg, z₂)) = S.obs tj ω := by
    intro bg z₁ z₂ h1
    rw [← h1]
    set x₁ := eFull.symm (bg, z₁)
    set x₂ := eFull.symm (bg, z₂)
    set x_mid : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀ := (x₁.1, x₁.2.1, x₂.2.2)
    have hobs1 : phase2Obs δ₀ V_used S₀ tj.1 x₁ = phase2Obs δ₀ V_used S₀ tj.1 x_mid := by
      apply phase2Obs_congr_aux_before δ₀ V_used S₀ tj.1 x₁ x_mid rfl rfl
      intro s hs
      funext st
      unfold phase2Step
      cases hdec : decodeTimeAux n δ₀ (M_epochs n) s with
      | none => rfl
      | some triple =>
          rcases triple with ⟨m', q', τ'⟩
          have hs_eq := decodeTimeAux_some_eq n δ₀ (M_epochs n) s m' q' τ' hdec
          have hs_lt : macroStartTime n δ₀ m' q'.1 + τ'.1 < stepStartTime n δ₀ m qVal kVal := by
            omega
          by_cases hm' : m' = m
          · revert q' τ' hdec hs_eq hs_lt
            rw [hm']
            intro q' τ' hdec hs_eq hs_lt
            by_cases hq' : q' = qFin
            · revert τ' hdec hs_eq hs_lt
              rw [hq']
              intro τ' hdec hs_eq hs_lt
              have hτ_lt : τ'.1 < L_macro n + kVal * (1 + dm) := by
                have hst_def : stepStartTime n δ₀ m qVal kVal =
                    macroStartTime n δ₀ m qVal + L_macro n + kVal * (1 + dm) := by
                  unfold stepStartTime; dsimp only [dm, em]
                dsimp only [qFin] at hs_lt
                omega
              have hmb_eq_pad : (x₁.2.2 m qFin).1 = (x_mid.2.2 m qFin).1 :=
                heAux_pad bg.2.2 z₁.1 z₂.1
              dsimp only
              by_cases hpad : τ'.1 < L_macro n
              · simp only [hpad, ↓reduceDIte, hmb_eq_pad]
              · simp only [hpad, ↓reduceDIte]
                by_cases hr0 : (τ'.1 - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0
                · simp only [hr0, ↓reduceIte]
                  by_cases hk' : (τ'.1 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n
                  · simp only [hk', ↓reduceDIte]
                    have hk_ne : (⟨(τ'.1 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk'⟩ : Fin (B_macro n)) ≠ kFin := by
                      intro heq
                      have hval : (τ'.1 - L_macro n) / (1 + dm) = kVal := congrArg Fin.val heq
                      have hdm_div := Nat.div_add_mod (τ'.1 - L_macro n) (1 + dm)
                      have hr0' : (τ'.1 - L_macro n) % (1 + dm) = 0 := hr0
                      rw [hval, hr0', add_zero, mul_comm] at hdm_div
                      omega
                    have hstep_eq : (x₁.2.2 m qFin).2 ⟨(τ'.1 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk'⟩ =
                        (x_mid.2.2 m qFin).2 ⟨(τ'.1 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk'⟩ :=
                      heAux_neK bg.2.2 z₁.1 z₂.1 _ hk_ne
                    simp only [hstep_eq]
                  · simp only [hk', ↓reduceDIte]
                · simp only [hr0, ↓reduceIte]
            · have hq_eq : x₁.2.2 m q' = x_mid.2.2 m q' := heAux_neQ bg.2.2 z₁.1 z₂.1 q' hq'
              dsimp only; simp only [hq_eq]
          · have hm_eq : x₁.2.2 m' q' = x_mid.2.2 m' q' := heAux_neM bg.2.2 z₁.1 z₂.1 m' q' hm'
            dsimp only; simp only [hm_eq]
    have hobs2 : phase2Obs δ₀ V_used S₀ tj.1 x_mid = phase2Obs δ₀ V_used S₀ tj.1 x₂ := by
      have hst_mid : phase2Run δ₀ V_used S₀ x_mid tj.1 = st0 := by
        have h1' : phase2Obs δ₀ V_used S₀ tj.1 x_mid = phase2Obs δ₀ V_used S₀ tj.1 ω :=
          hobs1.symm.trans h1
        have := congrArg phase2ObsState h1'
        simpa [phase2ObsState_eq, ht_eq] using this
      have hχ_mid : x_mid.2.1 = ω.2.1 := by
        have h0 := phase2Obs_refining_le δ₀ V_used S₀ (Nat.zero_le _) (hobs1.symm.trans h1)
        exact (blueObs_eq_iff.mp (congrArg Prod.fst h0)).2.1
      apply phase2Obs_unrevealed_indep δ₀ V_used S₀ hS₀_local tj.1 x_mid x₂
      · exact heDFA_a bg.1 z₁.2 z₂.2
      · rfl
      · rfl
      · intro v hv
        rw [hst_mid, hχ_mid] at hv
        apply heDFA_ne bg.1 z₁.2 z₂.2 v
        intro i hi
        have hFi := hF'_mem i
        rw [hi] at hFi
        simp only [F0, freshRedSet, Finset.mem_filter] at hFi
        rcases hv with hblue | hU
        · rw [hFi.2.1] at hblue; cases hblue
        · exact hFi.2.2 hU
    exact (hobs1.trans hobs2).symm
  -- Apply `condExpect_le_of_fiber_split`
  apply condExpect_le_of_fiber_split S.jointProb P_bg P_fresh eFull heFull_weight (S.obs tj) ω
    (phase2JointProb_weight_pos δ₀ V_used S₀ hS₀_local ω) hindep _ 0
  intro bg ⟨z0, hz0⟩
  -- For fixed `bg`, every `z = (c, Y)` gives `x = eFull.symm (bg, (c, Y))` in the fiber of `ω`
  have hx_obs : ∀ z : Bool × (Fin rm → Fin n), S.obs tj (eFull.symm (bg, z)) = S.obs tj ω :=
    fun z => hindep bg z0 z hz0
  have hx_bo : ∀ z : Bool × (Fin rm → Fin n), blueObs (eFull.symm (bg, z)).1 (eFull.symm (bg, z)).2.1 =
      blueObs ω.1 ω.2.1 := fun z =>
    congrArg Prod.fst (phase2Obs_refining_le δ₀ V_used S₀ (Nat.zero_le _) (hx_obs z))
  -- Show `c = true ∧ mergePairCount ω.1 ω.2.1 dm Y = 1 → isMergeStep (eFull.symm (bg, (c, Y)))`
  have hmerge_of_hit : ∀ z : Bool × (Fin rm → Fin n),
      z.1 = true ∧ mergePairCount ω.1 ω.2.1 dm z.2 = 1 →
      isMergeStep δ₀ V_used S₀ m qVal kVal (eFull.symm (bg, z)) := by
    intro z ⟨hc, hcnt⟩
    set x := eFull.symm (bg, z)
    have hgood_x : isGoodStep δ₀ V_used S₀ m qVal kVal x :=
      (hgood_meas x (hx_obs z)).mpr hgood
    refine ⟨hgood_x, ?_⟩
    have hst_x : phase2Run δ₀ V_used S₀ x (stepStartTime n δ₀ m qVal kVal) = st0 := by
      have h1 : phase2ObsState (phase2Obs δ₀ V_used S₀ tj.1 x) =
          phase2ObsState (phase2Obs δ₀ V_used S₀ tj.1 ω) := congrArg phase2ObsState (hx_obs z)
      rw [phase2ObsState_eq, phase2ObsState_eq, ht_eq] at h1
      exact h1
    have hχ_x : x.2.1 = ω.2.1 := (blueObs_eq_iff.mp (hx_bo z)).2.1
    have hbg_x := blueGraph_congr_blueObs (hx_bo z)
    have hdm1 : 1 ≤ dm := dEpoch_pos hadm m.isLt
    have hdm2 : dm ≤ D_max n δ₀ := dEpoch_le_D_max hadm m.isLt
    have hprops := prunedBlue_props_of_goodBlueEvent hgood.1 hdm1 hdm2
    -- Extract the unique hit pair and its min-lex cell word `u0`
    have hex_pair : ∃ u0 : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
        ((z.2 i < z.2 j ∧ (z.2 i, z.2 j) ∈ minLexCell ω.1 ω.2.1 u0) ∨
         (z.2 j < z.2 i ∧ (z.2 j, z.2 i) ∈ minLexCell ω.1 ω.2.1 u0)) := by
      unfold mergePairCount at hcnt
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (hcnt.symm ▸ Nat.one_pos)
      rw [Finset.mem_filter] at hp
      rcases hp.2.2.2 with ⟨hlt, hedge⟩ | ⟨hlt, hedge⟩
      · obtain ⟨u0, hu0, _⟩ := hprops.2.2.2.1 _ hedge
        exact ⟨u0, p.1, p.2, hp.2.1, Or.inl ⟨hlt, hu0⟩⟩
      · obtain ⟨u0, hu0, _⟩ := hprops.2.2.2.1 _ hedge
        exact ⟨u0, p.1, p.2, hp.2.1, Or.inr ⟨hlt, hu0⟩⟩
    -- Evaluate `phase2Step` at `stepStartTime m qVal kVal`
    have hτ0_lt : L_macro n + kVal * (1 + dm) < macroBlockLen n δ₀ em := by
      have hmb : macroBlockLen n δ₀ em = L_macro n + B_macro n * (1 + dm) := rfl
      have h1 : (kVal + 1) * (1 + dm) ≤ B_macro n * (1 + dm) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk_lt)
      have h2 : kVal * (1 + dm) < (kVal + 1) * (1 + dm) := by rw [add_mul, one_mul]; omega
      omega
    have hdec0 : decodeTimeAux n δ₀ (M_epochs n) (stepStartTime n δ₀ m qVal kVal) =
        some ⟨m, qFin, ⟨L_macro n + kVal * (1 + dm), hτ0_lt⟩⟩ := by
      have : stepStartTime n δ₀ m qVal kVal =
          macroStartTime n δ₀ m qFin.1 + (L_macro n + kVal * (1 + dm)) := by
        have hst_def : stepStartTime n δ₀ m qVal kVal =
            macroStartTime n δ₀ m qVal + L_macro n + kVal * (1 + dm) := by
          unfold stepStartTime; dsimp only [dm, em]
        dsimp only [qFin]; rw [hst_def, add_assoc]
      rw [this]
      exact decodeTimeAux_eq n δ₀ m qFin ⟨L_macro n + kVal * (1 + dm), hτ0_lt⟩
    have hc_x : ((x.2.2 m qFin).2 kFin).1 = true := by
      change ((eAux.symm (bg.2.2, z.1) m qFin).2 kFin).1 = true
      rw [heAux_at, hc]
    have hY_x : (fun i : Fin rm => x.1 true (F' i)) = z.2 := by
      funext i
      exact heDFA_at bg.1 z.2 i
    have hhit_x : mergePairCount x.1 x.2.1 dm (fun i => x.1 true (F' i)) = 1 ∧
        ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
          ((x.1 true (F' i) < x.1 true (F' j) ∧ (x.1 true (F' i), x.1 true (F' j)) ∈ minLexCell x.1 x.2.1 u) ∨
           (x.1 true (F' j) < x.1 true (F' i) ∧ (x.1 true (F' j), x.1 true (F' i)) ∈ minLexCell x.1 x.2.1 u)) := by
      have hY_pt : ∀ i, x.1 true (F' i) = z.2 i := fun i => congrFun hY_x i
      simp_rw [hY_pt]
      rw [hbg_x.2.2.2.2.1]
      refine ⟨hcnt, ?_⟩
      rcases hex_pair with ⟨u0, i, j, hij, h⟩
      refine ⟨u0, i, j, hij, ?_⟩
      rw [hbg_x.2.2.2.1 dm u0]
      exact h
    have hstep1 :
        (phase2Run δ₀ V_used S₀ x (stepStartTime n δ₀ m qVal kVal + 1)).S = st0.S.image (x.1 true) ∧
        (phase2Run δ₀ V_used S₀ x (stepStartTime n δ₀ m qVal kVal + 1)).curU =
          List.ofFn (Classical.choose hhit_x.2) := by
      change (phase2Step δ₀ x.1 x.2.1 x.2.2 (stepStartTime n δ₀ m qVal kVal)
          (phase2Run δ₀ V_used S₀ x (stepStartTime n δ₀ m qVal kVal))).S = _ ∧
        (phase2Step δ₀ x.1 x.2.1 x.2.2 (stepStartTime n δ₀ m qVal kVal)
          (phase2Run δ₀ V_used S₀ x (stepStartTime n δ₀ m qVal kVal))).curU = _
      rw [hst_x]
      unfold phase2Step
      rw [hdec0]
      have hnp : ¬ (L_macro n + kVal * (1 + dEpoch n δ₀ (m.1 + 1)) < L_macro n) := by omega
      have hoff : L_macro n + kVal * (1 + dEpoch n δ₀ (m.1 + 1)) - L_macro n =
          kVal * (1 + dEpoch n δ₀ (m.1 + 1)) := by omega
      have hdiv : kVal * (1 + dEpoch n δ₀ (m.1 + 1)) / (1 + dEpoch n δ₀ (m.1 + 1)) = kVal :=
        Nat.mul_div_cancel _ (by omega)
      have hmod : kVal * (1 + dEpoch n δ₀ (m.1 + 1)) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 :=
        Nat.mul_mod_left _ _
      dsimp only
      simp only [dm, em] at hnp hoff hdiv hmod ⊢
      simp only [hnp, ↓reduceDIte, hoff, hmod, ↓reduceIte, hdiv, hk_lt]
      have hgood_cond : goodBlueEvent n (D_max n δ₀) x.1 x.2.1 ∧
          sEpoch n δ₀ em < (st0.S.card : ℝ) ∧ rm ≤ (freshRedSet x.2.1 st0.S st0.U).card ∧
          ((x.2.2 m qFin).2 kFin).1 = true := by
        refine ⟨hgood_x.1, ?_, ?_, hc_x⟩
        · simpa [hst_x] using hgood_x.2.1
        · simpa [hst_x, hχ_x] using hgood_x.2.2
      refine ⟨by rw [hc_x], ?_⟩
      apply congrArg List.ofFn
      have hgood_cond' : goodBlueEvent n (D_max n δ₀) x.1 x.2.1 ∧
          sEpoch n δ₀ (m.1 + 1) < (st0.S.card : ℝ) ∧
          rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet x.2.1 st0.S st0.U).card ∧
          ((x.2.2 m qFin).2 kFin).1 = true := hgood_cond
      rw [dif_pos hgood_cond']
      have hF_eq : firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 = F' := by
        have hcongr : ∀ {F₁ F₂ : Finset (Fin n)} (hF : F₁ = F₂) (h₁ : rm ≤ F₁.card) (h₂ : rm ≤ F₂.card),
            firstKFinset F₁ rm h₁ = firstKFinset F₂ rm h₂ := by
          intro F₁ F₂ hF h₁ h₂; subst hF; rfl
        exact hcongr (show freshRedSet x.2.1 st0.S st0.U = F0 by change freshRedSet x.2.1 st0.S st0.U = freshRedSet ω.2.1 st0.S st0.U; rw [hχ_x])
          hgood_cond'.2.2.1 hgood.2.2
      have hhit_x' : mergePairCount x.1 x.2.1 (dEpoch n δ₀ (m.1 + 1))
            (fun i => x.1 true (firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 i)) = 1 ∧
          ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool, ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
            ((x.1 true (firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 i) <
                x.1 true (firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 j) ∧
              (x.1 true (firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 i),
               x.1 true (firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 j)) ∈
                minLexCell x.1 x.2.1 u) ∨
             (x.1 true (firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 j) <
                x.1 true (firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 i) ∧
              (x.1 true (firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 j),
               x.1 true (firstKFinset (freshRedSet x.2.1 st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood_cond'.2.2.1 i)) ∈
                minLexCell x.1 x.2.1 u)) := by
        rw [hF_eq]; exact hhit_x
      rw [dif_pos hhit_x']
      have hchoose_congr : ∀ {f₁ f₂ : Fin rm → Fin n} (hf : f₁ = f₂)
          (h₁ : ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
            ((f₁ i < f₁ j ∧ (f₁ i, f₁ j) ∈ minLexCell x.1 x.2.1 u) ∨
             (f₁ j < f₁ i ∧ (f₁ j, f₁ i) ∈ minLexCell x.1 x.2.1 u)))
          (h₂ : ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
            ((f₂ i < f₂ j ∧ (f₂ i, f₂ j) ∈ minLexCell x.1 x.2.1 u) ∨
             (f₂ j < f₂ i ∧ (f₂ j, f₂ i) ∈ minLexCell x.1 x.2.1 u))),
          Classical.choose h₁ = Classical.choose h₂ := by
        intro f₁ f₂ hf h₁ h₂; subst hf; rfl
      exact hchoose_congr (funext fun i => congrArg (x.1 true) (congrFun hF_eq i)) hhit_x'.2 hhit_x.2
    -- Apply `dm` steps of `curU`
    set uStar := Classical.choose hhit_x.2
    have hlen_uStar : (List.ofFn uStar).length = dEpoch n δ₀ (m.1 + 1) := List.length_ofFn
    have hcur_eq : (phase2Run δ₀ V_used S₀ x (stepStartTime n δ₀ m qFin.1 kFin.1 + 1)).curU =
        List.ofFn uStar := by
      dsimp only [qFin, kFin]; exact hstep1.2
    have hrun_dm := phase2Run_curU_steps δ₀ V_used S₀ x m qFin kFin (List.ofFn uStar)
      hlen_uStar hcur_eq dm le_rfl
    have hS_end :
        (phase2Run δ₀ V_used S₀ x (stepStartTime n δ₀ m qVal kVal + (1 + dm))).S =
          st0.S.image (fun v => applyWord x.1 (List.ofFn uStar) (x.1 true v)) := by
      have hidx : stepStartTime n δ₀ m qVal kVal + (1 + dm) =
          stepStartTime n δ₀ m qFin.1 kFin.1 + 1 + dm := by dsimp only [qFin, kFin]; omega
      rw [hidx, hrun_dm.1]
      dsimp only [qFin, kFin]
      rw [hstep1.1, List.take_of_length_le (by simp)]
      ext y; simp [imageSet]
    -- The unique witness pair `(F' i, F' j)` in `st0.S` collides under `applyWord x.1 (List.ofFn uStar) ∘ x.1 true`
    obtain ⟨i, j, hij, hcell⟩ := Classical.choose_spec hhit_x.2
    have hcol : applyWord x.1 (List.ofFn uStar) (x.1 true (F' i)) =
        applyWord x.1 (List.ofFn uStar) (x.1 true (F' j)) := by
      rcases hcell with ⟨_, h⟩ | ⟨_, h⟩
      · exact (Finset.mem_filter.mp h).2.1.2.2.2.1
      · exact (Finset.mem_filter.mp h).2.1.2.2.2.1.symm
    have hFi_S : F' i ∈ st0.S := (Finset.mem_filter.mp (hF'_mem i)).1
    have hFj_S : F' j ∈ st0.S := (Finset.mem_filter.mp (hF'_mem j)).1
    have hne_F : F' i ≠ F' j := fun h => ne_of_lt hij (hF'_inj h)
    let f_img : Fin n → Fin n := fun v => applyWord x.1 (List.ofFn uStar) (x.1 true v)
    have himg_eq : st0.S.image f_img = (st0.S.erase (F' j)).image f_img := by
      ext y; simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨v, hv, rfl⟩
        by_cases hvj : v = F' j
        · exact ⟨F' i, ⟨hne_F, hFi_S⟩, by rw [hvj]; exact hcol⟩
        · exact ⟨v, ⟨hvj, hv⟩, rfl⟩
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact ⟨v, hv, rfl⟩
    rw [hS_end, hst_x]
    calc (st0.S.image f_img).card + 1
        = ((st0.S.erase (F' j)).image f_img).card + 1 := by rw [himg_eq]
      _ ≤ (st0.S.erase (F' j)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = st0.S.card := Finset.card_erase_add_one hFj_S
  -- Pointwise domination on `P_fresh`
  have hdom : ∀ z : Bool × (Fin rm → Fin n),
      (if isGoodStep δ₀ V_used S₀ m qVal kVal (eFull.symm (bg, z)) then
        (83 / 10000 : ℝ) -
          (if isMergeStep δ₀ V_used S₀ m qVal kVal (eFull.symm (bg, z)) then (1 : ℝ) else 0)
      else 0) ≤
      (83 / 10000 : ℝ) -
        (if z.1 = true ∧ mergePairCount ω.1 ω.2.1 dm z.2 = 1 then (1 : ℝ) else 0) := by
    intro z
    have hgx : isGoodStep δ₀ V_used S₀ m qVal kVal (eFull.symm (bg, z)) :=
      (hgood_meas _ (hx_obs z)).mpr hgood
    rw [ite_eq_left_iff.mpr (fun h => absurd hgx h)]
    by_cases hhit : z.1 = true ∧ mergePairCount ω.1 ω.2.1 dm z.2 = 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hhit h),
        ite_eq_left_iff.mpr (fun h => absurd (hmerge_of_hit z hhit) h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hhit)]
      split_ifs <;> linarith
  -- Evaluate `P_fresh.expect` of the dominating function
  have hexp_dom : P_fresh.expect (fun z =>
      (83 / 10000 : ℝ) -
        (if z.1 = true ∧ mergePairCount ω.1 ω.2.1 dm z.2 = 1 then (1 : ℝ) else 0)) =
      (83 / 10000 : ℝ) -
        alphaTilt * (FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n))).prob
          (fun Y => mergePairCount ω.1 ω.2.1 dm Y = 1) := by
    rw [FinProb.expect_sub, FinProb.expect_const]
    congr 1
    have hfac : (fun z : Bool × (Fin rm → Fin n) =>
        if z.1 = true ∧ mergePairCount ω.1 ω.2.1 dm z.2 = 1 then (1 : ℝ) else 0) =
        fun z => (if z.1 = true then (1 : ℝ) else 0) *
          (if mergePairCount ω.1 ω.2.1 dm z.2 = 1 then (1 : ℝ) else 0) := by
      funext z; by_cases h1 : z.1 = true <;> by_cases h2 : mergePairCount ω.1 ω.2.1 dm z.2 = 1 <;>
        simp [h1, h2]
    rw [hfac]
    have hprod := FinProb.expect_prod_eq_mul
      (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one)
      (FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n)))
      (fun b => if b = true then (1 : ℝ) else 0)
      (fun Y => if mergePairCount ω.1 ω.2.1 dm Y = 1 then (1 : ℝ) else 0)
    rw [show P_fresh.expect _ = _ from hprod]
    congr 1
    · simp [FinProb.expect, FinProb.bernoulli]
    · rw [FinProb.prob_eq_expect_indicator]
      congr 1; funext Y; split_ifs <;> rfl
  -- Relate `P(mergePairCount = 1)` to `totalMergeProb` via disjoint `minLexCell` partition
  have hprob_ge : totalMergeProb ω.1 ω.2.1 dm rm ≤
      (FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n))).prob
        (fun Y => mergePairCount ω.1 ω.2.1 dm Y = 1) := by
    have hdm1 : 1 ≤ dm := dEpoch_pos hadm m.isLt
    have hdm2 : dm ≤ D_max n δ₀ := dEpoch_le_D_max hadm m.isLt
    have hprops := prunedBlue_props_of_goodBlueEvent hgood.1 hdm1 hdm2
    let PU := FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n))
    let E_u : (Fin dm → Bool) → Finset (Fin rm → Fin n) := fun u =>
      Finset.univ.filter (fun Y =>
        mergePairCount ω.1 ω.2.1 dm Y = 1 ∧
        ∃ i j : Fin rm, i < j ∧
          ((Y i < Y j ∧ (Y i, Y j) ∈ minLexCell ω.1 ω.2.1 u) ∨
           (Y j < Y i ∧ (Y j, Y i) ∈ minLexCell ω.1 ω.2.1 u)))
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin dm → Bool)) E_u := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Y h1 h2
      simp only [E_u, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1.2 with ⟨i₁, j₁, hij₁, hc₁⟩
      rcases h2.2 with ⟨i₂, j₂, hij₂, hc₂⟩
      have h1' := h1.1
      unfold mergePairCount at h1'
      have hp_eq : (i₁, j₁) = (i₂, j₂) := by
        apply Finset.card_le_one.mp (le_of_eq h1')
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hc₁ with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
          · exact ⟨hij₁, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
          · exact ⟨hij₁, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hc₂ with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
          · exact ⟨hij₂, ne_of_lt hlt, Or.inl ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
          · exact ⟨hij₂, ne_of_gt hlt, Or.inr ⟨hlt, (Finset.mem_filter.mp hm).1⟩⟩
      have hi : i₁ = i₂ := congrArg Prod.fst hp_eq
      have hj : j₁ = j₂ := congrArg Prod.snd hp_eq
      subst hi; subst hj
      rcases hc₁ with ⟨hlt, hm1⟩ | ⟨hlt, hm1⟩
      · rcases hc₂ with ⟨_, hm2⟩ | ⟨hlt2, _⟩
        · obtain ⟨u, _, huniq⟩ := hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1
          exact hne ((huniq u₁ hm1).trans (huniq u₂ hm2).symm)
        · exact absurd hlt (not_lt_of_gt hlt2)
      · rcases hc₂ with ⟨hlt2, _⟩ | ⟨_, hm2⟩
        · exact absurd hlt (not_lt_of_gt hlt2)
        · obtain ⟨u, _, huniq⟩ := hprops.2.2.2.1 _ (Finset.mem_filter.mp hm1).1
          exact hne ((huniq u₁ hm1).trans (huniq u₂ hm2).symm)
    have hsub : Finset.univ.biUnion E_u ⊆
        Finset.univ.filter (fun Y : Fin rm → Fin n => mergePairCount ω.1 ω.2.1 dm Y = 1) := by
      intro Y hY
      rw [Finset.mem_biUnion] at hY
      rcases hY with ⟨u, _, hYu⟩
      simp only [E_u, Finset.mem_filter, Finset.mem_univ, true_and] at hYu ⊢
      exact hYu.1
    have hlhs : totalMergeProb ω.1 ω.2.1 dm rm = ∑ u : Fin dm → Bool, ∑ Y ∈ E_u u, PU.weight Y := by
      unfold totalMergeProb qMerge FinProb.prob
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext Y; simp only [E_u, Finset.mem_filter, Finset.mem_univ, true_and]
    have hrhs : PU.prob (fun Y => mergePairCount ω.1 ω.2.1 dm Y = 1) =
        ∑ Y ∈ Finset.univ.filter (fun Y => mergePairCount ω.1 ω.2.1 dm Y = 1), PU.weight Y := by
      unfold FinProb.prob
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext Y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hlhs]
    change _ ≤ PU.prob (fun Y => mergePairCount ω.1 ω.2.1 dm Y = 1)
    rw [hrhs]
    calc ∑ u : Fin dm → Bool, ∑ Y ∈ E_u u, PU.weight Y
        = ∑ Y ∈ Finset.univ.biUnion E_u, PU.weight Y := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ Y ∈ Finset.univ.filter (fun Y => mergePairCount ω.1 ω.2.1 dm Y = 1), PU.weight Y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun Y _ _ => PU.nonneg Y)
  -- Apply `lemma6_1_merge_rate`
  have h61 := lemma6_1_merge_rate hgood.1 (dEpoch_pos hadm m.isLt) (dEpoch_le_D_max hadm m.isLt)
    (le_trans (by decide : 4000 ≤ 100000) (rEpoch_ge_100000 hadm m.isLt))
    (dEpoch_beta_bounds hadm m.isLt)
  calc P_fresh.expect (fun z =>
        if isGoodStep δ₀ V_used S₀ m qVal kVal (eFull.symm (bg, z)) then
          (83 / 10000 : ℝ) -
            (if isMergeStep δ₀ V_used S₀ m qVal kVal (eFull.symm (bg, z)) then (1 : ℝ) else 0)
        else 0)
      ≤ P_fresh.expect (fun z =>
          (83 / 10000 : ℝ) -
            (if z.1 = true ∧ mergePairCount ω.1 ω.2.1 dm z.2 = 1 then (1 : ℝ) else 0)) :=
        FinProb.expect_mono P_fresh hdom
    _ = (83 / 10000 : ℝ) -
          alphaTilt * (FinProb.pi (fun _ : Fin rm => FinProb.uniform (Ω := Fin n))).prob
            (fun Y => mergePairCount ω.1 ω.2.1 dm Y = 1) := hexp_dom
    _ ≤ (83 / 10000 : ℝ) - alphaTilt * totalMergeProb ω.1 ω.2.1 dm rm := by
        have := mul_le_mul_of_nonneg_left hprob_ge alphaTilt_nonneg
        linarith only [this]
    _ ≤ 0 := by linarith only [h61.2.2]

/-! ## Section 6: Ledger Arithmetic & Epoch Azuma–Hoeffding Concentration -/

private lemma condExpect_sub_const_le_zero {Ω β : Type*} [Fintype Ω]
    (P : FinProb Ω) (π : Ω → β) (f : Ω → ℝ) (c : ℝ) (ω : Ω)
    (h : P.condExpect π f ω ≤ c) :
    P.condExpect π (fun ω' => f ω' - c) ω ≤ 0 := by
  classical
  unfold FinProb.condExpect at h ⊢
  set denom := ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = π ω), P.weight ω'
  by_cases h0 : denom = 0
  · rw [if_pos h0]
  · rw [if_neg h0] at h ⊢
    have hsum : ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = π ω),
        P.weight ω' * (f ω' - c) =
      (∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = π ω), P.weight ω' * f ω') - denom * c := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
    rw [hsum, sub_div, mul_div_cancel_left₀ _ h0]
    linarith

private lemma stepStartTime_add_step_le_epochStepStartTime_succ (n : ℕ) (δ₀ : ℝ)
    (m : Fin (M_epochs n)) (hB : 0 < B_macro n)
    {r : ℕ} (hr : r < QEpoch n δ₀ (m.1 + 1) * B_macro n) :
    stepStartTime n δ₀ m (r / B_macro n) (r % B_macro n) + (1 + dEpoch n δ₀ (m.1 + 1)) ≤
      epochStepStartTime n δ₀ m (r + 1) := by
  set B := B_macro n
  set Qm := QEpoch n δ₀ (m.1 + 1)
  set dm := dEpoch n δ₀ (m.1 + 1)
  have hdivmod : B * (r / B) + r % B = r := Nat.div_add_mod r B
  have hmod_lt : r % B < B := Nat.mod_lt r hB
  by_cases hr1 : r + 1 < Qm * B
  · dsimp only [epochStepStartTime]
    rw [if_pos hr1]
    by_cases hmod : r % B + 1 < B
    · have hq : (r + 1) / B = r / B := by
        have h1 : (r / B) * B ≤ r + 1 := by rw [mul_comm]; omega
        have h2 : r + 1 < (r / B + 1) * B := by
          have : (r / B + 1) * B = B * (r / B) + B := by ring
          omega
        exact Nat.div_eq_of_lt_le h1 h2
      have hrm : (r + 1) % B = r % B + 1 := by
        have h2 := Nat.div_add_mod (r + 1) B
        rw [hq] at h2; omega
      rw [hq, hrm]
      unfold stepStartTime
      have hcalc : macroStartTime n δ₀ m (r / B) + L_macro n + r % B * (1 + dm) + (1 + dm) =
          macroStartTime n δ₀ m (r / B) + L_macro n + (r % B + 1) * (1 + dm) := by ring
      rw [hcalc]
    · have hmod_eq : r % B + 1 = B := by omega
      have hq : (r + 1) / B = r / B + 1 := by
        have h1 : (r / B + 1) * B ≤ r + 1 := by
          have : (r / B + 1) * B = B * (r / B) + B := by ring
          omega
        have h2 : r + 1 < (r / B + 1 + 1) * B := by
          have : (r / B + 1 + 1) * B = B * (r / B) + B + B := by ring
          omega
        exact Nat.div_eq_of_lt_le h1 h2
      have hrm : (r + 1) % B = 0 := by
        have h2 := Nat.div_add_mod (r + 1) B
        rw [hq] at h2
        have : B * (r / B + 1) = B * (r / B) + B := by ring
        omega
      rw [hq, hrm]
      unfold stepStartTime
      rw [macroStartTime_succ]; unfold macroBlockLen
      have hcalc : macroStartTime n δ₀ m (r / B) + L_macro n + r % B * (1 + dm) + (1 + dm) =
          macroStartTime n δ₀ m (r / B) + L_macro n + (r % B + 1) * (1 + dm) := by ring
      rw [hcalc, hmod_eq, zero_mul, add_zero, add_assoc]
      exact Nat.le_add_right _ _
  · dsimp only [epochStepStartTime]
    rw [if_neg hr1]
    have hq : r / B < Qm := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have h1 : stepStartTime n δ₀ m (r / B) (r % B) + (1 + dm) =
        macroStartTime n δ₀ m (r / B) + L_macro n + (r % B + 1) * (1 + dm) := by
      unfold stepStartTime; ring
    have h2 : (r % B + 1) * (1 + dm) ≤ B * (1 + dm) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hmod_lt)
    have h3 : macroStartTime n δ₀ m (r / B) + L_macro n + B * (1 + dm) =
        macroStartTime n δ₀ m (r / B + 1) := by
      rw [macroStartTime_succ]; unfold macroBlockLen; exact add_assoc _ _ _
    have h4 : macroStartTime n δ₀ m (r / B + 1) ≤ macroStartTime n δ₀ m Qm := by
      unfold macroStartTime
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hq)) _
    have h5 : macroStartTime n δ₀ m Qm = epochStartTime n δ₀ (m.1 + 1) := macroStartTime_Q n δ₀ m
    calc stepStartTime n δ₀ m (r / B) (r % B) + (1 + dm)
        = macroStartTime n δ₀ m (r / B) + L_macro n + (r % B + 1) * (1 + dm) := h1
      _ ≤ macroStartTime n δ₀ m (r / B) + L_macro n + B * (1 + dm) := Nat.add_le_add_left h2 _
      _ = macroStartTime n δ₀ m (r / B + 1) := h3
      _ ≤ macroStartTime n δ₀ m Qm := h4
      _ = epochStartTime n δ₀ (m.1 + 1) := h5

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith only [hexp1, hsq, Real.exp_pos (1 / 2 : ℝ)]
  have h2 := Real.log_lt_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have := Real.log_le_log (by norm_num) h
  rwa [Real.log_exp] at this

/-- `epsRev` satisfies Theorem 5.3's lower threshold `75 (L_max + 1)² ln n / n ≤ ε_rev` for `n ≥ N₀`. -/
private lemma epsRev_lower_bound_for_thm53 {n : ℕ} (hn : N0 ≤ n) :
    75 * ((L_max n : ℝ) + 1) ^ 2 * Real.log (n : ℝ) / (n : ℝ) ≤ epsRev := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := le_trans two_le_N0 hn; positivity
  have hlogn_ge : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlog2n_le : log2Real n ≤ 2 * Real.log (n : ℝ) := by
    unfold log2Real
    rw [div_le_iff₀ log_two_pos]
    nlinarith only [hlogn_pos, hlog2_gt]
  have hlog2_ge : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hLmax_le : (L_max n : ℝ) + 1 ≤ 1402 * (Real.log (n : ℝ)) ^ 2 := by
    have hmax_eq : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hlog2_ge])
    have hinner : Real.log (max (2 : ℝ) (log2Real n)) / Real.log 2 ≤ 4 * Real.log (n : ℝ) := by
      rw [hmax_eq, div_le_iff₀ log_two_pos]
      have hlog_le : Real.log (log2Real n) ≤ log2Real n :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith only [hlog2_ge])) (by linarith only [hlog2_ge])
      nlinarith only [hlog_le, hlog2n_le, hlog2_gt, hlogn_pos]
    have hceil : (L_max n : ℝ) ≤
        175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) + 1 := by
      unfold L_max
      apply le_of_lt (Nat.ceil_lt_add_one _)
      have : 0 ≤ Real.log (max (2 : ℝ) (log2Real n)) :=
        Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))
      have : 0 ≤ log2Real n := by linarith only [hlog2_ge]
      positivity
    have hnn1 : 0 ≤ log2Real n := by linarith only [hlog2_ge]
    have hnn2 : 0 ≤ Real.log (max (2 : ℝ) (log2Real n)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))) (le_of_lt log_two_pos)
    have hprod : 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) ≤
        175 * (2 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) := by
      nlinarith only [hlog2n_le, hinner, hnn1, hnn2, hlogn_pos]
    nlinarith only [hceil, hprod, hlogn_ge]
  have hlog_rpow : Real.log (n : ℝ) ≤ 20 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
    have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 20)) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith only [Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 20)])
    rw [Real.log_rpow hn_pos] at h1
    linarith only [h1]
  have hlog5 : (Real.log (n : ℝ)) ^ 5 ≤ 3200000 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (Real.log (n : ℝ)) ^ 5
        ≤ (20 * (n : ℝ) ^ ((1 : ℝ) / 20)) ^ 5 := pow_le_pow_left₀ (le_of_lt hlogn_pos) hlog_rpow 5
      _ = 3200000 * ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ (5 : ℕ) := by rw [mul_pow]; norm_num
      _ = 3200000 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
          norm_num
  have hnum_le : 75 * ((L_max n : ℝ) + 1) ^ 2 * Real.log (n : ℝ) ≤
      (2 : ℝ) ^ 50 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hsq : ((L_max n : ℝ) + 1) ^ 2 ≤ (1402 * (Real.log (n : ℝ)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hLmax_le 2
    have h1 : 75 * ((L_max n : ℝ) + 1) ^ 2 * Real.log (n : ℝ) ≤
        75 * 1402 ^ 2 * (Real.log (n : ℝ)) ^ 5 := by nlinarith only [hsq, hlogn_pos]
    have h2 : (75 * 1402 ^ 2 : ℝ) * 3200000 ≤ (2 : ℝ) ^ 50 := by norm_num
    nlinarith only [h1, hlog5, h2, Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 4)]
  have hn34 : (2 : ℝ) ^ 100 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have hN0_le : ((2 : ℝ) ^ (500 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : ((2 : ℝ) ^ (100 : ℕ)) ≤ ((2 : ℝ) ^ (500 : ℕ)) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast (2 : ℝ) 500, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : ((500 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((375 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans h1 (Real.rpow_le_rpow (by positivity) hN0_le (by norm_num))
  rw [div_le_iff₀ hn_pos]
  have hn_split : (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hcoeff : (2 : ℝ) ^ 50 ≤ epsRev * (2 : ℝ) ^ 100 := by
    unfold epsRev; norm_num
  calc 75 * ((L_max n : ℝ) + 1) ^ 2 * Real.log (n : ℝ)
      ≤ (2 : ℝ) ^ 50 * (n : ℝ) ^ ((1 : ℝ) / 4) := hnum_le
    _ ≤ (epsRev * (2 : ℝ) ^ 100) * (n : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
    _ ≤ (epsRev * (n : ℝ) ^ ((3 : ℝ) / 4)) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
        gcongr; exact epsRev_nonneg
    _ = epsRev * (n : ℝ) := by rw [mul_assoc, ← hn_split]

/-- Total Phase 2 Red-only reveal budget across all `M` epochs stays strictly below `ε_rev n`. -/
private lemma total_reveal_budget_le_epsRev {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀) :
    (1 / 100 : ℝ) * epsRev * (n : ℝ) +
      ∑ j ∈ Finset.Icc 1 (M_epochs n),
        (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j ≤
      epsRev * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hδ0 : 0 < δ₀ := hadm.2.1
  have hδ1 : δ₀ ≤ delta0Base := hadm.2.2.1
  have hlog2 : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hadm.1
  have hB_ge : 4 * log2Real n ≤ (B_macro n : ℝ) := Nat.le_ceil _
  have hB_pos : (0 : ℝ) < (B_macro n : ℝ) := by linarith only [hlog2, hB_ge]
  have hB_ge1 : (1 : ℝ) ≤ (B_macro n : ℝ) := by linarith only [hlog2, hB_ge]
  have hLmacro_div : (L_macro n : ℝ) / (B_macro n : ℝ) ≤ 221 := by
    rw [div_le_iff₀ hB_pos]
    unfold L_macro tPad tEarly D_nu
    push_cast
    have ht : (tStar n : ℝ) + 1 ≤ (7 / 5 : ℝ) * log2Real n := tStar_add_one_le hadm.1
    nlinarith only [ht, hlog2, hB_ge]
  have hlog_betaStar_ge : (44 / 100 : ℝ) ≤ Real.log betaStar := by
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(22 / 100 : ℝ)) := by
      have hstep : (1 - 22 / 1000 : ℝ) ≤ Real.exp (-(22 / 1000 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(22 / 1000 : ℝ))]
      have hpow : (1 - 22 / 1000 : ℝ) ^ (10 : ℕ) ≤ (Real.exp (-(22 / 1000 : ℝ))) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hstep 10
      rw [← Real.exp_nat_mul] at hpow
      have hnum : (4 / 5 : ℝ) ≤ (1 - 22 / 1000 : ℝ) ^ (10 : ℕ) := by norm_num
      have hexp : (10 : ℕ) * (-(22 / 1000 : ℝ)) = -(22 / 100 : ℝ) := by norm_num
      rw [hexp] at hpow
      exact le_trans hnum hpow
    have h2 : Real.exp (22 / 100 : ℝ) ≤ (5 / 4 : ℝ) := by
      rw [Real.exp_neg] at h1
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 5) h1
      rw [inv_inv] at hinv
      have h45 : ((4 / 5 : ℝ))⁻¹ = 5 / 4 := by norm_num
      rwa [h45] at hinv
    have h3 : (22 / 100 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]; exact h2
    have hbeta : betaStar = (5 / 4 : ℝ) ^ (2 : ℕ) := by norm_num [betaStar]
    rw [hbeta, Real.log_pow]; norm_num; linarith only [h3]
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith only [hsum]
  have hlog2_beta : Real.log 2 / Real.log betaStar ≤ 2 := by
    rw [div_le_iff₀ log_betaStar_pos]; linarith only [hlog2_lt, hlog_betaStar_ge]
  have hlog_9600 : Real.log (9600 : ℝ) / Real.log betaStar ≤ 23 := by
    rw [div_le_iff₀ log_betaStar_pos]
    have h23 : (23 : ℝ) * Real.log betaStar = ((23 : ℕ) : ℝ) * Real.log betaStar := by norm_num
    rw [h23, ← Real.log_pow]
    exact Real.log_le_log (by norm_num) (by norm_num [betaStar])
  have hlog_inv_nn : 0 ≤ Real.log (1 / δ₀) := by
    apply Real.log_nonneg
    rw [one_le_div hδ0]
    unfold delta0Base at hδ1; linarith only [hδ1]
  have hLmax_ge1 : (1 : ℝ) ≤ (L_max n : ℝ) := by
    have h1 : (175 : ℝ) * log2Real n ≤ (L_max n : ℝ) := by
      unfold L_max
      have hlg : (1 : ℝ) ≤ Real.log (max (2 : ℝ) (log2Real n)) / Real.log 2 := by
        rw [one_le_div log_two_pos]
        exact Real.log_le_log (by norm_num) (le_max_left _ _)
      have hmul : 175 * log2Real n ≤ 175 * log2Real n * (Real.log (max (2 : ℝ) (log2Real n)) / Real.log 2) := by
        nlinarith only [hlog2, hlg]
      exact le_trans hmul (Nat.le_ceil _)
    linarith only [h1, hlog2]
  -- Per-epoch upper bound on `0.295 * Q_j * L(j) * s_j`
  have hterm : ∀ j ∈ Finset.Icc 1 (M_epochs n),
      (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j ≤
        (11506 / 100 : ℝ) * (247 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀)) *
          ((4 : ℝ) ^ (-(j : ℤ)) * δ₀ ^ 2 * (n : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hs_pos : 0 < sEpoch n δ₀ j := by unfold sEpoch; positivity
    have hs_sq : (sEpoch n δ₀ j) ^ 2 = (4 : ℝ) ^ (-(j : ℤ)) * δ₀ ^ 2 * (n : ℝ) := by
      unfold sEpoch
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos),
        ← zpow_natCast ((2 : ℝ) ^ (-(j : ℤ))), ← zpow_mul]
      have h4 : ((2 : ℝ) ^ (-(j : ℤ) * ((2 : ℕ) : ℤ))) = (4 : ℝ) ^ (-(j : ℤ)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
        congr 1; ring
      rw [h4]
    have hQ_lt : (QEpoch n δ₀ j : ℝ) ≤ 390 * sEpoch n δ₀ j / (B_macro n : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hmb_le_Lmax : (macroBlockLen n δ₀ j : ℝ) ≤ (L_max n : ℝ) := by
      have h1 := macroBlockLen_le_L_max_sub_one hadm hj.2
      exact_mod_cast le_trans h1 (Nat.sub_le _ _)
    have hLmax_le_sj : (L_max n : ℝ) ≤ sEpoch n δ₀ j / 100000 := by
      have hsM : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤ sEpoch n δ₀ (M_epochs n) :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
      have hs_j_ge : sEpoch n δ₀ (M_epochs n) ≤ sEpoch n δ₀ j :=
        sEpoch_antitone n (le_of_lt hδ0) hj.2
      have hL3 : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 3 := by
        have hsq : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLmax_ge1]
        nlinarith only [hLmax_ge1, hsq]
      have hBL : (L_max n : ℝ) ≤ (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) := by
        nlinarith only [hB_ge1, hL3, hLmax_ge1]
      linarith only [hsM, hs_j_ge, hBL]
    -- Bound `dEpoch n δ₀ j`
    have hr_ge : sEpoch n δ₀ j / 400 ≤ (rEpoch n δ₀ j : ℝ) := Nat.le_ceil _
    have hr_pos : 0 < (rEpoch n δ₀ j : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
    have hratio : C0Param * (n : ℝ) / (rEpoch n δ₀ j : ℝ) ^ 2 ≤
        9600 * ((2 : ℝ) ^ j * (1 / δ₀)) ^ 2 := by
      have h1 : C0Param * (n : ℝ) / (rEpoch n δ₀ j : ℝ) ^ 2 ≤
          C0Param * (n : ℝ) / (sEpoch n δ₀ j / 400) ^ 2 := by
        apply div_le_div_of_nonneg_left (by unfold C0Param; positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hr_ge 2
      have h2 : C0Param * (n : ℝ) / (sEpoch n δ₀ j / 400) ^ 2 =
          9600 * ((2 : ℝ) ^ j * (1 / δ₀)) ^ 2 := by
        unfold C0Param sEpoch
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
        have hzp : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
        rw [hzp]; field_simp [ne_of_gt hn_pos, ne_of_gt hδ0]; rw [hsq]; ring
      linarith only [h1, h2]
    have hdm_bound : (dEpoch n δ₀ j : ℝ) ≤
        24 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀) := by
      have harg_pos : 0 < C0Param * (n : ℝ) / (rEpoch n δ₀ j : ℝ) ^ 2 := by
        unfold C0Param; positivity
      have hlog_le : logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ j : ℝ) ^ 2) ≤
          23 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀) := by
        unfold logBetaStar
        have hle1 : Real.log (C0Param * (n : ℝ) / (rEpoch n δ₀ j : ℝ) ^ 2) ≤
            Real.log (9600 * ((2 : ℝ) ^ j * (1 / δ₀)) ^ 2) :=
          Real.log_le_log harg_pos hratio
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            Real.log_mul (by positivity) (by positivity), Real.log_pow] at hle1
        push_cast at hle1
        have hdiv := div_le_div_of_nonneg_right hle1 (le_of_lt log_betaStar_pos)
        rw [add_div, mul_add, add_div, mul_div_assoc (2 : ℝ), mul_div_assoc (j : ℝ),
            mul_div_assoc (2 : ℝ)] at hdiv
        have hterm2 : 2 * ((j : ℝ) * (Real.log 2 / Real.log betaStar)) ≤ 4 * (j : ℝ) := by
          have : (j : ℝ) * (Real.log 2 / Real.log betaStar) ≤ (j : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hlog2_beta (Nat.cast_nonneg j)
          linarith only [this]
        have hterm3 : 2 * (Real.log (1 / δ₀) / Real.log betaStar) ≤
            (50 / 11 : ℝ) * Real.log (1 / δ₀) := by
          have h50 : (50 / 11 : ℝ) = 2 / (44 / 100 : ℝ) := by norm_num
          rw [h50, div_mul_eq_mul_div, mul_div_assoc]
          gcongr
        linarith only [hdiv, hlog_9600, hterm2, hterm3]
      by_cases hnonneg : 0 ≤ logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ j : ℝ) ^ 2)
      · have hceil := Nat.ceil_lt_add_one hnonneg
        unfold dEpoch; linarith only [hceil, hlog_le]
      · have hceil0 : dEpoch n δ₀ j = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hnonneg)
        rw [hceil0]; push_cast; positivity
    have hmb_div : (macroBlockLen n δ₀ j : ℝ) / (B_macro n : ℝ) ≤
        246 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀) := by
      unfold macroBlockLen
      push_cast
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hB_pos)]
      linarith only [hLmacro_div, hdm_bound]
    have hQL : ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) ≤
        390 * sEpoch n δ₀ j * (246 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀)) +
          sEpoch n δ₀ j / 100000 := by
      push_cast
      have hmb_nn : (0 : ℝ) ≤ (macroBlockLen n δ₀ j : ℝ) := Nat.cast_nonneg _
      have h1 : (QEpoch n δ₀ j : ℝ) * (macroBlockLen n δ₀ j : ℝ) ≤
          (390 * sEpoch n δ₀ j / (B_macro n : ℝ) + 1) * (macroBlockLen n δ₀ j : ℝ) :=
        mul_le_mul_of_nonneg_right hQ_lt hmb_nn
      have h2 : 390 * sEpoch n δ₀ j / (B_macro n : ℝ) * (macroBlockLen n δ₀ j : ℝ) =
          390 * sEpoch n δ₀ j * ((macroBlockLen n δ₀ j : ℝ) / (B_macro n : ℝ)) := by ring
      have h3 : 390 * sEpoch n δ₀ j * ((macroBlockLen n δ₀ j : ℝ) / (B_macro n : ℝ)) ≤
          390 * sEpoch n δ₀ j * (246 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀)) :=
        mul_le_mul_of_nonneg_left hmb_div (by positivity)
      linarith only [h1, h2, h3, hmb_le_Lmax, hLmax_le_sj]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQL (by norm_num : (0 : ℝ) ≤ 295 / 1000)) (le_of_lt hs_pos)
    have hfac_nn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hcoeff :
        (295 / 1000 : ℝ) * (390 * (246 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀)) + 1 / 100000) ≤
        (11506 / 100 : ℝ) * (247 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀)) := by
      linarith only [hfac_nn, hlog_inv_nn]
    calc (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j
        ≤ (295 / 1000 : ℝ) *
            (390 * sEpoch n δ₀ j * (246 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀)) +
              sEpoch n δ₀ j / 100000) * sEpoch n δ₀ j := hmul
      _ = ((295 / 1000 : ℝ) * (390 * (246 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀)) + 1 / 100000)) *
            (sEpoch n δ₀ j) ^ 2 := by ring
      _ ≤ ((11506 / 100 : ℝ) * (247 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀))) *
            (sEpoch n δ₀ j) ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = _ := by rw [hs_sq]
  -- Geometric series bounds: `∑_{j=1}^M 4^{-j} ≤ 1/3` and `∑_{j=1}^M j 4^{-j} ≤ 4/9`
  have hsum4 : ∑ j ∈ Finset.Icc 1 (M_epochs n), (4 : ℝ) ^ (-(j : ℤ)) ≤ 1 / 3 := by
    have h_eq : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, (4 : ℝ) ^ (-(j : ℤ)) =
        (1 - (4 : ℝ) ^ (-(k : ℤ))) / 3 := by
      intro k
      induction k with
      | zero => norm_num
      | succ m ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          have hstep : (4 : ℝ) ^ (-(m : ℤ)) = 4 * (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
            rw [show -(m : ℤ) = 1 + -((m + 1 : ℕ) : ℤ) by omega,
              zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one]
          rw [hstep]; ring
    rw [h_eq]
    have : (0 : ℝ) ≤ (4 : ℝ) ^ (-(M_epochs n : ℤ)) := by positivity
    linarith only [this]
  have hsumj4 : ∑ j ∈ Finset.Icc 1 (M_epochs n), (j : ℝ) * (4 : ℝ) ^ (-(j : ℤ)) ≤ 4 / 9 := by
    have h_eq : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (4 : ℝ) ^ (-(j : ℤ)) =
        (4 - (3 * (k : ℝ) + 4) * (4 : ℝ) ^ (-(k : ℤ))) / 9 := by
      intro k
      induction k with
      | zero => norm_num
      | succ m ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          have hstep : (4 : ℝ) ^ (-(m : ℤ)) = 4 * (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
            rw [show -(m : ℤ) = 1 + -((m + 1 : ℕ) : ℤ) by omega,
              zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one]
          rw [hstep]; push_cast; ring
    rw [h_eq]
    have : (0 : ℝ) ≤ (3 * (M_epochs n : ℝ) + 4) * (4 : ℝ) ^ (-(M_epochs n : ℤ)) := by positivity
    linarith only [this]
  -- Sum over `j ∈ Icc 1 M`
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 (M_epochs n),
        (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j ≤
      (9680 + 175 * Real.log (1 / δ₀)) * δ₀ ^ 2 * (n : ℝ) := by
    have h1 := Finset.sum_le_sum hterm
    have h2 : ∑ j ∈ Finset.Icc 1 (M_epochs n),
        (11506 / 100 : ℝ) * (247 + 4 * (j : ℝ) + (50 / 11 : ℝ) * Real.log (1 / δ₀)) *
          ((4 : ℝ) ^ (-(j : ℤ)) * δ₀ ^ 2 * (n : ℝ)) =
        ((11506 / 100 : ℝ) * (247 + (50 / 11 : ℝ) * Real.log (1 / δ₀)) *
            (∑ j ∈ Finset.Icc 1 (M_epochs n), (4 : ℝ) ^ (-(j : ℤ))) +
          (11506 / 100 : ℝ) * 4 *
            (∑ j ∈ Finset.Icc 1 (M_epochs n), (j : ℝ) * (4 : ℝ) ^ (-(j : ℤ)))) *
          (δ₀ ^ 2 * (n : ℝ)) := by
      rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h2] at h1
    have hcoeff :
        (11506 / 100 : ℝ) * (247 + (50 / 11 : ℝ) * Real.log (1 / δ₀)) *
          (∑ j ∈ Finset.Icc 1 (M_epochs n), (4 : ℝ) ^ (-(j : ℤ))) +
        (11506 / 100 : ℝ) * 4 *
          (∑ j ∈ Finset.Icc 1 (M_epochs n), (j : ℝ) * (4 : ℝ) ^ (-(j : ℤ))) ≤
        9680 + 175 * Real.log (1 / δ₀) := by
      have ha : (11506 / 100 : ℝ) * (247 + (50 / 11 : ℝ) * Real.log (1 / δ₀)) *
          (∑ j ∈ Finset.Icc 1 (M_epochs n), (4 : ℝ) ^ (-(j : ℤ))) ≤
          (11506 / 100 : ℝ) * (247 + (50 / 11 : ℝ) * Real.log (1 / δ₀)) * (1 / 3) :=
        mul_le_mul_of_nonneg_left hsum4 (by linarith only [hlog_inv_nn])
      have hb : (11506 / 100 : ℝ) * 4 *
          (∑ j ∈ Finset.Icc 1 (M_epochs n), (j : ℝ) * (4 : ℝ) ^ (-(j : ℤ))) ≤
          (11506 / 100 : ℝ) * 4 * (4 / 9) :=
        mul_le_mul_of_nonneg_left hsumj4 (by norm_num)
      linarith only [ha, hb, hlog_inv_nn]
    calc _ ≤ _ := h1
      _ ≤ (9680 + 175 * Real.log (1 / δ₀)) * (δ₀ ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (9680 + 175 * Real.log (1 / δ₀)) * δ₀ ^ 2 * (n : ℝ) := by ring
  -- Monotonicity of `(9680 + 175 ln(1/δ)) δ²` on `(0, delta0Base]` via `t² ln(1/t) ≤ (1 - t²)/2`
  have hmono : (9680 + 175 * Real.log (1 / δ₀)) * δ₀ ^ 2 ≤
      (9680 + 175 * Real.log (1 / delta0Base)) * delta0Base ^ 2 := by
    have hdb_pos : (0 : ℝ) < delta0Base := by unfold delta0Base; norm_num
    set t : ℝ := δ₀ / delta0Base
    have ht_pos : 0 < t := div_pos hδ0 hdb_pos
    have ht_le : t ≤ 1 := (div_le_one hdb_pos).mpr hδ1
    have ht_sq_le : t ^ 2 ≤ 1 := by nlinarith only [ht_pos, ht_le]
    have hlog_split : Real.log (1 / δ₀) = Real.log (1 / delta0Base) + Real.log (1 / t) := by
      have h1 : 1 / δ₀ = (1 / delta0Base) * (1 / t) := by
        dsimp only [t]; field_simp [ne_of_gt hδ0, ne_of_gt hdb_pos]
      rw [h1, Real.log_mul (by positivity) (by positivity)]
    have ht2_log : t ^ 2 * Real.log (1 / t) ≤ (1 - t ^ 2) / 2 := by
      have hinv2 : 2 * Real.log (1 / t) = Real.log ((1 / t) ^ (2 : ℕ)) := by
        rw [Real.log_pow]; push_cast; ring
      have hlog_sub : Real.log ((1 / t) ^ (2 : ℕ)) ≤ (1 / t) ^ (2 : ℕ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hmul := mul_le_mul_of_nonneg_left (show Real.log (1 / t) ≤ ((1 / t) ^ (2 : ℕ) - 1) / 2 by
        linarith only [hinv2, hlog_sub]) (sq_nonneg t)
      have hsimp : t ^ 2 * (((1 / t) ^ (2 : ℕ) - 1) / 2) = (1 - t ^ 2) / 2 := by
        field_simp [ne_of_gt ht_pos]
      linarith only [hmul, hsimp]
    have hlog_db_nn : 0 ≤ Real.log (1 / delta0Base) := by
      apply Real.log_nonneg; unfold delta0Base; norm_num
    have hδ_eq : δ₀ = t * delta0Base := by dsimp only [t]; field_simp [ne_of_gt hdb_pos]
    rw [hlog_split, hδ_eq, mul_pow]
    have hinner : (9680 + 175 * (Real.log (1 / delta0Base) + Real.log (1 / t))) * t ^ 2 ≤
        9680 + 175 * Real.log (1 / delta0Base) := by
      nlinarith only [ht2_log, ht_sq_le, hlog_db_nn]
    calc (9680 + 175 * (Real.log (1 / delta0Base) + Real.log (1 / t))) * (t ^ 2 * delta0Base ^ 2)
        = ((9680 + 175 * (Real.log (1 / delta0Base) + Real.log (1 / t))) * t ^ 2) * delta0Base ^ 2 := by ring
      _ ≤ (9680 + 175 * Real.log (1 / delta0Base)) * delta0Base ^ 2 :=
          mul_le_mul_of_nonneg_right hinner (sq_nonneg _)
  -- Numeric bound at `delta0Base`: `1 / delta0Base ≤ 2^16` so `ln(1 / delta0Base) ≤ 16 ln 2 ≤ 16`
  have hlog_db_le : Real.log (1 / delta0Base) ≤ 16 := by
    have h1 : (1 / delta0Base : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by unfold delta0Base; norm_num
    have h2 : Real.log (1 / delta0Base) ≤ Real.log ((2 : ℝ) ^ (16 : ℕ)) :=
      Real.log_le_log (by unfold delta0Base; positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith only [h2, log_two_le_one]
  have hnum_final : (9680 + 175 * Real.log (1 / delta0Base)) * delta0Base ^ 2 ≤
      (99 / 100 : ℝ) * epsRev := by
    have h1 : (9680 + 175 * Real.log (1 / delta0Base)) * delta0Base ^ 2 ≤
        (9680 + 175 * 16) * delta0Base ^ 2 := by
      gcongr
    have h2 : (9680 + 175 * 16 : ℝ) * delta0Base ^ 2 ≤ (99 / 100 : ℝ) * epsRev := by
      unfold delta0Base epsRev; norm_num
    linarith only [h1, h2]
  have hfinal_mul := mul_le_mul_of_nonneg_right (le_trans hmono hnum_final) (le_of_lt hn_pos)
  linarith only [hsum_le, hfinal_mul]

/-- Azuma exponential tail bounds for epoch reveals, starvation, and good-step merges. -/
private lemma epoch_azuma_exp_le_inv_n10 {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀)
    (m : Fin (M_epochs n)) :
    Real.exp (-2 * ((45 / 10000 : ℝ) ^ 2) * (QEpoch n δ₀ (m.1 + 1) : ℝ)) ≤ (n : ℝ) ^ (-(10 : ℤ)) ∧
    Real.exp (-2 * ((5 / 100 : ℝ) ^ 2) * (QEpoch n δ₀ (m.1 + 1) : ℝ)) ≤ (n : ℝ) ^ (-(10 : ℤ)) ∧
    Real.exp (-(1 / 8000000 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ)) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hlog2_ge : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hadm.1
  have hB_ge : (1 : ℝ) ≤ (B_macro n : ℝ) := by
    unfold B_macro; exact le_trans (by linarith) (Nat.le_ceil _)
  have hB_pos : 0 < (B_macro n : ℝ) := by linarith
  have hs_ge : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤ sEpoch n δ₀ (m.1 + 1) := by
    have h1 : 100000 * (B_macro n : ℝ) * ((L_max n : ℝ) ^ 3) ≤ sEpoch n δ₀ (M_epochs n) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hadm.2.2.2.2.2
    exact le_trans h1 (sEpoch_antitone n (le_of_lt hadm.2.1) m.isLt)
  have hQm_ge : 39000000 * ((L_max n : ℝ) ^ 3) ≤ (QEpoch n δ₀ (m.1 + 1) : ℝ) := by
    unfold QEpoch
    have hdiv : 39000000 * ((L_max n : ℝ) ^ 3) ≤ 390 * sEpoch n δ₀ (m.1 + 1) / (B_macro n : ℝ) := by
      rw [le_div_iff₀ hB_pos]; nlinarith
    exact le_trans hdiv (Nat.le_ceil _)
  have hLmax_ge : 175 * log2Real n ≤ (L_max n : ℝ) := by
    unfold L_max
    have hlog_ge : (1 : ℝ) ≤ Real.log (max (2 : ℝ) (log2Real n)) / Real.log 2 := by
      rw [one_le_div log_two_pos]
      exact Real.log_le_log (by norm_num) (le_max_left _ _)
    have h1 : 175 * log2Real n ≤ 175 * log2Real n * (Real.log (max (2 : ℝ) (log2Real n)) / Real.log 2) := by
      nlinarith
    exact le_trans h1 (Nat.le_ceil _)
  have hLmax_ge1 : (1 : ℝ) ≤ (L_max n : ℝ) := by linarith
  have hlogn_le : Real.log (n : ℝ) ≤ log2Real n := by
    unfold log2Real
    have hlog2_le1 : Real.log 2 ≤ 1 := log_two_le_one
    rw [le_div_iff₀ log_two_pos]
    have hnn := log_ge_346 hadm.1
    nlinarith only [hlog2_le1, hnn]
  have hkey : 10 * Real.log (n : ℝ) ≤ (1 / 8000000 : ℝ) * (QEpoch n δ₀ (m.1 + 1) : ℝ) := by
    have hsq : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 2 := by nlinarith only [hLmax_ge1]
    have hcube : (L_max n : ℝ) ≤ (L_max n : ℝ) ^ 3 := by nlinarith only [hLmax_ge1, hsq]
    nlinarith only [hQm_ge, hLmax_ge, hlogn_le, hcube, hlog2_ge]
  have hinv_eq : (n : ℝ) ^ (-(10 : ℤ)) = Real.exp (-10 * Real.log (n : ℝ)) := by
    rw [zpow_neg, show ((10 : ℤ) : ℤ) = (10 : ℕ) from rfl, zpow_natCast, ← Real.rpow_natCast,
      Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    congr 1; ring
  rw [hinv_eq]
  have hQm_nn : (0 : ℝ) ≤ (QEpoch n δ₀ (m.1 + 1) : ℝ) := Nat.cast_nonneg _
  have hTm_ge : (QEpoch n δ₀ (m.1 + 1) : ℝ) ≤ ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ) := by
    push_cast; nlinarith only [hQm_nn, hB_ge]
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · nlinarith only [hkey, hQm_nn]
  · nlinarith only [hkey, hQm_nn]
  · nlinarith only [hkey, hTm_ge]

/-- Union bound ledger: global failures plus `3 M` epoch Azuma failures sum to `≤ 4 n^{-4.5}`. -/
private lemma total_error_sum_le {n : ℕ} {δ₀ : ℝ} (hadm : Phase2Admissible n δ₀) :
    2 * (n : ℝ) ^ (-(9 : ℝ) / 2) +
    (3 / 1000000 : ℝ) / ((L_max n : ℝ) + 1) * (n : ℝ) ^ (-(9 : ℝ) / 2) +
    8 * (n : ℝ) ^ (-(10 : ℤ)) +
    (n : ℝ) ^ (-(12 : ℤ)) +
    3 * (M_epochs n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) ≤
      4 * (n : ℝ) ^ (-(9 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_admissible hadm
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans two_le_N0 hadm.1
  have hn_ge100 : (100 : ℝ) ≤ (n : ℝ) := by
    have h1 : 100 ≤ 2 ^ 7 := by decide
    have h2 : 2 ^ 7 ≤ N0 := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast le_trans (le_trans h1 h2) hadm.1
  have hpow45_pos : 0 < (n : ℝ) ^ (-(9 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  -- Term 2: `(3/1000000) / (L_max + 1) * n^{-4.5} ≤ n^{-4.5}`
  have hterm2 : (3 / 1000000 : ℝ) / ((L_max n : ℝ) + 1) * (n : ℝ) ^ (-(9 : ℝ) / 2) ≤
      (n : ℝ) ^ (-(9 : ℝ) / 2) := by
    have h1 : (3 / 1000000 : ℝ) / ((L_max n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (L_max n)]
    nlinarith
  -- `n^{-12} ≤ n^{-10}`
  have h12_le_10 : (n : ℝ) ^ (-(12 : ℤ)) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
    apply zpow_le_zpow_right₀ (by linarith) (by omega)
  -- `M_epochs n ≤ n`
  have hM_le_n : (M_epochs n : ℝ) ≤ (n : ℝ) := by
    have hlog2_ge : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hadm.1
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
    have hlog2_le : log2Real n ≤ 2 * Real.log (n : ℝ) := by
      unfold log2Real
      rw [div_le_iff₀ log_two_pos]
      have hnn := log_ge_346 hadm.1
      nlinarith only [hlog2_gt, hnn]
    have hM_lt : (M_epochs n : ℝ) ≤ Real.log (log2Real n) / Real.log 2 + 1 := by
      unfold M_epochs
      exact le_of_lt (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith only [hlog2_ge])) (le_of_lt log_two_pos)))
    have hlog_le : Real.log (log2Real n) / Real.log 2 ≤ 2 * log2Real n := by
      rw [div_le_iff₀ log_two_pos]
      have h1 : Real.log (log2Real n) ≤ log2Real n :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith only [hlog2_ge])) (by linarith only [hlog2_ge])
      nlinarith only [h1, hlog2_gt, hlog2_ge]
    have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) / 10 := by
      have h4 : Real.log ((n : ℝ) / 20) ≤ (n : ℝ) / 20 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith only [hn_ge100])
      have h5 : Real.log (20 : ℝ) ≤ 4 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have hpow : (2.7 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he 4
        rw [← Real.exp_nat_mul] at hpow
        have h20 : (20 : ℝ) ≤ (2.7 : ℝ) ^ (4 : ℕ) := by norm_num
        have h20e : (20 : ℝ) ≤ Real.exp 4 := by
          have : ((4 : ℕ) : ℝ) * 1 = 4 := by norm_num
          rw [this] at hpow
          exact le_trans h20 hpow
        have := Real.log_le_log (by norm_num) h20e
        rwa [Real.log_exp] at this
      have h6 : Real.log (n : ℝ) = Real.log ((n : ℝ) / 20) + Real.log 20 := by
        rw [← Real.log_mul (by linarith only [hn_ge100]) (by norm_num)]; ring_nf
      linarith only [h4, h5, h6, hn_ge100]
    linarith only [hM_lt, hlog_le, hlog2_le, hlogn_le_n, hn_ge100]
  -- `(9 + 3 M) * n^{-10} ≤ 12 n * n^{-10} = 12 n^{-9} ≤ n^{-4.5}`
  have hrest : 8 * (n : ℝ) ^ (-(10 : ℤ)) + (n : ℝ) ^ (-(12 : ℤ)) +
      3 * (M_epochs n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) ≤ (n : ℝ) ^ (-(9 : ℝ) / 2) := by
    have h10_pos : 0 < (n : ℝ) ^ (-(10 : ℤ)) := zpow_pos hn_pos _
    have h1 : 8 * (n : ℝ) ^ (-(10 : ℤ)) + (n : ℝ) ^ (-(12 : ℤ)) +
        3 * (M_epochs n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) ≤
        12 * (n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by
      have h9 : (9 : ℝ) + 3 * (M_epochs n : ℝ) ≤ 12 * (n : ℝ) := by linarith only [hM_le_n, hn_ge100]
      nlinarith only [h9, h12_le_10, h10_pos]
    have h2 : 12 * (n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) ≤ (n : ℝ) ^ (-(9 : ℝ) / 2) := by
      have hcast10 : (n : ℝ) ^ (-(10 : ℤ)) = (n : ℝ) ^ (-(10 : ℝ)) := by
        rw [← Real.rpow_intCast]; norm_num
      rw [hcast10]
      have hmul : (n : ℝ) * (n : ℝ) ^ (-(10 : ℝ)) = (n : ℝ) ^ (-(9 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [mul_assoc, hmul]
      have hsplit : (n : ℝ) ^ (-(9 : ℝ)) = (n : ℝ) ^ (-(9 : ℝ) / 2) * (n : ℝ) ^ (-(9 : ℝ) / 2) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [hsplit]
      have h12 : 12 * (n : ℝ) ^ (-(9 : ℝ) / 2) ≤ 1 := by
        have hle : (n : ℝ) ^ (-(9 : ℝ) / 2) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) (by norm_num)
        rw [Real.rpow_neg_one] at hle
        have hinv : 12 * (n : ℝ)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ hn_pos]; linarith only [hn_ge100]
        linarith only [hle, hinv]
      nlinarith only [h12, hpow45_pos]
    exact le_trans h1 h2
  linarith only [hterm2, hrest]

/-- `macroGoodEvent` is `F_{t_macro}`-measurable. -/
private lemma macroGoodEvent_adapted {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) (q : Fin (QEpoch n δ₀ (m.1 + 1)))
    {ω₁ ω₂ : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀}
    (hobs : phase2Obs δ₀ V_used S₀ (macroStartTime n δ₀ m q.1) ω₁ =
      phase2Obs δ₀ V_used S₀ (macroStartTime n δ₀ m q.1) ω₂) :
    macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω₁ ↔
      macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω₂ := by
  classical
  set t0 := macroStartTime n δ₀ m q.1
  have h0 := phase2Obs_refining_le δ₀ V_used S₀ (Nat.zero_le t0) hobs
  have hbo : blueObs ω₁.1 ω₁.2.1 = blueObs ω₂.1 ω₂.2.1 := congrArg Prod.fst h0
  obtain ⟨ha, hχ, hb_blue⟩ := blueObs_eq_iff.mp hbo
  have hst : phase2Run δ₀ V_used S₀ ω₁ t0 = phase2Run δ₀ V_used S₀ ω₂ t0 := by
    have := congrArg phase2ObsState hobs; simpa [phase2ObsState_eq] using this
  have hb_U : ∀ v ∈ (phase2Run δ₀ V_used S₀ ω₁ t0).U, ω₁.1 true v = ω₂.1 true v := by
    intro v hv
    have hm := congrFun (congrArg phase2ObsMap hobs) v
    simp only [phase2ObsMap_eq, hst, if_pos (hst ▸ hv)] at hm
    exact Option.some.inj hm
  have hmatMB : matMB ω₁.1 ω₁.2.1 = matMB ω₂.1 ω₂.2.1 := by
    funext x y; unfold matMB
    rw [congrFun ha x, ← hχ]
    by_cases hx : ω₁.2.1 x = true
    · simp [hx, hb_blue x hx]
    · simp [hx]
  have hmatQU : matQU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0).U =
      matQU ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₂ t0).U := by
    funext x y; unfold matQU
    rw [congrFun ha x, ← hχ, ← hst]
    by_cases hx : ω₁.2.1 x = true ∨ x ∈ (phase2Run δ₀ V_used S₀ ω₁ t0).U
    · have hbx : ω₁.1 true x = ω₂.1 true x := by
        rcases hx with h1 | h2
        · exact hb_blue x h1
        · exact hb_U x h2
      simp [hx, hbx]
    · simp [hx]
  have hsurv : ∀ (w : List Bool) (x : Fin n),
      (survivesInBU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0).U w x ↔
       survivesInBU ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₂ t0).U w x) ∧
      (survivesInBU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0).U w x →
       applyWord ω₁.1 w x = applyWord ω₂.1 w x) := by
    intro w
    induction w with
    | nil => intro x; simp [survivesInBU, applyWord]
    | cons c ws ih =>
        intro x
        have hc_eq : (c = true → ω₁.2.1 x = true ∨ x ∈ (phase2Run δ₀ V_used S₀ ω₁ t0).U) →
            ω₁.1 c x = ω₂.1 c x := by
          intro hc
          cases c
          · exact congrFun ha x
          · rcases hc rfl with h1 | h2
            · exact hb_blue x h1
            · exact hb_U x h2
        constructor
        · simp only [survivesInBU]
          constructor
          · rintro ⟨hc1, hrest⟩
            refine ⟨by rwa [← hχ, ← hst], ?_⟩
            rw [← hc_eq hc1]
            exact (ih (ω₁.1 c x)).1.mp hrest
          · rintro ⟨hc2, hrest⟩
            have hc1 : c = true → ω₁.2.1 x = true ∨ x ∈ (phase2Run δ₀ V_used S₀ ω₁ t0).U := by
              rwa [hχ, hst]
            refine ⟨hc1, ?_⟩
            rw [hc_eq hc1]
            exact (ih (ω₂.1 c x)).1.mpr hrest
        · rintro ⟨hc1, hrest⟩
          simp only [applyWord_cons]
          rw [hc_eq hc1]
          exact (ih (ω₂.1 c x)).2 (by rw [← hc_eq hc1]; exact hrest)
  have hgb := (blueGraph_congr_blueObs hbo).2.2.2.2.2 (D_max n δ₀)
  have hpsiB : psiB ω₁.1 ω₁.2.1 (L_max n) = psiB ω₂.1 ω₂.2.1 (L_max n) := by
    funext x; unfold psiB; simp only [hmatMB]
  have hGres :
      eventGres (phase2Schedule δ₀ V_used S₀ hS₀_local) epsRev
        ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₁ ↔
      eventGres (phase2Schedule δ₀ V_used S₀ hS₀_local) epsRev
        ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₂ := by
    unfold eventGres
    have hce_eq : ∀ f : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → ℝ,
        (phase2Schedule δ₀ V_used S₀ hS₀_local).jointProb.condExpect
          ((phase2Schedule δ₀ V_used S₀ hS₀_local).obs
            ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩) f ω₁ =
        (phase2Schedule δ₀ V_used S₀ hS₀_local).jointProb.condExpect
          ((phase2Schedule δ₀ V_used S₀ hS₀_local).obs
            ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩) f ω₂ := by
      intro f
      unfold FinProb.condExpect
      have hobs' : (phase2Schedule δ₀ V_used S₀ hS₀_local).obs
            ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₁ =
          (phase2Schedule δ₀ V_used S₀ hS₀_local).obs
            ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₂ := hobs
      rw [hobs']
    have hsum_eq :
        (∑ u ∈ (phase2Run δ₀ V_used S₀ ω₁ t0).U, psiB ω₁.1 ω₁.2.1 (L_max n) (ω₁.1 true u) ^ 2) =
        (∑ u ∈ (phase2Run δ₀ V_used S₀ ω₂ t0).U, psiB ω₂.1 ω₂.2.1 (L_max n) (ω₂.1 true u) ^ 2) := by
      rw [← hst, hpsiB]
      apply Finset.sum_congr rfl
      intro u hu; rw [hb_U u hu]
    have hU_eq : (phase2Schedule δ₀ V_used S₀ hS₀_local).U_rev
          ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₁ =
        (phase2Schedule δ₀ V_used S₀ hS₀_local).U_rev
          ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₂ :=
      congrArg Phase2State.U hst
    dsimp only
    simp only [hce_eq, hU_eq]
    have hsum_eq' :
        (∑ u ∈ (phase2Schedule δ₀ V_used S₀ hS₀_local).U_rev
            ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₂,
            psiB ω₁.1 ω₁.2.1 (L_max n) (ω₁.1 true u) ^ 2) =
        (∑ u ∈ (phase2Schedule δ₀ V_used S₀ hS₀_local).U_rev
            ⟨t0, Nat.lt_succ_of_le (macroStartTime_le_total n δ₀ m (le_of_lt q.isLt))⟩ ω₂,
            psiB ω₂.1 ω₂.2.1 (L_max n) (ω₂.1 true u) ^ 2) := by
      change (∑ u ∈ (phase2Run δ₀ V_used S₀ ω₂ t0).U, psiB ω₁.1 ω₁.2.1 (L_max n) (ω₁.1 true u) ^ 2) =
        (∑ u ∈ (phase2Run δ₀ V_used S₀ ω₂ t0).U, psiB ω₂.1 ω₂.2.1 (L_max n) (ω₂.1 true u) ^ 2)
      rw [hst] at hsum_eq
      exact hsum_eq
    rw [hsum_eq']
  have hEnu : eventEnu n ω₁.1 ω₁.2.1 ↔ eventEnu n ω₂.1 ω₂.2.1 := by
    unfold eventEnu nuDist
    simp only [hmatMB]
  have hEZ2 : eventEZ2 n ω₁.1 ω₁.2.1 ↔ eventEZ2 n ω₂.1 ω₂.2.1 := by
    unfold eventEZ2 Z_d2
    simp only [hmatMB]
  have hEpad : eventEpad n (phase2Run δ₀ V_used S₀ ω₁ t0).U ω₁.1 ω₁.2.1 ↔
      eventEpad n (phase2Run δ₀ V_used S₀ ω₂ t0).U ω₂.1 ω₂.2.1 := by
    have hK : ∀ Z, matQUKilled ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0).U Z =
        matQUKilled ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₂ t0).U Z := by
      intro Z; funext x y; unfold matQUKilled; rw [hmatQU]
    simp only [eventEpad, hK]
  have hEpre : eventEpre n (macroBlockLen n δ₀ (m.1 + 1)) (phase2Run δ₀ V_used S₀ ω₁ t0).U ω₁.1 ω₁.2.1 ↔
      eventEpre n (macroBlockLen n δ₀ (m.1 + 1)) (phase2Run δ₀ V_used S₀ ω₂ t0).U ω₂.1 ω₂.2.1 := by
    have hfilt : ∀ u v,
        Finset.univ.filter (fun x => survivesInBU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0).U u x ∧
          applyWord ω₁.1 u x = v) =
        Finset.univ.filter (fun x => survivesInBU ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₂ t0).U u x ∧
          applyWord ω₂.1 u x = v) := by
      intro u v; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs, heq⟩; exact ⟨(hsurv u x).1.mp hs, (hsurv u x).2 hs ▸ heq⟩
      · rintro ⟨hs, heq⟩; have hs1 := (hsurv u x).1.mpr hs; exact ⟨hs1, ((hsurv u x).2 hs1).trans heq⟩
    simp only [eventEpre, hfilt]
  have hEcoll : eventEcoll n (macroBlockLen n δ₀ (m.1 + 1)) (phase2Run δ₀ V_used S₀ ω₁ t0).U ω₁.1 ω₁.2.1 ↔
      eventEcoll n (macroBlockLen n δ₀ (m.1 + 1)) (phase2Run δ₀ V_used S₀ ω₂ t0).U ω₂.1 ω₂.2.1 := by
    have hfilt : ∀ w₁ w₂,
        Finset.univ.filter (fun y =>
          survivesInBU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0).U w₁ y ∧
          survivesInBU ω₁.1 ω₁.2.1 (phase2Run δ₀ V_used S₀ ω₁ t0).U w₂ y ∧
          applyWord ω₁.1 w₁ y = applyWord ω₁.1 w₂ y) =
        Finset.univ.filter (fun y =>
          survivesInBU ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₂ t0).U w₁ y ∧
          survivesInBU ω₂.1 ω₂.2.1 (phase2Run δ₀ V_used S₀ ω₂ t0).U w₂ y ∧
          applyWord ω₂.1 w₁ y = applyWord ω₂.1 w₂ y) := by
      intro w₁ w₂; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs1, hs2, heq⟩
        exact ⟨(hsurv w₁ y).1.mp hs1, (hsurv w₂ y).1.mp hs2, by rw [← (hsurv w₁ y).2 hs1, ← (hsurv w₂ y).2 hs2, heq]⟩
      · rintro ⟨hs1, hs2, heq⟩
        have h1 := (hsurv w₁ y).1.mpr hs1
        have h2 := (hsurv w₂ y).1.mpr hs2
        exact ⟨h1, h2, by rw [(hsurv w₁ y).2 h1, (hsurv w₂ y).2 h2, heq]⟩
    simp only [eventEcoll, hfilt]
  have hEDR : eventEDR n ω₁.1 ω₁.2.1 ↔ eventEDR n ω₂.1 ω₂.2.1 := by
    have hbs := isBlueSafe_and_applyWord_congr_blueObs hbo
    have hD : ∀ w, blueSafeStarts ω₁.1 ω₁.2.1 w = blueSafeStarts ω₂.1 ω₂.2.1 w := by
      intro w; ext y; simp only [blueSafeStarts, Finset.mem_filter, Finset.mem_univ, true_and, (hbs w y).1]
    have hDR : ∀ w, blueSafeRedEnds ω₁.1 ω₁.2.1 w = blueSafeRedEnds ω₂.1 ω₂.2.1 w := by
      intro w; ext y; simp only [blueSafeRedEnds, Finset.mem_filter]
      constructor
      · rintro ⟨hy, hred⟩
        have hy1 : isBlueSafe ω₁.1 ω₁.2.1 w y := (Finset.mem_filter.mp hy).2
        refine ⟨hD w ▸ hy, ?_⟩
        rw [← (hbs w y).2 hy1, ← hχ]; exact hred
      · rintro ⟨hy, hred⟩
        have hy1 : isBlueSafe ω₁.1 ω₁.2.1 w y := (Finset.mem_filter.mp ((hD w).symm ▸ hy)).2
        refine ⟨(hD w).symm ▸ hy, ?_⟩
        rw [(hbs w y).2 hy1, hχ]; exact hred
    simp only [eventEDR, hD, hDR]
  unfold macroGoodEvent
  refine and_congr hgb (and_congr hGres (and_congr hEnu (and_congr hEZ2
    (and_congr hEpad (and_congr hEpre (and_congr hEcoll (and_congr hEDR ?_)))))))
  rw [hst]

/-- Epoch `m` reveal Azuma–Hoeffding tail (`≤ n^{-10}`). -/
private lemma epoch_reveal_azuma {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) :
    let S := phase2Schedule δ₀ V_used S₀ hS₀_local
    let Qm := QEpoch n δ₀ (m.1 + 1)
    let Lm := macroBlockLen n δ₀ (m.1 + 1)
    let sm := sEpoch n δ₀ (m.1 + 1)
    open Classical in
    S.jointProb.prob (fun ω =>
      (295 / 1000 : ℝ) * ((Qm * Lm : ℕ) : ℝ) * sm <
        ∑ q : Fin Qm, if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
          (macroRevealCard δ₀ V_used S₀ m q ω : ℝ) else 0) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  set S := phase2Schedule δ₀ V_used S₀ hS₀_local
  set Qm := QEpoch n δ₀ (m.1 + 1)
  set Lm := macroBlockLen n δ₀ (m.1 + 1)
  set sm := sEpoch n δ₀ (m.1 + 1)
  have hsm_pos : 0 < sm := by
    have h1 : (40000000 : ℝ) ≤ sEpoch n δ₀ (M_epochs n) := le_trans (le_max_left _ _) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sm := sEpoch_antitone n (le_of_lt hadm.2.1) m.isLt
    linarith
  have hLm_pos : 0 < (Lm : ℝ) := by
    have hL : 0 < L_macro n := by unfold L_macro D_nu; omega
    have : 0 < Lm := by unfold Lm macroBlockLen; omega
    exact Nat.cast_pos.mpr this
  have hQm_pos : 0 < (Qm : ℝ) := by
    have hB_pos : 0 < (B_macro n : ℝ) := by
      unfold B_macro
      have hlog2 := log2Real_ge_500 hadm.1
      exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
    have : 0 < Qm := Nat.ceil_pos.mpr (div_pos (by linarith) hB_pos)
    exact Nat.cast_pos.mpr this
  let π : ∀ k : Fin (Qm + 1), (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) →
      phase2ObsType n (macroStartTime n δ₀ m k.1) :=
    fun k ω => phase2Obs δ₀ V_used S₀ (macroStartTime n δ₀ m k.1) ω
  let D : Fin Qm → (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → ℝ :=
    fun q ω =>
      (if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
        (macroRevealCard δ₀ V_used S₀ m q ω : ℝ) else 0) -
      (286 / 1000 : ℝ) * (Lm : ℝ) * sm
  let a : Fin Qm → ℝ := fun _ => -(286 / 1000 : ℝ) * (Lm : ℝ) * sm
  let b : Fin Qm → ℝ := fun _ => (1714 / 1000 : ℝ) * (Lm : ℝ) * sm
  have href : ∀ (k : Fin Qm) ω₁ ω₂, π k.succ ω₁ = π k.succ ω₂ → π k.castSucc ω₁ = π k.castSucc ω₂ :=
    fun k _ _ h => phase2Obs_refining_le δ₀ V_used S₀
      (by simp only [Fin.val_succ, Fin.val_castSucc, macroStartTime_succ]; omega) h
  have hadapt : ∀ (k : Fin Qm) ω₁ ω₂, π k.succ ω₁ = π k.succ ω₂ → D k ω₁ = D k ω₂ := by
    intro k ω₁ ω₂ h
    have hprev := href k ω₁ ω₂ h
    have hEq := macroGoodEvent_adapted V_used S₀ hS₀_local m k hprev
    have hst1 : phase2Run δ₀ V_used S₀ ω₁ (macroStartTime n δ₀ m k.1) =
        phase2Run δ₀ V_used S₀ ω₂ (macroStartTime n δ₀ m k.1) := by
      have := congrArg phase2ObsState hprev; simpa [π, phase2ObsState_eq] using this
    have hst2 : phase2Run δ₀ V_used S₀ ω₁ (macroStartTime n δ₀ m (k.1 + 1)) =
        phase2Run δ₀ V_used S₀ ω₂ (macroStartTime n δ₀ m (k.1 + 1)) := by
      have := congrArg phase2ObsState h; simpa [π, phase2ObsState_eq] using this
    simp only [D, hEq, macroRevealCard, hst1, hst2]
  have hbound : ∀ (k : Fin Qm) ω, a k ≤ D k ω ∧ D k ω ≤ b k := by
    intro k ω
    dsimp only [a, b, D]
    by_cases hE : macroGoodEvent δ₀ V_used S₀ hS₀_local m k ω
    · rw [if_pos hE]
      have hcard : (macroRevealCard δ₀ V_used S₀ m k ω : ℝ) ≤ 2 * (Lm : ℝ) * sm := by
        have h1 : (macroRevealCard δ₀ V_used S₀ m k ω : ℝ) ≤
            (Lm : ℝ) * ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m k.1)).S.card : ℝ) := by
          exact_mod_cast macroRevealCard_le δ₀ V_used S₀ m k ω
        have h2 : ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m k.1)).S.card : ℝ) ≤ 2 * sm :=
          hE.2.2.2.2.2.2.2.2.1
        nlinarith
      have hnn : (0 : ℝ) ≤ (macroRevealCard δ₀ V_used S₀ m k ω : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    · rw [if_neg hE]
      have hpos : 0 ≤ (Lm : ℝ) * sm := mul_nonneg (le_of_lt hLm_pos) (le_of_lt hsm_pos)
      constructor <;> linarith
  have hsuper : ∀ (k : Fin Qm) ω, S.jointProb.condExpect (π k.castSucc) (D k) ω ≤ 0 := by
    intro k ω
    exact condExpect_sub_const_le_zero S.jointProb (π k.castSucc)
      (fun ω' => if macroGoodEvent δ₀ V_used S₀ hS₀_local m k ω' then
        (macroRevealCard δ₀ V_used S₀ m k ω' : ℝ) else 0)
      ((286 / 1000 : ℝ) * (Lm : ℝ) * sm) ω
      (prop6_4_reveal_expect hadm V_used S₀ hS₀_local m k ω)
  set t : ℝ := (9 / 1000 : ℝ) * (Qm : ℝ) * (Lm : ℝ) * sm
  have ht : 0 ≤ t := by positivity
  have hden_eq : ∑ k : Fin Qm, (b k - a k) ^ 2 = (Qm : ℝ) * (2 * (Lm : ℝ) * sm) ^ 2 := by
    have hba : ∀ k : Fin Qm, b k - a k = 2 * (Lm : ℝ) * sm := fun _ => by dsimp only [a, b]; ring
    simp [hba]
  have hden : 0 < ∑ k : Fin Qm, (b k - a k) ^ 2 := by rw [hden_eq]; positivity
  calc S.jointProb.prob (fun ω =>
          (295 / 1000 : ℝ) * ((Qm * Lm : ℕ) : ℝ) * sm <
            ∑ q : Fin Qm, if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
              (macroRevealCard δ₀ V_used S₀ m q ω : ℝ) else 0)
      ≤ S.jointProb.prob (fun ω => t ≤ ∑ k : Fin Qm, D k ω) := by
        apply FinProb.prob_mono
        intro ω hω
        have hsumD : ∑ k : Fin Qm, D k ω =
            (∑ q : Fin Qm, if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
              (macroRevealCard δ₀ V_used S₀ m q ω : ℝ) else 0) -
            (Qm : ℝ) * ((286 / 1000 : ℝ) * (Lm : ℝ) * sm) := by
          simp [D, Finset.sum_sub_distrib]
        rw [hsumD]
        have hcast : ((Qm * Lm : ℕ) : ℝ) = (Qm : ℝ) * (Lm : ℝ) := by push_cast; ring
        rw [hcast] at hω
        dsimp only [t]
        linarith
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ k : Fin Qm, (b k - a k) ^ 2) :=
        FinProb.azuma_hoeffding_upper S.jointProb π href D a b hadapt hbound hsuper ht hden
    _ = Real.exp (-2 * ((45 / 10000 : ℝ) ^ 2) * (Qm : ℝ)) := by
        congr 1
        rw [hden_eq]
        have hLm_ne : (Lm : ℝ) ≠ 0 := ne_of_gt hLm_pos
        have hsm_ne : sm ≠ 0 := ne_of_gt hsm_pos
        have hQm_ne : (Qm : ℝ) ≠ 0 := ne_of_gt hQm_pos
        field_simp [t]
        ring
    _ ≤ (n : ℝ) ^ (-(10 : ℤ)) := (epoch_azuma_exp_le_inv_n10 hadm m).1

/-- Epoch `m` starvation Azuma–Hoeffding tail (`≤ n^{-10}`). -/
private lemma epoch_starvation_azuma {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) :
    let S := phase2Schedule δ₀ V_used S₀ hS₀_local
    let Qm := QEpoch n δ₀ (m.1 + 1)
    open Classical in
    S.jointProb.prob (fun ω =>
      (63 / 100 : ℝ) * ((Qm * B_macro n : ℕ) : ℝ) <
        ∑ q : Fin Qm, if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
          (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) else 0) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  set S := phase2Schedule δ₀ V_used S₀ hS₀_local
  set Qm := QEpoch n δ₀ (m.1 + 1)
  have hB_pos : 0 < (B_macro n : ℝ) := by
    unfold B_macro
    have hlog2 := log2Real_ge_500 hadm.1
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
  have hQm_pos : 0 < (Qm : ℝ) := by
    have h1 : (40000000 : ℝ) ≤ sEpoch n δ₀ (M_epochs n) := le_trans (le_max_left _ _) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_antitone n (le_of_lt hadm.2.1) m.isLt
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos (by linarith) hB_pos))
  let π : ∀ k : Fin (Qm + 1), (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) →
      phase2ObsType n (macroStartTime n δ₀ m k.1) :=
    fun k ω => phase2Obs δ₀ V_used S₀ (macroStartTime n δ₀ m k.1) ω
  let D : Fin Qm → (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → ℝ :=
    fun q ω =>
      (if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
        (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) else 0) -
      (58 / 100 : ℝ) * (B_macro n : ℝ)
  let a : Fin Qm → ℝ := fun _ => -(58 / 100 : ℝ) * (B_macro n : ℝ)
  let b : Fin Qm → ℝ := fun _ => (42 / 100 : ℝ) * (B_macro n : ℝ)
  have href : ∀ (k : Fin Qm) ω₁ ω₂, π k.succ ω₁ = π k.succ ω₂ → π k.castSucc ω₁ = π k.castSucc ω₂ :=
    fun k _ _ h => phase2Obs_refining_le δ₀ V_used S₀
      (by simp only [Fin.val_succ, Fin.val_castSucc, macroStartTime_succ]; omega) h
  have hadapt : ∀ (k : Fin Qm) ω₁ ω₂, π k.succ ω₁ = π k.succ ω₂ → D k ω₁ = D k ω₂ := by
    intro k ω₁ ω₂ h
    have hprev := href k ω₁ ω₂ h
    have hEq := macroGoodEvent_adapted V_used S₀ hS₀_local m k hprev
    have hchi : ω₁.2.1 = ω₂.2.1 := by
      have h0 := phase2Obs_refining_le δ₀ V_used S₀ (Nat.zero_le _) h
      exact (blueObs_eq_iff.mp (congrArg Prod.fst h0)).2.1
    have hstarv : macroStarvedCount δ₀ V_used S₀ m k ω₁ = macroStarvedCount δ₀ V_used S₀ m k ω₂ := by
      unfold macroStarvedCount
      congr 1
      ext r
      have htr : stepStartTime n δ₀ m k.1 r.1 ≤ macroStartTime n δ₀ m (k.1 + 1) := by
        rw [macroStartTime_succ]
        unfold stepStartTime macroBlockLen
        have hr : r.1 ≤ B_macro n := le_of_lt r.isLt
        nlinarith
      have hobs_r := phase2Obs_refining_le δ₀ V_used S₀ htr h
      have hst_r : phase2Run δ₀ V_used S₀ ω₁ (stepStartTime n δ₀ m k.1 r.1) =
          phase2Run δ₀ V_used S₀ ω₂ (stepStartTime n δ₀ m k.1 r.1) := by
        have := congrArg phase2ObsState hobs_r; simpa [phase2ObsState_eq] using this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [isStarvedStep]
      rw [hst_r, hchi]
    simp only [D, hEq, hstarv]
  have hbound : ∀ (k : Fin Qm) ω, a k ≤ D k ω ∧ D k ω ≤ b k := by
    intro k ω
    dsimp only [a, b, D]
    by_cases hE : macroGoodEvent δ₀ V_used S₀ hS₀_local m k ω
    · rw [if_pos hE]
      have hcard : (macroStarvedCount δ₀ V_used S₀ m k ω : ℝ) ≤ (B_macro n : ℝ) := by
        exact_mod_cast macroStarvedCount_le δ₀ V_used S₀ m k ω
      have hnn : (0 : ℝ) ≤ (macroStarvedCount δ₀ V_used S₀ m k ω : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith
    · rw [if_neg hE]
      constructor <;> linarith
  have hsuper : ∀ (k : Fin Qm) ω, S.jointProb.condExpect (π k.castSucc) (D k) ω ≤ 0 := by
    intro k ω
    exact condExpect_sub_const_le_zero S.jointProb (π k.castSucc)
      (fun ω' => if macroGoodEvent δ₀ V_used S₀ hS₀_local m k ω' then
        (macroStarvedCount δ₀ V_used S₀ m k ω' : ℝ) else 0)
      ((58 / 100 : ℝ) * (B_macro n : ℝ)) ω
      (prop6_4_starvation_expect hadm V_used S₀ hS₀_local m k ω)
  set t : ℝ := (5 / 100 : ℝ) * (Qm : ℝ) * (B_macro n : ℝ)
  have ht : 0 ≤ t := by positivity
  have hden_eq : ∑ k : Fin Qm, (b k - a k) ^ 2 = (Qm : ℝ) * (B_macro n : ℝ) ^ 2 := by
    have hba : ∀ k : Fin Qm, b k - a k = (B_macro n : ℝ) := fun _ => by dsimp only [a, b]; ring
    simp [hba]
  have hden : 0 < ∑ k : Fin Qm, (b k - a k) ^ 2 := by rw [hden_eq]; positivity
  calc S.jointProb.prob (fun ω =>
          (63 / 100 : ℝ) * ((Qm * B_macro n : ℕ) : ℝ) <
            ∑ q : Fin Qm, if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
              (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) else 0)
      ≤ S.jointProb.prob (fun ω => t ≤ ∑ k : Fin Qm, D k ω) := by
        apply FinProb.prob_mono
        intro ω hω
        have hsumD : ∑ k : Fin Qm, D k ω =
            (∑ q : Fin Qm, if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
              (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) else 0) -
            (Qm : ℝ) * ((58 / 100 : ℝ) * (B_macro n : ℝ)) := by
          simp [D, Finset.sum_sub_distrib]
        rw [hsumD]
        have hcast : ((Qm * B_macro n : ℕ) : ℝ) = (Qm : ℝ) * (B_macro n : ℝ) := by push_cast; ring
        rw [hcast] at hω
        dsimp only [t]
        linarith
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ k : Fin Qm, (b k - a k) ^ 2) :=
        FinProb.azuma_hoeffding_upper S.jointProb π href D a b hadapt hbound hsuper ht hden
    _ = Real.exp (-2 * ((5 / 100 : ℝ) ^ 2) * (Qm : ℝ)) := by
        congr 1
        rw [hden_eq]
        have hB_ne : (B_macro n : ℝ) ≠ 0 := ne_of_gt hB_pos
        have hQm_ne : (Qm : ℝ) ≠ 0 := ne_of_gt hQm_pos
        field_simp [t]
        ring
    _ ≤ (n : ℝ) ^ (-(10 : ℤ)) := (epoch_azuma_exp_le_inv_n10 hadm m).2.1

/-- Epoch `m` good-step merge Azuma–Hoeffding tail (`≤ n^{-10}`). -/
private lemma epoch_merge_azuma {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (m : Fin (M_epochs n)) :
    let S := phase2Schedule δ₀ V_used S₀ hS₀_local
    let Tm := QEpoch n δ₀ (m.1 + 1) * B_macro n
    open Classical in
    S.jointProb.prob (fun ω =>
      (5 / 10000 : ℝ) * (Tm : ℝ) ≤
        ∑ j : Fin Tm,
          if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then
            (83 / 10000 : ℝ) -
              (if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0)
          else 0) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  set S := phase2Schedule δ₀ V_used S₀ hS₀_local
  set Tm := QEpoch n δ₀ (m.1 + 1) * B_macro n
  have hB_pos_nat : 0 < B_macro n := by
    unfold B_macro
    have hlog2 := log2Real_ge_500 hadm.1
    exact Nat.ceil_pos.mpr (by linarith)
  have hTm_pos : 0 < (Tm : ℝ) := by
    have hB_pos : 0 < (B_macro n : ℝ) := Nat.cast_pos.mpr hB_pos_nat
    have h1 : (40000000 : ℝ) ≤ sEpoch n δ₀ (M_epochs n) := le_trans (le_max_left _ _) hadm.2.2.2.2.2
    have h2 : sEpoch n δ₀ (M_epochs n) ≤ sEpoch n δ₀ (m.1 + 1) := sEpoch_antitone n (le_of_lt hadm.2.1) m.isLt
    have hQm_pos : 0 < QEpoch n δ₀ (m.1 + 1) := Nat.ceil_pos.mpr (div_pos (by linarith) hB_pos)
    exact Nat.cast_pos.mpr (Nat.mul_pos hQm_pos hB_pos_nat)
  let π : ∀ k : Fin (Tm + 1), (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) →
      phase2ObsType n (epochStepStartTime n δ₀ m k.1) :=
    fun k ω => phase2Obs δ₀ V_used S₀ (epochStepStartTime n δ₀ m k.1) ω
  let D : Fin Tm → (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → ℝ :=
    fun j ω =>
      if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then
        (83 / 10000 : ℝ) -
          (if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0)
      else 0
  let a : Fin Tm → ℝ := fun _ => -1
  let b : Fin Tm → ℝ := fun _ => 1
  have href : ∀ (k : Fin Tm) ω₁ ω₂, π k.succ ω₁ = π k.succ ω₂ → π k.castSucc ω₁ = π k.castSucc ω₂ :=
    fun k _ _ h => phase2Obs_refining_le δ₀ V_used S₀ (epochStepStartTime_mono n δ₀ m (Nat.le_succ k.1)) h
  have hstep_le_succ : ∀ k : Fin Tm,
      stepStartTime n δ₀ m (k.1 / B_macro n) (k.1 % B_macro n) + (1 + dEpoch n δ₀ (m.1 + 1)) ≤
        epochStepStartTime n δ₀ m (k.1 + 1) :=
    fun k => stepStartTime_add_step_le_epochStepStartTime_succ n δ₀ m hB_pos_nat k.isLt
  have hadapt : ∀ (k : Fin Tm) ω₁ ω₂, π k.succ ω₁ = π k.succ ω₂ → D k ω₁ = D k ω₂ := by
    intro k ω₁ ω₂ h
    have h0 := phase2Obs_refining_le δ₀ V_used S₀ (Nat.zero_le _) h
    have hbo : blueObs ω₁.1 ω₁.2.1 = blueObs ω₂.1 ω₂.2.1 := congrArg Prod.fst h0
    have hchi : ω₁.2.1 = ω₂.2.1 := (blueObs_eq_iff.mp hbo).2.1
    have hgb : goodBlueEvent n (D_max n δ₀) ω₁.1 ω₁.2.1 ↔ goodBlueEvent n (D_max n δ₀) ω₂.1 ω₂.2.1 :=
      (blueGraph_congr_blueObs hbo).2.2.2.2.2 (D_max n δ₀)
    have hobs_end := phase2Obs_refining_le δ₀ V_used S₀ (hstep_le_succ k) h
    have hobs_start := phase2Obs_refining_le δ₀ V_used S₀
      (le_trans (Nat.le_add_right _ _) (hstep_le_succ k)) h
    have hst_start : phase2Run δ₀ V_used S₀ ω₁ (stepStartTime n δ₀ m (k.1 / B_macro n) (k.1 % B_macro n)) =
        phase2Run δ₀ V_used S₀ ω₂ (stepStartTime n δ₀ m (k.1 / B_macro n) (k.1 % B_macro n)) := by
      have := congrArg phase2ObsState hobs_start; simpa [phase2ObsState_eq] using this
    have hst_end : phase2Run δ₀ V_used S₀ ω₁ (stepStartTime n δ₀ m (k.1 / B_macro n) (k.1 % B_macro n) + (1 + dEpoch n δ₀ (m.1 + 1))) =
        phase2Run δ₀ V_used S₀ ω₂ (stepStartTime n δ₀ m (k.1 / B_macro n) (k.1 % B_macro n) + (1 + dEpoch n δ₀ (m.1 + 1))) := by
      have := congrArg phase2ObsState hobs_end; simpa [phase2ObsState_eq] using this
    dsimp only [D]
    have hg_iff : isGoodStep δ₀ V_used S₀ m (k.1 / B_macro n) (k.1 % B_macro n) ω₁ ↔
        isGoodStep δ₀ V_used S₀ m (k.1 / B_macro n) (k.1 % B_macro n) ω₂ := by
      dsimp only [isGoodStep]; rw [hgb, hst_start, hchi]
    have hm_iff : isMergeStep δ₀ V_used S₀ m (k.1 / B_macro n) (k.1 % B_macro n) ω₁ ↔
        isMergeStep δ₀ V_used S₀ m (k.1 / B_macro n) (k.1 % B_macro n) ω₂ := by
      dsimp only [isMergeStep]; rw [hg_iff, hst_start, hst_end]
    simp only [hg_iff, hm_iff]
  have hbound : ∀ (k : Fin Tm) ω, a k ≤ D k ω ∧ D k ω ≤ b k := by
    intro k ω
    dsimp only [a, b, D]
    split_ifs <;> constructor <;> norm_num
  have hsuper : ∀ (k : Fin Tm) ω, S.jointProb.condExpect (π k.castSucc) (D k) ω ≤ 0 := by
    intro k ω
    exact good_step_merge_condExpect_le_zero hadm V_used S₀ hS₀_local m k ω
  set t : ℝ := (5 / 10000 : ℝ) * (Tm : ℝ)
  have ht : 0 ≤ t := by positivity
  have hden_eq : ∑ k : Fin Tm, (b k - a k) ^ 2 = 4 * (Tm : ℝ) := by
    have hba : ∀ k : Fin Tm, (b k - a k) ^ 2 = 4 := fun _ => by dsimp only [a, b]; norm_num
    simp [hba, mul_comm]
  have hden : 0 < ∑ k : Fin Tm, (b k - a k) ^ 2 := by rw [hden_eq]; positivity
  calc S.jointProb.prob (fun ω => t ≤ ∑ j : Fin Tm, D j ω)
      ≤ Real.exp (-2 * t ^ 2 / ∑ k : Fin Tm, (b k - a k) ^ 2) :=
        FinProb.azuma_hoeffding_upper S.jointProb π href D a b hadapt hbound hsuper ht hden
    _ = Real.exp (-(1 / 8000000 : ℝ) * (Tm : ℝ)) := by
        congr 1
        rw [hden_eq]
        have hTm_ne : (Tm : ℝ) ≠ 0 := ne_of_gt hTm_pos
        field_simp [t]
        ring
    _ ≤ (n : ℝ) ^ (-(10 : ℤ)) := (epoch_azuma_exp_le_inv_n10 hadm m).2.2

/-! ## Section 7: Global Union Bound, Epoch Induction & Proof of `phase2_contraction` -/

/-- Global good event failure bound. -/
private lemma prob_not_globalGoodEvent {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A') :
    let S := phase2Schedule δ₀ V_used S₀ hS₀_local
    S.jointProb.prob (fun ω => ¬ globalGoodEvent δ₀ V_used S₀ hS₀_local ω) ≤
      2 * (n : ℝ) ^ (-(9 : ℝ) / 2) +
      (3 / 1000000 : ℝ) / ((L_max n : ℝ) + 1) * (n : ℝ) ^ (-(9 : ℝ) / 2) +
      8 * (n : ℝ) ^ (-(10 : ℤ)) +
      (n : ℝ) ^ (-(12 : ℤ)) := by
  set S := phase2Schedule δ₀ V_used S₀ hS₀_local
  have hn2 : 2 ≤ n := le_trans two_le_N0 hadm.1
  have hP1 : S.jointProb.prob (fun ω => ¬ goodPreimageEvent n (L_max n) (K_pre n) ω.1) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
    rw [jointProb_dfa_eq S (fun A => ¬ goodPreimageEvent n (L_max n) (K_pre n) A)]
    exact prob_not_G_pre_Lmax n hn2
  have hP2 : S.jointProb.prob (fun ω => ¬ goodPreimageEvent n (D_pair n) (K_pair n) ω.1) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
    rw [jointProb_dfa_eq S (fun A => ¬ goodPreimageEvent n (D_pair n) (K_pair n) A)]
    exact prob_not_G_pre_Dpair n hn2
  have hP3 : S.jointProb.prob (fun ω => ¬ goodCycleEvent n (L_max n) ω.1) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
    rw [jointProb_dfa_eq S (fun A => ¬ goodCycleEvent n (L_max n) A)]
    exact prob_not_G_cyc_Lmax n hadm.1
  have hP4 : S.jointProb.prob (fun ω =>
      goodPreimageEvent n (D_pair n) (K_pair n) ω.1 ∧ ¬ goodBlueEvent n (D_max n δ₀) ω.1 ω.2.1) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
    calc S.jointProb.prob (fun ω =>
            goodPreimageEvent n (D_pair n) (K_pair n) ω.1 ∧ ¬ goodBlueEvent n (D_max n δ₀) ω.1 ω.2.1)
        ≤ S.jointProb.prob (fun ω =>
            goodPreimageEvent n (D_max n δ₀) (K_pair n) ω.1 ∧ ¬ goodBlueEvent n (D_max n δ₀) ω.1 ω.2.1) := by
          apply FinProb.prob_mono
          intro ω ⟨hpre, hnb⟩
          refine ⟨fun z w hw1 hw2 => hpre z w hw1 (le_trans hw2 (D_max_le_D_pair hadm)), hnb⟩
      _ = (dfaColorProb n thetaBlue thetaBlue_nonneg thetaBlue_le_one).prob
            (fun p => goodPreimageEvent n (D_max n δ₀) (K_pair n) p.1 ∧ ¬ goodBlueEvent n (D_max n δ₀) p.1 p.2) :=
          jointProb_dfaColor_eq S (fun p =>
            goodPreimageEvent n (D_max n δ₀) (K_pair n) p.1 ∧ ¬ goodBlueEvent n (D_max n δ₀) p.1 p.2)
      _ ≤ (n : ℝ) ^ (-(10 : ℤ)) :=
          prob_not_goodBlueEvent n (D_max n δ₀) hadm.1 (D_max_pos n δ₀) hadm.2.2.2.1
  have hL5 := lemma5_1_concentration n hadm.1
  have hP5 : S.jointProb.prob (fun ω =>
      goodPreimageEvent n (L_max n) (K_pre n) ω.1 ∧ ¬ eventEnu n ω.1 ω.2.1) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
    rw [jointProb_dfaColor_eq S (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventEnu n p.1 p.2)]
    exact hL5.2.2.2.2.1
  have hP6 : S.jointProb.prob (fun ω =>
      goodPreimageEvent n (L_max n) (K_pre n) ω.1 ∧ ¬ eventEZ2 n ω.1 ω.2.1) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
    rw [jointProb_dfaColor_eq S (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventEZ2 n p.1 p.2)]
    exact hL5.2.2.2.2.2
  have hP7 : S.jointProb.prob (fun ω => ¬ eventGmix n ω.1 ω.2.1) ≤
      (3 / 1000000 : ℝ) / ((L_max n : ℝ) + 1) * (n : ℝ) ^ (-(9 : ℝ) / 2) := by
    have hm := theorem5_2_mixing_excision n hadm.1
    rw [jointProb_dfaColor_eq S (fun p => ¬ eventGmix n p.1 p.2)]
    have hpos : (0 : ℝ) < ((L_max n : ℝ) + 1) / (3 / 1000000 : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hm (le_of_lt (inv_pos.mpr hpos))
    have hinv : (((L_max n : ℝ) + 1) / (3 / 1000000 : ℝ))⁻¹ =
        (3 / 1000000 : ℝ) / ((L_max n : ℝ) + 1) := by field_simp
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul, hinv] at hmul
    exact hmul
  have hP8 : S.jointProb.prob (fun ω => ¬ ∀ t : Fin (phase2TotalLen n δ₀ + 1),
      eventGres S epsRev t ω) ≤ 2 * (n : ℝ) ^ (-(9 : ℝ) / 2) :=
    theorem5_3_prob hadm.1 S (epsRev_lower_bound_for_thm53 hadm.1) epsRev_le_ten_neg5
  have hP9 : S.jointProb.prob (fun ω =>
      goodCycleEvent n (L_max n) ω.1 ∧ goodPreimageEvent n (L_max n) (K_pre n) ω.1 ∧
      ¬ eventEDR n ω.1 ω.2.1) ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := by
    rw [jointProb_dfaColor_eq S (fun p =>
      goodCycleEvent n (L_max n) p.1 ∧ goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
      ¬ eventEDR n p.1 p.2)]
    exact lemma6_3_eventEDR n hadm.1
  let G1 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => ¬ goodPreimageEvent n (L_max n) (K_pre n) ω.1
  let G2 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => ¬ goodPreimageEvent n (D_pair n) (K_pair n) ω.1
  let G3 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => ¬ goodCycleEvent n (L_max n) ω.1
  let G4 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => goodPreimageEvent n (D_pair n) (K_pair n) ω.1 ∧ ¬ goodBlueEvent n (D_max n δ₀) ω.1 ω.2.1
  let G5 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => goodPreimageEvent n (L_max n) (K_pre n) ω.1 ∧ ¬ eventEnu n ω.1 ω.2.1
  let G6 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => goodPreimageEvent n (L_max n) (K_pre n) ω.1 ∧ ¬ eventEZ2 n ω.1 ω.2.1
  let G7 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => ¬ eventGmix n ω.1 ω.2.1
  let G8 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => ¬ ∀ t : Fin (phase2TotalLen n δ₀ + 1), eventGres S epsRev t ω
  let G9 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => goodCycleEvent n (L_max n) ω.1 ∧ goodPreimageEvent n (L_max n) (K_pre n) ω.1 ∧ ¬ eventEDR n ω.1 ω.2.1
  have hsub : ∀ ω, ¬ globalGoodEvent δ₀ V_used S₀ hS₀_local ω →
      G1 ω ∨ G2 ω ∨ G3 ω ∨ G4 ω ∨ G5 ω ∨ G6 ω ∨ G7 ω ∨ G8 ω ∨ G9 ω := by
    intro ω hnot
    by_contra h
    dsimp only [G1, G2, G3, G4, G5, G6, G7, G8, G9] at h
    push Not at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact hnot ⟨h1, h2, h3, h4 h2, h5 h1, h6 h1, h7, h8, h9 h3 h1⟩
  have hle := FinProb.prob_mono S.jointProb hsub
  have hu1 := FinProb.prob_or_le S.jointProb G1 (fun ω => G2 ω ∨ G3 ω ∨ G4 ω ∨ G5 ω ∨ G6 ω ∨ G7 ω ∨ G8 ω ∨ G9 ω)
  have hu2 := FinProb.prob_or_le S.jointProb G2 (fun ω => G3 ω ∨ G4 ω ∨ G5 ω ∨ G6 ω ∨ G7 ω ∨ G8 ω ∨ G9 ω)
  have hu3 := FinProb.prob_or_le S.jointProb G3 (fun ω => G4 ω ∨ G5 ω ∨ G6 ω ∨ G7 ω ∨ G8 ω ∨ G9 ω)
  have hu4 := FinProb.prob_or_le S.jointProb G4 (fun ω => G5 ω ∨ G6 ω ∨ G7 ω ∨ G8 ω ∨ G9 ω)
  have hu5 := FinProb.prob_or_le S.jointProb G5 (fun ω => G6 ω ∨ G7 ω ∨ G8 ω ∨ G9 ω)
  have hu6 := FinProb.prob_or_le S.jointProb G6 (fun ω => G7 ω ∨ G8 ω ∨ G9 ω)
  have hu7 := FinProb.prob_or_le S.jointProb G7 (fun ω => G8 ω ∨ G9 ω)
  have hu8 := FinProb.prob_or_le S.jointProb G8 G9
  have hP1' : S.jointProb.prob G1 ≤ (n : ℝ) ^ (-(10 : ℤ)) := hP1
  have hP2' : S.jointProb.prob G2 ≤ (n : ℝ) ^ (-(12 : ℤ)) := hP2
  have hP3' : S.jointProb.prob G3 ≤ (n : ℝ) ^ (-(10 : ℤ)) := hP3
  have hP4' : S.jointProb.prob G4 ≤ (n : ℝ) ^ (-(10 : ℤ)) := hP4
  have hP5' : S.jointProb.prob G5 ≤ (n : ℝ) ^ (-(10 : ℤ)) := hP5
  have hP6' : S.jointProb.prob G6 ≤ (n : ℝ) ^ (-(10 : ℤ)) := hP6
  have hP7' : S.jointProb.prob G7 ≤ (3 / 1000000 : ℝ) / ((L_max n : ℝ) + 1) * (n : ℝ) ^ (-(9 : ℝ) / 2) := hP7
  have hP8' : S.jointProb.prob G8 ≤ 2 * (n : ℝ) ^ (-(9 : ℝ) / 2) := hP8
  have hP9' : S.jointProb.prob G9 ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := hP9
  have h10_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-(10 : ℤ)) := zpow_nonneg (Nat.cast_nonneg _) _
  linarith only [hle, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8,
    hP1', hP2', hP3', hP4', hP5', hP6', hP7', hP8', hP9', h10_nn]

/-- Deterministic epoch induction: on `E_init`, `globalGoodEvent`, and all `3 M` per-epoch
Azuma events, `|S|` contracts to `≤ sEpoch n δ₀ (M_epochs n)` by time `phase2TotalLen n δ₀`. -/
private lemma phase2_deterministic_contraction {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n)) (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀)
    (hV0 : ((V_used (ω.1 false)).card : ℝ) ≤ (1 / 100 : ℝ) * epsRev * (n : ℝ))
    (hS0 : ((S₀ ω.1).card : ℝ) ≤ δ₀ * Real.sqrt (n : ℝ))
    (hglob : globalGoodEvent δ₀ V_used S₀ hS₀_local ω)
    (hrev : ∀ m : Fin (M_epochs n),
      open Classical in
      (∑ q : Fin (QEpoch n δ₀ (m.1 + 1)),
        if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
          (macroRevealCard δ₀ V_used S₀ m q ω : ℝ) else 0) ≤
        (295 / 1000 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * macroBlockLen n δ₀ (m.1 + 1) : ℕ) : ℝ) *
          sEpoch n δ₀ (m.1 + 1))
    (hstarv : ∀ m : Fin (M_epochs n),
      open Classical in
      (∑ q : Fin (QEpoch n δ₀ (m.1 + 1)),
        if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
          (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) else 0) ≤
        (63 / 100 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ))
    (hmerge : ∀ m : Fin (M_epochs n),
      open Classical in
      (∑ j : Fin (QEpoch n δ₀ (m.1 + 1) * B_macro n),
        if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then
          (83 / 10000 : ℝ) -
            (if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0)
        else 0) <
        (5 / 10000 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ)) :
    ((phase2Run δ₀ V_used S₀ ω (phase2TotalLen n δ₀)).S.card : ℝ) ≤
      sEpoch n δ₀ (M_epochs n) := by
  classical
  have hbudget := total_reveal_budget_le_epsRev hadm
  have hB_pos_nat : 0 < B_macro n := by
    unfold B_macro
    have hlog2 := log2Real_ge_500 hadm.1
    exact Nat.ceil_pos.mpr (by linarith)
  -- Induct on epoch index `k ≤ M_epochs n`
  have hind : ∀ k : ℕ, k ≤ M_epochs n →
      ((phase2Run δ₀ V_used S₀ ω (epochStartTime n δ₀ k)).S.card : ℝ) ≤ sEpoch n δ₀ k ∧
      ((phase2Run δ₀ V_used S₀ ω (epochStartTime n δ₀ k)).U.card : ℝ) ≤
        (1 / 100 : ℝ) * epsRev * (n : ℝ) +
          ∑ j ∈ Finset.Icc 1 k,
            (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j := by
    intro k
    induction k with
    | zero =>
        intro _
        rw [epochStartTime_zero, sEpoch_zero]
        refine ⟨hS0, ?_⟩
        simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
        have hU0 : ((phase2Run δ₀ V_used S₀ ω 0).U.card : ℝ) ≤ ((V_used (ω.1 false)).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        exact le_trans hU0 hV0
    | succ k ih =>
        intro hk
        obtain ⟨hSk, hUk⟩ := ih (Nat.le_of_succ_le hk)
        let m : Fin (M_epochs n) := ⟨k, hk⟩
        set Qm := QEpoch n δ₀ (k + 1)
        set Lm := macroBlockLen n δ₀ (k + 1)
        set sm := sEpoch n δ₀ (k + 1)
        have h2sm : sEpoch n δ₀ k = 2 * sm := by
          have := sEpoch_succ n δ₀ k; linarith
        have hS_macro : ∀ q : Fin Qm,
            ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).S.card : ℝ) ≤ 2 * sm := by
          intro q
          have hanti : ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q.1)).S.card : ℝ) ≤
              ((phase2Run δ₀ V_used S₀ ω (epochStartTime n δ₀ k)).S.card : ℝ) := by
            exact_mod_cast phase2Run_S_card_antitone δ₀ V_used S₀ ω
              (by unfold macroStartTime; exact Nat.le_add_right _ _)
          linarith
        have hprefix_budget :
            (1 / 100 : ℝ) * epsRev * (n : ℝ) +
              ∑ j ∈ Finset.Icc 1 (k + 1),
                (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j ≤
            epsRev * (n : ℝ) := by
          refine le_trans ?_ hbudget
          have hsub : Finset.Icc 1 (k + 1) ⊆ Finset.Icc 1 (M_epochs n) := by
            intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          have hsum_le :
              ∑ j ∈ Finset.Icc 1 (k + 1),
                (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j ≤
              ∑ j ∈ Finset.Icc 1 (M_epochs n),
                (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by
              have hs : 0 ≤ sEpoch n δ₀ j := by
                unfold sEpoch
                exact mul_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (le_of_lt hadm.2.1))
                  (Real.sqrt_nonneg _)
              positivity)
          linarith
        have hIcc_succ :
            ∑ j ∈ Finset.Icc 1 (k + 1),
              (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j =
            (∑ j ∈ Finset.Icc 1 k,
              (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j) +
            (295 / 1000 : ℝ) * ((Qm * Lm : ℕ) : ℝ) * sm := by
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnotmem, add_comm]
        -- Inner induction over macro-blocks `q ≤ Qm`
        have hinner : ∀ q : ℕ, q ≤ Qm →
            ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q)).U.card : ℝ) =
              ((phase2Run δ₀ V_used S₀ ω (epochStartTime n δ₀ k)).U.card : ℝ) +
              ∑ q' ∈ Finset.univ.filter (fun q' : Fin Qm => q'.1 < q),
                (if macroGoodEvent δ₀ V_used S₀ hS₀_local m q' ω then
                  (macroRevealCard δ₀ V_used S₀ m q' ω : ℝ) else 0) ∧
            ∀ q' : Fin Qm, q'.1 < q → macroGoodEvent δ₀ V_used S₀ hS₀_local m q' ω := by
          intro q
          induction q with
          | zero =>
              intro _
              refine ⟨by simp [macroStartTime_zero, m], fun _ h => absurd h (Nat.not_lt_zero _)⟩
          | succ q ihq =>
              intro hq
              obtain ⟨hUq, hEq_prev⟩ := ihq (Nat.le_of_succ_le hq)
              let qFin : Fin Qm := ⟨q, hq⟩
              have hUq_le : ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q)).U.card : ℝ) ≤
                  epsRev * (n : ℝ) := by
                have hpart_le :
                    ∑ q' ∈ Finset.univ.filter (fun q' : Fin Qm => q'.1 < q),
                      (if macroGoodEvent δ₀ V_used S₀ hS₀_local m q' ω then
                        (macroRevealCard δ₀ V_used S₀ m q' ω : ℝ) else 0) ≤
                    ∑ q' : Fin Qm,
                      (if macroGoodEvent δ₀ V_used S₀ hS₀_local m q' ω then
                        (macroRevealCard δ₀ V_used S₀ m q' ω : ℝ) else 0) :=
                  Finset.sum_le_univ_sum_of_nonneg (fun q' => by split_ifs <;> positivity)
                have hrev_m := hrev m
                linarith
              have hEq_cur : macroGoodEvent δ₀ V_used S₀ hS₀_local m qFin ω :=
                macroGoodEvent_of_global hadm V_used S₀ hS₀_local m qFin ω hglob (hS_macro qFin) hUq_le
              have hfilt_succ :
                  Finset.univ.filter (fun q' : Fin Qm => q'.1 < q + 1) =
                  insert qFin (Finset.univ.filter (fun q' : Fin Qm => q'.1 < q)) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff, qFin]; omega
              have hnotmem : qFin ∉ Finset.univ.filter (fun q' : Fin Qm => q'.1 < q) := by
                simp [qFin]
              constructor
              · have hstepU : ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m (q + 1))).U.card : ℝ) =
                    ((phase2Run δ₀ V_used S₀ ω (macroStartTime n δ₀ m q)).U.card : ℝ) +
                      (macroRevealCard δ₀ V_used S₀ m qFin ω : ℝ) := by
                  exact_mod_cast U_card_macro_succ δ₀ V_used S₀ m qFin ω
                rw [hstepU, hUq, hfilt_succ, Finset.sum_insert hnotmem, if_pos hEq_cur]
                ring
              · intro q' hq'
                by_cases hlt : q'.1 < q
                · exact hEq_prev q' hlt
                · have hval : q'.1 = qFin.1 := by dsimp only [qFin]; omega
                  exact (Fin.ext hval) ▸ hEq_cur
        obtain ⟨hUQ, hEq_all⟩ := hinner Qm le_rfl
        have hfilt_all : Finset.univ.filter (fun q' : Fin Qm => q'.1 < Qm) = Finset.univ := by
          ext q'; simp [q'.isLt]
        rw [macroStartTime_Q, hfilt_all] at hUQ
        have hUk_succ : ((phase2Run δ₀ V_used S₀ ω (epochStartTime n δ₀ (k + 1))).U.card : ℝ) ≤
            (1 / 100 : ℝ) * epsRev * (n : ℝ) +
              ∑ j ∈ Finset.Icc 1 (k + 1),
                (295 / 1000 : ℝ) * ((QEpoch n δ₀ j * macroBlockLen n δ₀ j : ℕ) : ℝ) * sEpoch n δ₀ j := by
          have hrev_m := hrev m
          linarith
        refine ⟨?_, hUk_succ⟩
        -- Prove `|S(t_{k+1})| ≤ sm` by contradiction using `hstarv m` and `hmerge m`
        by_contra hS_gt
        have hS_gt' : sm < ((phase2Run δ₀ V_used S₀ ω (epochStartTime n δ₀ (k + 1))).S.card : ℝ) :=
          lt_of_not_ge hS_gt
        set Tm := Qm * B_macro n
        -- Every step `j : Fin Tm` has `|S(t_j)| > sm`, hence is either good or starved
        have hgood_or_starv : ∀ j : Fin Tm,
            isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω ∨
            isStarvedStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω := by
          intro j
          have ht_le : stepStartTime n δ₀ m (j.1 / B_macro n) (j.1 % B_macro n) ≤
              epochStartTime n δ₀ (k + 1) := by
            have hlt : j.1 < QEpoch n δ₀ (m.1 + 1) * B_macro n := j.isLt
            have := epochStepStartTime_mono n δ₀ m (le_of_lt hlt)
            simpa [epochStepStartTime, hlt] using this
          have hSj : sm < ((phase2Run δ₀ V_used S₀ ω
              (stepStartTime n δ₀ m (j.1 / B_macro n) (j.1 % B_macro n))).S.card : ℝ) := by
            have hanti : ((phase2Run δ₀ V_used S₀ ω (epochStartTime n δ₀ (k + 1))).S.card : ℝ) ≤
                ((phase2Run δ₀ V_used S₀ ω
                  (stepStartTime n δ₀ m (j.1 / B_macro n) (j.1 % B_macro n))).S.card : ℝ) := by
              exact_mod_cast phase2Run_S_card_antitone δ₀ V_used S₀ ω ht_le
            linarith
          by_cases hF : rEpoch n δ₀ (k + 1) ≤
              (freshRedSet ω.2.1 (phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m (j.1 / B_macro n) (j.1 % B_macro n))).S
                (phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m (j.1 / B_macro n) (j.1 % B_macro n))).U).card
          · exact Or.inl ⟨hglob.2.2.2.1, hSj, hF⟩
          · exact Or.inr ⟨hSj, lt_of_not_ge hF⟩
        -- Total starved steps `≤ 0.63 Tm`
        have hstarv_sum : (∑ j : Fin Tm,
            if isStarvedStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0) ≤
            (63 / 100 : ℝ) * (Tm : ℝ) := by
          have heq_sum : (∑ j : Fin Tm,
              if isStarvedStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0) =
              ∑ q : Fin Qm, (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) := by
            let e : Fin Qm × Fin (B_macro n) ≃ Fin Tm :=
              { toFun := fun p => ⟨p.1.1 * B_macro n + p.2.1, by
                  have h1 : p.1.1 + 1 ≤ Qm := p.1.isLt
                  have h2 : p.2.1 < B_macro n := p.2.isLt
                  calc p.1.1 * B_macro n + p.2.1
                      < p.1.1 * B_macro n + B_macro n := Nat.add_lt_add_left h2 _
                    _ = (p.1.1 + 1) * B_macro n := by ring
                    _ ≤ Qm * B_macro n := Nat.mul_le_mul_right _ h1⟩
                invFun := fun j =>
                  (⟨j.1 / B_macro n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.isLt)⟩,
                   ⟨j.1 % B_macro n, Nat.mod_lt j.1 hB_pos_nat⟩)
                left_inv := fun ⟨q, r⟩ => by
                  ext
                  · dsimp only
                    have h1 : q.1 * B_macro n ≤ q.1 * B_macro n + r.1 := Nat.le_add_right _ _
                    have h2 : q.1 * B_macro n + r.1 < (q.1 + 1) * B_macro n := by
                      have : (q.1 + 1) * B_macro n = q.1 * B_macro n + B_macro n := by ring
                      have := r.isLt; omega
                    exact Nat.div_eq_of_lt_le h1 h2
                  · dsimp only
                    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
                right_inv := fun j => by
                  apply Fin.ext; dsimp only
                  have hdm := Nat.div_add_mod j.1 (B_macro n)
                  rw [mul_comm] at hdm
                  exact hdm }
            rw [← Equiv.sum_comp e]
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl
            intro q _
            simp only [macroStarvedCount, Finset.card_filter, Nat.cast_sum]
            apply Finset.sum_congr rfl
            intro r _
            have hq_eq : (e (q, r)).1 / B_macro n = q.1 := by
              have := congrArg (fun p => p.1.1) (e.left_inv (q, r)); simpa [e] using this
            have hr_eq : (e (q, r)).1 % B_macro n = r.1 := by
              have := congrArg (fun p => p.2.1) (e.left_inv (q, r)); simpa [e] using this
            rw [hq_eq, hr_eq]
            split_ifs <;> simp
          rw [heq_sum]
          have hst_m := hstarv m
          have hAll : (∑ q : Fin Qm, if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
              (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) else 0) =
              ∑ q : Fin Qm, (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) := by
            apply Finset.sum_congr rfl
            intro q _; rw [if_pos (hEq_all q q.isLt)]
          linarith
        -- Good steps `≥ 0.37 Tm`
        have hgood_sum : (37 / 100 : ℝ) * (Tm : ℝ) ≤
            ∑ j : Fin Tm,
              if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0 := by
          have hge1 : ∀ j : Fin Tm, (1 : ℝ) ≤
              (if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0) +
              (if isStarvedStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0) := by
            intro j
            rcases hgood_or_starv j with hg | hs
            · rw [if_pos hg]; split_ifs <;> norm_num
            · rw [if_pos hs]; split_ifs <;> norm_num
          have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hge1 j)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Finset.sum_add_distrib] at hsum
          linarith
        -- Merge steps `≤ |S(t_k)| - |S(t_{k+1})| < sm ≤ Tm / 390`
        have hmerge_sum : (∑ j : Fin Tm,
            if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0) <
            (Tm : ℝ) / 390 := by
          have hdrop : ∀ r : ℕ, r ≤ Tm →
              (∑ j ∈ Finset.univ.filter (fun j : Fin Tm => j.1 < r),
                if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0) ≤
              ((phase2Run δ₀ V_used S₀ ω (epochStartTime n δ₀ k)).S.card : ℝ) -
              ((phase2Run δ₀ V_used S₀ ω (epochStepStartTime n δ₀ m r)).S.card : ℝ) := by
            intro r
            induction r with
            | zero =>
                intro _
                simp only [Finset.filter_false_of_mem (fun _ _ => Nat.not_lt_zero _), Finset.sum_empty]
                have hanti : ((phase2Run δ₀ V_used S₀ ω (epochStepStartTime n δ₀ m 0)).S.card : ℝ) ≤
                    ((phase2Run δ₀ V_used S₀ ω (epochStartTime n δ₀ k)).S.card : ℝ) := by
                  exact_mod_cast phase2Run_S_card_antitone δ₀ V_used S₀ ω (by
                    unfold epochStepStartTime
                    split_ifs
                    · unfold stepStartTime macroStartTime
                      exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
                    · exact epochStartTime_mono n δ₀ (Nat.le_succ k))
                linarith
            | succ r ihr =>
                intro hr
                have hprev := ihr (Nat.le_of_succ_le hr)
                let rFin : Fin Tm := ⟨r, hr⟩
                have hfilt : Finset.univ.filter (fun j : Fin Tm => j.1 < r + 1) =
                    insert rFin (Finset.univ.filter (fun j : Fin Tm => j.1 < r)) := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff, rFin]; omega
                have hnotmem : rFin ∉ Finset.univ.filter (fun j : Fin Tm => j.1 < r) := by simp [rFin]
                rw [hfilt, Finset.sum_insert hnotmem]
                have hr_eq : (if isMergeStep δ₀ V_used S₀ m (rFin.1 / B_macro n) (rFin.1 % B_macro n) ω
                    then (1 : ℝ) else 0) =
                    (if isMergeStep δ₀ V_used S₀ m (r / B_macro n) (r % B_macro n) ω then (1 : ℝ) else 0) := rfl
                rw [hr_eq]
                by_cases hmg : isMergeStep δ₀ V_used S₀ m (r / B_macro n) (r % B_macro n) ω
                · rw [if_pos hmg]
                  have ht_start : epochStepStartTime n δ₀ m r =
                      stepStartTime n δ₀ m (r / B_macro n) (r % B_macro n) := by
                    have hr' : r < QEpoch n δ₀ (m.1 + 1) * B_macro n := hr
                    simp only [epochStepStartTime, if_pos hr']
                  have ht_end : stepStartTime n δ₀ m (r / B_macro n) (r % B_macro n) +
                      (1 + dEpoch n δ₀ (k + 1)) ≤ epochStepStartTime n δ₀ m (r + 1) :=
                    stepStartTime_add_step_le_epochStepStartTime_succ n δ₀ m hB_pos_nat hr
                  have hanti : ((phase2Run δ₀ V_used S₀ ω (epochStepStartTime n δ₀ m (r + 1))).S.card : ℝ) ≤
                      ((phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m (r / B_macro n) (r % B_macro n) +
                        (1 + dEpoch n δ₀ (k + 1)))).S.card : ℝ) := by
                    exact_mod_cast phase2Run_S_card_antitone δ₀ V_used S₀ ω ht_end
                  have hdrop1 : ((phase2Run δ₀ V_used S₀ ω (stepStartTime n δ₀ m (r / B_macro n) (r % B_macro n) +
                        (1 + dEpoch n δ₀ (k + 1)))).S.card : ℝ) + 1 ≤
                      ((phase2Run δ₀ V_used S₀ ω (epochStepStartTime n δ₀ m r)).S.card : ℝ) := by
                    rw [ht_start]; exact_mod_cast hmg.2
                  linarith
                · rw [if_neg hmg]
                  have hanti : ((phase2Run δ₀ V_used S₀ ω (epochStepStartTime n δ₀ m (r + 1))).S.card : ℝ) ≤
                      ((phase2Run δ₀ V_used S₀ ω (epochStepStartTime n δ₀ m r)).S.card : ℝ) := by
                    exact_mod_cast phase2Run_S_card_antitone δ₀ V_used S₀ ω
                      (epochStepStartTime_mono n δ₀ m (Nat.le_succ r))
                  linarith
          have hdropTm := hdrop Tm le_rfl
          have hfilt_allTm : Finset.univ.filter (fun j : Fin Tm => j.1 < Tm) = Finset.univ := by
            ext j; simp [j.isLt]
          rw [hfilt_allTm] at hdropTm
          have hendTm : epochStepStartTime n δ₀ m Tm = epochStartTime n δ₀ (k + 1) := by
            have hnot : ¬ Tm < QEpoch n δ₀ (m.1 + 1) * B_macro n := lt_irrefl _
            simp only [epochStepStartTime, if_neg hnot]; rfl
          rw [hendTm] at hdropTm
          have hTm_ge : 390 * sm ≤ (Tm : ℝ) := by
            have hB_pos : 0 < (B_macro n : ℝ) := Nat.cast_pos.mpr hB_pos_nat
            have hceil : 390 * sm / (B_macro n : ℝ) ≤ (Qm : ℝ) := Nat.le_ceil _
            have hmul := mul_le_mul_of_nonneg_right hceil (le_of_lt hB_pos)
            rw [div_mul_cancel₀ _ (ne_of_gt hB_pos)] at hmul
            simpa [Tm] using hmul
          linarith
        -- Contradict `hmerge m`
        have hmg_m := hmerge m
        have hD_ge : (5 / 10000 : ℝ) * (Tm : ℝ) ≤
            ∑ j : Fin Tm,
              if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then
                (83 / 10000 : ℝ) -
                  (if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0)
              else 0 := by
          have hrew : (∑ j : Fin Tm,
              if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then
                (83 / 10000 : ℝ) -
                  (if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0)
              else 0) =
              (83 / 10000 : ℝ) * (∑ j : Fin Tm,
                if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0) -
              (∑ j : Fin Tm,
                if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hg : isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω
            · rw [if_pos hg, if_pos hg]; ring
            · have hnm : ¬ isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω :=
                fun hm => hg hm.1
              rw [if_neg hg, if_neg hg, if_neg hnm]; ring
          rw [hrew]
          linarith
        linarith
  simpa [epochStartTime_M] using (hind (M_epochs n) le_rfl).1

/-- Parameterized Phase 2 Contraction Theorem (Section 6 end-to-end):
Given `Phase2Admissible n δ₀`, an initial active set `S₀(A)` and initial queried set `V_used(δ_a)`
such that `V_used` depends only on `δ_a` and `S₀(A)` depends only on `(δ_a, δ_b|_{V_used})`,
and an event `E_init(A)` on which `|V_used(A false)| ≤ 0.01 ε_rev n` and `|S₀(A)| ≤ δ₀ √n`,
the probability that `E_init(A)` holds while no word `w₂` of length
`≤ K_len δ₀ ln(e/δ₀) √n + M L_max` contracts `S₀(A)` to size `≤ sEpoch n δ₀ (M_epochs n)`
is at most `4 n^{-4.5}`. -/
theorem phase2_contraction {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀)
    (V_used : (Fin n → Fin n) → Finset (Fin n))
    (S₀ : BinaryDFA n → Finset (Fin n))
    (hS₀_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      S₀ A = S₀ A')
    (E_init : BinaryDFA n → Prop)
    (hE_local : ∀ A A' : BinaryDFA n,
      A false = A' false →
      (∀ v ∈ V_used (A false), A true v = A' true v) →
      (E_init A ↔ E_init A'))
    (hE_V : ∀ A, E_init A → ((V_used (A false)).card : ℝ) ≤ (1 / 100 : ℝ) * epsRev * (n : ℝ))
    (hE_S : ∀ A, E_init A → ((S₀ A).card : ℝ) ≤ δ₀ * Real.sqrt n) :
    (dfaProb n).prob (fun A =>
      E_init A ∧
      ¬ ∃ w₂ : List Bool,
          (w₂.length : ℝ) ≤
            K_len * δ₀ * Real.log (Real.exp 1 / δ₀) * Real.sqrt n +
              (M_epochs n : ℝ) * (L_max n : ℝ) ∧
          ((imageSet A w₂ (S₀ A)).card : ℝ) ≤ sEpoch n δ₀ (M_epochs n)) ≤
      4 * (n : ℝ) ^ (-(9 : ℝ) / 2) := by
  classical
  let _ := hE_local
  set S := phase2Schedule δ₀ V_used S₀ hS₀_local
  rw [← jointProb_dfa_eq S]
  have hlen := theorem6_2_total_length n δ₀ hadm.1 hadm.2.1 hadm.2.2.1 hadm
  -- If `E_init` holds and no short contracting word exists, then either `globalGoodEvent` fails
  -- or one of the `3 M` per-epoch Azuma events fails.
  have hsub : ∀ ω : BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀,
      (E_init ω.1 ∧ ¬ ∃ w₂ : List Bool,
          (w₂.length : ℝ) ≤
            K_len * δ₀ * Real.log (Real.exp 1 / δ₀) * Real.sqrt n +
              (M_epochs n : ℝ) * (L_max n : ℝ) ∧
          ((imageSet ω.1 w₂ (S₀ ω.1)).card : ℝ) ≤ sEpoch n δ₀ (M_epochs n)) →
      (¬ globalGoodEvent δ₀ V_used S₀ hS₀_local ω) ∨
      (∃ m ∈ (Finset.univ : Finset (Fin (M_epochs n))),
        (295 / 1000 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * macroBlockLen n δ₀ (m.1 + 1) : ℕ) : ℝ) *
          sEpoch n δ₀ (m.1 + 1) <
          ∑ q : Fin (QEpoch n δ₀ (m.1 + 1)),
            if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
              (macroRevealCard δ₀ V_used S₀ m q ω : ℝ) else 0) ∨
      (∃ m ∈ (Finset.univ : Finset (Fin (M_epochs n))),
        (63 / 100 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ) <
          ∑ q : Fin (QEpoch n δ₀ (m.1 + 1)),
            if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
              (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) else 0) ∨
      (∃ m ∈ (Finset.univ : Finset (Fin (M_epochs n))),
        (5 / 10000 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ) ≤
          ∑ j : Fin (QEpoch n δ₀ (m.1 + 1) * B_macro n),
            if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then
              (83 / 10000 : ℝ) -
                (if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0)
            else 0) := by
    intro ω ⟨hE, hno⟩
    by_contra h
    push_neg at h
    rcases h with ⟨hglob, hrev, hstarv, hmerge⟩
    have hcard := phase2_deterministic_contraction hadm V_used S₀ hS₀_local ω
      (hE_V ω.1 hE) (hE_S ω.1 hE) hglob
      (fun m => hrev m (Finset.mem_univ m))
      (fun m => hstarv m (Finset.mem_univ m))
      (fun m => hmerge m (Finset.mem_univ m))
    apply hno
    refine ⟨(phase2Run δ₀ V_used S₀ ω (phase2TotalLen n δ₀)).wordRev.reverse, ?_, ?_⟩
    · have hwlen : ((phase2Run δ₀ V_used S₀ ω (phase2TotalLen n δ₀)).wordRev.reverse.length : ℝ) ≤
          (phase2TotalLen n δ₀ : ℝ) := by
        rw [List.length_reverse]
        exact_mod_cast phase2Run_wordRev_length_le δ₀ V_used S₀ ω (phase2TotalLen n δ₀)
      exact le_trans hwlen hlen
    · rw [← phase2Run_S_eq_imageSet δ₀ V_used S₀ ω (phase2TotalLen n δ₀)]
      exact hcard
  let E1 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => ¬ globalGoodEvent δ₀ V_used S₀ hS₀_local ω
  let E2 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => ∃ m ∈ (Finset.univ : Finset (Fin (M_epochs n))),
      (295 / 1000 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * macroBlockLen n δ₀ (m.1 + 1) : ℕ) : ℝ) *
        sEpoch n δ₀ (m.1 + 1) <
        ∑ q : Fin (QEpoch n δ₀ (m.1 + 1)),
          if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
            (macroRevealCard δ₀ V_used S₀ m q ω : ℝ) else 0
  let E3 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => ∃ m ∈ (Finset.univ : Finset (Fin (M_epochs n))),
      (63 / 100 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ) <
        ∑ q : Fin (QEpoch n δ₀ (m.1 + 1)),
          if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
            (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) else 0
  let E4 : (BinaryDFA n × (Fin n → Bool) × Phase2Aux n δ₀) → Prop :=
    fun ω => ∃ m ∈ (Finset.univ : Finset (Fin (M_epochs n))),
      (5 / 10000 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ) ≤
        ∑ j : Fin (QEpoch n δ₀ (m.1 + 1) * B_macro n),
          if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then
            (83 / 10000 : ℝ) -
              (if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0)
          else 0
  have hle : S.jointProb.prob (fun ω =>
      E_init ω.1 ∧ ¬ ∃ w₂ : List Bool,
          (w₂.length : ℝ) ≤
            K_len * δ₀ * Real.log (Real.exp 1 / δ₀) * Real.sqrt n +
              (M_epochs n : ℝ) * (L_max n : ℝ) ∧
          ((imageSet ω.1 w₂ (S₀ ω.1)).card : ℝ) ≤ sEpoch n δ₀ (M_epochs n)) ≤
      S.jointProb.prob (fun ω => E1 ω ∨ E2 ω ∨ E3 ω ∨ E4 ω) :=
    FinProb.prob_mono S.jointProb hsub
  have hu1 := FinProb.prob_or_le S.jointProb E1 (fun ω => E2 ω ∨ E3 ω ∨ E4 ω)
  have hu2 := FinProb.prob_or_le S.jointProb E2 (fun ω => E3 ω ∨ E4 ω)
  have hu3 := FinProb.prob_or_le S.jointProb E3 E4
  have hglob_fail : S.jointProb.prob E1 ≤
      2 * (n : ℝ) ^ (-(9 : ℝ) / 2) +
      (3 / 1000000 : ℝ) / ((L_max n : ℝ) + 1) * (n : ℝ) ^ (-(9 : ℝ) / 2) +
      8 * (n : ℝ) ^ (-(10 : ℤ)) +
      (n : ℝ) ^ (-(12 : ℤ)) := prob_not_globalGoodEvent hadm V_used S₀ hS₀_local
  have hrev_fail : S.jointProb.prob E2 ≤ (M_epochs n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by
    calc _ ≤ ∑ m : Fin (M_epochs n),
          S.jointProb.prob (fun ω =>
            (295 / 1000 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * macroBlockLen n δ₀ (m.1 + 1) : ℕ) : ℝ) *
              sEpoch n δ₀ (m.1 + 1) <
              ∑ q : Fin (QEpoch n δ₀ (m.1 + 1)),
                if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
                  (macroRevealCard δ₀ V_used S₀ m q ω : ℝ) else 0) :=
          FinProb.prob_exists_finset_le S.jointProb Finset.univ _
      _ ≤ ∑ _m : Fin (M_epochs n), (n : ℝ) ^ (-(10 : ℤ)) :=
          Finset.sum_le_sum (fun m _ => epoch_reveal_azuma hadm V_used S₀ hS₀_local m)
      _ = (M_epochs n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by simp
  have hstarv_fail : S.jointProb.prob E3 ≤ (M_epochs n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by
    calc _ ≤ ∑ m : Fin (M_epochs n),
          S.jointProb.prob (fun ω =>
            (63 / 100 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ) <
              ∑ q : Fin (QEpoch n δ₀ (m.1 + 1)),
                if macroGoodEvent δ₀ V_used S₀ hS₀_local m q ω then
                  (macroStarvedCount δ₀ V_used S₀ m q ω : ℝ) else 0) :=
          FinProb.prob_exists_finset_le S.jointProb Finset.univ _
      _ ≤ ∑ _m : Fin (M_epochs n), (n : ℝ) ^ (-(10 : ℤ)) :=
          Finset.sum_le_sum (fun m _ => epoch_starvation_azuma hadm V_used S₀ hS₀_local m)
      _ = (M_epochs n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by simp
  have hmerge_fail : S.jointProb.prob E4 ≤ (M_epochs n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by
    calc _ ≤ ∑ m : Fin (M_epochs n),
          S.jointProb.prob (fun ω =>
            (5 / 10000 : ℝ) * ((QEpoch n δ₀ (m.1 + 1) * B_macro n : ℕ) : ℝ) ≤
              ∑ j : Fin (QEpoch n δ₀ (m.1 + 1) * B_macro n),
                if isGoodStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then
                  (83 / 10000 : ℝ) -
                    (if isMergeStep δ₀ V_used S₀ m (j.1 / B_macro n) (j.1 % B_macro n) ω then (1 : ℝ) else 0)
                else 0) :=
          FinProb.prob_exists_finset_le S.jointProb Finset.univ _
      _ ≤ ∑ _m : Fin (M_epochs n), (n : ℝ) ^ (-(10 : ℤ)) :=
          Finset.sum_le_sum (fun m _ => epoch_merge_azuma hadm V_used S₀ hS₀_local m)
      _ = (M_epochs n : ℝ) * (n : ℝ) ^ (-(10 : ℤ)) := by simp
  have htot := total_error_sum_le hadm
  linarith

end SzykulaAvgReset
