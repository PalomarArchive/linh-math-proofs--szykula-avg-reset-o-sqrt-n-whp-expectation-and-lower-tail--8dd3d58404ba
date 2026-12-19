module

public import Phase2Prop64Defs
public import Phase2Step1
public import Phase2Step2Base

@[expose] public section

/-!
# Phase2Step2DomNonHit: Proposition 6.4 Step 2 — Non-Hit Birth Sub-Probability Domination

Proves `birth_subprob_domination_nonHit_uncond` and `birth_subprob_domination_nonHit_cond`
across Positions A, B, and C using the peeling and suffix-law infrastructure of `Phase2Step2Base`.

- Section 1: Arithmetic helpers for `Lambda2`/`M_ub`, `sampleMiss` expectation, 3-coordinate
  `minLexCell` merge-pair bound, and adapted `F_sub ∩ freshAt` intersection.
- Section 2: Position A (`t < L_macro n`) via `birth_subprob_domination_pad`.
- Section 3: Step-`k` splitting bridge for `localWord`, `localWinners`, and `isHitStepAt`.
- Section 4: Position B (`r = 0`, step head bit) via unified Miss + avoiding-pair Hit domination.
- Section 5: Position C (`1 ≤ r ≤ dm`, non-Hit suffix) via `posC_fixed_u_eval` and `qMiss_bounds`.
- Section 6: Top-level assembly of `birth_subprob_domination_nonHit_uncond` and
  `birth_subprob_domination_nonHit_cond`.
-/

namespace SzykulaAvgReset

open Finset BigOperators Step2

/-! ## Section 1: Arithmetic, `sampleMiss`, Merge-Pair & Adapted-Set Helpers -/

private lemma one_le_Lambda2 : (1 : ℝ) ≤ Lambda2 := by
  norm_num [Lambda2, M_ub]

private lemma inv_add_Mub_le_Lambda2 : 1 / (1 - M_ub) + M_ub ≤ Lambda2 := by
  norm_num [Lambda2, M_ub]

private lemma Lambda2_mul_one_sub_Mub : Lambda2 * (1 - M_ub) = 1 / (1 - M_ub) := by
  norm_num [Lambda2, M_ub]

private lemma Lambda2_nonneg : (0 : ℝ) ≤ Lambda2 := by
  norm_num [Lambda2, M_ub]

private lemma muE_nonneg {n : ℕ} [NeZero n] (d : ℕ) (E : Fin n → List Bool → Prop) :
    open Classical in
    0 ≤ (FinProb.uniform (Ω := Fin n)).expect (fun y =>
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
        if E y (List.ofFn u) then (1 : ℝ) else 0)) := by
  classical
  exact expect_nonneg _ _ fun _ => expect_nonneg _ _ fun _ => by split_ifs <;> norm_num

/-- Uniform expectation of `g (sampleMiss (blueObs D.A₀ D.χ₀) rm s)` equals the `qMiss`-weighted sum. -/
private lemma sampleMiss_expect_eq {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (g : (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) → ℝ) :
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let rm := rEpoch n δ₀ em
    (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).expect
      (fun s => g (sampleMiss (blueObs D.A₀ D.χ₀) rm s)) =
    ∑ u : Fin dm → Bool, qMiss D.A₀ D.χ₀ rm u * g u := by
  classical
  intro em dm rm
  have hdm1 : 1 ≤ dm := dEpoch_pos hadm m.isLt
  have hdm2 : dm ≤ D_max n δ₀ := dEpoch_le_D_max hadm m.isLt
  have hrm4 : 4000 ≤ rm := le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)
  have hbeta := dEpoch_beta_bounds hadm m.isLt
  unfold FinProb.expect
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (missSamplerDenom n dm rm)))
    (sampleMiss (blueObs D.A₀ D.χ₀) rm)]
  apply Finset.sum_congr rfl
  intro u _
  have hconst : ∀ s ∈ Finset.univ.filter (fun s => sampleMiss (blueObs D.A₀ D.χ₀) rm s = u),
      (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).weight s *
        g (sampleMiss (blueObs D.A₀ D.χ₀) rm s) =
      (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).weight s * g u := by
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  congr 1
  have hq := qMiss_prob_sampleMiss D.hblue hdm1 hdm2 hrm4 hbeta u
  unfold FinProb.prob at hq
  convert hq

/-- Symmetric unordered-pair membership in `minLexCell A χ u`. -/
private def hitCell {n d : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (u : Fin d → Bool)
    (x y : Fin n) : Prop :=
  (x < y ∧ (x, y) ∈ minLexCell A χ u) ∨ (y < x ∧ (y, x) ∈ minLexCell A χ u)

/-- Every pair in `minLexCell A χ u` is strictly ordered (`p.1 < p.2`). -/
private lemma minLexCell_fst_lt_snd {n d : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    {u : Fin d → Bool} {p : Fin n × Fin n} (hp : p ∈ minLexCell A χ u) : p.1 < p.2 := by
  classical
  have h1 : p ∈ prunedBlueEdges A χ d := (Finset.mem_filter.mp hp).1
  have h2 : p ∈ blueGraphEdges A χ d := (Finset.mem_filter.mp h1).1
  exact (Finset.mem_filter.mp h2).2.1

/-- For pairwise distinct coordinates `a, b, c`, the joint expectation of `1[hitCell(y_b, y_c)] * f(y_a)`
factors into `E[f] * (2 * |minLexCell u| / n^2)`. -/
private lemma pi_uniform_expect_hitCell_triple {α : Type*} [Fintype α] [DecidableEq α]
    {n d : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool) (u : Fin d → Bool)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin n → ℝ) :
    open Classical in
    (FinProb.pi (fun _ : α => FinProb.uniform (Ω := Fin n))).expect
      (fun yd => if hitCell A χ u (yd b) (yd c) then f (yd a) else 0) =
    (FinProb.uniform (Ω := Fin n)).expect f *
      (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) := by
  classical
  let idx : Fin 3 → α := fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
  have hidx : Function.Injective idx := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij.symm hab
    · exact absurd hij hbc
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
  have hmarg := pi_uniform_expect_injective_marginal idx hidx
    (fun z => if hitCell A χ u (z 1) (z 2) then f (z 0) else 0)
  dsimp only [idx] at hmarg
  rw [hmarg]
  let e3 : (Fin 3 → Fin n) ≃ Fin n × (Fin n × Fin n) :=
    { toFun := fun z => (z 0, (z 1, z 2))
      invFun := fun p i => match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2
      left_inv := fun z => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => rfl }
  have hcard_hit : (Finset.univ.filter (fun p : Fin n × Fin n => hitCell A χ u p.1 p.2)).card =
      2 * (minLexCell A χ u).card := by
    have hset : Finset.univ.filter (fun p : Fin n × Fin n => hitCell A χ u p.1 p.2) =
        minLexCell A χ u ∪ (minLexCell A χ u).image Prod.swap := by
      ext ⟨x, y⟩
      constructor
      · intro hp
        have hmem := (Finset.mem_filter.mp hp).2
        rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, x), h, rfl⟩)
      · intro hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hp with h | h
        · exact Or.inl ⟨minLexCell_fst_lt_snd h, h⟩
        · rcases Finset.mem_image.mp h with ⟨⟨a', b'⟩, hab', heq⟩
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact Or.inr ⟨minLexCell_fst_lt_snd hab', hab'⟩
    have hdisj : Disjoint (minLexCell A χ u) ((minLexCell A χ u).image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp2
      rcases hp2 with ⟨q, hq, rfl⟩
      exact lt_asymm (minLexCell_fst_lt_snd hp1) (minLexCell_fst_lt_snd hq)
    rw [hset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
  unfold FinProb.expect
  rw [← Equiv.sum_comp e3.symm, Fintype.sum_prod_type]
  have hw3 : ∀ p : Fin n × (Fin n × Fin n),
      (FinProb.pi (fun _ : Fin 3 => FinProb.uniform (Ω := Fin n))).weight (e3.symm p) =
      (FinProb.uniform (Ω := Fin n)).weight p.1 * (1 / ((n : ℝ) ^ 2)) := by
    intro p
    simp only [FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hinner : ∀ x : Fin n,
      ∑ q : Fin n × Fin n,
        (FinProb.pi (fun _ : Fin 3 => FinProb.uniform (Ω := Fin n))).weight (e3.symm (x, q)) *
          (if hitCell A χ u (e3.symm (x, q) 1) (e3.symm (x, q) 2) then f (e3.symm (x, q) 0) else 0) =
      ((FinProb.uniform (Ω := Fin n)).weight x * f x) *
        (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) := by
    intro x
    have hpt : ∀ q : Fin n × Fin n,
        (FinProb.pi (fun _ : Fin 3 => FinProb.uniform (Ω := Fin n))).weight (e3.symm (x, q)) *
          (if hitCell A χ u (e3.symm (x, q) 1) (e3.symm (x, q) 2) then f (e3.symm (x, q) 0) else 0) =
        ((FinProb.uniform (Ω := Fin n)).weight x * f x) * (1 / ((n : ℝ) ^ 2)) *
          (if hitCell A χ u q.1 q.2 then (1 : ℝ) else 0) := by
      intro q
      rw [hw3 (x, q)]
      dsimp only [e3, Equiv.symm_mk, Equiv.coe_fn_mk]
      split_ifs <;> ring
    simp_rw [hpt, ← Finset.mul_sum]
    have hsum_ite : ∑ q : Fin n × Fin n, (if hitCell A χ u q.1 q.2 then (1 : ℝ) else 0) =
        2 * ((minLexCell A χ u).card : ℝ) := by
      rw [Finset.sum_boole, hcard_hit]
      push_cast; rfl
    rw [hsum_ite]; ring
  simp_rw [hinner, ← Finset.sum_mul]

/-- Union bound over any subset of strictly ordered pairs `pairs_sub ⊆ {p : Fin rm × Fin rm | p.1 < p.2}`:
`∑ p ∈ pairs_sub, 2 |minLexCell u| / n^2 ≤ M_ub * p_α(u)`. -/
private lemma pairs_sub_hitCell_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool)
    (pairs_sub : Finset (Fin (rEpoch n δ₀ (m.1 + 1)) × Fin (rEpoch n δ₀ (m.1 + 1))))
    (hpairs : ∀ p ∈ pairs_sub, p.1 < p.2) :
    ∑ _p ∈ pairs_sub, (2 * ((minLexCell D.A₀ D.χ₀ u).card : ℝ) / ((n : ℝ) ^ 2)) ≤
      M_ub * wordProbAlpha alphaTilt (List.ofFn u) := by
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hrm4 : 4000 ≤ rm := le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)
  have hr_pos : (0 : ℝ) < (rm : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprops := prunedBlue_props_of_goodBlueEvent D.hblue (dEpoch_pos hadm m.isLt)
    (dEpoch_le_D_max hadm m.isLt)
  have hbeta := dEpoch_beta_bounds hadm m.isLt
  have hdisj : Disjoint pairs_sub (pairs_sub.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp2
    rcases hp2 with ⟨q, hq, rfl⟩
    exact lt_asymm (hpairs (q.2, q.1) hp1) (hpairs q hq)
  have h2card : 2 * pairs_sub.card ≤ rm * rm := by
    calc 2 * pairs_sub.card
        = pairs_sub.card + (pairs_sub.image Prod.swap).card := by
          rw [Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
      _ = (pairs_sub ∪ pairs_sub.image Prod.swap).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin rm × Fin rm)).card := Finset.card_le_univ _
      _ = rm * rm := by simp
  have h2cardR : (pairs_sub.card : ℝ) * 2 ≤ (rm : ℝ) ^ 2 := by
    have : ((2 * pairs_sub.card : ℕ) : ℝ) ≤ ((rm * rm : ℕ) : ℝ) := Nat.cast_le.mpr h2card
    push_cast at this
    nlinarith only [this]
  have hpa_nn : 0 ≤ wordProbAlpha alphaTilt (List.ofFn u) := by
    rw [wordProbAlpha_eq_wordDist_weight]; exact FinProb.nonneg _ _
  rw [Finset.sum_const, nsmul_eq_mul]
  have hrew : (pairs_sub.card : ℝ) * (2 * ((minLexCell D.A₀ D.χ₀ u).card : ℝ) / ((n : ℝ) ^ 2)) =
      ((pairs_sub.card : ℝ) * 2) * ((minLexCell D.A₀ D.χ₀ u).card : ℝ) / ((n : ℝ) ^ 2) := by ring
  rw [hrew]
  calc ((pairs_sub.card : ℝ) * 2) * ((minLexCell D.A₀ D.χ₀ u).card : ℝ) / ((n : ℝ) ^ 2)
      ≤ (rm : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * betaStar ^ dm *
          wordProbAlpha alphaTilt (List.ofFn u)) / ((n : ℝ) ^ 2) := by
        gcongr; exact hprops.2.2.2.2 u
    _ ≤ (rm : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * (betaStar * (C0Param * (n : ℝ) / (rm : ℝ) ^ 2)) *
          wordProbAlpha alphaTilt (List.ofFn u)) / ((n : ℝ) ^ 2) := by
        gcongr; exact hbeta.2
    _ = M_ub * wordProbAlpha alphaTilt (List.ofFn u) := by
        unfold M_ub betaStar C0Param
        field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]
        ring

/-- Intersecting an adapted `F_sub` with `freshAt` preserves adaptedness while guaranteeing
`F_sub' A w t ⊆ freshAt A D.χ₀ D.S₀ D.U_old w t` everywhere (including off-support prefixes). -/
private lemma inter_freshAt_adapted {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ)
    (F_sub : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hadapt : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub (patchDFA D.A₀ D.R_fresh Y₂) w₂ t) :
    let F_sub' : BinaryDFA n → List Bool → ℕ → Finset (Fin n) :=
      fun A w t' => F_sub A w t' ∩ freshAt A D.χ₀ D.S₀ D.U_old w t'
    ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub' (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub' (patchDFA D.A₀ D.R_fresh Y₂) w₂ t := by
  intro F_sub' Y₁ Y₂ w₁ w₂ htake hagree
  dsimp only [F_sub']
  congr 1
  · exact hadapt Y₁ Y₂ w₁ w₂ htake hagree
  · unfold freshAt detStateAt detRevAt
    rw [← htake]
    have hdet : detRun (patchDFA D.A₀ D.R_fresh Y₂) D.χ₀ D.S₀ D.U_old (w₁.take t) =
        detRun (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old (w₁.take t) := by
      exact detRun_congr_on_U_end
        (A₁ := patchDFA D.A₀ D.R_fresh Y₂) (A₂ := patchDFA D.A₀ D.R_fresh Y₁)
        (funext fun _ => rfl)
        (fun v hv => by
          have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
          simp [patchDFA, hnotR])
        D.S₀ D.U_old (w₁.take t)
        (fun v hv => by
          simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hvR
          · exact (hagree ⟨v, hvR⟩ hv).symm
          · rfl)
    rw [hdet]

/-! ## Section 2: Position A (`t < L_macro n`) -/

/-- At pad position `t < L_macro n`, the `t`-th pad bit is independent of adapted `F_sub`,
so `E[1[w[t]=true] |F_sub(t)|] = α E[|F_sub(t)|]`. -/
private lemma pad_bit_indep_expect {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (t : ℕ) (ht_pad : t < L_macro n)
    (F_sub : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hadapt : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub (patchDFA D.A₀ D.R_fresh Y₂) w₂ t) :
    open Classical in
    (localProb D).expect (fun z =>
      if (localWord D z.1 z.2)[t]? = some true then
        ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
      else 0) =
    alphaTilt * (localProb D).expect (fun z =>
      ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) := by
  classical
  let em := m.1 + 1
  obtain ⟨ePad, hePad_ofFn, hePad_w⟩ := wordDist_split_at (N := L_macro n) (t := t) ht_pad
  let P_Y0 := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
  let P_pre := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one t
  let P_bit := FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one
  let P_suf := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n - t - 1)
  let P_st := FinProb.pi (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ em)
  have hreidx : ∀ G : (D.R_fresh → Fin n) → MacroBlockAux n δ₀ em → ℝ,
      (localProb D).expect (fun z => G z.1 z.2) =
        P_Y0.expect (fun Y => P_pre.expect (fun wpre =>
          P_bit.expect (fun b => P_suf.expect (fun wsuf => P_st.expect (fun st =>
            G Y (ePad.symm (wpre, b, wsuf), st)))))) := by
    intro G
    unfold localProb macroBlockAuxProb FinProb.expect
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, FinProb.prod, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro Y _
    rw [← Equiv.sum_comp ePad.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro wpre _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro wsuf _
    apply Finset.sum_congr rfl; intro st _
    have hw := hePad_w (ePad.symm (wpre, b, wsuf))
    rw [ePad.apply_symm_apply] at hw
    dsimp only [P_pre, P_bit, P_suf]
    rw [hw]; ring
  rw [hreidx (fun Y mb =>
        if (localWord D Y mb)[t]? = some true then
          ((F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t).card : ℝ)
        else 0),
      hreidx (fun Y mb =>
        ((F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t).card : ℝ)),
      ← FinProb.expect_const_mul]
  congr 1; funext Y
  rw [← FinProb.expect_const_mul]
  congr 1; funext wpre
  have hparts : ∀ b wsuf st,
      let mb : MacroBlockAux n δ₀ em := (ePad.symm (wpre, b, wsuf), st)
      (localWord D Y mb).take t = List.ofFn wpre ∧ (localWord D Y mb)[t]? = some b := by
    intro b wsuf st
    have hof := hePad_ofFn (ePad.symm (wpre, b, wsuf))
    rw [ePad.apply_symm_apply] at hof
    have hlw : localWord D Y (ePad.symm (wpre, b, wsuf), st) =
        List.ofFn wpre ++ (b :: (List.ofFn wsuf ++
          (stepsRun D (patchDFA D.A₀ D.R_fresh Y) (B_macro n) st
            (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn (ePad.symm (wpre, b, wsuf)))).1
            (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn (ePad.symm (wpre, b, wsuf)))).2).2.2.1)) := by
      unfold localWord localWordAndWinners
      dsimp only
      rw [hof]; simp [List.append_assoc]
    refine ⟨?_, ?_⟩
    · rw [hlw, List.take_left' (by simp)]
    · rw [hlw, List.getElem?_append_right (by simp)]; simp
  have hF_const : ∀ b wsuf st,
      F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y (ePad.symm (wpre, b, wsuf), st)) t =
        F_sub (patchDFA D.A₀ D.R_fresh Y) (List.ofFn wpre) t := by
    intro b wsuf st
    apply hadapt
    · rw [(hparts b wsuf st).1, List.take_of_length_le (by simp)]
    · intro _ _; rfl
  have hL : P_bit.expect (fun b => P_suf.expect (fun wsuf => P_st.expect (fun st =>
      if (localWord D Y (ePad.symm (wpre, b, wsuf), st))[t]? = some true then
        ((F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y (ePad.symm (wpre, b, wsuf), st)) t).card : ℝ)
      else 0))) =
      alphaTilt * ((F_sub (patchDFA D.A₀ D.R_fresh Y) (List.ofFn wpre) t).card : ℝ) := by
    have h1 : ∀ b : Bool,
        P_suf.expect (fun wsuf => P_st.expect (fun st =>
          if (localWord D Y (ePad.symm (wpre, b, wsuf), st))[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y (ePad.symm (wpre, b, wsuf), st)) t).card : ℝ)
          else 0)) =
        if b = true then ((F_sub (patchDFA D.A₀ D.R_fresh Y) (List.ofFn wpre) t).card : ℝ) else 0 := by
      intro b
      simp_rw [(hparts b _ _).2, hF_const b]
      by_cases hb : b = true <;> simp [hb, FinProb.expect_const]
    simp_rw [h1]
    unfold FinProb.expect
    simp [P_bit, FinProb.bernoulli]
  have hR : P_bit.expect (fun b => P_suf.expect (fun wsuf => P_st.expect (fun st =>
      ((F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y (ePad.symm (wpre, b, wsuf), st)) t).card : ℝ)))) =
      ((F_sub (patchDFA D.A₀ D.R_fresh Y) (List.ofFn wpre) t).card : ℝ) := by
    simp_rw [hF_const, FinProb.expect_const]
  rw [hL, hR]

/-! ## Section 3: Step-`k` Splitting Bridge for `localWord`, `localWinners`, and `isHitStepAt` -/

/-- Decomposes `localWord`, `localWinners`, prefix length, and `isHitStepAt` at step `k < B_macro n`
using `eSt := (stepAux_split_at hk).choose`. -/
private lemma localWord_split_at_k {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (k : ℕ) (hk : k < B_macro n)
    (Y : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let A := patchDFA D.A₀ D.R_fresh Y
    let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn mb.1)
    let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose
    let p := eSt mb.2
    let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
    let r_k := localOneStep D A p.2.1 r_pre.1 r_pre.2.1
    let r_suf := stepsRun D A (B_macro n - k - 1) p.2.2 r_k.1 r_k.2.1
    localWord D Y mb =
      (List.ofFn mb.1 ++ r_pre.2.2.1) ++ ((p.2.1.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1) ∧
    r_k.2.2.2 ⊆ localWinners D Y mb ∧
    (List.ofFn mb.1 ++ r_pre.2.2.1).length = L_macro n + k * (1 + dm) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ dm →
      (isHitStepAt D Y mb (L_macro n + k * (1 + dm) + r) ↔ r_k.2.2.2.Nonempty)) := by
  intro em dm A r_pad eSt p r_pre r_k r_suf
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn mb.1 := ⟨_, rfl⟩
  have hw_pad_len : w_pad.length = L_macro n := by rw [hw_pad, List.length_ofFn]
  have heSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose_spec
  have hp1 : p.1 = fun i => mb.2 ⟨i.1, Nat.lt_trans i.isLt hk⟩ := funext (heSt.1 mb.2)
  have hp2 : p.2.1 = mb.2 ⟨k, hk⟩ := heSt.2.1 mb.2
  have hp3 : p.2.2 = fun j => mb.2 ⟨k + 1 + j.1, by omega⟩ := funext (heSt.2.2.1 mb.2)
  have hr_pad_eq : r_pad = detRun A D.χ₀ D.S₀ D.U_old w_pad := by dsimp only [r_pad]; rw [hw_pad]
  have hUpad : D.U_old ⊆ r_pad.2 := by rw [hr_pad_eq]; exact detRun_U_subset A D.χ₀ D.S₀ D.U_old w_pad
  have hrpre_spec := stepsRun_spec D A k p.1 r_pad.1 r_pad.2 hUpad
  have hsplit := stepsRun_split_at_k D A k hk mb.2 r_pad.1 r_pad.2
  have hrpre_eq : stepsRun D A k (fun i => mb.2 ⟨i.1, Nat.lt_trans i.isLt hk⟩) r_pad.1 r_pad.2 = r_pre := by
    dsimp only [r_pre]; rw [hp1]
  have hrk_eq : localOneStep D A (mb.2 ⟨k, hk⟩) r_pre.1 r_pre.2.1 = r_k := by
    dsimp only [r_k]; rw [hp2]
  have hrsuf_eq : stepsRun D A (B_macro n - k - 1) (fun j => mb.2 ⟨k + 1 + j.1, by omega⟩) r_k.1 r_k.2.1 = r_suf := by
    dsimp only [r_suf]; rw [hp3]
  have hword : localWord D Y mb =
      (List.ofFn mb.1 ++ r_pre.2.2.1) ++ ((p.2.1.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1) := by
    unfold localWord localWordAndWinners
    dsimp only
    have hw := hsplit.1
    rw [hrpre_eq, hrk_eq, hrsuf_eq] at hw
    rw [hw, hp2, List.append_assoc]
  have hwin : r_k.2.2.2 ⊆ localWinners D Y mb := by
    unfold localWinners localWordAndWinners
    dsimp only
    have hwn := hsplit.2
    rw [hrpre_eq, hrk_eq] at hwn
    exact hwn
  have hlen : (List.ofFn mb.1 ++ r_pre.2.2.1).length = L_macro n + k * (1 + dm) := by
    rw [← hw_pad, List.length_append, hw_pad_len, hrpre_spec.1]
  refine ⟨hword, hwin, hlen, ?_⟩
  intro r hr1 hr2
  set t := Lm + k * (1 + dm) + r
  have ht_eq : L_macro n + k * (1 + dm) + r = t := by rw [← hLm]
  rw [ht_eq]
  have hnotpad : ¬ (t < L_macro n) := by rw [← hLm]; omega
  have hoff : t - L_macro n = k * (1 + dm) + r := by rw [← hLm]; omega
  have hdiv : (t - L_macro n) / (1 + dm) = k := by
    rw [hoff, mul_comm k (1 + dm), Nat.mul_add_div (by omega : 0 < 1 + dm),
      Nat.div_eq_of_lt (by omega : r < 1 + dm), Nat.add_zero]
  have hmod : (t - L_macro n) % (1 + dm) = r := by
    rw [hoff, mul_comm k (1 + dm), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < 1 + dm)]
  have ht0_le : L_macro n + k * (1 + dm) ≤ macroBlockLen n δ₀ em := by
    unfold macroBlockLen
    have hk_le : k ≤ B_macro n := le_of_lt hk
    gcongr
  have hst := localRun_eq_detRun_localWord D Y mb (L_macro n + k * (1 + dm)) ht0_le
  have htake : (localWord D Y mb).take (L_macro n + k * (1 + dm)) = w_pad ++ r_pre.2.2.1 := by
    rw [hword, List.take_left' hlen, hw_pad]
  have hdet_pre : detRun A D.χ₀ D.S₀ D.U_old (w_pad ++ r_pre.2.2.1) = (r_pre.1, r_pre.2.1) := by
    rw [detRun_append, ← hr_pad_eq]
    exact hrpre_spec.2.1.symm
  have hstS : (localRun D Y mb (L_macro n + k * (1 + dm))).S = r_pre.1 := by
    rw [hst.1, htake, hdet_pre]
  have hstU : (localRun D Y mb (L_macro n + k * (1 + dm))).U = r_pre.2.1 := by
    rw [hst.2, htake, hdet_pre]
  unfold isHitStepAt
  dsimp only
  rw [ite_eq_right hnotpad]
  have hdiv' : (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) = k := hdiv
  have hmod' : (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = r := hmod
  have hk' : (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n := by rw [hdiv']; exact hk
  rw [dite_eq_left hk', hmod']
  have hrne : r ≠ 0 := by omega
  simp only [hrne, ne_eq, not_false_eq_true, true_and]
  have hfin : (⟨(t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk'⟩ : Fin (B_macro n)) = ⟨k, hk⟩ :=
    Fin.ext hdiv'
  have harg : (localOneStep D A (mb.2 ⟨(t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk'⟩)
      (localRun D Y mb (L_macro n + (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) * (1 + dEpoch n δ₀ (m.1 + 1)))).S
      (localRun D Y mb (L_macro n + (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) * (1 + dEpoch n δ₀ (m.1 + 1)))).U) = r_k := by
    rw [hfin, hdiv', hstS, hstU, ← hp2]
  rw [harg]

/-! ## Section 4: Position B (`r = 0`, Step Head Bit) -/

/-- The step-`k` emitted word `u_k` as a function of `(yd, us)` when `sa_k.1 = true`. -/
private noncomputable def stepKWord {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S_k U_k : Finset (Fin n)) (hUk : D.U_old ⊆ U_k)
    (yd : {x : {x : D.R_fresh // x.1 ∉ U_k} // x.1.1 ∈ U_k ∪ S_k.filter (fun x => D.χ₀ x = false)} → Fin n)
    (us : (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) ×
      Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)))) :
    Fin (dEpoch n δ₀ (m.1 + 1)) → Bool :=
  open Classical in
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let U1 := U_k ∪ S_k.filter (fun x => D.χ₀ x = false)
  let F := freshRedSet D.χ₀ S_k U_k
  if hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card then
    let F' := firstKFinset F rm hgood.2
    let hF'_p : ∀ i : Fin rm, F' i ∈ D.R_fresh ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
      have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_p i).1⟩, (hF'_p i).2.1⟩, (hF'_p i).2.2⟩
    if hhit : mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
        ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.A₀ D.χ₀ u (Y' i) (Y' j) then
      Classical.choose hhit.2
    else
      sampleMiss (blueObs D.A₀ D.χ₀) rm us.2
  else us.1

/-- The step-`k` winner set `W_k` as a function of `yd` when `sa_k.1 = true`. -/
private noncomputable def stepKWinners {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S_k U_k : Finset (Fin n)) (hUk : D.U_old ⊆ U_k)
    (yd : {x : {x : D.R_fresh // x.1 ∉ U_k} // x.1.1 ∈ U_k ∪ S_k.filter (fun x => D.χ₀ x = false)} → Fin n) :
    Finset (Fin n) :=
  open Classical in
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let U1 := U_k ∪ S_k.filter (fun x => D.χ₀ x = false)
  let F := freshRedSet D.χ₀ S_k U_k
  if hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card then
    let F' := firstKFinset F rm hgood.2
    let hF'_p : ∀ i : Fin rm, F' i ∈ D.R_fresh ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
      have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_p i).1⟩, (hF'_p i).2.1⟩, (hF'_p i).2.2⟩
    if hhit : mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
        ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.A₀ D.χ₀ u (Y' i) (Y' j) then
      let hpair := Classical.choose_spec hhit.2
      let i0 := Classical.choose hpair
      let j0 := Classical.choose (Classical.choose_spec hpair)
      {F' i0, F' j0}
    else ∅
  else ∅

/-- `localOneStep` at `sa_k = (true, us)` matches `(stepKWord, stepKWinners)`. -/
private lemma localOneStep_true_eq_stepK {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S_k U_k : Finset (Fin n)) (hUk : D.U_old ⊆ U_k)
    (yd : {x : {x : D.R_fresh // x.1 ∉ U_k} // x.1.1 ∈ U_k ∪ S_k.filter (fun x => D.χ₀ x = false)} → Fin n)
    (Y_full : D.R_fresh → Fin n)
    (hY_on_d : ∀ (x : D.R_fresh) (hx1 : x.1 ∉ U_k) (hx2 : x.1 ∈ U_k ∪ S_k.filter (fun z => D.χ₀ z = false)),
      Y_full x = yd ⟨⟨x, hx1⟩, hx2⟩)
    (us : (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) ×
      Fin (missSamplerDenom n (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)))) :
    let A := patchDFA D.A₀ D.R_fresh Y_full
    let r_k := localOneStep D A (true, us) S_k U_k
    r_k.2.2.1 = stepKWord D S_k U_k hUk yd us ∧
    r_k.2.2.2 = stepKWinners D S_k U_k hUk yd := by
  classical
  intro A r_k
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let U1 := U_k ∪ S_k.filter (fun x => D.χ₀ x = false)
  let F := freshRedSet D.χ₀ S_k U_k
  have hbo : blueObs A D.χ₀ = blueObs D.A₀ D.χ₀ := patchDFA_blueObs D Y_full
  have hbg := blueGraph_congr_blueObs hbo
  dsimp only [r_k]
  unfold localOneStep stepKWord stepKWinners
  dsimp only
  by_cases hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ F.card
  · have hgoodA : goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧ sEpoch n δ₀ em < (S_k.card : ℝ) ∧
        rm ≤ F.card ∧ (true : Bool) = true :=
      ⟨(hbg.2.2.2.2.2 (D_max n δ₀)).mpr D.hblue, hgood.1, hgood.2, rfl⟩
    rw [dite_eq_left hgoodA, dite_eq_left hgood, dite_eq_left hgood]
    let F' := firstKFinset F rm hgood.2
    have hF'_p : ∀ i : Fin rm, F' i ∈ D.R_fresh ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
      have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_p i).1⟩, (hF'_p i).2.1⟩, (hF'_p i).2.2⟩
    have hYA : (fun i : Fin rm => A true (firstKFinset F rm hgoodA.2.2.1 i)) = Y' := by
      funext i
      have hF'_eq : firstKFinset F rm hgoodA.2.2.1 i = F' i := rfl
      rw [hF'_eq]
      simp only [A, patchDFA, Bool.true_eq_false, ↓reduceIte, (hF'_p i).1, ↓reduceDIte]
      exact hY_on_d ⟨F' i, (hF'_p i).1⟩ (hF'_p i).2.1 (hF'_p i).2.2
    have hYA_pt : ∀ i : Fin rm, A true (firstKFinset F rm hgoodA.2.2.1 i) = Y' i :=
      fun i => congrFun hYA i
    have hpred_eq :
        (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
          ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
            (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
           (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
            (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u))) =
        (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧ hitCell D.A₀ D.χ₀ u (Y' i) (Y' j)) := by
      funext u; exact propext (by simp_rw [hitCell, hYA_pt, hbg.2.2.2.1])
    have hmc_eq : mergePairCount A D.χ₀ dm (fun i => A true (firstKFinset F rm hgoodA.2.2.1 i)) =
        mergePairCount D.A₀ D.χ₀ dm Y' := by
      rw [hYA, hbg.2.2.2.2.1]
    by_cases hhit : mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
        ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.A₀ D.χ₀ u (Y' i) (Y' j)
    · have hhitA : mergePairCount A D.χ₀ dm (fun i => A true (firstKFinset F rm hgoodA.2.2.1 i)) = 1 ∧
          ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u)) := by
        refine ⟨hmc_eq.trans hhit.1, ?_⟩
        rw [hpred_eq]; exact hhit.2
      rw [dite_eq_left hhitA, dite_eq_left hhit, dite_eq_left hhit]
      have hpred_u : ∀ u : Fin dm → Bool,
          (fun i : Fin rm => ∃ j : Fin rm, i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u))) =
          (fun i : Fin rm => ∃ j : Fin rm, i < j ∧ hitCell D.A₀ D.χ₀ u (Y' i) (Y' j)) := by
        intro u; funext i; exact propext (by simp_rw [hitCell, hYA_pt, hbg.2.2.2.1])
      have hpred_ui : ∀ (u : Fin dm → Bool) (i : Fin rm),
          (fun j : Fin rm => i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u))) =
          (fun j : Fin rm => i < j ∧ hitCell D.A₀ D.χ₀ u (Y' i) (Y' j)) := by
        intro u i; funext j; exact propext (by simp_rw [hitCell, hYA_pt, hbg.2.2.2.1])
      have hcc : ∀ {β : Type} (P₁ P₂ : β → Prop) (hP : P₁ = P₂)
          (h₁ : ∃ x, P₁ x) (h₂ : ∃ x, P₂ x), Classical.choose h₁ = Classical.choose h₂ := by
        intro β P₁ P₂ hP _ _; subst hP; rfl
      have hu_eq : Classical.choose hhitA.2 = Classical.choose hhit.2 :=
        hcc _ _ hpred_eq hhitA.2 hhit.2
      have hi0_eq : Classical.choose (Classical.choose_spec hhitA.2) =
          Classical.choose (Classical.choose_spec hhit.2) := by
        have h1 : (fun i : Fin rm => ∃ j : Fin rm, i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ (Classical.choose hhitA.2)) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ (Classical.choose hhitA.2)))) =
            (fun i : Fin rm => ∃ j : Fin rm, i < j ∧ hitCell D.A₀ D.χ₀ (Classical.choose hhit.2) (Y' i) (Y' j)) := by
          rw [hu_eq]; exact hpred_u _
        exact hcc _ _ h1 (Classical.choose_spec hhitA.2) (Classical.choose_spec hhit.2)
      have hj0_eq : Classical.choose (Classical.choose_spec (Classical.choose_spec hhitA.2)) =
          Classical.choose (Classical.choose_spec (Classical.choose_spec hhit.2)) := by
        have h1 : (fun j : Fin rm => Classical.choose (Classical.choose_spec hhitA.2) < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 (Classical.choose (Classical.choose_spec hhitA.2))) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 (Classical.choose (Classical.choose_spec hhitA.2))), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ (Classical.choose hhitA.2)) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 (Classical.choose (Classical.choose_spec hhitA.2))) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 (Classical.choose (Classical.choose_spec hhitA.2)))) ∈ minLexCell A D.χ₀ (Classical.choose hhitA.2)))) =
            (fun j : Fin rm => Classical.choose (Classical.choose_spec hhit.2) < j ∧
              hitCell D.A₀ D.χ₀ (Classical.choose hhit.2) (Y' (Classical.choose (Classical.choose_spec hhit.2))) (Y' j)) := by
          have hstep : ∀ (u1 u2 : Fin dm → Bool) (i1 i2 : Fin rm), u1 = u2 → i1 = i2 →
              (fun j : Fin rm => i1 < j ∧
                ((A true (firstKFinset F rm hgoodA.2.2.1 i1) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
                  (A true (firstKFinset F rm hgoodA.2.2.1 i1), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u1) ∨
                 (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i1) ∧
                  (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i1)) ∈ minLexCell A D.χ₀ u1))) =
              (fun j : Fin rm => i2 < j ∧ hitCell D.A₀ D.χ₀ u2 (Y' i2) (Y' j)) := by
            rintro u1 _ i1 _ rfl rfl; exact hpred_ui u1 i1
          exact hstep _ _ _ _ hu_eq hi0_eq
        exact hcc _ _ h1 _ _
      have hpair_set : ∀ (i1 i2 j1 j2 : Fin rm), i1 = i2 → j1 = j2 →
          ({F' i1, F' j1} : Finset (Fin n)) = {F' i2, F' j2} := by
        rintro _ _ _ _ rfl rfl; rfl
      exact ⟨hu_eq, hpair_set _ _ _ _ hi0_eq hj0_eq⟩
    · have hhitA : ¬ (mergePairCount A D.χ₀ dm (fun i => A true (firstKFinset F rm hgoodA.2.2.1 i)) = 1 ∧
          ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
            ((A true (firstKFinset F rm hgoodA.2.2.1 i) < A true (firstKFinset F rm hgoodA.2.2.1 j) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 i), A true (firstKFinset F rm hgoodA.2.2.1 j)) ∈ minLexCell A D.χ₀ u) ∨
             (A true (firstKFinset F rm hgoodA.2.2.1 j) < A true (firstKFinset F rm hgoodA.2.2.1 i) ∧
              (A true (firstKFinset F rm hgoodA.2.2.1 j), A true (firstKFinset F rm hgoodA.2.2.1 i)) ∈ minLexCell A D.χ₀ u))) := by
        rintro ⟨h1, h2⟩
        exact hhit ⟨hmc_eq.symm.trans h1, by rw [← hpred_eq]; exact h2⟩
      rw [dite_eq_right hhitA, dite_eq_right hhit, dite_eq_right hhit, hbo]
      exact ⟨rfl, rfl⟩
  · have hgoodA : ¬ (goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧ sEpoch n δ₀ em < (S_k.card : ℝ) ∧
        rm ≤ F.card ∧ (true : Bool) = true) :=
      fun h => hgood ⟨h.2.1, h.2.2.1⟩
    rw [dite_eq_right hgoodA, dite_eq_right hgood, dite_eq_right hgood]
    exact ⟨rfl, rfl⟩

/-- Single-vertex Pos-B domination after integrating `(yr, st_suf)`:
for any `v ∈ freshRedSet D.χ₀ S_k U_k`, averaging `1[v ∉ stepKWinners] * tailExpect E d (y_v) (stepKWord)`
over `(yd, us)` is at most `Λ₂ * μ_E`. -/
private lemma step_k_posB_vertex_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (d : ℕ) (E : Fin n → List Bool → Prop)
    (S_k U_k : Finset (Fin n)) (hUk : D.U_old ⊆ U_k)
    (v : Fin n) (hvF : v ∈ freshRedSet D.χ₀ S_k U_k) :
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let rm := rEpoch n δ₀ em
    let U1 : Finset (Fin n) := U_k ∪ S_k.filter (fun x => D.χ₀ x = false)
    let α_d := {x : {x : D.R_fresh // x.1 ∉ U_k} // x.1.1 ∈ U1}
    let P_d := FinProb.pi (fun _ : α_d => FinProb.uniform (Ω := Fin n))
    let P_us := (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
      (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    have hv_props : v ∈ D.R_fresh ∧ v ∉ U_k ∧ v ∈ U1 := by
      have hf := Finset.mem_filter.mp hvF
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let idx_v : α_d := ⟨⟨⟨v, hv_props.1⟩, hv_props.2.1⟩, hv_props.2.2⟩
    open Classical in
    P_d.expect (fun yd => P_us.expect (fun us =>
      if v ∉ stepKWinners D S_k U_k hUk yd then
        tailExpect E d (yd idx_v) (List.ofFn (stepKWord D S_k U_k hUk yd us))
      else 0)) ≤
    Lambda2 * μ_E := by
  classical
  intro em dm rm U1 α_d P_d P_us μ_E hv_props idx_v
  have hμ_nn : 0 ≤ μ_E := muE_nonneg d E
  by_cases hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ (freshRedSet D.χ₀ S_k U_k).card
  · -- Good branch: split into Miss + avoiding-pair Hit
    let F := freshRedSet D.χ₀ S_k U_k
    let F' := firstKFinset F rm hgood.2
    have hF'_inj : Function.Injective F' := firstKFinset_injective F rm hgood.2
    have hF'_props : ∀ i : Fin rm, F' i ∈ D.R_fresh ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
      have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    let idx_F : Fin rm → α_d := fun i => ⟨⟨⟨F' i, (hF'_props i).1⟩, (hF'_props i).2.1⟩, (hF'_props i).2.2⟩
    let pairs_avoid : Finset (Fin rm × Fin rm) :=
      Finset.univ.filter (fun p => p.1 < p.2 ∧ F' p.1 ≠ v ∧ F' p.2 ≠ v)
    let missTerm : (α_d → Fin n) → (Fin dm → Bool) × Fin (missSamplerDenom n dm rm) → ℝ :=
      fun yd us => tailExpect E d (yd idx_v) (List.ofFn (sampleMiss (blueObs D.A₀ D.χ₀) rm us.2))
    let hitTerm : (α_d → Fin n) → ℝ := fun yd =>
      ∑ u : Fin dm → Bool, ∑ p ∈ pairs_avoid,
        if hitCell D.A₀ D.χ₀ u (yd (idx_F p.1)) (yd (idx_F p.2)) then
          tailExpect E d (yd idx_v) (List.ofFn u)
        else 0
    have hpt : ∀ (yd : α_d → Fin n) (us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm)),
        (if v ∉ stepKWinners D S_k U_k hUk yd then
          tailExpect E d (yd idx_v) (List.ofFn (stepKWord D S_k U_k hUk yd us))
        else 0) ≤
        missTerm yd us + hitTerm yd := by
      intro yd us
      have hmiss_nn : 0 ≤ missTerm yd us := tailExpect_nonneg E d _ _
      have hhit_nn : 0 ≤ hitTerm yd :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun p _ => by
          split_ifs
          · exact tailExpect_nonneg E d _ _
          · exact le_rfl
      unfold stepKWinners stepKWord
      dsimp only
      rw [dite_eq_left hgood, dite_eq_left hgood]
      by_cases hhit : mergePairCount D.A₀ D.χ₀ dm (fun i => yd (idx_F i)) = 1 ∧
          ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.A₀ D.χ₀ u (yd (idx_F i)) (yd (idx_F j))
      · rw [dite_eq_left hhit, dite_eq_left hhit]
        set u := Classical.choose hhit.2
        have hpair := Classical.choose_spec hhit.2
        set i0 := Classical.choose hpair
        have hj := Classical.choose_spec hpair
        set j0 := Classical.choose hj
        by_cases hvnot : v ∉ ({F' i0, F' j0} : Finset (Fin n))
        · rw [ite_eq_left hvnot]
          have hij_spec : i0 < j0 ∧ hitCell D.A₀ D.χ₀ u (yd (idx_F i0)) (yd (idx_F j0)) :=
            Classical.choose_spec hj
          have hne1 : F' i0 ≠ v := fun h => hvnot (by simp [h])
          have hne2 : F' j0 ≠ v := fun h => hvnot (by simp [h])
          have hp_mem : (i0, j0) ∈ pairs_avoid := by
            simp [pairs_avoid, hij_spec.1, hne1, hne2]
          have hterm_le : tailExpect E d (yd idx_v) (List.ofFn u) ≤ hitTerm yd := by
            have h1 : tailExpect E d (yd idx_v) (List.ofFn u) ≤
                ∑ p ∈ pairs_avoid,
                  if hitCell D.A₀ D.χ₀ u (yd (idx_F p.1)) (yd (idx_F p.2)) then
                    tailExpect E d (yd idx_v) (List.ofFn u)
                  else 0 := by
              have hsingle := Finset.single_le_sum
                (f := fun p : Fin rm × Fin rm =>
                  if hitCell D.A₀ D.χ₀ u (yd (idx_F p.1)) (yd (idx_F p.2)) then
                    tailExpect E d (yd idx_v) (List.ofFn u)
                  else 0)
                (fun p _ => by split_ifs; exact tailExpect_nonneg E d _ _; exact le_rfl)
                hp_mem
              simpa [hij_spec.2] using hsingle
            have h2 := Finset.single_le_sum
              (f := fun u' : Fin dm → Bool => ∑ p ∈ pairs_avoid,
                if hitCell D.A₀ D.χ₀ u' (yd (idx_F p.1)) (yd (idx_F p.2)) then
                  tailExpect E d (yd idx_v) (List.ofFn u')
                else 0)
              (fun u' _ => Finset.sum_nonneg fun p _ => by
                split_ifs; exact tailExpect_nonneg E d _ _; exact le_rfl)
              (Finset.mem_univ u)
            exact le_trans h1 h2
          linarith only [hmiss_nn, hterm_le]
        · rw [ite_eq_right hvnot]; linarith only [hmiss_nn, hhit_nn]
      · rw [dite_eq_right hhit, dite_eq_right hhit]
        simp only [Finset.notMem_empty, not_false_eq_true, ↓reduceIte]
        change missTerm yd us ≤ missTerm yd us + hitTerm yd
        linarith only [hhit_nn]
    have hmiss_bound : P_d.expect (fun yd => P_us.expect (fun us => missTerm yd us)) ≤
        (1 / (1 - M_ub)) * μ_E := by
      have hus_eval : ∀ yd : α_d → Fin n, P_us.expect (fun us => missTerm yd us) =
          ∑ u : Fin dm → Bool, qMiss D.A₀ D.χ₀ rm u * tailExpect E d (yd idx_v) (List.ofFn u) := by
        intro yd
        dsimp only [P_us, missTerm]
        unfold FinProb.expect
        rw [Fintype.sum_prod_type]
        simp_rw [FinProb.prod]
        trans (∑ u_w : Fin dm → Bool,
            (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).weight u_w *
              ∑ s : Fin (missSamplerDenom n dm rm),
                (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).weight s *
                  tailExpect E d (yd idx_v) (List.ofFn (sampleMiss (blueObs D.A₀ D.χ₀) rm s)))
        · apply Finset.sum_congr rfl; intro u_w _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _; ring
        · rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
          exact sampleMiss_expect_eq hadm D (fun u => tailExpect E d (yd idx_v) (List.ofFn u))
      simp_rw [hus_eval]
      calc P_d.expect (fun yd => ∑ u : Fin dm → Bool,
              qMiss D.A₀ D.χ₀ rm u * tailExpect E d (yd idx_v) (List.ofFn u))
          ≤ P_d.expect (fun yd => ∑ u : Fin dm → Bool,
              ((1 / (1 - M_ub)) * wordProbAlpha alphaTilt (List.ofFn u)) *
                tailExpect E d (yd idx_v) (List.ofFn u)) := by
            apply FinProb.expect_mono; intro yd
            apply Finset.sum_le_sum; intro u _
            exact mul_le_mul_of_nonneg_right (qMiss_bounds hadm D u).2 (tailExpect_nonneg E d _ _)
        _ = (1 / (1 - M_ub)) * P_d.expect (fun yd =>
              (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).expect
                (fun u => tailExpect E d (yd idx_v) (List.ofFn u))) := by
            rw [← FinProb.expect_const_mul]
            congr 1; funext yd
            unfold FinProb.expect
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            rw [wordProbAlpha_eq_wordDist_weight]; ring
        _ = (1 / (1 - M_ub)) * μ_E := by
            congr 1
            simp_rw [wordDist_expect_tailExpect E d dm]
            exact pi_uniform_expect_coord idx_v (fun y =>
              (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect
                (fun u => if E y (List.ofFn u) then (1 : ℝ) else 0))
    have hhit_bound : P_d.expect (fun yd => hitTerm yd) ≤ M_ub * μ_E := by
      dsimp only [hitTerm]
      rw [FinProb.expect_sum]
      calc ∑ u : Fin dm → Bool, P_d.expect (fun yd => ∑ p ∈ pairs_avoid,
              if hitCell D.A₀ D.χ₀ u (yd (idx_F p.1)) (yd (idx_F p.2)) then
                tailExpect E d (yd idx_v) (List.ofFn u)
              else 0)
          = ∑ u : Fin dm → Bool,
              ((FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y (List.ofFn u))) *
                (∑ _p ∈ pairs_avoid, 2 * ((minLexCell D.A₀ D.χ₀ u).card : ℝ) / ((n : ℝ) ^ 2)) := by
            apply Finset.sum_congr rfl; intro u _
            rw [FinProb.expect_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p hp
            have hpm := Finset.mem_filter.mp hp
            have hab : idx_v ≠ idx_F p.1 := fun h =>
              hpm.2.2.1 (congrArg (fun x : α_d => x.1.1.1) h).symm
            have hac : idx_v ≠ idx_F p.2 := fun h =>
              hpm.2.2.2 (congrArg (fun x : α_d => x.1.1.1) h).symm
            have hbc : idx_F p.1 ≠ idx_F p.2 := fun h =>
              ne_of_lt hpm.2.1 (hF'_inj (congrArg (fun x : α_d => x.1.1.1) h))
            exact pi_uniform_expect_hitCell_triple D.A₀ D.χ₀ u idx_v (idx_F p.1) (idx_F p.2)
              hab hac hbc (fun y => tailExpect E d y (List.ofFn u))
        _ ≤ ∑ u : Fin dm → Bool,
              ((FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y (List.ofFn u))) *
                (M_ub * wordProbAlpha alphaTilt (List.ofFn u)) := by
            apply Finset.sum_le_sum; intro u _
            apply mul_le_mul_of_nonneg_left
            · exact pairs_sub_hitCell_bound hadm D u pairs_avoid
                (fun p hp => (Finset.mem_filter.mp hp).2.1)
            · exact expect_nonneg _ _ fun y => tailExpect_nonneg E d y _
        _ = M_ub * μ_E := by
            have hrew : ∑ u : Fin dm → Bool,
                ((FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y (List.ofFn u))) *
                  (M_ub * wordProbAlpha alphaTilt (List.ofFn u)) =
                M_ub * (FinProb.uniform (Ω := Fin n)).expect (fun y =>
                  (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).expect
                    (fun u => tailExpect E d y (List.ofFn u))) := by
              unfold FinProb.expect
              rw [Finset.mul_sum]
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro y _
              apply Finset.sum_congr rfl; intro u _
              rw [wordProbAlpha_eq_wordDist_weight]; ring
            rw [hrew]
            congr 1
            congr 1; funext y
            exact wordDist_expect_tailExpect E d dm y
    calc P_d.expect (fun yd => P_us.expect (fun us =>
            if v ∉ stepKWinners D S_k U_k hUk yd then
              tailExpect E d (yd idx_v) (List.ofFn (stepKWord D S_k U_k hUk yd us))
            else 0))
        ≤ P_d.expect (fun yd => P_us.expect (fun us => missTerm yd us + hitTerm yd)) := by
          apply FinProb.expect_mono; intro yd
          apply FinProb.expect_mono; intro us
          exact hpt yd us
      _ = P_d.expect (fun yd => P_us.expect (fun us => missTerm yd us)) +
            P_d.expect (fun yd => hitTerm yd) := by
          simp_rw [FinProb.expect_add, FinProb.expect_const]
      _ ≤ (1 / (1 - M_ub)) * μ_E + M_ub * μ_E := add_le_add hmiss_bound hhit_bound
      _ = (1 / (1 - M_ub) + M_ub) * μ_E := by ring
      _ ≤ Lambda2 * μ_E := mul_le_mul_of_nonneg_right inv_add_Mub_le_Lambda2 hμ_nn
  · -- Non-good branch: `u_k = us.1 ~ wordDist dm`, independent of `yd`
    have hsimp : ∀ (yd : α_d → Fin n) (us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm)),
        (if v ∉ stepKWinners D S_k U_k hUk yd then
          tailExpect E d (yd idx_v) (List.ofFn (stepKWord D S_k U_k hUk yd us))
        else 0) = tailExpect E d (yd idx_v) (List.ofFn us.1) := by
      intro yd us
      unfold stepKWinners stepKWord
      dsimp only
      rw [dite_eq_right hgood, dite_eq_right hgood]
      simp
    simp_rw [hsimp]
    have hus_eval : ∀ (yd : α_d → Fin n), P_us.expect (fun us => tailExpect E d (yd idx_v) (List.ofFn us.1)) =
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).expect
          (fun u => tailExpect E d (yd idx_v) (List.ofFn u)) := by
      intro yd
      dsimp only [P_us]
      unfold FinProb.expect
      rw [Fintype.sum_prod_type]
      simp_rw [FinProb.prod]
      apply Finset.sum_congr rfl; intro u _
      trans ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).weight u *
          tailExpect E d (yd idx_v) (List.ofFn u)) *
          ∑ s : Fin (missSamplerDenom n dm rm),
            (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).weight s
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _; ring
      · rw [FinProb.sum_one, mul_one]
    have hrew_d : (fun yd : α_d → Fin n => P_us.expect (fun us => tailExpect E d (yd idx_v) (List.ofFn us.1))) =
        (fun yd : α_d → Fin n => (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect
          (fun u => if E (yd idx_v) (List.ofFn u) then (1 : ℝ) else 0)) :=
      funext fun yd => (hus_eval yd).trans (wordDist_expect_tailExpect E d dm (yd idx_v))
    rw [hrew_d]
    rw [pi_uniform_expect_coord idx_v (fun y =>
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect
        (fun u => if E y (List.ofFn u) then (1 : ℝ) else 0))]
    nlinarith only [one_le_Lambda2, hμ_nn]

/-- Step-`k` Pos-B domination at fixed `(S_k, U_k, w_pre, Y_bg)` (with `w_pre.length = t`). -/
private lemma step_k_posB_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k t τ : ℕ) (hk : k < B_macro n)
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))
    (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (E : Fin n → List Bool → Prop)
    (S_k U_k : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n)
    (hUk : D.U_old ⊆ U_k)
    (F_det : Finset (Fin n)) (hF_sub : F_det ⊆ freshRedSet D.χ₀ S_k U_k) :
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
      if sa_k.1 = true then
        (((F_det \ r_k.2.2.2).filter (fun v =>
          E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)
      else 0))) ≤
    Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
  classical
  intro d em μ_E P_Y P_sa P_suf
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let P_us := (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
    (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
  have hbit_pull : ∀ Y_rem,
      P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
        let r_k := localOneStep D A sa_k S_k U_k
        let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
        if sa_k.1 = true then
          (((F_det \ r_k.2.2.2).filter (fun v =>
            E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)
        else 0)) =
      alphaTilt * P_us.expect (fun us => P_suf.expect (fun st_suf =>
        let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
        let r_k := localOneStep D A (true, us) S_k U_k
        let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
        (((F_det \ r_k.2.2.2).filter (fun v =>
          E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ))) := by
    intro Y_rem
    dsimp only [P_sa, stepAuxProb, P_us]
    unfold FinProb.expect
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, FinProb.prod, FinProb.bernoulli, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro us _
    ring
  simp_rw [hbit_pull]
  rw [FinProb.expect_const_mul]
  have hgoal_rw : Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E =
      alphaTilt * ((F_det.card : ℝ) * (Lambda2 * μ_E)) := by ring
  rw [hgoal_rw]
  apply mul_le_mul_of_nonneg_left _ alphaTilt_nonneg
  set U1 : Finset (Fin n) := U_k ∪ S_k.filter (fun x => D.χ₀ x = false)
  have hUk_sub : U_k ⊆ U1 := Finset.subset_union_left
  have hU1_old : D.U_old ⊆ U1 := Finset.Subset.trans hUk hUk_sub
  obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
    pi_uniform_split_pred (α := {v : D.R_fresh // v.1 ∉ U_k}) (n := n) (fun v => v.1.1 ∈ U1)
  let α_d := {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∈ U1}
  let P_d := FinProb.pi (fun _ : α_d => FinProb.uniform (Ω := Fin n))
  let P_r := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} =>
    FinProb.uniform (Ω := Fin n))
  let eRest : {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} ≃ {v : D.R_fresh // v.1 ∉ U1} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, fun h => x.2 (hUk_sub h)⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eFun : ({v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} → Fin n) ≃
      ({v : D.R_fresh // v.1 ∉ U1} → Fin n) :=
    Equiv.arrowCongr eRest (Equiv.refl (Fin n))
  have hreidx_Y : ∀ G : ({v : D.R_fresh // v.1 ∉ U_k} → Fin n) → ℝ,
      P_Y.expect G = P_d.expect (fun yd => P_r.expect (fun yr => G (eU.symm (yd, yr)))) := by
    intro G; unfold FinProb.expect; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eU.injective h)
      (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
    intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
  rw [hreidx_Y]
  have hv_props : ∀ v ∈ F_det, v ∈ D.R_fresh ∧ v ∉ U_k ∧ v ∈ U1 := by
    intro v hv
    have hf := Finset.mem_filter.mp (hF_sub hv)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
      hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
  have hinner_d : ∀ (yd : α_d → Fin n),
      P_r.expect (fun yr => P_us.expect (fun us => P_suf.expect (fun st_suf =>
        let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
        let r_k := localOneStep D A (true, us) S_k U_k
        let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
        (((F_det \ r_k.2.2.2).filter (fun v =>
          E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)))) =
      ∑ v ∈ F_det, P_us.expect (fun us =>
        if hv : v ∈ F_det then
          if v ∉ stepKWinners D S_k U_k hUk yd then
            tailExpect E d (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
          else 0
        else 0) := by
    intro yd
    let Y_bg1 : D.R_fresh → Fin n := fun v =>
      if hv : v.1 ∉ U_k then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
    have hY_eq : ∀ yr, overrideY U_k Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
      intro yr; funext v
      by_cases hv : v.1 ∉ U_k
      · by_cases hv' : v.1 ∈ U1
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
          exact heU1 yd yr ⟨v, hv⟩ hv'
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
            Equiv.coe_fn_mk, eRest]
          exact heU2 yd yr ⟨v, hv⟩ hv'
      · have hv' : v.1 ∈ U1 := hUk_sub (not_not.mp hv)
        simp [overrideY, hv, hv', Y_bg1]
    have hS1_eq : ∀ yr, S_k.image (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))) true) =
        S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true) := by
      intro yr; apply Finset.image_congr; intro x hx
      rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
      split_ifs with hxR
      · have hxU1 : x ∈ U1 :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
        simp [overrideY, hxU1]
      · rfl
    have hrk_eq : ∀ yr us,
        let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
        let r_k := localOneStep D A (true, us) S_k U_k
        r_k.2.2.1 = stepKWord D S_k U_k hUk yd us ∧ r_k.2.2.2 = stepKWinners D S_k U_k hUk yd ∧
        (r_k.1, r_k.2.1) = detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
          (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us)) := by
      intro yr us
      have huW := localOneStep_true_eq_stepK D S_k U_k hUk yd
        (overrideY U_k Y_bg (eU.symm (yd, yr)))
        (fun x hx1 hx2 => by simp only [overrideY, hx1]; exact heU1 yd yr ⟨x, hx1⟩ hx2)
        us
      refine ⟨huW.1, huW.2, ?_⟩
      have hdet := (localOneStep_winners_spec D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))))
        (true, us) S_k U_k hUk).1
      rw [huW.1] at hdet
      simp only [detRun, ↓reduceIte] at hdet
      rw [hS1_eq yr] at hdet
      conv_rhs at hdet => rw [hY_eq yr]
      exact hdet
    have hAv_eq : ∀ yr v (hv : v ∈ F_det),
        patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))) true v =
        yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩ := by
      intro yr v hv
      simp only [patchDFA, Bool.true_eq_false, ↓reduceIte, (hv_props v hv).1, ↓reduceDIte,
        overrideY, (hv_props v hv).2.1]
      exact heU1 yd yr ⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩ (hv_props v hv).2.2
    have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} =
        Fintype.card {v : D.R_fresh // v.1 ∉ U1} := Fintype.card_congr eRest
    have hPr_eq : ∀ G : ({v : D.R_fresh // v.1 ∉ U1} → Fin n) → ℝ,
        P_r.expect (fun yr => G (eFun yr)) =
        (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))).expect G := by
      intro G; unfold FinProb.expect
      refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eFun.injective h)
        (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
      intro yr _; congr 1
      simp only [P_r, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hcard_eq]
    have hrew1 : ∀ yr,
        P_us.expect (fun us => P_suf.expect (fun st_suf =>
          let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
          let r_k := localOneStep D A (true, us) S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          (((F_det \ r_k.2.2.2).filter (fun v =>
            E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ))) =
        ∑ v ∈ F_det, P_us.expect (fun us =>
          if hv : v ∈ F_det then
            if v ∉ stepKWinners D S_k U_k hUk yd then
              P_suf.expect (fun st_suf =>
                let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
                let r := detRun A D.χ₀ (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1
                  (List.ofFn (stepKWord D S_k U_k hUk yd us))
                if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                    ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                      (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
                then (1 : ℝ) else 0)
            else 0
          else 0) := by
      intro yr
      rw [← FinProb.expect_sum]
      apply congrArg P_us.expect; funext us
      have hcard_sum : ∀ st_suf,
          let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
          let r_k := localOneStep D A (true, us) S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          (((F_det \ r_k.2.2.2).filter (fun v =>
            E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ) =
          ∑ v ∈ F_det,
            if hv : v ∈ F_det then
              if v ∉ stepKWinners D S_k U_k hUk yd then
                let A1 := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
                let r := detRun A1 D.χ₀ (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1
                  (List.ofFn (stepKWord D S_k U_k hUk yd us))
                if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                    ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                      (stepsRun D A1 (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
                then (1 : ℝ) else 0
              else 0
            else 0 := by
        intro st_suf
        obtain ⟨hu_eq, hW_eq, hdet_eq⟩ := hrk_eq yr us
        have hr1 : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).1 =
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
              (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us))).1 :=
          congrArg Prod.fst hdet_eq
        have hr2 : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.1 =
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
              (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us))).2 :=
          congrArg Prod.snd hdet_eq
        dsimp only
        have hfilt : (F_det \ (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.2.2).filter (fun v =>
            E (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))) true v)
              ((List.ofFn (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.2.1 ++
                (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (B_macro n - k - 1) st_suf
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).1
                  (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.1).2.2.1).take d)) =
            F_det.filter (fun v => v ∉ stepKWinners D S_k U_k hUk yd ∧
              E (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))) true v)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
                    (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
                      (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us))).1
                    (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
                      (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1).take d)) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          rw [hW_eq, hu_eq, hr1, hr2, hY_eq yr]
          tauto
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro v hv
        simp only [hv, ↓reduceDIte, hAv_eq yr v hv]
        by_cases hvn : v ∉ stepKWinners D S_k U_k hUk yd <;> simp [hvn]
      simp_rw [hcard_sum]
      rw [FinProb.expect_sum]
      apply Finset.sum_congr rfl; intro v hv
      simp only [hv, ↓reduceDIte]
      by_cases hvn : v ∉ stepKWinners D S_k U_k hUk yd
      · rw [ite_eq_left_iff.mpr (fun h => absurd hvn h)]
        apply congrArg P_suf.expect; funext st_suf
        exact ite_eq_left_iff.mpr (fun h => absurd hvn h)
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hvn)]
        trans P_suf.expect (fun _ => (0 : ℝ))
        · apply congrArg P_suf.expect; funext st_suf
          exact ite_eq_right_iff.mpr (fun h => absurd h hvn)
        · exact P_suf.expect_const 0
    simp_rw [hrew1]
    rw [FinProb.expect_sum]
    apply Finset.sum_congr rfl; intro v hv
    simp only [hv, ↓reduceDIte]
    have hswap : P_r.expect (fun yr => P_us.expect (fun us =>
        if v ∉ stepKWinners D S_k U_k hUk yd then
          P_suf.expect (fun st_suf =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
            let r := detRun A D.χ₀ (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
            then (1 : ℝ) else 0)
        else 0)) =
        P_us.expect (fun us => P_r.expect (fun yr =>
          if v ∉ stepKWinners D S_k U_k hUk yd then
            P_suf.expect (fun st_suf =>
              let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
              let r := detRun A D.χ₀ (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1
                (List.ofFn (stepKWord D S_k U_k hUk yd us))
              if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                  ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                    (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
              then (1 : ℝ) else 0)
          else 0)) := by
      unfold FinProb.expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro us _; apply Finset.sum_congr rfl; intro yr _; ring
    rw [hswap]
    apply congrArg P_us.expect; funext us
    by_cases hvn : v ∉ stepKWinners D S_k U_k hUk yd
    · rw [ite_eq_left_iff.mpr (fun h => absurd hvn h)]
      have hconst_if : (fun yr => if v ∉ stepKWinners D S_k U_k hUk yd then
          P_suf.expect (fun st_suf =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
            let r := detRun A D.χ₀ (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
            then (1 : ℝ) else 0) else 0) =
          (fun yr => P_suf.expect (fun st_suf =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
            let r := detRun A D.χ₀ (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
            then (1 : ℝ) else 0)) := funext fun _ => ite_eq_left_iff.mpr (fun h => absurd hvn h)
      rw [hconst_if, hPr_eq (fun y' => P_suf.expect (fun st_suf =>
        let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 y')
        let r := detRun A D.χ₀ (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1
          (List.ofFn (stepKWord D S_k U_k hUk yd us))
        if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
            ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
              (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
        then (1 : ℝ) else 0))]
      apply detRun_stepsRun_expect_append_take hadm D (B_macro n - k - 1)
        (List.ofFn (stepKWord D S_k U_k hUk yd us))
        (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 Y_bg1 hU1_old d
      · simp only [List.length_ofFn]
        have hLdef : macroBlockLen n δ₀ em = L_macro n + B_macro n * (1 + dm) := rfl
        have hmul : B_macro n * (1 + dm) =
            k * (1 + dm) + (1 + dm) + (B_macro n - k - 1) * (1 + dm) := by
          have hB : B_macro n = k + 1 + (B_macro n - k - 1) := by omega
          conv_lhs => rw [hB]
          ring
        dsimp only [dm, em] at *
        omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hvn)]
      have hconst0 : (fun yr => if v ∉ stepKWinners D S_k U_k hUk yd then
          P_suf.expect (fun st_suf =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
            let r := detRun A D.χ₀ (S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1
              (List.ofFn (stepKWord D S_k U_k hUk yd us))
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((List.ofFn (stepKWord D S_k U_k hUk yd us) ++
                  (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
            then (1 : ℝ) else 0) else 0) = fun _ => (0 : ℝ) :=
        funext fun _ => ite_eq_right_iff.mpr (fun h => absurd h hvn)
      rw [hconst0, FinProb.expect_const]
  simp_rw [hinner_d]
  rw [FinProb.expect_sum]
  calc ∑ v ∈ F_det, P_d.expect (fun yd => P_us.expect (fun us =>
          if hv : v ∈ F_det then
            if v ∉ stepKWinners D S_k U_k hUk yd then
              tailExpect E d (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                (List.ofFn (stepKWord D S_k U_k hUk yd us))
            else 0
          else 0))
      ≤ ∑ _v ∈ F_det, (Lambda2 * μ_E) := by
        apply Finset.sum_le_sum; intro v hv
        simp only [hv, ↓reduceDIte]
        exact step_k_posB_vertex_bound hadm D d E S_k U_k hUk v (hF_sub hv)
    _ = (F_det.card : ℝ) * (Lambda2 * μ_E) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Full Position-B (`r = 0`) Non-Hit domination (both `_uncond` and `_cond`). -/
private lemma posB_nonHit_dom {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ k : ℕ) (ht_ge : L_macro n ≤ t) (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (hk : k < B_macro n) (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)))
    (hr0 : (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0)
    (F_sub : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub (patchDFA D.A₀ D.R_fresh Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    let LHS : ℝ :=
      (localProb D).expect (fun z =>
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          ((((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t) \
              localWinners D z.1 z.2).filter (fun v =>
            E (patchDFA D.A₀ D.R_fresh z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0)
    LHS ≤ Lambda2 * alphaTilt *
      (localProb D).expect (fun z =>
        ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E ∧
    LHS ≤ Lambda2 *
      (localProb D).expect (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E := by
  classical
  intro d μ_E LHS
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let F_sub' : BinaryDFA n → List Bool → ℕ → Finset (Fin n) :=
    fun A w t' => F_sub A w t' ∩ freshAt A D.χ₀ D.S₀ D.U_old w t'
  have hF'_eq : ∀ Y mb,
      F_sub' (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t =
      F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t := fun Y mb =>
    Finset.inter_eq_left.mpr (hsub Y mb)
  have hsub' : ∀ A w, F_sub' A w t ⊆ freshAt A D.χ₀ D.S₀ D.U_old w t := fun _ _ =>
    Finset.inter_subset_right
  have hadapt' := inter_freshAt_adapted D t F_sub hadapt
  let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose
  let H₁ : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if sa_k.1 = true then
        (((F_sub' A w_full t \ r_k.2.2.2).filter (fun v =>
          E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)
      else 0
  let H₂_uncond : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)
  let H₂_cond : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      Lambda2 * μ_E * (if sa_k.1 = true then ((F_sub' A w_full t).card : ℝ) else 0)
  have hz_get : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ em,
      let A := patchDFA D.A₀ D.R_fresh z.1
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      let r_k := localOneStep D A p.2.1 r_pre.1 r_pre.2.1
      let r_suf := stepsRun D A (B_macro n - k - 1) p.2.2 r_k.1 r_k.2.1
      (localWord D z.1 z.2)[t]? = some p.2.1.1 ∧
      (localWord D z.1 z.2).drop (t + 1) = List.ofFn r_k.2.2.1 ++ r_suf.2.2.1 := by
    intro z
    obtain ⟨hw, _, hlen, _⟩ := localWord_split_at_k D k hk z.1 z.2
    have hlen_t : (List.ofFn z.2.1 ++
        (stepsRun D (patchDFA D.A₀ D.R_fresh z.1) k (eSt z.2.2).1
          (detRun (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)).1
          (detRun (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)).2).2.2.1).length = t :=
      hlen.trans ht_eq.symm
    refine ⟨?_, ?_⟩
    · rw [hw, List.getElem?_append_right (le_of_eq hlen_t), hlen_t, Nat.sub_self]; rfl
    · rw [hw, List.drop_append, List.drop_of_length_le (by rw [hlen_t]; exact Nat.le_succ t),
        List.nil_append, hlen_t, Nat.add_sub_cancel_left]; rfl
  have hLHS_le : LHS ≤ (localProb D).expect (fun z =>
      let A := patchDFA D.A₀ D.R_fresh z.1
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      H₁ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    dsimp only [LHS]
    apply FinProb.expect_mono; intro z
    obtain ⟨hw, hwin, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    obtain ⟨hget, hdrop⟩ := hz_get z
    have hnotpad : ¬ (t < L_macro n) := not_lt.mpr ht_ge
    have hnh : ¬ isHitStepAt D z.1 z.2 t := by
      unfold isHitStepAt; dsimp only; rw [ite_eq_right hnotpad]
      by_cases hk' : (t - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n
      · rw [dite_eq_left hk']; rintro ⟨hrne, _⟩; exact hrne hr0
      · rw [dite_eq_right hk']; exact not_false
    dsimp only [H₁, eSt]
    rw [hget, ← hF'_eq z.1 z.2, hdrop]
    by_cases hb : (eSt z.2.2).2.1.1 = true
    · dsimp only [eSt] at hb ⊢
      simp only [hnh, not_false_eq_true, hb, and_self, ↓reduceIte]
      rw [hw, hb]
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.sdiff_subset_sdiff Subset.rfl hwin)))
    · dsimp only [eSt] at hb ⊢
      simp [hb]
  have hRHS_uncond_eq :
      Lambda2 * alphaTilt *
        (localProb D).expect (fun z =>
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E =
      (localProb D).expect (fun z =>
        let A := patchDFA D.A₀ D.R_fresh z.1
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H₂_uncond r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    have hmul : Lambda2 * alphaTilt *
        (localProb D).expect (fun z =>
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E =
        (Lambda2 * alphaTilt * μ_E) *
        (localProb D).expect (fun z =>
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) := by ring
    rw [hmul, ← (localProb D).expect_const_mul]
    apply congrArg (localProb D).expect; funext z
    obtain ⟨hw, _, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    dsimp only [H₂_uncond, eSt]; rw [← hF'_eq z.1 z.2, hw]
  have hRHS_cond_eq :
      Lambda2 *
        (localProb D).expect (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E =
      (localProb D).expect (fun z =>
        let A := patchDFA D.A₀ D.R_fresh z.1
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H₂_cond r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    have hmul : Lambda2 *
        (localProb D).expect (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E =
        (Lambda2 * μ_E) *
        (localProb D).expect (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) := by ring
    rw [hmul, ← (localProb D).expect_const_mul]
    apply congrArg (localProb D).expect; funext z
    obtain ⟨hw, _, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    obtain ⟨hget, _⟩ := hz_get z
    dsimp only [H₂_cond]; rw [hget, ← hF'_eq z.1 z.2, hw]
    dsimp only [eSt]
    simp only [Option.some.injEq]
  have hstep_posB : ∀ (S_k U_k : Finset (Fin n)) (w_pre : List Bool) (Y_bg : D.R_fresh → Fin n),
      D.U_old ⊆ U_k → w_pre.length = L_macro n + k * (1 + dm) →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg) D.χ₀ D.S₀ D.U_old w_pre = (S_k, U_k) →
      let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_k} => FinProb.uniform (Ω := Fin n))
      let P_sa := stepAuxProb n δ₀ em
      let P_suf := FinProb.pi (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
      P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ≤
      P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        H₂_uncond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ∧
      P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ≤
      P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        H₂_cond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) := by
    intro S_k U_k w_pre Y_bg hUk hw_pre hdet_k P_Y P_sa P_suf
    set F_det := F_sub' (patchDFA D.A₀ D.R_fresh Y_bg) w_pre t
    have hw_len_t : w_pre.length = t := hw_pre.trans ht_eq.symm
    have hF_sub : F_det ⊆ freshRedSet D.χ₀ S_k U_k := by
      have h1 := hsub' (patchDFA D.A₀ D.R_fresh Y_bg) w_pre
      unfold freshAt detStateAt detRevAt at h1
      rw [List.take_of_length_le (le_of_eq hw_len_t), hdet_k] at h1
      exact h1
    have hdet_ov : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U_k} → Fin n,
        detRun (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ D.S₀ D.U_old w_pre = (S_k, U_k) := by
      intro Y_rem
      rw [← hdet_k]
      exact detRun_congr_on_U_end
        (A₁ := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem))
        (A₂ := patchDFA D.A₀ D.R_fresh Y_bg)
        (funext fun _ => rfl)
        (fun v hv => by have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
                        simp [patchDFA, hnotR])
        D.S₀ D.U_old w_pre
        (fun v hv => by
          rw [hdet_k] at hv; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hvR <;> simp [overrideY, hv])
    have hF_const : ∀ (Y_rem : {v : D.R_fresh // v.1 ∉ U_k} → Fin n) (w_tail : List Bool),
        F_sub' (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) (w_pre ++ w_tail) t = F_det := by
      intro Y_rem w_tail
      apply hadapt'
      · rw [List.take_left' hw_len_t, List.take_of_length_le (le_of_eq hw_len_t)]
      · intro v hv
        have hvUk : v.1 ∈ U_k := by
          unfold detRevAt at hv
          rw [List.take_left' hw_len_t, hdet_ov Y_rem] at hv
          exact hv
        simp [overrideY, hvUk]
    have h1_rew : P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ≤
        Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
      have heq : P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
          H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) =
          P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
            let r_k := localOneStep D A sa_k S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            if sa_k.1 = true then
              (((F_det \ r_k.2.2.2).filter (fun v =>
                E (A true v) ((List.ofFn r_k.2.2.1 ++ r_suf.2.2.1).take d))).card : ℝ)
            else 0))) := by
        apply congrArg P_Y.expect; funext Y_rem
        apply congrArg P_sa.expect; funext sa_k
        apply congrArg P_suf.expect; funext st_suf
        dsimp only [H₁]; rw [hF_const Y_rem]
      rw [heq]
      exact step_k_posB_bound hadm D k t τ hk ht_eq ht_lt hτ_le E S_k U_k Y_bg hUk F_det hF_sub
    have h2u_eq : P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        H₂_uncond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) =
        Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
      have hc : ∀ Y_rem sa_k st_suf,
          H₂_uncond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf =
          Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
        intro Y_rem sa_k st_suf; dsimp only [H₂_uncond]; rw [hF_const Y_rem]; ring
      simp_rw [hc, FinProb.expect_const]
    have h2c_eq : P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        H₂_cond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) =
        Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
      have hc : ∀ Y_rem sa_k, P_suf.expect (fun st_suf =>
          H₂_cond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf) =
          if sa_k.1 = true then Lambda2 * μ_E * (F_det.card : ℝ) else 0 := by
        intro Y_rem sa_k
        have hpt : ∀ st_suf, H₂_cond S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf =
            if sa_k.1 = true then Lambda2 * μ_E * (F_det.card : ℝ) else 0 := by
          intro st_suf; dsimp only [H₂_cond]; rw [hF_const Y_rem]; split_ifs <;> ring
        simp_rw [hpt, FinProb.expect_const]
      simp_rw [hc]
      have hsa : P_sa.expect (fun sa_k =>
          if sa_k.1 = true then Lambda2 * μ_E * (F_det.card : ℝ) else 0) =
          Lambda2 * alphaTilt * (F_det.card : ℝ) * μ_E := by
        dsimp only [P_sa, stepAuxProb]; unfold FinProb.expect
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, FinProb.prod, FinProb.bernoulli, mul_zero,
          Finset.sum_const_zero, add_zero]
        trans (alphaTilt * (Lambda2 * μ_E * (F_det.card : ℝ))) *
            ∑ us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm),
              ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
                (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))).weight us
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro us _
          simp only [FinProb.prod]; ring
        · rw [FinProb.sum_one]; ring
      rw [hsa, FinProb.expect_const]
    rw [h2u_eq, h2c_eq]
    exact ⟨h1_rew, h1_rew⟩
  constructor
  · rw [hRHS_uncond_eq]
    exact le_trans hLHS_le (localProb_peel_to_step_k D k hk H₁ H₂_uncond
      (fun S_k U_k w_pre Y_bg hUk hw hdet => (hstep_posB S_k U_k w_pre Y_bg hUk hw hdet).1))
  · rw [hRHS_cond_eq]
    exact le_trans hLHS_le (localProb_peel_to_step_k D k hk H₁ H₂_cond
      (fun S_k U_k w_pre Y_bg hUk hw hdet => (hstep_posB S_k U_k w_pre Y_bg hUk hw hdet).2))

/-! ## Section 5: Position C (`1 ≤ r ≤ dm`, Non-Hit Suffix) -/

/-- Three word-splitting sum identities on `Fin dm → Bool` at index `r - 1` (`1 ≤ r ≤ dm`),
weighting prefix `u.take (r-1)` by `G` and suffix `u.drop r` by `tailExpect`. -/
private lemma wordDist_split_sum_G {n : ℕ} [NeZero n] (dm r d : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ dm)
    (E : Fin n → List Bool → Prop) (G : List Bool → ℝ) :
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    let S_G : ℝ :=
      ∑ u_pre : Fin (r - 1) → Bool, wordProbAlpha alphaTilt (List.ofFn u_pre) * G (List.ofFn u_pre)
    open Classical in
    (∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        wordProbAlpha alphaTilt (List.ofFn u) *
          (G ((List.ofFn u).take (r - 1)) *
            (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r)))
      else 0)) = alphaTilt * μ_E * S_G ∧
    (∑ u : Fin dm → Bool,
      wordProbAlpha alphaTilt (List.ofFn u) * G ((List.ofFn u).take (r - 1))) = S_G ∧
    (∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        wordProbAlpha alphaTilt (List.ofFn u) * G ((List.ofFn u).take (r - 1))
      else 0)) = alphaTilt * S_G := by
  classical
  intro μ_E S_G
  have ht_lt : r - 1 < dm := by omega
  obtain ⟨e, hew, hewt⟩ := wordDist_split_at (N := dm) (t := r - 1) ht_lt
  have htake : ∀ u : Fin dm → Bool, (List.ofFn u).take (r - 1) = List.ofFn (e u).1 := by
    intro u; rw [hew u, List.take_left' (by simp)]
  have hbit : ∀ u : Fin dm → Bool, u ⟨r - 1, ht_lt⟩ = (e u).2.1 := by
    intro u
    have h1 := hew u
    have hlen : (List.ofFn (e u).1).length = r - 1 := List.length_ofFn
    have hlt1 : r - 1 < (List.ofFn u).length := by simp only [List.length_ofFn]; exact ht_lt
    have hget : (List.ofFn u)[r - 1]'hlt1 =
        (List.ofFn (e u).1 ++ ((e u).2.1 :: List.ofFn (e u).2.2))[r - 1]'(by rw [← h1]; exact hlt1) := by
      simp only [h1]
    rw [List.getElem_ofFn] at hget
    rw [List.getElem_append_right (by omega)] at hget
    simp only [hlen, Nat.sub_self, List.getElem_cons_zero] at hget
    exact hget
  have hdrop : ∀ u : Fin dm → Bool, (List.ofFn u).drop r = List.ofFn (e u).2.2 := by
    intro u
    rw [hew u, List.drop_append]
    have hlen : (List.ofFn (e u).1).length = r - 1 := List.length_ofFn
    have h1 : (List.ofFn (e u).1).drop r = [] := List.drop_of_length_le (by omega)
    rw [h1, List.nil_append, hlen]
    have hrsub : r - (r - 1) = 1 := by omega
    rw [hrsub]; rfl
  have hbern : (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight true = alphaTilt := by
    simp [FinProb.bernoulli]
  have hsuf_tail : ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).weight u_suf *
        (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y (List.ofFn u_suf)) = μ_E := by
    unfold FinProb.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    have htail := wordDist_expect_tailExpect E d (dm - (r - 1) - 1) y
    unfold FinProb.expect at htail
    trans (FinProb.uniform (Ω := Fin n)).weight y *
        ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).weight u_suf *
            tailExpect E d y (List.ofFn u_suf)
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u_suf _; ring
    · rw [htail]; rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Identity (1)
    simp_rw [wordProbAlpha_eq_wordDist_weight, hbit, htake, hdrop, hewt]
    rw [← Equiv.sum_comp e.symm]
    simp_rw [e.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, hbern]
    trans (∑ u_pre : Fin (r - 1) → Bool,
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).weight u_pre *
          G (List.ofFn u_pre)) *
        (alphaTilt * ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).weight u_suf *
            (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y (List.ofFn u_suf)))
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u_pre _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u_suf _
      ring
    · rw [hsuf_tail]
      have hSG : S_G = ∑ u_pre : Fin (r - 1) → Bool,
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).weight u_pre *
            G (List.ofFn u_pre) := by
        dsimp only [S_G]; simp_rw [wordProbAlpha_eq_wordDist_weight]
      rw [← hSG]; ring
  · -- Identity (2)
    simp_rw [wordProbAlpha_eq_wordDist_weight, htake, hewt]
    rw [← Equiv.sum_comp e.symm]
    simp_rw [e.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hSG : S_G = ∑ u_pre : Fin (r - 1) → Bool,
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).weight u_pre *
          G (List.ofFn u_pre) := by
      dsimp only [S_G]; simp_rw [wordProbAlpha_eq_wordDist_weight]
    rw [hSG]
    apply Finset.sum_congr rfl; intro u_pre _
    trans ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).weight u_pre *
        G (List.ofFn u_pre)) *
        ((∑ b : Bool, (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight b) *
         (∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
           (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).weight u_suf))
    · rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u_suf _; ring
    · rw [FinProb.sum_one, FinProb.sum_one, mul_one, mul_one]
  · -- Identity (3)
    simp_rw [wordProbAlpha_eq_wordDist_weight, hbit, htake, hewt]
    rw [← Equiv.sum_comp e.symm]
    simp_rw [e.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero, hbern]
    have hSG : S_G = ∑ u_pre : Fin (r - 1) → Bool,
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).weight u_pre *
          G (List.ofFn u_pre) := by
      dsimp only [S_G]; simp_rw [wordProbAlpha_eq_wordDist_weight]
    rw [hSG, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u_pre _
    trans (alphaTilt * ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).weight u_pre *
        G (List.ofFn u_pre))) *
        (∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).weight u_suf)
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u_suf _; ring
    · rw [FinProb.sum_one, mul_one]

/-- Pure algebraic Pos-C domination for any distribution `q` sandwiched by
`c_lo * p_α(u) ≤ q u ≤ c_hi * p_α(u)` with `c_hi ≤ Λ₂ * c_lo`. Covers both `wordDist` (`1, 1`)
and `qMiss` (`1 - M_ub, (1 - M_ub)⁻¹`), for both unconditional and conditional RHS. -/
private lemma posC_q_dom {n : ℕ} [NeZero n] (dm r d : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ dm)
    (E : Fin n → List Bool → Prop) (G : List Bool → ℝ) (hG_nn : ∀ w, 0 ≤ G w)
    (q : (Fin dm → Bool) → ℝ) (c_lo c_hi : ℝ)
    (_hc_lo_nn : 0 ≤ c_lo) (hc_rel : c_hi ≤ Lambda2 * c_lo)
    (hq : ∀ u : Fin dm → Bool,
      c_lo * wordProbAlpha alphaTilt (List.ofFn u) ≤ q u ∧
      q u ≤ c_hi * wordProbAlpha alphaTilt (List.ofFn u)) :
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    (∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        q u * (G ((List.ofFn u).take (r - 1)) *
          (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r)))
      else 0)) ≤
      Lambda2 * alphaTilt * μ_E *
        ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) ∧
    (∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        q u * (G ((List.ofFn u).take (r - 1)) *
          (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r)))
      else 0)) ≤
      Lambda2 * μ_E *
        ∑ u : Fin dm → Bool,
          (if u ⟨r - 1, by omega⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) := by
  classical
  intro μ_E
  obtain ⟨h1, h2, h3⟩ := wordDist_split_sum_G dm r d hr1 hr2 E G
  set S_G : ℝ :=
    ∑ u_pre : Fin (r - 1) → Bool, wordProbAlpha alphaTilt (List.ofFn u_pre) * G (List.ofFn u_pre)
  have hSG_nn : 0 ≤ S_G := Finset.sum_nonneg fun u_pre _ =>
    mul_nonneg (by rw [wordProbAlpha_eq_wordDist_weight]; exact FinProb.nonneg _ _) (hG_nn _)
  have hμ_nn : 0 ≤ μ_E := muE_nonneg d E
  have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
  have hL2_nn : 0 ≤ Lambda2 := Lambda2_nonneg
  have hLHS_le :
      (∑ u : Fin dm → Bool,
        (if u ⟨r - 1, by omega⟩ = true then
          q u * (G ((List.ofFn u).take (r - 1)) *
            (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r)))
        else 0)) ≤
      c_hi * (alphaTilt * μ_E * S_G) := by
    calc (∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              q u * (G ((List.ofFn u).take (r - 1)) *
                (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r)))
            else 0))
        ≤ ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              (c_hi * wordProbAlpha alphaTilt (List.ofFn u)) *
                (G ((List.ofFn u).take (r - 1)) *
                  (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r)))
            else 0) := by
          apply Finset.sum_le_sum; intro u _
          split_ifs
          · apply mul_le_mul_of_nonneg_right (hq u).2
            exact mul_nonneg (hG_nn _) (expect_nonneg _ _ fun y => tailExpect_nonneg E d y _)
          · exact le_rfl
      _ = c_hi * ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              wordProbAlpha alphaTilt (List.ofFn u) *
                (G ((List.ofFn u).take (r - 1)) *
                  (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r)))
            else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          split_ifs <;> ring
      _ = c_hi * (alphaTilt * μ_E * S_G) := by rw [h1]
  have hmid : c_hi * (alphaTilt * μ_E * S_G) ≤ (Lambda2 * c_lo) * (alphaTilt * μ_E * S_G) :=
    mul_le_mul_of_nonneg_right hc_rel (by positivity)
  have hR_uncond : c_lo * S_G ≤ ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) := by
    calc c_lo * S_G
        = c_lo * ∑ u : Fin dm → Bool,
            wordProbAlpha alphaTilt (List.ofFn u) * G ((List.ofFn u).take (r - 1)) := by rw [h2]
      _ = ∑ u : Fin dm → Bool,
            (c_lo * wordProbAlpha alphaTilt (List.ofFn u)) * G ((List.ofFn u).take (r - 1)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      _ ≤ ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) := by
          apply Finset.sum_le_sum; intro u _
          exact mul_le_mul_of_nonneg_right (hq u).1 (hG_nn _)
  have hR_cond : c_lo * (alphaTilt * S_G) ≤
      ∑ u : Fin dm → Bool,
        (if u ⟨r - 1, by omega⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) := by
    calc c_lo * (alphaTilt * S_G)
        = c_lo * ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              wordProbAlpha alphaTilt (List.ofFn u) * G ((List.ofFn u).take (r - 1))
            else 0) := by rw [h3]
      _ = ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then
              (c_lo * wordProbAlpha alphaTilt (List.ofFn u)) * G ((List.ofFn u).take (r - 1))
            else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
      _ ≤ ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) := by
          apply Finset.sum_le_sum; intro u _
          split_ifs
          · exact mul_le_mul_of_nonneg_right (hq u).1 (hG_nn _)
          · exact le_rfl
  constructor
  · calc _ ≤ (Lambda2 * c_lo) * (alphaTilt * μ_E * S_G) := le_trans hLHS_le hmid
      _ = (Lambda2 * alphaTilt * μ_E) * (c_lo * S_G) := by ring
      _ ≤ (Lambda2 * alphaTilt * μ_E) * ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) :=
          mul_le_mul_of_nonneg_left hR_uncond (by positivity)
  · calc _ ≤ (Lambda2 * c_lo) * (alphaTilt * μ_E * S_G) := le_trans hLHS_le hmid
      _ = (Lambda2 * μ_E) * (c_lo * (alphaTilt * S_G)) := by ring
      _ ≤ (Lambda2 * μ_E) * ∑ u : Fin dm → Bool,
            (if u ⟨r - 1, by omega⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) :=
          mul_le_mul_of_nonneg_left hR_cond (by positivity)

/-- Pos-C domination for fixed post-head state `(S1, U1, w_pre1, Y_bg1)` and word law `q`. -/
private lemma posC_fixed_S1_dom {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k r t τ : ℕ) (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (F_sub' : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hsub' : ∀ A w, F_sub' A w t ⊆ freshAt A D.χ₀ D.S₀ D.U_old w t)
    (hadapt' : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub' (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub' (patchDFA D.A₀ D.R_fresh Y₂) w₂ t)
    (E : Fin n → List Bool → Prop)
    (S1 U1 : Finset (Fin n)) (w_pre1 : List Bool) (Y_bg1 : D.R_fresh → Fin n)
    (hU1 : D.U_old ⊆ U1)
    (hw_pre1 : w_pre1.length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + 1)
    (hdet1 : detRun (patchDFA D.A₀ D.R_fresh Y_bg1) D.χ₀ D.S₀ D.U_old w_pre1 = (S1, U1))
    (q : (Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) → ℝ) (c_lo c_hi : ℝ)
    (hc_lo_nn : 0 ≤ c_lo) (hc_rel : c_hi ≤ Lambda2 * c_lo)
    (hq : ∀ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool,
      c_lo * wordProbAlpha alphaTilt (List.ofFn u) ≤ q u ∧
      q u ≤ c_hi * wordProbAlpha alphaTilt (List.ofFn u)) :
    let d := τ - (t + 1)
    let em := m.1 + 1
    let dm := dEpoch n δ₀ em
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    let P_Y1 := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))
    let P_suf := FinProb.pi (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
    open Classical in
    (∑ u : Fin dm → Bool, q u * P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
      let Y := overrideY U1 Y_bg1 Y_rem1
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
      let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
      if w_full[t]? = some true then
        (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0))) ≤
      Lambda2 * alphaTilt * μ_E *
        ∑ u : Fin dm → Bool, q u * P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          ((F_sub' A w_full t).card : ℝ))) ∧
    (∑ u : Fin dm → Bool, q u * P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
      let Y := overrideY U1 Y_bg1 Y_rem1
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
      let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
      if w_full[t]? = some true then
        (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0))) ≤
      Lambda2 * μ_E *
        ∑ u : Fin dm → Bool, q u * P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)) := by
  classical
  intro d em dm μ_E P_Y1 P_suf
  have hr2_dm : r ≤ dm := hr2
  have hr_lt_dm : r - 1 < dm := by omega
  let G : List Bool → ℝ := fun u_pre =>
    P_Y1.expect (fun Y_rem1 =>
      ((F_sub' (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 Y_rem1)) (w_pre1 ++ u_pre) t).card : ℝ))
  have hG_nn : ∀ w, 0 ≤ G w := fun w => expect_nonneg _ _ fun _ => Nat.cast_nonneg _
  have hget_t : ∀ (u : Fin dm → Bool) (w_tail : List Bool),
      (w_pre1 ++ (List.ofFn u ++ w_tail))[t]? = some (u ⟨r - 1, hr_lt_dm⟩) := by
    intro u w_tail
    have hge : w_pre1.length ≤ t := by omega
    rw [List.getElem?_append_right hge]
    have hsub : t - w_pre1.length = r - 1 := by omega
    rw [hsub]
    have hlt : r - 1 < (List.ofFn u).length := by simp only [List.length_ofFn]; exact hr_lt_dm
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, List.getElem_ofFn]
  have hF_const : ∀ (u : Fin dm → Bool) (Y_rem1 : {v : D.R_fresh // v.1 ∉ U1} → Fin n) (w_tail : List Bool),
      F_sub' (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 Y_rem1)) (w_pre1 ++ (List.ofFn u ++ w_tail)) t =
      F_sub' (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 Y_rem1)) (w_pre1 ++ (List.ofFn u).take (r - 1)) t := by
    intro u Y_rem1 w_tail
    apply hadapt'
    · have hlen_take : (w_pre1 ++ (List.ofFn u).take (r - 1)).length = t := by
        rw [List.length_append, List.length_take, List.length_ofFn, hw_pre1]; omega
      rw [List.take_of_length_le (le_of_eq hlen_take), List.take_append]
      rw [List.take_of_length_le (by omega : w_pre1.length ≤ t)]
      congr 1
      have hsub : t - w_pre1.length = r - 1 := by omega
      rw [hsub, List.take_append_of_le_length (by simp only [List.length_ofFn]; omega)]
    · intro _ _; rfl
  have hsub_u : ∀ (u : Fin dm → Bool) (S_t U_t : Finset (Fin n)) (Y_bg_t : D.R_fresh → Fin n),
      D.U_old ⊆ U_t →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg_t) D.χ₀ D.S₀ D.U_old (w_pre1 ++ (List.ofFn u).take (r - 1)) = (S_t, U_t) →
      F_sub' (patchDFA D.A₀ D.R_fresh Y_bg_t) (w_pre1 ++ (List.ofFn u).take (r - 1)) t ⊆
        freshRedSet D.χ₀ S_t U_t := by
    intro u S_t U_t Y_bg_t _ hdet_t
    have h1 := hsub' (patchDFA D.A₀ D.R_fresh Y_bg_t) (w_pre1 ++ (List.ofFn u).take (r - 1))
    unfold freshAt detStateAt detRevAt at h1
    have hlen_t : (w_pre1 ++ (List.ofFn u).take (r - 1)).length = t := by
      rw [List.length_append, List.length_take, List.length_ofFn, hw_pre1]; omega
    rw [List.take_of_length_le (le_of_eq hlen_t), hdet_t] at h1
    exact h1
  have hLHS_eq :
      (∑ u : Fin dm → Bool, q u * P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
        let Y := overrideY U1 Y_bg1 Y_rem1
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        if w_full[t]? = some true then
          (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
        else 0))) =
      ∑ u : Fin dm → Bool,
        (if u ⟨r - 1, hr_lt_dm⟩ = true then
          q u * (G ((List.ofFn u).take (r - 1)) *
            (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r)))
        else 0) := by
    apply Finset.sum_congr rfl; intro u _
    simp_rw [hget_t u]
    by_cases hub : u ⟨r - 1, hr_lt_dm⟩ = true
    · simp only [hub, ↓reduceIte]
      congr 1
      exact posC_fixed_u_eval hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
        F_sub' hadapt' E S1 U1 w_pre1 Y_bg1 hU1 hw_pre1 hdet1 u hub (hsub_u u)
    · simp [hub, FinProb.expect_const]
  have hR_uncond_eq :
      (∑ u : Fin dm → Bool, q u * P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
        let Y := overrideY U1 Y_bg1 Y_rem1
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        ((F_sub' A w_full t).card : ℝ)))) =
      ∑ u : Fin dm → Bool, q u * G ((List.ofFn u).take (r - 1)) := by
    apply Finset.sum_congr rfl; intro u _
    congr 1
    dsimp only [G]
    congr 1; funext Y_rem1
    simp_rw [hF_const u Y_rem1]
    exact FinProb.expect_const _ _
  have hR_cond_eq :
      (∑ u : Fin dm → Bool, q u * P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
        let Y := overrideY U1 Y_bg1 Y_rem1
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0))) =
      ∑ u : Fin dm → Bool,
        (if u ⟨r - 1, hr_lt_dm⟩ = true then q u * G ((List.ofFn u).take (r - 1)) else 0) := by
    apply Finset.sum_congr rfl; intro u _
    simp_rw [hget_t u]
    by_cases hub : u ⟨r - 1, hr_lt_dm⟩ = true
    · simp only [hub, ↓reduceIte]
      congr 1; dsimp only [G]; congr 1; funext Y_rem1
      simp_rw [hF_const u Y_rem1]
      exact FinProb.expect_const _ _
    · simp [hub, FinProb.expect_const]
  rw [hLHS_eq, hR_uncond_eq, hR_cond_eq]
  exact posC_q_dom dm r d hr1 hr2_dm E G hG_nn q c_lo c_hi hc_lo_nn hc_rel hq

/-- Step-`k` Pos-C domination at fixed `(S_k, U_k, w_pre, Y_bg)`, parameterized by `isCond : Bool`
(`false` = unconditional `α`-weighted RHS, `true` = conditional-on-`w[t]=true` RHS). -/
private lemma step_k_posC_bound {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k r t τ : ℕ) (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (F_sub' : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hsub' : ∀ A w, F_sub' A w t ⊆ freshAt A D.χ₀ D.S₀ D.U_old w t)
    (hadapt' : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub' (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub' (patchDFA D.A₀ D.R_fresh Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) (isCond : Bool)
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
      if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
        (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0))) ≤
    P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
      let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if isCond then
        Lambda2 * μ_E * (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
      else
        Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)))) := by
  classical
  intro d em μ_E P_Y P_sa P_suf
  let dm := dEpoch n δ₀ em
  let rm := rEpoch n δ₀ em
  let P_bit := FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one
  let P_us := (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).prod
    (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm)))
  have hreidx_bit : ∀ (H : ({v : D.R_fresh // v.1 ∉ U_k} → Fin n) → StepAux n δ₀ em → ℝ),
      P_Y.expect (fun Y_rem => P_sa.expect (fun sa_k => H Y_rem sa_k)) =
      P_bit.expect (fun c => P_Y.expect (fun Y_rem => P_us.expect (fun us => H Y_rem (c, us)))) := by
    intro H
    dsimp only [P_sa, stepAuxProb, P_bit, P_us]
    unfold FinProb.expect
    simp_rw [Fintype.sum_prod_type, FinProb.prod, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro Y_rem _
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro s _
    ring
  rw [hreidx_bit, hreidx_bit]
  apply FinProb.expect_mono; intro c
  have hswap_Y_us : ∀ {β : Type} [Fintype β] (P1 : FinProb β)
      (H : β → (Fin dm → Bool) × Fin (missSamplerDenom n dm rm) → ℝ),
      P1.expect (fun y => P_us.expect (fun us => H y us)) =
      P_us.expect (fun us => P1.expect (fun y => H y us)) := by
    intro β _ P1 H
    unfold FinProb.expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro us _; apply Finset.sum_congr rfl; intro y _; ring
  have hus_word : ∀ (f : (Fin dm → Bool) → ℝ),
      P_us.expect (fun us => f us.1) = ∑ u : Fin dm → Bool, wordProbAlpha alphaTilt (List.ofFn u) * f u := by
    intro f
    dsimp only [P_us]; unfold FinProb.expect
    rw [Fintype.sum_prod_type]; simp_rw [FinProb.prod]
    apply Finset.sum_congr rfl; intro u _
    rw [wordProbAlpha_eq_wordDist_weight]
    trans ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).weight u * f u) *
        ∑ s : Fin (missSamplerDenom n dm rm),
          (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).weight s
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    · rw [FinProb.sum_one, mul_one]
  have hus_miss : ∀ (f : (Fin dm → Bool) → ℝ),
      P_us.expect (fun us => f (sampleMiss (blueObs D.A₀ D.χ₀) rm us.2)) =
        ∑ u : Fin dm → Bool, qMiss D.A₀ D.χ₀ rm u * f u := by
    intro f
    dsimp only [P_us]; unfold FinProb.expect
    rw [Fintype.sum_prod_type]; simp_rw [FinProb.prod]
    trans (∑ u_w : Fin dm → Bool,
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one dm).weight u_w *
          ∑ s : Fin (missSamplerDenom n dm rm),
            (FinProb.uniform (Ω := Fin (missSamplerDenom n dm rm))).weight s *
              f (sampleMiss (blueObs D.A₀ D.χ₀) rm s))
    · apply Finset.sum_congr rfl; intro u_w _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    · rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
      exact sampleMiss_expect_eq hadm D f
  cases c
  · -- Subcase `c = false`: `localOneStep` always takes `else` branch (`W = ∅`, `u = us.1`)
    let S1 : Finset (Fin n) := S_k.image (D.A₀ false)
    let w_pre1 : List Bool := w_pre ++ [false]
    have hw_pre1 : w_pre1.length = L_macro n + k * (1 + dm) + 1 := by simp [w_pre1, hw_pre, dm, em]
    have hdet1 : detRun (patchDFA D.A₀ D.R_fresh Y_bg) D.χ₀ D.S₀ D.U_old w_pre1 = (S1, U_k) := by
      rw [detRun_append, hdet_k]; rfl
    have hrk_false : ∀ (Y_rem : {v : D.R_fresh // v.1 ∉ U_k} → Fin n)
        (us : (Fin dm → Bool) × Fin (missSamplerDenom n dm rm)),
        let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
        let r_k := localOneStep D A (false, us) S_k U_k
        r_k.2.2.1 = us.1 ∧ r_k.2.2.2 = ∅ ∧
        r_k.1 = (detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).1 ∧
        r_k.2.1 = (detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).2 := by
      intro Y_rem us
      set A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
      have hng : ¬ (goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧ sEpoch n δ₀ em < (S_k.card : ℝ) ∧
          rm ≤ (freshRedSet D.χ₀ S_k U_k).card ∧ (false : Bool) = true) := by simp
      have h1 : (localOneStep D A (false, us) S_k U_k).2.2.1 = us.1 := by
        unfold localOneStep; dsimp only; rw [dite_eq_right hng]
      have h2 : (localOneStep D A (false, us) S_k U_k).2.2.2 = ∅ := by
        unfold localOneStep; dsimp only; rw [dite_eq_right hng]
      have hdet_ov : detRun A D.χ₀ D.S₀ D.U_old w_pre = (S_k, U_k) := by
        rw [← hdet_k]
        exact detRun_congr_on_U_end
          (A₁ := A) (A₂ := patchDFA D.A₀ D.R_fresh Y_bg)
          (funext fun _ => rfl)
          (fun v hv => by have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
                          simp [A, patchDFA, hnotR])
          D.S₀ D.U_old w_pre
          (fun v hv => by
            rw [hdet_k] at hv; simp only [A, patchDFA, Bool.true_eq_false, ↓reduceIte]
            split_ifs with hvR <;> simp [overrideY, hv])
      have h3 := (localOneStep_winners_spec D A (false, us) S_k U_k hUk).1
      rw [h1] at h3
      have hpair : ((localOneStep D A (false, us) S_k U_k).1, (localOneStep D A (false, us) S_k U_k).2.1) =
          detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1) := by
        rw [h3, detRun_append, detRun_append, hdet_ov]; rfl
      exact ⟨h1, h2, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    have hL_rew : ∀ Y_rem us,
        P_suf.expect (fun st_suf =>
          let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
          let r_k := localOneStep D A (false, us) S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          let w_full := w_pre ++ ((false :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
          if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0) =
        P_suf.expect (fun st_suf =>
          let Y := overrideY U_k Y_bg Y_rem
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)
          let w_full := w_pre1 ++ (List.ofFn us.1 ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0) := by
      intro Y_rem us
      obtain ⟨hu, hW, hr1', hr2'⟩ := hrk_false Y_rem us
      apply congrArg P_suf.expect; funext st_suf
      dsimp only
      rw [hu, hW, hr1', hr2']
      have hw : w_pre ++ ((false :: List.ofFn us.1) ++
          (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) (B_macro n - k - 1) st_suf
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).1
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).2).2.2.1) =
          w_pre1 ++ (List.ofFn us.1 ++
          (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) (B_macro n - k - 1) st_suf
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).1
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).2).2.2.1) := by
        simp [w_pre1, List.append_assoc]
      rw [hw]; simp
    have hR_rew : ∀ Y_rem us,
        P_suf.expect (fun st_suf =>
          let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)
          let r_k := localOneStep D A (false, us) S_k U_k
          let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
          let w_full := w_pre ++ ((false :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
          if isCond then
            Lambda2 * μ_E * (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else
            Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)) =
        (if isCond then Lambda2 * μ_E else Lambda2 * alphaTilt * μ_E) *
        P_suf.expect (fun st_suf =>
          let Y := overrideY U_k Y_bg Y_rem
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)
          let w_full := w_pre1 ++ (List.ofFn us.1 ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else ((F_sub' A w_full t).card : ℝ)) := by
      intro Y_rem us
      obtain ⟨hu, _, hr1', hr2'⟩ := hrk_false Y_rem us
      rw [← P_suf.expect_const_mul]
      apply congrArg P_suf.expect; funext st_suf
      dsimp only; rw [hu, hr1', hr2']
      have hw : w_pre ++ ((false :: List.ofFn us.1) ++
          (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) (B_macro n - k - 1) st_suf
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).1
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).2).2.2.1) =
          w_pre1 ++ (List.ofFn us.1 ++
          (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) (B_macro n - k - 1) st_suf
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).1
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg Y_rem)) D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn us.1)).2).2.2.1) := by
        simp [w_pre1, List.append_assoc]
      rw [hw]; cases isCond <;> rfl
    simp_rw [hL_rew, hR_rew]
    rw [hswap_Y_us P_Y, hswap_Y_us P_Y]
    simp_rw [P_Y.expect_const_mul]
    rw [P_us.expect_const_mul]
    let fL0 : (Fin dm → Bool) → ℝ := fun u =>
      P_Y.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
        let Y := overrideY U_k Y_bg Y_rem1
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        if w_full[t]? = some true then
          (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
        else 0))
    let fR0 : (Fin dm → Bool) → ℝ := fun u =>
      P_Y.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
        let Y := overrideY U_k Y_bg Y_rem1
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
        let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
        if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
        else ((F_sub' A w_full t).card : ℝ)))
    change P_us.expect (fun us => fL0 us.1) ≤
      (if isCond then Lambda2 * μ_E else Lambda2 * alphaTilt * μ_E) * P_us.expect (fun us => fR0 us.1)
    rw [hus_word fL0, hus_word fR0]
    have hdom := posC_fixed_S1_dom hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
      F_sub' hsub' hadapt' E S1 U_k w_pre1 Y_bg hUk hw_pre1 hdet1
      (fun u => wordProbAlpha alphaTilt (List.ofFn u)) 1 1 zero_le_one
      (by linarith only [one_le_Lambda2]) (fun u => ⟨by simp, by simp⟩)
    cases isCond
    · simpa [fL0, fR0] using hdom.1
    · simpa [fL0, fR0] using hdom.2
  · -- Subcase `c = true`: split `Y_rem` into `yd` on `U1 \ U_k` and `yr` on `∉ U1`, prove pointwise in `yd`
    set U1 : Finset (Fin n) := U_k ∪ S_k.filter (fun x => D.χ₀ x = false)
    have hUk_sub : U_k ⊆ U1 := Finset.subset_union_left
    have hU1_old : D.U_old ⊆ U1 := Finset.Subset.trans hUk hUk_sub
    obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
      pi_uniform_split_pred (α := {v : D.R_fresh // v.1 ∉ U_k}) (n := n) (fun v => v.1.1 ∈ U1)
    let α_d := {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∈ U1}
    let P_d := FinProb.pi (fun _ : α_d => FinProb.uniform (Ω := Fin n))
    let P_r := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} =>
      FinProb.uniform (Ω := Fin n))
    let eRest : {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} ≃ {v : D.R_fresh // v.1 ∉ U1} :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, fun h => x.2 (hUk_sub h)⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eFun : ({v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} → Fin n) ≃
        ({v : D.R_fresh // v.1 ∉ U1} → Fin n) :=
      Equiv.arrowCongr eRest (Equiv.refl (Fin n))
    have hreidx_Y : ∀ G : ({v : D.R_fresh // v.1 ∉ U_k} → Fin n) → ℝ,
        P_Y.expect G = P_d.expect (fun yd => P_r.expect (fun yr => G (eU.symm (yd, yr)))) := by
      intro G; unfold FinProb.expect; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eU.injective h)
        (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
      intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
    rw [hreidx_Y, hreidx_Y]
    apply FinProb.expect_mono; intro yd
    let Y_bg1 : D.R_fresh → Fin n := fun v =>
      if hv : v.1 ∉ U_k then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
    let S1 : Finset (Fin n) := S_k.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)
    let w_pre1 : List Bool := w_pre ++ [true]
    have hw_pre1 : w_pre1.length = L_macro n + k * (1 + dm) + 1 := by simp [w_pre1, hw_pre, dm, em]
    have hdet1 : detRun (patchDFA D.A₀ D.R_fresh Y_bg1) D.χ₀ D.S₀ D.U_old w_pre1 = (S1, U1) := by
      rw [detRun_append]
      have hpre : detRun (patchDFA D.A₀ D.R_fresh Y_bg1) D.χ₀ D.S₀ D.U_old w_pre = (S_k, U_k) := by
        rw [← hdet_k]
        exact detRun_congr_on_U_end
          (A₁ := patchDFA D.A₀ D.R_fresh Y_bg1) (A₂ := patchDFA D.A₀ D.R_fresh Y_bg)
          (funext fun _ => rfl)
          (fun v hv => by have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
                          simp [patchDFA, hnotR])
          D.S₀ D.U_old w_pre
          (fun v hv => by
            rw [hdet_k] at hv; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
            split_ifs with hvR <;> simp [Y_bg1, hv])
      rw [hpre]; rfl
    have hY_eq : ∀ yr, overrideY U_k Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
      intro yr; funext v
      by_cases hv : v.1 ∉ U_k
      · by_cases hv' : v.1 ∈ U1
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
          exact heU1 yd yr ⟨v, hv⟩ hv'
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
            Equiv.coe_fn_mk, eRest]
          exact heU2 yd yr ⟨v, hv⟩ hv'
      · have hv' : v.1 ∈ U1 := hUk_sub (not_not.mp hv)
        simp [overrideY, hv, hv', Y_bg1]
    have hS1_eq : ∀ yr, S_k.image (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))) true) = S1 := by
      intro yr; apply Finset.image_congr; intro x hx
      rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
      split_ifs with hxR
      · have hxU1 : x ∈ U1 :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
        simp [overrideY, hxU1]
      · rfl
    have hrk_eq : ∀ yr us,
        let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
        let r_k := localOneStep D A (true, us) S_k U_k
        r_k.2.2.1 = stepKWord D S_k U_k hUk yd us ∧ r_k.2.2.2 = stepKWinners D S_k U_k hUk yd ∧
        r_k.1 = (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
          (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1 ∧
        r_k.2.1 = (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
          (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2 := by
      intro yr us
      have huW := localOneStep_true_eq_stepK D S_k U_k hUk yd
        (overrideY U_k Y_bg (eU.symm (yd, yr)))
        (fun x hx1 hx2 => by simp only [overrideY, hx1]; exact heU1 yd yr ⟨x, hx1⟩ hx2)
        us
      have hdet := (localOneStep_winners_spec D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr))))
        (true, us) S_k U_k hUk).1
      rw [huW.1] at hdet
      simp only [detRun, ↓reduceIte] at hdet
      rw [hS1_eq yr] at hdet
      conv_rhs at hdet => rw [hY_eq yr]
      have hdet1_ov : detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old w_pre1 =
          (S1, U1) := by
        rw [← hdet1]
        exact detRun_congr_on_U_end
          (A₁ := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr)))
          (A₂ := patchDFA D.A₀ D.R_fresh Y_bg1)
          (funext fun _ => rfl)
          (fun v hv => by have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
                          simp [patchDFA, hnotR])
          D.S₀ D.U_old w_pre1
          (fun v hv => by
            rw [hdet1] at hv; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
            split_ifs with hvR <;> simp [overrideY, hv])
      have hpair : ((localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).1,
          (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))) (true, us) S_k U_k).2.1) =
          detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
            (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us)) := by
        rw [detRun_append, hdet1_ov]; exact hdet
      exact ⟨huW.1, huW.2, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U_k} // v.1.1 ∉ U1} =
        Fintype.card {v : D.R_fresh // v.1 ∉ U1} := Fintype.card_congr eRest
    have hPr_eq : ∀ G : ({v : D.R_fresh // v.1 ∉ U1} → Fin n) → ℝ,
        P_r.expect (fun yr => G (eFun yr)) =
        (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))).expect G := by
      intro G; unfold FinProb.expect
      refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eFun.injective h)
        (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
      intro yr _; congr 1
      simp only [P_r, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hcard_eq]
    by_cases hhit_W : (stepKWinners D S_k U_k hUk yd).Nonempty
    · -- Hit `yd`: LHS is identically 0, RHS is nonnegative
      have hL0 : ∀ yr us st_suf,
          (let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
           let r_k := localOneStep D A (true, us) S_k U_k
           let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
           let w_full := w_pre ++ ((true :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
           if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
             (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
           else 0) = 0 := by
        intro yr us st_suf
        dsimp only
        rw [(hrk_eq yr us).2.1]
        simp [hhit_W]
      simp_rw [hL0, FinProb.expect_const]
      have hμ_nn : 0 ≤ μ_E := muE_nonneg d E
      have hL2_nn : 0 ≤ Lambda2 := Lambda2_nonneg
      have hα_nn : 0 ≤ alphaTilt := alphaTilt_nonneg
      exact expect_nonneg _ _ fun _ => expect_nonneg _ _ fun _ => expect_nonneg _ _ fun _ => by
        cases isCond <;> split_ifs <;> positivity
    · -- Non-Hit `yd`: `stepKWinners = ∅`, and `stepKWord` is either `us.1` (`wordDist`) or `sampleMiss` (`qMiss`)
      have hL_rew : ∀ yr us,
          P_suf.expect (fun st_suf =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
            let r_k := localOneStep D A (true, us) S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            let w_full := w_pre ++ ((true :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
            if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
              (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
            else 0) =
          P_suf.expect (fun st_suf =>
            let Y := overrideY U1 Y_bg1 (eFun yr)
            let A := patchDFA D.A₀ D.R_fresh Y
            let u := stepKWord D S_k U_k hUk yd us
            let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
            let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
            if w_full[t]? = some true then
              (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
            else 0) := by
        intro yr us
        obtain ⟨hu, hW, hr1', hr2'⟩ := hrk_eq yr us
        apply congrArg P_suf.expect; funext st_suf
        dsimp only; rw [hu, hW, hr1', hr2', hY_eq yr]
        have hw : w_pre ++ ((true :: List.ofFn (stepKWord D S_k U_k hUk yd us)) ++
            (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1) =
            w_pre1 ++ (List.ofFn (stepKWord D S_k U_k hUk yd us) ++
            (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1) := by
          simp [w_pre1, List.append_assoc]
        rw [hw]; simp [hhit_W]
      have hR_rew : ∀ yr us,
          P_suf.expect (fun st_suf =>
            let A := patchDFA D.A₀ D.R_fresh (overrideY U_k Y_bg (eU.symm (yd, yr)))
            let r_k := localOneStep D A (true, us) S_k U_k
            let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
            let w_full := w_pre ++ ((true :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
            if isCond then
              Lambda2 * μ_E * (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
            else
              Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)) =
          (if isCond then Lambda2 * μ_E else Lambda2 * alphaTilt * μ_E) *
          P_suf.expect (fun st_suf =>
            let Y := overrideY U1 Y_bg1 (eFun yr)
            let A := patchDFA D.A₀ D.R_fresh Y
            let u := stepKWord D S_k U_k hUk yd us
            let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
            let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
            if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
            else ((F_sub' A w_full t).card : ℝ)) := by
        intro yr us
        obtain ⟨hu, _, hr1', hr2'⟩ := hrk_eq yr us
        rw [← P_suf.expect_const_mul]
        apply congrArg P_suf.expect; funext st_suf
        dsimp only; rw [hu, hr1', hr2', hY_eq yr]
        have hw : w_pre ++ ((true :: List.ofFn (stepKWord D S_k U_k hUk yd us)) ++
            (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1) =
            w_pre1 ++ (List.ofFn (stepKWord D S_k U_k hUk yd us) ++
            (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) (B_macro n - k - 1) st_suf
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).1
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀ D.S₀ D.U_old
                (w_pre1 ++ List.ofFn (stepKWord D S_k U_k hUk yd us))).2).2.2.1) := by
          simp [w_pre1, List.append_assoc]
        rw [hw]; cases isCond <;> rfl
      simp_rw [hL_rew, hR_rew]
      rw [hswap_Y_us P_r, hswap_Y_us P_r]
      simp_rw [P_r.expect_const_mul]
      let P_Y1 := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))
      let fL : (Fin dm → Bool) → ℝ := fun u =>
        P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0))
      let fR : (Fin dm → Bool) → ℝ := fun u =>
        P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else ((F_sub' A w_full t).card : ℝ)))
      have hPrL : ∀ us, P_r.expect (fun yr => P_suf.expect (fun st_suf =>
          let Y := overrideY U1 Y_bg1 (eFun yr)
          let A := patchDFA D.A₀ D.R_fresh Y
          let u := stepKWord D S_k U_k hUk yd us
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0)) = fL (stepKWord D S_k U_k hUk yd us) := fun us =>
        hPr_eq (fun Y_rem1 => P_suf.expect (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.A₀ D.R_fresh Y
          let u := stepKWord D S_k U_k hUk yd us
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if w_full[t]? = some true then
            (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
          else 0))
      have hPrR : ∀ us, P_r.expect (fun yr => P_suf.expect (fun st_suf =>
          let Y := overrideY U1 Y_bg1 (eFun yr)
          let A := patchDFA D.A₀ D.R_fresh Y
          let u := stepKWord D S_k U_k hUk yd us
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else ((F_sub' A w_full t).card : ℝ))) = fR (stepKWord D S_k U_k hUk yd us) := fun us =>
        hPr_eq (fun Y_rem1 => P_suf.expect (fun st_suf =>
          let Y := overrideY U1 Y_bg1 Y_rem1
          let A := patchDFA D.A₀ D.R_fresh Y
          let u := stepKWord D S_k U_k hUk yd us
          let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u)
          let w_full := w_pre1 ++ (List.ofFn u ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
          if isCond then (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
          else ((F_sub' A w_full t).card : ℝ)))
      simp_rw [hPrL, hPrR]
      rw [P_us.expect_const_mul]
      by_cases hgood : sEpoch n δ₀ em < (S_k.card : ℝ) ∧ rm ≤ (freshRedSet D.χ₀ S_k U_k).card
      · have hword_miss : ∀ us, stepKWord D S_k U_k hUk yd us = sampleMiss (blueObs D.A₀ D.χ₀) rm us.2 := by
          intro us
          unfold stepKWord
          dsimp only
          rw [dite_eq_left hgood]
          let F := freshRedSet D.χ₀ S_k U_k
          let F' := firstKFinset F rm hgood.2
          have hF'_p : ∀ i : Fin rm, F' i ∈ D.R_fresh ∧ F' i ∉ U_k ∧ F' i ∈ U1 := fun i => by
            have hf := Finset.mem_filter.mp (firstKFinset_mem F rm hgood.2 i)
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUk hu)⟩,
              hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
          let Y' : Fin rm → Fin n := fun i => yd ⟨⟨⟨F' i, (hF'_p i).1⟩, (hF'_p i).2.1⟩, (hF'_p i).2.2⟩
          have hnhit : ¬ (mergePairCount D.A₀ D.χ₀ dm Y' = 1 ∧
              ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧ hitCell D.A₀ D.χ₀ u (Y' i) (Y' j)) := by
            intro hhit
            apply hhit_W
            unfold stepKWinners; dsimp only
            rw [dite_eq_left hgood, dite_eq_left hhit]
            exact Finset.insert_nonempty _ _
          rw [dite_eq_right hnhit]
        simp_rw [hword_miss]
        rw [hus_miss, hus_miss]
        have hdom := posC_fixed_S1_dom hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
          F_sub' hsub' hadapt' E S1 U1 w_pre1 Y_bg1 hU1_old hw_pre1 hdet1
          (fun u => qMiss D.A₀ D.χ₀ rm u) (1 - M_ub) (1 / (1 - M_ub))
          (by linarith only [M_ub_lt_one]) (le_of_eq Lambda2_mul_one_sub_Mub.symm)
          (fun u => qMiss_bounds hadm D u)
        cases isCond
        · simpa [fL, fR] using hdom.1
        · simpa [fL, fR] using hdom.2
      · have hword_us : ∀ us, stepKWord D S_k U_k hUk yd us = us.1 := by
          intro us; unfold stepKWord; dsimp only; rw [dite_eq_right hgood]
        simp_rw [hword_us]
        rw [hus_word, hus_word]
        have hdom := posC_fixed_S1_dom hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
          F_sub' hsub' hadapt' E S1 U1 w_pre1 Y_bg1 hU1_old hw_pre1 hdet1
          (fun u => wordProbAlpha alphaTilt (List.ofFn u)) 1 1 zero_le_one
          (by linarith only [one_le_Lambda2]) (fun u => ⟨by simp, by simp⟩)
        cases isCond
        · simpa [fL, fR] using hdom.1
        · simpa [fL, fR] using hdom.2

/-- Full Position-C (`1 ≤ r ≤ dm`) Non-Hit domination (both `_uncond` and `_cond`). -/
private lemma posC_nonHit_dom {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ k r : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (F_sub : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub (patchDFA D.A₀ D.R_fresh Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    let LHS : ℝ :=
      (localProb D).expect (fun z =>
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          (((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).filter (fun v =>
            E (patchDFA D.A₀ D.R_fresh z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0)
    LHS ≤ Lambda2 * alphaTilt *
      (localProb D).expect (fun z =>
        ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E ∧
    LHS ≤ Lambda2 *
      (localProb D).expect (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E := by
  classical
  intro d μ_E LHS
  let em := m.1 + 1
  let F_sub' : BinaryDFA n → List Bool → ℕ → Finset (Fin n) :=
    fun A w t' => F_sub A w t' ∩ freshAt A D.χ₀ D.S₀ D.U_old w t'
  have hF'_eq : ∀ Y mb,
      F_sub' (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t =
      F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t := fun Y mb =>
    Finset.inter_eq_left.mpr (hsub Y mb)
  have hsub' : ∀ A w, F_sub' A w t ⊆ freshAt A D.χ₀ D.S₀ D.U_old w t := fun _ _ =>
    Finset.inter_subset_right
  have hadapt' := inter_freshAt_adapted D t F_sub hadapt
  let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose
  let H₁ : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if ¬ r_k.2.2.2.Nonempty ∧ w_full[t]? = some true then
        (((F_sub' A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ)
      else 0
  let H₂ : Bool → Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ :=
    fun isCond S_k U_k w_pre Y sa_k st_suf =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_k := localOneStep D A sa_k S_k U_k
      let r_suf := stepsRun D A (B_macro n - k - 1) st_suf r_k.1 r_k.2.1
      let w_full := w_pre ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1)
      if isCond then
        Lambda2 * μ_E * (if w_full[t]? = some true then ((F_sub' A w_full t).card : ℝ) else 0)
      else
        Lambda2 * alphaTilt * μ_E * ((F_sub' A w_full t).card : ℝ)
  have hLHS_eq : LHS = (localProb D).expect (fun z =>
      let A := patchDFA D.A₀ D.R_fresh z.1
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      H₁ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    dsimp only [LHS]
    apply congrArg (localProb D).expect; funext z
    obtain ⟨hw, _, _, hhit_iff⟩ := localWord_split_at_k D k hk z.1 z.2
    have hhit_t := hhit_iff r hr1 hr2
    rw [← ht_eq] at hhit_t
    dsimp only [H₁, eSt]
    rw [← hF'_eq z.1 z.2, hw]
    simp only [hhit_t]
  have hRHS_uncond_eq :
      Lambda2 * alphaTilt *
        (localProb D).expect (fun z =>
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E =
      (localProb D).expect (fun z =>
        let A := patchDFA D.A₀ D.R_fresh z.1
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H₂ false r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    have hmul : Lambda2 * alphaTilt *
        (localProb D).expect (fun z =>
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E =
        (Lambda2 * alphaTilt * μ_E) *
        (localProb D).expect (fun z =>
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) := by ring
    rw [hmul, ← (localProb D).expect_const_mul]
    apply congrArg (localProb D).expect; funext z
    obtain ⟨hw, _, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    dsimp only [H₂, eSt]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hF'_eq z.1 z.2, hw]
  have hRHS_cond_eq :
      Lambda2 *
        (localProb D).expect (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E =
      (localProb D).expect (fun z =>
        let A := patchDFA D.A₀ D.R_fresh z.1
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H₂ true r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
    have hmul : Lambda2 *
        (localProb D).expect (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E =
        (Lambda2 * μ_E) *
        (localProb D).expect (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) := by ring
    rw [hmul, ← (localProb D).expect_const_mul]
    apply congrArg (localProb D).expect; funext z
    obtain ⟨hw, _, _, _⟩ := localWord_split_at_k D k hk z.1 z.2
    dsimp only [H₂, eSt]; simp only [↓reduceIte]
    rw [← hF'_eq z.1 z.2, hw]
  constructor
  · rw [hLHS_eq, hRHS_uncond_eq]
    exact localProb_peel_to_step_k D k hk H₁ (H₂ false)
      (fun S_k U_k w_pre Y_bg hUk hw hdet =>
        step_k_posC_bound hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
          F_sub' hsub' hadapt' E false S_k U_k w_pre Y_bg hUk hw hdet)
  · rw [hLHS_eq, hRHS_cond_eq]
    exact localProb_peel_to_step_k D k hk H₁ (H₂ true)
      (fun S_k U_k w_pre Y_bg hUk hw hdet =>
        step_k_posC_bound hadm D k r t τ hk hr1 hr2 ht_eq ht_lt hτ_le
          F_sub' hsub' hadapt' E true S_k U_k w_pre Y_bg hUk hw hdet)

/-! ## Section 6: Top-Level Assembly (`_uncond` and `_cond`) -/

/-- Unified proof of both `_uncond` and `_cond` Non-Hit birth sub-probability domination across
Positions A, B, and C. -/
private lemma birth_subprob_domination_nonHit_both {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (F_sub : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub (patchDFA D.A₀ D.R_fresh Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    let LHS : ℝ :=
      (localProb D).expect (fun z =>
        if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
          let excl :=
            if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
              localWinners D z.1 z.2
            else ∅
          ((((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t) \ excl).filter (fun v =>
            E (patchDFA D.A₀ D.R_fresh z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0)
    LHS ≤ Lambda2 * alphaTilt *
      (localProb D).expect (fun z =>
        ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E ∧
    LHS ≤ Lambda2 *
      (localProb D).expect (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E := by
  classical
  intro d μ_E LHS
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  have hμ_nn : 0 ≤ μ_E := muE_nonneg d E
  by_cases hpad : t < L_macro n
  · -- Position A (`t < L_macro n`)
    have hLHS_pad : LHS = (localProb D).expect (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          (((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).filter (fun v =>
            E (patchDFA D.A₀ D.R_fresh z.1 true v)
              (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
        else 0) := by
      dsimp only [LHS]
      apply congrArg (localProb D).expect; funext z
      have hnh : ¬ isHitStepAt D z.1 z.2 t := by simp [isHitStepAt, hpad]
      have hnotge : ¬ (L_macro n ≤ t) := not_le_of_gt hpad
      simp [hnh, hnotge]
    have hpad_eq := birth_subprob_domination_pad hadm D t τ hpad ht_lt hτ_le F_sub hsub hadapt E
    have hcond_nn : 0 ≤ (localProb D).expect (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E :=
      mul_nonneg (expect_nonneg _ _ fun z => by split_ifs; exact Nat.cast_nonneg _; exact le_rfl) hμ_nn
    have hcond : LHS ≤ Lambda2 *
        (localProb D).expect (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E := by
      rw [hLHS_pad, hpad_eq]
      have h1 : (localProb D).expect (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E ≤
          Lambda2 * ((localProb D).expect (fun z =>
            if (localWord D z.1 z.2)[t]? = some true then
              ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
            else 0) * μ_E) := by nlinarith only [one_le_Lambda2, hcond_nn]
      linarith only [h1]
    have huncond : LHS ≤ Lambda2 * alphaTilt *
        (localProb D).expect (fun z =>
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E := by
      have hind := pad_bit_indep_expect D t hpad F_sub hadapt
      rw [hind] at hcond
      linarith only [hcond]
    exact ⟨huncond, hcond⟩
  · -- Positions B & C (`L_macro n ≤ t`)
    have ht_ge : L_macro n ≤ t := Nat.le_of_not_lt hpad
    obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
    have ht_ge_Lm : Lm ≤ t := by rw [hLm]; exact ht_ge
    let off := t - Lm
    let k := off / (1 + dm)
    let r := off % (1 + dm)
    have hoff_eq : t - L_macro n = off := by dsimp only [off]; rw [← hLm]
    have hτ_Lm : τ ≤ Lm + B_macro n * (1 + dm) := by
      have hLdef : macroBlockLen n δ₀ em = Lm + B_macro n * (1 + dm) := by
        unfold macroBlockLen; rw [hLm]
      exact hLdef ▸ hτ_le
    have hk : k < B_macro n := by
      have hoff_lt : off < B_macro n * (1 + dm) := by dsimp only [off]; omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff_lt)
    have hdiv_mod : k * (1 + dm) + r = off := by
      have h := Nat.div_add_mod off (1 + dm)
      have hcomm : (1 + dm) * k = k * (1 + dm) := Nat.mul_comm _ _
      change (1 + dm) * k + r = off at h
      rwa [hcomm] at h
    by_cases hr0 : r = 0
    · have ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) := by
        rw [← hLm]; dsimp only [dm, em, off] at hdiv_mod ⊢; omega
      have hr0' : (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 := by
        rw [hoff_eq]; exact hr0
      have hLHS_B : LHS = (localProb D).expect (fun z =>
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            ((((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t) \
                localWinners D z.1 z.2).filter (fun v =>
              E (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
          else 0) := by
        dsimp only [LHS]; apply congrArg (localProb D).expect; funext z
        simp only [ht_ge, hr0', and_self, ↓reduceIte]
      rw [hLHS_B]
      exact posB_nonHit_dom hadm D t τ k ht_ge ht_lt hτ_le hk ht_eq hr0' F_sub hsub hadapt E
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr2 : r ≤ dEpoch n δ₀ (m.1 + 1) := by
        have hlt := Nat.mod_lt off (by omega : 0 < 1 + dm)
        dsimp only [r, dm, em] at hlt ⊢; omega
      have ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r := by
        rw [← hLm]; dsimp only [dm, em, off] at hdiv_mod ⊢; omega
      have hnotr0 : ¬ (L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0) := by
        intro h; rw [hoff_eq] at h; exact hr0 h.2
      have hLHS_C : LHS = (localProb D).expect (fun z =>
          if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
            (((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).filter (fun v =>
              E (patchDFA D.A₀ D.R_fresh z.1 true v)
                (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
          else 0) := by
        dsimp only [LHS]; apply congrArg (localProb D).expect; funext z
        simp only [hnotr0, ↓reduceIte, Finset.sdiff_empty]
      rw [hLHS_C]
      exact posC_nonHit_dom hadm D t τ k r ht_lt hτ_le hk hr1 hr2 ht_eq F_sub hsub hadapt E

/-- Non-Hit birth sub-probability domination (unconditional `α`-weighted form):
across all `t < τ ≤ L`, excluding Hit suffixes and Pos-B hit winners,
`E[1[¬Hit ∧ w[t]=b] |{v ∈ F_sub \ M_win_at_r0 : E(δ_b(v), w_suf)}|] ≤ Λ₂ α E[|F_sub|] μ_E`. -/
theorem birth_subprob_domination_nonHit_uncond {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (F_sub : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub (patchDFA D.A₀ D.R_fresh Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    (localProb D).expect (fun z =>
      if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
        let excl :=
          if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
            localWinners D z.1 z.2
          else ∅
        ((((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t) \ excl).filter (fun v =>
          E (patchDFA D.A₀ D.R_fresh z.1 true v)
            (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
      else 0) ≤
      Lambda2 * alphaTilt *
        (localProb D).expect (fun z =>
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)) * μ_E :=
  (birth_subprob_domination_nonHit_both hadm D t τ ht_lt hτ_le F_sub hsub hadapt E).1

/-- Non-Hit birth sub-probability domination (conditional-on-`w[t]=b` form, for `N_first^alg`):
`E[1[¬Hit ∧ w[t]=b] |{v ∈ F_sub \ M_win_at_r0 : E(δ_b(v), w_suf)}|] ≤ Λ₂ E[1[w[t]=b] |F_sub|] μ_E`. -/
theorem birth_subprob_domination_nonHit_cond {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (F_sub : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hsub : ∀ Y mb,
      F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t ⊆
        freshAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (localWord D Y mb) t)
    (hadapt : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub (patchDFA D.A₀ D.R_fresh Y₂) w₂ t)
    (E : Fin n → List Bool → Prop) :
    let d := τ - (t + 1)
    let μ_E : ℝ :=
      open Classical in
      (FinProb.uniform (Ω := Fin n)).expect (fun y =>
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
          if E y (List.ofFn u) then (1 : ℝ) else 0))
    open Classical in
    (localProb D).expect (fun z =>
      if ¬ isHitStepAt D z.1 z.2 t ∧ (localWord D z.1 z.2)[t]? = some true then
        let excl :=
          if L_macro n ≤ t ∧ (t - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 then
            localWinners D z.1 z.2
          else ∅
        ((((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t) \ excl).filter (fun v =>
          E (patchDFA D.A₀ D.R_fresh z.1 true v)
            (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
      else 0) ≤
      Lambda2 *
        (localProb D).expect (fun z =>
          if (localWord D z.1 z.2)[t]? = some true then
            ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
          else 0) * μ_E :=
  (birth_subprob_domination_nonHit_both hadm D t τ ht_lt hτ_le F_sub hsub hadapt E).2

end SzykulaAvgReset
