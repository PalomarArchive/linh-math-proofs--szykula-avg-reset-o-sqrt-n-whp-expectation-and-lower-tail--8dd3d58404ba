module

public import Phase2Prop64Defs
public import Phase2Step1

@[expose] public section

/-!
# Phase2Step2Base: Proposition 6.4 Step 2 — Peeling, Suffix-Law & Pos-A/Pos-C Infrastructure

Shared infrastructure for Proposition 6.4 Step 2:
- Section 1: Conditional expectation, word-splitting, and suffix-law (`tailExpect`) helpers.
- Section 2: Exact factor-1 Pos-A (pad) birth domination (`birth_subprob_domination_pad`).
- Section 3: Step-prefix peeling (`stepsRun_expect_le_inv`, `localProb_peel_to_step_k`),
  `qMiss` ratios, Pos-C exact evaluation (`posC_fixed_u_eval`), and `wordDist_sum_bit_tailExpect`.
-/

namespace SzykulaAvgReset.Step2

open Finset BigOperators

/-! ## Section 1: Conditional Expectation, Word-Splitting & Suffix-Law Helpers -/

lemma expect_nonneg {α : Type*} [Fintype α] (P : FinProb α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ P.expect f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (hf a)

/-- Injecting `Fin r` into a finite type `α` yields the uniform product marginal `Fin r → Fin n`. -/
lemma pi_uniform_expect_injective_marginal {α : Type*} [Fintype α] [DecidableEq α]
    {n r : ℕ} [NeZero n] (idx : Fin r → α) (hidx : Function.Injective idx)
    (G : (Fin r → Fin n) → ℝ) :
    (FinProb.pi (fun _ : α => FinProb.uniform (Ω := Fin n))).expect (fun y => G (fun i => y (idx i))) =
      (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).expect G := by
  classical
  let V_img : Finset α := Finset.univ.image idx
  obtain ⟨eF, heF0, _, _, _, heFw⟩ :=
    pi_uniform_split_pred (α := α) (n := n) (fun v => v ∈ V_img)
  let eFin : Fin r ≃ {v : α // v ∈ V_img} :=
    { toFun := fun i => ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩
      invFun := fun v => Classical.choose (Finset.mem_image.mp v.2)
      left_inv := fun i =>
        hidx (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem idx (Finset.mem_univ i)))).2
      right_inv := fun v => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
  let eFfun : ({v : α // v ∈ V_img} → Fin n) ≃ (Fin r → Fin n) :=
    Equiv.arrowCongr eFin.symm (Equiv.refl (Fin n))
  have hcardF : Fintype.card {v : α // v ∈ V_img} = r := by
    rw [← Fintype.card_congr eFin, Fintype.card_fin]
  unfold FinProb.expect
  trans (∑ y1 : {v : α // v ∈ V_img} → Fin n, ∑ y2 : {v : α // v ∉ V_img} → Fin n,
      (FinProb.pi (fun _ => FinProb.uniform (Ω := Fin n))).weight y1 *
      (FinProb.pi (fun _ => FinProb.uniform (Ω := Fin n))).weight y2 * G (eFfun y1))
  · rw [← Finset.sum_product']
    refine Finset.sum_bij (fun yd _ => eF yd)
      (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => eF.injective h)
      (fun p _ => ⟨eF.symm p, Finset.mem_univ _, eF.apply_symm_apply p⟩) ?_
    intro yd _; dsimp only; rw [heFw yd]
    have hGeq : (fun i => yd (idx i)) = eFfun (eF yd).1 := by
      funext i; dsimp only [eFfun, Equiv.arrowCongr, Equiv.coe_fn_mk, eFin]
      exact (heF0 yd ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩).symm
    rw [hGeq]; simp [FinProb.pi, FinProb.uniform]
  · trans (∑ y1 : {v : α // v ∈ V_img} → Fin n,
      (FinProb.pi (fun _ => FinProb.uniform (Ω := Fin n))).weight y1 * G (eFfun y1))
    · apply Finset.sum_congr rfl; intro y1 _
      simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
    · refine Finset.sum_bij (fun y1 _ => eFfun y1) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eFfun.injective h)
        (fun Y' _ => ⟨eFfun.symm Y', Finset.mem_univ _, eFfun.apply_symm_apply Y'⟩) ?_
      intro y1 _
      have hw1 : (FinProb.pi (fun _ : {v : α // v ∈ V_img} => FinProb.uniform (Ω := Fin n))).weight y1 =
          (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).weight (eFfun y1) := by
        have hVc : V_img.card = r := (Fintype.card_coe V_img).symm.trans hcardF
        simp only [FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_coe, hVc]
      rw [hw1]

lemma detRun_expect_le_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S₀ U₀ : Finset (Fin n)) (w_total : List Bool)
    (h₁ h₂ : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ)
    (hbase : ∀ (S' U' : Finset (Fin n)) (Y_bg' : D.R_fresh → Fin n),
      D.U_old ⊆ U' →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg') D.χ₀ S₀ U₀ w_total = (S', U') →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h₁ S' U' (overrideY U' Y_bg' Y_rem)) ≤
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h₂ S' U' (overrideY U' Y_bg' Y_rem))) :
    ∀ (w_acc w : List Bool) (S U : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n),
      w_acc ++ w = w_total →
      D.U_old ⊆ U →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg) D.χ₀ S₀ U₀ w_acc = (S, U) →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U w
          h₁ r.1 r.2 Y) ≤
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U w
          h₂ r.1 r.2 Y) := by
  intro w_acc w
  induction w generalizing w_acc with
  | nil =>
      intro S U Y_bg hwt hU hacc
      rw [List.append_nil] at hwt
      subst hwt
      exact hbase S U Y_bg hU hacc
  | cons c ws ih =>
      intro S U Y_bg hwt hU hacc
      cases c
      · have hacc' : detRun (patchDFA D.A₀ D.R_fresh Y_bg) D.χ₀ S₀ U₀ (w_acc ++ [false]) =
            (S.image (D.A₀ false), U) := by
          rw [detRun_append, hacc]; rfl
        exact ih (w_acc ++ [false]) (S.image (D.A₀ false)) U Y_bg
          (by simpa [List.append_assoc] using hwt) hU hacc'
      · classical
        set U' : Finset (Fin n) := U ∪ S.filter (fun v => D.χ₀ v = false)
        have hU_sub : U ⊆ U' := Finset.subset_union_left
        have hU'_old : D.U_old ⊆ U' := Finset.Subset.trans hU hU_sub
        obtain ⟨e, _, _, he1, he2, hew⟩ :=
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
        have hreidx : ∀ F : ({v : D.R_fresh // v.1 ∉ U} → Fin n) → ℝ,
            P_all.expect F = P_d.expect (fun yd => P_r.expect (fun yr => F (e.symm (yd, yr)))) := by
          intro F
          unfold FinProb.expect
          dsimp only
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => e f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => e.injective h)
            (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
          intro f _
          rw [hew f, e.symm_apply_apply, mul_assoc]
        change P_all.expect _ ≤ P_all.expect _
        rw [hreidx, hreidx]
        apply FinProb.expect_mono
        intro yd
        let Y_bg' : D.R_fresh → Fin n := fun v =>
          if hv : v.1 ∉ U then
            if hv' : v.1 ∈ U' then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v
          else Y_bg v
        have hY_eq : ∀ yr, overrideY U Y_bg (e.symm (yd, yr)) = overrideY U' Y_bg' (eFun yr) := by
          intro yr; funext v
          by_cases hv : v.1 ∉ U
          · by_cases hv' : v.1 ∈ U'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg']
              exact he1 yd yr ⟨v, hv⟩ hv'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
                Equiv.coe_fn_mk, eRest]
              exact he2 yd yr ⟨v, hv⟩ hv'
          · have hv' : v.1 ∈ U' := hU_sub (not_not.mp hv)
            simp [overrideY, hv, hv', Y_bg']
        have hS'_eq : ∀ yr, S.image (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd, yr))) true) =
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
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (e.symm (yd, yr)))) D.χ₀ S U (true :: ws) =
            detRun (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' (eFun yr))) D.χ₀
              (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws := by
          intro yr; simp only [detRun, ↓reduceIte]; rw [hS'_eq yr, hY_eq yr]
        have hacc' : detRun (patchDFA D.A₀ D.R_fresh Y_bg') D.χ₀ S₀ U₀ (w_acc ++ [true]) =
            (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true), U') := by
          rw [detRun_append]
          have hpre : detRun (patchDFA D.A₀ D.R_fresh Y_bg') D.χ₀ S₀ U₀ w_acc = (S, U) := by
            rw [← hacc]
            exact detRun_congr_on_U_end
              (A₁ := patchDFA D.A₀ D.R_fresh Y_bg') (A₂ := patchDFA D.A₀ D.R_fresh Y_bg)
              (funext fun _ => rfl)
              (fun v hv => by
                have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
                simp [patchDFA, hnotR])
              S₀ U₀ w_acc
              (fun v hv => by
                rw [hacc] at hv
                simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
                split_ifs with hvR
                · simp [Y_bg', hv]
                · rfl)
          rw [hpre]; rfl
        have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U'} =
            Fintype.card {v : D.R_fresh // v.1 ∉ U'} := Fintype.card_congr eRest
        have hPr_eq : ∀ F : ({v : D.R_fresh // v.1 ∉ U'} → Fin n) → ℝ,
            P_r.expect (fun yr => F (eFun yr)) = P_u'.expect F := by
          intro F; unfold FinProb.expect
          refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eFun.injective h)
            (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
          intro yr _; congr 1
          simp [P_r, P_u', FinProb.pi, FinProb.uniform, hcard_eq]
        have hrew1 : ∀ yr,
            (let Y := overrideY U Y_bg (e.symm (yd, yr))
             let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U (true :: ws)
             h₁ r.1 r.2 Y) =
            (let Y := overrideY U' Y_bg' (eFun yr)
             let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
               (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws
             h₁ r.1 r.2 Y) := fun yr => by dsimp only; rw [hdet_eq yr, hY_eq yr]
        have hrew2 : ∀ yr,
            (let Y := overrideY U Y_bg (e.symm (yd, yr))
             let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U (true :: ws)
             h₂ r.1 r.2 Y) =
            (let Y := overrideY U' Y_bg' (eFun yr)
             let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
               (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws
             h₂ r.1 r.2 Y) := fun yr => by dsimp only; rw [hdet_eq yr, hY_eq yr]
        simp_rw [hrew1, hrew2]
        rw [hPr_eq (fun y' => let Y := overrideY U' Y_bg' y'
              let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws
              h₁ r.1 r.2 Y),
            hPr_eq (fun y' => let Y := overrideY U' Y_bg' y'
              let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' ws
              h₂ r.1 r.2 Y)]
        exact ih (w_acc ++ [true]) (S.image (patchDFA D.A₀ D.R_fresh Y_bg' true)) U' Y_bg'
          (by simpa [List.append_assoc] using hwt) hU'_old hacc'

lemma detRun_expect_eq_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S₀ U₀ : Finset (Fin n)) (w_total : List Bool)
    (h₁ h₂ : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ)
    (hbase : ∀ (S' U' : Finset (Fin n)) (Y_bg' : D.R_fresh → Fin n),
      D.U_old ⊆ U' →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg') D.χ₀ S₀ U₀ w_total = (S', U') →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h₁ S' U' (overrideY U' Y_bg' Y_rem)) =
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h₂ S' U' (overrideY U' Y_bg' Y_rem))) :
    ∀ (S U : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n),
      D.U_old ⊆ U →
      S₀ = S → U₀ = U →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U w_total
          h₁ r.1 r.2 Y) =
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem =>
          let Y := overrideY U Y_bg Y_rem
          let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ S U w_total
          h₂ r.1 r.2 Y) := by
  intro S U Y_bg hU hS hUeq
  subst hS; subst hUeq
  exact le_antisymm
    (detRun_expect_le_inv D S₀ U₀ w_total h₁ h₂ (fun S' U' Y' hU' hd => le_of_eq (hbase S' U' Y' hU' hd))
      [] w_total S₀ U₀ Y_bg rfl hU rfl)
    (detRun_expect_le_inv D S₀ U₀ w_total h₂ h₁ (fun S' U' Y' hU' hd => le_of_eq (hbase S' U' Y' hU' hd).symm)
      [] w_total S₀ U₀ Y_bg rfl hU rfl)

/-- Split `Fin N → Bool` into prefix `Fin d → Bool` and suffix `Fin (N - d) → Bool`, preserving
`wordDist alphaTilt` weights. -/
lemma wordDist_split_prefix {N d : ℕ} (hd : d ≤ N) :
    ∃ e : (Fin N → Bool) ≃ (Fin d → Bool) × (Fin (N - d) → Bool),
      (∀ w, List.ofFn w = List.ofFn (e w).1 ++ List.ofFn (e w).2) ∧
      (∀ w, (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one N).weight w =
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).weight (e w).1 *
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (N - d)).weight (e w).2) := by
  let e : (Fin N → Bool) ≃ (Fin d → Bool) × (Fin (N - d) → Bool) :=
    { toFun := fun w => (fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.isLt hd⟩,
                         fun j => w ⟨d + j.1, by omega⟩)
      invFun := fun p i =>
        if h : i.1 < d then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - d, by omega⟩
      left_inv := fun w => funext fun i => by
        by_cases h : i.1 < d
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact congrArg w (Fin.ext (by dsimp only; omega))
      right_inv := fun p => Prod.ext
        (funext fun i => by simp [i.isLt])
        (funext fun j => by
          have hnot : ¬ (d + j.1 < d) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega))) }
  have hofFn : ∀ w, List.ofFn w = List.ofFn (e w).1 ++ List.ofFn (e w).2 := by
    intro w
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hi : i < d
      · rw [List.getElem_append_left (by simp [hi])]
        simp [e]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_ofFn, List.length_ofFn, e]
        exact congrArg w (Fin.ext (by dsimp only; omega))
  refine ⟨e, hofFn, fun w => ?_⟩
  rw [← wordProbAlpha_eq_wordDist_weight, ← wordProbAlpha_eq_wordDist_weight,
    ← wordProbAlpha_eq_wordDist_weight, hofFn w, wordProbAlpha_append]

/-- Split `Fin N → Bool` at index `t < N` into `(prefix : Fin t → Bool, bit : Bool, suffix : Fin (N - t - 1) → Bool)`. -/
lemma wordDist_split_at {N t : ℕ} (ht : t < N) :
    ∃ e : (Fin N → Bool) ≃ (Fin t → Bool) × Bool × (Fin (N - t - 1) → Bool),
      (∀ w, List.ofFn w = List.ofFn (e w).1 ++ ((e w).2.1 :: List.ofFn (e w).2.2)) ∧
      (∀ w, (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one N).weight w =
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one t).weight (e w).1 *
        ((FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight (e w).2.1 *
         (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (N - t - 1)).weight (e w).2.2)) := by
  let e : (Fin N → Bool) ≃ (Fin t → Bool) × Bool × (Fin (N - t - 1) → Bool) :=
    { toFun := fun w => (fun i => w ⟨i.1, Nat.lt_trans i.isLt ht⟩,
                         w ⟨t, ht⟩,
                         fun j => w ⟨t + 1 + j.1, by omega⟩)
      invFun := fun p i =>
        if h1 : i.1 < t then p.1 ⟨i.1, h1⟩
        else if h2 : i.1 = t then p.2.1
        else p.2.2 ⟨i.1 - (t + 1), by omega⟩
      left_inv := fun w => funext fun i => by
        by_cases h1 : i.1 < t
        · simp [h1]
        · by_cases h2 : i.1 = t
          · dsimp only
            simp only [h1, ↓reduceDIte]
            simp only [h2, ↓reduceDIte]
            exact congrArg w (Fin.ext h2.symm)
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg w (Fin.ext (by dsimp only; omega))
      right_inv := fun p => Prod.ext
        (funext fun i => by simp [i.isLt])
        (Prod.ext (by simp) (funext fun j => by
          have h1 : ¬ (t + 1 + j.1 < t) := by omega
          have h2 : ¬ (t + 1 + j.1 = t) := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg p.2.2 (Fin.ext (by dsimp only; omega)))) }
  have hofFn : ∀ w, List.ofFn w = List.ofFn (e w).1 ++ ((e w).2.1 :: List.ofFn (e w).2.2) := by
    intro w
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hi1 : i < t
      · rw [List.getElem_append_left (by simp [hi1])]
        simp [e]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn]
        by_cases hi2 : i = t
        · subst hi2; simp [e]
        · have hpos : i - t = (i - (t + 1)) + 1 := by omega
          simp only [hpos, List.getElem_cons_succ, List.getElem_ofFn, e]
          exact congrArg w (Fin.ext (by dsimp only; omega))
  refine ⟨e, hofFn, fun w => ?_⟩
  rw [← wordProbAlpha_eq_wordDist_weight, ← wordProbAlpha_eq_wordDist_weight,
    ← wordProbAlpha_eq_wordDist_weight, hofFn w, wordProbAlpha_append, wordProbAlpha_cons]

/-- Exact `ℙ_α` expectation for any prefix of length `d' ≤ rem * (1 + dm)` of `stepsRun`'s emitted word. -/
lemma stepsRun_word_expect_take {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (rem : ℕ) (S U : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n) (hU : D.U_old ⊆ U)
    (d' : ℕ) (hd' : d' ≤ rem * (1 + dEpoch n δ₀ (m.1 + 1))) (f : List Bool → ℝ) :
    let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
    let P_st := FinProb.pi (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
    (P_Y.prod P_st).expect (fun p =>
      f ((stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1.take d')) =
    (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d').expect (fun u => f (List.ofFn u)) := by
  classical
  set dm := dEpoch n δ₀ (m.1 + 1)
  set N := rem * (1 + dm)
  let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
  let P_st := FinProb.pi (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
  let W : ({v : D.R_fresh // v.1 ∉ U} → Fin n) × (Fin rem → StepAux n δ₀ (m.1 + 1)) → (Fin N → Bool) :=
    fun p i =>
      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1[i.1]'(by
        have hlen := (stepsRun_spec D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg p.1)) rem p.2 S U hU).1
        rw [hlen]; exact i.isLt)
  have hW_ofFn : ∀ p, List.ofFn (W p) =
      (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1 := by
    intro p
    apply List.ext_getElem
    · simp only [List.length_ofFn, N, dm]
      exact ((stepsRun_spec D _ rem p.2 S U hU).1).symm
    · intro i h1 h2; simp [W]
  -- First express LHS as `(wordDist N).expect (fun u => f ((List.ofFn u).take d'))`
  have hfull : (P_Y.prod P_st).expect (fun p => f ((List.ofFn (W p)).take d')) =
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one N).expect
        (fun u => f ((List.ofFn u).take d')) := by
    unfold FinProb.expect
    rw [← Finset.sum_fiberwise (Finset.univ : Finset _) W]
    apply Finset.sum_congr rfl
    intro u _
    have hconst : ∀ p ∈ Finset.univ.filter (fun p => W p = u),
        (P_Y.prod P_st).weight p * f ((List.ofFn (W p)).take d') =
        (P_Y.prod P_st).weight p * f ((List.ofFn u).take d') := by
      intro p hp; rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    congr 1
    have hprob := stepsRun_word_prob hadm D rem S U Y_bg (List.ofFn u) hU (by simp [N, dm])
    rw [wordProbAlpha_eq_wordDist_weight u] at hprob
    rw [← hprob]
    unfold FinProb.prob
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [← hW_ofFn p, h]
    · intro h
      funext i
      have hget := congrArg (fun l => l[i.1]?) (hW_ofFn p |>.trans h)
      simpa using hget
  -- Now marginalize `(wordDist N)` onto the first `d'` coordinates via `wordDist_split_prefix`
  obtain ⟨e, he_ofFn, he_w⟩ := wordDist_split_prefix (N := N) (d := d') hd'
  have hmarg : (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one N).expect
      (fun u => f ((List.ofFn u).take d')) =
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d').expect
        (fun u => f (List.ofFn u)) := by
    unfold FinProb.expect
    trans (∑ u1 : Fin d' → Bool, ∑ u2 : Fin (N - d') → Bool,
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d').weight u1 *
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (N - d')).weight u2 *
        f (List.ofFn u1))
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => e u)
        (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
      intro u _
      dsimp only
      rw [he_w u, he_ofFn u, List.take_left' (by simp)]
    · apply Finset.sum_congr rfl; intro u1 _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
  calc (P_Y.prod P_st).expect (fun p =>
          f ((stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg p.1)) rem p.2 S U).2.2.1.take d'))
      = (P_Y.prod P_st).expect (fun p => f ((List.ofFn (W p)).take d')) := by
          congr 1; funext p; rw [hW_ofFn p]
    _ = _ := hfull.trans hmarg

/-- Combine `detRun` on `w_pre` with `stepsRun` suffix expectation of length `d'`. -/
lemma detRun_stepsRun_expect_take {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (rem : ℕ) (w_pre : List Bool) (S U : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n)
    (hU : D.U_old ⊆ U) (d' : ℕ) (hd' : d' ≤ rem * (1 + dEpoch n δ₀ (m.1 + 1)))
    (f : List Bool → ℝ) :
    let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
    let P_st := FinProb.pi (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
    P_Y.expect (fun Y_rem => P_st.expect (fun st =>
      let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
      let r := detRun A D.χ₀ S U w_pre
      f ((stepsRun D A rem st r.1 r.2).2.2.1.take d'))) =
    (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d').expect (fun u => f (List.ofFn u)) := by
  let P_st := FinProb.pi (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
  apply detRun_expect_const D
    ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d').expect (fun u => f (List.ofFn u)))
    (fun S' U' Y' => P_st.expect (fun st =>
      f ((stepsRun D (patchDFA D.A₀ D.R_fresh Y') rem st S' U').2.2.1.take d')))
  · intro S' U' Y_bg' hU'
    have h := stepsRun_word_expect_take hadm D rem S' U' Y_bg' hU' d' hd' f
    dsimp only at h
    unfold FinProb.expect at h ⊢
    rw [Fintype.sum_prod_type] at h
    simp_rw [Finset.mul_sum]
    simpa [FinProb.prod, mul_assoc] using h
  · exact hU

/-- Expected suffix indicator given a middle word `w_mid` followed by independent `ℙ_α` letters. -/
noncomputable def tailExpect {n : ℕ} (E : Fin n → List Bool → Prop) (d : ℕ) (y : Fin n)
    (w_mid : List Bool) : ℝ :=
  open Classical in
  if d ≤ w_mid.length then
    if E y (w_mid.take d) then 1 else 0
  else
    (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (d - w_mid.length)).expect
      (fun u => if E y (w_mid ++ List.ofFn u) then 1 else 0)

lemma tailExpect_nonneg {n : ℕ} (E : Fin n → List Bool → Prop) (d : ℕ) (y : Fin n)
    (w_mid : List Bool) : 0 ≤ tailExpect E d y w_mid := by
  classical
  unfold tailExpect
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact expect_nonneg _ _ fun _ => by split_ifs <;> norm_num

/-- Averaging `tailExpect E d y (List.ofFn u_mid)` over `u_mid ~ wordDist m_len` gives the
exact `wordDist d` expectation of `E y ·`. -/
lemma wordDist_expect_tailExpect {n : ℕ} (E : Fin n → List Bool → Prop)
    (d m_len : ℕ) (y : Fin n) :
    open Classical in
    (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one m_len).expect
      (fun u_mid => tailExpect E d y (List.ofFn u_mid)) =
    (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect
      (fun u => if E y (List.ofFn u) then 1 else 0) := by
  classical
  by_cases hdm : d ≤ m_len
  · obtain ⟨e, he_ofFn, he_w⟩ := wordDist_split_prefix (N := m_len) (d := d) hdm
    have hrew : ∀ u_mid : Fin m_len → Bool,
        tailExpect E d y (List.ofFn u_mid) = if E y ((List.ofFn u_mid).take d) then 1 else 0 := by
      intro u_mid; simp [tailExpect, hdm]
    simp_rw [hrew]
    unfold FinProb.expect
    trans (∑ u1 : Fin d → Bool, ∑ u2 : Fin (m_len - d) → Bool,
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).weight u1 *
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (m_len - d)).weight u2 *
        (if E y (List.ofFn u1) then (1 : ℝ) else 0))
    · rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => e u)
        (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
      intro u _
      dsimp only
      rw [he_w u, he_ofFn u, List.take_left' (by simp)]
    · apply Finset.sum_congr rfl; intro u1 _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
  · have hmd : m_len ≤ d := by omega
    obtain ⟨e, he_ofFn, he_w⟩ := wordDist_split_prefix (N := d) (d := m_len) hmd
    have hrew : ∀ u_mid : Fin m_len → Bool,
        tailExpect E d y (List.ofFn u_mid) =
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (d - m_len)).expect
            (fun u2 => if E y (List.ofFn u_mid ++ List.ofFn u2) then 1 else 0) := by
      intro u_mid
      unfold tailExpect
      have hlen : (List.ofFn u_mid).length = m_len := List.length_ofFn
      rw [hlen, if_neg hdm]
    simp_rw [hrew]
    unfold FinProb.expect
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun u _ => e u)
      (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
    intro u _
    rw [he_w u, he_ofFn u, mul_assoc]

/-- Evaluating `detRun` + `stepsRun` on `(w_mid ++ w_steps).take d` yields `tailExpect`. -/
lemma detRun_stepsRun_expect_append_take {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (rem : ℕ) (w_mid : List Bool) (S U : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n)
    (hU : D.U_old ⊆ U) (d : ℕ)
    (hd : d ≤ w_mid.length + rem * (1 + dEpoch n δ₀ (m.1 + 1)))
    (E : Fin n → List Bool → Prop) (y : Fin n) :
    open Classical in
    let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
    let P_st := FinProb.pi (fun _ : Fin rem => stepAuxProb n δ₀ (m.1 + 1))
    P_Y.expect (fun Y_rem => P_st.expect (fun st =>
      let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
      let r := detRun A D.χ₀ S U w_mid
      if E y ((w_mid ++ (stepsRun D A rem st r.1 r.2).2.2.1).take d) then (1 : ℝ) else 0)) =
    tailExpect E d y w_mid := by
  classical
  by_cases hdm : d ≤ w_mid.length
  · have htake : ∀ w2 : List Bool, (w_mid ++ w2).take d = w_mid.take d :=
      fun w2 => List.take_append_of_le_length hdm
    simp_rw [htake, FinProb.expect_const]
    simp [tailExpect, hdm]
  · have htake : ∀ w2 : List Bool, (w_mid ++ w2).take d = w_mid ++ w2.take (d - w_mid.length) := by
      intro w2
      rw [List.take_append, List.take_of_length_le (by omega)]
    simp_rw [htake]
    have hd' : d - w_mid.length ≤ rem * (1 + dEpoch n δ₀ (m.1 + 1)) := by omega
    have h := detRun_stepsRun_expect_take hadm D rem w_mid S U Y_bg hU (d - w_mid.length) hd'
      (fun s => if E y (w_mid ++ s) then (1 : ℝ) else 0)
    simpa [tailExpect, hdm] using h

/-- Coordinate marginal of a uniform product distribution `FinProb.pi (fun _ : α => uniform)` at `a : α`. -/
lemma pi_uniform_expect_coord {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} [NeZero n] (a : α) (f : Fin n → ℝ) :
    (FinProb.pi (fun _ : α => FinProb.uniform (Ω := Fin n))).expect (fun y => f (y a)) =
      (FinProb.uniform (Ω := Fin n)).expect f := by
  classical
  obtain ⟨e, he1, _, _, _, hew⟩ := pi_uniform_split_pred (α := α) (n := n) (fun x => x = a)
  let P1 := FinProb.pi (fun _ : {x : α // x = a} => FinProb.uniform (Ω := Fin n))
  let P2 := FinProb.pi (fun _ : {x : α // x ≠ a} => FinProb.uniform (Ω := Fin n))
  unfold FinProb.expect
  trans (∑ y1 : {x : α // x = a} → Fin n, ∑ y2 : {x : α // x ≠ a} → Fin n,
      P1.weight y1 * P2.weight y2 * f (y1 ⟨a, rfl⟩))
  · rw [← Finset.sum_product']
    refine Finset.sum_bij (fun y _ => e y)
      (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun p _ => ⟨e.symm p, Finset.mem_univ _, e.apply_symm_apply p⟩) ?_
    intro y _
    dsimp only
    rw [hew y, he1 y ⟨a, rfl⟩]
    simp [P1, P2, FinProb.pi, FinProb.uniform]
  · trans (∑ y1 : {x : α // x = a} → Fin n, P1.weight y1 * f (y1 ⟨a, rfl⟩))
    · apply Finset.sum_congr rfl; intro y1 _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_mul, FinProb.sum_one, one_mul]
    · let e1 : ({x : α // x = a} → Fin n) ≃ Fin n :=
        { toFun := fun g => g ⟨a, rfl⟩
          invFun := fun z _ => z
          left_inv := fun g => funext fun x => congrArg g (Subtype.ext x.2.symm)
          right_inv := fun _ => rfl }
      refine Finset.sum_bij (fun y1 _ => e1 y1) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => e1.injective h)
        (fun z _ => ⟨e1.symm z, Finset.mem_univ _, rfl⟩) ?_
      intro y1 _
      have hcard : Fintype.card {x : α // x = a} = 1 := Fintype.card_unique
      simp [P1, FinProb.pi, FinProb.uniform, e1]

/-- Equivalence between `D.R_fresh → Fin n` and `{v : D.R_fresh // v.1 ∉ D.U_old} → Fin n`. -/
lemma expect_R_fresh_eq_overrideY_Uold {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y_bg : D.R_fresh → Fin n) (F : (D.R_fresh → Fin n) → ℝ) :
    (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))).expect F =
    (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ D.U_old} => FinProb.uniform (Ω := Fin n))).expect
      (fun Y_rem => F (overrideY D.U_old Y_bg Y_rem)) := by
  have hnotU : ∀ v : D.R_fresh, v.1 ∉ D.U_old := fun v => (Finset.mem_filter.mp v.2).2.2
  let e : D.R_fresh ≃ {v : D.R_fresh // v.1 ∉ D.U_old} :=
    { toFun := fun v => ⟨v, hnotU v⟩
      invFun := fun v => v.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eF : (D.R_fresh → Fin n) ≃ ({v : D.R_fresh // v.1 ∉ D.U_old} → Fin n) :=
    Equiv.arrowCongr e (Equiv.refl (Fin n))
  have hcard : Fintype.card D.R_fresh = Fintype.card {v : D.R_fresh // v.1 ∉ D.U_old} :=
    Fintype.card_congr e
  unfold FinProb.expect
  refine Finset.sum_bij (fun Y _ => eF Y) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => eF.injective h)
    (fun Y_rem _ => ⟨eF.symm Y_rem, Finset.mem_univ _, eF.apply_symm_apply Y_rem⟩) ?_
  intro Y _
  have hov : overrideY D.U_old Y_bg (eF Y) = Y := by
    funext v
    simp [overrideY, hnotU v, eF, e]
  dsimp only
  rw [hov]
  congr 1
  simp only [FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard]

/-! ## Section 2: Pos A (Pad) Exact Factor-1 Birth Domination -/

end SzykulaAvgReset.Step2

namespace SzykulaAvgReset

open Finset BigOperators Step2


/-- Pos A (pad `t < L_macro`): exact factor-1 birth domination for any adapted `F_sub ⊆ freshAt`. -/
theorem birth_subprob_domination_pad {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (t τ : ℕ) (ht_pad : t < L_macro n) (ht_lt : t < τ)
    (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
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
      if (localWord D z.1 z.2)[t]? = some true then
        (((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).filter (fun v =>
          E (patchDFA D.A₀ D.R_fresh z.1 true v)
            (((localWord D z.1 z.2).drop (t + 1)).take d))).card : ℝ)
      else 0) =
      (localProb D).expect (fun z =>
        if (localWord D z.1 z.2)[t]? = some true then
          ((F_sub (patchDFA D.A₀ D.R_fresh z.1) (localWord D z.1 z.2) t).card : ℝ)
        else 0) * μ_E := by
  classical
  intro d μ_E
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  have ht_Lm : t < Lm := by rw [hLm]; exact ht_pad
  obtain ⟨ePad, hePad_ofFn, hePad_w⟩ := wordDist_split_at (N := L_macro n) (t := t) ht_pad
  let P_Y0 := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
  let P_pre := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one t
  let P_bit := FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one
  let P_suf := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n - t - 1)
  let P_st := FinProb.pi (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ em)
  -- Helper: reindex `(localProb D).expect` as `P_pre.expect (fun wpre => P_Y0.expect (fun Y => ...))`
  have hreidx_loc : ∀ G : (D.R_fresh → Fin n) → MacroBlockAux n δ₀ em → ℝ,
      (localProb D).expect (fun z => G z.1 z.2) =
        P_pre.expect (fun wpre => P_Y0.expect (fun Y =>
          P_bit.expect (fun b => P_suf.expect (fun wsuf => P_st.expect (fun st =>
            G Y (ePad.symm (wpre, b, wsuf), st)))))) := by
    intro G
    unfold localProb macroBlockAuxProb FinProb.expect
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, FinProb.prod, Finset.mul_sum]
    trans (∑ Y : D.R_fresh → Fin n, ∑ wpre : Fin t → Bool, ∑ b : Bool,
        ∑ wsuf : Fin (L_macro n - t - 1) → Bool, ∑ st : Fin (B_macro n) → StepAux n δ₀ em,
        P_Y0.weight Y * ((P_pre.weight wpre * (P_bit.weight b * P_suf.weight wsuf)) * P_st.weight st) *
          G Y (ePad.symm (wpre, b, wsuf), st))
    · apply Finset.sum_congr rfl; intro Y _
      trans (∑ p1 : (Fin t → Bool) × Bool × (Fin (L_macro n - t - 1) → Bool),
          ∑ st : Fin (B_macro n) → StepAux n δ₀ em,
          P_Y0.weight Y * ((P_pre.weight p1.1 * (P_bit.weight p1.2.1 * P_suf.weight p1.2.2)) * P_st.weight st) *
            G Y (ePad.symm p1, st))
      · rw [← Equiv.sum_comp ePad.symm]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro st _
        have hw := hePad_w (ePad.symm p)
        rw [ePad.apply_symm_apply] at hw
        dsimp only [P_pre, P_bit, P_suf]
        rw [hw]
      · simp_rw [Fintype.sum_prod_type]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro wpre _
      apply Finset.sum_congr rfl; intro Y _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro wsuf _
      apply Finset.sum_congr rfl; intro st _
      ring
  rw [hreidx_loc (fun Y mb =>
        if (localWord D Y mb)[t]? = some true then
          (((F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t).filter (fun v =>
            E (patchDFA D.A₀ D.R_fresh Y true v)
              (((localWord D Y mb).drop (t + 1)).take d))).card : ℝ)
        else 0),
      hreidx_loc (fun Y mb =>
        if (localWord D Y mb)[t]? = some true then
          ((F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t).card : ℝ)
        else 0)]
  rw [mul_comm, ← FinProb.expect_const_mul]
  congr 1; funext wpre
  let Y_dum : D.R_fresh → Fin n := fun _ => ⟨0, NeZero.pos n⟩
  rw [expect_R_fresh_eq_overrideY_Uold D Y_dum, expect_R_fresh_eq_overrideY_Uold D Y_dum,
    ← FinProb.expect_const_mul]
  let h₁ : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ := fun _ _ Y =>
    P_bit.expect (fun b => P_suf.expect (fun wsuf => P_st.expect (fun st =>
      let mb := (ePad.symm (wpre, b, wsuf), st)
      if (localWord D Y mb)[t]? = some true then
        (((F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t).filter (fun v =>
          E (patchDFA D.A₀ D.R_fresh Y true v)
            (((localWord D Y mb).drop (t + 1)).take d))).card : ℝ)
      else 0)))
  let h₂ : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ := fun _ _ Y =>
    μ_E * P_bit.expect (fun b => P_suf.expect (fun wsuf => P_st.expect (fun st =>
      let mb := (ePad.symm (wpre, b, wsuf), st)
      if (localWord D Y mb)[t]? = some true then
        ((F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t).card : ℝ)
      else 0)))
  refine detRun_expect_eq_inv D D.S₀ D.U_old (List.ofFn wpre) h₁ h₂ ?_ D.S₀ D.U_old Y_dum le_rfl rfl rfl
  intro S' U' Y_bg' hU' hdet'
  -- Fix `(S', U', Y_bg')` after `List.ofFn wpre`
  set F_det : Finset (Fin n) := F_sub (patchDFA D.A₀ D.R_fresh Y_bg') (List.ofFn wpre) t
  have hdet_ov : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U'} → Fin n,
      detRun (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' Y_rem)) D.χ₀ D.S₀ D.U_old (List.ofFn wpre) = (S', U') := by
    intro Y_rem
    rw [← hdet']
    exact detRun_congr_on_U_end
      (A₁ := patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' Y_rem))
      (A₂ := patchDFA D.A₀ D.R_fresh Y_bg')
      (funext fun _ => rfl)
      (fun v hv => by
        have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
        simp [patchDFA, hnotR])
      D.S₀ D.U_old (List.ofFn wpre)
      (fun v hv => by
        rw [hdet'] at hv
        simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
        split_ifs with hvR
        · simp [overrideY, hv]
        · rfl)
  have hword_parts : ∀ (Y : D.R_fresh → Fin n) (b : Bool) (wsuf : Fin (L_macro n - t - 1) → Bool)
      (st : Fin (B_macro n) → StepAux n δ₀ em),
      let mb := (ePad.symm (wpre, b, wsuf), st)
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn (ePad.symm (wpre, b, wsuf)))
      localWord D Y mb =
        List.ofFn wpre ++ (b :: (List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1)) := by
    intro Y b wsuf st
    unfold localWord localWordAndWinners
    dsimp only
    have hpad := hePad_ofFn (ePad.symm (wpre, b, wsuf))
    rw [ePad.apply_symm_apply] at hpad
    rw [hpad, List.append_assoc, List.cons_append]
  have hF_eq : ∀ (Y_rem : {v : D.R_fresh // v.1 ∉ U'} → Fin n) (b : Bool)
      (wsuf : Fin (L_macro n - t - 1) → Bool) (st : Fin (B_macro n) → StepAux n δ₀ em),
      let Y := overrideY U' Y_bg' Y_rem
      let mb := (ePad.symm (wpre, b, wsuf), st)
      F_sub (patchDFA D.A₀ D.R_fresh Y) (localWord D Y mb) t = F_det := by
    intro Y_rem b wsuf st
    dsimp only [F_det]
    apply hadapt
    · rw [hword_parts, List.take_left' (by simp), List.take_of_length_le (by simp)]
    · intro v hv
      have hvU' : v.1 ∈ U' := by
        unfold detRevAt at hv
        rw [hword_parts, List.take_left' (by simp), hdet_ov Y_rem] at hv
        exact hv
      simp [overrideY, hvU']
  have hF_sub : F_det ⊆ freshRedSet D.χ₀ S' U' := by
    let Y_rem0 : {v : D.R_fresh // v.1 ∉ U'} → Fin n := fun _ => ⟨0, NeZero.pos n⟩
    let mb0 : MacroBlockAux n δ₀ em :=
      (ePad.symm (wpre, false, fun _ => false),
       fun _ => (false, fun _ => false, ⟨0, NeZero.pos _⟩))
    have h1 := hsub (overrideY U' Y_bg' Y_rem0) mb0
    rw [hF_eq Y_rem0 false (fun _ => false) (fun _ => (false, fun _ => false, ⟨0, NeZero.pos _⟩))] at h1
    unfold freshAt detStateAt detRevAt at h1
    rw [hword_parts, List.take_left' (by simp), hdet_ov Y_rem0] at h1
    exact h1
  -- Swap `P_bit` to the outside, handle `b = false` (both 0) and `b = true`
  let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))
  have hRHS : P_Y.expect (fun Y_rem => h₂ S' U' (overrideY U' Y_bg' Y_rem)) =
      P_bit.weight true * ((F_det.card : ℝ) * μ_E) := by
    have h2eq : ∀ Y_rem, h₂ S' U' (overrideY U' Y_bg' Y_rem) =
        P_bit.weight true * ((F_det.card : ℝ) * μ_E) := by
      intro Y_rem
      dsimp only [h₂]
      have hb_eval : ∀ b : Bool,
          P_suf.expect (fun wsuf => P_st.expect (fun st =>
            let mb := (ePad.symm (wpre, b, wsuf), st)
            if (localWord D (overrideY U' Y_bg' Y_rem) mb)[t]? = some true then
              ((F_sub (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' Y_rem))
                (localWord D (overrideY U' Y_bg' Y_rem) mb) t).card : ℝ)
            else 0)) = if b = true then (F_det.card : ℝ) else 0 := by
        intro b
        have hget : ∀ wsuf st,
            (localWord D (overrideY U' Y_bg' Y_rem) (ePad.symm (wpre, b, wsuf), st))[t]? = some b := by
          intro wsuf st
          rw [hword_parts, List.getElem?_append_right (by simp)]
          simp
        simp_rw [hget, hF_eq]
        by_cases hb : b = true
        · simp [hb, FinProb.expect_const]
        · simp [hb, FinProb.expect_const]
      simp_rw [hb_eval]
      unfold FinProb.expect
      simp [Fintype.sum_bool]
      ring
    simp_rw [h2eq]
    exact P_Y.expect_const _
  rw [hRHS]
  -- Now evaluate LHS: swap `P_bit` outside, split `Y_rem` into `U1 \ U'` and `∉ U1`
  set U1 : Finset (Fin n) := U' ∪ S'.filter (fun v => D.χ₀ v = false)
  have hU'_sub : U' ⊆ U1 := Finset.subset_union_left
  have hU1_old : D.U_old ⊆ U1 := Finset.Subset.trans hU' hU'_sub
  obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
    pi_uniform_split_pred (α := {v : D.R_fresh // v.1 ∉ U'}) (n := n) (fun v => v.1.1 ∈ U1)
  let P_d := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U'} // v.1.1 ∈ U1} =>
    FinProb.uniform (Ω := Fin n))
  let P_r := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U'} // v.1.1 ∉ U1} =>
    FinProb.uniform (Ω := Fin n))
  let eRest : {v : {v : D.R_fresh // v.1 ∉ U'} // v.1.1 ∉ U1} ≃ {v : D.R_fresh // v.1 ∉ U1} :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, fun h => x.2 (hU'_sub h)⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eFun : ({v : {v : D.R_fresh // v.1 ∉ U'} // v.1.1 ∉ U1} → Fin n) ≃
      ({v : D.R_fresh // v.1 ∉ U1} → Fin n) :=
    Equiv.arrowCongr eRest (Equiv.refl (Fin n))
  have hreidx_Y : ∀ F : ({v : D.R_fresh // v.1 ∉ U'} → Fin n) → ℝ,
      P_Y.expect F = P_d.expect (fun yd => P_r.expect (fun yr => F (eU.symm (yd, yr)))) := by
    intro F; unfold FinProb.expect; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eU.injective h)
      (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
    intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
  -- Evaluate `h₁` at `b = true` and `b = false`
  have h1_eval : ∀ Y_rem, h₁ S' U' (overrideY U' Y_bg' Y_rem) =
      P_bit.weight true * P_suf.expect (fun wsuf => P_st.expect (fun st =>
        let Y := overrideY U' Y_bg' Y_rem
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn (ePad.symm (wpre, true, wsuf)))
        ∑ v ∈ F_det,
          if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
          then (1 : ℝ) else 0)) := by
    intro Y_rem
    dsimp only [h₁]
    have hbool : ∀ f : Bool → ℝ, P_bit.expect f = P_bit.weight true * f true + P_bit.weight false * f false := by
      intro f; unfold FinProb.expect; exact Fintype.sum_bool _
    rw [hbool]
    have hfalse : P_suf.expect (fun wsuf => P_st.expect (fun st =>
        let mb := (ePad.symm (wpre, false, wsuf), st)
        if (localWord D (overrideY U' Y_bg' Y_rem) mb)[t]? = some true then
          (((F_sub (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' Y_rem))
            (localWord D (overrideY U' Y_bg' Y_rem) mb) t).filter (fun v =>
            E (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' Y_rem) true v)
              (((localWord D (overrideY U' Y_bg' Y_rem) mb).drop (t + 1)).take d))).card : ℝ)
        else 0)) = 0 := by
      have hget : ∀ wsuf st,
          (localWord D (overrideY U' Y_bg' Y_rem) (ePad.symm (wpre, false, wsuf), st))[t]? = some false := by
        intro wsuf st
        rw [hword_parts, List.getElem?_append_right (by simp)]; simp
      simp_rw [hget]; simp [FinProb.expect_const]
    rw [hfalse, mul_zero, add_zero]
    apply congrArg (P_bit.weight true * ·)
    apply congrArg P_suf.expect; funext wsuf
    apply congrArg P_st.expect; funext st
    have hget : (localWord D (overrideY U' Y_bg' Y_rem) (ePad.symm (wpre, true, wsuf), st))[t]? = some true := by
      rw [hword_parts, List.getElem?_append_right (by simp)]; simp
    have hdrop : (localWord D (overrideY U' Y_bg' Y_rem) (ePad.symm (wpre, true, wsuf), st)).drop (t + 1) =
        List.ofFn wsuf ++
          (stepsRun D (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' Y_rem)) (B_macro n) st
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' Y_rem)) D.χ₀ D.S₀ D.U_old
              (List.ofFn (ePad.symm (wpre, true, wsuf)))).1
            (detRun (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' Y_rem)) D.χ₀ D.S₀ D.U_old
              (List.ofFn (ePad.symm (wpre, true, wsuf)))).2).2.2.1 := by
      rw [hword_parts, List.drop_append, List.drop_of_length_le (by simp)]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.nil_append, List.drop_succ_cons,
        List.drop_zero]
    rw [hget, if_pos rfl, hF_eq, hdrop]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [h1_eval]
  rw [FinProb.expect_const_mul]
  congr 1
  rw [hreidx_Y]
  -- Swap `P_suf` inside `P_d` and evaluate `P_r` + `P_st` via `detRun_stepsRun_expect_append_take`
  have hv_props : ∀ v ∈ F_det, v ∈ D.R_fresh ∧ v ∉ U' ∧ v ∈ U1 := by
    intro v hv
    have hf := hF_sub hv
    simp only [freshRedSet, Finset.mem_filter] at hf
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hU' hu)⟩,
      hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
  have hinner_d : ∀ yd, P_r.expect (fun yr => P_suf.expect (fun wsuf => P_st.expect (fun st =>
      let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn (ePad.symm (wpre, true, wsuf)))
      ∑ v ∈ F_det,
        if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
        then (1 : ℝ) else 0))) =
      ∑ v ∈ F_det,
        (if hv : v ∈ F_det then
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
            if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩) (List.ofFn u)
            then (1 : ℝ) else 0)
        else 0) := by
    intro yd
    let Y_bg1 : D.R_fresh → Fin n := fun v =>
      if hv : v.1 ∉ U' then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg' v else Y_bg' v
    have hY_eq : ∀ yr, overrideY U' Y_bg' (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
      intro yr; funext v
      by_cases hv : v.1 ∉ U'
      · by_cases hv' : v.1 ∈ U1
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
          exact heU1 yd yr ⟨v, hv⟩ hv'
        · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
            Equiv.coe_fn_mk, eRest]
          exact heU2 yd yr ⟨v, hv⟩ hv'
      · have hv' : v.1 ∈ U1 := hU'_sub (not_not.mp hv)
        simp [overrideY, hv, hv', Y_bg1]
    have hS1_eq : ∀ yr, S'.image (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' (eU.symm (yd, yr))) true) =
        S'.image (patchDFA D.A₀ D.R_fresh Y_bg1 true) := by
      intro yr; apply Finset.image_congr; intro x hx
      rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
      split_ifs with hxR
      · have hxU1 : x ∈ U1 :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
        simp [overrideY, hxU1]
      · rfl
    have hr_pad_eq : ∀ yr wsuf,
        detRun (patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' (eU.symm (yd, yr)))) D.χ₀ D.S₀ D.U_old
          (List.ofFn (ePad.symm (wpre, true, wsuf))) =
        detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
          (S'.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn wsuf) := by
      intro yr wsuf
      have hpad := hePad_ofFn (ePad.symm (wpre, true, wsuf))
      rw [ePad.apply_symm_apply] at hpad
      rw [hpad, detRun_append, hdet_ov (eU.symm (yd, yr))]
      simp only [detRun, ↓reduceIte]
      rw [hS1_eq yr, hY_eq yr]
    have hAv_eq : ∀ yr v (hv : v ∈ F_det),
        patchDFA D.A₀ D.R_fresh (overrideY U' Y_bg' (eU.symm (yd, yr))) true v =
        yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩ := by
      intro yr v hv
      simp only [patchDFA, Bool.true_eq_false, ↓reduceIte, (hv_props v hv).1, ↓reduceDIte,
        overrideY, (hv_props v hv).2.1]
      exact heU1 yd yr ⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩ (hv_props v hv).2.2
    -- Swap `P_r`, `P_suf`, `P_st` with `∑ v ∈ F_det`
    have hswap1 : ∀ yr, P_suf.expect (fun wsuf => P_st.expect (fun st =>
        let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn (ePad.symm (wpre, true, wsuf)))
        ∑ v ∈ F_det,
          if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
          then (1 : ℝ) else 0)) =
        ∑ v ∈ F_det, P_suf.expect (fun wsuf => P_st.expect (fun st =>
          let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
          let A := patchDFA D.A₀ D.R_fresh Y
          let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn (ePad.symm (wpre, true, wsuf)))
          if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
          then (1 : ℝ) else 0)) := by
      intro yr
      rw [← FinProb.expect_sum]
      congr 1; funext wsuf
      rw [← FinProb.expect_sum]
    simp_rw [hswap1]
    rw [FinProb.expect_sum]
    apply Finset.sum_congr rfl; intro v hv
    rw [dif_pos hv]
    -- Swap `P_r` and `P_suf`
    have hswap_rs : P_r.expect (fun yr => P_suf.expect (fun wsuf => P_st.expect (fun st =>
        let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn (ePad.symm (wpre, true, wsuf)))
        if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
        then (1 : ℝ) else 0))) =
        P_suf.expect (fun wsuf => P_r.expect (fun yr => P_st.expect (fun st =>
          let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
          let r := detRun A D.χ₀ (S'.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn wsuf)
          if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
              ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r.1 r.2).2.2.1).take d)
          then (1 : ℝ) else 0))) := by
      have hcongr : ∀ yr wsuf st,
          (let Y := overrideY U' Y_bg' (eU.symm (yd, yr))
           let A := patchDFA D.A₀ D.R_fresh Y
           let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn (ePad.symm (wpre, true, wsuf)))
           if E (A true v) ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r_pad.1 r_pad.2).2.2.1).take d)
           then (1 : ℝ) else 0) =
          (let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
           let r := detRun A D.χ₀ (S'.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn wsuf)
           if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
               ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r.1 r.2).2.2.1).take d)
           then (1 : ℝ) else 0) := by
        intro yr wsuf st; dsimp only; rw [hAv_eq yr v hv, hr_pad_eq yr wsuf, hY_eq yr]
      simp_rw [hcongr]
      unfold FinProb.expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro wsuf _; apply Finset.sum_congr rfl; intro yr _; ring
    rw [hswap_rs]
    have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U'} // v.1.1 ∉ U1} =
        Fintype.card {v : D.R_fresh // v.1 ∉ U1} := Fintype.card_congr eRest
    have hPr_eq : ∀ F : ({v : D.R_fresh // v.1 ∉ U1} → Fin n) → ℝ,
        P_r.expect (fun yr => F (eFun yr)) =
        (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))).expect F := by
      intro F; unfold FinProb.expect
      refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eFun.injective h)
        (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
      intro yr _; congr 1
      simp [P_r, FinProb.pi, FinProb.uniform, hcard_eq]
    have hwsuf_eval : ∀ wsuf : Fin (L_macro n - t - 1) → Bool,
        P_r.expect (fun yr => P_st.expect (fun st =>
          let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))
          let r := detRun A D.χ₀ (S'.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn wsuf)
          if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
              ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r.1 r.2).2.2.1).take d)
          then (1 : ℝ) else 0)) =
        tailExpect E d (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
          (List.ofFn wsuf) := by
      intro wsuf
      rw [hPr_eq (fun y' => P_st.expect (fun st =>
        let A := patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 y')
        let r := detRun A D.χ₀ (S'.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn wsuf)
        if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
            ((List.ofFn wsuf ++ (stepsRun D A (B_macro n) st r.1 r.2).2.2.1).take d)
        then (1 : ℝ) else 0))]
      apply detRun_stepsRun_expect_append_take hadm D (B_macro n) (List.ofFn wsuf)
        (S'.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 Y_bg1 hU1_old d
      · simp only [List.length_ofFn, ← hLm]
        have hLdef : macroBlockLen n δ₀ em = Lm + B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) := by
          unfold macroBlockLen; rw [hLm]
        omega
    simp_rw [hwsuf_eval]
    exact wordDist_expect_tailExpect E d (L_macro n - t - 1) _
  simp_rw [hinner_d]
  rw [FinProb.expect_sum]
  trans (∑ v ∈ F_det, μ_E)
  · apply Finset.sum_congr rfl; intro v hv
    simp only [hv, ↓reduceDIte]
    let idx : {v : {v : D.R_fresh // v.1 ∉ U'} // v.1.1 ∈ U1} :=
      ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩
    exact pi_uniform_expect_coord idx
      (fun y => (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect
        (fun u => if E y (List.ofFn u) then (1 : ℝ) else 0))
  · rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Section 3: Step-Prefix Peeling, `qMiss` Ratios & Hit/Non-Hit Step Domination -/

end SzykulaAvgReset

namespace SzykulaAvgReset.Step2

open Finset BigOperators


/-- Peeling `k` steps of `stepsRun` while tracking the accumulated prefix word `w_acc` and
deterministic state invariant `detRun ... w_acc = (S, U)`. -/
lemma stepsRun_expect_le_inv {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (S₀ U₀ : Finset (Fin n)) (w_len : ℕ)
    (h₁ h₂ : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) → ℝ)
    (hbase : ∀ (S' U' : Finset (Fin n)) (w_pre' : List Bool) (Y_bg' : D.R_fresh → Fin n),
      D.U_old ⊆ U' → w_pre'.length = w_len →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg') D.χ₀ S₀ U₀ w_pre' = (S', U') →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h₁ S' U' w_pre' (overrideY U' Y_bg' Y_rem)) ≤
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U'} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h₂ S' U' w_pre' (overrideY U' Y_bg' Y_rem))) :
    ∀ (k : ℕ) (S U : Finset (Fin n)) (w_acc : List Bool) (Y_bg : D.R_fresh → Fin n),
      D.U_old ⊆ U →
      w_acc.length + k * (1 + dEpoch n δ₀ (m.1 + 1)) = w_len →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg) D.χ₀ S₀ U₀ w_acc = (S, U) →
      let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
      let P_st := FinProb.pi (fun _ : Fin k => stepAuxProb n δ₀ (m.1 + 1))
      P_Y.expect (fun Y_rem => P_st.expect (fun st =>
        let Y := overrideY U Y_bg Y_rem
        let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k st S U
        h₁ r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) ≤
      P_Y.expect (fun Y_rem => P_st.expect (fun st =>
        let Y := overrideY U Y_bg Y_rem
        let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k st S U
        h₂ r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) := by
  classical
  set em := m.1 + 1
  set dm := dEpoch n δ₀ em
  set rm := rEpoch n δ₀ em
  intro k
  induction k with
  | zero =>
      intro S U w_acc Y_bg hU hlen hacc
      dsimp only
      have hlen' : w_acc.length = w_len := by simpa using hlen
      have h1 : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
          (FinProb.pi (fun _ : Fin 0 => stepAuxProb n δ₀ em)).expect (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) 0 st S U
            h₁ r.1 r.2.1 (w_acc ++ r.2.2.1) Y) = h₁ S U w_acc (overrideY U Y_bg Y_rem) := by
        intro Y_rem; dsimp only [stepsRun]; rw [List.append_nil]; exact FinProb.expect_const _ _
      have h2 : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
          (FinProb.pi (fun _ : Fin 0 => stepAuxProb n δ₀ em)).expect (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) 0 st S U
            h₂ r.1 r.2.1 (w_acc ++ r.2.2.1) Y) = h₂ S U w_acc (overrideY U Y_bg Y_rem) := by
        intro Y_rem; dsimp only [stepsRun]; rw [List.append_nil]; exact FinProb.expect_const _ _
      rw [show (fun Y_rem => (FinProb.pi (fun _ : Fin 0 => stepAuxProb n δ₀ em)).expect (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) 0 st S U
            h₁ r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) = (fun Y_rem => h₁ S U w_acc (overrideY U Y_bg Y_rem))
            from funext h1,
          show (fun Y_rem => (FinProb.pi (fun _ : Fin 0 => stepAuxProb n δ₀ em)).expect (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) 0 st S U
            h₂ r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) = (fun Y_rem => h₂ S U w_acc (overrideY U Y_bg Y_rem))
            from funext h2]
      exact hbase S U w_acc Y_bg hU hlen' hacc
  | succ k ih =>
      intro S U w_acc Y_bg hU hlen hacc
      dsimp only
      let P_Y := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U} => FinProb.uniform (Ω := Fin n))
      let P_sa := stepAuxProb n δ₀ em
      let P_sr := FinProb.pi (fun _ : Fin k => stepAuxProb n δ₀ em)
      let eSt : (Fin (k + 1) → StepAux n δ₀ em) ≃ StepAux n δ₀ em × (Fin k → StepAux n δ₀ em) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p i => Fin.cases p.1 p.2 i
          left_inv := fun f => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
      have heSt_w : ∀ f, (FinProb.pi (fun _ : Fin (k + 1) => P_sa)).weight f =
          P_sa.weight (eSt f).1 * P_sr.weight (eSt f).2 := by
        intro f; dsimp only [FinProb.pi, P_sa, P_sr, eSt, Equiv.coe_fn_mk]; exact Fin.prod_univ_succ _
      -- Reindex `P_Y, P_st` into `P_sa, P_Y, P_sr`
      have hreidx : ∀ G : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) → ℝ,
          P_Y.expect (fun Y_rem => (FinProb.pi (fun _ : Fin (k + 1) => P_sa)).expect (fun st =>
            let Y := overrideY U Y_bg Y_rem
            let r := stepsRun D (patchDFA D.A₀ D.R_fresh Y) (k + 1) st S U
            G r.1 r.2.1 (w_acc ++ r.2.2.1) Y)) =
          P_sa.expect (fun sa0 => P_Y.expect (fun Y_rem => P_sr.expect (fun sr =>
            let Y := overrideY U Y_bg Y_rem
            let A := patchDFA D.A₀ D.R_fresh Y
            let res1 := localOneStep D A sa0 S U
            let res2 := stepsRun D A k sr res1.1 res1.2.1
            G res2.1 res2.2.1 ((w_acc ++ (sa0.1 :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y))) := by
        intro G
        unfold FinProb.expect
        simp_rw [Finset.mul_sum]
        trans (∑ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
            ∑ sa0 : StepAux n δ₀ em, ∑ sr : Fin k → StepAux n δ₀ em,
              P_Y.weight Y_rem * (P_sa.weight sa0 * P_sr.weight sr) *
                (let Y := overrideY U Y_bg Y_rem
                 let A := patchDFA D.A₀ D.R_fresh Y
                 let res1 := localOneStep D A sa0 S U
                 let res2 := stepsRun D A k sr res1.1 res1.2.1
                 G res2.1 res2.2.1 ((w_acc ++ (sa0.1 :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y))
        · apply Finset.sum_congr rfl; intro Y_rem _
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => eSt f)
            (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => eSt.injective h)
            (fun p _ => ⟨eSt.symm p, Finset.mem_univ _, eSt.apply_symm_apply p⟩) ?_
          intro f _
          rw [heSt_w f]
          dsimp only [stepsRun, eSt, Equiv.coe_fn_mk]
          rw [List.append_assoc]; ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro sa0 _
          apply Finset.sum_congr rfl; intro Y_rem _
          apply Finset.sum_congr rfl; intro sr _
          ring
      change P_Y.expect _ ≤ P_Y.expect _
      rw [hreidx h₁, hreidx h₂]
      apply FinProb.expect_mono; intro sa0
      -- Case split on `sa0.1`
      cases hc : sa0.1
      · -- `sa0.1 = false`: `localOneStep` uses `sa0.2.1` independently of `Y_rem`
        have hres1 : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U} → Fin n,
            let A := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)
            (localOneStep D A sa0 S U).2.2.1 = sa0.2.1 ∧
            ((localOneStep D A sa0 S U).1, (localOneStep D A sa0 S U).2.1) =
              detRun A D.χ₀ (S.image (D.A₀ false)) U (List.ofFn sa0.2.1) := by
          intro Y_rem
          have hnotg : ¬ (goodBlueEvent n (D_max n δ₀) (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ ∧
              sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ (freshRedSet D.χ₀ S U).card ∧ sa0.1 = true) := by
            simp [hc]
          have h1 : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) sa0 S U).2.2.1 = sa0.2.1 := by
            unfold localOneStep; dsimp only; rw [dif_neg hnotg]
          have hdet := (localOneStep_winners_spec D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) sa0 S U hU).1
          refine ⟨h1, ?_⟩
          rw [hdet, h1, hc]
          simp only [detRun, Bool.false_eq_true, ↓reduceIte]
          rfl
        have hrew : ∀ (G : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) → ℝ) Y_rem,
            P_sr.expect (fun sr =>
              let Y := overrideY U Y_bg Y_rem
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A k sr res1.1 res1.2.1
              G res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y) =
            let Y := overrideY U Y_bg Y_rem
            let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ (S.image (D.A₀ false)) U (List.ofFn sa0.2.1)
            P_sr.expect (fun sr =>
              let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr r.1 r.2
              G res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn sa0.2.1)) ++ res2.2.2.1) Y) := by
          intro G Y_rem
          obtain ⟨hu1, hd1⟩ := hres1 Y_rem
          have hS1 : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) sa0 S U).1 =
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ (S.image (D.A₀ false)) U (List.ofFn sa0.2.1)).1 :=
            congrArg Prod.fst hd1
          have hU1 : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) sa0 S U).2.1 =
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg Y_rem)) D.χ₀ (S.image (D.A₀ false)) U (List.ofFn sa0.2.1)).2 :=
            congrArg Prod.snd hd1
          dsimp only
          apply congrArg P_sr.expect; funext sr
          rw [hu1, hS1, hU1]
        rw [show (fun Y_rem => P_sr.expect (fun sr =>
              let Y := overrideY U Y_bg Y_rem
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A k sr res1.1 res1.2.1
              h₁ res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y)) = _ from funext (hrew h₁),
            show (fun Y_rem => P_sr.expect (fun sr =>
              let Y := overrideY U Y_bg Y_rem
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A k sr res1.1 res1.2.1
              h₂ res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y)) = _ from funext (hrew h₂)]
        have hacc1 : detRun (patchDFA D.A₀ D.R_fresh Y_bg) D.χ₀ S₀ U₀ (w_acc ++ [false]) =
            (S.image (D.A₀ false), U) := by
          rw [detRun_append, hacc]; rfl
        have hwt : (w_acc ++ [false]) ++ List.ofFn sa0.2.1 = w_acc ++ (false :: List.ofFn sa0.2.1) := by
          simp [List.append_assoc]
        refine detRun_expect_le_inv D S₀ U₀ (w_acc ++ (false :: List.ofFn sa0.2.1))
          (fun S' U' Y => P_sr.expect (fun sr =>
            let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr S' U'
            h₁ res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn sa0.2.1)) ++ res2.2.2.1) Y))
          (fun S' U' Y => P_sr.expect (fun sr =>
            let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr S' U'
            h₂ res2.1 res2.2.1 ((w_acc ++ (false :: List.ofFn sa0.2.1)) ++ res2.2.2.1) Y))
          ?_ (w_acc ++ [false]) (List.ofFn sa0.2.1) (S.image (D.A₀ false)) U Y_bg hwt hU hacc1
        intro S' U' Y_bg' hU' hdet'
        exact ih S' U' (w_acc ++ (false :: List.ofFn sa0.2.1)) Y_bg' hU'
          (by
            simp only [List.length_append, List.length_cons, List.length_ofFn, dm, em]
            rw [add_mul, one_mul] at hlen; omega) hdet'
      · -- `sa0.1 = true`: split `Y_rem` on `∉ U` into `U1 \ U` and `∉ U1`
        set U1 : Finset (Fin n) := U ∪ S.filter (fun v => D.χ₀ v = false)
        have hU_sub : U ⊆ U1 := Finset.subset_union_left
        have hU1_old : D.U_old ⊆ U1 := Finset.Subset.trans hU hU_sub
        obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
          pi_uniform_split_pred (α := {v : D.R_fresh // v.1 ∉ U}) (n := n) (fun v => v.1.1 ∈ U1)
        let P_d := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∈ U1} =>
          FinProb.uniform (Ω := Fin n))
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
        have hreidx_Y : ∀ F : ({v : D.R_fresh // v.1 ∉ U} → Fin n) → ℝ,
            P_Y.expect F = P_d.expect (fun yd => P_r.expect (fun yr => F (eU.symm (yd, yr)))) := by
          intro F; unfold FinProb.expect; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
          refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eU.injective h)
            (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
          intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
        rw [hreidx_Y, hreidx_Y]
        apply FinProb.expect_mono; intro yd
        let Y_bg1 : D.R_fresh → Fin n := fun v =>
          if hv : v.1 ∉ U then if hv' : v.1 ∈ U1 then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg v else Y_bg v
        have hY_eq : ∀ yr, overrideY U Y_bg (eU.symm (yd, yr)) = overrideY U1 Y_bg1 (eFun yr) := by
          intro yr; funext v
          by_cases hv : v.1 ∉ U
          · by_cases hv' : v.1 ∈ U1
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg1]
              exact heU1 yd yr ⟨v, hv⟩ hv'
            · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
                Equiv.coe_fn_mk, eRest]
              exact heU2 yd yr ⟨v, hv⟩ hv'
          · have hv' : v.1 ∈ U1 := hU_sub (not_not.mp hv)
            simp [overrideY, hv, hv', Y_bg1]
        have hS1_eq : ∀ yr, S.image (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr))) true) =
            S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true) := by
          intro yr; apply Finset.image_congr; intro x hx
          rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hxR
          · have hxU1 : x ∈ U1 :=
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
            simp [overrideY, hxU1]
          · rfl
        -- `u_chosen` depends only on `(sa0, yd)`!
        let u_chosen : Fin dm → Bool :=
          (localOneStep D (patchDFA D.A₀ D.R_fresh Y_bg1) sa0 S U).2.2.1
        have hu_eq : ∀ yr,
            (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) sa0 S U).2.2.1 =
              u_chosen := by
          intro yr
          set A1 := patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))
          set A2 := patchDFA D.A₀ D.R_fresh Y_bg1
          have hbo1 : blueObs A1 D.χ₀ = blueObs D.A₀ D.χ₀ := patchDFA_blueObs D _
          have hbo2 : blueObs A2 D.χ₀ = blueObs D.A₀ D.χ₀ := patchDFA_blueObs D _
          have hbo : blueObs A1 D.χ₀ = blueObs A2 D.χ₀ := hbo1.trans hbo2.symm
          have hbg := blueGraph_congr_blueObs hbo
          have hA_on_F : ∀ v ∈ freshRedSet D.χ₀ S U, A1 true v = A2 true v := by
            intro v hv
            simp only [freshRedSet, Finset.mem_filter] at hv
            have hvR : v ∈ D.R_fresh :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2.1, fun hu => hv.2.2 (hU hu)⟩
            have hvU1 : v ∈ U1 := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv.1, hv.2.1⟩)
            simp only [A1, A2, patchDFA, Bool.true_eq_false, ↓reduceIte, hvR, ↓reduceDIte]
            rw [hY_eq yr]
            simp [overrideY, hvU1]
          dsimp only [u_chosen, localOneStep]
          by_cases hg2 : goodBlueEvent n (D_max n δ₀) A2 D.χ₀ ∧
              sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ (freshRedSet D.χ₀ S U).card ∧ sa0.1 = true
          · have hg1 : goodBlueEvent n (D_max n δ₀) A1 D.χ₀ ∧
                sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ (freshRedSet D.χ₀ S U).card ∧ sa0.1 = true :=
              ⟨(hbg.2.2.2.2.2 (D_max n δ₀)).mpr hg2.1, hg2.2⟩
            rw [dif_pos hg1, dif_pos hg2]
            have hY'eq : (fun i : Fin rm => A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i)) =
                (fun i : Fin rm => A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i)) :=
              funext fun i => hA_on_F _ (firstKFinset_mem _ _ _ i)
            have hY'pt : ∀ i, A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i) =
                A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i) := fun i => congrFun hY'eq i
            have hpred : (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                ((A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i) <
                    A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j) ∧
                  (A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i),
                   A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j)) ∈ minLexCell A1 D.χ₀ u) ∨
                 (A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j) <
                    A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i) ∧
                  (A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j),
                   A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i)) ∈ minLexCell A1 D.χ₀ u))) =
                (fun u : Fin dm → Bool => ∃ i j : Fin rm, i < j ∧
                ((A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i) <
                    A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 j) ∧
                  (A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i),
                   A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 j)) ∈ minLexCell A2 D.χ₀ u) ∨
                 (A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 j) <
                    A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i) ∧
                  (A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 j),
                   A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i)) ∈ minLexCell A2 D.χ₀ u))) := by
              funext u; exact propext (by simp_rw [hY'pt, hbg.2.2.2.1])
            have hmc : mergePairCount A1 D.χ₀ dm (fun i => A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i)) =
                mergePairCount A2 D.χ₀ dm (fun i => A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i)) := by
              rw [hY'eq, hbg.2.2.2.2.1]
            by_cases hh2 : mergePairCount A2 D.χ₀ dm (fun i => A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i)) = 1 ∧
                ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                  ((A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i) <
                      A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 j) ∧
                    (A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i),
                     A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 j)) ∈ minLexCell A2 D.χ₀ u) ∨
                   (A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 j) <
                      A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i) ∧
                    (A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 j),
                     A2 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg2.2.2.1 i)) ∈ minLexCell A2 D.χ₀ u))
            · have hh1 : mergePairCount A1 D.χ₀ dm (fun i => A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i)) = 1 ∧
                  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                    ((A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i) <
                        A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j) ∧
                      (A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i),
                       A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j)) ∈ minLexCell A1 D.χ₀ u) ∨
                     (A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j) <
                        A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i) ∧
                      (A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j),
                       A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i)) ∈ minLexCell A1 D.χ₀ u)) :=
                ⟨hmc.trans hh2.1, by rw [hpred]; exact hh2.2⟩
              rw [dif_pos hh1, dif_pos hh2]
              have hcc : ∀ (P₁ P₂ : (Fin dm → Bool) → Prop) (hP : P₁ = P₂)
                  (h₁ : ∃ u, P₁ u) (h₂ : ∃ u, P₂ u), Classical.choose h₁ = Classical.choose h₂ := by
                intro P₁ P₂ hP _ _; subst hP; rfl
              exact hcc _ _ hpred hh1.2 hh2.2
            · have hh1 : ¬ (mergePairCount A1 D.χ₀ dm (fun i => A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i)) = 1 ∧
                  ∃ u : Fin dm → Bool, ∃ i j : Fin rm, i < j ∧
                    ((A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i) <
                        A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j) ∧
                      (A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i),
                       A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j)) ∈ minLexCell A1 D.χ₀ u) ∨
                     (A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j) <
                        A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i) ∧
                      (A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 j),
                       A1 true (firstKFinset (freshRedSet D.χ₀ S U) rm hg1.2.2.1 i)) ∈ minLexCell A1 D.χ₀ u))) := by
                rintro ⟨h1, h2⟩; exact hh2 ⟨hmc.symm.trans h1, by rw [← hpred]; exact h2⟩
              rw [dif_neg hh1, dif_neg hh2, hbo]
          · have hg1 : ¬ (goodBlueEvent n (D_max n δ₀) A1 D.χ₀ ∧
                sEpoch n δ₀ em < (S.card : ℝ) ∧ rm ≤ (freshRedSet D.χ₀ S U).card ∧ sa0.1 = true) :=
              fun h => hg2 ⟨(hbg.2.2.2.2.2 (D_max n δ₀)).mp h.1, h.2⟩
            rw [dif_neg hg1, dif_neg hg2]
        have hrew : ∀ (G : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) → ℝ) yr,
            P_sr.expect (fun sr =>
              let Y := overrideY U Y_bg (eU.symm (yd, yr))
              let A := patchDFA D.A₀ D.R_fresh Y
              let res1 := localOneStep D A sa0 S U
              let res2 := stepsRun D A k sr res1.1 res1.2.1
              G res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y) =
            let Y := overrideY U1 Y_bg1 (eFun yr)
            let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
              (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)
            P_sr.expect (fun sr =>
              let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr r.1 r.2
              G res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y) := by
          intro G yr
          have hdet := (localOneStep_winners_spec D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) sa0 S U hU).1
          rw [hu_eq yr, hc] at hdet
          simp only [detRun, ↓reduceIte] at hdet
          rw [hS1_eq yr] at hdet
          conv_rhs at hdet => rw [hY_eq yr]
          have hS1' : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) sa0 S U).1 =
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)).1 :=
            congrArg Prod.fst hdet
          have hU1' : (localOneStep D (patchDFA D.A₀ D.R_fresh (overrideY U Y_bg (eU.symm (yd, yr)))) sa0 S U).2.1 =
              (detRun (patchDFA D.A₀ D.R_fresh (overrideY U1 Y_bg1 (eFun yr))) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)).2 :=
            congrArg Prod.snd hdet
          dsimp only
          apply congrArg P_sr.expect; funext sr
          rw [hu_eq yr, hS1', hU1', hY_eq yr]
        have hL_eq : P_r.expect (fun yr => P_sr.expect (fun sr =>
            let Y := overrideY U Y_bg (eU.symm (yd, yr))
            let A := patchDFA D.A₀ D.R_fresh Y
            let res1 := localOneStep D A sa0 S U
            let res2 := stepsRun D A k sr res1.1 res1.2.1
            h₁ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y)) =
            P_r.expect (fun yr =>
              let Y := overrideY U1 Y_bg1 (eFun yr)
              let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)
              P_sr.expect (fun sr =>
                let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr r.1 r.2
                h₁ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y)) :=
          congrArg P_r.expect (funext (hrew h₁))
        have hR_eq : P_r.expect (fun yr => P_sr.expect (fun sr =>
            let Y := overrideY U Y_bg (eU.symm (yd, yr))
            let A := patchDFA D.A₀ D.R_fresh Y
            let res1 := localOneStep D A sa0 S U
            let res2 := stepsRun D A k sr res1.1 res1.2.1
            h₂ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn res1.2.2.1)) ++ res2.2.2.1) Y)) =
            P_r.expect (fun yr =>
              let Y := overrideY U1 Y_bg1 (eFun yr)
              let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)
              P_sr.expect (fun sr =>
                let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr r.1 r.2
                h₂ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y)) :=
          congrArg P_r.expect (funext (hrew h₂))
        rw [hL_eq, hR_eq]
        have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U} // v.1.1 ∉ U1} =
            Fintype.card {v : D.R_fresh // v.1 ∉ U1} := Fintype.card_congr eRest
        have hPr_eq : ∀ F : ({v : D.R_fresh // v.1 ∉ U1} → Fin n) → ℝ,
            P_r.expect (fun yr => F (eFun yr)) =
            (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))).expect F := by
          intro F; unfold FinProb.expect
          refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eFun.injective h)
            (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
          intro yr _; congr 1
          simp only [P_r, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, hcard_eq]
        rw [hPr_eq (fun y' => let Y := overrideY U1 Y_bg1 y'
              let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)
              P_sr.expect (fun sr =>
                let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr r.1 r.2
                h₁ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y)),
            hPr_eq (fun y' => let Y := overrideY U1 Y_bg1 y'
              let r := detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀
                (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 (List.ofFn u_chosen)
              P_sr.expect (fun sr =>
                let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr r.1 r.2
                h₂ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y))]
        have hacc1 : detRun (patchDFA D.A₀ D.R_fresh Y_bg1) D.χ₀ S₀ U₀ (w_acc ++ [true]) =
            (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true), U1) := by
          rw [detRun_append]
          have hpre : detRun (patchDFA D.A₀ D.R_fresh Y_bg1) D.χ₀ S₀ U₀ w_acc = (S, U) := by
            rw [← hacc]
            exact detRun_congr_on_U_end
              (A₁ := patchDFA D.A₀ D.R_fresh Y_bg1) (A₂ := patchDFA D.A₀ D.R_fresh Y_bg)
              (funext fun _ => rfl)
              (fun v hv => by
                have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
                simp [patchDFA, hnotR])
              S₀ U₀ w_acc
              (fun v hv => by
                rw [hacc] at hv
                simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
                split_ifs with hvR
                · simp [Y_bg1, hv]
                · rfl)
          rw [hpre]; rfl
        have hwt : (w_acc ++ [true]) ++ List.ofFn u_chosen = w_acc ++ (true :: List.ofFn u_chosen) := by
          simp [List.append_assoc]
        refine detRun_expect_le_inv D S₀ U₀ (w_acc ++ (true :: List.ofFn u_chosen))
          (fun S' U' Y => P_sr.expect (fun sr =>
            let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr S' U'
            h₁ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y))
          (fun S' U' Y => P_sr.expect (fun sr =>
            let res2 := stepsRun D (patchDFA D.A₀ D.R_fresh Y) k sr S' U'
            h₂ res2.1 res2.2.1 ((w_acc ++ (true :: List.ofFn u_chosen)) ++ res2.2.2.1) Y))
          ?_ (w_acc ++ [true]) (List.ofFn u_chosen)
          (S.image (patchDFA D.A₀ D.R_fresh Y_bg1 true)) U1 Y_bg1 hwt hU1_old hacc1
        intro S' U' Y_bg' hU' hdet'
        exact ih S' U' (w_acc ++ (true :: List.ofFn u_chosen)) Y_bg' hU'
          (by
            simp only [List.length_append, List.length_cons, List.length_ofFn, dm, em]
            rw [add_mul, one_mul] at hlen; omega) hdet'

/-- Split `Fin N → StepAux` at index `k < N` into `(Fin k → StepAux) × StepAux × (Fin (N - k - 1) → StepAux)`
preserving `FinProb.pi` weights. -/
lemma stepAux_split_at {n : ℕ} [NeZero n] {δ₀ : ℝ} {em N k : ℕ} (hk : k < N) :
    ∃ e : (Fin N → StepAux n δ₀ em) ≃
        (Fin k → StepAux n δ₀ em) × StepAux n δ₀ em × (Fin (N - k - 1) → StepAux n δ₀ em),
      (∀ f i, (e f).1 i = f ⟨i.1, Nat.lt_trans i.isLt hk⟩) ∧
      (∀ f, (e f).2.1 = f ⟨k, hk⟩) ∧
      (∀ f j, (e f).2.2 j = f ⟨k + 1 + j.1, by omega⟩) ∧
      (∀ f, (FinProb.pi (fun _ : Fin N => stepAuxProb n δ₀ em)).weight f =
        (FinProb.pi (fun _ : Fin k => stepAuxProb n δ₀ em)).weight (e f).1 *
        ((stepAuxProb n δ₀ em).weight (e f).2.1 *
         (FinProb.pi (fun _ : Fin (N - k - 1) => stepAuxProb n δ₀ em)).weight (e f).2.2)) := by
  let e : (Fin N → StepAux n δ₀ em) ≃
      (Fin k → StepAux n δ₀ em) × StepAux n δ₀ em × (Fin (N - k - 1) → StepAux n δ₀ em) :=
    { toFun := fun f => (fun i => f ⟨i.1, Nat.lt_trans i.isLt hk⟩,
                         f ⟨k, hk⟩,
                         fun j => f ⟨k + 1 + j.1, by omega⟩)
      invFun := fun p i =>
        if h1 : i.1 < k then p.1 ⟨i.1, h1⟩
        else if h2 : i.1 = k then p.2.1
        else p.2.2 ⟨i.1 - (k + 1), by omega⟩
      left_inv := fun f => funext fun i => by
        by_cases h1 : i.1 < k
        · simp [h1]
        · by_cases h2 : i.1 = k
          · dsimp only; simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact congrArg f (Fin.ext h2.symm)
          · dsimp only; simp only [h1, h2, ↓reduceDIte]; exact congrArg f (Fin.ext (by dsimp only; omega))
      right_inv := fun p => Prod.ext
        (funext fun i => by simp [i.isLt])
        (Prod.ext (by simp) (funext fun j => by
          have h1 : ¬ (k + 1 + j.1 < k) := by omega
          have h2 : ¬ (k + 1 + j.1 = k) := by omega
          dsimp only; simp only [h1, h2, ↓reduceDIte]
          exact congrArg p.2.2 (Fin.ext (by dsimp only; omega)))) }
  refine ⟨e, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun f => ?_⟩
  let g : Fin N → ℝ := fun i => (stepAuxProb n δ₀ em).weight (f i)
  change (∏ i : Fin N, g i) = (∏ i : Fin k, g ⟨i.1, Nat.lt_trans i.isLt hk⟩) *
    (g ⟨k, hk⟩ * ∏ j : Fin (N - k - 1), g ⟨k + 1 + j.1, by omega⟩)
  -- Split `Fin N` into `{i < k}`, `{i = k}`, `{i > k}` via `Equiv` with `Fin k ⊕ Unit ⊕ Fin (N - k - 1)`
  let eIdx : Fin N ≃ Fin k ⊕ (Unit ⊕ Fin (N - k - 1)) :=
    { toFun := fun i =>
        if h1 : i.1 < k then Sum.inl ⟨i.1, h1⟩
        else if h2 : i.1 = k then Sum.inr (Sum.inl ())
        else Sum.inr (Sum.inr ⟨i.1 - (k + 1), by omega⟩)
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.1, Nat.lt_trans i.isLt hk⟩
        | Sum.inr (Sum.inl ()) => ⟨k, hk⟩
        | Sum.inr (Sum.inr j) => ⟨k + 1 + j.1, by omega⟩
      left_inv := fun i => by
        by_cases h1 : i.1 < k
        · simp [h1]
        · by_cases h2 : i.1 = k
          · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact Fin.ext h2.symm
          · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
      right_inv := fun s => by
        rcases s with i | ⟨⟨⟩ | j⟩
        · simp [i.isLt]
        · simp
        · have h1 : ¬ (k + 1 + j.1 < k) := by omega
          have h2 : ¬ (k + 1 + j.1 = k) := by omega
          simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp only; omega)) }
  rw [← Equiv.prod_comp eIdx.symm g, Fintype.prod_sum_type]
  congr 1
  rw [Fintype.prod_sum_type, Fintype.prod_unique]
  rfl

/-- Two-sided `qMiss` bounds from `lemma6_1_merge_rate`:
`(1 - M_ub) p_α(u) ≤ qMiss u ≤ (1 - M_ub)⁻¹ p_α(u)`. -/
lemma qMiss_bounds {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) :
    (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) ≤
      qMiss D.A₀ D.χ₀ (rEpoch n δ₀ (m.1 + 1)) u ∧
    qMiss D.A₀ D.χ₀ (rEpoch n δ₀ (m.1 + 1)) u ≤
      (1 / (1 - M_ub)) * wordProbAlpha alphaTilt (List.ofFn u) := by
  have h61 := lemma6_1_merge_rate D.hblue (dEpoch_pos hadm m.isLt) (dEpoch_le_D_max hadm m.isLt)
    (le_trans (by norm_num) (rEpoch_ge_100000 hadm m.isLt)) (dEpoch_beta_bounds hadm m.isLt)
  have hM_nn : 0 ≤ totalMergeProb D.A₀ D.χ₀ (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)) := by
    unfold totalMergeProb; exact Finset.sum_nonneg fun _ _ => FinProb.prob_nonneg _ _
  have hqM_nn : 0 ≤ qMerge D.A₀ D.χ₀ (rEpoch n δ₀ (m.1 + 1)) u := FinProb.prob_nonneg _ _
  have hp_nn : 0 ≤ wordProbAlpha alphaTilt (List.ofFn u) := by
    rw [wordProbAlpha_eq_wordDist_weight]; exact FinProb.nonneg _ _
  have h1mM_pos : 0 < 1 - totalMergeProb D.A₀ D.χ₀ (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1)) := by
    linarith only [h61.2.1, M_ub_lt_one]
  have h1mMub_pos : 0 < 1 - M_ub := by linarith only [M_ub_lt_one]
  unfold qMiss
  constructor
  · rw [le_div_iff₀ h1mM_pos]
    have h1 : (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) *
        (1 - totalMergeProb D.A₀ D.χ₀ (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))) ≤
        (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) * 1 := by
      gcongr; linarith only [hM_nn]
    linarith only [h1, h61.1 u]
  · rw [div_le_iff₀ h1mM_pos]
    have h1 : wordProbAlpha alphaTilt (List.ofFn u) - qMerge D.A₀ D.χ₀ (rEpoch n δ₀ (m.1 + 1)) u ≤
        wordProbAlpha alphaTilt (List.ofFn u) := by linarith only [hqM_nn]
    have h2 : 1 / (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) * (1 - M_ub) =
        wordProbAlpha alphaTilt (List.ofFn u) := by field_simp [ne_of_gt h1mMub_pos]
    have h3 : 1 / (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) * (1 - M_ub) ≤
        1 / (1 - M_ub) * wordProbAlpha alphaTilt (List.ofFn u) *
          (1 - totalMergeProb D.A₀ D.χ₀ (dEpoch n δ₀ (m.1 + 1)) (rEpoch n δ₀ (m.1 + 1))) := by
      gcongr; linarith only [h61.2.1]
    linarith only [h1, h2, h3]

/-- Splitting `stepsRun D A (B_macro n)` at `k < B_macro n` into `(r_pre, r_k, r_suf)`. -/
lemma stepsRun_split_at_k {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : BinaryDFA n) (k : ℕ) (hk : k < B_macro n)
    (st : Fin (B_macro n) → StepAux n δ₀ (m.1 + 1)) (S U : Finset (Fin n)) :
    let r_pre := stepsRun D A k (fun i => st ⟨i.1, Nat.lt_trans i.isLt hk⟩) S U
    let sa_k := st ⟨k, hk⟩
    let r_k := localOneStep D A sa_k r_pre.1 r_pre.2.1
    let r_suf := stepsRun D A (B_macro n - k - 1) (fun j => st ⟨k + 1 + j.1, by omega⟩) r_k.1 r_k.2.1
    (stepsRun D A (B_macro n) st S U).2.2.1 =
      r_pre.2.2.1 ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1) ∧
    r_k.2.2.2 ⊆ (stepsRun D A (B_macro n) st S U).2.2.2 := by
  -- Use induction on `N := B_macro n` generalized
  have hgen : ∀ (N k : ℕ) (hk : k < N) (st : Fin N → StepAux n δ₀ (m.1 + 1)) (S U : Finset (Fin n)),
      let r_pre := stepsRun D A k (fun i => st ⟨i.1, Nat.lt_trans i.isLt hk⟩) S U
      let sa_k := st ⟨k, hk⟩
      let r_k := localOneStep D A sa_k r_pre.1 r_pre.2.1
      let r_suf := stepsRun D A (N - k - 1) (fun j => st ⟨k + 1 + j.1, by omega⟩) r_k.1 r_k.2.1
      (stepsRun D A N st S U).2.2.1 =
        r_pre.2.2.1 ++ ((sa_k.1 :: List.ofFn r_k.2.2.1) ++ r_suf.2.2.1) ∧
      r_k.2.2.2 ⊆ (stepsRun D A N st S U).2.2.2 := by
    intro N
    induction N with
    | zero => intro k hk; omega
    | succ N ih =>
        intro k hk st S U
        cases k with
        | zero =>
            dsimp only [stepsRun]
            have hsub : N + 1 - 0 - 1 = N := by omega
            have hcast : ∀ (m₁ : ℕ) (hm : m₁ = N) (f : Fin m₁ → StepAux n δ₀ (m.1 + 1))
                (S' U' : Finset (Fin n)),
                (∀ j : Fin m₁, f j = st ⟨1 + j.1, by omega⟩) →
                stepsRun D A m₁ f S' U' = stepsRun D A N (fun j => st j.succ) S' U' := by
              intro m₁ hm; subst hm; intro f S' U' hf
              have : f = fun j => st j.succ := funext fun j => (hf j).trans (congrArg st (Fin.ext (by dsimp only [Fin.succ]; omega)))
              rw [this]
            have hr := hcast (N + 1 - 0 - 1) hsub (fun j => st ⟨0 + 1 + j.1, by omega⟩)
              (localOneStep D A (st 0) S U).1 (localOneStep D A (st 0) S U).2.1 (fun j => rfl)
            have h0 : st ⟨0, hk⟩ = st 0 := rfl
            rw [h0, hr]
            exact ⟨by simp, Finset.subset_union_left⟩
        | succ k' =>
            have hk' : k' < N := by omega
            obtain ⟨ihW, ihWin⟩ := ih k' hk' (fun j => st j.succ)
              (localOneStep D A (st 0) S U).1 (localOneStep D A (st 0) S U).2.1
            dsimp only [stepsRun] at ihW ihWin ⊢
            have hsub : N + 1 - (k' + 1) - 1 = N - k' - 1 := by omega
            have hpre_eq : (fun i : Fin k' => st ⟨i.succ.1, Nat.lt_trans i.succ.isLt hk⟩) =
                (fun i : Fin k' => (fun j : Fin N => st j.succ) ⟨i.1, Nat.lt_trans i.isLt hk'⟩) := by
              funext i; rfl
            have hsak_eq : st ⟨k' + 1, hk⟩ = (fun j : Fin N => st j.succ) ⟨k', hk'⟩ := rfl
            have hsuf_eq : ∀ S' U',
                stepsRun D A (N + 1 - (k' + 1) - 1) (fun j => st ⟨k' + 1 + 1 + j.1, by omega⟩) S' U' =
                stepsRun D A (N - k' - 1) (fun j => (fun j' : Fin N => st j'.succ) ⟨k' + 1 + j.1, by omega⟩) S' U' := by
              intro S' U'
              have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
                  (f₁ : Fin m₁ → StepAux n δ₀ (m.1 + 1)) (f₂ : Fin m₂ → StepAux n δ₀ (m.1 + 1)),
                  (∀ j : Fin m₁, f₁ j = f₂ ⟨j.1, hm ▸ j.isLt⟩) →
                  stepsRun D A m₁ f₁ S' U' = stepsRun D A m₂ f₂ S' U' := by
                intro m₁ m₂ hm; subst hm; intro f₁ f₂ hf; rw [funext hf]
              exact hcast _ _ hsub _ _ (fun j => congrArg st (Fin.ext (by dsimp only [Fin.succ]; omega)))
            rw [ihW, hpre_eq, hsak_eq, hsuf_eq]
            exact ⟨by simp [List.append_assoc], Finset.Subset.trans ihWin Finset.subset_union_right⟩
  exact hgen (B_macro n) k hk st S U

/-- Peel `localProb D` through the pad and the first `k` steps (`k < B_macro n`) for any two
observables `H₁, H₂` depending on the step-`k` state `(S_k, U_k, w_pre, Y, sa_k, st_suf)`. -/
lemma localProb_peel_to_step_k {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (k : ℕ) (hk : k < B_macro n)
    (H₁ H₂ : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) →
      StepAux n δ₀ (m.1 + 1) → (Fin (B_macro n - k - 1) → StepAux n δ₀ (m.1 + 1)) → ℝ)
    (hstep : ∀ (S_k U_k : Finset (Fin n)) (w_pre : List Bool) (Y_bg : D.R_fresh → Fin n),
      D.U_old ⊆ U_k →
      w_pre.length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg) D.χ₀ D.S₀ D.U_old w_pre = (S_k, U_k) →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_k} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => (stepAuxProb n δ₀ (m.1 + 1)).expect (fun sa_k =>
          (FinProb.pi (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ (m.1 + 1))).expect (fun st_suf =>
            H₁ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf))) ≤
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_k} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => (stepAuxProb n δ₀ (m.1 + 1)).expect (fun sa_k =>
          (FinProb.pi (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ (m.1 + 1))).expect (fun st_suf =>
            H₂ S_k U_k w_pre (overrideY U_k Y_bg Y_rem) sa_k st_suf)))) :
    let eSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := m.1 + 1) hk).choose
    (localProb D).expect (fun z =>
      let A := patchDFA D.A₀ D.R_fresh z.1
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      H₁ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) ≤
    (localProb D).expect (fun z =>
      let A := patchDFA D.A₀ D.R_fresh z.1
      let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
      let p := eSt z.2.2
      let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
      H₂ r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) := by
  classical
  intro eSt
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  have heSt := (stepAux_split_at (n := n) (δ₀ := δ₀) (em := em) hk).choose_spec
  let P_Y0 := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
  let P_pad := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)
  let P_pre := FinProb.pi (fun _ : Fin k => stepAuxProb n δ₀ em)
  let P_sa := stepAuxProb n δ₀ em
  let P_suf := FinProb.pi (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
  have hreidx : ∀ (H : Finset (Fin n) → Finset (Fin n) → List Bool → (D.R_fresh → Fin n) →
      StepAux n δ₀ em → (Fin (B_macro n - k - 1) → StepAux n δ₀ em) → ℝ),
      (localProb D).expect (fun z =>
        let A := patchDFA D.A₀ D.R_fresh z.1
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn z.2.1)
        let p := eSt z.2.2
        let r_pre := stepsRun D A k p.1 r_pad.1 r_pad.2
        H r_pre.1 r_pre.2.1 (List.ofFn z.2.1 ++ r_pre.2.2.1) z.1 p.2.1 p.2.2) =
      P_pad.expect (fun pad => P_Y0.expect (fun Y => P_pre.expect (fun st_pre =>
        let A := patchDFA D.A₀ D.R_fresh Y
        let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn pad)
        let r_pre := stepsRun D A k st_pre r_pad.1 r_pad.2
        P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
          H r_pre.1 r_pre.2.1 (List.ofFn pad ++ r_pre.2.2.1) Y sa_k st_suf))))) := by
    intro H
    unfold localProb macroBlockAuxProb FinProb.expect
    dsimp only
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, FinProb.prod, Finset.mul_sum]
    trans (∑ Y : D.R_fresh → Fin n, ∑ pad : Fin (L_macro n) → Bool,
        ∑ st_pre : Fin k → StepAux n δ₀ em, ∑ sa_k : StepAux n δ₀ em,
        ∑ st_suf : Fin (B_macro n - k - 1) → StepAux n δ₀ em,
          P_Y0.weight Y * (P_pad.weight pad * (P_pre.weight st_pre * (P_sa.weight sa_k * P_suf.weight st_suf))) *
            (let A := patchDFA D.A₀ D.R_fresh Y
             let r_pad := detRun A D.χ₀ D.S₀ D.U_old (List.ofFn pad)
             let r_pre := stepsRun D A k st_pre r_pad.1 r_pad.2
             H r_pre.1 r_pre.2.1 (List.ofFn pad ++ r_pre.2.2.1) Y sa_k st_suf))
    · apply Finset.sum_congr rfl; intro Y _
      apply Finset.sum_congr rfl; intro pad _
      rw [← Equiv.sum_comp eSt.symm]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro st_pre _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro sa_k _
      apply Finset.sum_congr rfl; intro st_suf _
      have hw := heSt.2.2.2 (eSt.symm (st_pre, sa_k, st_suf))
      have happ : eSt (eSt.symm (st_pre, sa_k, st_suf)) = (st_pre, sa_k, st_suf) := eSt.apply_symm_apply _
      change (FinProb.pi (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ em)).weight (eSt.symm (st_pre, sa_k, st_suf)) =
        P_pre.weight (eSt (eSt.symm (st_pre, sa_k, st_suf))).1 *
        (P_sa.weight (eSt (eSt.symm (st_pre, sa_k, st_suf))).2.1 *
         P_suf.weight (eSt (eSt.symm (st_pre, sa_k, st_suf))).2.2) at hw
      rw [happ] at hw ⊢
      rw [hw]
    · rw [Finset.sum_comm]
      simp only [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro pad _
      apply Finset.sum_congr rfl; intro Y _
      apply Finset.sum_congr rfl; intro st_pre _
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro st_suf _
      ring
  have h1 := hreidx H₁
  have h2 := hreidx H₂
  rw [h1, h2]
  apply FinProb.expect_mono; intro pad
  obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn pad := ⟨_, rfl⟩
  have hw_pad_len : w_pad.length = L_macro n := by rw [hw_pad, List.length_ofFn]
  simp_rw [← hw_pad]
  let g₁ : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ := fun S U Y =>
    P_pre.expect (fun st_pre =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_pre := stepsRun D A k st_pre S U
      P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        H₁ r_pre.1 r_pre.2.1 (w_pad ++ r_pre.2.2.1) Y sa_k st_suf)))
  let g₂ : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ := fun S U Y =>
    P_pre.expect (fun st_pre =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_pre := stepsRun D A k st_pre S U
      P_sa.expect (fun sa_k => P_suf.expect (fun st_suf =>
        H₂ r_pre.1 r_pre.2.1 (w_pad ++ r_pre.2.2.1) Y sa_k st_suf)))
  let Y_dummy : D.R_fresh → Fin n := fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rw [expect_R_fresh_eq_overrideY_Uold D Y_dummy, expect_R_fresh_eq_overrideY_Uold D Y_dummy]
  have hbase_pad : ∀ (S_p U_p : Finset (Fin n)) (Y_bg : D.R_fresh → Fin n),
      D.U_old ⊆ U_p →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg) D.χ₀ D.S₀ D.U_old w_pad = (S_p, U_p) →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_p} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => g₁ S_p U_p (overrideY U_p Y_bg Y_rem)) ≤
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_p} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => g₂ S_p U_p (overrideY U_p Y_bg Y_rem)) := by
    intro S_p U_p Y_bg hUp hdetp
    exact stepsRun_expect_le_inv D D.S₀ D.U_old (L_macro n + k * (1 + dm))
      (fun S U w Y => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf => H₁ S U w Y sa_k st_suf)))
      (fun S U w Y => P_sa.expect (fun sa_k => P_suf.expect (fun st_suf => H₂ S U w Y sa_k st_suf)))
      (fun S_k U_k w_pre Y_bg' hUk hw_len hdetk => hstep S_k U_k w_pre Y_bg' hUk hw_len hdetk)
      k S_p U_p w_pad Y_bg hUp (by rw [hw_pad_len]) hdetp
  have hdet0 : detRun (patchDFA D.A₀ D.R_fresh Y_dummy) D.χ₀ D.S₀ D.U_old [] = (D.S₀, D.U_old) := rfl
  exact detRun_expect_le_inv D D.S₀ D.U_old w_pad g₁ g₂ hbase_pad [] w_pad D.S₀ D.U_old Y_dummy
    (List.nil_append w_pad) Finset.Subset.rfl hdet0

/-- Exact Pos-C evaluation for fixed `(S1, U1, w_pre1, u_k, Y_bg1)` at `1 ≤ r ≤ dm` with `u_k[r-1] = true`:
integrating over `(Y_rem on ∉ U1, st_suf)` factors into `E[|F_sub(t)|] * E_{y ~ unif}[tailExpect E d y u_suf]`. -/
lemma posC_fixed_u_eval {n : ℕ} [NeZero n] {δ₀ : ℝ}
    (hadm : Phase2Admissible n δ₀) {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (k r t τ : ℕ) (hk : k < B_macro n) (hr1 : 1 ≤ r) (hr2 : r ≤ dEpoch n δ₀ (m.1 + 1))
    (ht_eq : t = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + r)
    (ht_lt : t < τ) (hτ_le : τ ≤ macroBlockLen n δ₀ (m.1 + 1))
    (F_sub : BinaryDFA n → List Bool → ℕ → Finset (Fin n))
    (hadapt : ∀ (Y₁ Y₂ : D.R_fresh → Fin n) (w₁ w₂ : List Bool),
      w₁.take t = w₂.take t →
      (∀ v : D.R_fresh,
        v.1 ∈ detRevAt (patchDFA D.A₀ D.R_fresh Y₁) D.χ₀ D.S₀ D.U_old w₁ t → Y₁ v = Y₂ v) →
      F_sub (patchDFA D.A₀ D.R_fresh Y₁) w₁ t = F_sub (patchDFA D.A₀ D.R_fresh Y₂) w₂ t)
    (E : Fin n → List Bool → Prop)
    (S1 U1 : Finset (Fin n)) (w_pre1 : List Bool) (Y_bg1 : D.R_fresh → Fin n)
    (hU1 : D.U_old ⊆ U1)
    (hw_pre1 : w_pre1.length = L_macro n + k * (1 + dEpoch n δ₀ (m.1 + 1)) + 1)
    (hdet1 : detRun (patchDFA D.A₀ D.R_fresh Y_bg1) D.χ₀ D.S₀ D.U_old w_pre1 = (S1, U1))
    (u_k : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool) (hu_r : u_k ⟨r - 1, by omega⟩ = true)
    (hsub_u : ∀ (S_t U_t : Finset (Fin n)) (Y_bg_t : D.R_fresh → Fin n),
      D.U_old ⊆ U_t →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg_t) D.χ₀ D.S₀ D.U_old (w_pre1 ++ (List.ofFn u_k).take (r - 1)) = (S_t, U_t) →
      F_sub (patchDFA D.A₀ D.R_fresh Y_bg_t) (w_pre1 ++ (List.ofFn u_k).take (r - 1)) t ⊆
        freshRedSet D.χ₀ S_t U_t) :
    let d := τ - (t + 1)
    let em := m.1 + 1
    let u_pre := (List.ofFn u_k).take (r - 1)
    let u_suf := (List.ofFn u_k).drop r
    let P_Y1 := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U1} => FinProb.uniform (Ω := Fin n))
    let P_suf := FinProb.pi (fun _ : Fin (B_macro n - k - 1) => stepAuxProb n δ₀ em)
    open Classical in
    P_Y1.expect (fun Y_rem1 => P_suf.expect (fun st_suf =>
      let Y := overrideY U1 Y_bg1 Y_rem1
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)
      let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
      (((F_sub A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ))) =
    P_Y1.expect (fun Y_rem1 =>
      let Y := overrideY U1 Y_bg1 Y_rem1
      ((F_sub (patchDFA D.A₀ D.R_fresh Y) (w_pre1 ++ u_pre) t).card : ℝ)) *
      (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y u_suf) := by
  classical
  intro d em u_pre u_suf P_Y1 P_suf
  let dm := dEpoch n δ₀ em
  set μ_suf : ℝ := (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y u_suf)
  have hu_split : List.ofFn u_k = u_pre ++ (true :: u_suf) := by
    dsimp only [u_pre, u_suf]
    conv_lhs => rw [← List.take_append_drop (r - 1) (List.ofFn u_k)]
    congr 1
    have hr_lt : r - 1 < (List.ofFn u_k).length := by simp only [List.length_ofFn]; omega
    rw [List.drop_eq_getElem_cons hr_lt]
    have hidx : (List.ofFn u_k)[r - 1]'hr_lt = true := by
      rw [List.getElem_ofFn]; exact hu_r
    rw [hidx]
    congr 1
    rw [Nat.sub_add_cancel hr1]
  have hu_pre_len : u_pre.length = r - 1 := by simp only [u_pre, List.length_take, List.length_ofFn]; omega
  have hu_suf_len : u_suf.length = dm - r := by simp only [u_suf, List.length_drop, List.length_ofFn, dm, em]
  have hwt_len : (w_pre1 ++ u_pre).length = t := by
    rw [List.length_append, hw_pre1, hu_pre_len]; omega
  rw [mul_comm, ← FinProb.expect_const_mul]
  let h₁ : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ := fun _ _ Y =>
    P_suf.expect (fun st_suf =>
      let A := patchDFA D.A₀ D.R_fresh Y
      let r_end := detRun A D.χ₀ D.S₀ D.U_old (w_pre1 ++ List.ofFn u_k)
      let w_full := w_pre1 ++ (List.ofFn u_k ++ (stepsRun D A (B_macro n - k - 1) st_suf r_end.1 r_end.2).2.2.1)
      (((F_sub A w_full t).filter (fun v => E (A true v) ((w_full.drop (t + 1)).take d))).card : ℝ))
  let h₂ : Finset (Fin n) → Finset (Fin n) → (D.R_fresh → Fin n) → ℝ := fun _ _ Y =>
    μ_suf * ((F_sub (patchDFA D.A₀ D.R_fresh Y) (w_pre1 ++ u_pre) t).card : ℝ)
  have hbase_eq : ∀ (S_t U_t : Finset (Fin n)) (Y_bg_t : D.R_fresh → Fin n),
      D.U_old ⊆ U_t →
      detRun (patchDFA D.A₀ D.R_fresh Y_bg_t) D.χ₀ D.S₀ D.U_old (w_pre1 ++ u_pre) = (S_t, U_t) →
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_t} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h₁ S_t U_t (overrideY U_t Y_bg_t Y_rem)) =
      (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_t} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h₂ S_t U_t (overrideY U_t Y_bg_t Y_rem)) := by
    intro S_t U_t Y_bg_t hUt hdet_t
    set F_det := F_sub (patchDFA D.A₀ D.R_fresh Y_bg_t) (w_pre1 ++ u_pre) t
    have hF_sub : F_det ⊆ freshRedSet D.χ₀ S_t U_t := hsub_u S_t U_t Y_bg_t hUt hdet_t
    have hdet_ov : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U_t} → Fin n,
        detRun (patchDFA D.A₀ D.R_fresh (overrideY U_t Y_bg_t Y_rem)) D.χ₀ D.S₀ D.U_old (w_pre1 ++ u_pre) = (S_t, U_t) := by
      intro Y_rem
      rw [← hdet_t]
      exact detRun_congr_on_U_end
        (A₁ := patchDFA D.A₀ D.R_fresh (overrideY U_t Y_bg_t Y_rem))
        (A₂ := patchDFA D.A₀ D.R_fresh Y_bg_t)
        (funext fun _ => rfl)
        (fun v hv => by have hnotR : v ∉ D.R_fresh := by simp [MacroGoodData.R_fresh, hv]
                        simp [patchDFA, hnotR])
        D.S₀ D.U_old (w_pre1 ++ u_pre)
        (fun v hv => by
          rw [hdet_t] at hv; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
          split_ifs with hvR <;> simp [overrideY, hv])
    have hF_const1 : ∀ (Y_rem : {v : D.R_fresh // v.1 ∉ U_t} → Fin n) (w_tail : List Bool),
        F_sub (patchDFA D.A₀ D.R_fresh (overrideY U_t Y_bg_t Y_rem))
          (w_pre1 ++ (List.ofFn u_k ++ w_tail)) t = F_det := by
      intro Y_rem w_tail
      have hreassoc : w_pre1 ++ (List.ofFn u_k ++ w_tail) = (w_pre1 ++ u_pre) ++ ((true :: u_suf) ++ w_tail) := by
        rw [hu_split]; simp [List.append_assoc]
      apply hadapt
      · rw [hreassoc, List.take_left' hwt_len, List.take_of_length_le (le_of_eq hwt_len)]
      · intro v hv
        have hvUt : v.1 ∈ U_t := by
          unfold detRevAt at hv
          rw [hreassoc, List.take_left' hwt_len, hdet_ov Y_rem] at hv
          exact hv
        simp [overrideY, hvUt]
    have hF_const2 : ∀ Y_rem : {v : D.R_fresh // v.1 ∉ U_t} → Fin n,
        F_sub (patchDFA D.A₀ D.R_fresh (overrideY U_t Y_bg_t Y_rem)) (w_pre1 ++ u_pre) t = F_det := by
      intro Y_rem
      apply hadapt
      · rfl
      · intro v hv
        have hvUt : v.1 ∈ U_t := by
          unfold detRevAt at hv
          rw [List.take_of_length_le (le_of_eq hwt_len), hdet_ov Y_rem] at hv
          exact hv
        simp [overrideY, hvUt]
    have hRHS : (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_t} => FinProb.uniform (Ω := Fin n))).expect
        (fun Y_rem => h₂ S_t U_t (overrideY U_t Y_bg_t Y_rem)) = μ_suf * (F_det.card : ℝ) := by
      have h2eq : ∀ Y_rem, h₂ S_t U_t (overrideY U_t Y_bg_t Y_rem) = μ_suf * (F_det.card : ℝ) := by
        intro Y_rem; dsimp only [h₂]; rw [hF_const2 Y_rem]
      simp_rw [h2eq]; exact FinProb.expect_const _ _
    rw [hRHS]
    -- Split `Y_rem` on `∉ U_t` into `U_next \ U_t` and `∉ U_next`
    set U_next : Finset (Fin n) := U_t ∪ S_t.filter (fun v => D.χ₀ v = false)
    have hUt_sub : U_t ⊆ U_next := Finset.subset_union_left
    have hUnext_old : D.U_old ⊆ U_next := Finset.Subset.trans hUt hUt_sub
    obtain ⟨eU, _, _, heU1, heU2, heUw⟩ :=
      pi_uniform_split_pred (α := {v : D.R_fresh // v.1 ∉ U_t}) (n := n) (fun v => v.1.1 ∈ U_next)
    let P_Yt := FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_t} => FinProb.uniform (Ω := Fin n))
    let P_d := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U_t} // v.1.1 ∈ U_next} =>
      FinProb.uniform (Ω := Fin n))
    let P_r := FinProb.pi (fun _ : {v : {v : D.R_fresh // v.1 ∉ U_t} // v.1.1 ∉ U_next} =>
      FinProb.uniform (Ω := Fin n))
    let eRest : {v : {v : D.R_fresh // v.1 ∉ U_t} // v.1.1 ∉ U_next} ≃ {v : D.R_fresh // v.1 ∉ U_next} :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, fun h => x.2 (hUt_sub h)⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eFun : ({v : {v : D.R_fresh // v.1 ∉ U_t} // v.1.1 ∉ U_next} → Fin n) ≃
        ({v : D.R_fresh // v.1 ∉ U_next} → Fin n) :=
      Equiv.arrowCongr eRest (Equiv.refl (Fin n))
    have hreidx_Y : ∀ F : ({v : D.R_fresh // v.1 ∉ U_t} → Fin n) → ℝ,
        P_Yt.expect F = P_d.expect (fun yd => P_r.expect (fun yr => F (eU.symm (yd, yr)))) := by
      intro F; unfold FinProb.expect; dsimp only; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      refine Finset.sum_bij (fun f _ => eU f) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eU.injective h)
        (fun p _ => ⟨eU.symm p, Finset.mem_univ _, eU.apply_symm_apply p⟩) ?_
      intro f _; rw [heUw f, eU.symm_apply_apply, mul_assoc]
    have hv_props : ∀ v ∈ F_det, v ∈ D.R_fresh ∧ v ∉ U_t ∧ v ∈ U_next := by
      intro v hv
      have hf := hF_sub hv
      simp only [freshRedSet, Finset.mem_filter] at hf
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.2.1, fun hu => hf.2.2 (hUt hu)⟩,
        hf.2.2, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1⟩)⟩
    change P_Yt.expect _ = _
    rw [hreidx_Y]
    have hinner_d : ∀ yd, P_r.expect (fun yr => h₁ S_t U_t (overrideY U_t Y_bg_t (eU.symm (yd, yr)))) =
        ∑ v ∈ F_det,
          if hv : v ∈ F_det then
            tailExpect E d (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩) u_suf
          else 0 := by
      intro yd
      let Y_bg_next : D.R_fresh → Fin n := fun v =>
        if hv : v.1 ∉ U_t then if hv' : v.1 ∈ U_next then yd ⟨⟨v, hv⟩, hv'⟩ else Y_bg_t v else Y_bg_t v
      have hY_eq : ∀ yr, overrideY U_t Y_bg_t (eU.symm (yd, yr)) = overrideY U_next Y_bg_next (eFun yr) := by
        intro yr; funext v
        by_cases hv : v.1 ∉ U_t
        · by_cases hv' : v.1 ∈ U_next
          · simp only [overrideY, hv, hv', ↓reduceDIte, not_true_eq_false, Y_bg_next]
            exact heU1 yd yr ⟨v, hv⟩ hv'
          · simp only [overrideY, hv, hv', ↓reduceDIte, not_false_eq_true, eFun, Equiv.arrowCongr,
              Equiv.coe_fn_mk, eRest]
            exact heU2 yd yr ⟨v, hv⟩ hv'
        · have hv' : v.1 ∈ U_next := hUt_sub (not_not.mp hv)
          simp [overrideY, hv, hv', Y_bg_next]
      have hSnext_eq : ∀ yr, S_t.image (patchDFA D.A₀ D.R_fresh (overrideY U_t Y_bg_t (eU.symm (yd, yr))) true) =
          S_t.image (patchDFA D.A₀ D.R_fresh Y_bg_next true) := by
        intro yr; apply Finset.image_congr; intro x hx
        rw [hY_eq yr]; simp only [patchDFA, Bool.true_eq_false, ↓reduceIte]
        split_ifs with hxR
        · have hxUn : x ∈ U_next :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxR).2.1⟩)
          simp [overrideY, hxUn]
        · rfl
      have hrend_eq : ∀ yr,
          detRun (patchDFA D.A₀ D.R_fresh (overrideY U_t Y_bg_t (eU.symm (yd, yr)))) D.χ₀ D.S₀ D.U_old
            (w_pre1 ++ List.ofFn u_k) =
          detRun (patchDFA D.A₀ D.R_fresh (overrideY U_next Y_bg_next (eFun yr))) D.χ₀
            (S_t.image (patchDFA D.A₀ D.R_fresh Y_bg_next true)) U_next u_suf := by
        intro yr
        rw [hu_split, ← List.append_assoc, detRun_append, hdet_ov (eU.symm (yd, yr))]
        simp only [detRun, ↓reduceIte]
        rw [hSnext_eq yr, hY_eq yr]
      have hdrop_eq : ∀ (w_tail : List Bool),
          (w_pre1 ++ (List.ofFn u_k ++ w_tail)).drop (t + 1) = u_suf ++ w_tail := by
        intro w_tail
        have hreassoc : w_pre1 ++ (List.ofFn u_k ++ w_tail) = (w_pre1 ++ u_pre) ++ (true :: (u_suf ++ w_tail)) := by
          rw [hu_split]; simp [List.append_assoc]
        rw [hreassoc, List.drop_append, List.drop_of_length_le (by omega), hwt_len, Nat.add_sub_cancel_left]
        simp
      have hAv_eq : ∀ yr v (hv : v ∈ F_det),
          patchDFA D.A₀ D.R_fresh (overrideY U_t Y_bg_t (eU.symm (yd, yr))) true v =
          yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩ := by
        intro yr v hv
        simp only [patchDFA, Bool.true_eq_false, ↓reduceIte, (hv_props v hv).1, ↓reduceDIte,
          overrideY, (hv_props v hv).2.1]
        exact heU1 yd yr ⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩ (hv_props v hv).2.2
      have hcard_eq : Fintype.card {v : {v : D.R_fresh // v.1 ∉ U_t} // v.1.1 ∉ U_next} =
          Fintype.card {v : D.R_fresh // v.1 ∉ U_next} := Fintype.card_congr eRest
      have hPr_eq : ∀ F : ({v : D.R_fresh // v.1 ∉ U_next} → Fin n) → ℝ,
          P_r.expect (fun yr => F (eFun yr)) =
          (FinProb.pi (fun _ : {v : D.R_fresh // v.1 ∉ U_next} => FinProb.uniform (Ω := Fin n))).expect F := by
        intro F; unfold FinProb.expect
        refine Finset.sum_bij (fun yr _ => eFun yr) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eFun.injective h)
          (fun y' _ => ⟨eFun.symm y', Finset.mem_univ _, eFun.apply_symm_apply y'⟩) ?_
        intro yr _; congr 1
        simp only [P_r, FinProb.pi, FinProb.uniform, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, hcard_eq]
      have h1_rew : ∀ yr, h₁ S_t U_t (overrideY U_t Y_bg_t (eU.symm (yd, yr))) =
          ∑ v ∈ F_det, P_suf.expect (fun st_suf =>
            if hv : v ∈ F_det then
              let A := patchDFA D.A₀ D.R_fresh (overrideY U_next Y_bg_next (eFun yr))
              let r := detRun A D.χ₀ (S_t.image (patchDFA D.A₀ D.R_fresh Y_bg_next true)) U_next u_suf
              if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
                ((u_suf ++ (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
              then (1 : ℝ) else 0
            else 0) := by
        intro yr
        dsimp only [h₁]
        rw [← FinProb.expect_sum]
        apply congrArg P_suf.expect; funext st_suf
        rw [hF_const1 (eU.symm (yd, yr)) _, hdrop_eq]
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        apply Finset.sum_congr rfl; intro v hv
        simp only [hv, ↓reduceDIte]
        rw [hAv_eq yr v hv, hrend_eq yr, hY_eq yr]
      simp_rw [h1_rew]
      rw [FinProb.expect_sum]
      apply Finset.sum_congr rfl; intro v hv
      simp only [hv, ↓reduceDIte]
      rw [hPr_eq (fun y' => P_suf.expect (fun st_suf =>
        let A := patchDFA D.A₀ D.R_fresh (overrideY U_next Y_bg_next y')
        let r := detRun A D.χ₀ (S_t.image (patchDFA D.A₀ D.R_fresh Y_bg_next true)) U_next u_suf
        if E (yd ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩)
          ((u_suf ++ (stepsRun D A (B_macro n - k - 1) st_suf r.1 r.2).2.2.1).take d)
        then (1 : ℝ) else 0))]
      apply detRun_stepsRun_expect_append_take hadm D (B_macro n - k - 1) u_suf
        (S_t.image (patchDFA D.A₀ D.R_fresh Y_bg_next true)) U_next Y_bg_next hUnext_old d
      · rw [hu_suf_len]
        have hLdef : macroBlockLen n δ₀ (m.1 + 1) = L_macro n + B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) := rfl
        have hmul : B_macro n * (1 + dEpoch n δ₀ (m.1 + 1)) =
            k * (1 + dEpoch n δ₀ (m.1 + 1)) + (1 + dEpoch n δ₀ (m.1 + 1)) +
            (B_macro n - k - 1) * (1 + dEpoch n δ₀ (m.1 + 1)) := by
          have : B_macro n = k + 1 + (B_macro n - k - 1) := by omega
          conv_lhs => rw [this]
          ring
        dsimp only [dm, em] at *
        omega
    simp_rw [hinner_d]
    rw [FinProb.expect_sum]
    trans (∑ v ∈ F_det, μ_suf)
    · apply Finset.sum_congr rfl; intro v hv
      simp only [hv, ↓reduceDIte]
      let idx : {v : {v : D.R_fresh // v.1 ∉ U_t} // v.1.1 ∈ U_next} :=
        ⟨⟨⟨v, (hv_props v hv).1⟩, (hv_props v hv).2.1⟩, (hv_props v hv).2.2⟩
      exact pi_uniform_expect_coord idx (fun y => tailExpect E d y u_suf)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hle1 := detRun_expect_le_inv D D.S₀ D.U_old (w_pre1 ++ u_pre) h₁ h₂
    (fun S' U' Y' hU' hd => le_of_eq (hbase_eq S' U' Y' hU' hd))
    w_pre1 u_pre S1 U1 Y_bg1 rfl hU1 hdet1
  have hle2 := detRun_expect_le_inv D D.S₀ D.U_old (w_pre1 ++ u_pre) h₂ h₁
    (fun S' U' Y' hU' hd => le_of_eq (hbase_eq S' U' Y' hU' hd).symm)
    w_pre1 u_pre S1 U1 Y_bg1 rfl hU1 hdet1
  have heq := le_antisymm hle1 hle2
  dsimp only [h₁, h₂] at heq
  convert heq using 1

/-- Summing `p_α(u) * E_y[tailExpect E d y (u.drop r)]` over `u : Fin dm → Bool` with `u[r-1] = true`
equals `alphaTilt * μ_E`. -/
lemma wordDist_sum_bit_tailExpect {n : ℕ} [NeZero n] (dm r d : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ dm)
    (E : Fin n → List Bool → Prop) :
    open Classical in
    ∑ u : Fin dm → Bool,
      (if u ⟨r - 1, by omega⟩ = true then
        wordProbAlpha alphaTilt (List.ofFn u) *
          (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y ((List.ofFn u).drop r))
      else 0) =
    alphaTilt * (FinProb.uniform (Ω := Fin n)).expect (fun y =>
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one d).expect (fun u =>
        if E y (List.ofFn u) then (1 : ℝ) else 0)) := by
  classical
  have ht_lt : r - 1 < dm := by omega
  obtain ⟨e, hew, hewt⟩ := wordDist_split_at (N := dm) (t := r - 1) ht_lt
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
  simp_rw [wordProbAlpha_eq_wordDist_weight, hbit, hdrop, hewt]
  rw [← Equiv.sum_comp e.symm]
  simp_rw [e.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hbern : (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight true = alphaTilt := by
    simp [FinProb.bernoulli]
  simp_rw [hbern]
  have hfac : ∑ u_pre : Fin (r - 1) → Bool, ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).weight u_pre *
        (alphaTilt * (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).weight u_suf) *
        (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y (List.ofFn u_suf)) =
      (∑ u_pre : Fin (r - 1) → Bool,
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).weight u_pre) *
      (alphaTilt * ∑ u_suf : Fin (dm - (r - 1) - 1) → Bool,
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (dm - (r - 1) - 1)).weight u_suf *
          (FinProb.uniform (Ω := Fin n)).expect (fun y => tailExpect E d y (List.ofFn u_suf))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u_pre _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u_suf _
    ring
  rw [hfac, (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r - 1)).sum_one, one_mul]
  congr 1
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
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u_suf _; ring
  · rw [htail, Finset.mul_sum]


end SzykulaAvgReset.Step2
