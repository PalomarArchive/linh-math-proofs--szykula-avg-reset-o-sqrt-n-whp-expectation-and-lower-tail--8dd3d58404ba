module

public import Phase2Prop64Defs
public import Phase2RN
public import Phase2Step1
public import Phase2Step2

@[expose] public section

/-!
# Phase2Step3Base: Proposition 6.4 Step 3 — Pad Survival & Monotone-Lag Covering Infrastructure

Sorry-free infrastructure for Proposition 6.4 Step 3:
- Section 1: Non-absorbing `Z_q` pad survival (`survivesInBUKilled`, `surv1Set`, `surv2Set`,
  `expect_surv1_le`, `expect_surv2_le`).
- Section 2: Non-absorbing `Z_q` trace and 4b-echo monotone-lag covering theorem
  (`HqSet`, `HqSet_card_le`, `trajectory_cover_abstract`, `trajectory_cover_of_monotoneLagFree`).
-/

namespace SzykulaAvgReset.Step3

open Finset BigOperators

/-! ## Section 1: Non-Absorbing `Z_q` Pad Survival (`N_{surv,1}^†` and `N_{surv,2}^†`) -/

/-- Survival of `x` along word `w` inside `(B ∪ U) \ Z` (every visited state avoids `Z`,
and every `b`-step leaves from `B ∪ U`). -/
def survivesInBUKilled {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) : List Bool → Fin n → Prop
  | [], x => x ∉ Z
  | c :: ws, x =>
      x ∉ Z ∧ (c = true → χ x = true ∨ x ∈ U) ∧ survivesInBUKilled A χ U Z ws (A c x)

lemma survivesInBUKilled_of_congr {n : ℕ} {A₁ A₂ : BinaryDFA n} {χ : Fin n → Bool}
    {U Z : Finset (Fin n)}
    (ha : A₁ false = A₂ false)
    (hb : ∀ v, χ v = true ∨ v ∈ U → A₁ true v = A₂ true v) :
    ∀ (w : List Bool) (x : Fin n),
      (survivesInBUKilled A₁ χ U Z w x ↔ survivesInBUKilled A₂ χ U Z w x) ∧
      (survivesInBUKilled A₁ χ U Z w x → applyWord A₁ w x = applyWord A₂ w x)
  | [], x => ⟨Iff.rfl, fun _ => rfl⟩
  | c :: ws, x => by
      have hstep : (c = true → χ x = true ∨ x ∈ U) → A₁ c x = A₂ c x := by
        intro hc
        cases c
        · exact congrFun ha x
        · exact hb x (hc rfl)
      constructor
      · simp only [survivesInBUKilled]
        constructor
        · rintro ⟨hxZ, hc, hrest⟩
          refine ⟨hxZ, hc, ?_⟩
          rw [← hstep hc]
          exact (survivesInBUKilled_of_congr ha hb ws (A₁ c x)).1.mp hrest
        · rintro ⟨hxZ, hc, hrest⟩
          refine ⟨hxZ, hc, ?_⟩
          rw [hstep hc]
          exact (survivesInBUKilled_of_congr ha hb ws (A₂ c x)).1.mpr hrest
      · rintro ⟨_, hc, hrest⟩
        simp only [applyWord_cons, hstep hc]
        rw [← hstep hc]
        exact (survivesInBUKilled_of_congr ha hb ws (A₁ c x)).2 hrest

lemma matMul_assoc_local {n : ℕ} (M₁ M₂ M₃ : Fin n → Fin n → ℝ) (x y : Fin n) :
    matMul (matMul M₁ M₂) M₃ x y = matMul M₁ (matMul M₂ M₃) x y := by
  simp only [matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

lemma matPow_succ_left_local {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∀ r x y, matPow M (r + 1) x y = matMul M (matPow M r) x y
  | 0, x, y => by
      simp [matPow, matMul]
  | r + 1, x, y => by
      change matMul (matPow M (r + 1)) M x y = matMul M (matMul (matPow M r) M) x y
      have ih : matPow M (r + 1) = matMul M (matPow M r) := by
        funext a b; exact matPow_succ_left_local M r a b
      rw [ih, matMul_assoc_local]

lemma rowSum_matMul_local {n : ℕ} (M₁ M₂ : Fin n → Fin n → ℝ) (x : Fin n) :
    rowSum (matMul M₁ M₂) x = ∑ z : Fin n, M₁ x z * rowSum M₂ z := by
  simp only [rowSum, matMul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma wordDist_expect_cons {r : ℕ} (f : (Fin (r + 1) → Bool) → ℝ) :
    (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r + 1)).expect f =
      (1 - alphaTilt) * (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one r).expect
        (fun u => f (Fin.cons false u)) +
      alphaTilt * (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one r).expect
        (fun u => f (Fin.cons true u)) := by
  let e : (Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun u => (u 0, fun i => u i.succ)
      left_inv := fun p => by ext <;> simp
      right_inv := fun u => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  have hsum : (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r + 1)).expect f =
      ∑ p : Bool × (Fin r → Bool),
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r + 1)).weight (e p) * f (e p) := by
    unfold FinProb.expect
    symm
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type]
  have hw : ∀ (c : Bool) (u : Fin r → Bool),
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (r + 1)).weight (Fin.cons c u) =
        (FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one).weight c *
        (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one r).weight u := by
    intro c u
    simp only [FinProb.wordDist, FinProb.pi, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp only [e, Equiv.coe_fn_mk, hw, Fintype.sum_bool, FinProb.bernoulli, ↓reduceIte,
    Bool.false_eq_true, mul_assoc, ← Finset.mul_sum]
  rw [add_comm]
  rfl

lemma wordDist_expect_survivesInBUKilled {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) :
    ∀ (r : ℕ) (x : Fin n),
      open Classical in
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one r).expect
        (fun u => if survivesInBUKilled A χ U Z (List.ofFn u) x then (1 : ℝ) else 0) =
      if x ∈ Z then 0 else rowSum (matPow (matQUKilled A χ U Z) r) x
  | 0, x => by
      classical
      have hsub : ∀ u : Fin 0 → Bool, List.ofFn u = [] := fun _ => by simp
      simp only [hsub, survivesInBUKilled, FinProb.expect]
      by_cases hx : x ∈ Z
      · simp [hx]
      · simp only [hx, not_false_eq_true, ↓reduceIte, mul_one, rowSum, matPow,
          Finset.sum_ite_eq, Finset.mem_univ]
        exact (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one 0).sum_one
  | r + 1, x => by
      classical
      rw [wordDist_expect_cons]
      have hcons : ∀ (c : Bool) (u : Fin r → Bool),
          List.ofFn (Fin.cons c u) = c :: List.ofFn u := fun c u => by
        simp [List.ofFn_succ]
      simp only [hcons, survivesInBUKilled]
      by_cases hx : x ∈ Z
      · simp [hx, FinProb.expect]
      · simp only [hx, not_false_eq_true, true_and, ↓reduceIte, Bool.false_eq_true, IsEmpty.forall_iff,
          forall_true_left]
        rw [wordDist_expect_survivesInBUKilled A χ U Z r (A false x)]
        have hb : (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one r).expect
            (fun u => if (χ x = true ∨ x ∈ U) ∧ survivesInBUKilled A χ U Z (List.ofFn u) (A true x)
              then (1 : ℝ) else 0) =
            if χ x = true ∨ x ∈ U then
              if A true x ∈ Z then 0 else rowSum (matPow (matQUKilled A χ U Z) r) (A true x)
            else 0 := by
          by_cases hBU : χ x = true ∨ x ∈ U
          · simp only [hBU, true_and, ↓reduceIte]
            exact wordDist_expect_survivesInBUKilled A χ U Z r (A true x)
          · simp [hBU, FinProb.expect]
        rw [hb]
        have hrow : rowSum (matPow (matQUKilled A χ U Z) (r + 1)) x =
            ∑ z : Fin n, matQUKilled A χ U Z x z * rowSum (matPow (matQUKilled A χ U Z) r) z := by
          have h1 : matPow (matQUKilled A χ U Z) (r + 1) =
              matMul (matQUKilled A χ U Z) (matPow (matQUKilled A χ U Z) r) := by
            funext a b; exact matPow_succ_left_local _ r a b
          rw [h1, rowSum_matMul_local]
        rw [hrow]
        simp only [matQUKilled, hx, not_false_eq_true, true_and, matQU]
        have hsplit : ∀ z : Fin n,
            (if z ∉ Z then
              (if A false x = z then 1 - alphaTilt else 0) +
              (if (χ x = true ∨ x ∈ U) ∧ A true x = z then alphaTilt else 0)
            else 0) * rowSum (matPow (matQUKilled A χ U Z) r) z =
            (if A false x = z then
              (1 - alphaTilt) * (if z ∈ Z then 0 else rowSum (matPow (matQUKilled A χ U Z) r) z)
            else 0) +
            (if A true x = z then
              alphaTilt * (if χ x = true ∨ x ∈ U then
                if z ∈ Z then 0 else rowSum (matPow (matQUKilled A χ U Z) r) z
              else 0)
            else 0) := by
          intro z
          by_cases hz : z ∈ Z <;> by_cases ha : A false x = z <;> by_cases hbu : χ x = true ∨ x ∈ U <;>
            by_cases hb' : A true x = z <;> simp only [hz, ha, hbu, hb', ↓reduceIte, not_true_eq_false,
              not_false_eq_true, and_self, and_false, false_and] <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
        simp only [↓reduceIte]

/-- Slice-independence on the pad `mb.1 : Fin (L_macro n) → Bool` under `localProb D`:
if `f Y w` depends only on `w` at indices `< a` and `a + b ≤ L_macro n`, then the
length-`b` slice starting at `a` factors out as `wordDist alphaTilt b`. -/
lemma localProb_expect_pad_slice_mul {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (a b : ℕ) (hab : a + b ≤ L_macro n)
    (f : (D.R_fresh → Fin n) → (Fin (L_macro n) → Bool) → ℝ)
    (hf : ∀ Y w₁ w₂, (∀ i : Fin (L_macro n), i.1 < a → w₁ i = w₂ i) → f Y w₁ = f Y w₂)
    (g : (Fin b → Bool) → ℝ) :
    (localProb D).expect (fun z =>
      f z.1 z.2.1 * g (fun j : Fin b => z.2.1 ⟨a + j.1, by omega⟩)) =
    (localProb D).expect (fun z => f z.1 z.2.1) *
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one b).expect g := by
  let S : Finset (Fin (L_macro n)) :=
    Finset.univ.filter (fun i : Fin (L_macro n) => a ≤ i.1 ∧ i.1 < a + b)
  let pB := FinProb.bernoulli alphaTilt alphaTilt_nonneg alphaTilt_le_one
  let eSlice : Fin b ≃ {i : Fin (L_macro n) // i ∈ S} :=
    { toFun := fun j => ⟨⟨a + j.1, by omega⟩, by simp [S]⟩
      invFun := fun i => ⟨i.1.1 - a, by have hi := Finset.mem_filter.mp i.2; omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun i => Subtype.ext (Fin.ext (by have hi := Finset.mem_filter.mp i.2; dsimp; omega)) }
  let eSplit : (Fin (L_macro n) → Bool) ≃
      (({i : Fin (L_macro n) // i ∉ S} → Bool) × (Fin b → Bool)) :=
    { toFun := fun w => (fun i => w i.1, fun j => w (eSlice j).1)
      invFun := fun p i =>
        if hi : i ∈ S then p.2 (eSlice.symm ⟨i, hi⟩) else p.1 ⟨i, hi⟩
      left_inv := fun w => by
        funext i
        by_cases hi : i ∈ S
        · dsimp only
          simp only [hi, ↓reduceDIte]
          have hsub : (eSlice (eSlice.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (eSlice.apply_symm_apply ⟨i, hi⟩)
          rw [hsub]
        · dsimp only
          simp only [hi, ↓reduceDIte]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · funext i
          dsimp only
          simp only [i.2, ↓reduceDIte]
        · funext j
          dsimp only
          simp only [(eSlice j).2, ↓reduceDIte]
          exact congrArg p.2 (eSlice.symm_apply_apply j) }
  have hw_split : ∀ w : Fin (L_macro n) → Bool,
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).weight w =
      (FinProb.pi (fun _ : {i : Fin (L_macro n) // i ∉ S} => pB)).weight (eSplit w).1 *
      (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one b).weight (eSplit w).2 := by
    intro w
    simp only [FinProb.wordDist, FinProb.pi, eSplit, Equiv.coe_fn_mk]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
    rw [mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine (Finset.prod_coe_sort (Finset.univ.filter (fun i => i ∉ S))
        (fun i => pB.weight (w i))).symm.trans ?_
      refine Fintype.prod_equiv
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun _ => rfl)
    · refine (Finset.prod_coe_sort (Finset.univ.filter (fun i => i ∈ S))
        (fun i => pB.weight (w i))).symm.trans ?_
      have h1 : ∀ x : {i : Fin (L_macro n) // i ∈ Finset.univ.filter (fun i => i ∈ S)},
          x.1 ∈ S := fun x => (Finset.mem_filter.mp x.2).2
      let e1 : {i : Fin (L_macro n) // i ∈ S} ≃
          {i : Fin (L_macro n) // i ∈ Finset.univ.filter (fun i => i ∈ S)} :=
        { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x => ⟨x.1, h1 x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (Fintype.prod_equiv (eSlice.trans e1) _ _ (fun _ => rfl)).symm
  have hf_indep : ∀ Y w₁ w₂, (eSplit w₁).1 = (eSplit w₂).1 → f Y w₁ = f Y w₂ := by
    intro Y w₁ w₂ h1
    apply hf Y w₁ w₂
    intro i hi
    have hnotS : i ∉ S := by simp [S]; omega
    exact congrFun h1 ⟨i, hnotS⟩
  -- Rewrite expectation over `localProb D` by splitting `mb.1` via `eSplit`
  let P_rest := FinProb.pi (fun _ : {i : Fin (L_macro n) // i ∉ S} => pB)
  let P_sl := FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one b
  let P_Y := FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n))
  let P_steps := FinProb.pi (fun _ : Fin (B_macro n) => stepAuxProb n δ₀ (m.1 + 1))
  have hbase : ∀ (g' : (Fin b → Bool) → ℝ),
      (localProb D).expect (fun z => f z.1 z.2.1 * g' (fun j : Fin b => z.2.1 ⟨a + j.1, by omega⟩)) =
      (∑ Y : D.R_fresh → Fin n, P_Y.weight Y *
        ∑ w_r : {i : Fin (L_macro n) // i ∉ S} → Bool, P_rest.weight w_r *
          f Y (eSplit.symm (w_r, fun _ => false))) * P_sl.expect g' := by
    intro g'
    simp only [localProb, macroBlockAuxProb, FinProb.expect, FinProb.prod]
    rw [Fintype.sum_prod_type]
    have hsteps_one : ∑ st : Fin (B_macro n) → StepAux n δ₀ (m.1 + 1), P_steps.weight st = 1 :=
      P_steps.sum_one
    calc ∑ Y : D.R_fresh → Fin n, ∑ mb : MacroBlockAux n δ₀ (m.1 + 1),
          (P_Y.weight Y * ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).weight mb.1 *
            P_steps.weight mb.2)) * (f Y mb.1 * g' (fun j => mb.1 ⟨a + j.1, by omega⟩))
        = ∑ Y : D.R_fresh → Fin n, P_Y.weight Y *
            (∑ w : Fin (L_macro n) → Bool,
              (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).weight w *
                (f Y w * g' (fun j => w ⟨a + j.1, by omega⟩))) := by
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hpull : ∑ st : Fin (B_macro n) → StepAux n δ₀ (m.1 + 1),
              (P_Y.weight Y * ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).weight w *
                P_steps.weight st)) * (f Y w * g' (fun j => w ⟨a + j.1, by omega⟩)) =
              (P_Y.weight Y * ((FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (L_macro n)).weight w *
                (f Y w * g' (fun j => w ⟨a + j.1, by omega⟩)))) *
                ∑ st : Fin (B_macro n) → StepAux n δ₀ (m.1 + 1), P_steps.weight st := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun st _ => by ring
          rw [hpull, hsteps_one, mul_one]
      _ = ∑ Y : D.R_fresh → Fin n, P_Y.weight Y *
            ((∑ w_r : {i : Fin (L_macro n) // i ∉ S} → Bool, P_rest.weight w_r *
              f Y (eSplit.symm (w_r, fun _ => false))) * P_sl.expect g') := by
          refine Finset.sum_congr rfl fun Y _ => ?_
          refine congrArg (P_Y.weight Y * ·) ?_
          rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w_r _ => ?_
          rw [FinProb.expect, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w_s _ => ?_
          have hws := hw_split (eSplit.symm (w_r, w_s))
          simp only [Equiv.apply_symm_apply] at hws
          have hf_eq : f Y (eSplit.symm (w_r, w_s)) = f Y (eSplit.symm (w_r, fun _ => false)) := by
            apply hf_indep
            simp only [Equiv.apply_symm_apply]
          have hg_eq : (fun j : Fin b => eSplit.symm (w_r, w_s) ⟨a + j.1, by omega⟩) = w_s := by
            funext j
            have h1 := congrFun (congrArg Prod.snd (eSplit.apply_symm_apply (w_r, w_s))) j
            exact h1
          rw [hws, hf_eq, hg_eq]
          ring
      _ = (∑ Y : D.R_fresh → Fin n, P_Y.weight Y *
            ∑ w_r : {i : Fin (L_macro n) // i ∉ S} → Bool, P_rest.weight w_r *
              f Y (eSplit.symm (w_r, fun _ => false))) * P_sl.expect g' := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Y _ => by ring
  rw [hbase g]
  have h1 := hbase (fun _ => (1 : ℝ))
  have hone : P_sl.expect (fun _ => (1 : ℝ)) = 1 := by
    simp [FinProb.expect, P_sl.sum_one]
  simp only [mul_one, hone] at h1
  rw [h1]

lemma survivesInBUKilled_not_mem_Z {n : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    {U Z : Finset (Fin n)} {w : List Bool} {x : Fin n}
    (h : survivesInBUKilled A χ U Z w x) : x ∉ Z := by
  cases w with
  | nil => exact h
  | cons c ws => exact h.1

attribute [irreducible] survivesInBUKilled

/-- Pad survival set `S_{surv,1}^†`: states in `S₀ \ Z` surviving `[0, t_early)` in `(B ∪ U_old) \ Z`. -/
noncomputable def surv1Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) : Finset (Fin n) :=
  open Classical in
  (D.S₀ \ Z).filter (fun x =>
    survivesInBUKilled D.A₀ D.χ₀ D.U_old Z ((List.ofFn mb.1).take (tEarly n)) x)

/-- Late-pad base set `S(t_late) \ Z`. -/
noncomputable def surv2Base {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (Y : D.R_fresh → Fin n) (w : Fin (L_macro n) → Bool) : Finset (Fin n) :=
  detStateAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w) (tLate n) \ Z

/-- Late-pad survival set `S_{surv,2}^†`: states in `S(t_late) \ Z` surviving `[t_late, t_pad)`
in `(B ∪ U_old) \ Z`. -/
noncomputable def surv2Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (Y : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1)) : Finset (Fin n) :=
  open Classical in
  (surv2Base D Z Y mb.1).filter
    (fun x =>
      survivesInBUKilled D.A₀ D.χ₀ D.U_old Z
        (((List.ofFn mb.1).drop (tLate n)).take (tEarly n)) x)

lemma list_ofFn_drop_take_eq {L a b : ℕ} (hab : a + b ≤ L) (w : Fin L → Bool) :
    ((List.ofFn w).drop a).take b = List.ofFn (fun j : Fin b => w ⟨a + j.1, by omega⟩) := by
  apply List.ext_getElem
  · simp [List.length_ofFn]; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

lemma expect_surv1_le {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (hZ : ∀ x : Fin n, x ∉ Z →
      rowSum (matPow (matQUKilled D.A₀ D.χ₀ D.U_old Z) (tEarly n)) x ≤ 58 / 10000) :
    (localProb D).expect (fun z => ((surv1Set D Z z.2).card : ℝ)) ≤
      2 * (58 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  have htE_le : 0 + tEarly n ≤ L_macro n := by
    unfold L_macro tPad; omega
  have hcard : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
      ((surv1Set D Z z.2).card : ℝ) =
      ∑ x ∈ D.S₀ \ Z,
        (1 : ℝ) * (if survivesInBUKilled D.A₀ D.χ₀ D.U_old Z
          (List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨0 + j.1, by omega⟩)) x then (1 : ℝ) else 0) := by
    intro z
    unfold surv1Set
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have htake : (List.ofFn z.2.1).take (tEarly n) =
        List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨0 + j.1, by omega⟩) := by
      simpa using list_ofFn_drop_take_eq htE_le z.2.1
    rw [htake]
    split_ifs <;> simp
  simp_rw [hcard]
  rw [FinProb.expect_sum]
  calc ∑ x ∈ D.S₀ \ Z, (localProb D).expect (fun z =>
        (1 : ℝ) * (if survivesInBUKilled D.A₀ D.χ₀ D.U_old Z
          (List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨0 + j.1, by omega⟩)) x then (1 : ℝ) else 0))
      = ∑ x ∈ D.S₀ \ Z, (localProb D).expect (fun _ => (1 : ℝ)) *
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (tEarly n)).expect
            (fun u => if survivesInBUKilled D.A₀ D.χ₀ D.U_old Z (List.ofFn u) x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact localProb_expect_pad_slice_mul D 0 (tEarly n) htE_le (fun _ _ => (1 : ℝ))
          (fun _ _ _ _ => rfl)
          (fun u => if survivesInBUKilled D.A₀ D.χ₀ D.U_old Z (List.ofFn u) x then (1 : ℝ) else 0)
    _ = ∑ x ∈ D.S₀ \ Z, rowSum (matPow (matQUKilled D.A₀ D.χ₀ D.U_old Z) (tEarly n)) x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxZ : x ∉ Z := (Finset.mem_sdiff.mp hx).2
        have hone : (localProb D).expect (fun _ => (1 : ℝ)) = 1 := by
          simp [FinProb.expect, (localProb D).sum_one]
        rw [hone, one_mul, wordDist_expect_survivesInBUKilled, ite_eq_right_iff.mpr (fun h => absurd h hxZ)]
    _ ≤ ∑ _x ∈ D.S₀ \ Z, (58 / 10000 : ℝ) := by
        refine Finset.sum_le_sum fun x hx => hZ x (Finset.mem_sdiff.mp hx).2
    _ = ((D.S₀ \ Z).card : ℝ) * (58 / 10000 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D.S₀.card : ℝ) * (58 / 10000 : ℝ) := by
        have hsub : (D.S₀ \ Z).card ≤ D.S₀.card := Finset.card_le_card Finset.sdiff_subset
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (by norm_num)
    _ ≤ (2 * sEpoch n δ₀ (m.1 + 1)) * (58 / 10000 : ℝ) := by
        exact mul_le_mul_of_nonneg_right D.hS0 (by norm_num)
    _ = 2 * (58 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by ring

lemma surv2Base_indep {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (Y : D.R_fresh → Fin n) (w₁ w₂ : Fin (L_macro n) → Bool)
    (hw : ∀ i : Fin (L_macro n), i.1 < tLate n → w₁ i = w₂ i) :
    surv2Base D Z Y w₁ = surv2Base D Z Y w₂ := by
  have htake : (List.ofFn w₁).take (tLate n) = (List.ofFn w₂).take (tLate n) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_ofFn]
      have hi : i < tLate n := (lt_min_iff.mp (by simpa using h1)).1
      have hiL : i < L_macro n := (lt_min_iff.mp (by simpa using h1)).2
      exact hw ⟨i, hiL⟩ hi
  unfold surv2Base detStateAt
  rw [htake]

set_option linter.constructorNameAsVariable false in
lemma expect_surv2_le {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n))
    (hZ : ∀ x : Fin n, x ∉ Z →
      rowSum (matPow (matQUKilled D.A₀ D.χ₀ D.U_old Z) (tEarly n)) x ≤ 58 / 10000) :
    (localProb D).expect (fun z => ((surv2Set D Z z.1 z.2).card : ℝ)) ≤
      2 * (58 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by
  classical
  have htPad_le : tLate n + tEarly n ≤ L_macro n := by
    unfold L_macro tPad tLate; omega
  have hcard : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
      ((surv2Set D Z z.1 z.2).card : ℝ) =
      ∑ x : Fin n,
        (if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) *
        (if survivesInBUKilled D.A₀ D.χ₀ D.U_old Z
          (List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨tLate n + j.1, by omega⟩)) x then (1 : ℝ) else 0) := by
    intro z
    unfold surv2Set
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [list_ofFn_drop_take_eq htPad_le z.2.1]
    split_ifs <;> simp
  simp_rw [hcard]
  rw [FinProb.expect_sum]
  calc ∑ x : Fin n, (localProb D).expect (fun z =>
        (if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) *
        (if survivesInBUKilled D.A₀ D.χ₀ D.U_old Z
          (List.ofFn (fun j : Fin (tEarly n) => z.2.1 ⟨tLate n + j.1, by omega⟩)) x then (1 : ℝ) else 0))
      = ∑ x : Fin n, (localProb D).expect (fun z =>
          if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) *
          (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (tEarly n)).expect
            (fun u => if survivesInBUKilled D.A₀ D.χ₀ D.U_old Z (List.ofFn u) x then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact localProb_expect_pad_slice_mul D (tLate n) (tEarly n) htPad_le
          (fun Y w => if x ∈ surv2Base D Z Y w then (1 : ℝ) else 0)
          (fun Y w₁ w₂ hw => by rw [surv2Base_indep D Z Y w₁ w₂ hw])
          (fun u => if survivesInBUKilled D.A₀ D.χ₀ D.U_old Z (List.ofFn u) x then (1 : ℝ) else 0)
    _ ≤ ∑ x : Fin n, (localProb D).expect (fun z =>
          if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) * (58 / 10000 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [wordDist_expect_survivesInBUKilled]
        have hnn : 0 ≤ (localProb D).expect (fun z =>
            if x ∈ surv2Base D Z z.1 z.2.1 then (1 : ℝ) else 0) := by
          refine Finset.sum_nonneg fun z _ => mul_nonneg ((localProb D).nonneg z) ?_
          dsimp only
          split_ifs <;> norm_num
        apply mul_le_mul_of_nonneg_left _ hnn
        by_cases hxZ : x ∈ Z
        · simp only [hxZ, ↓reduceIte]; norm_num
        · simp only [hxZ, ↓reduceIte]; exact hZ x hxZ
    _ = (localProb D).expect (fun z => ((surv2Base D Z z.1 z.2.1).card : ℝ)) * (58 / 10000 : ℝ) := by
        rw [← Finset.sum_mul, ← FinProb.expect_sum]
        refine congrArg (· * (58 / 10000 : ℝ)) ?_
        refine Finset.sum_congr rfl fun z _ => ?_
        refine congrArg ((localProb D).weight z * ·) ?_
        dsimp only
        symm
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx]
        · intro x _ hx; simp [hx]
    _ ≤ (D.S₀.card : ℝ) * (58 / 10000 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        have hle : ∀ z : (D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1),
            ((surv2Base D Z z.1 z.2.1).card : ℝ) ≤ (D.S₀.card : ℝ) := by
          intro z
          have h1 : (surv2Base D Z z.1 z.2.1).card ≤
              (detStateAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
                (List.ofFn z.2.1) (tLate n)).card := Finset.card_le_card Finset.sdiff_subset
          have h2 : (detStateAt (patchDFA D.A₀ D.R_fresh z.1) D.χ₀ D.S₀ D.U_old
              (List.ofFn z.2.1) (tLate n)).card ≤ D.S₀.card := detRun_S_card_le _ _ _ _ _
          exact Nat.cast_le.mpr (le_trans h1 h2)
        calc (localProb D).expect (fun z => ((surv2Base D Z z.1 z.2.1).card : ℝ))
            ≤ (localProb D).expect (fun _ => (D.S₀.card : ℝ)) :=
              FinProb.expect_mono _ hle
          _ = (D.S₀.card : ℝ) := by simp [FinProb.expect, ← Finset.sum_mul, (localProb D).sum_one]
    _ ≤ (2 * sEpoch n δ₀ (m.1 + 1)) * (58 / 10000 : ℝ) :=
        mul_le_mul_of_nonneg_right D.hS0 (by norm_num)
    _ = 2 * (58 / 10000 : ℝ) * sEpoch n δ₀ (m.1 + 1) := by ring

lemma mem_surv1Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n)) (mb : MacroBlockAux n δ₀ (m.1 + 1)) (x : Fin n) :
    x ∈ surv1Set D Z mb ↔
      x ∈ D.S₀ \ Z ∧ survivesInBUKilled D.A₀ D.χ₀ D.U_old Z ((List.ofFn mb.1).take (tEarly n)) x := by
  classical
  unfold surv1Set; rw [Finset.mem_filter]

lemma mem_surv2Set {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n)) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) (x : Fin n) :
    x ∈ surv2Set D Z Y mb ↔
      x ∈ surv2Base D Z Y mb.1 ∧
      survivesInBUKilled D.A₀ D.χ₀ D.U_old Z (((List.ofFn mb.1).drop (tLate n)).take (tEarly n)) x := by
  classical
  unfold surv2Set; rw [Finset.mem_filter]

lemma mem_surv2Base {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Z : Finset (Fin n)) (Y : D.R_fresh → Fin n)
    (w : Fin (L_macro n) → Bool) (x : Fin n) :
    x ∈ surv2Base D Z Y w ↔
      x ∈ detStateAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn w) (tLate n) ∧ x ∉ Z := by
  unfold surv2Base; rw [Finset.mem_sdiff]

attribute [irreducible] surv1Set surv2Set surv2Base

/-! ## Section 2: Non-Absorbing `Z_q` Trace & Monotone-Lag Covering Lemma -/

/-- Non-absorbing `Z_q` trace `H_q(τ)`: states in `S(τ)` reachable from some `u ∈ Z` visited at `s ≤ τ`. -/
noncomputable def HqSet {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ Z : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
  open Classical in
  (detStateAt A χ S₀ U₀ w τ).filter (fun z =>
    ∃ s ≤ τ, ∃ u ∈ Z, applyWord A ((w.drop s).take (τ - s)) u = z)

lemma HqSet_card_le {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ Z : Finset (Fin n)) (w : List Bool) (τ : ℕ) :
    (HqSet A χ S₀ U₀ Z w τ).card ≤ (τ + 1) * Z.card := by
  classical
  have hsub : HqSet A χ S₀ U₀ Z w τ ⊆
      ((Finset.range (τ + 1)).product Z).image
        (fun p => applyWord A ((w.drop p.1).take (τ - p.1)) p.2) := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨s, hs, u, hu, hzu⟩
    exact Finset.mem_image.mpr ⟨(s, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩, hzu⟩
  calc (HqSet A χ S₀ U₀ Z w τ).card
      ≤ (((Finset.range (τ + 1)).product Z).image
          (fun p => applyWord A ((w.drop p.1).take (τ - p.1)) p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range (τ + 1)).product Z).card := Finset.card_image_le
    _ = (τ + 1) * Z.card := by simp [Finset.card_product]

lemma list_take_succ_of_lt {w : List Bool} {s : ℕ} (hs : s < w.length) :
    w.take (s + 1) = w.take s ++ [w[s]] :=
  List.take_succ_eq_append_getElem hs

lemma list_take_eq_take_append_slice {w : List Bool} {a b : ℕ} (hab : a ≤ b) :
    w.take b = w.take a ++ (w.drop a).take (b - a) := by
  have h1 : b = a + (b - a) := by omega
  conv_lhs => rw [h1, List.take_add]

lemma applyWord_take_split {n : ℕ} (A : BinaryDFA n) (w : List Bool) {a b : ℕ}
    (hab : a ≤ b) (x : Fin n) :
    applyWord A (w.take b) x = applyWord A ((w.drop a).take (b - a)) (applyWord A (w.take a) x) := by
  rw [list_take_eq_take_append_slice hab, applyWord_append]

lemma detRun_S_eq_image {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) :
    ∀ (w : List Bool), (detRun A χ S₀ U₀ w).1 = S₀.image (applyWord A w)
  | [] => by ext x; simp [detRun, applyWord_nil]
  | c :: ws => by
      simp only [detRun]
      rw [detRun_S_eq_image A χ (S₀.image (A c)) _ ws, Finset.image_image]
      refine Finset.image_congr fun x _ => by simp [applyWord]

lemma applyWord_mem_detStateAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (s : ℕ) {x₀ : Fin n} (hx₀ : x₀ ∈ S₀) :
    applyWord A (w.take s) x₀ ∈ detStateAt A χ S₀ U₀ w s := by
  unfold detStateAt
  rw [detRun_S_eq_image]
  exact Finset.mem_image_of_mem _ hx₀

lemma detRevAt_mono {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s t : ℕ} (hst : s ≤ t) :
    detRevAt A χ S₀ U₀ w s ⊆ detRevAt A χ S₀ U₀ w t := by
  unfold detRevAt
  rw [list_take_eq_take_append_slice hst, detRun_append]
  exact detRun_U_subset A χ _ _ _

lemma mem_detRevAt_succ_iff {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} (hs : s < w.length) (v : Fin n) :
    v ∈ detRevAt A χ S₀ U₀ w (s + 1) ↔
      v ∈ detRevAt A χ S₀ U₀ w s ∨
        (w[s]? = some true ∧ v ∈ detStateAt A χ S₀ U₀ w s ∧ χ v = false) := by
  unfold detRevAt detStateAt
  rw [list_take_succ_of_lt hs, detRun_append]
  have hget : w[s]? = some w[s] := List.getElem?_eq_getElem hs
  cases hws : w[s]
  · simp [detRun, hget, hws]
  · simp [detRun, hget, hws, Finset.mem_union, Finset.mem_filter]

lemma detRevTime_spec_of_mem_sdiff {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) :
    ∀ t ≤ w.length, ∀ v ∈ detRevAt A χ S₀ U₀ w t \ U₀,
      detRevTime A χ S₀ U₀ w v < t ∧
      w[detRevTime A χ S₀ U₀ w v]? = some true ∧
      v ∈ freshAt A χ S₀ U₀ w (detRevTime A χ S₀ U₀ w v)
  | 0, _, v, hv => by
      simp [detRevAt, detRun] at hv
  | t + 1, ht, v, hv => by
      classical
      have ht_lt : t < w.length := Nat.lt_of_succ_le ht
      obtain ⟨hv1, hvU⟩ := Finset.mem_sdiff.mp hv
      by_cases hprev : v ∈ detRevAt A χ S₀ U₀ w t
      · obtain ⟨h1, h2, h3⟩ := detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w t (Nat.le_of_succ_le ht) v
          (Finset.mem_sdiff.mpr ⟨hprev, hvU⟩)
        exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
      · have hstep := (mem_detRevAt_succ_iff A χ S₀ U₀ w ht_lt v).mp hv1
        have hfresh : w[t]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w t := by
          rcases hstep with h1 | ⟨hw, hS, hχ⟩
          · exact absurd h1 hprev
          · exact ⟨hw, Finset.mem_filter.mpr ⟨hS, hχ, hprev⟩⟩
        have hex : ∃ s < w.length, w[s]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w s :=
          ⟨t, ht_lt, hfresh.1, hfresh.2⟩
        have hfind_le : Nat.find hex ≤ t := Nat.find_min' hex ⟨ht_lt, hfresh.1, hfresh.2⟩
        have hfind_spec := Nat.find_spec hex
        have hdef : detRevTime A χ S₀ U₀ w v = Nat.find hex := by
          unfold detRevTime; simp only [hex, ↓reduceDIte]
        rw [hdef]
        exact ⟨Nat.lt_succ_of_le hfind_le, hfind_spec.2.1, hfind_spec.2.2⟩

lemma detRevTime_eq_of_freshAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) {s : ℕ} (hs : s < w.length)
    (hws : w[s]? = some true) {v : Fin n} (hv : v ∈ freshAt A χ S₀ U₀ w s) :
    detRevTime A χ S₀ U₀ w v = s := by
  classical
  have hex : ∃ t < w.length, w[t]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w t := ⟨s, hs, hws, hv⟩
  have hdef : detRevTime A χ S₀ U₀ w v = Nat.find hex := by
    unfold detRevTime; simp only [hex, ↓reduceDIte]
  rw [hdef]
  apply le_antisymm
  · exact Nat.find_min' hex ⟨hs, hws, hv⟩
  · by_contra hlt
    have hlt' : Nat.find hex < s := Nat.lt_of_not_ge hlt
    obtain ⟨hft_lt, hwt, hvf⟩ := Nat.find_spec hex
    have hmem_succ : v ∈ detRevAt A χ S₀ U₀ w (Nat.find hex + 1) := by
      rw [mem_detRevAt_succ_iff A χ S₀ U₀ w hft_lt]
      have hvf' := Finset.mem_filter.mp hvf
      exact Or.inr ⟨hwt, hvf'.1, hvf'.2.1⟩
    have hmem_s : v ∈ detRevAt A χ S₀ U₀ w s :=
      detRevAt_mono A χ S₀ U₀ w (Nat.succ_le_of_lt hlt') hmem_succ
    exact (Finset.mem_filter.mp hv).2.2 hmem_s

lemma survivesInBU_slice_of_forall {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U₀ : Finset (Fin n)) (w : List Bool) :
    ∀ (d a : ℕ) (x : Fin n), a + d ≤ w.length →
      (∀ s, a ≤ s → s < a + d → w[s]? = some true →
        χ (applyWord A (w.take s) x) = true ∨ applyWord A (w.take s) x ∈ U₀) →
      survivesInBU A χ U₀ ((w.drop a).take d) (applyWord A (w.take a) x)
  | 0, _, _, _, _ => by simp [survivesInBU]
  | d + 1, a, x, had, hall => by
      have ha_lt : a < w.length := by omega
      have hdrop : (w.drop a).take (d + 1) = w[a] :: (w.drop (a + 1)).take d := by
        rw [List.drop_eq_getElem_cons ha_lt, List.take_succ_cons]
      rw [hdrop]
      refine ⟨?_, ?_⟩
      · intro hwa
        have hget : w[a]? = some true := by rw [List.getElem?_eq_getElem ha_lt, hwa]
        exact hall a le_rfl (by omega) hget
      · have hnext : A w[a] (applyWord A (w.take a) x) = applyWord A (w.take (a + 1)) x := by
          rw [list_take_succ_of_lt ha_lt, applyWord_append]; simp [applyWord]
        rw [hnext]
        exact survivesInBU_slice_of_forall A χ U₀ w d (a + 1) x (by omega)
          (fun s hs1 hs2 => hall s (by omega) (by omega))

lemma survivesInBUKilled_slice_of_forall {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U₀ Z : Finset (Fin n)) (w : List Bool) :
    ∀ (d a : ℕ) (x : Fin n), a + d ≤ w.length →
      (∀ s, a ≤ s → s ≤ a + d → applyWord A (w.take s) x ∉ Z) →
      (∀ s, a ≤ s → s < a + d → w[s]? = some true →
        χ (applyWord A (w.take s) x) = true ∨ applyWord A (w.take s) x ∈ U₀) →
      survivesInBUKilled A χ U₀ Z ((w.drop a).take d) (applyWord A (w.take a) x)
  | 0, a, x, _, hZ, _ => by
      unfold survivesInBUKilled
      simpa using hZ a le_rfl le_rfl
  | d + 1, a, x, had, hZ, hall => by
      have ha_lt : a < w.length := by omega
      have hdrop : (w.drop a).take (d + 1) = w[a] :: (w.drop (a + 1)).take d := by
        rw [List.drop_eq_getElem_cons ha_lt, List.take_succ_cons]
      rw [hdrop]
      unfold survivesInBUKilled
      refine ⟨hZ a le_rfl (by omega), ?_, ?_⟩
      · intro hwa
        have hget : w[a]? = some true := by rw [List.getElem?_eq_getElem ha_lt, hwa]
        exact hall a le_rfl (by omega) hget
      · have hnext : A w[a] (applyWord A (w.take a) x) = applyWord A (w.take (a + 1)) x := by
          rw [list_take_succ_of_lt ha_lt, applyWord_append]; simp [applyWord]
        rw [hnext]
        exact survivesInBUKilled_slice_of_forall A χ U₀ Z w d (a + 1) x (by omega)
          (fun s hs1 hs2 => hZ s (by omega) (by omega))
          (fun s hs1 hs2 => hall s (by omega) (by omega))

lemma patchDFA_agrees_on_BU {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n) :
    (patchDFA D.A₀ D.R_fresh Y) false = D.A₀ false ∧
    ∀ v, D.χ₀ v = true ∨ v ∈ D.U_old → patchDFA D.A₀ D.R_fresh Y true v = D.A₀ true v := by
  refine ⟨funext (fun _ => rfl), fun v hv => ?_⟩
  have hnot : v ∉ D.R_fresh := by
    simp only [MacroGoodData.R_fresh, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_not]
    intro hred
    rcases hv with hB | hU
    · rw [hred] at hB; exact absurd hB (by decide)
    · exact hU
  simp [patchDFA, hnot]

lemma localWord_take_pad {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    {k : ℕ} (hk : k ≤ L_macro n) :
    (localWord D Y mb).take k = (List.ofFn mb.1).take k := by
  unfold localWord localWordAndWinners
  dsimp only
  exact List.take_append_of_le_length (by simp [List.length_ofFn, hk])

lemma localWord_drop_take_pad {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    {a b : ℕ} (hab : a + b ≤ L_macro n) :
    ((localWord D Y mb).drop a).take b = ((List.ofFn mb.1).drop a).take b := by
  have h1 : (localWord D Y mb).take (a + b) = (List.ofFn mb.1).take (a + b) :=
    localWord_take_pad D Y mb hab
  have h2 : ∀ l : List Bool, ((l.drop a).take b) = (l.take (a + b)).drop a := fun l => by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  rw [h2, h2, h1]

/-- Abstract deterministic covering lemma (free of `patchDFA`/`localWord` unfolding):
under `monotoneLagFree t_e w` at any `τ ∈ [9 * t_e, w.length]`, every `x₀ ∈ S₀` reaches
`z = applyWord A (w.take τ) x₀` via `HqSet`, `rareHopEndStates`, survival on `[0, t_e)` in
`(B ∪ U₀) \ Z`, survival on `[8 * t_e, 9 * t_e)` in `(B ∪ U₀) \ Z`, or a last fresh-Red
`b`-step followed by survival in `B ∪ U₀`. -/
lemma trajectory_cover_abstract {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ Z : Finset (Fin n)) (w : List Bool) (t_e τ : ℕ)
    (hτ_ge : 9 * t_e ≤ τ) (hτ_w : τ ≤ w.length)
    (hmon : monotoneLagFree t_e w) (x₀ : Fin n) (hx₀ : x₀ ∈ S₀) :
    let z := applyWord A (w.take τ) x₀
    z ∈ HqSet A χ S₀ U₀ Z w τ ∨
    z ∈ rareHopEndStates A χ S₀ U₀ w τ ∨
    survivesInBUKilled A χ U₀ Z (w.take t_e) x₀ ∨
    survivesInBUKilled A χ U₀ Z ((w.drop (8 * t_e)).take t_e) (applyWord A (w.take (8 * t_e)) x₀) ∨
    (∃ t < τ, w[t]? = some true ∧
      applyWord A (w.take t) x₀ ∈ freshAt A χ S₀ U₀ w t ∧
      survivesInBU A χ U₀ ((w.drop (t + 1)).take (τ - (t + 1)))
        (A true (applyWord A (w.take t) x₀))) := by
  classical
  intro z
  have hz_mem : z ∈ detStateAt A χ S₀ U₀ w τ :=
    applyWord_mem_detStateAt A χ S₀ U₀ w τ hx₀
  by_cases hhitZ : ∃ s ≤ τ, applyWord A (w.take s) x₀ ∈ Z
  · left
    rcases hhitZ with ⟨s, hs, hsZ⟩
    refine Finset.mem_filter.mpr ⟨hz_mem, s, hs, applyWord A (w.take s) x₀, hsZ, ?_⟩
    exact (applyWord_take_split A w hs x₀).symm
  · push Not at hhitZ
    let B_steps : Finset ℕ := (Finset.range τ).filter (fun s =>
      w[s]? = some true ∧ χ (applyWord A (w.take s) x₀) = false ∧
      applyWord A (w.take s) x₀ ∉ U₀)
    have hnotB : ∀ s < τ, s ∉ B_steps → w[s]? = some true →
        χ (applyWord A (w.take s) x₀) = true ∨ applyWord A (w.take s) x₀ ∈ U₀ := by
      intro s hs hns hws
      simp only [B_steps, Finset.mem_filter, Finset.mem_range, hs, hws, true_and, not_and,
        not_not] at hns
      by_cases hχ : χ (applyWord A (w.take s) x₀) = true
      · exact Or.inl hχ
      · exact Or.inr (hns (Bool.eq_false_iff.mpr hχ))
    by_cases hno_early : ∀ s ∈ B_steps, t_e ≤ s
    · right; right; left
      have hsurv := survivesInBUKilled_slice_of_forall A χ U₀ Z w t_e 0 x₀ (by omega)
        (fun s _ hs2 => hhitZ s (by omega))
        (fun s _ hs2 hws => hnotB s (by omega) (fun hmem => by have := hno_early s hmem; omega) hws)
      simpa [List.drop_zero, List.take_zero, applyWord_nil] using hsurv
    · push Not at hno_early
      rcases hno_early with ⟨s0, hs0_mem, hs0_lt⟩
      have hne : B_steps.Nonempty := ⟨s0, hs0_mem⟩
      set s_first := B_steps.min' hne
      set s_last := B_steps.max' hne
      have hs_first_lt : s_first < t_e := lt_of_le_of_lt (Finset.min'_le B_steps s0 hs0_mem) hs0_lt
      by_cases hlast_lt : s_last < 8 * t_e
      · right; right; right; left
        exact survivesInBUKilled_slice_of_forall A χ U₀ Z w t_e (8 * t_e) x₀ (by omega)
          (fun s _ hs2 => hhitZ s (by omega))
          (fun s hs1 hs2 hws => hnotB s (by omega)
            (fun hmem => by have := Finset.le_max' B_steps s hmem; omega) hws)
      · have hs_last_ge : 8 * t_e ≤ s_last := Nat.le_of_not_lt hlast_lt
        have hs_last_mem : s_last ∈ B_steps := Finset.max'_mem B_steps hne
        have hs_last_spec := Finset.mem_filter.mp hs_last_mem
        have hs_last_lt_τ : s_last < τ := Finset.mem_range.mp hs_last_spec.1
        by_cases hlast_fresh : applyWord A (w.take s_last) x₀ ∈ freshAt A χ S₀ U₀ w s_last
        · right; right; right; right
          refine ⟨s_last, hs_last_lt_τ, hs_last_spec.2.1, hlast_fresh, ?_⟩
          have hnext : A true (applyWord A (w.take s_last) x₀) =
              applyWord A (w.take (s_last + 1)) x₀ := by
            have hlt : s_last < w.length := by omega
            have hwa : w[s_last] = true := by
              have hq := hs_last_spec.2.1
              rw [List.getElem?_eq_getElem hlt] at hq
              exact Option.some.inj hq
            rw [list_take_succ_of_lt hlt, applyWord_append, hwa]; simp [applyWord]
          rw [hnext]
          exact survivesInBU_slice_of_forall A χ U₀ w (τ - (s_last + 1)) (s_last + 1) x₀
            (by omega)
            (fun s hs1 hs2 hws => hnotB s (by omega)
              (fun hmem => by have := Finset.le_max' B_steps s hmem; omega) hws)
        · have hhop_of_consec : ∀ s t, s ∈ B_steps → t ∈ B_steps → s < t →
              (∀ r ∈ B_steps, ¬ (s < r ∧ r < t)) →
              applyWord A (w.take t) x₀ ∉ freshAt A χ S₀ U₀ w t →
              isDeltaUHop A χ S₀ U₀ w s t
                (applyWord A (w.take s) x₀) (applyWord A (w.take t) x₀) := by
            intro s t hs_m ht_m hst hno_mid ht_nf
            have hs_sp := Finset.mem_filter.mp hs_m
            have ht_sp := Finset.mem_filter.mp ht_m
            have hs_lt_τ : s < τ := Finset.mem_range.mp hs_sp.1
            have ht_lt_τ : t < τ := Finset.mem_range.mp ht_sp.1
            have hs_lt_w : s < w.length := by omega
            have ht_lt_w : t < w.length := by omega
            have hu_S : applyWord A (w.take s) x₀ ∈ detStateAt A χ S₀ U₀ w s :=
              applyWord_mem_detStateAt A χ S₀ U₀ w s hx₀
            have hv_S : applyWord A (w.take t) x₀ ∈ detStateAt A χ S₀ U₀ w t :=
              applyWord_mem_detStateAt A χ S₀ U₀ w t hx₀
            have hu_rev : applyWord A (w.take s) x₀ ∈ detRevAt A χ S₀ U₀ w (s + 1) \ U₀ := by
              refine Finset.mem_sdiff.mpr ⟨?_, hs_sp.2.2.2⟩
              rw [mem_detRevAt_succ_iff A χ S₀ U₀ w hs_lt_w]
              exact Or.inr ⟨hs_sp.2.1, hu_S, hs_sp.2.2.1⟩
            have hv_rev : applyWord A (w.take t) x₀ ∈ detRevAt A χ S₀ U₀ w t \ U₀ := by
              refine Finset.mem_sdiff.mpr ⟨?_, ht_sp.2.2.2⟩
              simp only [freshAt, freshRedSet, Finset.mem_filter, hv_S, ht_sp.2.2.1, true_and,
                not_not] at ht_nf
              exact ht_nf
            have hnext : A true (applyWord A (w.take s) x₀) = applyWord A (w.take (s + 1)) x₀ := by
              have hwa : w[s] = true := by
                have hq := hs_sp.2.1
                rw [List.getElem?_eq_getElem hs_lt_w] at hq
                exact Option.some.inj hq
              rw [list_take_succ_of_lt hs_lt_w, applyWord_append, hwa]; simp [applyWord]
            refine ⟨hst, ht_lt_w, hs_sp.2.1, ht_sp.2.1, hu_S, hu_rev, ?_, ?_, hv_rev⟩
            · rw [hnext]
              exact survivesInBU_slice_of_forall A χ U₀ w (t - (s + 1)) (s + 1) x₀
                (by omega)
                (fun r hr1 hr2 hwr => hnotB r (by omega)
                  (fun hmem => hno_mid r hmem ⟨by omega, by omega⟩) hwr)
            · rw [hnext]
              exact (applyWord_take_split A w (by omega) x₀).symm
          by_cases hex_fresh : ∃ s ∈ B_steps, applyWord A (w.take s) x₀ ∈ freshAt A χ S₀ U₀ w s
          · right; left
            let F_steps := B_steps.filter (fun s =>
              applyWord A (w.take s) x₀ ∈ freshAt A χ S₀ U₀ w s)
            have hFne : F_steps.Nonempty := by
              rcases hex_fresh with ⟨s, hs, hf⟩
              exact ⟨s, Finset.mem_filter.mpr ⟨hs, hf⟩⟩
            set s_star := F_steps.max' hFne
            have hs_star_F : s_star ∈ F_steps := Finset.max'_mem F_steps hFne
            have hs_star_B : s_star ∈ B_steps := (Finset.mem_filter.mp hs_star_F).1
            have hs_star_fresh : applyWord A (w.take s_star) x₀ ∈
                freshAt A χ S₀ U₀ w s_star := (Finset.mem_filter.mp hs_star_F).2
            have hs_star_lt_last : s_star < s_last := by
              have hle : s_star ≤ s_last := Finset.le_max' B_steps s_star hs_star_B
              exact lt_of_le_of_ne hle (fun heq => hlast_fresh (heq ▸ hs_star_fresh))
            let After := B_steps.filter (fun r => s_star < r)
            have hAne : After.Nonempty := ⟨s_last, Finset.mem_filter.mpr ⟨hs_last_mem, hs_star_lt_last⟩⟩
            set s_next := After.min' hAne
            have hs_next_A : s_next ∈ After := Finset.min'_mem After hAne
            have hs_next_B : s_next ∈ B_steps := (Finset.mem_filter.mp hs_next_A).1
            have hs_star_lt_next : s_star < s_next := (Finset.mem_filter.mp hs_next_A).2
            have hs_next_lt_τ : s_next < τ := Finset.mem_range.mp (Finset.mem_filter.mp hs_next_B).1
            have hs_next_nf : applyWord A (w.take s_next) x₀ ∉ freshAt A χ S₀ U₀ w s_next := by
              intro hf
              have hle : s_next ≤ s_star := Finset.le_max' F_steps s_next
                (Finset.mem_filter.mpr ⟨hs_next_B, hf⟩)
              omega
            have hno_mid : ∀ r ∈ B_steps, ¬ (s_star < r ∧ r < s_next) := by
              intro r hr ⟨h1, h2⟩
              have hle : s_next ≤ r := Finset.min'_le After r (Finset.mem_filter.mpr ⟨hr, h1⟩)
              omega
            have hhop := hhop_of_consec s_star s_next hs_star_B hs_next_B hs_star_lt_next hno_mid hs_next_nf
            have hnot_echo : ¬ isEcho4b A χ S₀ U₀ w s_star s_next
                (applyWord A (w.take s_star) x₀) (applyWord A (w.take s_next) x₀) := by
              rintro ⟨s'_a, hs'_lt, _, _, hu_rev', _, _, hw_eq⟩
              have hs_star_lt_w : s_star < w.length := by
                have := Finset.mem_range.mp (Finset.mem_filter.mp hs_star_B).1; omega
              have hta_lt : detRevTime A χ S₀ U₀ w (applyWord A (w.take s_next) x₀) < s_next :=
                (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w s_next (by omega) _ hhop.2.2.2.2.2.2.2.2).1
              have hrev_u : detRevTime A χ S₀ U₀ w (applyWord A (w.take s_star) x₀) = s_star :=
                detRevTime_eq_of_freshAt A χ S₀ U₀ w hs_star_lt_w hhop.2.2.1 hs_star_fresh
              have hrev_le : detRevTime A χ S₀ U₀ w (applyWord A (w.take s_star) x₀) < s'_a + 1 :=
                (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w (s'_a + 1) (by omega) _ hu_rev').1
              have hlen_eq : ((w.drop (s'_a + 1)).take
                  (detRevTime A χ S₀ U₀ w (applyWord A (w.take s_next) x₀) - (s'_a + 1))).length =
                  ((w.drop (s_star + 1)).take (s_next - (s_star + 1))).length :=
                congrArg List.length hw_eq
              simp only [List.length_take, List.length_drop] at hlen_eq
              omega
            refine Finset.mem_filter.mpr ⟨hz_mem, s_star, s_next,
              applyWord A (w.take s_star) x₀, applyWord A (w.take s_next) x₀,
              hs_next_lt_τ, ⟨hhop, hnot_echo⟩, ?_⟩
            exact (applyWord_take_split A w (le_of_lt hs_next_lt_τ) x₀).symm
          · push Not at hex_fresh
            let L_steps := B_steps.sort (· ≤ ·)
            have hL_len : L_steps.length = B_steps.card := Finset.length_sort _
            have hL_sorted : L_steps.Pairwise (· < ·) :=
              ((Finset.pairwise_sort B_steps (· ≤ ·)).and (B_steps.sort_nodup (· ≤ ·))).imp
                fun h => lt_of_le_of_ne h.1 h.2
            have hL_mem : ∀ j (hj : j < L_steps.length), L_steps[j] ∈ B_steps := fun j hj =>
              (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
            have hL_consec : ∀ j (hj : j + 1 < L_steps.length),
                isDeltaUHop A χ S₀ U₀ w L_steps[j] L_steps[j + 1]
                  (applyWord A (w.take L_steps[j]) x₀)
                  (applyWord A (w.take L_steps[j + 1]) x₀) := by
              intro j hj
              have hj0 : j < L_steps.length := Nat.lt_of_succ_lt hj
              have hlt : L_steps[j] < L_steps[j + 1] := List.pairwise_iff_getElem.mp hL_sorted j (j + 1) hj0 hj (Nat.lt_succ_self j)
              have hno_mid : ∀ r ∈ B_steps, ¬ (L_steps[j] < r ∧ r < L_steps[j + 1]) := by
                intro r hr ⟨h1, h2⟩
                have hrL : r ∈ L_steps := (Finset.mem_sort (· ≤ ·)).mpr hr
                rcases List.mem_iff_getElem.mp hrL with ⟨idx, hidx, rfl⟩
                by_cases hle : idx ≤ j
                · rcases eq_or_lt_of_le hle with rfl | hlt_ij
                  · omega
                  · have := List.pairwise_iff_getElem.mp hL_sorted idx j hidx hj0 hlt_ij; omega
                · have hge : j + 1 ≤ idx := by omega
                  rcases eq_or_lt_of_le hge with rfl | hlt_ji
                  · omega
                  · have := List.pairwise_iff_getElem.mp hL_sorted (j + 1) idx hj hidx hlt_ji; omega
              exact hhop_of_consec _ _ (hL_mem j hj0) (hL_mem (j + 1) hj) hlt hno_mid
                (hex_fresh _ (hL_mem (j + 1) hj))
            by_cases hex_rare : ∃ j, ∃ hj : j + 1 < L_steps.length,
                ¬ isEcho4b A χ S₀ U₀ w L_steps[j] L_steps[j + 1]
                  (applyWord A (w.take L_steps[j]) x₀)
                  (applyWord A (w.take L_steps[j + 1]) x₀)
            · right; left
              rcases hex_rare with ⟨j, hj, hnecho⟩
              have ht_lt_τ : L_steps[j + 1] < τ :=
                Finset.mem_range.mp (Finset.mem_filter.mp (hL_mem (j + 1) hj)).1
              refine Finset.mem_filter.mpr ⟨hz_mem, L_steps[j], L_steps[j + 1],
                applyWord A (w.take L_steps[j]) x₀, applyWord A (w.take L_steps[j + 1]) x₀,
                ht_lt_τ, ⟨hL_consec j hj, hnecho⟩, ?_⟩
              exact (applyWord_take_split A w (le_of_lt ht_lt_τ) x₀).symm
            · push Not at hex_rare
              exfalso
              apply hmon
              have hL_ge2 : 2 ≤ L_steps.length := by
                have hne_pair : s_first ≠ s_last := by omega
                have hcard_ge2 : 2 ≤ B_steps.card := by
                  have hsub : ({s_first, s_last} : Finset ℕ) ⊆ B_steps := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact Finset.min'_mem B_steps hne
                    · exact hs_last_mem
                  calc 2 = ({s_first, s_last} : Finset ℕ).card := (Finset.card_pair hne_pair).symm
                    _ ≤ B_steps.card := Finset.card_le_card hsub
                omega
              have hL_first : L_steps[0]'(by omega) = s_first := by
                apply le_antisymm
                · have hs_in : s_first ∈ L_steps := (Finset.mem_sort (· ≤ ·)).mpr (Finset.min'_mem B_steps hne)
                  rcases List.mem_iff_getElem.mp hs_in with ⟨idx, hidx, hval⟩
                  rcases Nat.eq_zero_or_pos idx with rfl | hpos
                  · exact le_of_eq hval
                  · exact le_of_lt (hval ▸ List.pairwise_iff_getElem.mp hL_sorted 0 idx (by omega) hidx hpos)
                · exact Finset.min'_le B_steps _ (hL_mem 0 (by omega))
              have hL_last : L_steps[L_steps.length - 1]'(by omega) = s_last := by
                apply le_antisymm
                · exact Finset.le_max' B_steps _ (hL_mem (L_steps.length - 1) (by omega))
                · have hs_in : s_last ∈ L_steps := (Finset.mem_sort (· ≤ ·)).mpr hs_last_mem
                  rcases List.mem_iff_getElem.mp hs_in with ⟨idx, hidx, hval⟩
                  by_cases heq : idx = L_steps.length - 1
                  · simp only [← heq, hval]; exact le_rfl
                  · have hlt : idx < L_steps.length - 1 := by omega
                    exact le_of_lt (hval ▸ List.pairwise_iff_getElem.mp hL_sorted idx (L_steps.length - 1) hidx (by omega) hlt)
              let lagAt (j : ℕ) (hj : j < L_steps.length) : ℕ :=
                L_steps[j] - detRevTime A χ S₀ U₀ w (applyWord A (w.take L_steps[j]) x₀)
              have hecho_step : ∀ j (hj : j + 1 < L_steps.length),
                  lagAt (j + 1) hj ≤ lagAt j (Nat.lt_of_succ_lt hj) ∧
                  1 ≤ lagAt (j + 1) hj ∧
                  (∀ k, L_steps[j] < k → k ≤ L_steps[j + 1] →
                    w[k]? = w[k - lagAt (j + 1) hj]?) := by
                intro j hj
                have hj0 : j < L_steps.length := Nat.lt_of_succ_lt hj
                have hhop := hL_consec j hj
                rcases hex_rare j hj with ⟨s'_a, hs'_lt, _, _, hu_rev', _, _, hw_eq⟩
                set s := L_steps[j]
                set t := L_steps[j + 1]
                set t_a := detRevTime A χ S₀ U₀ w (applyWord A (w.take t) x₀)
                have ht_lt_w : t < w.length := hhop.2.1
                have hs_lt_t : s < t := hhop.1
                have hta_spec := detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w t
                  (le_of_lt ht_lt_w) _ hhop.2.2.2.2.2.2.2.2
                have hta_lt_t : t_a < t := hta_spec.1
                have hu_ta_lt : detRevTime A χ S₀ U₀ w (applyWord A (w.take s) x₀) < s'_a + 1 :=
                  (detRevTime_spec_of_mem_sdiff A χ S₀ U₀ w (s'_a + 1) (by omega) _ hu_rev').1
                have hlen_eq : ((w.drop (s'_a + 1)).take (t_a - (s'_a + 1))).length =
                    ((w.drop (s + 1)).take (t - (s + 1))).length := congrArg List.length hw_eq
                simp only [List.length_take, List.length_drop] at hlen_eq
                have hdiff_eq : t - t_a = s - s'_a := by omega
                have hlag_eq : lagAt (j + 1) hj = t - t_a := rfl
                refine ⟨?_, by omega, fun k hk1 hk2 => ?_⟩
                · change t - t_a ≤ s - detRevTime A χ S₀ U₀ w (applyWord A (w.take s) x₀)
                  omega
                rcases eq_or_lt_of_le hk2 with rfl | hk_lt
                · have hsub : t - lagAt (j + 1) hj = t_a := by omega
                  rw [hsub, hhop.2.2.2.1, hta_spec.2.1]
                · set idx := k - (s + 1)
                  have hidx_lt : idx < t - (s + 1) := by omega
                  have hget_eq : ((w.drop (s'_a + 1)).take (t_a - (s'_a + 1)))[idx]? =
                      ((w.drop (s + 1)).take (t - (s + 1)))[idx]? := by rw [hw_eq]
                  have h1 : ((w.drop (s'_a + 1)).take (t_a - (s'_a + 1)))[idx]? =
                      w[s'_a + 1 + idx]? := by
                    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
                  have h2 : ((w.drop (s + 1)).take (t - (s + 1)))[idx]? = w[s + 1 + idx]? := by
                    rw [List.getElem?_take_of_lt hidx_lt, List.getElem?_drop]
                  rw [h1, h2] at hget_eq
                  have hk_eq1 : s + 1 + idx = k := by omega
                  have hk_eq2 : s'_a + 1 + idx = k - lagAt (j + 1) hj := by omega
                  rw [hk_eq1, hk_eq2] at hget_eq
                  exact hget_eq.symm
              have hlag_anti : ∀ j₁ j₂ (hj₁ : j₁ < L_steps.length) (hj₂ : j₂ < L_steps.length),
                  j₁ ≤ j₂ → lagAt j₂ hj₂ ≤ lagAt j₁ hj₁ := by
                intro j₁ j₂ hj₁ hj₂ hle
                induction j₂ with
                | zero =>
                    have : j₁ = 0 := by omega
                    subst this; exact le_rfl
                | succ j₂ ih =>
                    rcases eq_or_lt_of_le hle with rfl | hlt
                    · exact le_rfl
                    · exact le_trans (hecho_step j₂ hj₂).1 (ih (Nat.lt_of_succ_lt hj₂) (Nat.le_of_lt_succ hlt))
              have hfind_j : ∀ i : Fin (7 * t_e),
                  ∃ j : ℕ, ∃ hj : j + 1 < L_steps.length,
                    L_steps[j]'(Nat.lt_of_succ_lt hj) < t_e + i.1 ∧
                    t_e + i.1 ≤ L_steps[j + 1]'hj := by
                intro i
                have hgt0 : L_steps[0]'(by omega) < t_e + i.1 := by rw [hL_first]; omega
                have hle_end : t_e + i.1 ≤ L_steps[L_steps.length - 1]'(by omega) := by
                  rw [hL_last]; omega
                have hex : ∃ m, ∃ hm : m < L_steps.length, t_e + i.1 ≤ L_steps[m]'hm :=
                  ⟨L_steps.length - 1, by omega, hle_end⟩
                set m := Nat.find hex
                obtain ⟨hm, hle_m⟩ := Nat.find_spec hex
                have hm_pos : 0 < m := by
                  by_contra h0
                  have hm0 : Nat.find hex = 0 := by omega
                  simp only [hm0] at hle_m
                  omega
                refine ⟨m - 1, by omega, ?_, by convert hle_m using 2; omega⟩
                by_contra hge
                have hle_prev : t_e + i.1 ≤ L_steps[m - 1]'(by omega) := Nat.le_of_not_lt hge
                have := Nat.find_min hex (m := m - 1) (by omega)
                exact this ⟨by omega, hle_prev⟩
              let jOf (i : Fin (7 * t_e)) : ℕ := Classical.choose (hfind_j i)
              have hjOf_lt (i : Fin (7 * t_e)) : jOf i + 1 < L_steps.length :=
                (Classical.choose_spec (hfind_j i)).1
              have hjOf_bounds (i : Fin (7 * t_e)) :
                  L_steps[jOf i]'(Nat.lt_of_succ_lt (hjOf_lt i)) < t_e + i.1 ∧
                  t_e + i.1 ≤ L_steps[jOf i + 1]'(hjOf_lt i) :=
                (Classical.choose_spec (hfind_j i)).2
              refine ⟨fun i => lagAt (jOf i + 1) (hjOf_lt i), ?_, ?_, ?_⟩
              · intro i
                refine ⟨(hecho_step (jOf i) (hjOf_lt i)).2.1, ?_⟩
                have hle0 := hlag_anti 0 (jOf i + 1) (by omega) (hjOf_lt i) (Nat.zero_le _)
                have hlag0 : lagAt 0 (by omega) ≤ t_e - 1 := by
                  dsimp only [lagAt]; rw [hL_first]; omega
                exact le_trans hle0 hlag0
              · intro i₁ i₂ hi
                have hj_le : jOf i₁ ≤ jOf i₂ := by
                  by_contra hgt
                  have h1 : jOf i₂ + 1 ≤ jOf i₁ := by omega
                  have h2 : L_steps[jOf i₂ + 1]'(hjOf_lt i₂) ≤
                      L_steps[jOf i₁]'(Nat.lt_of_succ_lt (hjOf_lt i₁)) := by
                    rcases eq_or_lt_of_le h1 with heq | hlt
                    · simp only [heq]; exact le_rfl
                    · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted _ _ _ _ hlt)
                  have hb1 := (hjOf_bounds i₁).1
                  have hb2 := (hjOf_bounds i₂).2
                  have : i₁.1 ≤ i₂.1 := hi
                  omega
                exact hlag_anti (jOf i₁ + 1) (jOf i₂ + 1) (hjOf_lt i₁) (hjOf_lt i₂) (by omega)
              · intro i
                exact (hecho_step (jOf i) (hjOf_lt i)).2.2 (t_e + i.1)
                  (hjOf_bounds i).1 (hjOf_bounds i).2

/-- Key deterministic covering lemma instantiated on any `Y_t` and `w` matching `mb.1` on `[0, L_macro]`. -/
lemma trajectory_cover_of_monotoneLagFree {n : ℕ} [NeZero n] {δ₀ : ℝ}
    {m : Fin (M_epochs n)} (D : MacroGoodData n δ₀ m)
    (Z : Finset (Fin n)) (Y Y_t : D.R_fresh → Fin n) (mb : MacroBlockAux n δ₀ (m.1 + 1))
    (w : List Bool) (τ : ℕ) (hτ_ge : tPad n ≤ τ) (hτ_w : τ ≤ w.length)
    (hw_pad : ∀ k ≤ L_macro n, w.take k = (List.ofFn mb.1).take k)
    (hmon : monotoneLagFree (tEarly n) w)
    (hdiff_late : detStateAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old w (tLate n) =
      detStateAt (patchDFA D.A₀ D.R_fresh Y_t) D.χ₀ D.S₀ D.U_old w (tLate n))
    (x₀ : Fin n) (hx₀ : x₀ ∈ D.S₀) :
    let A_t := patchDFA D.A₀ D.R_fresh Y_t
    applyWord A_t (w.take τ) x₀ ∈ HqSet A_t D.χ₀ D.S₀ D.U_old Z w τ ∨
    applyWord A_t (w.take τ) x₀ ∈ rareHopEndStates A_t D.χ₀ D.S₀ D.U_old w τ ∨
    applyWord A_t (w.take τ) x₀ ∈ (surv1Set D Z mb).image (applyWord A_t (w.take τ)) ∨
    applyWord A_t (w.take τ) x₀ ∈
      (surv2Set D Z Y mb).image (applyWord A_t ((w.drop (tLate n)).take (τ - tLate n))) ∨
    (∃ t < τ, w[t]? = some true ∧
      applyWord A_t (w.take t) x₀ ∈ freshAt A_t D.χ₀ D.S₀ D.U_old w t ∧
      survivesInBU A_t D.χ₀ D.U_old ((w.drop (t + 1)).take (τ - (t + 1)))
        (A_t true (applyWord A_t (w.take t) x₀))) := by
  classical
  intro A_t
  have hcov := trajectory_cover_abstract A_t D.χ₀ D.S₀ D.U_old Z w (tEarly n) τ
    (by unfold tPad at hτ_ge; exact hτ_ge) hτ_w hmon x₀ hx₀
  rcases hcov with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · right; right; left
    have htE_le_Lm : tEarly n ≤ L_macro n := by unfold L_macro tPad; omega
    have hcongr := patchDFA_agrees_on_BU D Y_t
    have htake_eq : w.take (tEarly n) = (List.ofFn mb.1).take (tEarly n) := hw_pad (tEarly n) htE_le_Lm
    have hsurv_A0 : survivesInBUKilled D.A₀ D.χ₀ D.U_old Z ((List.ofFn mb.1).take (tEarly n)) x₀ := by
      rw [htake_eq] at h3
      exact (survivesInBUKilled_of_congr hcongr.1 hcongr.2 _ x₀).1.mp h3
    have hx0_nZ : x₀ ∉ Z := survivesInBUKilled_not_mem_Z hsurv_A0
    have hx0_s1 : x₀ ∈ surv1Set D Z mb :=
      (mem_surv1Set D Z mb x₀).mpr ⟨Finset.mem_sdiff.mpr ⟨hx₀, hx0_nZ⟩, hsurv_A0⟩
    exact Finset.mem_image.mpr ⟨x₀, hx0_s1, rfl⟩
  · right; right; right; left
    have htLate_le_τ : tLate n ≤ τ := by unfold tLate tPad at *; omega
    have htPad_le_Lm : tLate n + tEarly n ≤ L_macro n := by unfold L_macro tPad tLate; omega
    have hcongr := patchDFA_agrees_on_BU D Y_t
    have hslice_eq : (w.drop (tLate n)).take (tEarly n) =
        ((List.ofFn mb.1).drop (tLate n)).take (tEarly n) := by
      have h1 : w.take (tLate n + tEarly n) = (List.ofFn mb.1).take (tLate n + tEarly n) :=
        hw_pad _ htPad_le_Lm
      have h2 : ∀ l : List Bool, (l.drop (tLate n)).take (tEarly n) =
          (l.take (tLate n + tEarly n)).drop (tLate n) := fun l => by
        rw [List.drop_take, Nat.add_sub_cancel_left]
      rw [h2, h2, h1]
    have hsurv_A0 : survivesInBUKilled D.A₀ D.χ₀ D.U_old Z
        (((List.ofFn mb.1).drop (tLate n)).take (tEarly n))
        (applyWord A_t (w.take (tLate n)) x₀) := by
      have h4' : survivesInBUKilled A_t D.χ₀ D.U_old Z
          ((w.drop (tLate n)).take (tEarly n)) (applyWord A_t (w.take (tLate n)) x₀) := h4
      rw [hslice_eq] at h4'
      exact (survivesInBUKilled_of_congr hcongr.1 hcongr.2 _ _).1.mp h4'
    have hxL_nZ : applyWord A_t (w.take (tLate n)) x₀ ∉ Z := survivesInBUKilled_not_mem_Z hsurv_A0
    have hxL_mem : applyWord A_t (w.take (tLate n)) x₀ ∈ surv2Base D Z Y mb.1 := by
      have hmem_At : applyWord A_t (w.take (tLate n)) x₀ ∈
          detStateAt A_t D.χ₀ D.S₀ D.U_old w (tLate n) :=
        applyWord_mem_detStateAt A_t D.χ₀ D.S₀ D.U_old w (tLate n) hx₀
      have hmem_A : applyWord A_t (w.take (tLate n)) x₀ ∈
          detStateAt (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old w (tLate n) := by
        rwa [hdiff_late]
      have htake_L : w.take (tLate n) = (List.ofFn mb.1).take (tLate n) := hw_pad (tLate n) (by omega)
      rw [mem_surv2Base]
      refine ⟨?_, hxL_nZ⟩
      unfold detStateAt at hmem_A ⊢
      rwa [← htake_L]
    have hxL_s2 : applyWord A_t (w.take (tLate n)) x₀ ∈ surv2Set D Z Y mb :=
      (mem_surv2Set D Z Y mb _).mpr ⟨hxL_mem, hsurv_A0⟩
    exact Finset.mem_image.mpr ⟨applyWord A_t (w.take (tLate n)) x₀, hxL_s2,
      (applyWord_take_split A_t w htLate_le_τ x₀).symm⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))


end SzykulaAvgReset.Step3
