module

public import Phase2Core

@[expose] public section

/-!
# Phase2Prop64Defs: Shared Local Trajectory, Resampling & Rare-Hop Definitions for Proposition 6.4

Defines the canonical local macro-block objects shared across the four Proposition 6.4 modules
(`Phase2RN`, `Phase2Step1`, `Phase2Step2`, `Phase2Step3`):
- `localWord`, `localWinners`, `localWordFn`, and `localRun_eq_detRun_localWord`.
- Resampled fresh targets `tildeY`, extended coupling space `localExtProb`, and independent
  reference space `localIndProb`.
- Deterministic trajectory sets (`freshAt`, `firstFreshAt`, `freshBirthBlue`, `freshBirthUold`,
  `freshRemAt`), `ΔŨ`-hops / 4b echoes / rare-hop end states, and `goodTildeBlock`.
- `isHitStepAt` and `localStarvedCount`.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Section 1: Local Emitted Word, Winners & Deterministic Equivalence -/

/-- Pair `(W_alg, M_win)` of the length-`L` emitted word and the hit-winner set in macro-block `q`. -/
noncomputable def localWordAndWinners {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) : List Bool × Finset (Fin n) :=
  let A := patchDFA D.A₀ D.R_fresh Y
  let w_pad := List.ofFn mb.1
  let r_pad := detRun A D.χ₀ D.S₀ D.U_old w_pad
  let r_steps := stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2
  (w_pad ++ r_steps.2.2.1, r_steps.2.2.2)

/-- Length-`L` emitted word `W_alg` of macro-block `q` under `(Y, mb)`. -/
noncomputable def localWord {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) : List Bool :=
  (localWordAndWinners D Y mb).1

/-- Union `M_win(q)` of all hit-winner pairs across the `B_macro` steps of macro-block `q`. -/
noncomputable def localWinners {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) : Finset (Fin n) :=
  (localWordAndWinners D Y mb).2

lemma localWord_length {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    (localWord D Y mb).length = macroBlockLen n δ₀ (m.1 + 1) := by
  unfold localWord localWordAndWinners macroBlockLen
  dsimp only
  have hsub : D.U_old ⊆ (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn mb.1)).2 :=
    detRun_U_subset (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn mb.1)
  have hspec := stepsRun_spec D (patchDFA D.A₀ D.R_fresh Y) (B_macro n) mb.2
    (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn mb.1)).1
    (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old (List.ofFn mb.1)).2 hsub
  simp [List.length_append, List.length_ofFn, hspec.1]

/-- Function view `Fin L → Bool` of `localWord D Y mb`. -/
noncomputable def localWordFn {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool :=
  fun i => (localWord D Y mb)[i.1]'(by rw [localWord_length]; exact i.isLt)

lemma list_ofFn_localWordFn {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    List.ofFn (localWordFn D Y mb) = localWord D Y mb := by
  apply List.ext_getElem
  · simp [localWord_length]
  · intro i h1 h2; simp [localWordFn]

private lemma localRun_pad_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    ∀ τ ≤ L_macro n,
      ((localRun D Y mb τ).S, (localRun D Y mb τ).U) =
        detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old ((List.ofFn mb.1).take τ) := by
  intro τ hτ
  induction τ with
  | zero => simp [localRun, detRun]
  | succ τ ih =>
      have hτ_lt : τ < L_macro n := Nat.lt_of_succ_le hτ
      have hprev := ih (Nat.le_of_succ_le hτ)
      have htake : (List.ofFn mb.1).take (τ + 1) = (List.ofFn mb.1).take τ ++ [mb.1 ⟨τ, hτ_lt⟩] := by
        have hlt : τ < (List.ofFn mb.1).length := by simpa [List.length_ofFn] using hτ_lt
        rw [List.take_succ_eq_append_getElem hlt]
        simp
      rw [htake, detRun_append, ← hprev]
      change ((localStep δ₀ m (patchDFA D.A₀ D.R_fresh Y) D.χ₀ mb τ (localRun D Y mb τ)).S,
        (localStep δ₀ m (patchDFA D.A₀ D.R_fresh Y) D.χ₀ mb τ (localRun D Y mb τ)).U) = _
      unfold localStep
      simp [hτ_lt, detRun]

private lemma localRun_step_inner_eq {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) (k : Fin (B_macro n)) :
    let A := patchDFA D.A₀ D.R_fresh Y
    let dm := dEpoch n δ₀ (m.1 + 1)
    let t0 := L_macro n + k.1 * (1 + dm)
    let st0 := localRun D Y mb t0
    let res := localOneStep D A (mb.2 k) st0.S st0.U
    ∀ r ≤ 1 + dm,
      ((localRun D Y mb (t0 + r)).S, (localRun D Y mb (t0 + r)).U) =
        detRun A D.χ₀ st0.S st0.U (((mb.2 k).1 :: List.ofFn res.2.2.1).take r) ∧
      (1 ≤ r → (localRun D Y mb (t0 + r)).curU = (List.ofFn res.2.2.1).drop (r - 1)) := by
  classical
  intro A dm t0 st0 res r hr
  induction r with
  | zero =>
      exact ⟨by simp [detRun, st0], fun h => by omega⟩
  | succ r ih =>
      obtain ⟨ihSU, ihCur⟩ := ih (Nat.le_of_succ_le hr)
      cases r with
      | zero =>
          have hnotpad : ¬ (t0 < L_macro n) := by omega
          have hoff : t0 - L_macro n = k.1 * (1 + dm) := by omega
          have hmod0 : (t0 - L_macro n) % (1 + dm) = 0 := by rw [hoff]; exact Nat.mul_mod_left _ _
          have hdiv : (t0 - L_macro n) / (1 + dm) = k.1 := by
            rw [hoff, Nat.mul_div_cancel _ (by omega : 0 < 1 + dm)]
          have hk_lt : (t0 - L_macro n) / (1 + dm) < B_macro n := by rw [hdiv]; exact k.isLt
          have hfin : (⟨(t0 - L_macro n) / (1 + dm), hk_lt⟩ : Fin (B_macro n)) = k := Fin.ext hdiv
          have hstep : localRun D Y mb (t0 + 1) =
              { S := st0.S.image (A (mb.2 k).1)
                U := if (mb.2 k).1 then st0.U ∪ st0.S.filter (fun v => D.χ₀ v = false) else st0.U
                curU := List.ofFn res.2.2.1 } := by
            change localStep δ₀ m A D.χ₀ mb t0 st0 = _
            unfold localStep
            dsimp only
            rw [dif_neg hnotpad]
            have hmod0' : (t0 - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) = 0 := hmod0
            rw [if_pos hmod0']
            have hk_lt' : (t0 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)) < B_macro n := hk_lt
            rw [dif_pos hk_lt']
            have hfin_eq : (⟨(t0 - L_macro n) / (1 + dEpoch n δ₀ (m.1 + 1)), hk_lt'⟩ : Fin (B_macro n)) = k := hfin
            have hsub_k : ∀ k' : Fin (B_macro n), k' = k →
                ({ S := st0.S.image (A (mb.2 k').1)
                   U := if (mb.2 k').1 then st0.U ∪ st0.S.filter (fun v => D.χ₀ v = false) else st0.U
                   curU := List.ofFn (if hgood : goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧
                       sEpoch n δ₀ (m.1 + 1) < (st0.S.card : ℝ) ∧
                       rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet D.χ₀ st0.S st0.U).card ∧
                       (mb.2 k').1 = true then
                       let F' := firstKFinset (freshRedSet D.χ₀ st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1
                       let Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n := fun i => A true (F' i)
                       if hhit : mergePairCount A D.χ₀ (dEpoch n δ₀ (m.1 + 1)) Y' = 1 ∧
                           ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool, ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
                             ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A D.χ₀ u) ∨
                              (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A D.χ₀ u)) then
                         Classical.choose hhit.2
                       else sampleMiss (blueObs A D.χ₀) (rEpoch n δ₀ (m.1 + 1)) (mb.2 k').2.2
                     else (mb.2 k').2.1) } : LocalState n) =
                { S := st0.S.image (A (mb.2 k).1)
                  U := if (mb.2 k).1 then st0.U ∪ st0.S.filter (fun v => D.χ₀ v = false) else st0.U
                  curU := List.ofFn res.2.2.1 } := by
              intro k' hk'
              subst hk'
              have hu_eq : (if hgood : goodBlueEvent n (D_max n δ₀) A D.χ₀ ∧
                  sEpoch n δ₀ (m.1 + 1) < (st0.S.card : ℝ) ∧
                  rEpoch n δ₀ (m.1 + 1) ≤ (freshRedSet D.χ₀ st0.S st0.U).card ∧
                  (mb.2 k').1 = true then
                  let F' := firstKFinset (freshRedSet D.χ₀ st0.S st0.U) (rEpoch n δ₀ (m.1 + 1)) hgood.2.2.1
                  let Y' : Fin (rEpoch n δ₀ (m.1 + 1)) → Fin n := fun i => A true (F' i)
                  if hhit : mergePairCount A D.χ₀ (dEpoch n δ₀ (m.1 + 1)) Y' = 1 ∧
                      ∃ u : Fin (dEpoch n δ₀ (m.1 + 1)) → Bool, ∃ i j : Fin (rEpoch n δ₀ (m.1 + 1)), i < j ∧
                        ((Y' i < Y' j ∧ (Y' i, Y' j) ∈ minLexCell A D.χ₀ u) ∨
                         (Y' j < Y' i ∧ (Y' j, Y' i) ∈ minLexCell A D.χ₀ u)) then
                    Classical.choose hhit.2
                  else sampleMiss (blueObs A D.χ₀) (rEpoch n δ₀ (m.1 + 1)) (mb.2 k').2.2
                else (mb.2 k').2.1) = res.2.2.1 := by
                dsimp only [res, localOneStep]
                split_ifs <;> rfl
              rw [hu_eq]
            exact hsub_k _ hfin_eq
          rw [hstep]
          exact ⟨by simp [detRun], fun _ => by simp⟩
      | succ r' =>
          have hcur_eq : (localRun D Y mb (t0 + (r' + 1))).curU = (List.ofFn res.2.2.1).drop r' :=
            ihCur (Nat.succ_le_succ (Nat.zero_le r'))
          have hr'_lt : r' < dm := by omega
          have hnotpad : ¬ (t0 + (r' + 1) < L_macro n) := by omega
          have hoff : t0 + (r' + 1) - L_macro n = k.1 * (1 + dm) + (r' + 1) := by omega
          have hmod_ne : (t0 + (r' + 1) - L_macro n) % (1 + dm) ≠ 0 := by
            rw [hoff, mul_comm k.1 (1 + dm), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          have hstep : localRun D Y mb (t0 + (r' + 2)) =
              let st := localRun D Y mb (t0 + (r' + 1))
              let c := st.curU.headD false
              { S := st.S.image (A c)
                U := if c then st.U ∪ st.S.filter (fun v => D.χ₀ v = false) else st.U
                curU := st.curU.tail } := by
            change localStep δ₀ m A D.χ₀ mb (t0 + (r' + 1)) (localRun D Y mb (t0 + (r' + 1))) = _
            unfold localStep
            dsimp only
            rw [dif_neg hnotpad]
            have hmod_ne' : (t0 + (r' + 1) - L_macro n) % (1 + dEpoch n δ₀ (m.1 + 1)) ≠ 0 := hmod_ne
            rw [if_neg hmod_ne']
          have hhead : ((List.ofFn res.2.2.1).drop r').headD false = res.2.2.1 ⟨r', hr'_lt⟩ := by
            have hlt : r' < (List.ofFn res.2.2.1).length := by simpa [List.length_ofFn] using hr'_lt
            rw [list_drop_headD false _ r' hlt]; simp
          have htake : ((mb.2 k).1 :: List.ofFn res.2.2.1).take (r' + 2) =
              ((mb.2 k).1 :: List.ofFn res.2.2.1).take (r' + 1) ++ [res.2.2.1 ⟨r', hr'_lt⟩] := by
            have hlt : r' + 1 < ((mb.2 k).1 :: List.ofFn res.2.2.1).length := by
              simp [List.length_ofFn]; omega
            rw [List.take_succ_eq_append_getElem hlt]; simp
          rw [hstep]
          dsimp only
          rw [hcur_eq, hhead]
          refine ⟨?_, fun _ => by rw [List.tail_drop]; rfl⟩
          rw [htake, detRun_append, ← ihSU]
          simp [detRun]

private lemma stepsRun_split_prefix {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (A : BinaryDFA n) :
    ∀ (rem k : ℕ) (hk : k ≤ rem) (steps : Fin rem → StepAux n δ₀ (m.1 + 1))
      (S U : Finset (Fin n)),
      let r1 := stepsRun D A k (fun i => steps ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) S U
      let r2 := stepsRun D A (rem - k) (fun i => steps ⟨k + i.1, by omega⟩) r1.1 r1.2.1
      stepsRun D A rem steps S U = (r2.1, r2.2.1, r1.2.2.1 ++ r2.2.2.1, r1.2.2.2 ∪ r2.2.2.2) := by
  intro rem
  induction rem with
  | zero =>
      intro k hk steps S U
      have hk0 : k = 0 := by omega
      subst hk0
      simp [stepsRun]
  | succ rem ih =>
      intro k hk steps S U
      cases k with
      | zero =>
          dsimp only [stepsRun]
          have heq : (fun i : Fin (rem + 1) => steps ⟨0 + i.1, by omega⟩) = steps := by
            funext i; exact congrArg steps (Fin.ext (Nat.zero_add i.1))
          simp only [List.nil_append, Finset.empty_union, Nat.sub_zero, heq]
          rfl
      | succ k' =>
          have hk' : k' ≤ rem := by omega
          have hih := ih k' hk' (fun i => steps i.succ)
            (localOneStep D A (steps 0) S U).1 (localOneStep D A (steps 0) S U).2.1
          dsimp only [stepsRun] at hih ⊢
          have h1eq : (fun i : Fin k' => steps ⟨i.succ.1, Nat.lt_of_lt_of_le i.succ.isLt hk⟩) =
              (fun i : Fin k' => (fun j : Fin rem => steps j.succ) ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk'⟩) := by
            funext i; rfl
          have h2eq : (fun i : Fin (rem - k') => steps ⟨k' + 1 + i.1, by have := i.isLt; omega⟩) =
              (fun i : Fin (rem - k') => (fun j : Fin rem => steps j.succ) ⟨k' + i.1, by have := i.isLt; omega⟩) := by
            funext i; exact congrArg steps (Fin.ext (by dsimp only [Fin.succ]; omega))
          have hsub : rem + 1 - (k' + 1) = rem - k' := Nat.succ_sub_succ_eq_sub rem k'
          have hr2_eq : ∀ S' U',
              stepsRun D A (rem + 1 - (k' + 1)) (fun i => steps ⟨k' + 1 + i.1, by have := i.isLt; omega⟩) S' U' =
              stepsRun D A (rem - k') (fun i => (fun j : Fin rem => steps j.succ) ⟨k' + i.1, by have := i.isLt; omega⟩) S' U' := by
            intro S' U'
            have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
                (f₁ : Fin m₁ → StepAux n δ₀ (m.1 + 1)) (f₂ : Fin m₂ → StepAux n δ₀ (m.1 + 1)),
                (∀ i : Fin m₁, f₁ i = f₂ ⟨i.1, hm ▸ i.isLt⟩) →
                stepsRun D A m₁ f₁ S' U' = stepsRun D A m₂ f₂ S' U' := by
              intro m₁ m₂ hm; subst hm; intro f₁ f₂ hf
              have : f₁ = f₂ := funext fun i => hf i
              rw [this]
            exact hcast _ _ hsub _ _ (fun i => congrArg steps (Fin.ext (by dsimp only [Fin.succ]; omega)))
          rw [hih]
          simp only [h1eq]
          rw [hr2_eq]
          simp only [List.append_assoc, Finset.union_assoc]
          rfl

/-- Exact equivalence between `localRun` and `detRun` along prefixes of `localWord`. -/
lemma localRun_eq_detRun_localWord {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    ∀ τ ≤ macroBlockLen n δ₀ (m.1 + 1),
      (localRun D Y mb τ).S =
        (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old ((localWord D Y mb).take τ)).1 ∧
      (localRun D Y mb τ).U =
        (detRun (patchDFA D.A₀ D.R_fresh Y) D.χ₀ D.S₀ D.U_old ((localWord D Y mb).take τ)).2 := by
  set A := patchDFA D.A₀ D.R_fresh Y
  set dm := dEpoch n δ₀ (m.1 + 1)
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn mb.1 := ⟨_, rfl⟩
  let r_pad := detRun A D.χ₀ D.S₀ D.U_old w_pad
  have hUpad : D.U_old ⊆ r_pad.2 := detRun_U_subset A D.χ₀ D.S₀ D.U_old w_pad
  have hpad_len : w_pad.length = Lm := by rw [hw_pad, List.length_ofFn, hLm]
  -- Step checkpoints `k ≤ B_macro n` match `stepsRun` on the first `k` steps
  have hchk : ∀ k (hk : k ≤ B_macro n),
      let rk := stepsRun D A k (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) r_pad.1 r_pad.2
      ((localRun D Y mb (Lm + k * (1 + dm))).S,
       (localRun D Y mb (Lm + k * (1 + dm))).U) = (rk.1, rk.2.1) ∧
      (localWord D Y mb).take (Lm + k * (1 + dm)) = w_pad ++ rk.2.2.1 := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨?_, ?_⟩
        · have h0 := localRun_pad_eq D Y mb Lm (le_of_eq hLm)
          have htake0 : w_pad.take Lm = w_pad := List.take_of_length_le (le_of_eq hpad_len)
          rw [← hw_pad, htake0] at h0
          rw [Nat.zero_mul, Nat.add_zero]
          have hpair : ∀ (x : Finset (Fin n) × Finset (Fin n)), x = (x.1, x.2) := fun _ => rfl
          exact h0.trans (hpair r_pad)
        · unfold localWord localWordAndWinners
          dsimp only
          rw [← hw_pad, Nat.zero_mul, Nat.add_zero, List.take_left' hpad_len]
          simp [stepsRun]
    | succ k ih =>
        obtain ⟨ihSU, ihW⟩ := ih (Nat.le_of_succ_le hk)
        have hk_lt : k < B_macro n := Nat.lt_of_succ_le hk
        set kFin : Fin (B_macro n) := ⟨k, hk_lt⟩
        set rk := stepsRun D A k (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) r_pad.1 r_pad.2
        set rk1 := stepsRun D A (k + 1) (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) r_pad.1 r_pad.2
        have hsplit1 := stepsRun_split_prefix D A (k + 1) k (Nat.le_succ k)
          (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩) r_pad.1 r_pad.2
        have hstep1_eq : stepsRun D A (k + 1 - k) (fun i => mb.2 ⟨k + i.1, by omega⟩) rk.1 rk.2.1 =
            let res := localOneStep D A (mb.2 kFin) rk.1 rk.2.1
            (res.1, res.2.1, (mb.2 kFin).1 :: List.ofFn res.2.2.1, res.2.2.2) := by
          have h1 : k + 1 - k = 1 := by omega
          have hcast : ∀ (m₁ : ℕ) (hm : m₁ = 1) (f : Fin m₁ → StepAux n δ₀ (m.1 + 1)),
              f ⟨0, by omega⟩ = mb.2 kFin →
              stepsRun D A m₁ f rk.1 rk.2.1 =
              let res := localOneStep D A (mb.2 kFin) rk.1 rk.2.1
              (res.1, res.2.1, (mb.2 kFin).1 :: List.ofFn res.2.2.1, res.2.2.2) := by
            intro m₁ hm; subst hm; intro f hf
            have hf0 : f 0 = mb.2 kFin := hf
            simp [stepsRun, hf0]
          exact hcast _ h1 _ (congrArg mb.2 (Fin.ext (by simp [kFin])))
        have hrk1_eq : rk1 =
            let res := localOneStep D A (mb.2 kFin) rk.1 rk.2.1
            (res.1, res.2.1, rk.2.2.1 ++ ((mb.2 kFin).1 :: List.ofFn res.2.2.1), rk.2.2.2 ∪ res.2.2.2) := by
          dsimp only at hsplit1
          change rk1 = _
          rw [show rk1 = _ from hsplit1]
          simp only [rk, hstep1_eq]
        have hinner := (localRun_step_inner_eq D Y mb kFin (1 + dm) le_rfl).1
        simp only [← hLm] at hinner
        have ht_eq : Lm + (k + 1) * (1 + dm) = Lm + k * (1 + dm) + (1 + dm) := by ring
        have hS_eq : (localRun D Y mb (Lm + k * (1 + dm))).S = rk.1 := congrArg Prod.fst ihSU
        have hU_eq : (localRun D Y mb (Lm + k * (1 + dm))).U = rk.2.1 := congrArg Prod.snd ihSU
        have hlen_rk : rk.2.2.1.length = k * (1 + dm) := (stepsRun_spec D A k _ r_pad.1 r_pad.2 hUpad).1
        have hlen_rk1 : rk1.2.2.1.length = (k + 1) * (1 + dm) := (stepsRun_spec D A (k + 1) _ r_pad.1 r_pad.2 hUpad).1
        have hsplitB := stepsRun_split_prefix D A (B_macro n) (k + 1) hk mb.2 r_pad.1 r_pad.2
        have hW_full : localWord D Y mb =
            (w_pad ++ rk1.2.2.1) ++
              (stepsRun D A (B_macro n - (k + 1)) (fun i => mb.2 ⟨k + 1 + i.1, by omega⟩) rk1.1 rk1.2.1).2.2.1 := by
          unfold localWord localWordAndWinners
          dsimp only
          rw [← hw_pad]
          change w_pad ++ (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.2.1 = _
          rw [hsplitB]
          simp [rk1, List.append_assoc]
        refine ⟨?_, ?_⟩
        · rw [ht_eq, hinner]
          have htake_all : ((mb.2 kFin).1 :: List.ofFn
              (localOneStep D A (mb.2 kFin) (localRun D Y mb (Lm + k * (1 + dm))).S
                (localRun D Y mb (Lm + k * (1 + dm))).U).2.2.1).take (1 + dm) =
              (mb.2 kFin).1 :: List.ofFn
              (localOneStep D A (mb.2 kFin) (localRun D Y mb (Lm + k * (1 + dm))).S
                (localRun D Y mb (Lm + k * (1 + dm))).U).2.2.1 := by
            apply List.take_of_length_le; simp [dm]
          rw [htake_all, hS_eq, hU_eq]
          have hU_rk : D.U_old ⊆ rk.2.1 := by
            have hdet := (stepsRun_spec D A k
              (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)
              r_pad.1 r_pad.2 hUpad).2.1
            have h2 : rk.2.1 = (detRun A D.χ₀ r_pad.1 r_pad.2 rk.2.2.1).2 := congrArg Prod.snd hdet
            rw [h2]; exact Finset.Subset.trans hUpad (detRun_U_subset A D.χ₀ r_pad.1 r_pad.2 rk.2.2.1)
          have hspec1 := (localOneStep_winners_spec D A (mb.2 kFin) rk.1 rk.2.1 hU_rk).1
          rw [← hspec1, hrk1_eq]
        · rw [hW_full, List.take_left']
          simp [hpad_len, hlen_rk1]
  intro τ hτ
  by_cases hpad : τ ≤ Lm
  · have h1 := localRun_pad_eq D Y mb τ (hLm ▸ hpad)
    rw [← hw_pad] at h1
    have htake : (localWord D Y mb).take τ = w_pad.take τ := by
      unfold localWord localWordAndWinners
      dsimp only
      rw [← hw_pad, List.take_append_of_le_length (by omega)]
    rw [htake]
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  · have hτ_gt : Lm < τ := Nat.lt_of_not_ge hpad
    by_cases hτ_end : τ = macroBlockLen n δ₀ (m.1 + 1)
    · subst hτ_end
      have hB := hchk (B_macro n) le_rfl
      have hspecB := stepsRun_spec D A (B_macro n) mb.2 r_pad.1 r_pad.2 hUpad
      have htake_all : (localWord D Y mb).take (macroBlockLen n δ₀ (m.1 + 1)) = localWord D Y mb :=
        List.take_of_length_le (le_of_eq (localWord_length D Y mb))
      rw [htake_all]
      have hdet : detRun A D.χ₀ D.S₀ D.U_old (localWord D Y mb) =
          ((stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).1,
           (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.1) := by
        unfold localWord localWordAndWinners
        dsimp only
        rw [← hw_pad, detRun_append]
        exact hspecB.2.1.symm
      rw [hdet]
      have hmb_eq : macroBlockLen n δ₀ (m.1 + 1) = Lm + B_macro n * (1 + dm) := by
        rw [hLm]; rfl
      rw [hmb_eq]
      exact ⟨congrArg Prod.fst hB.1, congrArg Prod.snd hB.1⟩
    · have hτ_lt : τ < macroBlockLen n δ₀ (m.1 + 1) := Nat.lt_of_le_of_ne hτ hτ_end
      set off := τ - Lm
      set k := off / (1 + dm)
      set r := off % (1 + dm)
      have hk_lt : k < B_macro n := by
        have hoff_lt : off < B_macro n * (1 + dm) := by
          have : τ < Lm + B_macro n * (1 + dm) := by rw [hLm]; exact hτ_lt
          omega
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoff_lt)
      have hr_le : r ≤ 1 + dm := le_of_lt (Nat.mod_lt off (by omega : 0 < 1 + dm))
      have hτ_eq : τ = Lm + k * (1 + dm) + r := by
        have hdm_eq := Nat.div_add_mod off (1 + dm)
        have hcomm : (1 + dm) * k = k * (1 + dm) := Nat.mul_comm _ _
        change (1 + dm) * k + r = off at hdm_eq
        rw [hcomm] at hdm_eq
        omega
      set kFin : Fin (B_macro n) := ⟨k, hk_lt⟩
      obtain ⟨hSU_k, hW_k⟩ := hchk k (le_of_lt hk_lt)
      set rk := stepsRun D A k (fun i => mb.2 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (le_of_lt hk_lt)⟩) r_pad.1 r_pad.2
      have hdet_k : (rk.1, rk.2.1) = detRun A D.χ₀ D.S₀ D.U_old (w_pad ++ rk.2.2.1) := by
        rw [detRun_append]
        exact (stepsRun_spec D A k _ r_pad.1 r_pad.2 hUpad).2.1
      have hinner := (localRun_step_inner_eq D Y mb kFin r hr_le).1
      simp only [← hLm] at hinner
      have hsplitB := stepsRun_split_prefix D A (B_macro n) k (le_of_lt hk_lt) mb.2 r_pad.1 r_pad.2
      have htail_step :
          (stepsRun D A (B_macro n - k) (fun i => mb.2 ⟨k + i.1, by omega⟩) rk.1 rk.2.1).2.2.1 =
          ((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1) ++
            (stepsRun D A (B_macro n - k - 1) (fun i => mb.2 ⟨k + 1 + i.1, by omega⟩)
              (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).1
              (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.1).2.2.1 := by
        have hrem_eq : B_macro n - k = (B_macro n - k - 1) + 1 := by omega
        have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂ + 1)
            (f₁ : Fin m₁ → StepAux n δ₀ (m.1 + 1)) (f₂ : Fin m₂ → StepAux n δ₀ (m.1 + 1)),
            f₁ ⟨0, by omega⟩ = mb.2 kFin →
            (∀ i : Fin m₂, f₁ ⟨i.1 + 1, by omega⟩ = f₂ i) →
            (stepsRun D A m₁ f₁ rk.1 rk.2.1).2.2.1 =
            ((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1) ++
              (stepsRun D A m₂ f₂ (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).1
                (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.1).2.2.1 := by
          intro m₁ m₂ hm; subst hm; intro f₁ f₂ h0 hs
          have hf0 : f₁ 0 = mb.2 kFin := h0
          have hfs : (fun i : Fin m₂ => f₁ i.succ) = f₂ := funext fun i => hs i
          dsimp only [stepsRun]
          rw [hf0, hfs]
        exact hcast _ _ hrem_eq _ _ (congrArg mb.2 (Fin.ext (by simp [kFin])))
          (fun i => congrArg mb.2 (Fin.ext (by dsimp only; omega)))
      have hW_split : localWord D Y mb =
          (w_pad ++ rk.2.2.1) ++
          (((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1) ++
            (stepsRun D A (B_macro n - k - 1) (fun i => mb.2 ⟨k + 1 + i.1, by omega⟩)
              (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).1
              (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.1).2.2.1) := by
        unfold localWord localWordAndWinners
        dsimp only
        rw [← hw_pad]
        change w_pad ++ (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.2.1 = _
        rw [hsplitB]
        simp only [List.append_assoc, rk]
        exact congrArg (fun l => w_pad ++ (rk.2.2.1 ++ l)) htail_step
      have hlen_pre : (w_pad ++ rk.2.2.1).length = Lm + k * (1 + dm) := by
        rw [List.length_append, hpad_len, (stepsRun_spec D A k _ r_pad.1 r_pad.2 hUpad).1]
      have hlen_one : ((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1).length = 1 + dm := by
        rw [List.length_cons, List.length_ofFn]; omega
      have htake_τ : (localWord D Y mb).take τ =
          (w_pad ++ rk.2.2.1) ++
            ((mb.2 kFin).1 :: List.ofFn (localOneStep D A (mb.2 kFin) rk.1 rk.2.1).2.2.1).take r := by
        have htake_gen : ∀ (a b c : List Bool) (t r' : ℕ),
            t = a.length + r' → r' ≤ b.length →
            (a ++ (b ++ c)).take t = a ++ b.take r' := by
          intro a b c t r' ht hr'
          rw [ht, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.take_append_of_le_length hr']
        rw [hW_split]
        exact htake_gen _ _ _ τ r (by omega) (by omega)
      have hS_k : (localRun D Y mb (Lm + k * (1 + dm))).S = rk.1 := congrArg Prod.fst hSU_k
      have hU_k : (localRun D Y mb (Lm + k * (1 + dm))).U = rk.2.1 := congrArg Prod.snd hSU_k
      have hfinal : ((localRun D Y mb τ).S, (localRun D Y mb τ).U) =
          detRun A D.χ₀ D.S₀ D.U_old ((localWord D Y mb).take τ) := by
        rw [htake_τ, detRun_append, ← hdet_k, hτ_eq, hinner, hS_k, hU_k]
      exact ⟨congrArg Prod.fst hfinal, congrArg Prod.snd hfinal⟩

lemma localWinners_spec {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) :
    (localWinners D Y mb).card ≤ 2 * B_macro n ∧
    ∀ v ∈ localWinners D Y mb,
      v ∈ D.R_fresh ∧
      v ∉ (localRun D Y mb (L_macro n)).U ∧
      v ∈ (localRun D Y mb (macroBlockLen n δ₀ (m.1 + 1))).U := by
  set A := patchDFA D.A₀ D.R_fresh Y
  obtain ⟨w_pad, hw_pad⟩ : ∃ w : List Bool, w = List.ofFn mb.1 := ⟨_, rfl⟩
  let r_pad := detRun A D.χ₀ D.S₀ D.U_old w_pad
  have hUpad : D.U_old ⊆ r_pad.2 := detRun_U_subset A D.χ₀ D.S₀ D.U_old w_pad
  have hspec := stepsRun_spec D A (B_macro n) mb.2 r_pad.1 r_pad.2 hUpad
  obtain ⟨Lm, hLm⟩ : ∃ x : ℕ, x = L_macro n := ⟨_, rfl⟩
  have hpad_U : (localRun D Y mb Lm).U = r_pad.2 := by
    have h0 := localRun_pad_eq D Y mb Lm (le_of_eq hLm)
    have hlen : w_pad.length = Lm := by rw [hw_pad, List.length_ofFn, hLm]
    have h2 : w_pad.take Lm = w_pad := List.take_of_length_le (le_of_eq hlen)
    rw [← hw_pad, h2] at h0
    exact congrArg Prod.snd h0
  rw [hLm] at hpad_U
  have hend_U : (localRun D Y mb (macroBlockLen n δ₀ (m.1 + 1))).U =
      (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.1 := by
    have h1 := (localRun_eq_detRun_localWord D Y mb (macroBlockLen n δ₀ (m.1 + 1)) le_rfl).2
    have htake : (localWord D Y mb).take (macroBlockLen n δ₀ (m.1 + 1)) = localWord D Y mb :=
      List.take_of_length_le (le_of_eq (localWord_length D Y mb))
    rw [h1, htake]
    unfold localWord localWordAndWinners
    dsimp only
    rw [← hw_pad, detRun_append]
    exact (congrArg Prod.snd hspec.2.1).symm
  have hwin_eq : localWinners D Y mb = (stepsRun D A (B_macro n) mb.2 r_pad.1 r_pad.2).2.2.2 := by
    unfold localWinners localWordAndWinners
    dsimp only
    rw [← hw_pad]
  rw [hwin_eq]
  refine ⟨hspec.2.2.1, fun v hv => ?_⟩
  obtain ⟨hR, hnotU, hUend⟩ := hspec.2.2.2 v hv
  exact ⟨hR, by rwa [hpad_U], by rwa [hend_U]⟩

/-! ## Section 2: Resampled `Ỹ`, Extended & Independent Probability Spaces -/

/-- Resampled fresh targets `Ỹ`: agrees with `Y` off `M_win(q)` and uses `Y_res` on `M_win(q)`. -/
noncomputable def tildeY {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y Y_res : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) : D.R_fresh → Fin n :=
  open Classical in
  fun v => if v.1 ∈ localWinners D Y mb then Y_res v else Y v

/-- Extended local macro-block space `(Y, mb, Y_res)`. -/
noncomputable def localExtProb {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) :
    FinProb (((D.R_fresh → Fin n) × MacroBlockAux n δ₀ (m.1 + 1)) × (D.R_fresh → Fin n)) :=
  (localProb D).prod (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n)))

/-- Independent reference space `ℙ_α^{\otimes L} × Unif([n])^{R_fresh}`. -/
noncomputable def localIndProb {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) :
    FinProb ((Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) × (D.R_fresh → Fin n)) :=
  (FinProb.wordDist alphaTilt alphaTilt_nonneg alphaTilt_le_one (macroBlockLen n δ₀ (m.1 + 1))).prod
    (FinProb.pi (fun _ : D.R_fresh => FinProb.uniform (Ω := Fin n)))

/-! ## Section 3: Deterministic Trajectory Sets, `ΔŨ`-Hops & `goodTildeBlock` -/

/-- State set `S(τ)` of `detRun` along `w.take τ`. -/
def detStateAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
  (detRun A χ S₀ U₀ (w.take τ)).1

/-- Revealed set `U(τ)` of `detRun` along `w.take τ`. -/
def detRevAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
  (detRun A χ S₀ U₀ (w.take τ)).2

/-- Fresh Red set `F_fresh(t)` at 0-based step `t`. -/
def freshAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (t : ℕ) : Finset (Fin n) :=
  freshRedSet χ (detStateAt A χ S₀ U₀ w t) (detRevAt A χ S₀ U₀ w t)

/-- First-time fresh Red states `N_first(t)` reached from `S₀` with no prior fresh-Red `b`-step. -/
noncomputable def firstFreshAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (t : ℕ) : Finset (Fin n) :=
  open Classical in
  (freshAt A χ S₀ U₀ w t).filter (fun v =>
    ∃ x₀ ∈ S₀, applyWord A (w.take t) x₀ = v ∧
      ∀ s < t, w[s]? = some true → applyWord A (w.take s) x₀ ∉ freshAt A χ S₀ U₀ w s)

/-- States surviving a word `w` strictly inside Blue (`B`). -/
def survivesInBlue {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (w : List Bool) (x : Fin n) : Prop :=
  survivesInBU A χ ∅ w x

/-- `A_fresh(τ)`: states in `S(τ)` born at a fresh-Red `b`-step `t < τ` whose suffix stays in `B`. -/
noncomputable def freshBirthBlue {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
  open Classical in
  (detStateAt A χ S₀ U₀ w τ).filter (fun z =>
    ∃ t < τ, w[t]? = some true ∧
      ∃ v ∈ freshAt A χ S₀ U₀ w t,
        let w_suf := (w.drop (t + 1)).take (τ - (t + 1))
        survivesInBlue A χ w_suf (A true v) ∧ applyWord A w_suf (A true v) = z)

/-- `A_{birth → U_old}(τ)`: states in `S(τ)` born at a fresh-Red `b`-step `t < τ` whose suffix
stays in `B ∪ U_old` and hits `U_old` on at least one `b`-step. -/
noncomputable def freshBirthUold {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
  open Classical in
  (detStateAt A χ S₀ U₀ w τ).filter (fun z =>
    ∃ t < τ, w[t]? = some true ∧
      ∃ v ∈ freshAt A χ S₀ U₀ w t,
        let w_suf := (w.drop (t + 1)).take (τ - (t + 1))
        survivesInBU A χ U₀ w_suf (A true v) ∧
        ¬ survivesInBlue A χ w_suf (A true v) ∧
        applyWord A w_suf (A true v) = z)

/-- Remainder fresh-Red set `F_fresh^rem(t) = F_fresh(t) \ (N_first(t) ∪ A_{birth → U_old}(t))`. -/
noncomputable def freshRemAt {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (t : ℕ) : Finset (Fin n) :=
  freshAt A χ S₀ U₀ w t \ (firstFreshAt A χ S₀ U₀ w t ∪ freshBirthUold A χ S₀ U₀ w t)

/-- Reveal time `t_rev(v)` inside `w` (earliest `t < w.length` with `w[t] = b` and `v ∈ freshAt t`). -/
noncomputable def detRevTime {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (v : Fin n) : ℕ :=
  open Classical in
  if h : ∃ t < w.length, w[t]? = some true ∧ v ∈ freshAt A χ S₀ U₀ w t then
    Nat.find h
  else w.length

/-- A `ΔU`-hop `(u, s) → (v, t)`: `s < t < |w|`, `w[s] = w[t] = b`, `u ∈ S(s) ∩ ΔU(s+1)`,
`A true u` survives `w[s+1..t)` in `B ∪ U_old` to `v ∈ ΔU(t)`. -/
def isDeltaUHop {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (s t : ℕ) (u v : Fin n) : Prop :=
  s < t ∧ t < w.length ∧ w[s]? = some true ∧ w[t]? = some true ∧
  u ∈ detStateAt A χ S₀ U₀ w s ∧ u ∈ detRevAt A χ S₀ U₀ w (s + 1) \ U₀ ∧
  let w_mid := (w.drop (s + 1)).take (t - (s + 1))
  survivesInBU A χ U₀ w_mid (A true u) ∧ applyWord A w_mid (A true u) = v ∧
  v ∈ detRevAt A χ S₀ U₀ w t \ U₀

/-- A 4b echo: a `ΔU`-hop `(u, s) → (v, t)` whose exact middle word `w[s+1..t)` also witnessed
the original reveal of `v` at `t_a = detRevTime(v)` from the same source `u` at `s'_a < t_a`. -/
def isEcho4b {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (s t : ℕ) (u v : Fin n) : Prop :=
  let t_a := detRevTime A χ S₀ U₀ w v
  ∃ s'_a < t_a, w[s'_a]? = some true ∧
    u ∈ detStateAt A χ S₀ U₀ w s'_a ∧ u ∈ detRevAt A χ S₀ U₀ w (s'_a + 1) \ U₀ ∧
    let w1 := (w.drop (s'_a + 1)).take (t_a - (s'_a + 1))
    let w2 := (w.drop (s + 1)).take (t - (s + 1))
    survivesInBU A χ U₀ w1 (A true u) ∧ applyWord A w1 (A true u) = v ∧ w1 = w2

/-- A rare hop is any `ΔU`-hop that is not a 4b echo. -/
def isRareHop {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (s t : ℕ) (u v : Fin n) : Prop :=
  isDeltaUHop A χ S₀ U₀ w s t u v ∧ ¬ isEcho4b A χ S₀ U₀ w s t u v

/-- States in `S(τ)` reachable at time `τ` from the endpoint `(v, t)` of a rare hop with `t < τ`. -/
noncomputable def rareHopEndStates {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
  open Classical in
  (detStateAt A χ S₀ U₀ w τ).filter (fun z =>
    ∃ s t u v, t < τ ∧ isRareHop A χ S₀ U₀ w s t u v ∧
      applyWord A ((w.drop t).take (τ - t)) v = z)

/-- Fresh-birth blue-surviving states landing in already-revealed `ΔU(τ)`. -/
noncomputable def freshBlueHitDeltaU {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (S₀ U₀ : Finset (Fin n)) (w : List Bool) (τ : ℕ) : Finset (Fin n) :=
  open Classical in
  (freshBirthBlue A χ S₀ U₀ w τ).filter (fun v => v ∈ detRevAt A χ S₀ U₀ w τ \ U₀)

/-- Combined Step-1 good event on the resampled macro-block `(w, Ỹ)`:
1. `|F̃_fresh^rem(t)| ≤ 0.57 s_m` for all `t < L`,
2. `|rareHopEndStates(τ)| ≤ 0.001 s_m` for all `τ ≤ L`,
3. `|Ã_fresh(τ) ∩ ΔŨ(τ)| ≤ 0.001 s_m` for all `τ ≤ L`,
4. `|Ã_fresh(τ) ∩ R| ≥ 0.215 |Ã_fresh(τ)| - 0.005 s_m` for all `τ ≤ L`. -/
def goodTildeBlock {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m)
    (w : Fin (macroBlockLen n δ₀ (m.1 + 1)) → Bool) (Y_tilde : D.R_fresh → Fin n) : Prop :=
  let L := macroBlockLen n δ₀ (m.1 + 1)
  let sm := sEpoch n δ₀ (m.1 + 1)
  let A_t := patchDFA D.A₀ D.R_fresh Y_tilde
  let wL := List.ofFn w
  (∀ t < L, ((freshRemAt A_t D.χ₀ D.S₀ D.U_old wL t).card : ℝ) ≤ (57 / 100 : ℝ) * sm) ∧
  (∀ τ ≤ L, ((rareHopEndStates A_t D.χ₀ D.S₀ D.U_old wL τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm) ∧
  (∀ τ ≤ L, ((freshBlueHitDeltaU A_t D.χ₀ D.S₀ D.U_old wL τ).card : ℝ) ≤ (1 / 1000 : ℝ) * sm) ∧
  (∀ τ ≤ L,
    (215 / 1000 : ℝ) * ((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old wL τ).card : ℝ) -
      (5 / 1000 : ℝ) * sm ≤
      (((freshBirthBlue A_t D.χ₀ D.S₀ D.U_old wL τ).filter (fun v => D.χ₀ v = false)).card : ℝ))

/-! ## Section 4: Local Hit-Suffix Indicator & Starvation Count -/

/-- Whether 0-based time `t` lies inside the `d_m`-letter suffix (`rVal ≠ 0`) of a Hit step `k`. -/
def isHitStepAt {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) (t : ℕ) : Prop :=
  let em := m.1 + 1
  let dm := dEpoch n δ₀ em
  if t < L_macro n then False
  else
    let off := t - L_macro n
    let kVal := off / (1 + dm)
    let rVal := off % (1 + dm)
    if hk : kVal < B_macro n then
      rVal ≠ 0 ∧
      let st := localRun D Y mb (L_macro n + kVal * (1 + dm))
      (localOneStep D (patchDFA D.A₀ D.R_fresh Y) (mb.2 ⟨kVal, hk⟩) st.S st.U).2.2.2.Nonempty
    else False

/-- Number of starved checkpoints `k : Fin (B_macro n)` in the local macro-block run. -/
noncomputable def localStarvedCount {n : ℕ} [NeZero n] {δ₀ : ℝ} {m : Fin (M_epochs n)}
    (D : MacroGoodData n δ₀ m) (Y : D.R_fresh → Fin n)
    (mb : MacroBlockAux n δ₀ (m.1 + 1)) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun k : Fin (B_macro n) =>
    let st := localRun D Y mb (L_macro n + k.1 * (1 + dEpoch n δ₀ (m.1 + 1)))
    sEpoch n δ₀ (m.1 + 1) < (st.S.card : ℝ) ∧
    (freshRedSet D.χ₀ st.S st.U).card < rEpoch n δ₀ (m.1 + 1))).card

end SzykulaAvgReset
