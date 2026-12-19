module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import PreimageAndCycles
public import BlueGraph
public import WalkConcentration

@[expose] public section

/-!
# MixingAndResolvent: `B₀`-Excision Dobrushin Contraction & Chronological-Bernstein Resolvent

Formalizes Section 5 (Part B):
- **Theorem 5.2:** Disjoint-ball bound `|B₀| ≤ K_Z`, `tx ≤ 2` escape off `B₀`, leaf
  decoupling + Bernstein/Hoeffding concentration (`eventGmix`), Dobrushin contraction
  `‖P_α^{t_*}(x, ·) - μ_{h₂}‖_TV ≤ 0.101`, `(L_max + 1)‖μ_{t₁} - μ_{t₁ + 1}‖_TV ≤ 2 × 10^{-6}`,
  and simultaneous `B₀`-killed pad escape `max_{x ∉ B₀} ((Q_U^{(-B₀)})^{t_early} 1)(x) ≤ 0.0058`
  for all `U ⊆ R` with `|U| ≤ 10^{-5} n`.
- **Theorem 5.3:** Deferred-decisions reveal filtration and Chronological-Bernstein
  single-time `t₁`-mixed resolvent `eventGres(t)` with failure `≤ 2 n^{-4.5}` and uniform
  bound `n⁻¹ 1^T Δψ_{U, L + 1} ≤ 78 √ε_rev + 10^{-4}`.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Private Helpers: Markov Matrix Algebra & Finite Probability Marginals -/

private lemma alphaTilt_pos : 0 < alphaTilt := by norm_num [alphaTilt]

private lemma alphaTilt_le_one : alphaTilt ≤ 1 := by norm_num [alphaTilt]

private lemma one_sub_alphaTilt_nonneg : 0 ≤ 1 - alphaTilt := by norm_num [alphaTilt]

private lemma matP_nonneg {n : ℕ} (A : BinaryDFA n) (x y : Fin n) :
    0 ≤ matP A x y := by
  unfold matP
  have h1 : 0 ≤ 1 - alphaTilt := one_sub_alphaTilt_nonneg
  have h2 : 0 ≤ alphaTilt := le_of_lt alphaTilt_pos
  split_ifs <;> linarith

private lemma matMB_nonneg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (x y : Fin n) :
    0 ≤ matMB A χ x y := by
  unfold matMB
  have h1 : 0 ≤ 1 - alphaTilt := one_sub_alphaTilt_nonneg
  have h2 : 0 ≤ alphaTilt := le_of_lt alphaTilt_pos
  split_ifs <;> linarith

private lemma matQU_nonneg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) (x y : Fin n) : 0 ≤ matQU A χ U x y := by
  unfold matQU
  have h1 : 0 ≤ 1 - alphaTilt := one_sub_alphaTilt_nonneg
  have h2 : 0 ≤ alphaTilt := le_of_lt alphaTilt_pos
  split_ifs <;> linarith

private lemma matPDelB_nonneg {n : ℕ} (A : BinaryDFA n) (v x y : Fin n) :
    0 ≤ matPDelB A v x y := by
  unfold matPDelB
  have h1 : 0 ≤ 1 - alphaTilt := one_sub_alphaTilt_nonneg
  have h2 : 0 ≤ alphaTilt := le_of_lt alphaTilt_pos
  split_ifs <;> linarith

private lemma matMB_le_matQU {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) (x y : Fin n) :
    matMB A χ x y ≤ matQU A χ U x y := by
  unfold matMB matQU
  have h2 : 0 ≤ alphaTilt := le_of_lt alphaTilt_pos
  by_cases h1 : A false x = y <;> by_cases h3 : χ x = true <;>
    by_cases h4 : x ∈ U <;> by_cases h5 : A true x = y <;>
    simp [h1, h3, h4, h5, h2]

private lemma matQU_le_matP {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) (x y : Fin n) :
    matQU A χ U x y ≤ matP A x y := by
  unfold matQU matP
  have h2 : 0 ≤ alphaTilt := le_of_lt alphaTilt_pos
  by_cases h1 : A false x = y <;> by_cases h3 : χ x = true ∨ x ∈ U <;>
    by_cases h4 : A true x = y <;> simp [h1, h3, h4, h2]

private lemma matMB_le_matP {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (x y : Fin n) :
    matMB A χ x y ≤ matP A x y :=
  le_trans (matMB_le_matQU A χ ∅ x y) (matQU_le_matP A χ ∅ x y)

private lemma matPDelB_le_matP {n : ℕ} (A : BinaryDFA n) (v x y : Fin n) :
    matPDelB A v x y ≤ matP A x y := by
  unfold matPDelB matP
  have h2 : 0 ≤ alphaTilt := le_of_lt alphaTilt_pos
  by_cases h1 : A false x = y <;> by_cases h3 : x ≠ v <;>
    by_cases h4 : A true x = y <;> simp [h1, h3, h4, h2]

private lemma matMul_nonneg {n : ℕ} {M N : Fin n → Fin n → ℝ}
    (hM : ∀ x y, 0 ≤ M x y) (hN : ∀ x y, 0 ≤ N x y) (x y : Fin n) :
    0 ≤ matMul M N x y :=
  Finset.sum_nonneg (fun z _ => mul_nonneg (hM x z) (hN z y))

private lemma matPow_nonneg {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hM : ∀ x y, 0 ≤ M x y) : ∀ r x y, 0 ≤ matPow M r x y
  | 0, x, y => by simp [matPow]; split_ifs <;> norm_num
  | r + 1, x, y => matMul_nonneg (matPow_nonneg hM r) hM x y

private lemma matMul_mono {n : ℕ} {M₁ M₂ N₁ N₂ : Fin n → Fin n → ℝ}
    (hM₁ : ∀ x y, 0 ≤ M₁ x y) (hN₂ : ∀ x y, 0 ≤ N₂ x y)
    (hM : ∀ x y, M₁ x y ≤ M₂ x y) (hN : ∀ x y, N₁ x y ≤ N₂ x y) (x y : Fin n) :
    matMul M₁ N₁ x y ≤ matMul M₂ N₂ x y := by
  refine Finset.sum_le_sum (fun z _ => ?_)
  calc M₁ x z * N₁ z y ≤ M₁ x z * N₂ z y := mul_le_mul_of_nonneg_left (hN z y) (hM₁ x z)
    _ ≤ M₂ x z * N₂ z y := mul_le_mul_of_nonneg_right (hM x z) (hN₂ z y)

private lemma matPow_mono {n : ℕ} {M₁ M₂ : Fin n → Fin n → ℝ}
    (hM₁ : ∀ x y, 0 ≤ M₁ x y) (hM₂ : ∀ x y, 0 ≤ M₂ x y)
    (hM : ∀ x y, M₁ x y ≤ M₂ x y) : ∀ r x y, matPow M₁ r x y ≤ matPow M₂ r x y
  | 0, _, _ => le_rfl
  | r + 1, x, y =>
      matMul_mono (matPow_nonneg hM₁ r) hM₂ (matPow_mono hM₁ hM₂ hM r) hM x y

private lemma matMul_assoc {n : ℕ} (M₁ M₂ M₃ : Fin n → Fin n → ℝ) (x y : Fin n) :
    matMul (matMul M₁ M₂) M₃ x y = matMul M₁ (matMul M₂ M₃) x y := by
  simp only [matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun w _ => by ring))

private lemma matPow_succ_left {n : ℕ} (M : Fin n → Fin n → ℝ) :
    ∀ r x y, matPow M (r + 1) x y = matMul M (matPow M r) x y
  | 0, x, y => by simp [matPow, matMul]
  | r + 1, x, y => by
      change matMul (matPow M (r + 1)) M x y = matMul M (matMul (matPow M r) M) x y
      rw [show matPow M (r + 1) = matMul M (matPow M r) from
        funext fun a => funext fun b => matPow_succ_left M r a b]
      exact matMul_assoc M (matPow M r) M x y

private lemma rowSum_matP {n : ℕ} (A : BinaryDFA n) (x : Fin n) :
    rowSum (matP A) x = 1 := by
  simp only [rowSum, matP, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma rowSum_matMul {n : ℕ} (M N : Fin n → Fin n → ℝ) (x : Fin n) :
    rowSum (matMul M N) x = ∑ z : Fin n, M x z * rowSum N z := by
  simp only [rowSum, matMul, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma rowSum_matPow_matP {n : ℕ} (A : BinaryDFA n) :
    ∀ r x, rowSum (matPow (matP A) r) x = 1
  | 0, x => by simp [rowSum, matPow]
  | r + 1, x => by
      change rowSum (matMul (matPow (matP A) r) (matP A)) x = 1
      rw [rowSum_matMul]
      simp_rw [rowSum_matP, mul_one]
      exact rowSum_matPow_matP A r x

private lemma rowSum_mono {n : ℕ} {M₁ M₂ : Fin n → Fin n → ℝ}
    (h : ∀ x y, M₁ x y ≤ M₂ x y) (x : Fin n) :
    rowSum M₁ x ≤ rowSum M₂ x :=
  Finset.sum_le_sum (fun y _ => h x y)

private lemma rowSum_nonneg {n : ℕ} {M : Fin n → Fin n → ℝ}
    (h : ∀ x y, 0 ≤ M x y) (x : Fin n) :
    0 ≤ rowSum M x :=
  Finset.sum_nonneg (fun y _ => h x y)

private lemma rowSum_matPow_matMB_le_one {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (r : ℕ) (x : Fin n) : rowSum (matPow (matMB A χ) r) x ≤ 1 := by
  calc rowSum (matPow (matMB A χ) r) x
      ≤ rowSum (matPow (matP A) r) x :=
        rowSum_mono (matPow_mono (matMB_nonneg A χ) (matP_nonneg A) (matMB_le_matP A χ) r) x
    _ = 1 := rowSum_matPow_matP A r x

private lemma rowSum_matPow_matQU_le_one {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) (r : ℕ) (x : Fin n) : rowSum (matPow (matQU A χ U) r) x ≤ 1 := by
  calc rowSum (matPow (matQU A χ U) r) x
      ≤ rowSum (matPow (matP A) r) x :=
        rowSum_mono (matPow_mono (matQU_nonneg A χ U) (matP_nonneg A) (matQU_le_matP A χ U) r) x
    _ = 1 := rowSum_matPow_matP A r x

private lemma muDist_nonneg {n : ℕ} (A : BinaryDFA n) (r : ℕ) (y : Fin n) :
    0 ≤ muDist A r y := by
  unfold muDist
  exact div_nonneg (Finset.sum_nonneg (fun x _ => matPow_nonneg (matP_nonneg A) r x y))
    (Nat.cast_nonneg n)

private lemma sum_muDist {n : ℕ} [NeZero n] (A : BinaryDFA n) (r : ℕ) :
    ∑ y : Fin n, muDist A r y = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [muDist, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [show ∀ x, ∑ y : Fin n, matPow (matP A) r x y = rowSum (matPow (matP A) r) x from fun _ => rfl,
    rowSum_matPow_matP]
  simp [hn]

private lemma l2NormSq_muDist_le_one {n : ℕ} [NeZero n] (A : BinaryDFA n) (r : ℕ) :
    l2NormSq (muDist A r) ≤ 1 := by
  have hle1 : ∀ y : Fin n, muDist A r y ≤ 1 := fun y => by
    calc muDist A r y ≤ ∑ z : Fin n, muDist A r z :=
          Finset.single_le_sum (fun z _ => muDist_nonneg A r z) (Finset.mem_univ y)
      _ = 1 := sum_muDist A r
  calc l2NormSq (muDist A r) = ∑ y : Fin n, muDist A r y * muDist A r y := by
        simp [l2NormSq, sq]
    _ ≤ ∑ y : Fin n, muDist A r y * 1 :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hle1 y) (muDist_nonneg A r y))
    _ = 1 := by simp [sum_muDist A r]

private lemma underlineMu_nonneg {n : ℕ} (A : BinaryDFA n) (r : ℕ) (v : Fin n) :
    0 ≤ underlineMu A r v := by
  unfold underlineMu
  exact div_nonneg (Finset.sum_nonneg (fun x _ => matPow_nonneg (matPDelB_nonneg A v) r x v))
    (Nat.cast_nonneg n)

private lemma underlineMu_le_muDist {n : ℕ} (A : BinaryDFA n) (r : ℕ) (v : Fin n) :
    underlineMu A r v ≤ muDist A r v := by
  unfold underlineMu muDist
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact Finset.sum_le_sum (fun x _ =>
    matPow_mono (matPDelB_nonneg A v) (matP_nonneg A) (matPDelB_le_matP A v) r x v)

private lemma returnMassH_le_one {n : ℕ} [NeZero n] (A : BinaryDFA n) (r : ℕ) :
    returnMassH A r ≤ 1 := by
  calc returnMassH A r = ∑ v : Fin n, (muDist A r v - underlineMu A r v) := rfl
    _ ≤ ∑ v : Fin n, muDist A r v :=
        Finset.sum_le_sum (fun v _ => by linarith [underlineMu_nonneg A r v])
    _ = 1 := sum_muDist A r

private lemma tvDist_le_one {n : ℕ} {π π' : Fin n → ℝ}
    (hπ0 : ∀ y, 0 ≤ π y) (hπ'0 : ∀ y, 0 ≤ π' y)
    (hπ1 : ∑ y, π y = 1) (hπ'1 : ∑ y, π' y = 1) :
    tvDist π π' ≤ 1 := by
  unfold tvDist
  have hsum : ∑ y : Fin n, |π y - π' y| ≤ 2 := by
    calc ∑ y : Fin n, |π y - π' y|
        ≤ ∑ y : Fin n, (π y + π' y) := Finset.sum_le_sum (fun y _ => by
            rw [abs_le]; constructor <;> linarith [hπ0 y, hπ'0 y])
      _ = (∑ y, π y) + (∑ y, π' y) := Finset.sum_add_distrib
      _ = 2 := by linarith
  linarith

private lemma psiB_nonneg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (L' : ℕ) (x : Fin n) :
    0 ≤ psiB A χ L' x :=
  Finset.sum_nonneg (fun m _ => rowSum_nonneg (matPow_nonneg (matMB_nonneg A χ) m) x)

private lemma psiB_le {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (L' : ℕ) (x : Fin n) :
    psiB A χ L' x ≤ (L' : ℝ) + 1 := by
  calc psiB A χ L' x = ∑ m ∈ Finset.range (L' + 1), rowSum (matPow (matMB A χ) m) x := rfl
    _ ≤ ∑ _m ∈ Finset.range (L' + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun m _ => rowSum_matPow_matMB_le_one A χ m x)
    _ = (L' : ℝ) + 1 := by simp

private lemma deltaPsiU_nonneg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) (L' : ℕ) (x : Fin n) :
    0 ≤ deltaPsiU A χ U L' x := by
  unfold deltaPsiU psiU psiB
  rw [sub_nonneg]
  refine Finset.sum_le_sum (fun m _ => rowSum_mono ?_ x)
  exact matPow_mono (matMB_nonneg A χ) (matQU_nonneg A χ U) (matMB_le_matQU A χ U) m

private lemma deltaPsiU_le {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) (L' : ℕ) (x : Fin n) :
    deltaPsiU A χ U L' x ≤ (L' : ℝ) + 1 := by
  unfold deltaPsiU
  have h1 : psiU A χ U L' x ≤ (L' : ℝ) + 1 := by
    calc psiU A χ U L' x = ∑ m ∈ Finset.range (L' + 1), rowSum (matPow (matQU A χ U) m) x := rfl
      _ ≤ ∑ _m ∈ Finset.range (L' + 1), (1 : ℝ) :=
          Finset.sum_le_sum (fun m _ => rowSum_matPow_matQU_le_one A χ U m x)
      _ = (L' : ℝ) + 1 := by simp
  linarith [psiB_nonneg A χ L' x]

/-! ## Theorem 5.2: `B₀`-Excision Dobrushin Contraction & Pad Escape -/

private lemma dfaColorProb_prob_dfa {n : ℕ} [NeZero n]
    (E : BinaryDFA n → Prop) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).prob
        (fun p => E p.1) =
      (dfaProb n).prob E := by
  classical
  let Pchi := FinProb.pi (fun _ : Fin n =>
    FinProb.bernoulli thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue]))
  rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
  change ∑ p : BinaryDFA n × (Fin n → Bool),
      ((dfaProb n).weight p.1 * Pchi.weight p.2) * (if E p.1 then (1 : ℝ) else 0) =
    ∑ A : BinaryDFA n, (dfaProb n).weight A * (if E A then (1 : ℝ) else 0)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  have hfac : ∀ χ : Fin n → Bool,
      (dfaProb n).weight A * Pchi.weight χ * (if E A then (1 : ℝ) else 0) =
      ((dfaProb n).weight A * (if E A then (1 : ℝ) else 0)) * Pchi.weight χ :=
    fun χ => by ring
  simp_rw [hfac, ← Finset.mul_sum, Pchi.sum_one, mul_one]

/-! ### Part 1: Forward BFS Properties, Sink Bound & Disjoint-Ball Bound on `|B₀|` -/

private lemma bfsVerts_mono_step {n : ℕ} (A : BinaryDFA n) (x : Fin n) (r : ℕ) :
    bfsVerts A x r ⊆ bfsVerts A x (r + 1) := by
  intro v hv
  simp only [bfsVerts, Finset.mem_union]
  exact Or.inl (Or.inl hv)

private lemma bfsVerts_mono {n : ℕ} (A : BinaryDFA n) (x : Fin n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    bfsVerts A x r₁ ⊆ bfsVerts A x r₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih (bfsVerts_mono_step A x _)

private lemma self_mem_bfsVerts {n : ℕ} (A : BinaryDFA n) (x : Fin n) (r : ℕ) :
    x ∈ bfsVerts A x r :=
  bfsVerts_mono A x (Nat.zero_le r) (by simp [bfsVerts])

private lemma mem_bfsVerts_iff_applyWord {n : ℕ} (A : BinaryDFA n) (x : Fin n) :
    ∀ (r : ℕ) (z : Fin n), z ∈ bfsVerts A x r ↔ ∃ w : List Bool, w.length ≤ r ∧ applyWord A w x = z
  | 0, z => by
      simp only [bfsVerts, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · intro h; exact ⟨[], rfl, by simp [h]⟩
      · rintro ⟨w, rfl, h⟩; simpa using h.symm
  | r + 1, z => by
      simp only [bfsVerts, Finset.mem_union, Finset.mem_image, mem_bfsVerts_iff_applyWord A x r]
      constructor
      · rintro ((⟨w, hw, rfl⟩ | ⟨u, ⟨w, hw, rfl⟩, rfl⟩) | ⟨u, ⟨w, hw, rfl⟩, rfl⟩)
        · exact ⟨w, Nat.le_succ_of_le hw, rfl⟩
        · exact ⟨w ++ [false], by simp; omega, by simp [applyWord_append]⟩
        · exact ⟨w ++ [true], by simp; omega, by simp [applyWord_append]⟩
      · rintro ⟨w, hw, rfl⟩
        rcases List.eq_nil_or_concat w with rfl | ⟨w', c, rfl⟩
        · exact Or.inl (Or.inl ⟨[], Nat.zero_le r, rfl⟩)
        · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hw ⊢
          have hw' : w'.length ≤ r := by omega
          rw [applyWord_append, applyWord_cons, applyWord_nil]
          cases c
          · exact Or.inl (Or.inr ⟨applyWord A w' x, ⟨w', hw', rfl⟩, rfl⟩)
          · exact Or.inr ⟨applyWord A w' x, ⟨w', hw', rfl⟩, rfl⟩

private lemma bfsVerts_card_le {n : ℕ} (A : BinaryDFA n) (x : Fin n) (r : ℕ) :
    (bfsVerts A x r).card ≤ 2 ^ (r + 1) - 1 := by
  have hsub : bfsVerts A x r ⊆
      (Finset.range (r + 1)).biUnion (fun d =>
        (Finset.univ : Finset (Fin d → Bool)).image (fun w => applyWord A (List.ofFn w) x)) := by
    intro z hz
    rcases (mem_bfsVerts_iff_applyWord A x r z).mp hz with ⟨w, hw, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hw), ?_⟩
    refine Finset.mem_image.mpr ⟨fun i : Fin w.length => w[i.1], Finset.mem_univ _, ?_⟩
    rw [List.ofFn_getElem]
  calc (bfsVerts A x r).card
      ≤ ((Finset.range (r + 1)).biUnion (fun d =>
          (Finset.univ : Finset (Fin d → Bool)).image
            (fun w => applyWord A (List.ofFn w) x))).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Finset.range (r + 1),
          ((Finset.univ : Finset (Fin d → Bool)).image
            (fun w => applyWord A (List.ofFn w) x)).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range (r + 1), 2 ^ d := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          calc ((Finset.univ : Finset (Fin d → Bool)).image _).card
              ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
            _ = 2 ^ d := by simp
    _ = 2 ^ (r + 1) - 1 := by
          clear hsub
          induction r with
          | zero => simp
          | succ r ih =>
              rw [Finset.sum_range_succ, ih]
              have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
              have h2 : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
              omega

private def agreesOnSlots {n : ℕ} (A : BinaryDFA n) (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) : Prop :=
  ∀ p ∈ S, A p.1 p.2 = g p

private noncomputable def extProb {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) (E : BinaryDFA n → Prop) : ℝ :=
  open Classical in
  ((Finset.univ.filter (fun A : BinaryDFA n => agreesOnSlots A S g ∧ E A)).card : ℝ) /
    ((Finset.univ.filter (fun A : BinaryDFA n => agreesOnSlots A S g)).card : ℝ)

private lemma card_agreesOnSlots {n : ℕ} (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) :
    open Classical in
    (Finset.univ.filter (fun A : BinaryDFA n => agreesOnSlots A S g)).card =
      n ^ (2 * n - S.card) := by
  classical
  let e : {A : BinaryDFA n // agreesOnSlots A S g} ≃ ({p : Bool × Fin n // p ∉ S} → Fin n) :=
    { toFun := fun A p => A.1 p.1.1 p.1.2
      invFun := fun f =>
        ⟨fun c v => if h : (c, v) ∈ S then g (c, v) else f ⟨(c, v), h⟩, by
          intro ⟨c, v⟩ h; simp [h]⟩
      left_inv := fun ⟨A, hA⟩ => by
        ext c v
        by_cases h : (c, v) ∈ S
        · simp [h, hA (c, v) h]
        · simp [h]
      right_inv := fun f => by
        funext ⟨⟨c, v⟩, h⟩
        simp [h] }
  have h1 : (Finset.univ.filter (fun A : BinaryDFA n => agreesOnSlots A S g)).card =
      Fintype.card {A : BinaryDFA n // agreesOnSlots A S g} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hcomp : Fintype.card {p : Bool × Fin n // p ∉ S} = 2 * n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    congr 1
    exact Fintype.card_coe S
  rw [hcomp]

private lemma extProb_empty {n : ℕ} [NeZero n] (g : Bool × Fin n → Fin n)
    (E : BinaryDFA n → Prop) :
    extProb (∅ : Finset (Bool × Fin n)) g E = (dfaProb n).prob E := by
  classical
  simp only [extProb, agreesOnSlots, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    true_and, Finset.filter_true, Finset.card_univ, dfaProb, FinProb.prob, FinProb.uniform,
    Finset.sum_const, nsmul_eq_mul]
  ring

private lemma extProb_nonneg {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) (E : BinaryDFA n → Prop) :
    0 ≤ extProb S g E := by
  unfold extProb; positivity

private lemma extProb_mono {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) {E₁ E₂ : BinaryDFA n → Prop}
    (h : ∀ A, agreesOnSlots A S g → E₁ A → E₂ A) :
    extProb S g E₁ ≤ extProb S g E₂ := by
  classical
  unfold extProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun A hA => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact ⟨hA.1, h A hA.1 hA.2⟩)

private lemma extProb_eq_zero_of_false {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) {E : BinaryDFA n → Prop}
    (h : ∀ A, agreesOnSlots A S g → ¬ E A) :
    extProb S g E = 0 := by
  classical
  unfold extProb
  have hemp : Finset.univ.filter (fun A : BinaryDFA n => agreesOnSlots A S g ∧ E A) = ∅ := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩; exact h A h1 h2
  simp [hemp]

private lemma extProb_split_fresh {n : ℕ} [NeZero n] (S : Finset (Bool × Fin n))
    (g : Bool × Fin n → Fin n) (p : Bool × Fin n) (hp : p ∉ S) (E : BinaryDFA n → Prop) :
    extProb S g E =
      (∑ y : Fin n, extProb (insert p S) (Function.update g p y) E) / (n : ℝ) := by
  classical
  have hScard : S.card < 2 * n := by
    have hlt : S.card < (Finset.univ : Finset (Bool × Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun h => hp (h ▸ Finset.mem_univ p)⟩)
    simpa [Fintype.card_prod] using hlt
  have hden_S : ((Finset.univ.filter (fun A : BinaryDFA n => agreesOnSlots A S g)).card : ℝ) =
      (n : ℝ) ^ (2 * n - S.card) := by
    exact_mod_cast card_agreesOnSlots S g
  have hden_ins : ∀ y : Fin n,
      ((Finset.univ.filter (fun A : BinaryDFA n =>
        agreesOnSlots A (insert p S) (Function.update g p y))).card : ℝ) =
      (n : ℝ) ^ (2 * n - (S.card + 1)) := by
    intro y
    rw [card_agreesOnSlots, Finset.card_insert_of_notMem hp]
    push_cast; rfl
  have hpart : (Finset.univ.filter (fun A : BinaryDFA n => agreesOnSlots A S g ∧ E A)).card =
      ∑ y : Fin n, (Finset.univ.filter (fun A : BinaryDFA n =>
        agreesOnSlots A (insert p S) (Function.update g p y) ∧ E A)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hA, hE⟩
        refine ⟨A p.1 p.2, ?_, hE⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · simp
        · have hne : q ≠ p := fun h => hp (h ▸ hqS)
          simp [hne, hA q hqS]
      · rintro ⟨y, hA, hE⟩
        refine ⟨fun q hqS => ?_, hE⟩
        have hne : q ≠ p := fun h => hp (h ▸ hqS)
        have := hA q (Finset.mem_insert_of_mem hqS)
        simpa [hne] using this
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A hA₁ hA₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
      have h1 := hA₁.1 p (Finset.mem_insert_self p S)
      have h2 := hA₂.1 p (Finset.mem_insert_self p S)
      simp only [Function.update_self] at h1 h2
      exact hne (h1.symm.trans h2)
  have hpow : (n : ℝ) ^ (2 * n - S.card) = (n : ℝ) * (n : ℝ) ^ (2 * n - (S.card + 1)) := by
    rw [show 2 * n - S.card = (2 * n - (S.card + 1)) + 1 by omega, pow_succ']
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpow0 : (n : ℝ) ^ (2 * n - (S.card + 1)) ≠ 0 := pow_ne_zero _ hn0
  simp only [extProb, hden_S, hden_ins, hpart, Nat.cast_sum, ← Finset.sum_div, div_div, hpow]
  rw [mul_comm ((n : ℝ) ^ (2 * n - (S.card + 1))) (n : ℝ)]

private lemma extProb_le_of_superset {n : ℕ} [NeZero n]
    {S S' : Finset (Bool × Fin n)} (hSS' : S ⊆ S')
    (g : Bool × Fin n → Fin n) (E : BinaryDFA n → Prop) (B : ℝ)
    (hB : ∀ g' : Bool × Fin n → Fin n, (∀ p ∈ S, g' p = g p) → extProb S' g' E ≤ B) :
    extProb S g E ≤ B := by
  classical
  have haux : ∀ (k : ℕ) (S : Finset (Bool × Fin n)) (g : Bool × Fin n → Fin n),
      S ⊆ S' → (S' \ S).card = k →
      (∀ g', (∀ p ∈ S, g' p = g p) → extProb S' g' E ≤ B) →
      extProb S g E ≤ B := by
    intro k
    induction k with
    | zero =>
        intro S g hsub hk hBg
        have heq : S = S' := by
          have : S' \ S = ∅ := Finset.card_eq_zero.mp hk
          exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp this)
        subst heq
        exact hBg g (fun _ _ => rfl)
    | succ k ih =>
        intro S g hsub hk hBg
        have hne : (S' \ S).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨p, hp⟩
        rcases Finset.mem_sdiff.mp hp with ⟨hpS', hpS⟩
        rw [extProb_split_fresh S g p hpS E]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
        rw [div_le_iff₀ hn_pos]
        calc ∑ y : Fin n, extProb (insert p S) (Function.update g p y) E
            ≤ ∑ _y : Fin n, B := by
              refine Finset.sum_le_sum (fun y _ => ih (insert p S) (Function.update g p y)
                (Finset.insert_subset_iff.mpr ⟨hpS', hsub⟩) ?_ ?_)
              · have hsd : S' \ insert p S = (S' \ S).erase p := by
                  ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
                  tauto
                rw [hsd, Finset.card_erase_of_mem hp, hk]; omega
              · intro g' hg'
                exact hBg g' (fun q hq => by
                  have hne' : q ≠ p := fun h => hpS (h ▸ hq)
                  simpa [hne'] using hg' q (Finset.mem_insert_of_mem hq))
          _ = B * (n : ℝ) := by simp [mul_comm]
  exact haux (S' \ S).card S g hSS' rfl hB

private lemma prob_sinkVerts_ge_10 (n : ℕ) [NeZero n] :
    (dfaProb n).prob (fun A => 10 ≤ (sinkVerts A).card) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  have hsub : ∀ A : BinaryDFA n, 10 ≤ (sinkVerts A).card →
      ∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 10,
        ∀ v ∈ T, A false v = v ∧ A true v = v := by
    intro A hcard
    rcases Finset.exists_subset_card_eq hcard with ⟨T, hTsub, hTcard⟩
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, fun v hv => ?_⟩
    have hv' := hTsub hv
    simp only [sinkVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
    exact hv'
  have hTprob : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 10,
      (dfaProb n).prob (fun A => ∀ v ∈ T, A false v = v ∧ A true v = v) =
        (1 / (n : ℝ)) ^ 20 := by
    intro T hT
    have hTcard : T.card = 10 := (Finset.mem_powersetCard.mp hT).2
    let S : Finset (Bool × Fin n) := Finset.univ ×ˢ T
    have hScard : S.card = 20 := by simp [S, hTcard]
    let g : Bool × Fin n → Fin n := fun p => p.2
    have heq : (fun A : BinaryDFA n => ∀ v ∈ T, A false v = v ∧ A true v = v) =
        (fun A => agreesOnSlots A S g) := by
      ext A
      simp only [agreesOnSlots, S, g, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · intro h ⟨c, v⟩ hv; cases c <;> [exact (h v hv).1; exact (h v hv).2]
      · intro h v hv; exact ⟨h (false, v) hv, h (true, v) hv⟩
    rw [heq]
    have h20 : 20 ≤ 2 * n := by
      have : T.card ≤ n := by simpa using Finset.card_le_univ T
      omega
    have hcard := card_agreesOnSlots S g
    rw [hScard] at hcard
    simp only [dfaProb, FinProb.prob, FinProb.uniform, Finset.sum_const, nsmul_eq_mul, hcard]
    have htot : (Fintype.card (BinaryDFA n) : ℝ) = (n : ℝ) ^ (2 * n) := by
      have : Fintype.card (BinaryDFA n) = n ^ (2 * n) := by
        simp [BinaryDFA, pow_mul, mul_comm]
      exact_mod_cast this
    rw [htot]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hpow : (n : ℝ) ^ (2 * n) = (n : ℝ) ^ (2 * n - 20) * (n : ℝ) ^ 20 := by
      rw [← pow_add, Nat.sub_add_cancel h20]
    rw [Nat.cast_pow, hpow]
    field_simp
  calc (dfaProb n).prob (fun A => 10 ≤ (sinkVerts A).card)
      ≤ (dfaProb n).prob (fun A => ∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 10,
          ∀ v ∈ T, A false v = v ∧ A true v = v) :=
        (dfaProb n).prob_mono hsub
    _ ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard 10,
          (dfaProb n).prob (fun A => ∀ v ∈ T, A false v = v ∧ A true v = v) :=
        (dfaProb n).prob_exists_finset_le _ _
    _ = ((Nat.choose n 10 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 20 := by
          rw [Finset.sum_congr rfl hTprob, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 10 * (1 / (n : ℝ)) ^ 20 := by
          gcongr
          have hch : n.choose 10 ≤ n ^ 10 := by
            calc n.choose 10 ≤ Nat.factorial 10 * n.choose 10 :=
                  Nat.le_mul_of_pos_left _ (Nat.factorial_pos 10)
              _ = n.descFactorial 10 := (Nat.descFactorial_eq_factorial_mul_choose n 10).symm
              _ ≤ n ^ 10 := Nat.descFactorial_le_pow n 10
          exact_mod_cast hch
    _ = (n : ℝ) ^ (-(10 : ℤ)) := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
          rw [zpow_neg, show (10 : ℤ) = ((10 : ℕ) : ℤ) from rfl, zpow_natCast]
          field_simp

set_option maxHeartbeats 400000 in
/-- Sequential BFS reveal bound for a single depth-`r` ball disjoint from already-revealed `W`,
chaining into a continuation event `E_cont` with conditional probability `≤ B`. -/
private lemma extProb_bfs_tx_ge {n : ℕ} [NeZero n] (r : ℕ) (hr : 1 ≤ r) (x : Fin n)
    (W : Finset (Fin n)) (g : Bool × Fin n → Fin n)
    (E_cont : BinaryDFA n → Prop) (B : ℝ) (hB : 0 ≤ B)
    (hcont : ∀ (V_x : Finset (Fin n)) (g' : Bool × Fin n → Fin n),
      Disjoint V_x W →
      (∀ A, agreesOnSlots A (Finset.univ ×ˢ (W ∪ V_x)) g' → bfsVerts A x r = V_x) →
      extProb (Finset.univ ×ˢ (W ∪ V_x)) g' E_cont ≤ B) :
    extProb (Finset.univ ×ˢ W) g
      (fun A => Disjoint (bfsVerts A x r) W ∧ 3 ≤ treeExcess A x r ∧ E_cont A) ≤
    ((2 ^ (r + 1) : ℕ).choose 3 : ℝ) * (((2 ^ (r + 1) : ℕ) : ℝ) / (n : ℝ)) ^ 3 * B := by
  classical
  set M : ℕ := 2 ^ (r + 1)
  have hM_pos : 0 < M := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let Good (A : BinaryDFA n) : Prop :=
    Disjoint (bfsVerts A x r) W ∧ 3 ≤ treeExcess A x r ∧ E_cont A
  -- Main induction on `fuel + d` where `fuel = M - S_loc.card` and `d = r - 1 - lvl`.
  have hmain : ∀ (m fuel d lvl k : ℕ)
      (q : List (Bool × Fin n)) (next : List (Fin n))
      (V : Finset (Fin n)) (S_loc : Finset (Bool × Fin n)) (sur : ℕ)
      (g_cur : Bool × Fin n → Fin n),
      fuel + d = m →
      lvl + d + 1 = r →
      S_loc.card + fuel = M →
      k = 3 - sur →
      Disjoint V W →
      q.Nodup →
      next.Nodup →
      (∀ p ∈ q, p ∉ S_loc ∧ p.2 ∈ V ∧ p.2 ∉ W) →
      (∀ p ∈ S_loc, p.2 ∈ V ∧ p.2 ∉ W) →
      (∀ v ∈ next, v ∈ V ∧ v ∉ W ∧
        (false, v) ∉ S_loc ∧ (true, v) ∉ S_loc ∧ (false, v) ∉ q ∧ (true, v) ∉ q) →
      V.card + sur = S_loc.card + 1 →
      (∀ A, agreesOnSlots A (Finset.univ ×ˢ W ∪ S_loc) g_cur →
        S_loc ∪ q.toFinset = Finset.univ ×ˢ bfsVerts A x lvl ∧
        V = bfsVerts A x lvl ∪ S_loc.image (fun p => A p.1 p.2) ∧
        next.toFinset = V \ bfsVerts A x lvl) →
      extProb (Finset.univ ×ˢ W ∪ S_loc) g_cur Good ≤
        ((fuel.choose k : ℕ) : ℝ) * ((M : ℝ) / (n : ℝ)) ^ k * B := by
    intro m
    induction m with
    | zero =>
        intro fuel d lvl k q next V S_loc sur g_cur hm hld hfuel hsk hVW hqnd hnxnd hqinv
          hSinv hnxinv hcard hAg
        have hfuel0 : fuel = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hfuel0; subst hd0
        -- Note S_loc.card = M, which is impossible since S_loc ⊆ Bool × V_{r-1}(x) has card ≤ 2*(2^r - 1) < M.
        rw [extProb_eq_zero_of_false _ _ (fun A hA => ?_)]
        · positivity
        · have hAeq := hAg A hA
          have hsub : S_loc ⊆ Finset.univ ×ˢ bfsVerts A x lvl := by
            rw [← hAeq.1]; exact Finset.subset_union_left
          have hle : S_loc.card ≤ 2 * (bfsVerts A x lvl).card := by
            calc S_loc.card ≤ (Finset.univ ×ˢ bfsVerts A x lvl).card := Finset.card_le_card hsub
              _ = 2 * (bfsVerts A x lvl).card := by simp
          have hbv := bfsVerts_card_le A x lvl
          have h2 : 2 ^ (lvl + 1) = 2 ^ r := by congr 1
          have hM2 : M = 2 * 2 ^ r := by simp [M, pow_succ']
          have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          omega
    | succ m ih =>
        intro fuel d lvl k q next V S_loc sur g_cur hm hld hfuel hsk hVW hqnd hnxnd hqinv
          hSinv hnxinv hcard hAg
        cases q with
        | nil =>
            cases d with
            | zero =>
                -- BFS finished: `lvl + 1 = r`, `S_loc = Bool × V_{r-1}(x)`, `V = V_r(x)`, `sur = treeExcess`.
                have hr_eq : lvl + 1 = r := by omega
                have hfin : ∀ A, agreesOnSlots A (Finset.univ ×ˢ W ∪ S_loc) g_cur →
                    S_loc = Finset.univ ×ˢ bfsVerts A x lvl ∧
                    V = bfsVerts A x r ∧
                    sur = treeExcess A x r := by
                  intro A hA
                  rcases hAg A hA with ⟨hS, hV, _⟩
                  simp only [List.toFinset_nil, Finset.union_empty] at hS
                  have hVeq : V = bfsVerts A x r := by
                    rw [hV, hS, ← hr_eq]
                    ext z
                    simp only [bfsVerts, Finset.mem_union, Finset.mem_image,
                      Finset.mem_product, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool]
                    constructor
                    · rintro (h | ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩)
                      · exact Or.inl (Or.inl h)
                      · exact Or.inl (Or.inr ⟨u, hu, hzu⟩)
                      · exact Or.inr ⟨u, hu, hzu⟩
                    · rintro ((h | ⟨u, hu, hzu⟩) | ⟨u, hu, hzu⟩)
                      · exact Or.inl h
                      · exact Or.inr (Or.inl ⟨u, hu, hzu⟩)
                      · exact Or.inr (Or.inr ⟨u, hu, hzu⟩)
                  have htx : sur = treeExcess A x r := by
                    have hSc : S_loc.card = bfsEdgeCount A x r := by
                      rw [hS, ← hr_eq]
                      simp [bfsEdgeCount]
                    rw [treeExcess, ← hVeq, ← hSc]
                    omega
                  exact ⟨hS, hVeq, htx⟩
                cases k with
                | zero =>
                    have hmono : extProb (Finset.univ ×ˢ W ∪ S_loc) g_cur Good ≤
                        extProb (Finset.univ ×ˢ W ∪ S_loc) g_cur E_cont :=
                      extProb_mono _ _ (fun _ _ hG => hG.2.2)
                    have hsubS : Finset.univ ×ˢ W ∪ S_loc ⊆ Finset.univ ×ˢ (W ∪ V) := by
                      intro p hp
                      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ,
                        true_and] at hp ⊢
                      rcases hp with hpW | hpS
                      · exact Or.inl hpW
                      · exact Or.inr (hSinv p hpS).1
                    have hleB : extProb (Finset.univ ×ˢ W ∪ S_loc) g_cur E_cont ≤ B :=
                      extProb_le_of_superset hsubS g_cur E_cont B (fun g' hg' =>
                        hcont V g' hVW (fun A hA =>
                          ((hfin A (fun p hp => by
                            rw [hA p (hsubS hp), hg' p hp])).2.1).symm))
                    simpa using le_trans hmono hleB
                | succ k' =>
                    rw [extProb_eq_zero_of_false _ _ (fun A hA hG => ?_)]
                    · positivity
                    · have htx := (hfin A hA).2.2
                      have := hG.2.1
                      omega
            | succ d' =>
                -- Layer transition: advance `lvl` to `lvl + 1`, `d` to `d'`, `q` to `next.flatMap ...`
                let q' : List (Bool × Fin n) := next.flatMap (fun v => [(false, v), (true, v)])
                have hmem_q' : ∀ p : Bool × Fin n, p ∈ q' ↔ p.2 ∈ next := by
                  intro ⟨c, v⟩
                  simp only [q', List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
                    Prod.mk.injEq]
                  constructor
                  · rintro ⟨w, hw, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact hw
                  · intro hv; cases c
                    · exact ⟨v, hv, Or.inl ⟨rfl, rfl⟩⟩
                    · exact ⟨v, hv, Or.inr ⟨rfl, rfl⟩⟩
                have hq'nd : q'.Nodup := by
                  refine List.nodup_flatMap.mpr ⟨fun v _ => by simp, ?_⟩
                  refine hnxnd.imp_of_mem (fun {u v} _ _ hne => ?_)
                  intro p hp1 hp2
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
                  rcases hp1 with rfl | rfl <;> rcases hp2 with h | h
                  · exact hne (congrArg Prod.snd h)
                  · exact Bool.false_ne_true (congrArg Prod.fst h)
                  · exact Bool.false_ne_true (congrArg Prod.fst h).symm
                  · exact hne (congrArg Prod.snd h)
                refine ih fuel d' (lvl + 1) k q' [] V S_loc sur g_cur
                  (by omega) (by omega) hfuel hsk hVW hq'nd List.nodup_nil ?_ hSinv
                  (by simp) hcard ?_
                · intro p hp
                  have hv : p.2 ∈ next := (hmem_q' p).mp hp
                  rcases hnxinv p.2 hv with ⟨hV, hW, hf, ht, _, _⟩
                  rcases p with ⟨c, v⟩
                  cases c <;> exact ⟨by assumption, hV, hW⟩
                · intro A hA
                  rcases hAg A hA with ⟨hS, hV, hnx⟩
                  simp only [List.toFinset_nil, Finset.union_empty] at hS
                  have hVeq : V = bfsVerts A x (lvl + 1) := by
                    rw [hV, hS]
                    ext z
                    simp only [bfsVerts, Finset.mem_union, Finset.mem_image,
                      Finset.mem_product, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool]
                    constructor
                    · rintro (h | ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩)
                      · exact Or.inl (Or.inl h)
                      · exact Or.inl (Or.inr ⟨u, hu, hzu⟩)
                      · exact Or.inr ⟨u, hu, hzu⟩
                    · rintro ((h | ⟨u, hu, hzu⟩) | ⟨u, hu, hzu⟩)
                      · exact Or.inl h
                      · exact Or.inr (Or.inl ⟨u, hu, hzu⟩)
                      · exact Or.inr (Or.inr ⟨u, hu, hzu⟩)
                  refine ⟨?_, ?_, ?_⟩
                  · ext p
                    simp only [Finset.mem_union, List.mem_toFinset, hmem_q', Finset.mem_product,
                      Finset.mem_univ, true_and]
                    rw [hS, ← List.mem_toFinset, hnx, hVeq]
                    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_sdiff]
                    constructor
                    · rintro (h | ⟨h1, _⟩)
                      · exact bfsVerts_mono_step A x lvl h
                      · exact h1
                    · intro h
                      by_cases h0 : p.2 ∈ bfsVerts A x lvl
                      · exact Or.inl h0
                      · exact Or.inr ⟨h, h0⟩
                  · rw [← hVeq]
                    ext z
                    simp only [Finset.mem_union, Finset.mem_image]
                    constructor
                    · intro hz; exact Or.inl hz
                    · rintro (hz | ⟨p, hp, rfl⟩)
                      · exact hz
                      · rw [hV]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
                  · simp [hVeq]
        | cons p q' =>
            -- Reveal fresh slot `p = (c, u)`.
            have hp_inv := hqinv p (List.mem_cons_self ..)
            have hp_notMem : p ∉ Finset.univ ×ˢ W ∪ S_loc := by
              simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, true_and, not_or]
              exact ⟨hp_inv.2.2, hp_inv.1⟩
            have hq'nd : q'.Nodup := (List.nodup_cons.mp hqnd).2
            have hp_not_q' : p ∉ q' := (List.nodup_cons.mp hqnd).1
            -- Check `fuel ≥ 1`: if `fuel = 0`, `S_loc.card = M`, impossible.
            cases fuel with
            | zero =>
                rw [extProb_eq_zero_of_false _ _ (fun A hA => ?_)]
                · positivity
                · have hAeq := hAg A hA
                  have hsub : S_loc ⊆ Finset.univ ×ˢ bfsVerts A x lvl := by
                    rw [← hAeq.1]; exact Finset.subset_union_left
                  have hle : S_loc.card ≤ 2 * (bfsVerts A x lvl).card := by
                    calc S_loc.card ≤ (Finset.univ ×ˢ bfsVerts A x lvl).card :=
                          Finset.card_le_card hsub
                      _ = 2 * (bfsVerts A x lvl).card := by simp
                  have hbv := bfsVerts_card_le A x lvl
                  have hle2 : 2 ^ (lvl + 1) ≤ 2 ^ r :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
                  have hM2 : M = 2 * 2 ^ r := by simp [M, pow_succ']
                  have h1 : 1 ≤ 2 ^ (lvl + 1) := Nat.one_le_two_pow
                  omega
            | succ fuel' =>
                rw [extProb_split_fresh (Finset.univ ×ˢ W ∪ S_loc) g_cur p hp_notMem Good]
                have hins_eq : insert p (Finset.univ ×ˢ W ∪ S_loc) =
                    Finset.univ ×ˢ W ∪ insert p S_loc := by
                  ext q; simp only [Finset.mem_insert, Finset.mem_union]; tauto
                simp_rw [hins_eq]
                have hScard_ins : (insert p S_loc).card = S_loc.card + 1 :=
                  Finset.card_insert_of_notMem hp_inv.1
                -- Bound each branch `y : Fin n`
                have hy_W : ∀ y ∈ W,
                    extProb (Finset.univ ×ˢ W ∪ insert p S_loc) (Function.update g_cur p y) Good = 0 := by
                  intro y hyW
                  refine extProb_eq_zero_of_false _ _ (fun A hA hG => ?_)
                  have hAp : A p.1 p.2 = y := by
                    have := hA p (Finset.mem_union_right _ (Finset.mem_insert_self p S_loc))
                    simpa using this
                  have hA0 : agreesOnSlots A (Finset.univ ×ˢ W ∪ S_loc) g_cur := fun q hq => by
                    have hne : q ≠ p := fun h => hp_notMem (h ▸ hq)
                    have := hA q (by
                      simp only [Finset.mem_union, Finset.mem_insert] at hq ⊢; tauto)
                    simpa [hne] using this
                  have hp_lvl : p.2 ∈ bfsVerts A x lvl := by
                    have hmem : p ∈ Finset.univ ×ˢ bfsVerts A x lvl := by
                      rw [← (hAg A hA0).1]
                      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_self ..))
                    simpa using hmem
                  have hy_bv : y ∈ bfsVerts A x r := by
                    have hy1 : y ∈ bfsVerts A x (lvl + 1) := by
                      rw [← hAp]
                      cases hc : p.1
                      · simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
                        exact Or.inl (Or.inr ⟨p.2, hp_lvl, rfl⟩)
                      · simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
                        exact Or.inr ⟨p.2, hp_lvl, rfl⟩
                    exact bfsVerts_mono A x (by omega) hy1
                  exact Finset.disjoint_left.mp hG.1 hy_bv hyW
                -- Case `y ∉ W ∧ y ∉ V`: `V` grows by 1, `sur` unchanged, `k` unchanged.
                have hy_new : ∀ y : Fin n, y ∉ W → y ∉ V →
                    extProb (Finset.univ ×ˢ W ∪ insert p S_loc) (Function.update g_cur p y) Good ≤
                      ((fuel'.choose k : ℕ) : ℝ) * ((M : ℝ) / (n : ℝ)) ^ k * B := by
                  intro y hyW hyV
                  have hVW' : Disjoint (insert y V) W :=
                    Finset.disjoint_insert_left.mpr ⟨hyW, hVW⟩
                  have hy_not_nx : y ∉ next := fun h => hyV (hnxinv y h).1
                  refine ih fuel' d lvl k q' (y :: next) (insert y V) (insert p S_loc) sur
                    (Function.update g_cur p y) (by omega) hld (by omega) hsk hVW' hq'nd
                    (List.nodup_cons.mpr ⟨hy_not_nx, hnxnd⟩) ?_ ?_ ?_ ?_ ?_
                  · intro q hq
                    have hqi := hqinv q (List.mem_cons_of_mem p hq)
                    have hne : q ≠ p := fun h => hp_not_q' (h ▸ hq)
                    exact ⟨by simp [Finset.mem_insert, hne, hqi.1],
                      Finset.mem_insert_of_mem hqi.2.1, hqi.2.2⟩
                  · intro q hq
                    rcases Finset.mem_insert.mp hq with rfl | hqS
                    · exact ⟨Finset.mem_insert_of_mem hp_inv.2.1, hp_inv.2.2⟩
                    · exact ⟨Finset.mem_insert_of_mem (hSinv q hqS).1, (hSinv q hqS).2⟩
                  · intro v hv
                    rcases List.mem_cons.mp hv with hvy | hv'
                    · subst hvy
                      refine ⟨Finset.mem_insert_self v V, hyW, ?_, ?_, ?_, ?_⟩
                      · intro h; rcases Finset.mem_insert.mp h with h1 | h1
                        · have hv_eq : v = p.2 := congrArg Prod.snd h1
                          exact hyV (hv_eq ▸ hp_inv.2.1)
                        · exact hyV (hSinv _ h1).1
                      · intro h; rcases Finset.mem_insert.mp h with h1 | h1
                        · have hv_eq : v = p.2 := congrArg Prod.snd h1
                          exact hyV (hv_eq ▸ hp_inv.2.1)
                        · exact hyV (hSinv _ h1).1
                      · intro h; exact hyV (hqinv _ (List.mem_cons_of_mem p h)).2.1
                      · intro h; exact hyV (hqinv _ (List.mem_cons_of_mem p h)).2.1
                    · rcases hnxinv v hv' with ⟨h1, h2, h3, h4, h5, h6⟩
                      have hne1 : (false, v) ≠ p := fun h => h5 (h ▸ List.mem_cons_self ..)
                      have hne2 : (true, v) ≠ p := fun h => h6 (h ▸ List.mem_cons_self ..)
                      exact ⟨Finset.mem_insert_of_mem h1, h2,
                        by simp [Finset.mem_insert, hne1, h3],
                        by simp [Finset.mem_insert, hne2, h4],
                        fun h => h5 (List.mem_cons_of_mem p h),
                        fun h => h6 (List.mem_cons_of_mem p h)⟩
                  · rw [Finset.card_insert_of_notMem hyV, hScard_ins]; omega
                  · intro A hA
                    have hAp : A p.1 p.2 = y := by
                      have := hA p (Finset.mem_union_right _ (Finset.mem_insert_self p S_loc))
                      simpa using this
                    have hA0 : agreesOnSlots A (Finset.univ ×ˢ W ∪ S_loc) g_cur := fun q hq => by
                      have hne : q ≠ p := fun h => hp_notMem (h ▸ hq)
                      have := hA q (by
                        simp only [Finset.mem_union, Finset.mem_insert] at hq ⊢; tauto)
                      simpa [hne] using this
                    rcases hAg A hA0 with ⟨hS0, hV0, hnx0⟩
                    refine ⟨?_, ?_, ?_⟩
                    · rw [← hS0]; ext q
                      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
                      tauto
                    · rw [Finset.image_insert, hAp, hV0]
                      ext z; simp only [Finset.mem_insert, Finset.mem_union]; tauto
                    · have hy_not_lvl : y ∉ bfsVerts A x lvl := fun h =>
                        hyV (hV0 ▸ Finset.mem_union_left _ h)
                      rw [List.toFinset_cons, hnx0]
                      ext z
                      simp only [Finset.mem_insert, Finset.mem_sdiff]
                      constructor
                      · rintro (rfl | ⟨h1, h2⟩)
                        · exact ⟨Or.inl rfl, hy_not_lvl⟩
                        · exact ⟨Or.inr h1, h2⟩
                      · rintro ⟨rfl | h1, h2⟩
                        · exact Or.inl rfl
                        · exact Or.inr ⟨h1, h2⟩
                -- Case `y ∉ W ∧ y ∈ V`: `sur` increases by 1; `k` drops to `k - 1` (stays `0` if `k = 0`).
                have hy_hit : ∀ y ∈ V, y ∉ W →
                    extProb (Finset.univ ×ˢ W ∪ insert p S_loc) (Function.update g_cur p y) Good ≤
                      ((fuel'.choose (k - 1) : ℕ) : ℝ) * ((M : ℝ) / (n : ℝ)) ^ (k - 1) * B := by
                  intro y hyV hyW
                  refine ih fuel' d lvl (k - 1) q' next V (insert p S_loc) (sur + 1)
                    (Function.update g_cur p y) (by omega) hld (by omega) (by omega) hVW hq'nd
                    hnxnd ?_ ?_ ?_ ?_ ?_
                  · intro q hq
                    have hqi := hqinv q (List.mem_cons_of_mem p hq)
                    have hne : q ≠ p := fun h => hp_not_q' (h ▸ hq)
                    exact ⟨by simp [Finset.mem_insert, hne, hqi.1], hqi.2.1, hqi.2.2⟩
                  · intro q hq
                    rcases Finset.mem_insert.mp hq with rfl | hqS
                    · exact ⟨hp_inv.2.1, hp_inv.2.2⟩
                    · exact hSinv q hqS
                  · intro v hv
                    rcases hnxinv v hv with ⟨h1, h2, h3, h4, h5, h6⟩
                    have hne1 : (false, v) ≠ p := fun h => h5 (h ▸ List.mem_cons_self ..)
                    have hne2 : (true, v) ≠ p := fun h => h6 (h ▸ List.mem_cons_self ..)
                    exact ⟨h1, h2,
                      by simp [Finset.mem_insert, hne1, h3],
                      by simp [Finset.mem_insert, hne2, h4],
                      fun h => h5 (List.mem_cons_of_mem p h),
                      fun h => h6 (List.mem_cons_of_mem p h)⟩
                  · rw [hScard_ins]; omega
                  · intro A hA
                    have hAp : A p.1 p.2 = y := by
                      have := hA p (Finset.mem_union_right _ (Finset.mem_insert_self p S_loc))
                      simpa using this
                    have hA0 : agreesOnSlots A (Finset.univ ×ˢ W ∪ S_loc) g_cur := fun q hq => by
                      have hne : q ≠ p := fun h => hp_notMem (h ▸ hq)
                      have := hA q (by
                        simp only [Finset.mem_union, Finset.mem_insert] at hq ⊢; tauto)
                      simpa [hne] using this
                    rcases hAg A hA0 with ⟨hS0, hV0, hnx0⟩
                    refine ⟨?_, ?_, hnx0⟩
                    · rw [← hS0]; ext q
                      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
                      tauto
                    · rw [Finset.image_insert, hAp]
                      ext z
                      simp only [Finset.mem_union, Finset.mem_insert]
                      constructor
                      · intro hz; rw [hV0] at hz
                        rcases Finset.mem_union.mp hz with h1 | h2
                        · exact Or.inl h1
                        · exact Or.inr (Or.inr h2)
                      · rintro (h1 | rfl | h2)
                        · rw [hV0]; exact Finset.mem_union_left _ h1
                        · exact hyV
                        · rw [hV0]; exact Finset.mem_union_right _ h2
                -- Now combine the sum over `y : Fin n`!
                cases k with
                | zero =>
                    have hsum : ∑ y : Fin n,
                        extProb (Finset.univ ×ˢ W ∪ insert p S_loc)
                          (Function.update g_cur p y) Good ≤ (n : ℝ) * B := by
                      calc ∑ y : Fin n, extProb (Finset.univ ×ˢ W ∪ insert p S_loc)
                              (Function.update g_cur p y) Good
                          ≤ ∑ _y : Fin n, B := by
                            refine Finset.sum_le_sum (fun y _ => ?_)
                            by_cases hyW : y ∈ W
                            · rw [hy_W y hyW]; exact hB
                            · by_cases hyV : y ∈ V
                              · simpa using hy_hit y hyV hyW
                              · simpa using hy_new y hyW hyV
                        _ = (n : ℝ) * B := by simp
                    rw [div_le_iff₀ hn_pos]
                    simpa [mul_comm] using hsum
                | succ k' =>
                    have hV_le_M : (V.card : ℝ) ≤ (M : ℝ) := by
                      have h1 : V.card ≤ S_loc.card + 1 := by omega
                      have h2 : S_loc.card + 1 ≤ M := by omega
                      exact_mod_cast le_trans h1 h2
                    set T1 : ℝ := ((fuel'.choose k' : ℕ) : ℝ) * ((M : ℝ) / (n : ℝ)) ^ k' * B
                    set T2 : ℝ := ((fuel'.choose (k' + 1) : ℕ) : ℝ) * ((M : ℝ) / (n : ℝ)) ^ (k' + 1) * B
                    have hT1_nn : 0 ≤ T1 := by positivity
                    have hT2_nn : 0 ≤ T2 := by positivity
                    have hsum : ∑ y : Fin n,
                        extProb (Finset.univ ×ˢ W ∪ insert p S_loc)
                          (Function.update g_cur p y) Good ≤
                        (V.card : ℝ) * T1 + (n : ℝ) * T2 := by
                      have hsplit : ∀ y : Fin n,
                          extProb (Finset.univ ×ˢ W ∪ insert p S_loc)
                            (Function.update g_cur p y) Good ≤
                          (if y ∈ V then T1 else 0) + T2 := by
                        intro y
                        by_cases hyW : y ∈ W
                        · rw [hy_W y hyW]; split_ifs <;> linarith
                        · by_cases hyV : y ∈ V
                          · simp only [hyV, ↓reduceIte]
                            have h1 := hy_hit y hyV hyW
                            simp only [Nat.add_sub_cancel] at h1
                            linarith
                          · simp only [hyV, ↓reduceIte, zero_add]
                            exact hy_new y hyW hyV
                      calc ∑ y : Fin n, extProb (Finset.univ ×ˢ W ∪ insert p S_loc)
                              (Function.update g_cur p y) Good
                          ≤ ∑ y : Fin n, ((if y ∈ V then T1 else 0) + T2) :=
                            Finset.sum_le_sum (fun y _ => hsplit y)
                        _ = (∑ y : Fin n, if y ∈ V then T1 else 0) + ∑ _y : Fin n, T2 :=
                            Finset.sum_add_distrib
                        _ = (V.card : ℝ) * T1 + (n : ℝ) * T2 := by
                            simp [Finset.sum_ite_mem]
                    rw [div_le_iff₀ hn_pos]
                    calc ∑ y : Fin n, extProb (Finset.univ ×ˢ W ∪ insert p S_loc)
                            (Function.update g_cur p y) Good
                        ≤ (V.card : ℝ) * T1 + (n : ℝ) * T2 := hsum
                      _ ≤ (M : ℝ) * T1 + (n : ℝ) * T2 := by gcongr
                      _ = (((fuel' + 1).choose (k' + 1) : ℕ) : ℝ) *
                            ((M : ℝ) / (n : ℝ)) ^ (k' + 1) * B * (n : ℝ) := by
                          rw [Nat.choose_succ_succ, Nat.cast_add]
                          dsimp only [T1, T2]
                          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
                          rw [pow_succ]
                          field_simp
  -- Now instantiate `hmain` at `lvl = 0, d = r - 1, q = [(false, x), (true, x)], V = {x}, S_loc = ∅, sur = 0, k = 3`.
  by_cases hxW : x ∈ W
  · rw [extProb_eq_zero_of_false _ _ (fun A _ hG =>
      Finset.disjoint_left.mp hG.1 (self_mem_bfsVerts A x r) hxW)]
    positivity
  · have h := hmain (M + (r - 1)) M (r - 1) 0 3 [(false, x), (true, x)] [] {x} ∅ 0 g
      rfl (by omega) (by simp) (by omega)
      (Finset.disjoint_singleton_left.mpr hxW) (by simp) List.nodup_nil
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> simp [hxW])
      (by simp) (by simp) (by simp)
      (by intro A _; refine ⟨?_, ?_, ?_⟩
          · ext ⟨c, v⟩; cases c <;> simp [bfsVerts]
          · simp [bfsVerts]
          · simp [bfsVerts])
    simpa only [Finset.union_empty] using h

private def hasSixDisjointTx3 (n : ℕ) (A : BinaryDFA n) : Prop :=
  ∃ f : Fin 6 → Fin n,
    (∀ i, 3 ≤ treeExcess A (f i) (R0Param n)) ∧
    (∀ i j, i ≠ j → Disjoint (bfsVerts A (f i) (R0Param n)) (bfsVerts A (f j) (R0Param n)))

private lemma prob_hasSixDisjointTx3_le (n : ℕ) [NeZero n] :
    (dfaProb n).prob (hasSixDisjointTx3 n) ≤
      (2 : ℝ) ^ (36 * (R0Param n + 1)) / (n : ℝ) ^ 12 := by
  classical
  set r : ℕ := R0Param n
  have hr : 1 ≤ r := by unfold r R0Param s1Param; omega
  set M : ℕ := 2 ^ (r + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  set p1 : ℝ := ((M.choose 3 : ℕ) : ℝ) * ((M : ℝ) / (n : ℝ)) ^ 3
  have hp1_nn : 0 ≤ p1 := by positivity
  -- Chain `extProb_bfs_tx_ge` over a list `xs : List (Fin n)`.
  have hchain : ∀ (xs : List (Fin n)) (W : Finset (Fin n)) (g : Bool × Fin n → Fin n),
      extProb (Finset.univ ×ˢ W) g
        (fun A =>
          (∀ x ∈ xs, Disjoint (bfsVerts A x r) W ∧ 3 ≤ treeExcess A x r) ∧
          xs.Pairwise (fun x y => Disjoint (bfsVerts A x r) (bfsVerts A y r))) ≤
      p1 ^ xs.length := by
    intro xs
    induction xs with
    | nil =>
        intro W g
        simp only [List.length_nil, pow_zero]
        unfold extProb
        exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card (fun A hA => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢; exact hA.1))
          (Nat.cast_nonneg _)
    | cons x xs ih =>
        intro W g
        let E_cont (A : BinaryDFA n) : Prop :=
          (∀ y ∈ xs, Disjoint (bfsVerts A y r) (W ∪ bfsVerts A x r) ∧ 3 ≤ treeExcess A y r) ∧
          xs.Pairwise (fun y z => Disjoint (bfsVerts A y r) (bfsVerts A z r))
        have hmono : extProb (Finset.univ ×ˢ W) g
              (fun A =>
                (∀ y ∈ x :: xs, Disjoint (bfsVerts A y r) W ∧ 3 ≤ treeExcess A y r) ∧
                (x :: xs).Pairwise (fun y z => Disjoint (bfsVerts A y r) (bfsVerts A z r))) ≤
            extProb (Finset.univ ×ˢ W) g
              (fun A => Disjoint (bfsVerts A x r) W ∧ 3 ≤ treeExcess A x r ∧ E_cont A) := by
          refine extProb_mono _ _ (fun A _ ⟨hall, hpw⟩ => ?_)
          rcases List.pairwise_cons.mp hpw with ⟨hdisj_x, hpw_xs⟩
          have hx := hall x (List.mem_cons_self ..)
          refine ⟨hx.1, hx.2, fun y hy => ?_, hpw_xs⟩
          have hy' := hall y (List.mem_cons_of_mem x hy)
          exact ⟨Finset.disjoint_union_right.mpr ⟨hy'.1, (hdisj_x y hy).symm⟩, hy'.2⟩
        have hstep := extProb_bfs_tx_ge r hr x W g E_cont (p1 ^ xs.length) (pow_nonneg hp1_nn _)
          (fun V_x g' _ hVx => by
            refine le_trans (extProb_mono _ _ (fun A hA hE => ?_)) (ih (W ∪ V_x) g')
            refine ⟨fun y hy => ⟨?_, (hE.1 y hy).2⟩, hE.2⟩
            rw [← hVx A hA]
            exact (hE.1 y hy).1)
        rw [List.length_cons, pow_succ']
        exact le_trans hmono hstep
  have hsingle : ∀ f : Fin 6 → Fin n,
      (dfaProb n).prob (fun A =>
        (∀ i, 3 ≤ treeExcess A (f i) r) ∧
        (∀ i j, i ≠ j → Disjoint (bfsVerts A (f i) r) (bfsVerts A (f j) r))) ≤
      p1 ^ 6 := by
    intro f
    let xs : List (Fin n) := List.ofFn f
    have hxs_len : xs.length = 6 := by simp [xs]
    have h0 := hchain xs ∅ (fun _ => 0)
    simp only [Finset.product_empty, extProb_empty, hxs_len] at h0
    refine le_trans ((dfaProb n).prob_mono (fun A ⟨h1, h2⟩ => ?_)) h0
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      exact ⟨Finset.disjoint_empty_right _, h1 i⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [xs, List.getElem_ofFn]
      exact h2 ⟨i, by omega⟩ ⟨j, by omega⟩ (by intro h; simp [Fin.ext_iff] at h; omega)
  have hp1_le : p1 ≤ ((M : ℝ) ^ 6) / (n : ℝ) ^ 3 := by
    have hch : M.choose 3 ≤ M ^ 3 := by
      calc M.choose 3 ≤ Nat.factorial 3 * M.choose 3 :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos 3)
        _ = M.descFactorial 3 := (Nat.descFactorial_eq_factorial_mul_choose M 3).symm
        _ ≤ M ^ 3 := Nat.descFactorial_le_pow M 3
    have hchR : ((M.choose 3 : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hch
    calc p1 = ((M.choose 3 : ℕ) : ℝ) * ((M : ℝ) / (n : ℝ)) ^ 3 := rfl
      _ ≤ (M : ℝ) ^ 3 * ((M : ℝ) / (n : ℝ)) ^ 3 := by gcongr
      _ = (M : ℝ) ^ 6 / (n : ℝ) ^ 3 := by ring
  calc (dfaProb n).prob (hasSixDisjointTx3 n)
      ≤ (dfaProb n).prob (fun A => ∃ f ∈ (Finset.univ : Finset (Fin 6 → Fin n)),
          (∀ i, 3 ≤ treeExcess A (f i) r) ∧
          (∀ i j, i ≠ j → Disjoint (bfsVerts A (f i) r) (bfsVerts A (f j) r))) :=
        (dfaProb n).prob_mono (fun A ⟨f, hf⟩ => ⟨f, Finset.mem_univ f, hf⟩)
    _ ≤ ∑ f : Fin 6 → Fin n, (dfaProb n).prob (fun A =>
          (∀ i, 3 ≤ treeExcess A (f i) r) ∧
          (∀ i j, i ≠ j → Disjoint (bfsVerts A (f i) r) (bfsVerts A (f j) r))) :=
        (dfaProb n).prob_exists_finset_le _ _
    _ ≤ ∑ _f : Fin 6 → Fin n, p1 ^ 6 := Finset.sum_le_sum (fun f _ => hsingle f)
    _ = (n : ℝ) ^ 6 * p1 ^ 6 := by simp
    _ ≤ (n : ℝ) ^ 6 * ((M : ℝ) ^ 6 / (n : ℝ) ^ 3) ^ 6 := by gcongr
    _ = (2 : ℝ) ^ (36 * (R0Param n + 1)) / (n : ℝ) ^ 12 := by
        have hMR : (M : ℝ) = (2 : ℝ) ^ (R0Param n + 1) := by
          simp only [M, r, Nat.cast_pow, Nat.cast_ofNat]
        rw [hMR]
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have hpow : (n : ℝ) ^ 18 = (n : ℝ) ^ 6 * (n : ℝ) ^ 12 := by ring
        rw [hpow, show (R0Param n + 1) * (6 * 6) = 36 * (R0Param n + 1) by ring]
        field_simp

private lemma card_excisionB0_le_aux {n : ℕ} {A : BinaryDFA n} (r K0 : ℕ)
    (hr : 3 ≤ r) (hK0_pos : 1 ≤ K0)
    (hsink : (sinkVerts A).card < 10)
    (hno6 : ¬ ∃ f : Fin 6 → Fin n,
      (∀ i, 3 ≤ treeExcess A (f i) r) ∧
      (∀ i j, i ≠ j → Disjoint (bfsVerts A (f i) r) (bfsVerts A (f j) r)))
    (hpre : goodPreimageEvent n r K0 A) :
    (open Classical in
      Finset.univ.filter (fun x : Fin n =>
        3 ≤ treeExcess A x r ∨ (sinkVerts A ∩ bfsVerts A x r).Nonempty)).card ≤
      6 * 2 ^ (2 * r + 2) * K0 := by
  let B0 : Finset (Fin n) := open Classical in
    Finset.univ.filter (fun x : Fin n =>
      3 ≤ treeExcess A x r ∨ (sinkVerts A ∩ bfsVerts A x r).Nonempty)
  let IsFam (C : Finset (Fin n)) : Prop :=
    (∀ x ∈ C, 3 ≤ treeExcess A x r) ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (bfsVerts A x r) (bfsVerts A y r))
  let fams : Finset (Finset (Fin n)) :=
    open Classical in Finset.univ.powerset.filter IsFam
  have hfams_ne : fams.Nonempty := ⟨∅, by simp [fams, IsFam]⟩
  rcases Finset.exists_max_image fams Finset.card hfams_ne with ⟨C, hCmem, hCmax⟩
  have hC : IsFam C := (Finset.mem_filter.mp hCmem).2
  have hC_le_5 : C.card ≤ 5 := by
    by_contra hgt
    have hge6 : 6 ≤ C.card := by omega
    rcases Finset.exists_subset_card_eq hge6 with ⟨C6, hC6sub, hC6card⟩
    let e : Fin 6 ≃ C6 := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hC6card)).symm
    refine hno6 ⟨fun i => (e i).1, ?_, ?_⟩
    · intro i; exact hC.1 _ (hC6sub (e i).2)
    · intro i j hij
      refine hC.2 _ (hC6sub (e i).2) _ (hC6sub (e j).2) ?_
      intro heq
      exact hij (e.injective (Subtype.ext heq))
  let W : Finset (Fin n) := C.biUnion (fun c => bfsVerts A c r) ∪ sinkVerts A
  have hB0_meets_W : ∀ x ∈ B0, ∃ z ∈ W, z ∈ bfsVerts A x r := by
    intro x hx
    simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with htx | hsk
    · by_cases hxC : x ∈ C
      · refine ⟨x, Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
          ⟨x, hxC, self_mem_bfsVerts A x r⟩)), self_mem_bfsVerts A x r⟩
      · by_contra hno
        push Not at hno
        have hdisj : ∀ c ∈ C, Disjoint (bfsVerts A x r) (bfsVerts A c r) := by
          intro c hc
          rw [Finset.disjoint_left]
          intro z hzx hzc
          exact hno z (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨c, hc, hzc⟩))) hzx
        have hins_mem : insert x C ∈ fams := by
          simp only [fams, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            IsFam]
          refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_⟩
          · rcases Finset.mem_insert.mp hu with rfl | huC
            · exact htx
            · exact hC.1 u huC
          · rcases Finset.mem_insert.mp hu with rfl | huC <;>
              rcases Finset.mem_insert.mp hv with rfl | hvC
            · exact absurd rfl huv
            · exact hdisj v hvC
            · exact (hdisj u huC).symm
            · exact hC.2 u huC v hvC huv
        have hle := hCmax (insert x C) hins_mem
        rw [Finset.card_insert_of_notMem hxC] at hle
        omega
    · rcases hsk with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hzS, hzx⟩
      exact ⟨z, Finset.mem_union.mpr (Or.inr hzS), hzx⟩
  have hW_card : W.card ≤ 5 * 2 ^ (r + 1) + 9 := by
    calc W.card ≤ (C.biUnion (fun c => bfsVerts A c r)).card + (sinkVerts A).card :=
          Finset.card_union_le _ _
      _ ≤ (∑ c ∈ C, (bfsVerts A c r).card) + (sinkVerts A).card :=
          Nat.add_le_add_right Finset.card_biUnion_le _
      _ ≤ (∑ _c ∈ C, 2 ^ (r + 1)) + 9 := by
          refine Nat.add_le_add (Finset.sum_le_sum (fun c _ => ?_)) (by omega)
          exact le_trans (bfsVerts_card_le A c r) (Nat.sub_le _ _)
      _ = C.card * 2 ^ (r + 1) + 9 := by simp
      _ ≤ 5 * 2 ^ (r + 1) + 9 := by gcongr
  have hB0_sub : B0 ⊆
      W.biUnion (fun z =>
        (Finset.range (r + 1)).biUnion (fun d =>
          (Finset.univ : Finset (Fin d → Bool)).biUnion (fun w =>
            preimageSet A (List.ofFn w) z))) := by
    intro x hx
    rcases hB0_meets_W x hx with ⟨z, hzW, hzx⟩
    rcases (mem_bfsVerts_iff_applyWord A x r z).mp hzx with ⟨w, hw, hwx⟩
    refine Finset.mem_biUnion.mpr ⟨z, hzW, Finset.mem_biUnion.mpr
      ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hw),
       Finset.mem_biUnion.mpr ⟨fun i : Fin w.length => w[i.1], Finset.mem_univ _, ?_⟩⟩⟩
    simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_getElem]
    exact hwx
  have hpre_all : ∀ (z : Fin n) (d : ℕ), d ≤ r → ∀ (w : Fin d → Bool),
      (preimageSet A (List.ofFn w) z).card ≤ K0 := by
    intro z d hd w
    cases d with
    | zero =>
        have h1 : (preimageSet A (List.ofFn w) z).card ≤ 1 := by
          have hsub : preimageSet A (List.ofFn w) z ⊆ {z} := by
            intro x hx
            simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and,
              List.ofFn_zero, applyWord_nil] at hx
            exact Finset.mem_singleton.mpr hx
          exact le_trans (Finset.card_le_card hsub) (by simp)
        exact le_trans h1 hK0_pos
    | succ d' =>
        exact hpre z (List.ofFn w) (by simp) (by simpa using hd)
  have hB0_card : B0.card ≤ W.card * 2 ^ (r + 1) * K0 := by
    calc B0.card
        ≤ (W.biUnion (fun z =>
            (Finset.range (r + 1)).biUnion (fun d =>
              (Finset.univ : Finset (Fin d → Bool)).biUnion (fun w =>
                preimageSet A (List.ofFn w) z)))).card := Finset.card_le_card hB0_sub
      _ ≤ ∑ z ∈ W, ((Finset.range (r + 1)).biUnion (fun d =>
            (Finset.univ : Finset (Fin d → Bool)).biUnion (fun w =>
              preimageSet A (List.ofFn w) z))).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ W, 2 ^ (r + 1) * K0 := by
          refine Finset.sum_le_sum (fun z _ => ?_)
          calc ((Finset.range (r + 1)).biUnion _).card
              ≤ ∑ d ∈ Finset.range (r + 1),
                  ((Finset.univ : Finset (Fin d → Bool)).biUnion (fun w =>
                    preimageSet A (List.ofFn w) z)).card := Finset.card_biUnion_le
            _ ≤ ∑ d ∈ Finset.range (r + 1), 2 ^ d * K0 := by
                refine Finset.sum_le_sum (fun d hd => ?_)
                have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
                calc ((Finset.univ : Finset (Fin d → Bool)).biUnion _).card
                    ≤ ∑ w : Fin d → Bool, (preimageSet A (List.ofFn w) z).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ _w : Fin d → Bool, K0 :=
                      Finset.sum_le_sum (fun w _ => hpre_all z d hdr w)
                  _ = 2 ^ d * K0 := by simp
            _ = (∑ d ∈ Finset.range (r + 1), 2 ^ d) * K0 := by rw [← Finset.sum_mul]
            _ ≤ 2 ^ (r + 1) * K0 := by
                gcongr
                have hsum2 : ∀ m : ℕ, ∑ d ∈ Finset.range (m + 1), 2 ^ d ≤ 2 ^ (m + 1) := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ih =>
                      rw [Finset.sum_range_succ]
                      calc (∑ x ∈ Finset.range (m + 1), 2 ^ x) + 2 ^ (m + 1)
                          ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := Nat.add_le_add_right ih _
                        _ = 2 ^ (m + 2) := by ring
                exact hsum2 r
      _ = W.card * (2 ^ (r + 1) * K0) := by simp
      _ = W.card * 2 ^ (r + 1) * K0 := by ring
  have h9_le : 9 ≤ 2 ^ (r + 1) := by
    calc 9 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW_le6 : W.card ≤ 6 * 2 ^ (r + 1) := by omega
  calc B0.card
      ≤ W.card * 2 ^ (r + 1) * K0 := hB0_card
    _ ≤ (6 * 2 ^ (r + 1)) * 2 ^ (r + 1) * K0 := by gcongr
    _ = 6 * 2 ^ (2 * r + 2) * K0 := by
        have hpow : 2 ^ (r + 1) * 2 ^ (r + 1) = 2 ^ (2 * r + 2) := by
          rw [← pow_add]; congr 1; omega
        calc 6 * 2 ^ (r + 1) * 2 ^ (r + 1) * K0
            = 6 * (2 ^ (r + 1) * 2 ^ (r + 1)) * K0 := by ring
          _ = 6 * 2 ^ (2 * r + 2) * K0 := by rw [hpow]

private lemma card_excisionB0_le_K_Z {n : ℕ} {A : BinaryDFA n}
    (hsink : (sinkVerts A).card < 10)
    (hno6 : ¬ hasSixDisjointTx3 n A)
    (hpre : goodPreimageEvent n (R0Param n) (K0Param n) A) :
    (excisionB0 A).card ≤ K_Z n := by
  have hr : 3 ≤ R0Param n := by unfold R0Param s1Param; omega
  have hK0_pos : 1 ≤ K0Param n := by
    unfold K0Param
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    have hr1 : (1 : ℝ) ≤ (R0Param n : ℝ) := by unfold R0Param s1Param; norm_cast; omega
    have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hln : (0 : ℝ) ≤ Real.log (n : ℝ) := by
      cases n with
      | zero => simp
      | succ m => exact Real.log_nonneg (by norm_cast; omega)
    positivity
  exact card_excisionB0_le_aux (R0Param n) (K0Param n) hr hK0_pos hsink hno6 hpre

/-! ### Part 2: Deterministic `tx ≤ 2` Escape off `B₀` -/

/-- Good-tree set `S_⋆ = {y : tx(G_y^lab(s₂)) = 0}`. -/
private noncomputable def S_star (n : ℕ) (A : BinaryDFA n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => treeExcess A y (s2Param n) = 0)

/-- Submatrix of `P_α` restricted to staying inside `V_anc`. -/
private noncomputable def matPOn {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n)) (u v : Fin n) : ℝ :=
  if u ∈ V ∧ v ∈ V then matP A u v else 0

private lemma matPOn_nonneg {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n)) (u v : Fin n) :
    0 ≤ matPOn A V u v := by
  unfold matPOn; split_ifs
  · exact matP_nonneg A u v
  · exact le_rfl

private lemma matPOn_le_matP {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n)) (u v : Fin n) :
    matPOn A V u v ≤ matP A u v := by
  unfold matPOn; split_ifs
  · exact le_rfl
  · exact matP_nonneg A u v

private lemma rowSum_matPow_matPOn_le_one {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n))
    (k : ℕ) (u : Fin n) : rowSum (matPow (matPOn A V) k) u ≤ 1 := by
  calc rowSum (matPow (matPOn A V) k) u
      ≤ rowSum (matPow (matP A) k) u :=
        rowSum_mono (matPow_mono (matPOn_nonneg A V) (matP_nonneg A) (matPOn_le_matP A V) k) u
    _ = 1 := rowSum_matPow_matP A k u

private lemma rowSum_matPow_matPOn_succ {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n))
    (k : ℕ) (u : Fin n) :
    rowSum (matPow (matPOn A V) (k + 1)) u =
      ∑ v : Fin n, matPOn A V u v * rowSum (matPow (matPOn A V) k) v := by
  have h : matPow (matPOn A V) (k + 1) = matMul (matPOn A V) (matPow (matPOn A V) k) :=
    funext fun a => funext fun b => matPow_succ_left (matPOn A V) k a b
  rw [h, rowSum_matMul]

/-- 2-step recurrence bound on `V_anc` with at most one out-degree-2 vertex `v* ∉ Z_sink`. -/
private lemma matPOn_recurrence_bound {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n))
    (hdeg2 : (V.filter (fun u => A false u ∈ V ∧ A true u ∈ V)).card ≤ 1)
    (hnosink : ∀ u ∈ V, A false u ≠ u ∨ A true u ≠ u) :
    ∀ k : ℕ, 1 ≤ k → ∀ u ∈ V,
      rowSum (matPow (matPOn A V) k) u ≤ (8969 / 10000 : ℝ) ^ (k - 1) := by
  set ρ : ℝ := 8969 / 10000
  have hρ_nn : 0 ≤ ρ := by norm_num [ρ]
  have hρ_le1 : ρ ≤ 1 := by norm_num [ρ]
  -- Helper: single-step bound from any `u ∈ V` whose out-degree in `V` is `≤ 1`.
  have hstep_deg1 : ∀ (m : ℕ) (u : Fin n), u ∈ V →
      ¬ (A false u ∈ V ∧ A true u ∈ V) →
      ∀ B : ℝ, 0 ≤ B → (∀ w ∈ V, rowSum (matPow (matPOn A V) m) w ≤ B) →
      rowSum (matPow (matPOn A V) (m + 1)) u ≤ (16 / 25 : ℝ) * B := by
    intro m u huV hnot2 B hB hB_all
    rw [rowSum_matPow_matPOn_succ]
    have hsum : ∑ v : Fin n, matPOn A V u v * rowSum (matPow (matPOn A V) m) v =
        (if A false u ∈ V then (1 - alphaTilt) * rowSum (matPow (matPOn A V) m) (A false u) else 0) +
        (if A true u ∈ V then alphaTilt * rowSum (matPow (matPOn A V) m) (A true u) else 0) := by
      have hterm : ∀ v : Fin n,
          matPOn A V u v * rowSum (matPow (matPOn A V) m) v =
          (if A false u = v ∧ A false u ∈ V then
            (1 - alphaTilt) * rowSum (matPow (matPOn A V) m) v else 0) +
          (if A true u = v ∧ A true u ∈ V then
            alphaTilt * rowSum (matPow (matPOn A V) m) v else 0) := by
        intro v
        unfold matPOn matP
        by_cases h1 : A false u = v <;> by_cases h2 : A true u = v <;> by_cases hv : v ∈ V
        · subst h1; simp [huV, hv, h2]; ring
        · subst h1; simp [huV, hv, h2]
        · subst h1; simp [huV, hv, h2]
        · subst h1; simp [huV, hv, h2]
        · subst h2; simp [huV, hv, h1]
        · subst h2; simp [huV, hv, h1]
        · simp [huV, hv, h1, h2]
        · simp [huV, hv, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · by_cases hf : A false u ∈ V
        · simp [hf]
        · simp [hf]
      · by_cases ht : A true u ∈ V
        · simp [ht]
        · simp [ht]
    rw [hsum]
    have h1a : 1 - alphaTilt = (16 / 25 : ℝ) := by norm_num [alphaTilt]
    have ha : alphaTilt = (9 / 25 : ℝ) := by norm_num [alphaTilt]
    rw [h1a, ha]
    by_cases hf : A false u ∈ V
    · have ht : A true u ∉ V := fun h => hnot2 ⟨hf, h⟩
      simp only [hf, ht, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (hB_all _ hf) (by norm_num)
    · by_cases ht : A true u ∈ V
      · simp only [hf, ht, ↓reduceIte, zero_add]
        have h1 := hB_all _ ht
        nlinarith only [h1, hB]
      · simp only [hf, ht, ↓reduceIte, add_zero]
        nlinarith only [hB]
  -- Strong induction on `k`.
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk u huV
      rcases k with _ | k1
      · omega
      rcases k1 with _ | k2
      · simp only [Nat.sub_self, pow_zero]
        exact rowSum_matPow_matPOn_le_one A V 1 u
      -- Now `k = k2 + 2 ≥ 2`.
      set B1 : ℝ := ρ ^ k2
      set B2 : ℝ := if k2 = 0 then 1 else ρ ^ (k2 - 1)
      have hB1_nn : 0 ≤ B1 := pow_nonneg hρ_nn _
      have hB2_nn : 0 ≤ B2 := by dsimp [B2]; split_ifs <;> positivity
      have hB1_all : ∀ w ∈ V, rowSum (matPow (matPOn A V) (k2 + 1)) w ≤ B1 :=
        fun w hw => ih (k2 + 1) (by omega) (by omega) w hw
      have hB2_all : ∀ w ∈ V, rowSum (matPow (matPOn A V) k2) w ≤ B2 := by
        intro w hw
        cases k2 with
        | zero => simp [B2, rowSum, matPow]
        | succ m => exact ih (m + 1) (by omega) (by omega) w hw
      have hgoal1 : (16 / 25 : ℝ) * B1 ≤ ρ ^ (k2 + 1) := by
        dsimp [B1]; rw [pow_succ']
        have : (16 / 25 : ℝ) ≤ ρ := by norm_num [ρ]
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hρ_nn _)
      by_cases h2 : A false u ∈ V ∧ A true u ∈ V
      · -- `u` is the unique degree-2 vertex in `V`, and `u ∉ Z_sink`.
        have huniq : ∀ w ∈ V, w ≠ u → ¬ (A false w ∈ V ∧ A true w ∈ V) := by
          intro w hwV hwu hw2
          have hu_mem : u ∈ V.filter (fun v => A false v ∈ V ∧ A true v ∈ V) :=
            Finset.mem_filter.mpr ⟨huV, h2⟩
          have hw_mem : w ∈ V.filter (fun v => A false v ∈ V ∧ A true v ∈ V) :=
            Finset.mem_filter.mpr ⟨hwV, hw2⟩
          have hcard2 : 2 ≤ (V.filter (fun v => A false v ∈ V ∧ A true v ∈ V)).card := by
            have hsub : ({u, w} : Finset (Fin n)) ⊆ V.filter (fun v => A false v ∈ V ∧ A true v ∈ V) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hu_mem
              · rcases Finset.mem_singleton.mp hz' with rfl; exact hw_mem
            calc 2 = ({u, w} : Finset (Fin n)).card := by
                  rw [Finset.card_pair hwu.symm]
              _ ≤ _ := Finset.card_le_card hsub
          omega
        -- Expand 1 step from `u`: both `A false u` and `A true u` are in `V`.
        rw [rowSum_matPow_matPOn_succ]
        have hexpand : ∑ v : Fin n, matPOn A V u v * rowSum (matPow (matPOn A V) (k2 + 1)) v =
            (16 / 25 : ℝ) * rowSum (matPow (matPOn A V) (k2 + 1)) (A false u) +
            (9 / 25 : ℝ) * rowSum (matPow (matPOn A V) (k2 + 1)) (A true u) := by
          have hterm : ∀ v : Fin n,
              matPOn A V u v * rowSum (matPow (matPOn A V) (k2 + 1)) v =
              (if A false u = v then (16 / 25 : ℝ) * rowSum (matPow (matPOn A V) (k2 + 1)) v else 0) +
              (if A true u = v then (9 / 25 : ℝ) * rowSum (matPow (matPOn A V) (k2 + 1)) v else 0) := by
            intro v
            unfold matPOn matP
            have h1a : 1 - alphaTilt = (16 / 25 : ℝ) := by norm_num [alphaTilt]
            have ha : alphaTilt = (9 / 25 : ℝ) := by norm_num [alphaTilt]
            rw [h1a, ha]
            by_cases hf : A false u = v <;> by_cases ht : A true u = v
            · subst hf; simp [huV, h2.1, ht, add_mul]
            · subst hf; simp [huV, h2.1, ht]
            · subst ht; simp [huV, h2.2, hf]
            · simp [hf, ht]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp
        rw [hexpand]
        rcases hnosink u huV with hf_ne | ht_ne
        · have hf_deg1 := hstep_deg1 k2 (A false u) h2.1 (huniq _ h2.1 hf_ne) B2 hB2_nn hB2_all
          have ht_le := hB1_all (A true u) h2.2
          have hcomb : (16 / 25 : ℝ) * ((16 / 25 : ℝ) * B2) + (9 / 25 : ℝ) * B1 ≤ ρ ^ (k2 + 1) := by
            cases k2 with
            | zero => norm_num [B1, B2, ρ]
            | succ m =>
                dsimp only [B1, B2]
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel]
                have hcoeff : (16 / 25 : ℝ) * (16 / 25 : ℝ) + (9 / 25 : ℝ) * ρ ≤ ρ ^ 2 := by
                  norm_num [ρ]
                calc (16 / 25 : ℝ) * ((16 / 25 : ℝ) * ρ ^ m) + (9 / 25 : ℝ) * ρ ^ (m + 1)
                    = ((16 / 25 : ℝ) * (16 / 25 : ℝ) + (9 / 25 : ℝ) * ρ) * ρ ^ m := by
                      rw [pow_succ']; ring
                  _ ≤ ρ ^ 2 * ρ ^ m := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hρ_nn _)
                  _ = ρ ^ (m + 2) := by rw [← pow_add]; congr 1; omega
          simp only [Nat.add_sub_cancel]
          linarith only [hf_deg1, ht_le, hcomb]
        · have ht_deg1 := hstep_deg1 k2 (A true u) h2.2 (huniq _ h2.2 ht_ne) B2 hB2_nn hB2_all
          have hf_le := hB1_all (A false u) h2.1
          have hcomb : (16 / 25 : ℝ) * B1 + (9 / 25 : ℝ) * ((16 / 25 : ℝ) * B2) ≤ ρ ^ (k2 + 1) := by
            cases k2 with
            | zero => norm_num [B1, B2, ρ]
            | succ m =>
                dsimp only [B1, B2]
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel]
                have hcoeff : (16 / 25 : ℝ) * ρ + (9 / 25 : ℝ) * (16 / 25 : ℝ) ≤ ρ ^ 2 := by
                  norm_num [ρ]
                calc (16 / 25 : ℝ) * ρ ^ (m + 1) + (9 / 25 : ℝ) * ((16 / 25 : ℝ) * ρ ^ m)
                    = ((16 / 25 : ℝ) * ρ + (9 / 25 : ℝ) * (16 / 25 : ℝ)) * ρ ^ m := by
                      rw [pow_succ']; ring
                  _ ≤ ρ ^ 2 * ρ ^ m := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hρ_nn _)
                  _ = ρ ^ (m + 2) := by rw [← pow_add]; congr 1; omega
          simp only [Nat.add_sub_cancel]
          linarith only [ht_deg1, hf_le, hcomb]
      · exact le_trans (hstep_deg1 (k2 + 1) u huV h2 B1 hB1_nn hB1_all) hgoal1

/-- Deterministic `tx ≤ 2` escape off `B₀` with abstract depths `s1, s2`. -/
private lemma tx_le_two_escape_aux {n : ℕ} (A : BinaryDFA n) (x : Fin n) (s1 s2 : ℕ)
    (hs1 : s1 = 26) (hs2 : 1 ≤ s2)
    (htx : treeExcess A x (s1 + s2) ≤ 2)
    (hnosink : ¬ (sinkVerts A ∩ bfsVerts A x (s1 + s2)).Nonempty) :
    ∑ y ∈ (Finset.univ.filter (fun y => treeExcess A y s2 = 0))ᶜ,
      matPow (matP A) s1 x y ≤ 66 / 1000 := by
  classical
  set r : ℕ := s1 + s2
  have hr_pos : 1 ≤ r := by omega
  set V : Finset (Fin n) := bfsVerts A x r
  set Vprev : Finset (Fin n) := bfsVerts A x (r - 1)
  have hVprev_sub : Vprev ⊆ V := bfsVerts_mono A x (by omega)
  -- BFS distance `dist v` for `v ∈ V` (and `0` outside `V`).
  let dist (v : Fin n) : ℕ :=
    if h : ∃ d, v ∈ bfsVerts A x d then Nat.find h else 0
  have hdist_mem : ∀ v ∈ V, v ∈ bfsVerts A x (dist v) := by
    intro v hv
    have hex : ∃ d, v ∈ bfsVerts A x d := ⟨r, hv⟩
    simp only [dist, hex, ↓reduceDIte]
    exact Nat.find_spec hex
  have hdist_le : ∀ (v : Fin n) (d : ℕ), v ∈ bfsVerts A x d → dist v ≤ d := by
    intro v d hd
    have hex : ∃ d, v ∈ bfsVerts A x d := ⟨d, hd⟩
    simp only [dist, hex, ↓reduceDIte]
    exact Nat.find_min' hex hd
  have hdist_min : ∀ v ∈ V, ∀ d < dist v, v ∉ bfsVerts A x d := by
    intro v hv d hd
    have hex : ∃ d, v ∈ bfsVerts A x d := ⟨r, hv⟩
    simp only [dist, hex, ↓reduceDIte] at hd
    exact Nat.find_min hex hd
  have hdist_x : dist x = 0 :=
    Nat.le_zero.mp (hdist_le x 0 (self_mem_bfsVerts A x 0))
  have hdist_eq_zero : ∀ v ∈ V, dist v = 0 → v = x := by
    intro v hv h0
    have hmem := hdist_mem v hv
    rw [h0] at hmem
    simpa [bfsVerts] using hmem
  -- For every `v ∈ V.erase x`, pick a BFS parent `(parC v, par v)` in `bfsVerts A x (dist v - 1)`.
  have hex_par : ∀ v ∈ V.erase x,
      ∃ p : Bool × Fin n, p.2 ∈ bfsVerts A x (dist v - 1) ∧ A p.1 p.2 = v := by
    intro v hv
    have hvV : v ∈ V := Finset.mem_of_mem_erase hv
    have hvx : v ≠ x := Finset.ne_of_mem_erase hv
    have hd_pos : 0 < dist v := Nat.pos_of_ne_zero (fun h0 => hvx (hdist_eq_zero v hvV h0))
    have hmem := hdist_mem v hvV
    have hnot : v ∉ bfsVerts A x (dist v - 1) := hdist_min v hvV (dist v - 1) (by omega)
    rw [show dist v = (dist v - 1) + 1 by omega] at hmem
    simp only [bfsVerts, Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with (h1 | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
    · exact absurd h1 hnot
    · exact ⟨(false, u), hu, rfl⟩
    · exact ⟨(true, u), hu, rfl⟩
  let parPair (v : Fin n) : Bool × Fin n :=
    if h : v ∈ V.erase x then Classical.choose (hex_par v h) else (false, x)
  let par (v : Fin n) : Fin n := (parPair v).2
  let parC (v : Fin n) : Bool := (parPair v).1
  have hpar_spec : ∀ v ∈ V.erase x,
      par v ∈ bfsVerts A x (dist v - 1) ∧ A (parC v) (par v) = v := by
    intro v hv
    simp only [par, parC, parPair, hv, ↓reduceDIte]
    exact Classical.choose_spec (hex_par v hv)
  have hpar_x : par x = x := by simp [par, parPair]
  have hpar_dist_lt : ∀ v ∈ V.erase x, dist (par v) < dist v := by
    intro v hv
    have hvV : v ∈ V := Finset.mem_of_mem_erase hv
    have hvx : v ≠ x := Finset.ne_of_mem_erase hv
    have hd_pos : 0 < dist v := Nat.pos_of_ne_zero (fun h0 => hvx (hdist_eq_zero v hvV h0))
    have hle := hdist_le (par v) (dist v - 1) (hpar_spec v hv).1
    omega
  have hpar_mem_Vprev : ∀ v ∈ V.erase x, par v ∈ Vprev := by
    intro v hv
    have hdv : dist v ≤ r := hdist_le v r (Finset.mem_of_mem_erase hv)
    exact bfsVerts_mono A x (by omega) (hpar_spec v hv).1
  -- BFS tree edges `treeEdges` and surplus edges `surEdges`.
  let treeEdges : Finset (Bool × Fin n) := (V.erase x).image parPair
  have htree_sub : treeEdges ⊆ Finset.univ ×ˢ Vprev := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and]
    exact hpar_mem_Vprev v hv
  have hparPair_inj : Set.InjOn parPair (V.erase x : Set (Fin n)) := by
    intro u hu v hv heq
    have h1 := (hpar_spec u hu).2
    have h2 := (hpar_spec v hv).2
    rw [← h1, ← h2]
    change A (parPair u).1 (parPair u).2 = A (parPair v).1 (parPair v).2
    rw [heq]
  have htree_card : treeEdges.card = V.card - 1 := by
    rw [Finset.card_image_of_injOn hparPair_inj, Finset.card_erase_of_mem (self_mem_bfsVerts A x r)]
  let surEdges : Finset (Bool × Fin n) := (Finset.univ ×ˢ Vprev) \ treeEdges
  have hsur_card : surEdges.card ≤ 2 := by
    have hVcard : 1 ≤ V.card := Finset.card_pos.mpr ⟨x, self_mem_bfsVerts A x r⟩
    have hsc : surEdges.card = 2 * Vprev.card - (V.card - 1) := by
      rw [Finset.card_sdiff_of_subset htree_sub, htree_card]
      simp
    have htx_eq : treeExcess A x r = 2 * Vprev.card + 1 - V.card := by
      unfold treeExcess
      rw [show r = (r - 1) + 1 by omega]
      simp [bfsEdgeCount, Vprev, V, show (r - 1) + 1 = r by omega]
    omega
  let U_sur : Finset (Fin n) := surEdges.image Prod.snd
  -- Ancestor closure `V_anc` of `U_sur` in the BFS tree.
  let V_anc : Finset (Fin n) :=
    U_sur.biUnion (fun w => (Finset.range (r + 1)).image (fun k => par^[k] w))
  have hpar_iter_mem : ∀ (k : ℕ) (w : Fin n), w ∈ Vprev →
      par^[k] w ∈ Vprev ∧ (k ≤ dist w → dist (par^[k] w) ≤ dist w - k) := by
    intro k
    induction k with
    | zero => intro w hw; exact ⟨hw, fun _ => by simp⟩
    | succ k ih =>
        intro w hw
        rw [Function.iterate_succ_apply']
        rcases ih w hw with ⟨hm, hdk⟩
        by_cases hwx : par^[k] w = x
        · rw [hwx, hpar_x]
          exact ⟨self_mem_bfsVerts A x (r - 1), fun _ => by simp [hdist_x]⟩
        · have hmem : par^[k] w ∈ V.erase x :=
            Finset.mem_erase.mpr ⟨hwx, hVprev_sub hm⟩
          refine ⟨hpar_mem_Vprev _ hmem, fun hle => ?_⟩
          have hlt := hpar_dist_lt _ hmem
          have h1 := hdk (by omega)
          omega
  have hpar_iter_x : ∀ (w : Fin n), w ∈ Vprev → par^[r] w = x := by
    intro w hw
    have hdw : dist w ≤ r - 1 := hdist_le w (r - 1) hw
    have h0 : dist (par^[dist w] w) = 0 := by
      have := (hpar_iter_mem (dist w) w hw).2 le_rfl
      omega
    have hx_at : par^[dist w] w = x :=
      hdist_eq_zero _ (hVprev_sub (hpar_iter_mem (dist w) w hw).1) h0
    have hstay : ∀ m : ℕ, par^[dist w + m] w = x := by
      intro m
      induction m with
      | zero => simpa using hx_at
      | succ m ihm => rw [show dist w + (m + 1) = (dist w + m) + 1 by omega,
          Function.iterate_succ_apply', ihm, hpar_x]
    simpa [show dist w + (r - dist w) = r by omega] using hstay (r - dist w)
  have hU_sub_Vprev : U_sur ⊆ Vprev := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
    have hp' := (Finset.mem_sdiff.mp hp).1
    exact (Finset.mem_product.mp hp').2
  have hVanc_sub_Vprev : V_anc ⊆ Vprev := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨w, hw, hu'⟩
    rcases Finset.mem_image.mp hu' with ⟨k, _, rfl⟩
    exact (hpar_iter_mem k w (hU_sub_Vprev hw)).1
  have hU_sub_Vanc : U_sur ⊆ V_anc := by
    intro w hw
    refine Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  have hVanc_par_closed : ∀ u ∈ V_anc, par u ∈ V_anc := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨w, hw, hu'⟩
    rcases Finset.mem_image.mp hu' with ⟨k, hk, rfl⟩
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hlt : k < r
    · refine Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr
        ⟨k + 1, Finset.mem_range.mpr (by omega), Function.iterate_succ_apply' par k w⟩⟩
    · have hkeq : k = r := by omega
      subst hkeq
      rw [hpar_iter_x w (hU_sub_Vprev hw), hpar_x]
      refine Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr
        ⟨r, Finset.mem_range.mpr (by omega), hpar_iter_x w (hU_sub_Vprev hw)⟩⟩
  -- Outside `V_anc` (inside `Vprev`), every outgoing edge is a tree edge and stays outside `V_anc`.
  have htree_of_not_Vanc : ∀ u ∈ Vprev, u ∉ V_anc → ∀ c : Bool,
      (c, u) ∈ treeEdges ∧ A c u ∉ V_anc := by
    intro u huVprev huNot c
    have hnotSur : (c, u) ∉ surEdges := fun h =>
      huNot (hU_sub_Vanc (Finset.mem_image.mpr ⟨(c, u), h, rfl⟩))
    have hmemTree : (c, u) ∈ treeEdges := by
      by_contra hnt
      exact hnotSur (Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ c, huVprev⟩, hnt⟩)
    refine ⟨hmemTree, fun hAc => ?_⟩
    rcases Finset.mem_image.mp hmemTree with ⟨v, hv, hveq⟩
    have hAc_eq : A c u = v := by
      have := (hpar_spec v hv).2
      change A (parPair v).1 (parPair v).2 = v at this
      rw [hveq] at this
      exact this
    have hu_eq : u = par v := (congrArg Prod.snd hveq).symm
    rw [hAc_eq] at hAc
    exact huNot (hu_eq ▸ hVanc_par_closed v hAc)
  -- Any `y ∈ bfsVerts A x s1 \ V_anc` has `treeExcess A y s2 = 0`.
  have hgood_of_not_Vanc : ∀ y ∈ bfsVerts A x s1, y ∉ V_anc → treeExcess A y s2 = 0 := by
    intro y hys1 hyNot
    -- Every `z ∈ bfsVerts A y d` (`d ≤ s2`) is in `bfsVerts A x (s1 + d) \ V_anc` and has `dist y ≤ dist z`.
    have hsub_y : ∀ d ≤ s2, ∀ z ∈ bfsVerts A y d,
        z ∈ bfsVerts A x (s1 + d) ∧ z ∉ V_anc ∧ dist y ≤ dist z := by
      intro d
      induction d with
      | zero =>
          intro _ z hz
          simp only [bfsVerts, Finset.mem_singleton] at hz
          subst hz
          exact ⟨by simpa using hys1, hyNot, le_rfl⟩
      | succ d ih =>
          intro hd z hz
          have hd' : d ≤ s2 := by omega
          simp only [bfsVerts, Finset.mem_union, Finset.mem_image] at hz
          rcases hz with (h1 | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
          · rcases ih hd' z h1 with ⟨h1a, h1b, h1c⟩
            exact ⟨bfsVerts_mono A x (by omega) h1a, h1b, h1c⟩
          · rcases ih hd' u hu with ⟨hua, hub, huc⟩
            have huVprev : u ∈ Vprev := bfsVerts_mono A x (by omega) hua
            rcases htree_of_not_Vanc u huVprev hub false with ⟨htree, hnotV⟩
            rcases Finset.mem_image.mp htree with ⟨v, hv, hveq⟩
            have hAeq : A false u = v := by
              have := (hpar_spec v hv).2
              change A (parPair v).1 (parPair v).2 = v at this
              rw [hveq] at this; exact this
            have hu_par : u = par v := (congrArg Prod.snd hveq).symm
            have hlt : dist u < dist v := hu_par ▸ hpar_dist_lt v hv
            refine ⟨?_, hnotV, by rw [hAeq]; omega⟩
            rw [show s1 + (d + 1) = (s1 + d) + 1 by omega]
            simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
            exact Or.inl (Or.inr ⟨u, hua, rfl⟩)
          · rcases ih hd' u hu with ⟨hua, hub, huc⟩
            have huVprev : u ∈ Vprev := bfsVerts_mono A x (by omega) hua
            rcases htree_of_not_Vanc u huVprev hub true with ⟨htree, hnotV⟩
            rcases Finset.mem_image.mp htree with ⟨v, hv, hveq⟩
            have hAeq : A true u = v := by
              have := (hpar_spec v hv).2
              change A (parPair v).1 (parPair v).2 = v at this
              rw [hveq] at this; exact this
            have hu_par : u = par v := (congrArg Prod.snd hveq).symm
            have hlt : dist u < dist v := hu_par ▸ hpar_dist_lt v hv
            refine ⟨?_, hnotV, by rw [hAeq]; omega⟩
            rw [show s1 + (d + 1) = (s1 + d) + 1 by omega]
            simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
            exact Or.inr ⟨u, hua, rfl⟩
    -- Map `p = (c, u) ∈ Bool × bfsVerts A y (s2 - 1)` to `A c u ∈ (bfsVerts A y s2).erase y` injectively!
    let f : Bool × Fin n → Fin n := fun p => A p.1 p.2
    have hf_maps : ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ bfsVerts A y (s2 - 1),
        f p ∈ (bfsVerts A y s2).erase y := by
      intro ⟨c, u⟩ hp
      have hu : u ∈ bfsVerts A y (s2 - 1) := (Finset.mem_product.mp hp).2
      rcases hsub_y (s2 - 1) (by omega) u hu with ⟨hua, hub, huc⟩
      have huVprev : u ∈ Vprev := bfsVerts_mono A x (by omega) hua
      rcases htree_of_not_Vanc u huVprev hub c with ⟨htree, _⟩
      rcases Finset.mem_image.mp htree with ⟨v, hv, hveq⟩
      have hAeq : A c u = v := by
        have := (hpar_spec v hv).2
        change A (parPair v).1 (parPair v).2 = v at this
        rw [hveq] at this; exact this
      have hu_par : u = par v := (congrArg Prod.snd hveq).symm
      have hlt : dist u < dist v := hu_par ▸ hpar_dist_lt v hv
      have hne_y : A c u ≠ y := fun heq => by rw [hAeq] at heq; subst heq; omega
      refine Finset.mem_erase.mpr ⟨hne_y, ?_⟩
      rw [show s2 = (s2 - 1) + 1 by omega]
      cases c
      · simp only [bfsVerts, Finset.mem_union, Finset.mem_image, f]
        exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
      · simp only [bfsVerts, Finset.mem_union, Finset.mem_image, f]
        exact Or.inr ⟨u, hu, rfl⟩
    have hf_inj : Set.InjOn f (((Finset.univ : Finset Bool) ×ˢ bfsVerts A y (s2 - 1) : Finset (Bool × Fin n)) : Set (Bool × Fin n)) := by
      intro ⟨c1, u1⟩ h1 ⟨c2, u2⟩ h2 heq
      have hu1 : u1 ∈ bfsVerts A y (s2 - 1) := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2
      have hu2 : u2 ∈ bfsVerts A y (s2 - 1) := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2
      rcases hsub_y (s2 - 1) (by omega) u1 hu1 with ⟨hu1a, hu1b, _⟩
      rcases hsub_y (s2 - 1) (by omega) u2 hu2 with ⟨hu2a, hu2b, _⟩
      have ht1 := (htree_of_not_Vanc u1 (bfsVerts_mono A x (by omega) hu1a) hu1b c1).1
      have ht2 := (htree_of_not_Vanc u2 (bfsVerts_mono A x (by omega) hu2a) hu2b c2).1
      rcases Finset.mem_image.mp ht1 with ⟨v1, hv1, hveq1⟩
      rcases Finset.mem_image.mp ht2 with ⟨v2, hv2, hveq2⟩
      have hA1 : A c1 u1 = v1 := by
        have := (hpar_spec v1 hv1).2; change A (parPair v1).1 (parPair v1).2 = v1 at this
        rw [hveq1] at this; exact this
      have hA2 : A c2 u2 = v2 := by
        have := (hpar_spec v2 hv2).2; change A (parPair v2).1 (parPair v2).2 = v2 at this
        rw [hveq2] at this; exact this
      have hv_eq : v1 = v2 := by rw [← hA1, ← hA2]; exact heq
      rw [← hveq1, ← hveq2, hv_eq]
    have hcard_le : 2 * (bfsVerts A y (s2 - 1)).card ≤ (bfsVerts A y s2).card - 1 := by
      calc 2 * (bfsVerts A y (s2 - 1)).card
          = ((Finset.univ : Finset Bool) ×ˢ bfsVerts A y (s2 - 1)).card := by simp
        _ = (((Finset.univ : Finset Bool) ×ˢ bfsVerts A y (s2 - 1)).image f).card :=
            (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ ((bfsVerts A y s2).erase y).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hf_maps)
        _ = (bfsVerts A y s2).card - 1 := Finset.card_erase_of_mem (self_mem_bfsVerts A y s2)
    have htx_y : treeExcess A y s2 = 2 * (bfsVerts A y (s2 - 1)).card + 1 - (bfsVerts A y s2).card := by
      unfold treeExcess
      rw [show s2 = (s2 - 1) + 1 by omega]
      simp [bfsEdgeCount, show (s2 - 1) + 1 = s2 by omega]
    have hy_card : 1 ≤ (bfsVerts A y s2).card :=
      Finset.card_pos.mpr ⟨y, self_mem_bfsVerts A y s2⟩
    omega
  -- Relate `matPow (matP A) k x y` for `y ∈ V_anc` to `matPow (matPOn A V_anc) k x y` for `k ≤ s1`.
  have hwalk_in_Vanc : ∀ k ≤ s1, ∀ y : Fin n,
      (y ∉ bfsVerts A x k → matPow (matP A) k x y = 0) ∧
      (y ∈ V_anc → matPow (matP A) k x y = matPow (matPOn A V_anc) k x y) := by
    intro k
    induction k with
    | zero =>
        intro _ y
        refine ⟨fun hy => ?_, fun hy => ?_⟩
        · have hxy : x ≠ y := fun h => hy (by simp [bfsVerts, h])
          simp [matPow, hxy]
        · simp [matPow]
    | succ k ih =>
        intro hk y
        have hprev := ih (by omega)
        refine ⟨fun hy => ?_, fun hy => ?_⟩
        · change ∑ z : Fin n, matPow (matP A) k x z * matP A z y = 0
          refine Finset.sum_eq_zero (fun z _ => ?_)
          by_cases hz : z ∈ bfsVerts A x k
          · have hzy : matP A z y = 0 := by
              unfold matP
              have hf : A false z ≠ y := fun h => hy (by
                simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
                exact Or.inl (Or.inr ⟨z, hz, h⟩))
              have ht : A true z ≠ y := fun h => hy (by
                simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
                exact Or.inr ⟨z, hz, h⟩)
              simp [hf, ht]
            simp [hzy]
          · simp [(hprev z).1 hz]
        · change ∑ z : Fin n, matPow (matP A) k x z * matP A z y =
            ∑ z : Fin n, matPow (matPOn A V_anc) k x z * matPOn A V_anc z y
          refine Finset.sum_congr rfl (fun z _ => ?_)
          by_cases hzk : z ∈ bfsVerts A x k
          · by_cases hzV : z ∈ V_anc
            · rw [(hprev z).2 hzV]
              simp [matPOn, hzV, hy]
            · have hzy : matP A z y = 0 := by
                have hzVprev : z ∈ Vprev := bfsVerts_mono A x (by omega) hzk
                have hf : A false z ≠ y := fun h =>
                  (htree_of_not_Vanc z hzVprev hzV false).2 (h.symm ▸ hy)
                have ht : A true z ≠ y := fun h =>
                  (htree_of_not_Vanc z hzVprev hzV true).2 (h.symm ▸ hy)
                simp [matP, hf, ht]
              simp [matPOn, hzV, hzy]
          · have h0 : matPow (matP A) k x z = 0 := (hprev z).1 hzk
            have h0' : matPow (matPOn A V_anc) k x z = 0 := by
              have hle := matPow_mono (matPOn_nonneg A V_anc) (matP_nonneg A)
                (matPOn_le_matP A V_anc) k x z
              have hnn := matPow_nonneg (matPOn_nonneg A V_anc) k x z
              linarith
            simp [h0, h0']
  -- Now bound `∑ y ∉ S_star, P^{s1}(x, y) ≤ rowSum (matPow (matPOn A V_anc) s1) x`.
  have hsum_le_Vanc :
      ∑ y ∈ (Finset.univ.filter (fun y => treeExcess A y s2 = 0))ᶜ,
        matPow (matP A) s1 x y ≤
      rowSum (matPow (matPOn A V_anc) s1) x := by
    have hsub : ∀ y ∈ (Finset.univ.filter (fun y => treeExcess A y s2 = 0))ᶜ,
        matPow (matP A) s1 x y ≤ matPow (matPOn A V_anc) s1 x y := by
      intro y hy
      by_cases hys1 : y ∈ bfsVerts A x s1
      · have hyV : y ∈ V_anc := by
          by_contra hnot
          have htx0 := hgood_of_not_Vanc y hys1 hnot
          simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact hy htx0
        rw [(hwalk_in_Vanc s1 le_rfl y).2 hyV]
      · rw [(hwalk_in_Vanc s1 le_rfl y).1 hys1]
        exact matPow_nonneg (matPOn_nonneg A V_anc) s1 x y
    calc ∑ y ∈ (Finset.univ.filter (fun y => treeExcess A y s2 = 0))ᶜ,
            matPow (matP A) s1 x y
        ≤ ∑ y ∈ (Finset.univ.filter (fun y => treeExcess A y s2 = 0))ᶜ,
            matPow (matPOn A V_anc) s1 x y := Finset.sum_le_sum hsub
      _ ≤ ∑ y : Fin n, matPow (matPOn A V_anc) s1 x y :=
          Finset.sum_le_univ_sum_of_nonneg (fun y => matPow_nonneg (matPOn_nonneg A V_anc) s1 x y)
  -- Case split on whether `U_sur` is empty.
  by_cases hUemp : U_sur = ∅
  · have hVanc_emp : V_anc = ∅ := by simp [V_anc, hUemp]
    have hrow0 : rowSum (matPow (matPOn A V_anc) s1) x = 0 := by
      rw [show s1 = 25 + 1 by omega, rowSum_matPow_matPOn_succ]
      refine Finset.sum_eq_zero (fun v _ => ?_)
      simp [matPOn, hVanc_emp]
    linarith [hsum_le_Vanc]
  · -- `U_sur` is nonempty, so `x ∈ V_anc`, and we prove `n_2 ≤ 1`.
    have hUne : U_sur.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUemp
    rcases hUne with ⟨w0, hw0⟩
    have hxVanc : x ∈ V_anc := by
      refine Finset.mem_biUnion.mpr ⟨w0, hw0, Finset.mem_image.mpr
        ⟨r, Finset.mem_range.mpr (by omega), hpar_iter_x w0 (hU_sub_Vprev hw0)⟩⟩
    -- Degree count on `V_anc`: `n_2 ≤ 1`.
    let inEdges : Finset (Bool × Fin n) :=
      (Finset.univ ×ˢ V_anc).filter (fun p => A p.1 p.2 ∈ V_anc)
    let treeIn : Finset (Bool × Fin n) := (V_anc.erase x).image parPair
    let surIn : Finset (Bool × Fin n) := surEdges ∩ inEdges
    have htreeIn_sub : treeIn ⊆ inEdges := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      have hvVanc : v ∈ V_anc := Finset.mem_of_mem_erase hv
      have hvx : v ≠ x := Finset.ne_of_mem_erase hv
      have hvVe : v ∈ V.erase x := Finset.mem_erase.mpr ⟨hvx, hVprev_sub (hVanc_sub_Vprev hvVanc)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        hVanc_par_closed v hvVanc⟩, ?_⟩
      change A (parC v) (par v) ∈ V_anc
      rw [(hpar_spec v hvVe).2]
      exact hvVanc
    have hinEdges_eq : inEdges = treeIn ∪ surIn := by
      ext p
      simp only [Finset.mem_union, surIn, Finset.mem_inter]
      constructor
      · intro hp
        by_cases hpt : p ∈ treeEdges
        · refine Or.inl ?_
          rcases Finset.mem_image.mp hpt with ⟨v, hv, rfl⟩
          have hAv : A (parPair v).1 (parPair v).2 = v := (hpar_spec v hv).2
          have hvVanc : v ∈ V_anc := by rw [← hAv]; exact (Finset.mem_filter.mp hp).2
          exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv, hvVanc⟩, rfl⟩
        · refine Or.inr ⟨?_, hp⟩
          have hpVprev : p ∈ Finset.univ ×ˢ Vprev :=
            Finset.mem_product.mpr ⟨Finset.mem_univ _,
              hVanc_sub_Vprev (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩
          exact Finset.mem_sdiff.mpr ⟨hpVprev, hpt⟩
      · rintro (h | ⟨_, h⟩)
        · exact htreeIn_sub h
        · exact h
    have hdisj_ts : Disjoint treeIn surIn := by
      rw [Finset.disjoint_left]
      intro p hpt hps
      have h1 : p ∈ treeEdges := by
        rcases Finset.mem_image.mp hpt with ⟨v, hv, rfl⟩
        exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr
          ⟨Finset.ne_of_mem_erase hv, hVprev_sub (hVanc_sub_Vprev (Finset.mem_of_mem_erase hv))⟩, rfl⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hps).1).2 h1
    have htreeIn_card : treeIn.card = V_anc.card - 1 := by
      rw [Finset.card_image_of_injOn (hparPair_inj.mono (fun v hv =>
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv,
          hVprev_sub (hVanc_sub_Vprev (Finset.mem_of_mem_erase hv))⟩)),
        Finset.card_erase_of_mem hxVanc]
    have hinEdges_card : inEdges.card = V_anc.card - 1 + surIn.card := by
      rw [hinEdges_eq, Finset.card_union_of_disjoint hdisj_ts, htreeIn_card]
    -- Count `n_0, n_1, n_2`.
    let V0 := V_anc.filter (fun u => A false u ∉ V_anc ∧ A true u ∉ V_anc)
    let V2 := V_anc.filter (fun u => A false u ∈ V_anc ∧ A true u ∈ V_anc)
    have hV0_le_surOut : V0.card ≤ (surEdges \ surIn).card := by
      -- Every `u ∈ V0` is in `U_sur` and has a surplus edge outside `inEdges`.
      have hV0_sub_U : V0 ⊆ U_sur := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huVanc, hnf, hnt⟩
        rcases Finset.mem_biUnion.mp huVanc with ⟨w, hw, hu'⟩
        rcases Finset.mem_image.mp hu' with ⟨k, hk, hku⟩
        cases k with
        | zero => simpa [← hku] using hw
        | succ k' =>
            -- `par^[k'] w` has `par (par^[k'] w) = u` and lies in `V_anc`!
            by_cases hkx : par^[k'] w = x
            · -- Then `u = par x = x`. If `w = x` then `u = w ∈ U_sur`; else `par^[dist w - 1] w` is a child of `x` in `V_anc`.
              have hu_eq_x : u = x := by rw [← hku, Function.iterate_succ_apply', hkx, hpar_x]
              by_cases hwx : w = x
              · exact hu_eq_x ▸ hwx ▸ hw
              · have hdw_pos : 0 < dist w :=
                  Nat.pos_of_ne_zero (fun h0 => hwx (hdist_eq_zero w (hVprev_sub (hU_sub_Vprev hw)) h0))
                let z := par^[dist w - 1] w
                have hz_mem_Vanc : z ∈ V_anc := by
                  have hdw_le : dist w ≤ r - 1 := hdist_le w (r - 1) (hU_sub_Vprev hw)
                  refine Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr
                    ⟨dist w - 1, Finset.mem_range.mpr (by omega), rfl⟩⟩
                have hz_par : par z = x := by
                  have hzeq : par z = par^[dist w] w := by
                    dsimp only [z]
                    rw [← Function.iterate_succ_apply' par (dist w - 1) w]
                    congr 1; omega
                  rw [hzeq]
                  have h0 : dist (par^[dist w] w) = 0 := by
                    have := (hpar_iter_mem (dist w) w (hU_sub_Vprev hw)).2 le_rfl
                    omega
                  exact hdist_eq_zero _ (hVprev_sub (hpar_iter_mem (dist w) w (hU_sub_Vprev hw)).1) h0
                have hz_ne_x : z ≠ x := by
                  intro hzx
                  have hdz : dist z = 0 := by rw [hzx, hdist_x]
                  have hmem_z : w ∈ bfsVerts A x (dist w - 1) := by
                    -- `par^[dist w - 1] w = x` implies `dist w ≤ dist w - 1`, wait: use `dist (par^[j] w) + j ≥ dist w`?
                    -- Even simpler: `par^[k] w = x` implies `dist w ≤ k` because each `par` drops `dist` by `≤ 1`?
                    -- Actually `dist (par v) ≤ dist v - 1`, so we only know `dist` drops by `≥ 1`!
                    -- Wait: `par v ∈ bfsVerts A x (dist v - 1)` AND `v = A c (par v)` ⇒ `dist v ≤ dist (par v) + 1`!
                    -- Let's prove `∀ m, dist w ≤ m + dist (par^[m] w)` directly!
                    exfalso
                    have hstep_dist : ∀ m, dist w ≤ m + dist (par^[m] w) := by
                      intro m; induction m with
                      | zero => simp
                      | succ m ihm =>
                          rw [Function.iterate_succ_apply']
                          by_cases hmx : par^[m] w = x
                          · rw [hmx] at ihm; rw [hmx, hpar_x]; omega
                          · have hme : par^[m] w ∈ V.erase x :=
                              Finset.mem_erase.mpr ⟨hmx, hVprev_sub (hpar_iter_mem m w (hU_sub_Vprev hw)).1⟩
                            have hle1 : dist (par^[m] w) ≤ dist (par (par^[m] w)) + 1 := by
                              refine hdist_le (par^[m] w) (dist (par (par^[m] w)) + 1) ?_
                              have hspec := (hpar_spec _ hme).2
                              have hpm := hdist_mem _ (hVprev_sub (hpar_mem_Vprev _ hme))
                              cases hc : parC (par^[m] w)
                              · rw [hc] at hspec
                                simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
                                exact Or.inl (Or.inr ⟨par (par^[m] w), hpm, hspec⟩)
                              · rw [hc] at hspec
                                simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
                                exact Or.inr ⟨par (par^[m] w), hpm, hspec⟩
                            omega
                    have := hstep_dist (dist w - 1)
                    change dist w ≤ (dist w - 1) + dist z at this
                    omega
                  exact hdist_min w (hVprev_sub (hU_sub_Vprev hw)) (dist w - 1) (by omega) hmem_z
                have hze : z ∈ V.erase x := Finset.mem_erase.mpr ⟨hz_ne_x, hVprev_sub (hVanc_sub_Vprev hz_mem_Vanc)⟩
                have hAz := (hpar_spec z hze).2
                rw [hz_par, ← hu_eq_x] at hAz
                cases hc : parC z
                · rw [hc] at hAz; exact absurd (hAz ▸ hz_mem_Vanc) hnf
                · rw [hc] at hAz; exact absurd (hAz ▸ hz_mem_Vanc) hnt
            · let z := par^[k'] w
              have hz_mem_Vanc : z ∈ V_anc := by
                have hk' : k' < r + 1 := by have := Finset.mem_range.mp hk; omega
                exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr hk', rfl⟩⟩
              have hze : z ∈ V.erase x := Finset.mem_erase.mpr ⟨hkx, hVprev_sub (hVanc_sub_Vprev hz_mem_Vanc)⟩
              have hpar_z : par z = u := by simpa [z, Function.iterate_succ_apply'] using hku
              have hAz := (hpar_spec z hze).2
              rw [hpar_z] at hAz
              cases hc : parC z
              · rw [hc] at hAz; exact absurd (hAz ▸ hz_mem_Vanc) hnf
              · rw [hc] at hAz; exact absurd (hAz ▸ hz_mem_Vanc) hnt
      -- Every `u ∈ V0` has `u ∈ U_sur`, so some `(c, u) ∈ surEdges`, and `(c, u) ∉ surIn` since `A c u ∉ V_anc`.
      have hsub_img : V0 ⊆ (surEdges \ surIn).image Prod.snd := by
        intro u hu
        rcases Finset.mem_image.mp (hV0_sub_U hu) with ⟨p, hpSur, hpu⟩
        refine Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpSur, fun hpIn => ?_⟩, hpu⟩
        have hAp : A p.1 p.2 ∈ V_anc := (Finset.mem_filter.mp (Finset.mem_inter.mp hpIn).2).2
        have hnf := (Finset.mem_filter.mp hu).2.1
        have hnt := (Finset.mem_filter.mp hu).2.2
        rcases p with ⟨c, v⟩
        dsimp only at hpu hAp
        subst hpu
        cases c
        · exact hnf hAp
        · exact hnt hAp
      calc V0.card ≤ ((surEdges \ surIn).image Prod.snd).card := Finset.card_le_card hsub_img
        _ ≤ (surEdges \ surIn).card := Finset.card_image_le
    -- Double-count `inEdges.card` by `V0, V1, V2`:
    have hinEdges_sum : inEdges.card + V0.card = V_anc.card + V2.card := by
      have hcard_in : inEdges.card =
          ∑ u ∈ V_anc, ((if A false u ∈ V_anc then 1 else 0) + (if A true u ∈ V_anc then 1 else 0)) := by
        have hpart : inEdges = V_anc.biUnion (fun u =>
            (Finset.univ : Finset Bool).filter (fun c => A c u ∈ V_anc) |>.image (fun c => (c, u))) := by
          ext ⟨c, u⟩
          simp only [inEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hu, hAc⟩; exact ⟨u, hu, c, hAc, rfl, rfl⟩
          · rintro ⟨v, hv, c', hAc, rfl, rfl⟩; exact ⟨hv, hAc⟩
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          by_cases hf : A false u ∈ V_anc <;> by_cases ht : A true u ∈ V_anc
          · have hset : (Finset.univ : Finset Bool).filter (fun c => A c u ∈ V_anc) = Finset.univ := by
              ext c; cases c <;> simp [hf, ht]
            rw [hset]; simp [hf, ht]
          · have hset : (Finset.univ : Finset Bool).filter (fun c => A c u ∈ V_anc) = {false} := by
              ext c; cases c <;> simp [hf, ht]
            rw [hset]; simp [hf, ht]
          · have hset : (Finset.univ : Finset Bool).filter (fun c => A c u ∈ V_anc) = {true} := by
              ext c; cases c <;> simp [hf, ht]
            rw [hset]; simp [hf, ht]
          · have hset : (Finset.univ : Finset Bool).filter (fun c => A c u ∈ V_anc) = ∅ := by
              ext c; cases c <;> simp [hf, ht]
            rw [hset]; simp [hf, ht]
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨c1, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨c2, _, h⟩
          exact hne (Prod.mk.inj h).2.symm
      have hcard_V0 : V0.card =
          ∑ u ∈ V_anc, if A false u ∉ V_anc ∧ A true u ∉ V_anc then 1 else 0 := by
        simp only [V0, Finset.card_filter]
      have hcard_V2 : V2.card =
          ∑ u ∈ V_anc, if A false u ∈ V_anc ∧ A true u ∈ V_anc then 1 else 0 := by
        simp only [V2, Finset.card_filter]
      rw [hcard_in, hcard_V0, hcard_V2, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hf : A false u ∈ V_anc <;> by_cases ht : A true u ∈ V_anc <;> simp [hf, ht]
    have hV2_le_1 : V2.card ≤ 1 := by
      have hsur_split : (surEdges \ surIn).card + surIn.card = surEdges.card :=
        Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
      have hVanc_pos : 1 ≤ V_anc.card := Finset.card_pos.mpr ⟨x, hxVanc⟩
      omega
    have hnosink_Vanc : ∀ u ∈ V_anc, A false u ≠ u ∨ A true u ≠ u := by
      intro u hu
      by_contra hboth
      push Not at hboth
      have huSink : u ∈ sinkVerts A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hboth⟩
      have huV : u ∈ V := hVprev_sub (hVanc_sub_Vprev hu)
      exact hnosink ⟨u, Finset.mem_inter.mpr ⟨huSink, huV⟩⟩
    have hV2_le_1' : (V_anc.filter (fun u => A false u ∈ V_anc ∧ A true u ∈ V_anc)).card ≤ 1 := by
      have heq : V_anc.filter (fun u => A false u ∈ V_anc ∧ A true u ∈ V_anc) = V2 := by
        ext u; simp only [V2, Finset.mem_filter]
      rw [heq]; exact hV2_le_1
    have hrec := matPOn_recurrence_bound A V_anc hV2_le_1' hnosink_Vanc s1 (by omega) x hxVanc
    have hpow25 : (8969 / 10000 : ℝ) ^ (s1 - 1) ≤ 66 / 1000 := by
      rw [show s1 - 1 = 25 by omega]; norm_num
    linarith only [hsum_le_Vanc, hrec, hpow25]

private lemma tx_le_two_escape_off_B0 {n : ℕ} (A : BinaryDFA n) (x : Fin n)
    (hx : x ∉ excisionB0 A) :
    ∑ y ∈ (S_star n A)ᶜ, matPow (matP A) s1Param x y ≤ 66 / 1000 := by
  have hx' : ¬ (3 ≤ treeExcess A x (R0Param n) ∨
      (sinkVerts A ∩ bfsVerts A x (R0Param n)).Nonempty) := by
    intro h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
  push Not at hx'
  have htx : treeExcess A x (s1Param + s2Param n) ≤ 2 := by
    have : treeExcess A x (R0Param n) < 3 := hx'.1
    unfold R0Param at this
    omega
  have hnosink : ¬ (sinkVerts A ∩ bfsVerts A x (s1Param + s2Param n)).Nonempty := by
    simpa [R0Param] using hx'.2
  have hs2 : 1 ≤ s2Param n := by unfold s2Param; omega
  exact tx_le_two_escape_aux A x s1Param (s2Param n) rfl hs2 htx hnosink

/-! ### Part 4: Deterministic Dobrushin Contraction & `μ_{t₁}` Stationarity -/

private lemma matPow_add {n : ℕ} (M : Fin n → Fin n → ℝ) (a b : ℕ) (x y : Fin n) :
    matPow M (a + b) x y = matMul (matPow M a) (matPow M b) x y := by
  induction b generalizing x y with
  | zero => simp [matPow, matMul]
  | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      change matMul (matPow M (a + b)) M x y = matMul (matPow M a) (matMul (matPow M b) M) x y
      rw [show matPow M (a + b) = matMul (matPow M a) (matPow M b) from
        funext fun u => funext fun v => ih u v]
      exact matMul_assoc (matPow M a) (matPow M b) M x y

private lemma muDist_add {n : ℕ} (A : BinaryDFA n) (a b : ℕ) (y : Fin n) :
    muDist A (a + b) y = ∑ x : Fin n, muDist A a x * matPow (matP A) b x y := by
  simp only [muDist, matPow_add, matMul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

/-- 1-step Dobrushin contraction off `B₀`. -/
private lemma dobrushin_step_off_B0 {n : ℕ} [NeZero n] (A : BinaryDFA n) (r t : ℕ)
    (B0 : Finset (Fin n)) (π π' : Fin n → ℝ)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ'0 : ∀ x, 0 ≤ π' x)
    (hπ1 : ∑ x, π x = 1) (hπ'1 : ∑ x, π' x = 1)
    (hmix : ∀ x : Fin n, x ∉ B0 →
      tvDist (fun y => matPow (matP A) t x y) (muDist A r) ≤ 101 / 1000) :
    tvDist (fun y => ∑ x : Fin n, π x * matPow (matP A) t x y)
      (fun y => ∑ x : Fin n, π' x * matPow (matP A) t x y) ≤
      (202 / 1000 : ℝ) * tvDist π π' + (∑ x ∈ B0, π x) + (∑ x ∈ B0, π' x) := by
  have hdiff : ∀ y : Fin n,
      (∑ x : Fin n, π x * matPow (matP A) t x y) -
        (∑ x : Fin n, π' x * matPow (matP A) t x y) =
      ∑ x : Fin n, (π x - π' x) * (matPow (matP A) t x y - muDist A r y) := by
    intro y
    have h0 : ∑ x : Fin n, (π x - π' x) * muDist A r y = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hπ1, hπ'1, sub_self, zero_mul]
    calc (∑ x : Fin n, π x * matPow (matP A) t x y) -
            (∑ x : Fin n, π' x * matPow (matP A) t x y)
        = ∑ x : Fin n, (π x - π' x) * matPow (matP A) t x y := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun x _ => by ring)
      _ = (∑ x : Fin n, (π x - π' x) * matPow (matP A) t x y) -
            (∑ x : Fin n, (π x - π' x) * muDist A r y) := by rw [h0, sub_zero]
      _ = ∑ x : Fin n, (π x - π' x) * (matPow (matP A) t x y - muDist A r y) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun x _ => by ring)
  have hsum_abs :
      ∑ y : Fin n, |(∑ x : Fin n, π x * matPow (matP A) t x y) -
          (∑ x : Fin n, π' x * matPow (matP A) t x y)| ≤
        ∑ x : Fin n, |π x - π' x| * (2 * tvDist (fun y => matPow (matP A) t x y) (muDist A r)) := by
    calc ∑ y : Fin n, |(∑ x : Fin n, π x * matPow (matP A) t x y) -
            (∑ x : Fin n, π' x * matPow (matP A) t x y)|
        = ∑ y : Fin n, |∑ x : Fin n, (π x - π' x) * (matPow (matP A) t x y - muDist A r y)| :=
          Finset.sum_congr rfl (fun y _ => by rw [hdiff y])
      _ ≤ ∑ y : Fin n, ∑ x : Fin n, |(π x - π' x) * (matPow (matP A) t x y - muDist A r y)| :=
          Finset.sum_le_sum (fun y _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ x : Fin n, ∑ y : Fin n, |π x - π' x| * |matPow (matP A) t x y - muDist A r y| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => abs_mul _ _))
      _ = ∑ x : Fin n, |π x - π' x| * (2 * tvDist (fun y => matPow (matP A) t x y) (muDist A r)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.mul_sum]; unfold tvDist; ring
  have hsplit :
      ∑ x : Fin n, |π x - π' x| * tvDist (fun y => matPow (matP A) t x y) (muDist A r) ≤
        (202 / 1000 : ℝ) * tvDist π π' + (∑ x ∈ B0, π x) + (∑ x ∈ B0, π' x) := by
    rw [← Finset.sum_add_sum_compl B0]
    have h_in : ∑ x ∈ B0, |π x - π' x| * tvDist (fun y => matPow (matP A) t x y) (muDist A r) ≤
        (∑ x ∈ B0, π x) + (∑ x ∈ B0, π' x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have htv1 : tvDist (fun y => matPow (matP A) t x y) (muDist A r) ≤ 1 :=
        tvDist_le_one (matPow_nonneg (matP_nonneg A) t x) (muDist_nonneg A r)
          (rowSum_matPow_matP A t x) (sum_muDist A r)
      have habs : |π x - π' x| ≤ π x + π' x := by
        rw [abs_le]; constructor <;> linarith [hπ0 x, hπ'0 x]
      calc |π x - π' x| * tvDist (fun y => matPow (matP A) t x y) (muDist A r)
          ≤ |π x - π' x| * 1 := mul_le_mul_of_nonneg_left htv1 (abs_nonneg _)
        _ ≤ π x + π' x := by linarith
    have h_out : ∑ x ∈ B0ᶜ, |π x - π' x| * tvDist (fun y => matPow (matP A) t x y) (muDist A r) ≤
        (202 / 1000 : ℝ) * tvDist π π' := by
      calc ∑ x ∈ B0ᶜ, |π x - π' x| * tvDist (fun y => matPow (matP A) t x y) (muDist A r)
          ≤ ∑ x ∈ B0ᶜ, |π x - π' x| * (101 / 1000 : ℝ) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            exact mul_le_mul_of_nonneg_left (hmix x (Finset.mem_compl.mp hx)) (abs_nonneg _)
        _ ≤ ∑ x : Fin n, |π x - π' x| * (101 / 1000 : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun x => by positivity)
        _ = (202 / 1000 : ℝ) * tvDist π π' := by
            rw [← Finset.sum_mul]; unfold tvDist; ring
    linarith
  have h2 : ∑ x : Fin n, |π x - π' x| * (2 * tvDist (fun y => matPow (matP A) t x y) (muDist A r)) =
      2 * ∑ x : Fin n, |π x - π' x| * tvDist (fun y => matPow (matP A) t x y) (muDist A r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
  have hdef : tvDist (fun y => ∑ x : Fin n, π x * matPow (matP A) t x y)
      (fun y => ∑ x : Fin n, π' x * matPow (matP A) t x y) =
      (∑ y : Fin n, |(∑ x : Fin n, π x * matPow (matP A) t x y) -
        (∑ x : Fin n, π' x * matPow (matP A) t x y)|) / 2 := rfl
  linarith only [hdef, hsum_abs, h2, hsplit]

/-- Express `matPow (matP A) r x y` as a weighted sum over words of length `r`. -/
private noncomputable def wordWeight : List Bool → ℝ
  | [] => 1
  | c :: ws => (if c then alphaTilt else 1 - alphaTilt) * wordWeight ws

private lemma wordWeight_nonneg (w : List Bool) : 0 ≤ wordWeight w := by
  induction w with
  | nil => simp [wordWeight]
  | cons c ws ih =>
      simp only [wordWeight]
      have h1 := alphaTilt_pos.le
      have h2 := one_sub_alphaTilt_nonneg
      split_ifs <;> positivity

private lemma sum_wordWeight (r : ℕ) :
    ∑ w : Fin r → Bool, wordWeight (List.ofFn w) = 1 := by
  induction r with
  | zero => simp [wordWeight]
  | succ r ih =>
      let e : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
        { toFun := fun w => (w 0, fun i => w i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun w => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨c, w⟩ => by simp }
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ c : Bool, ∀ w : Fin r → Bool,
          wordWeight (List.ofFn (e.symm (c, w))) =
            (if c then alphaTilt else 1 - alphaTilt) * wordWeight (List.ofFn w) := by
        intro c w
        have hlist : List.ofFn (e.symm (c, w)) = c :: List.ofFn w := by
          simp [e, List.ofFn_succ]
        rw [hlist, wordWeight]
      simp_rw [hterm, ← Finset.mul_sum, ih, mul_one, Fintype.sum_bool]
      simp

private lemma matPow_matP_eq_sum_words {n : ℕ} (A : BinaryDFA n) :
    ∀ (r : ℕ) (x y : Fin n),
      matPow (matP A) r x y =
        ∑ w : Fin r → Bool, if applyWord A (List.ofFn w) x = y then wordWeight (List.ofFn w) else 0
  | 0, x, y => by simp [matPow, wordWeight]
  | r + 1, x, y => by
      rw [matPow_succ_left]
      change ∑ z : Fin n, matP A x z * matPow (matP A) r z y = _
      simp_rw [matPow_matP_eq_sum_words A r]
      let e : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
        { toFun := fun w => (w 0, fun i => w i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun w => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨c, w⟩ => by simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      have hcons : ∀ c : Bool, ∀ w : Fin r → Bool,
          List.ofFn (e.symm (c, w)) = c :: List.ofFn w := fun c w => by simp [e, List.ofFn_succ]
      simp_rw [hcons, applyWord_cons, wordWeight]
      have hmat : ∀ z : Fin n,
          matP A x z * (∑ w : Fin r → Bool,
            if applyWord A (List.ofFn w) z = y then wordWeight (List.ofFn w) else 0) =
          (if A false x = z then (1 - alphaTilt) * (∑ w : Fin r → Bool,
            if applyWord A (List.ofFn w) z = y then wordWeight (List.ofFn w) else 0) else 0) +
          (if A true x = z then alphaTilt * (∑ w : Fin r → Bool,
            if applyWord A (List.ofFn w) z = y then wordWeight (List.ofFn w) else 0) else 0) := by
        intro z; unfold matP; split_ifs <;> ring
      simp_rw [hmat, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Bool.false_eq_true]
      rw [add_comm]
      congr 1 <;> refine Finset.sum_congr rfl (fun w _ => by split_ifs <;> ring)

/-- On `G_pre(L_max, K_pre)`, `μ_r(z) ≤ K_pre / n` for all `r ≤ L_max`. -/
private lemma muDist_le_of_goodPreimage {n : ℕ} [NeZero n] {A : BinaryDFA n} {D K : ℕ}
    (hK : 1 ≤ K) (hpre : goodPreimageEvent n D K A) {r : ℕ} (hr : r ≤ D) (z : Fin n) :
    muDist A r z ≤ (K : ℝ) / (n : ℝ) := by
  unfold muDist
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  simp_rw [matPow_matP_eq_sum_words A r]
  rw [Finset.sum_comm]
  calc ∑ w : Fin r → Bool, ∑ x : Fin n,
          (if applyWord A (List.ofFn w) x = z then wordWeight (List.ofFn w) else 0)
      = ∑ w : Fin r → Bool, ((preimageSet A (List.ofFn w) z).card : ℝ) * wordWeight (List.ofFn w) := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [← Finset.sum_filter]
        simp [preimageSet, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w : Fin r → Bool, (K : ℝ) * wordWeight (List.ofFn w) := by
        refine Finset.sum_le_sum (fun w _ => ?_)
        refine mul_le_mul_of_nonneg_right ?_ (wordWeight_nonneg _)
        cases r with
        | zero =>
            have h1 : (preimageSet A (List.ofFn w) z).card ≤ 1 := by
              have hsub : preimageSet A (List.ofFn w) z ⊆ {z} := by
                intro x hx
                simp only [preimageSet, Finset.mem_filter, Finset.mem_univ, true_and,
                  List.ofFn_zero, applyWord_nil] at hx
                exact Finset.mem_singleton.mpr hx
              exact le_trans (Finset.card_le_card hsub) (by simp)
            exact_mod_cast le_trans h1 hK
        | succ r' =>
            exact_mod_cast hpre z (List.ofFn w) (by simp) (by simpa using hr)
    _ = (K : ℝ) := by rw [← Finset.mul_sum, sum_wordWeight r, mul_one]

/-- Iterated Dobrushin contraction giving `tvDist μ_{k·t_*} μ_{k·t_*+1} ≤ 0.202^k + 3 K_Z K_pre / n`. -/
private lemma dobrushin_iter_bound {n : ℕ} [NeZero n] {A : BinaryDFA n}
    (hK : 1 ≤ K_pre n)
    (hpre : goodPreimageEvent n (L_max n) (K_pre n) A)
    (hB0 : (excisionB0 A).card ≤ K_Z n)
    (hmix : ∀ x : Fin n, x ∉ excisionB0 A →
      tvDist (fun y => matPow (matP A) (tStar n) x y) (muDist A (h2Param n)) ≤ 101 / 1000)
    (ht1 : kMix n * tStar n + 1 ≤ L_max n) :
    tvDist (muDist A (t1Param n)) (muDist A (t1Param n + 1)) ≤
      (202 / 1000 : ℝ) ^ (kMix n) + 3 * (K_Z n : ℝ) * (K_pre n : ℝ) / (n : ℝ) := by
  set δ : ℝ := (K_Z n : ℝ) * (K_pre n : ℝ) / (n : ℝ)
  have hδ_nn : 0 ≤ δ := by positivity
  have hB0_mass : ∀ r ≤ L_max n, ∑ x ∈ excisionB0 A, muDist A r x ≤ δ := by
    intro r hr
    calc ∑ x ∈ excisionB0 A, muDist A r x
        ≤ ∑ _x ∈ excisionB0 A, (K_pre n : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum (fun x _ => muDist_le_of_goodPreimage hK hpre hr x)
      _ = ((excisionB0 A).card : ℝ) * ((K_pre n : ℝ) / (n : ℝ)) := by simp
      _ ≤ (K_Z n : ℝ) * ((K_pre n : ℝ) / (n : ℝ)) := by gcongr
      _ = δ := by ring
  have hiter : ∀ k ≤ kMix n,
      tvDist (muDist A (k * tStar n)) (muDist A (k * tStar n + 1)) ≤
        (202 / 1000 : ℝ) ^ k + 3 * δ := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [zero_mul, zero_add, pow_zero]
        have h1 := tvDist_le_one (muDist_nonneg A 0) (muDist_nonneg A 1)
          (sum_muDist A 0) (sum_muDist A 1)
        linarith
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := dobrushin_step_off_B0 A (h2Param n) (tStar n) (excisionB0 A)
          (muDist A (k * tStar n)) (muDist A (k * tStar n + 1))
          (muDist_nonneg A _) (muDist_nonneg A _) (sum_muDist A _) (sum_muDist A _) hmix
        have h1 : (fun y => ∑ x : Fin n, muDist A (k * tStar n) x * matPow (matP A) (tStar n) x y) =
            muDist A ((k + 1) * tStar n) := by
          ext y; rw [← muDist_add]; congr 1; ring
        have h2 : (fun y => ∑ x : Fin n, muDist A (k * tStar n + 1) x * matPow (matP A) (tStar n) x y) =
            muDist A ((k + 1) * tStar n + 1) := by
          ext y; rw [← muDist_add]; congr 1; ring
        rw [h1, h2] at hstep
        have hm1 : ∑ x ∈ excisionB0 A, muDist A (k * tStar n) x ≤ δ :=
          hB0_mass _ (by nlinarith)
        have hm2 : ∑ x ∈ excisionB0 A, muDist A (k * tStar n + 1) x ≤ δ :=
          hB0_mass _ (by nlinarith)
        rw [pow_succ']
        linarith
  have hfin := hiter (kMix n) le_rfl
  dsimp only [δ] at hfin
  have heq : 3 * ((K_Z n : ℝ) * (K_pre n : ℝ) / (n : ℝ)) =
      3 * (K_Z n : ℝ) * (K_pre n : ℝ) / (n : ℝ) := by ring
  simpa only [t1Param, heq] using hfin

/-! ### Part 5: Simultaneous `B₀`-Killed Pad Escape -/

private lemma matQUKilled_nonneg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) (x y : Fin n) : 0 ≤ matQUKilled A χ U Z x y := by
  unfold matQUKilled; split_ifs
  · exact matQU_nonneg A χ U x y
  · exact le_rfl

private lemma matQUKilled_le_matP {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) (x y : Fin n) : matQUKilled A χ U Z x y ≤ matP A x y := by
  unfold matQUKilled; split_ifs
  · exact matQU_le_matP A χ U x y
  · exact matP_nonneg A x y

private lemma rowSum_matQUKilled_le_one {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) (x : Fin n) : rowSum (matQUKilled A χ U Z) x ≤ 1 := by
  calc rowSum (matQUKilled A χ U Z) x
      ≤ rowSum (matP A) x := rowSum_mono (matQUKilled_le_matP A χ U Z) x
    _ = 1 := rowSum_matP A x

private lemma rowSum_matQUKilled_le_red {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) {x : Fin n} (hred : χ x = false) (hxU : x ∉ U) :
    rowSum (matQUKilled A χ U Z) x ≤ 1 - alphaTilt := by
  calc rowSum (matQUKilled A χ U Z) x
      ≤ rowSum (matQU A χ U) x := by
        refine rowSum_mono (fun u v => ?_) x
        unfold matQUKilled; split_ifs
        · exact le_rfl
        · exact matQU_nonneg A χ U u v
    _ = 1 - alphaTilt := by
        simp only [rowSum, matQU, hred, hxU, Bool.false_eq_true, or_self, false_and, ↓reduceIte,
          add_zero, Finset.sum_ite_eq, Finset.mem_univ]

private lemma matPow_matQUKilled_zero_right {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (U Z : Finset (Fin n)) {r : ℕ} (hr : 1 ≤ r) (x y : Fin n) (hy : y ∈ Z) :
    matPow (matQUKilled A χ U Z) r x y = 0 := by
  rcases r with _ | r'
  · omega
  change ∑ z : Fin n, matPow (matQUKilled A χ U Z) r' x z * matQUKilled A χ U Z z y = 0
  refine Finset.sum_eq_zero (fun z _ => ?_)
  simp [matQUKilled, hy]

/-- Deterministic pad escape from `B₀`-excision, `G_L2`, `G_red`, and leaf-truncated mixing. -/
private lemma pad_escape_of_leaf_mixing {n : ℕ} [NeZero n] {A : BinaryDFA n} {χ : Fin n → Bool}
    (hL2 : eventGL2 n A) (hred : eventGred n A χ) (hh2_le : h2Param n ≤ t1Param n)
    (hleaf_mix : ∀ y ∈ S_star n A,
      ∃ P0 : Fin n → ℝ,
        (∀ z, 0 ≤ P0 z ∧ P0 z ≤ matPow (matP A) (t0Param n) y z) ∧
        (1 - ∑ z : Fin n, P0 z ≤ 45 / 10000) ∧
        (∀ z, P0 z ≤ (1015 / 1000 : ℝ) * muDist A (h2Param n) z + (15 / 1000 : ℝ) / (n : ℝ)))
    (U : Finset (Fin n)) (hU_red : ∀ u ∈ U, χ u = false)
    (hU_card : (U.card : ℝ) ≤ (1 / 100000 : ℝ) * (n : ℝ)) :
    ∀ x : Fin n, x ∉ excisionB0 A →
      rowSum (matPow (matQUKilled A χ U (excisionB0 A)) (tEarly n)) x ≤ 58 / 10000 := by
  set M := matQUKilled A χ U (excisionB0 A)
  have hM_nn : ∀ u v, 0 ≤ M u v := matQUKilled_nonneg A χ U (excisionB0 A)
  -- Step 1: `μ_{h2}(B ∪ U) ≤ 7578 / 10000`.
  let BU : Finset (Fin n) := Finset.univ.filter (fun z => χ z = true ∨ z ∈ U)
  have hmu_BU : ∑ z ∈ BU, muDist A (h2Param n) z ≤ 7578 / 10000 := by
    have hdisj : Disjoint (Finset.univ.filter (fun z => χ z = true)) U := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 : χ z = true := (Finset.mem_filter.mp hz1).2
      have h2 : χ z = false := hU_red z hz2
      exact Bool.false_ne_true (h2.symm.trans h1)
    have hBU_eq : BU = Finset.univ.filter (fun z => χ z = true) ∪ U := by
      ext z; simp [BU]
    rw [hBU_eq, Finset.sum_union hdisj]
    have hB_le : ∑ z ∈ Finset.univ.filter (fun z => χ z = true), muDist A (h2Param n) z ≤
        753 / 1000 := by
      have hcomp : (Finset.univ.filter (fun z => χ z = true)) ∪
          (Finset.univ.filter (fun z => χ z = false)) = Finset.univ := by
        ext z; cases χ z <;> simp
      have hdBR : Disjoint (Finset.univ.filter (fun z => χ z = true))
          (Finset.univ.filter (fun z => χ z = false)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Bool.false_ne_true (h2.symm.trans h1)
      have htot : (∑ z ∈ Finset.univ.filter (fun z => χ z = true), muDist A (h2Param n) z) +
          (∑ z ∈ Finset.univ.filter (fun z => χ z = false), muDist A (h2Param n) z) = 1 := by
        rw [← Finset.sum_union hdBR, hcomp]; exact sum_muDist A (h2Param n)
      have hR := hred (h2Param n) (Or.inl rfl)
      linarith
    have hU_le : ∑ z ∈ U, muDist A (h2Param n) z ≤ 48 / 10000 := by
      have hcs : (∑ z ∈ U, muDist A (h2Param n) z) ^ 2 ≤
          (U.card : ℝ) * ∑ z ∈ U, muDist A (h2Param n) z ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun z => muDist A (h2Param n) z)
        simpa using this
      have hsum_sq : ∑ z ∈ U, muDist A (h2Param n) z ^ 2 ≤ l2NormSq (muDist A (h2Param n)) :=
        Finset.sum_le_univ_sum_of_nonneg (fun z => sq_nonneg _)
      have hl2 := hL2 (h2Param n) hh2_le
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
      have hsq_le : (∑ z ∈ U, muDist A (h2Param n) z) ^ 2 ≤ (48 / 10000 : ℝ) ^ 2 := by
        calc (∑ z ∈ U, muDist A (h2Param n) z) ^ 2
            ≤ (U.card : ℝ) * l2NormSq (muDist A (h2Param n)) :=
              le_trans hcs (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
          _ ≤ ((1 / 100000 : ℝ) * (n : ℝ)) * l2NormSq (muDist A (h2Param n)) :=
              mul_le_mul_of_nonneg_right hU_card (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          _ = (1 / 100000 : ℝ) * ((n : ℝ) * l2NormSq (muDist A (h2Param n))) := by ring
          _ ≤ (1 / 100000 : ℝ) * (222 / 100 : ℝ) := by gcongr
          _ ≤ (48 / 10000 : ℝ) ^ 2 := by norm_num
      nlinarith [Finset.sum_nonneg (s := U) (fun z _ => muDist_nonneg A (h2Param n) z)]
    linarith
  -- Step 2: For `y ∈ S_star n A`, `rowSum (matPow M (t0Param n + 1)) y ≤ 92395 / 100000`.
  have hleaf_step : ∀ y ∈ S_star n A, rowSum (matPow M (t0Param n + 1)) y ≤ 92395 / 100000 := by
    intro y hy
    rcases hleaf_mix y hy with ⟨P0, hP0_le, hq, hP0_ub⟩
    have hP_BU : ∑ z ∈ BU, matPow (matP A) (t0Param n) y z ≤ 78867 / 100000 := by
      have hdiff_BU : ∑ z ∈ BU, (matPow (matP A) (t0Param n) y z - P0 z) ≤ 45 / 10000 := by
        calc ∑ z ∈ BU, (matPow (matP A) (t0Param n) y z - P0 z)
            ≤ ∑ z : Fin n, (matPow (matP A) (t0Param n) y z - P0 z) :=
              Finset.sum_le_univ_sum_of_nonneg (fun z => by linarith [(hP0_le z).2])
          _ = 1 - ∑ z : Fin n, P0 z := by
              rw [Finset.sum_sub_distrib, show ∑ z, matPow (matP A) (t0Param n) y z =
                rowSum (matPow (matP A) (t0Param n)) y from rfl, rowSum_matPow_matP]
          _ ≤ 45 / 10000 := hq
      have hP0_BU : ∑ z ∈ BU, P0 z ≤ (1015 / 1000 : ℝ) * (7578 / 10000 : ℝ) + 15 / 1000 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
        have hBU_card : (BU.card : ℝ) ≤ (n : ℝ) := by
          have h1 : BU.card ≤ n := by simpa using Finset.card_le_univ BU
          exact_mod_cast h1
        calc ∑ z ∈ BU, P0 z
            ≤ ∑ z ∈ BU, ((1015 / 1000 : ℝ) * muDist A (h2Param n) z + (15 / 1000 : ℝ) / (n : ℝ)) :=
              Finset.sum_le_sum (fun z _ => hP0_ub z)
          _ = (1015 / 1000 : ℝ) * (∑ z ∈ BU, muDist A (h2Param n) z) +
                (BU.card : ℝ) * ((15 / 1000 : ℝ) / (n : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1015 / 1000 : ℝ) * (7578 / 10000 : ℝ) + (n : ℝ) * ((15 / 1000 : ℝ) / (n : ℝ)) := by
              gcongr
          _ = (1015 / 1000 : ℝ) * (7578 / 10000 : ℝ) + 15 / 1000 := by field_simp
      have hsplit : ∑ z ∈ BU, matPow (matP A) (t0Param n) y z =
          (∑ z ∈ BU, (matPow (matP A) (t0Param n) y z - P0 z)) + ∑ z ∈ BU, P0 z := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun z _ => by ring)
      linarith
    have hP_RU : (21133 / 100000 : ℝ) ≤ ∑ z ∈ BUᶜ, matPow (matP A) (t0Param n) y z := by
      have htot := Finset.sum_add_sum_compl BU (fun z => matPow (matP A) (t0Param n) y z)
      have h1 : ∑ z : Fin n, matPow (matP A) (t0Param n) y z = 1 := rowSum_matPow_matP A (t0Param n) y
      linarith
    change rowSum (matMul (matPow M (t0Param n)) M) y ≤ 92395 / 100000
    rw [rowSum_matMul]
    have hterm : ∀ z : Fin n,
        matPow M (t0Param n) y z * rowSum M z ≤
          matPow (matP A) (t0Param n) y z * (if z ∈ BU then 1 else 1 - alphaTilt) := by
      intro z
      have hMle := matPow_mono hM_nn (matP_nonneg A) (matQUKilled_le_matP A χ U (excisionB0 A))
        (t0Param n) y z
      have hrow : rowSum M z ≤ if z ∈ BU then 1 else 1 - alphaTilt := by
        split_ifs with hz
        · exact rowSum_matQUKilled_le_one A χ U (excisionB0 A) z
        · simp only [BU, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hz
          have hred_z : χ z = false := by cases h : χ z <;> simp_all
          exact rowSum_matQUKilled_le_red A χ U (excisionB0 A) hred_z hz.2
      calc matPow M (t0Param n) y z * rowSum M z
          ≤ matPow M (t0Param n) y z * (if z ∈ BU then 1 else 1 - alphaTilt) :=
            mul_le_mul_of_nonneg_left hrow (matPow_nonneg hM_nn _ _ _)
        _ ≤ matPow (matP A) (t0Param n) y z * (if z ∈ BU then 1 else 1 - alphaTilt) :=
            mul_le_mul_of_nonneg_right hMle (by split_ifs <;> norm_num [alphaTilt])
    calc ∑ z : Fin n, matPow M (t0Param n) y z * rowSum M z
        ≤ ∑ z : Fin n, matPow (matP A) (t0Param n) y z * (if z ∈ BU then 1 else 1 - alphaTilt) :=
          Finset.sum_le_sum (fun z _ => hterm z)
      _ = (∑ z ∈ BU, matPow (matP A) (t0Param n) y z * 1) +
            (∑ z ∈ BUᶜ, matPow (matP A) (t0Param n) y z * (1 - alphaTilt)) := by
          rw [← Finset.sum_add_sum_compl BU]
          congr 1
          · refine Finset.sum_congr rfl (fun z hz => by simp [hz])
          · refine Finset.sum_congr rfl (fun z hz => by simp [Finset.mem_compl.mp hz])
      _ = 1 - alphaTilt * (∑ z ∈ BUᶜ, matPow (matP A) (t0Param n) y z) := by
          have htot := Finset.sum_add_sum_compl BU (fun z => matPow (matP A) (t0Param n) y z)
          have h1 : ∑ z : Fin n, matPow (matP A) (t0Param n) y z = 1 :=
            rowSum_matPow_matP A (t0Param n) y
          simp_rw [mul_one, ← Finset.sum_mul]
          linarith
      _ ≤ 1 - (9 / 25 : ℝ) * (21133 / 100000 : ℝ) := by
          have ha : alphaTilt = 9 / 25 := rfl
          rw [ha]; linarith
      _ ≤ 92395 / 100000 := by norm_num
  -- Step 3: For `x ∉ B₀`, `rowSum (matPow M (tStar n + 1)) x ≤ 929 / 1000`.
  have hone_block : ∀ x : Fin n, x ∉ excisionB0 A →
      rowSum (matPow M (tStar n + 1)) x ≤ 929 / 1000 := by
    intro x hx
    have hts : tStar n + 1 = s1Param + (t0Param n + 1) := by
      unfold tStar t0Param R0Param; omega
    rw [hts, show matPow M (s1Param + (t0Param n + 1)) =
        matMul (matPow M s1Param) (matPow M (t0Param n + 1)) from
      funext fun u => funext fun v => matPow_add M s1Param (t0Param n + 1) u v, rowSum_matMul]
    have hterm : ∀ y : Fin n,
        matPow M s1Param x y * rowSum (matPow M (t0Param n + 1)) y ≤
          matPow (matP A) s1Param x y * (if y ∈ S_star n A then (92395 / 100000 : ℝ) else 1) := by
      intro y
      have hMle := matPow_mono hM_nn (matP_nonneg A) (matQUKilled_le_matP A χ U (excisionB0 A))
        s1Param x y
      have hrow : rowSum (matPow M (t0Param n + 1)) y ≤
          if y ∈ S_star n A then (92395 / 100000 : ℝ) else 1 := by
        split_ifs with hy
        · exact hleaf_step y hy
        · calc rowSum (matPow M (t0Param n + 1)) y
              ≤ rowSum (matPow (matP A) (t0Param n + 1)) y :=
                rowSum_mono (matPow_mono hM_nn (matP_nonneg A)
                  (matQUKilled_le_matP A χ U (excisionB0 A)) _) y
            _ = 1 := rowSum_matPow_matP A _ y
      calc matPow M s1Param x y * rowSum (matPow M (t0Param n + 1)) y
          ≤ matPow M s1Param x y * (if y ∈ S_star n A then (92395 / 100000 : ℝ) else 1) :=
            mul_le_mul_of_nonneg_left hrow (matPow_nonneg hM_nn _ _ _)
        _ ≤ matPow (matP A) s1Param x y * (if y ∈ S_star n A then (92395 / 100000 : ℝ) else 1) :=
            mul_le_mul_of_nonneg_right hMle (by split_ifs <;> norm_num)
    calc ∑ y : Fin n, matPow M s1Param x y * rowSum (matPow M (t0Param n + 1)) y
        ≤ ∑ y : Fin n, matPow (matP A) s1Param x y *
            (if y ∈ S_star n A then (92395 / 100000 : ℝ) else 1) :=
          Finset.sum_le_sum (fun y _ => hterm y)
      _ = (92395 / 100000 : ℝ) +
            (1 - 92395 / 100000 : ℝ) * ∑ y ∈ (S_star n A)ᶜ, matPow (matP A) s1Param x y := by
          rw [← Finset.sum_add_sum_compl (S_star n A)]
          have h1 : ∑ y ∈ S_star n A, matPow (matP A) s1Param x y *
                (if y ∈ S_star n A then (92395 / 100000 : ℝ) else 1) =
              (92395 / 100000 : ℝ) * ∑ y ∈ S_star n A, matPow (matP A) s1Param x y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y hy => by simp [hy]; ring)
          have h2 : ∑ y ∈ (S_star n A)ᶜ, matPow (matP A) s1Param x y *
                (if y ∈ S_star n A then (92395 / 100000 : ℝ) else 1) =
              ∑ y ∈ (S_star n A)ᶜ, matPow (matP A) s1Param x y :=
            Finset.sum_congr rfl (fun y hy => by simp [Finset.mem_compl.mp hy])
          have htot := Finset.sum_add_sum_compl (S_star n A) (fun y => matPow (matP A) s1Param x y)
          have hsum1 : ∑ y : Fin n, matPow (matP A) s1Param x y = 1 :=
            rowSum_matPow_matP A s1Param x
          rw [h1, h2]; linarith
      _ ≤ (92395 / 100000 : ℝ) + (1 - 92395 / 100000 : ℝ) * (66 / 1000 : ℝ) := by
          have hesc := tx_le_two_escape_off_B0 A x hx
          linarith
      _ ≤ 929 / 1000 := by norm_num
  -- Step 4: Iterate 70 blocks: `rowSum (matPow M (k * (tStar n + 1))) x ≤ (929 / 1000)^k`.
  have hblocks : ∀ k : ℕ, ∀ x : Fin n, x ∉ excisionB0 A →
      rowSum (matPow M (k * (tStar n + 1))) x ≤ (929 / 1000 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => intro x _; simp [rowSum, matPow]
    | succ k ih =>
        intro x hx
        rw [show (k + 1) * (tStar n + 1) = (tStar n + 1) + k * (tStar n + 1) by ring,
          show matPow M ((tStar n + 1) + k * (tStar n + 1)) =
            matMul (matPow M (tStar n + 1)) (matPow M (k * (tStar n + 1))) from
            funext fun u => funext fun v => matPow_add M _ _ u v,
          rowSum_matMul, pow_succ']
        calc ∑ z : Fin n, matPow M (tStar n + 1) x z * rowSum (matPow M (k * (tStar n + 1))) z
            ≤ ∑ z : Fin n, matPow M (tStar n + 1) x z * (929 / 1000 : ℝ) ^ k := by
              refine Finset.sum_le_sum (fun z _ => ?_)
              by_cases hz : z ∈ excisionB0 A
              · rw [matPow_matQUKilled_zero_right A χ U (excisionB0 A) (by omega) x z hz]
                simp
              · exact mul_le_mul_of_nonneg_left (ih z hz) (matPow_nonneg hM_nn _ _ _)
          _ = rowSum (matPow M (tStar n + 1)) x * (929 / 1000 : ℝ) ^ k := by
              rw [← Finset.sum_mul]; rfl
          _ ≤ (929 / 1000 : ℝ) * (929 / 1000 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (hone_block x hx) (by positivity)
  intro x hx
  have h70 := hblocks 70 x hx
  have hnum : (929 / 1000 : ℝ) ^ 70 ≤ 58 / 10000 := by norm_num
  exact le_trans h70 hnum

/-! ### Part 3: Leaf Decoupling, Bernstein/Hoeffding Concentration & Mixing -/

private lemma bfsVerts_succ_eq_union {n : ℕ} (A : BinaryDFA n) (x : Fin n) :
    ∀ d : ℕ, bfsVerts A x (d + 1) =
      {x} ∪ (bfsVerts A x d).image (A false) ∪ (bfsVerts A x d).image (A true)
  | 0 => by simp [bfsVerts]
  | d + 1 => by
      have ih := bfsVerts_succ_eq_union A x d
      ext z
      change z ∈ bfsVerts A x (d + 1) ∪ (bfsVerts A x (d + 1)).image (A false) ∪
          (bfsVerts A x (d + 1)).image (A true) ↔ _
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ((h | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
        · rw [ih] at h
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at h
          rcases h with (hxz | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
          · exact Or.inl (Or.inl hxz)
          · exact Or.inl (Or.inr ⟨u, bfsVerts_mono_step A x d hu, rfl⟩)
          · exact Or.inr ⟨u, bfsVerts_mono_step A x d hu, rfl⟩
        · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
        · exact Or.inr ⟨u, hu, rfl⟩
      · rintro ((hxz | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
        · exact Or.inl (Or.inl (hxz ▸ self_mem_bfsVerts A x (d + 1)))
        · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
        · exact Or.inr ⟨u, hu, rfl⟩

/-- Depth-`s2` leaf set `L_{s2}(x) = V_{s2}(x) \ V_{s2 - 1}(x)`. -/
private def leafSet {n : ℕ} (A : BinaryDFA n) (x : Fin n) (s2 : ℕ) : Finset (Fin n) :=
  bfsVerts A x s2 \ bfsVerts A x (s2 - 1)

/-- Structural properties when `tx(G_x^lab(s2)) = 0` (`1 ≤ s2`): exact binary tree up to depth `s2`. -/
private lemma treeExcess_zero_props {n : ℕ} (A : BinaryDFA n) (x : Fin n) (s2 : ℕ)
    (hs2 : 1 ≤ s2) (htx : treeExcess A x s2 = 0) :
    (leafSet A x s2).card = 2 ^ s2 ∧
    (∀ u : Fin n, u ∉ leafSet A x s2 → matPow (matP A) s2 x u = 0) ∧
    (∀ u ∈ leafSet A x s2, matPow (matP A) s2 x u ≤ (16 / 25 : ℝ) ^ s2) ∧
    (∑ u ∈ leafSet A x s2, matPow (matP A) s2 x u = 1) ∧
    (∑ u ∈ leafSet A x s2, matPow (matP A) s2 x u ^ 2 = gammaAlpha ^ s2) := by
  classical
  -- Step 1: `|(V_{s2-1})| * 2 + 1 = |V_{s2}|`, forcing `{x}`, `img_false`, `img_true` pairwise disjoint
  -- and both `A false`, `A true` injective on `V_{s2-1}`.
  set Vm := bfsVerts A x (s2 - 1)
  set Vs := bfsVerts A x s2
  have hVs_eq : Vs = {x} ∪ Vm.image (A false) ∪ Vm.image (A true) := by
    have := bfsVerts_succ_eq_union A x (s2 - 1)
    simpa [Vs, Vm, show s2 - 1 + 1 = s2 by omega] using this
  have hVs_le : Vs.card ≤ 1 + Vm.card + Vm.card := by
    rw [hVs_eq]
    calc ({x} ∪ Vm.image (A false) ∪ Vm.image (A true)).card
        ≤ ({x} ∪ Vm.image (A false)).card + (Vm.image (A true)).card := Finset.card_union_le _ _
      _ ≤ (({x} : Finset (Fin n)).card + (Vm.image (A false)).card) + (Vm.image (A true)).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (1 + Vm.card) + Vm.card := by
          simp only [Finset.card_singleton]
          exact Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le 1) Finset.card_image_le
  have hVs_ge : 2 * Vm.card + 1 ≤ Vs.card := by
    have htx' : 2 * Vm.card + 1 - Vs.card = 0 := by
      unfold treeExcess at htx
      rw [show s2 = (s2 - 1) + 1 by omega] at htx
      simpa [bfsEdgeCount, Vm, Vs, show s2 - 1 + 1 = s2 by omega] using htx
    omega
  have hVs_card : Vs.card = 1 + Vm.card + Vm.card := by omega
  -- From equality in `card_union_le` and `card_image_le`:
  have hcard_f : (Vm.image (A false)).card = Vm.card := by
    have h1 := Finset.card_image_le (s := Vm) (f := A false)
    have h2 := Finset.card_image_le (s := Vm) (f := A true)
    have h3 : Vs.card ≤ 1 + (Vm.image (A false)).card + (Vm.image (A true)).card := by
      rw [hVs_eq]
      calc _ ≤ ({x} ∪ Vm.image (A false)).card + (Vm.image (A true)).card := Finset.card_union_le _ _
        _ ≤ (1 + (Vm.image (A false)).card) + (Vm.image (A true)).card := by
            have := Finset.card_union_le ({x} : Finset (Fin n)) (Vm.image (A false))
            simp only [Finset.card_singleton] at this; omega
    omega
  have hcard_t : (Vm.image (A true)).card = Vm.card := by
    have h1 := Finset.card_image_le (s := Vm) (f := A false)
    have h2 := Finset.card_image_le (s := Vm) (f := A true)
    have h3 : Vs.card ≤ 1 + (Vm.image (A false)).card + (Vm.image (A true)).card := by
      rw [hVs_eq]
      calc _ ≤ ({x} ∪ Vm.image (A false)).card + (Vm.image (A true)).card := Finset.card_union_le _ _
        _ ≤ (1 + (Vm.image (A false)).card) + (Vm.image (A true)).card := by
            have := Finset.card_union_le ({x} : Finset (Fin n)) (Vm.image (A false))
            simp only [Finset.card_singleton] at this; omega
    omega
  have hinj_f : Set.InjOn (A false) (Vm : Set (Fin n)) :=
    Finset.injOn_of_card_image_eq hcard_f
  have hinj_t : Set.InjOn (A true) (Vm : Set (Fin n)) :=
    Finset.injOn_of_card_image_eq hcard_t
  have hdisj_ft : Disjoint (Vm.image (A false)) (Vm.image (A true)) := by
    by_contra hnd
    have hinter : 1 ≤ (Vm.image (A false) ∩ Vm.image (A true)).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
    have hu : (Vm.image (A false) ∪ Vm.image (A true)).card +
        (Vm.image (A false) ∩ Vm.image (A true)).card =
        (Vm.image (A false)).card + (Vm.image (A true)).card :=
      Finset.card_union_add_card_inter _ _
    have hVs_ub : Vs.card ≤ 1 + (Vm.image (A false) ∪ Vm.image (A true)).card := by
      rw [hVs_eq, Finset.union_assoc]
      have := Finset.card_union_le ({x} : Finset (Fin n)) (Vm.image (A false) ∪ Vm.image (A true))
      simpa using this
    omega
  have hx_not_f : x ∉ Vm.image (A false) := by
    intro hx
    have hsub : {x} ∪ Vm.image (A false) = Vm.image (A false) := by
      ext z; simp only [Finset.mem_union, Finset.mem_singleton]; constructor
      · rintro (rfl | h); exact hx; exact h
      · intro h; exact Or.inr h
    have hVs_ub : Vs.card ≤ (Vm.image (A false)).card + (Vm.image (A true)).card := by
      rw [hVs_eq, hsub]; exact Finset.card_union_le _ _
    omega
  have hx_not_t : x ∉ Vm.image (A true) := by
    intro hx
    have hsub : {x} ∪ Vm.image (A false) ∪ Vm.image (A true) =
        Vm.image (A false) ∪ Vm.image (A true) := by
      ext z; simp only [Finset.mem_union, Finset.mem_singleton]; constructor
      · rintro ((rfl | h) | h); exact Or.inr hx; exact Or.inl h; exact Or.inr h
      · rintro (h | h); exact Or.inl (Or.inr h); exact Or.inr h
    have hVs_ub : Vs.card ≤ (Vm.image (A false)).card + (Vm.image (A true)).card := by
      rw [hVs_eq, hsub]; exact Finset.card_union_le _ _
    omega
  -- Now prove by induction on `d ≤ s2` that `L_d` (where `L_0 = {x}`, `L_{d+1} = V_{d+1} \ V_d`)
  -- satisfies all 5 properties!
  let L (d : ℕ) : Finset (Fin n) := if d = 0 then {x} else bfsVerts A x d \ bfsVerts A x (d - 1)
  have hL_ind : ∀ d ≤ s2,
      (bfsVerts A x d).card = 2 ^ (d + 1) - 1 ∧
      (L d).card = 2 ^ d ∧
      (∀ u : Fin n, u ∉ L d → matPow (matP A) d x u = 0) ∧
      (∀ u ∈ L d, matPow (matP A) d x u ≤ (16 / 25 : ℝ) ^ d) ∧
      (∑ u ∈ L d, matPow (matP A) d x u = 1) ∧
      (∑ u ∈ L d, matPow (matP A) d x u ^ 2 = gammaAlpha ^ d) := by
    intro d
    induction d with
    | zero =>
        intro _
        refine ⟨by simp [bfsVerts], by simp [L], fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
        · have hne : x ≠ u := fun h => hu (by simp [L, h])
          simp [matPow, hne]
        · simp [L] at hu; subst hu; simp [matPow]
        · simp [L, matPow]
        · simp [L, matPow]
    | succ d ih =>
        intro hd
        rcases ih (by omega) with ⟨hVcard, hLcard, hsupp, hmax, hsum1, hsum2⟩
        have hVd_sub : bfsVerts A x d ⊆ Vm := bfsVerts_mono A x (by omega)
        have hLd_sub_Vd : L d ⊆ bfsVerts A x d := by
          cases d with
          | zero => simp [L, bfsVerts]
          | succ d' => exact Finset.sdiff_subset
        have hLd_sub_Vm : L d ⊆ Vm := Finset.Subset.trans hLd_sub_Vd hVd_sub
        -- `L (d + 1) = (L d).image (A false) ∪ (L d).image (A true)` (disjoint union of two images of size `2^d`).
        have hLsucc_eq : L (d + 1) = (L d).image (A false) ∪ (L d).image (A true) := by
          ext z
          simp only [L, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
          rw [bfsVerts_succ_eq_union A x d]
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
          constructor
          · rintro ⟨(hxz | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩, hnot⟩
            · exact absurd (hxz ▸ self_mem_bfsVerts A x d) hnot
            · refine Or.inl ⟨u, ?_, rfl⟩
              cases d with
              | zero => simp [L] at *; simpa [bfsVerts] using hu
              | succ d' =>
                  simp only [L, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    Nat.add_sub_cancel, Finset.mem_sdiff]
                  refine ⟨hu, fun hu' => hnot ?_⟩
                  simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
                  exact Or.inl (Or.inr ⟨u, hu', rfl⟩)
            · refine Or.inr ⟨u, ?_, rfl⟩
              cases d with
              | zero => simp [L] at *; simpa [bfsVerts] using hu
              | succ d' =>
                  simp only [L, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    Nat.add_sub_cancel, Finset.mem_sdiff]
                  refine ⟨hu, fun hu' => hnot ?_⟩
                  simp only [bfsVerts, Finset.mem_union, Finset.mem_image]
                  exact Or.inr ⟨u, hu', rfl⟩
          · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
            · refine ⟨Or.inl (Or.inr ⟨u, hLd_sub_Vd hu, rfl⟩), fun hin => ?_⟩
              cases d with
              | zero =>
                  simp only [bfsVerts, Finset.mem_singleton] at hin
                  exact hx_not_f (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, hin⟩)
              | succ d' =>
                  rw [bfsVerts_succ_eq_union A x d'] at hin
                  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hin
                  rcases hin with (heq | ⟨v, hv, heq⟩) | ⟨v, hv, heq⟩
                  · exact hx_not_f (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, heq⟩)
                  · have huv : u = v := hinj_f (hLd_sub_Vm hu) (bfsVerts_mono A x (by omega) hv) heq.symm
                    simp only [L, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                      Nat.add_sub_cancel, Finset.mem_sdiff] at hu
                    exact hu.2 (huv ▸ hv)
                  · exact Finset.disjoint_left.mp hdisj_ft
                      (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, rfl⟩)
                      (Finset.mem_image.mpr ⟨v, bfsVerts_mono A x (by omega) hv, heq⟩)
            · refine ⟨Or.inr ⟨u, hLd_sub_Vd hu, rfl⟩, fun hin => ?_⟩
              cases d with
              | zero =>
                  simp only [bfsVerts, Finset.mem_singleton] at hin
                  exact hx_not_t (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, hin⟩)
              | succ d' =>
                  rw [bfsVerts_succ_eq_union A x d'] at hin
                  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hin
                  rcases hin with (heq | ⟨v, hv, heq⟩) | ⟨v, hv, heq⟩
                  · exact hx_not_t (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, heq⟩)
                  · exact Finset.disjoint_left.mp hdisj_ft
                      (Finset.mem_image.mpr ⟨v, bfsVerts_mono A x (by omega) hv, heq⟩)
                      (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, rfl⟩)
                  · have huv : u = v := hinj_t (hLd_sub_Vm hu) (bfsVerts_mono A x (by omega) hv) heq.symm
                    simp only [L, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                      Nat.add_sub_cancel, Finset.mem_sdiff] at hu
                    exact hu.2 (huv ▸ hv)
        have hdisj_Ld : Disjoint ((L d).image (A false)) ((L d).image (A true)) :=
          hdisj_ft.mono (Finset.image_subset_image hLd_sub_Vm) (Finset.image_subset_image hLd_sub_Vm)
        have hLsucc_card : (L (d + 1)).card = 2 ^ (d + 1) := by
          rw [hLsucc_eq, Finset.card_union_of_disjoint hdisj_Ld,
            Finset.card_image_of_injOn (hinj_f.mono (by exact_mod_cast hLd_sub_Vm)),
            Finset.card_image_of_injOn (hinj_t.mono (by exact_mod_cast hLd_sub_Vm)),
            hLcard]
          ring
        have hVsucc_card : (bfsVerts A x (d + 1)).card = 2 ^ (d + 2) - 1 := by
          have hsd : (bfsVerts A x (d + 1) \ bfsVerts A x d).card + (bfsVerts A x d).card =
              (bfsVerts A x (d + 1)).card :=
            Finset.card_sdiff_add_card_eq_card (bfsVerts_mono_step A x d)
          have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
          have h2 : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
          have hLeq : (bfsVerts A x (d + 1) \ bfsVerts A x d).card = (L (d + 1)).card := by
            simp [L]
          omega
        -- Formula for `matPow (matP A) (d + 1) x z`:
        have hP_f : ∀ u ∈ L d,
            matPow (matP A) (d + 1) x (A false u) = (1 - alphaTilt) * matPow (matP A) d x u := by
          intro u hu
          change ∑ v : Fin n, matPow (matP A) d x v * matP A v (A false u) = _
          rw [Finset.sum_eq_single u]
          · unfold matP
            have hne : A true u ≠ A false u := fun h =>
              Finset.disjoint_left.mp hdisj_ft
                (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, rfl⟩)
                (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, h⟩)
            simp [hne]; ring
          · intro v _ hvu
            by_cases hv : v ∈ L d
            · unfold matP
              have hnf : A false v ≠ A false u := fun h =>
                hvu (hinj_f (hLd_sub_Vm hv) (hLd_sub_Vm hu) h)
              have hnt : A true v ≠ A false u := fun h =>
                Finset.disjoint_left.mp hdisj_ft
                  (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, rfl⟩)
                  (Finset.mem_image.mpr ⟨v, hLd_sub_Vm hv, h⟩)
              simp [hnf, hnt]
            · simp [hsupp v hv]
          · intro h; exact absurd (Finset.mem_univ u) h
        have hP_t : ∀ u ∈ L d,
            matPow (matP A) (d + 1) x (A true u) = alphaTilt * matPow (matP A) d x u := by
          intro u hu
          change ∑ v : Fin n, matPow (matP A) d x v * matP A v (A true u) = _
          rw [Finset.sum_eq_single u]
          · unfold matP
            have hne : A false u ≠ A true u := fun h =>
              Finset.disjoint_left.mp hdisj_ft
                (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, h⟩)
                (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, rfl⟩)
            simp [hne]; ring
          · intro v _ hvu
            by_cases hv : v ∈ L d
            · unfold matP
              have hnf : A false v ≠ A true u := fun h =>
                Finset.disjoint_left.mp hdisj_ft
                  (Finset.mem_image.mpr ⟨v, hLd_sub_Vm hv, h⟩)
                  (Finset.mem_image.mpr ⟨u, hLd_sub_Vm hu, rfl⟩)
              have hnt : A true v ≠ A true u := fun h =>
                hvu (hinj_t (hLd_sub_Vm hv) (hLd_sub_Vm hu) h)
              simp [hnf, hnt]
            · simp [hsupp v hv]
          · intro h; exact absurd (Finset.mem_univ u) h
        have hsupp' : ∀ z : Fin n, z ∉ L (d + 1) → matPow (matP A) (d + 1) x z = 0 := by
          intro z hz
          change ∑ v : Fin n, matPow (matP A) d x v * matP A v z = 0
          refine Finset.sum_eq_zero (fun v _ => ?_)
          by_cases hv : v ∈ L d
          · unfold matP
            have hnf : A false v ≠ z := fun h => hz (hLsucc_eq ▸
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hv, h⟩))
            have hnt : A true v ≠ z := fun h => hz (hLsucc_eq ▸
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, h⟩))
            simp [hnf, hnt]
          · simp [hsupp v hv]
        have hmax' : ∀ z ∈ L (d + 1), matPow (matP A) (d + 1) x z ≤ (16 / 25 : ℝ) ^ (d + 1) := by
          intro z hz
          rw [hLsucc_eq] at hz
          rcases Finset.mem_union.mp hz with hzf | hzt
          · rcases Finset.mem_image.mp hzf with ⟨u, hu, rfl⟩
            rw [hP_f u hu, pow_succ']
            have h1a : 1 - alphaTilt = 16 / 25 := by norm_num [alphaTilt]
            rw [h1a]; exact mul_le_mul_of_nonneg_left (hmax u hu) (by norm_num)
          · rcases Finset.mem_image.mp hzt with ⟨u, hu, rfl⟩
            rw [hP_t u hu, pow_succ']
            have ha : alphaTilt = 9 / 25 := rfl
            rw [ha]
            have hnn := matPow_nonneg (matP_nonneg A) d x u
            have hm := hmax u hu
            nlinarith
        have hsum1' : ∑ z ∈ L (d + 1), matPow (matP A) (d + 1) x z = 1 := by
          rw [← rowSum_matPow_matP A (d + 1) x, rowSum, ← Finset.sum_add_sum_compl (L (d + 1))]
          have h0 : ∑ z ∈ (L (d + 1))ᶜ, matPow (matP A) (d + 1) x z = 0 :=
            Finset.sum_eq_zero (fun z hz => hsupp' z (Finset.mem_compl.mp hz))
          linarith
        have hsum2' : ∑ z ∈ L (d + 1), matPow (matP A) (d + 1) x z ^ 2 = gammaAlpha ^ (d + 1) := by
          rw [hLsucc_eq, Finset.sum_union hdisj_Ld,
            Finset.sum_image (fun u hu v hv h => hinj_f (hLd_sub_Vm hu) (hLd_sub_Vm hv) h),
            Finset.sum_image (fun u hu v hv h => hinj_t (hLd_sub_Vm hu) (hLd_sub_Vm hv) h)]
          have hsf : ∑ u ∈ L d, matPow (matP A) (d + 1) x (A false u) ^ 2 =
              (1 - alphaTilt) ^ 2 * gammaAlpha ^ d := by
            calc ∑ u ∈ L d, matPow (matP A) (d + 1) x (A false u) ^ 2
                = ∑ u ∈ L d, (1 - alphaTilt) ^ 2 * matPow (matP A) d x u ^ 2 :=
                  Finset.sum_congr rfl (fun u hu => by rw [hP_f u hu]; ring)
              _ = (1 - alphaTilt) ^ 2 * gammaAlpha ^ d := by rw [← Finset.mul_sum, hsum2]
          have hst : ∑ u ∈ L d, matPow (matP A) (d + 1) x (A true u) ^ 2 =
              alphaTilt ^ 2 * gammaAlpha ^ d := by
            calc ∑ u ∈ L d, matPow (matP A) (d + 1) x (A true u) ^ 2
                = ∑ u ∈ L d, alphaTilt ^ 2 * matPow (matP A) d x u ^ 2 :=
                  Finset.sum_congr rfl (fun u hu => by rw [hP_t u hu]; ring)
              _ = alphaTilt ^ 2 * gammaAlpha ^ d := by rw [← Finset.mul_sum, hsum2]
          have hg : (1 - alphaTilt) ^ 2 + alphaTilt ^ 2 = gammaAlpha := by
            norm_num [alphaTilt, gammaAlpha]
          rw [hsf, hst, pow_succ', ← hg]; ring
        exact ⟨hVsucc_card, hLsucc_card, hsupp', hmax', hsum1', hsum2'⟩
  rcases hL_ind s2 le_rfl with ⟨_, h1, h2, h3, h4, h5⟩
  have hLeq : L s2 = leafSet A x s2 := by
    simp [L, leafSet, show s2 ≠ 0 by omega]
  rw [hLeq] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Killed operator `P_α` outside vertex set `V`. -/
private noncomputable def matPKilled {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n))
    (u v : Fin n) : ℝ :=
  if u ∉ V then matP A u v else 0

private lemma matPKilled_nonneg {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n)) (u v : Fin n) :
    0 ≤ matPKilled A V u v := by
  by_cases hu : u ∉ V <;> simp [matPKilled, hu, matP_nonneg]

private lemma matPKilled_le_matP {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n)) (u v : Fin n) :
    matPKilled A V u v ≤ matP A u v := by
  by_cases hu : u ∉ V <;> simp [matPKilled, hu, matP_nonneg]

/-- Leaf-killed average law `barMu_V(y) = n⁻¹ ∑_v K_V(v, y)`. -/
private noncomputable def barMuV {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n)) (h2 : ℕ)
    (y : Fin n) : ℝ :=
  (∑ v : Fin n, matPow (matPKilled A V) h2 v y) / (n : ℝ)

private lemma barMuV_nonneg {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n)) (h2 : ℕ) (y : Fin n) :
    0 ≤ barMuV A V h2 y := by
  unfold barMuV
  exact div_nonneg (Finset.sum_nonneg (fun v _ => matPow_nonneg (matPKilled_nonneg A V) h2 v y))
    (Nat.cast_nonneg n)

private lemma barMuV_le_muDist {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n)) (h2 : ℕ) (y : Fin n) :
    barMuV A V h2 y ≤ muDist A h2 y := by
  unfold barMuV muDist
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact Finset.sum_le_sum (fun v _ =>
    matPow_mono (matPKilled_nonneg A V) (matP_nonneg A) (matPKilled_le_matP A V) h2 v y)

/-- Truncated leaf-to-mix kernel `P_0^{t_0}(x, y)`. -/
private noncomputable def P0Leaf {n : ℕ} (A : BinaryDFA n) (x : Fin n) (s2 h2 : ℕ)
    (Mb : ℝ) (y : Fin n) : ℝ :=
  ∑ u ∈ leafSet A x s2, ∑ c : Bool,
    let w := matPow (matP A) s2 x u * (if c then alphaTilt else 1 - alphaTilt)
    let t := w * matPow (matPKilled A (leafSet A x s2)) h2 (A c u) y
    if t ≤ Mb then t else 0

/-- Leaf-hit defect `D_2(x)` and ramp defect `D_3(x)`. -/
private noncomputable def D2Leaf {n : ℕ} (A : BinaryDFA n) (x : Fin n) (s2 h2 : ℕ) : ℝ :=
  ∑ u ∈ leafSet A x s2, ∑ c : Bool,
    matPow (matP A) s2 x u * (if c then alphaTilt else 1 - alphaTilt) *
      (1 - rowSum (matPow (matPKilled A (leafSet A x s2)) h2) (A c u))

private noncomputable def D3Leaf {n : ℕ} (A : BinaryDFA n) (x : Fin n) (s2 h2 : ℕ) (τ : ℝ) : ℝ :=
  ∑ u ∈ leafSet A x s2, ∑ c : Bool,
    matPow (matP A) s2 x u * (if c then alphaTilt else 1 - alphaTilt) *
      (∑ y : Fin n, rampG τ (matPow (matPKilled A (leafSet A x s2)) h2 (A c u) y))

private lemma rampG_nonneg {τ u : ℝ} (hτ : 0 ≤ τ) (hu : 0 ≤ u) : 0 ≤ rampG τ u := by
  unfold rampG; split_ifs <;> linarith

private lemma rampG_le_self {τ u : ℝ} (hτ : 0 ≤ τ) (hu : 0 ≤ u) : rampG τ u ≤ u := by
  unfold rampG; split_ifs <;> linarith

private lemma rampG_mono {τ u v : ℝ} (hτ : 0 ≤ τ) (huv : u ≤ v) : rampG τ u ≤ rampG τ v := by
  unfold rampG; split_ifs <;> linarith

private lemma rampG_eq_self_of_gt {τ u : ℝ} (hτ : 0 ≤ τ) (h : τ < u) : rampG τ u = u := by
  unfold rampG; split_ifs <;> linarith

private lemma one_sub_rowSum_matPKilled_le {n : ℕ} (A : BinaryDFA n) (V : Finset (Fin n)) :
    ∀ (h2 : ℕ) (v : Fin n),
      1 - rowSum (matPow (matPKilled A V) h2) v ≤
        ∑ r ∈ Finset.range h2, ∑ z ∈ V, matPow (matP A) r v z
  | 0, v => by simp [rowSum, matPow]
  | h2 + 1, v => by
      have hsucc : matPow (matPKilled A V) (h2 + 1) =
          matMul (matPKilled A V) (matPow (matPKilled A V) h2) :=
        funext fun a => funext fun b => matPow_succ_left (matPKilled A V) h2 a b
      rw [hsucc, rowSum_matMul]
      by_cases hv : v ∈ V
      · have hrow0 : ∑ z : Fin n, matPKilled A V v z * rowSum (matPow (matPKilled A V) h2) z = 0 :=
          Finset.sum_eq_zero (fun z _ => by simp [matPKilled, hv])
        rw [hrow0, sub_zero]
        have h0_mem : 0 ∈ Finset.range (h2 + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ h2)
        have h0_val : ∑ z ∈ V, matPow (matP A) 0 v z = 1 := by
          simp [matPow, hv]
        calc (1 : ℝ) = ∑ z ∈ V, matPow (matP A) 0 v z := h0_val.symm
          _ ≤ ∑ r ∈ Finset.range (h2 + 1), ∑ z ∈ V, matPow (matP A) r v z :=
              Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun z _ =>
                matPow_nonneg (matP_nonneg A) r v z)) h0_mem
      · have hrowP : ∑ z : Fin n, matP A v z = 1 := rowSum_matP A v
        have hdiff : 1 - ∑ z : Fin n, matPKilled A V v z * rowSum (matPow (matPKilled A V) h2) z =
            ∑ z : Fin n, matP A v z * (1 - rowSum (matPow (matPKilled A V) h2) z) := by
          have h1 : ∀ z, matPKilled A V v z = matP A v z := fun z => by simp [matPKilled, hv]
          simp_rw [h1]
          calc 1 - ∑ z : Fin n, matP A v z * rowSum (matPow (matPKilled A V) h2) z
              = (∑ z : Fin n, matP A v z) -
                  ∑ z : Fin n, matP A v z * rowSum (matPow (matPKilled A V) h2) z := by rw [hrowP]
            _ = ∑ z : Fin n, matP A v z * (1 - rowSum (matPow (matPKilled A V) h2) z) := by
                rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun z _ => by ring)
        rw [hdiff]
        calc ∑ z : Fin n, matP A v z * (1 - rowSum (matPow (matPKilled A V) h2) z)
            ≤ ∑ z : Fin n, matP A v z * (∑ r ∈ Finset.range h2, ∑ w ∈ V, matPow (matP A) r z w) :=
              Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
                (one_sub_rowSum_matPKilled_le A V h2 z) (matP_nonneg A v z))
          _ = ∑ r ∈ Finset.range h2, ∑ w ∈ V, matPow (matP A) (r + 1) v w := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun r _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun w _ => ?_)
              rw [matPow_succ_left]; rfl
          _ ≤ ∑ r ∈ Finset.range (h2 + 1), ∑ w ∈ V, matPow (matP A) r v w := by
              rw [Finset.sum_range_succ']
              have hnn : 0 ≤ ∑ w ∈ V, matPow (matP A) 0 v w :=
                Finset.sum_nonneg (fun w _ => matPow_nonneg (matP_nonneg A) 0 v w)
              linarith

/-- Invariance of `bfsVerts`, `treeExcess`, `leafSet`, `matPow (matP A) s2 x`, and `matPKilled`
under modifying transitions out of `V`. -/
private lemma leaf_invariance {n : ℕ} (A₁ A₂ : BinaryDFA n) (x : Fin n) (s2 : ℕ) (hs2 : 1 ≤ s2)
    (V : Finset (Fin n)) (hagree : ∀ c : Bool, ∀ z : Fin n, z ∉ V → A₁ c z = A₂ c z)
    (htx1 : treeExcess A₁ x s2 = 0) (hL1 : leafSet A₁ x s2 = V) :
    (∀ d ≤ s2, bfsVerts A₁ x d = bfsVerts A₂ x d) ∧
    treeExcess A₂ x s2 = 0 ∧
    leafSet A₂ x s2 = V ∧
    (∀ u : Fin n, matPow (matP A₁) s2 x u = matPow (matP A₂) s2 x u) ∧
    matPKilled A₁ V = matPKilled A₂ V := by
  have hdisj : Disjoint (bfsVerts A₁ x (s2 - 1)) V := by
    rw [← hL1, leafSet]; exact Finset.disjoint_sdiff
  have hbfs : ∀ d ≤ s2, bfsVerts A₁ x d = bfsVerts A₂ x d := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hsub : bfsVerts A₁ x d ⊆ bfsVerts A₁ x (s2 - 1) := bfsVerts_mono A₁ x (by omega)
        simp only [bfsVerts, hprev]
        congr 1
        · congr 1
          refine Finset.image_congr (fun u hu => ?_)
          exact hagree false u (Finset.disjoint_left.mp hdisj (hsub (hprev ▸ hu)))
        · refine Finset.image_congr (fun u hu => ?_)
          exact hagree true u (Finset.disjoint_left.mp hdisj (hsub (hprev ▸ hu)))
  have htx2 : treeExcess A₂ x s2 = 0 := by
    unfold treeExcess
    rw [show s2 = (s2 - 1) + 1 by omega]
    simp only [bfsEdgeCount, ← hbfs (s2 - 1) (by omega),
      ← hbfs ((s2 - 1) + 1) (by omega)]
    unfold treeExcess at htx1
    rw [show s2 = (s2 - 1) + 1 by omega] at htx1
    exact htx1
  have hL2 : leafSet A₂ x s2 = V := by
    unfold leafSet
    rw [← hbfs s2 le_rfl, ← hbfs (s2 - 1) (by omega)]
    exact hL1
  have hP : ∀ d ≤ s2, ∀ u : Fin n, matPow (matP A₁) d x u = matPow (matP A₂) d x u := by
    intro d
    induction d with
    | zero => intro _ u; rfl
    | succ d ih =>
        intro hd u
        change ∑ z : Fin n, matPow (matP A₁) d x z * matP A₁ z u =
          ∑ z : Fin n, matPow (matP A₂) d x z * matP A₂ z u
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [ih (by omega) z]
        by_cases hz : z ∈ bfsVerts A₁ x d
        · have hzV : z ∉ V := Finset.disjoint_left.mp hdisj (bfsVerts_mono A₁ x (by omega) hz)
          have hf := hagree false z hzV
          have ht := hagree true z hzV
          simp [matP, hf, ht]
        · have h0 : matPow (matP A₁) d x z = 0 := by
            rw [matPow_matP_eq_sum_words A₁ d x z]
            refine Finset.sum_eq_zero (fun w _ => ?_)
            have hne : applyWord A₁ (List.ofFn w) x ≠ z := fun heq =>
              hz ((mem_bfsVerts_iff_applyWord A₁ x d z).mpr ⟨List.ofFn w, by simp, heq⟩)
            simp [hne]
          rw [← ih (by omega) z, h0, zero_mul, zero_mul]
  have hK : matPKilled A₁ V = matPKilled A₂ V := by
    funext u v
    by_cases hu : u ∉ V
    · simp only [matPKilled, hu, ↓reduceIte, matP, hagree false u hu, hagree true u hu]
    · simp only [matPKilled, hu, ↓reduceIte]
  exact ⟨hbfs, htx2, hL2, hP s2 le_rfl, hK⟩

/-- Factor `dfaProb n` into `(out-of-V transitions) × (in-V transitions)`. -/
private lemma dfaProb_split_V {n : ℕ} [NeZero n] (V : Finset (Fin n)) (E : BinaryDFA n → Prop) :
    (dfaProb n).prob E =
      (FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∉ V} => FinProb.uniform (Ω := Fin n))).expect
        (fun A_out =>
          (FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∈ V} => FinProb.uniform (Ω := Fin n))).prob
            (fun A_in => E (fun c z =>
              if h : z ∈ V then A_in ⟨(c, z), h⟩ else A_out ⟨(c, z), h⟩))) := by
  classical
  let e : (({p : Bool × Fin n // p.2 ∉ V} → Fin n) × ({p : Bool × Fin n // p.2 ∈ V} → Fin n)) ≃
      BinaryDFA n :=
    { toFun := fun ⟨f, g⟩ c z => if h : z ∈ V then g ⟨(c, z), h⟩ else f ⟨(c, z), h⟩
      invFun := fun A => (fun p => A p.1.1 p.1.2, fun p => A p.1.1 p.1.2)
      left_inv := fun ⟨f, g⟩ => by
        ext ⟨⟨c, z⟩, h⟩ <;> simp [h]
      right_inv := fun A => by
        ext c z; by_cases h : z ∈ V <;> simp [h] }
  let Pout := FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∉ V} => FinProb.uniform (Ω := Fin n))
  let Pin := FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∈ V} => FinProb.uniform (Ω := Fin n))
  have hdist : dfaProb n = (Pout.prod Pin).mapEquiv e := by
    have heq_w : ∀ A : BinaryDFA n, (dfaProb n).weight A = ((Pout.prod Pin).mapEquiv e).weight A := by
      intro A
      simp only [dfaProb, FinProb.uniform, FinProb.mapEquiv, FinProb.prod, Pout, Pin, FinProb.pi]
      rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ]
      have h2 : Fintype.card (Bool × Fin n) = 2 * n := by simp
      have hcompl := Fintype.card_subtype_compl (fun p : Bool × Fin n => p.2 ∈ V)
      have hle : Fintype.card {p : Bool × Fin n // p.2 ∈ V} ≤ 2 * n := by
        calc Fintype.card {p : Bool × Fin n // p.2 ∈ V}
            ≤ Fintype.card (Bool × Fin n) := Fintype.card_subtype_le _
          _ = 2 * n := h2
      have htot : Fintype.card {p : Bool × Fin n // p.2 ∉ V} +
          Fintype.card {p : Bool × Fin n // p.2 ∈ V} = 2 * n := by omega
      have hbin : Fintype.card (BinaryDFA n) = n ^ (2 * n) := by
        simp [BinaryDFA, pow_mul, mul_comm]
      rw [hbin, Nat.cast_pow, Fintype.card_fin, ← pow_add, htot, inv_pow]
    cases h1 : dfaProb n; cases h2 : (Pout.prod Pin).mapEquiv e
    simp only [FinProb.mk.injEq]
    funext A; have := heq_w A; rw [h1, h2] at this; exact this
  rw [hdist]
  rw [FinProb.prob_eq_expect_indicator]
  change ∑ A : BinaryDFA n, ((Pout.prod Pin).weight (e.symm A)) * (if E A then (1 : ℝ) else 0) = _
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, FinProb.prod, FinProb.expect, FinProb.prob_eq_expect_indicator]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  change Pout.weight f * Pin.weight g * (if E (e (f, g)) then (1 : ℝ) else 0) =
    Pout.weight f * (Pin.weight g * (if E (e (f, g)) then (1 : ℝ) else 0))
  ring

/-- Generic leaf-conditioned probability bound: if for every `V` of card `2^s2` and every `A_out`
satisfying `E_leaf(x, V)`, the conditional `A_in`-probability of `Bad` is `≤ ε`, then
`P(x ∈ S_⋆ ∧ Bad) ≤ ε`. -/
private lemma prob_leaf_conditioned {n : ℕ} [NeZero n] (x : Fin n) (s2 : ℕ) (hs2 : 1 ≤ s2)
    (Bad : BinaryDFA n → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (hcond : ∀ (V : Finset (Fin n)) (A_out : {p : Bool × Fin n // p.2 ∉ V} → Fin n),
      V.card = 2 ^ s2 →
      (∀ A_in : {p : Bool × Fin n // p.2 ∈ V} → Fin n,
        let A : BinaryDFA n := fun c z =>
          if h : z ∈ V then A_in ⟨(c, z), h⟩ else A_out ⟨(c, z), h⟩
        treeExcess A x s2 = 0 ∧ leafSet A x s2 = V) →
      (FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∈ V} => FinProb.uniform (Ω := Fin n))).prob
        (fun A_in => Bad (fun c z =>
          if h : z ∈ V then A_in ⟨(c, z), h⟩ else A_out ⟨(c, z), h⟩)) ≤ ε) :
    (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ Bad A) ≤ ε := by
  classical
  let Vs : Finset (Finset (Fin n)) := Finset.univ.powersetCard (2 ^ s2)
  have hpart : (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ Bad A) =
      ∑ V ∈ Vs, (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ leafSet A x s2 = V ∧ Bad A) := by
    simp only [FinProb.prob]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Vs,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨htx, hBad⟩
        exact ⟨leafSet A x s2, (treeExcess_zero_props A x s2 hs2 htx).1, htx, rfl, hBad⟩
      · rintro ⟨V, _, htx, _, hBad⟩
        exact ⟨htx, hBad⟩
    · intro V1 _ V2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
  have hterm : ∀ V ∈ Vs,
      (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ leafSet A x s2 = V ∧ Bad A) ≤
        ε * (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ leafSet A x s2 = V) := by
    intro V hV
    have hVcard : V.card = 2 ^ s2 := (Finset.mem_powersetCard.mp hV).2
    rw [dfaProb_split_V V, dfaProb_split_V V, ← FinProb.expect_const_mul]
    refine FinProb.expect_mono _ (fun A_out => ?_)
    let mkA (A_in : {p : Bool × Fin n // p.2 ∈ V} → Fin n) : BinaryDFA n :=
      fun c z => if h : z ∈ V then A_in ⟨(c, z), h⟩ else A_out ⟨(c, z), h⟩
    by_cases hex : ∃ A_in0, treeExcess (mkA A_in0) x s2 = 0 ∧ leafSet (mkA A_in0) x s2 = V
    · rcases hex with ⟨A_in0, htx0, hL0⟩
      have hall : ∀ A_in, treeExcess (mkA A_in) x s2 = 0 ∧ leafSet (mkA A_in) x s2 = V := by
        intro A_in
        have hinv := leaf_invariance (mkA A_in0) (mkA A_in) x s2 hs2 V
          (fun c z hz => by simp [mkA, hz]) htx0 hL0
        exact ⟨hinv.2.1, hinv.2.2.1⟩
      have hprob1 : (FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∈ V} =>
            FinProb.uniform (Ω := Fin n))).prob
          (fun A_in => treeExcess (mkA A_in) x s2 = 0 ∧ leafSet (mkA A_in) x s2 = V) = 1 := by
        have htrue : (fun A_in => treeExcess (mkA A_in) x s2 = 0 ∧ leafSet (mkA A_in) x s2 = V) =
            fun _ => True := funext (fun A_in => propext ⟨fun _ => trivial, fun _ => hall A_in⟩)
        rw [htrue, FinProb.prob_eq_expect_indicator]
        simp [FinProb.expect_const]
      rw [hprob1, mul_one]
      exact le_trans (FinProb.prob_mono _ (fun A_in h => h.2.2)) (hcond V A_out hVcard hall)
    · push Not at hex
      have hprob0 : (FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∈ V} =>
            FinProb.uniform (Ω := Fin n))).prob
          (fun A_in => treeExcess (mkA A_in) x s2 = 0 ∧ leafSet (mkA A_in) x s2 = V ∧ Bad (mkA A_in)) = 0 := by
        rw [FinProb.prob_eq_expect_indicator]
        refine Finset.sum_eq_zero (fun A_in _ => ?_)
        have hnot : ¬ (treeExcess (mkA A_in) x s2 = 0 ∧ leafSet (mkA A_in) x s2 = V ∧ Bad (mkA A_in)) :=
          fun h => hex A_in h.1 h.2.1
        simp [hnot]
      rw [hprob0]
      exact mul_nonneg hε (FinProb.prob_nonneg _ _)
  have hsum_le1 : ∑ V ∈ Vs, (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ leafSet A x s2 = V) ≤ 1 := by
    have hdisj_sum : ∑ V ∈ Vs, (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ leafSet A x s2 = V) =
        (dfaProb n).prob (fun A => treeExcess A x s2 = 0) := by
      simp only [FinProb.prob]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Vs,
          Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · rintro ⟨V, _, htx, _⟩; exact htx
        · intro htx; exact ⟨leafSet A x s2, (treeExcess_zero_props A x s2 hs2 htx).1, htx, rfl⟩
      · intro V1 _ V2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro A h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hdisj_sum]
    exact FinProb.prob_le_one _ _
  calc (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ Bad A)
      = ∑ V ∈ Vs, (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ leafSet A x s2 = V ∧ Bad A) := hpart
    _ ≤ ∑ V ∈ Vs, ε * (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ leafSet A x s2 = V) :=
        Finset.sum_le_sum hterm
    _ = ε * ∑ V ∈ Vs, (dfaProb n).prob (fun A => treeExcess A x s2 = 0 ∧ leafSet A x s2 = V) := by
        rw [← Finset.mul_sum]
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hsum_le1 hε
    _ = ε := mul_one ε

/-! ### Numerical Ledger Bounds for `n ≥ N₀ = 2^500` -/

private lemma n_ge_2_of_N0 {n : ℕ} (hn : N0 ≤ n) : 2 ≤ n :=
  le_trans (by unfold N0; exact le_self_pow₀ (by norm_num) (by norm_num)) hn

private lemma n_pos_of_N0 {n : ℕ} (hn : N0 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  have := n_ge_2_of_N0 hn; exact_mod_cast (by omega : 0 < n)

private lemma log_25_div_16_ge : (4 / 9 : ℝ) ≤ Real.log (25 / 16 : ℝ) := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
  have hb := Real.exp_bound (x := (4 / 9 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (n := 5) (by norm_num)
  have h1 := (abs_sub_le_iff.mp hb).1
  have hnum : (∑ m ∈ Finset.range 5, (4 / 9 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
      |(4 / 9 : ℝ)| ^ 5 * ((5 : ℕ).succ / ((Nat.factorial 5 : ℝ) * (5 : ℕ))) ≤ 25 / 16 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.succ_eq_add_one]
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  linarith

private lemma log_1000_div_202_ge : (3 / 2 : ℝ) ≤ Real.log (1000 / 202 : ℝ) := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
  have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (n := 4) (by norm_num)
  have h1 := (abs_sub_le_iff.mp hb).1
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 166 / 100 := by
    have hnum : (∑ m ∈ Finset.range 4, (1 / 2 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
        |(1 / 2 : ℝ)| ^ 4 * ((4 : ℕ).succ / ((Nat.factorial 4 : ℝ) * (4 : ℕ))) ≤ 166 / 100 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.succ_eq_add_one]
      rw [abs_of_nonneg (by norm_num)]
      norm_num
    linarith
  have h3 : Real.exp (3 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h3]
  calc (Real.exp (1 / 2 : ℝ)) ^ 3 ≤ (166 / 100 : ℝ) ^ 3 := by gcongr
    _ ≤ 1000 / 202 := by norm_num

private lemma log_le_rpow_mul {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ (1 / c) * x ^ c := by
  have h1 : Real.log (x ^ c) ≤ x ^ c - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)
  rw [Real.log_rpow hx] at h1
  have h2 : c * Real.log x ≤ x ^ c := by linarith
  have := mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one hc.le)
  have hcancel : (1 / c) * (c * Real.log x) = Real.log x := by field_simp
  linarith

private lemma two_pow_le_rpow_n {n : ℕ} (hn : N0 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (2 : ℝ) ^ (500 * c) ≤ (n : ℝ) ^ c := by
  have h1 : (2 : ℝ) ^ (500 : ℝ) ≤ (n : ℝ) := by
    have hN0 : (2 ^ 500 : ℕ) ≤ n := hn
    have hR : ((2 ^ 500 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN0
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hR
    simpa only [Nat.cast_ofNat] using hR
  calc (2 : ℝ) ^ (500 * c) = ((2 : ℝ) ^ (500 : ℝ)) ^ c := by
        rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (n : ℝ) ^ c := Real.rpow_le_rpow (by positivity) h1 hc

private lemma R0Param_six_le_log2 {n : ℕ} (hn : N0 ≤ n) :
    6 * ((R0Param n : ℝ) + 1) ≤ log2Real n := by
  have hn_pos := n_pos_of_N0 hn
  have hlog2_ge : 500 ≤ log2Real n := log2Real_ge_500 hn
  have hln_ge : 346 ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hl2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hln_eq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
    unfold log2Real; field_simp
  have hlog346 : Real.log (346 : ℝ) ≤ 6 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    calc (346 : ℝ) ≤ (271 / 100 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := by gcongr
  have hlnln : Real.log (Real.log (n : ℝ)) ≤ 5 + Real.log (n : ℝ) / 346 := by
    have hdiv : Real.log (n : ℝ) = 346 * (Real.log (n : ℝ) / 346) := by ring
    rw [hdiv, Real.log_mul (by norm_num) (by positivity)]
    have hsub := Real.log_le_sub_one_of_pos (show 0 < Real.log (n : ℝ) / 346 by positivity)
    linarith
  have hR0_le : (R0Param n : ℝ) ≤ 68 + (9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) := by
    unfold R0Param s1Param s2Param
    push_cast
    have hc : (Nat.ceil ((9 / 4 : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) ≤
        (9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by
        have : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
        exact mul_nonneg (by norm_num) (Real.log_nonneg this)))
    linarith
  have hln_le : Real.log (n : ℝ) ≤ (694 / 1000 : ℝ) * log2Real n := by
    have h := mul_le_mul_of_nonneg_left hl2_lt.le (by linarith only [hlog2_ge])
    linarith only [h, hln_eq]
  linarith only [hR0_le, hlnln, hln_le, hlog2_ge]

private lemma two_pow_six_R0_le_n {n : ℕ} (hn : N0 ≤ n) :
    (2 : ℝ) ^ (6 * (R0Param n + 1)) ≤ (n : ℝ) := by
  have hn_pos := n_pos_of_N0 hn
  have h6 := R0Param_six_le_log2 hn
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Real.log_le_log_iff (by positivity) hn_pos, Real.log_pow]
  have hmul : ((6 * (R0Param n + 1) : ℕ) : ℝ) * Real.log 2 ≤ log2Real n * Real.log 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hl2_pos.le
    push_cast; exact h6
  have heq : log2Real n * Real.log 2 = Real.log (n : ℝ) := by unfold log2Real; field_simp
  linarith

private lemma s2_decay_tau_Mben {n : ℕ} (hn : N0 ≤ n) :
    (16 / 25 : ℝ) ^ (s2Param n + 1) * tauParam n ≤ M_ben n := by
  have hn_pos := n_pos_of_N0 hn
  have hln_ge := log_ge_346 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  set k := Nat.ceil ((9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)))
  have hk_ge : (9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
  have hpow_k : (16 / 25 : ℝ) ^ k * Real.log (n : ℝ) ≤ 1 := by
    rw [← Real.log_le_log_iff (by positivity) (by norm_num), Real.log_mul (by positivity) hln_pos.ne',
      Real.log_pow, Real.log_one]
    have hinv : Real.log (16 / 25 : ℝ) = -Real.log (25 / 16 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    have hlog25 := log_25_div_16_ge
    have hlnln_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
    nlinarith
  have hs2_eq : s2Param n + 1 = k + 42 := by unfold s2Param; omega
  rw [hs2_eq, pow_add]
  unfold tauParam M_ben
  have h42 : (16 / 25 : ℝ) ^ 42 * 110000000 ≤ 1 := by norm_num
  have h1 : (16 / 25 : ℝ) ^ k * (16 / 25 : ℝ) ^ 42 * (1000 / (n : ℝ)) *
      (110000 * (n : ℝ) * Real.log (n : ℝ)) =
      ((16 / 25 : ℝ) ^ k * Real.log (n : ℝ)) * ((16 / 25 : ℝ) ^ 42 * 110000000) := by
    field_simp; ring
  rw [le_div_iff₀ (by positivity)]
  rw [h1]
  calc ((16 / 25 : ℝ) ^ k * Real.log (n : ℝ)) * ((16 / 25 : ℝ) ^ 42 * 110000000)
      ≤ 1 * 1 := mul_le_mul hpow_k h42 (by positivity) zero_le_one
    _ = 1 := one_mul 1

private lemma s2_hoeffding_exp_ge {n : ℕ} (hn : N0 ≤ n) :
    11 * Real.log (n : ℝ) ≤ 2 * (5 / 10000 : ℝ) ^ 2 / gammaAlpha ^ (s2Param n + 1) := by
  have hln_ge := log_ge_346 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  set k := Nat.ceil ((9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)))
  have hpow_k : (16 / 25 : ℝ) ^ k * Real.log (n : ℝ) ≤ 1 := by
    have hk_ge : (9 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
    rw [← Real.log_le_log_iff (by positivity) (by norm_num), Real.log_mul (by positivity) hln_pos.ne',
      Real.log_pow, Real.log_one]
    have hinv : Real.log (16 / 25 : ℝ) = -Real.log (25 / 16 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    have hlog25 := log_25_div_16_ge
    have hlnln_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
    nlinarith
  have hg_le : gammaAlpha ^ (s2Param n + 1) ≤ (16 / 25 : ℝ) ^ k * (337 / 625 : ℝ) ^ 42 := by
    have hs2_eq : s2Param n + 1 = k + 42 := by unfold s2Param; omega
    rw [hs2_eq, pow_add]
    have hg1 : gammaAlpha ≤ 16 / 25 := by norm_num [gammaAlpha]
    have hg2 : gammaAlpha = 337 / 625 := rfl
    refine mul_le_mul (pow_le_pow_left₀ (by norm_num [gammaAlpha]) hg1 k) (by rw [hg2])
      (by norm_num [gammaAlpha]) (by positivity)
  have h42 : (337 / 625 : ℝ) ^ 42 ≤ 1 / 100000000000 := by norm_num
  have hden_pos : 0 < gammaAlpha ^ (s2Param n + 1) := by unfold gammaAlpha; positivity
  rw [le_div_iff₀ hden_pos]
  calc 11 * Real.log (n : ℝ) * gammaAlpha ^ (s2Param n + 1)
      ≤ 11 * Real.log (n : ℝ) * ((16 / 25 : ℝ) ^ k * (337 / 625 : ℝ) ^ 42) := by gcongr
    _ = 11 * ((16 / 25 : ℝ) ^ k * Real.log (n : ℝ)) * (337 / 625 : ℝ) ^ 42 := by ring
    _ ≤ 11 * 1 * (1 / 100000000000 : ℝ) := by gcongr
    _ ≤ 2 * (5 / 10000 : ℝ) ^ 2 := by norm_num

private lemma t1Param_add_one_le_L_max {n : ℕ} (hn : N0 ≤ n) :
    t1Param n + 1 ≤ L_max n ∧ h2Param n ≤ t1Param n := by
  have hn_pos := n_pos_of_N0 hn
  have hlog2_ge := log2Real_ge_500 hn
  have hln_ge := log_ge_346 hn
  have hl2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hts : (tStar n : ℝ) + 1 ≤ (7 / 5 : ℝ) * log2Real n := tStar_add_one_le hn
  have hll_ge : (8 : ℝ) ≤ Real.log (log2Real n) / Real.log 2 := by
    rw [le_div_iff₀ (by linarith), ← Real.exp_le_exp, Real.exp_log (by linarith)]
    have h8 : Real.exp (8 * Real.log 2) = (2 : ℝ) ^ 8 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
    rw [h8]; linarith
  have hkmix_le : (kMix n : ℝ) ≤ 25 * (Real.log (log2Real n) / Real.log 2) := by
    unfold kMix
    have hln_eq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by unfold log2Real; field_simp
    have hlnln : Real.log (Real.log (n : ℝ)) ≤ Real.log (log2Real n) := by
      rw [hln_eq, Real.log_mul (by linarith) (by linarith)]
      have : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      linarith
    have hc : (Nat.ceil ((4 / 5 : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) ≤
        (4 / 5 : ℝ) * Real.log (Real.log (n : ℝ)) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))))
    have hlog_le : Real.log (log2Real n) ≤ (Real.log (log2Real n) / Real.log 2) := by
      have hpos : 0 ≤ Real.log (log2Real n) := Real.log_nonneg (by linarith)
      rw [le_div_iff₀ (by linarith)]; nlinarith
    push_cast
    nlinarith
  have hL_ge : 175 * log2Real n * (Real.log (log2Real n) / Real.log 2) ≤ (L_max n : ℝ) := by
    unfold L_max
    have hmax : max 2 (log2Real n) = log2Real n := max_eq_right (by linarith)
    rw [hmax]; exact Nat.le_ceil _
  have ht1_le : (t1Param n : ℝ) + 1 ≤ (L_max n : ℝ) := by
    unfold t1Param; push_cast
    have hk1 : (1 : ℝ) ≤ (kMix n : ℝ) := by
      have : 1 ≤ kMix n := by unfold kMix; omega
      exact_mod_cast this
    have hts_nn : (0 : ℝ) ≤ (tStar n : ℝ) := Nat.cast_nonneg _
    have hkm_nn : (0 : ℝ) ≤ (kMix n : ℝ) := Nat.cast_nonneg _
    nlinarith only [hts, hkmix_le, hL_ge, hll_ge, hlog2_ge, hk1, hts_nn, hkm_nn]
  have hh2_le : h2Param n ≤ t1Param n := by
    unfold t1Param
    have hk1 : 1 ≤ kMix n := by unfold kMix; omega
    have h1 : h2Param n ≤ tStar n := by unfold tStar; omega
    calc h2Param n ≤ 1 * tStar n := by omega
      _ ≤ kMix n * tStar n := Nat.mul_le_mul_right _ hk1
  exact ⟨by exact_mod_cast ht1_le, hh2_le⟩

private lemma L_max_add_one_le_rpow {n : ℕ} (hn : N0 ≤ n) :
    (L_max n : ℝ) + 1 ≤ 410 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ∧
    (L_max n : ℝ) + 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
  have hn_pos := n_pos_of_N0 hn
  have hlog2_ge := log2Real_ge_500 hn
  have hln_ge := log_ge_346 hn
  have hl2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
  have hlog2_le : log2Real n ≤ (1000 / 693 : ℝ) * Real.log (n : ℝ) := by
    unfold log2Real; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hlnln_ge : (5 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
    have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    calc (Real.exp 1) ^ 5 ≤ (272 / 100 : ℝ) ^ 5 := by gcongr
      _ ≤ 346 := by norm_num
      _ ≤ Real.log (n : ℝ) := hln_ge
  have hlog_log2 : Real.log (log2Real n) ≤ (11 / 10 : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (log2Real n) = Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) := by
      unfold log2Real; rw [Real.log_div (by linarith) (by linarith)]
    have h2 : -(1 / 2 : ℝ) ≤ Real.log (Real.log 2) := by
      rw [← Real.exp_le_exp, Real.exp_log (by linarith)]
      have hb : Real.exp (-(1 / 2 : ℝ)) ≤ 693 / 1000 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have h12 : (1 + 1 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
          linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        linarith
      linarith
    linarith
  have hL1 : (L_max n : ℝ) + 1 ≤ 410 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    unfold L_max
    have hmax : max 2 (log2Real n) = log2Real n := max_eq_right (by linarith only [hlog2_ge])
    rw [hmax]
    have hlog_l2_nn : 0 ≤ Real.log (log2Real n) := Real.log_nonneg (by linarith only [hlog2_ge])
    have hl2_pos : 0 < Real.log 2 := by linarith only [hl2_gt]
    have hlog2_nn : 0 ≤ log2Real n := by linarith only [hlog2_ge]
    have hc : (Nat.ceil (175 * log2Real n * (Real.log (log2Real n) / Real.log 2)) : ℝ) ≤
        175 * log2Real n * (Real.log (log2Real n) / Real.log 2) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) hlog2_nn)
        (div_nonneg hlog_l2_nn hl2_pos.le)))
    have hdiv : Real.log (log2Real n) / Real.log 2 ≤ (1000 / 693 : ℝ) * Real.log (log2Real n) := by
      rw [div_le_iff₀ hl2_pos]; nlinarith only [hl2_gt, hlog_l2_nn]
    have hprod : log2Real n * (Real.log (log2Real n) / Real.log 2) ≤
        ((1000 / 693 : ℝ) * Real.log (n : ℝ)) *
          ((1000 / 693 : ℝ) * ((11 / 10 : ℝ) * Real.log (Real.log (n : ℝ)))) :=
      mul_le_mul hlog2_le (le_trans hdiv (mul_le_mul_of_nonneg_left hlog_log2 (by norm_num)))
        (div_nonneg hlog_l2_nn hl2_pos.le) (mul_nonneg (by norm_num) (by linarith only [hln_ge]))
    nlinarith only [hc, hprod, hln_ge, hlnln_ge]
  have hL2 : (L_max n : ℝ) + 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have hln_le : Real.log (n : ℝ) ≤ 20 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have := log_le_rpow_mul hn_pos (show (0 : ℝ) < 1 / 20 by norm_num)
      simpa using this
    have hlnln_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by linarith only [hln_ge])) (by linarith only [hln_ge])
    have hpow : (2 : ℝ) ^ (50 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have h := two_pow_le_rpow_n hn (show (0 : ℝ) ≤ 1 / 10 by norm_num)
      rw [show (500 : ℝ) * (1 / 10) = 50 by norm_num] at h
      exact h
    have hconst : (410 * 400 : ℝ) ≤ (2 : ℝ) ^ (50 : ℝ) := by
      calc (410 * 400 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (50 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (50 : ℝ) := by rw [← Real.rpow_natCast]; norm_cast
    have hsq : ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hmul : (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) = (n : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc (L_max n : ℝ) + 1
        ≤ 410 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := hL1
      _ ≤ 410 * Real.log (n : ℝ) * Real.log (n : ℝ) := by gcongr
      _ ≤ 410 * (20 * (n : ℝ) ^ ((1 : ℝ) / 20)) * (20 * (n : ℝ) ^ ((1 : ℝ) / 20)) := by gcongr
      _ = (410 * 400 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
          rw [hsq]; exact mul_le_mul_of_nonneg_right (le_trans hconst hpow) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 5) := hmul
  exact ⟨hL1, hL2⟩

private lemma dobrushin_tail_bound {n : ℕ} (hn : N0 ≤ n) :
    ((L_max n : ℝ) + 1) *
      ((202 / 1000 : ℝ) ^ (kMix n) + 3 * (K_Z n : ℝ) * (K_pre n : ℝ) / (n : ℝ)) ≤
      2 / 1000000 := by
  have hn_pos := n_pos_of_N0 hn
  have hln_ge := log_ge_346 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Term 1: `(L_max + 1) * (202/1000)^{kMix n} ≤ 1 / 1000000`.
  have hterm1 : ((L_max n : ℝ) + 1) * (202 / 1000 : ℝ) ^ (kMix n) ≤ 1 / 1000000 := by
    set k := Nat.ceil ((4 / 5 : ℝ) * Real.log (Real.log (n : ℝ)))
    have hk_ge : (4 / 5 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
    have hpow_k : (202 / 1000 : ℝ) ^ k * (Real.log (n : ℝ)) ^ ((6 : ℝ) / 5) ≤ 1 := by
      rw [← Real.log_le_log_iff (by positivity) (by norm_num),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hln_pos,
        Real.log_one]
      have hinv : Real.log (202 / 1000 : ℝ) = -Real.log (1000 / 202 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      rw [hinv]
      have hlog := log_1000_div_202_ge
      have hlnln_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg (by linarith)
      nlinarith
    have hlnln_le : Real.log (Real.log (n : ℝ)) ≤ 5 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 5) := by
      have := log_le_rpow_mul hln_pos (show (0 : ℝ) < 1 / 5 by norm_num)
      simpa using this
    have hprod_ln : Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 5) =
        (Real.log (n : ℝ)) ^ ((6 : ℝ) / 5) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (n : ℝ))]
      rw [← Real.rpow_add hln_pos]; norm_num
    have h19 : 2050 * (202 / 1000 : ℝ) ^ 19 ≤ 1 / 1000000 := by norm_num
    have hk_eq : kMix n = k + 19 := rfl
    rw [hk_eq, pow_add]
    calc ((L_max n : ℝ) + 1) * ((202 / 1000 : ℝ) ^ k * (202 / 1000 : ℝ) ^ 19)
        ≤ (410 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) *
            ((202 / 1000 : ℝ) ^ k * (202 / 1000 : ℝ) ^ 19) := by
          gcongr; exact (L_max_add_one_le_rpow hn).1
      _ ≤ (410 * Real.log (n : ℝ) * (5 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 5))) *
            ((202 / 1000 : ℝ) ^ k * (202 / 1000 : ℝ) ^ 19) := by gcongr
      _ = ((202 / 1000 : ℝ) ^ k * (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 5))) *
            (2050 * (202 / 1000 : ℝ) ^ 19) := by ring
      _ ≤ 1 * (1 / 1000000 : ℝ) := by
          rw [hprod_ln]
          exact mul_le_mul hpow_k h19 (by positivity) zero_le_one
      _ = 1 / 1000000 := one_mul _
  -- Term 2: `(L_max + 1) * 3 * K_Z * K_pre / n ≤ 1 / 1000000`.
  have hterm2 : ((L_max n : ℝ) + 1) * (3 * (K_Z n : ℝ) * (K_pre n : ℝ) / (n : ℝ)) ≤ 1 / 1000000 := by
    have hL_le := (L_max_add_one_le_rpow hn).2
    have hln_le : Real.log (n : ℝ) ≤ 50 * (n : ℝ) ^ ((1 : ℝ) / 50) := by
      have := log_le_rpow_mul hn_pos (show (0 : ℝ) < 1 / 50 by norm_num)
      simpa using this
    -- `K0Param n ≤ n^(3/25)` and `K_pre n ≤ n^(13/50)` and `2^(2 R0 + 2) ≤ n^(1/3)`.
    have h2R0 : (2 : ℝ) ^ (2 * R0Param n + 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have h6 := two_pow_six_R0_le_n hn
      have h3 : ((2 : ℝ) ^ (2 * R0Param n + 2)) ^ 3 = (2 : ℝ) ^ (6 * (R0Param n + 1)) := by
        rw [← pow_mul, show (2 * R0Param n + 2) * 3 = 6 * (R0Param n + 1) by ring]
      have hle : ((2 : ℝ) ^ (2 * R0Param n + 2)) ^ 3 ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
        rw [h3]
        have hr3 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        rw [hr3]; exact h6
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hle
    have hK0_le : (K0Param n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 25) := by
      have hR0_6 := R0Param_six_le_log2 hn
      have hR0_le : (R0Param n : ℝ) + 1 ≤ log2Real n := by
        have : (0 : ℝ) ≤ (R0Param n : ℝ) := Nat.cast_nonneg _; linarith only [hR0_6, this]
      have hl2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hl2_lt : Real.log 2 < 694 / 1000 := by linarith only [Real.log_two_lt_d9]
      have hlog2_le : log2Real n ≤ 2 * Real.log (n : ℝ) := by
        unfold log2Real; rw [div_le_iff₀ (by linarith only [hl2_gt])]; nlinarith only [hl2_gt, hln_ge]
      have hR0_ln : (R0Param n : ℝ) + 1 ≤ 2 * Real.log (n : ℝ) := le_trans hR0_le hlog2_le
      have hR0_nn : (0 : ℝ) ≤ (R0Param n : ℝ) := Nat.cast_nonneg _
      have hpoly : (K0Param n : ℝ) ≤ 200 * (Real.log (n : ℝ)) ^ 3 := by
        unfold K0Param
        have hc : (Nat.ceil (2 * ((R0Param n : ℝ) + 1) ^ 2 *
            (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ))) : ℝ) ≤
            2 * ((R0Param n : ℝ) + 1) ^ 2 *
              (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) + 1 :=
          le_of_lt (Nat.ceil_lt_add_one (by
            have h1 : (0 : ℝ) ≤ ((R0Param n : ℝ) + 2) * Real.log 2 :=
              mul_nonneg (by linarith only [hR0_nn]) (by linarith only [hl2_gt])
            have h2 : (0 : ℝ) ≤ 2 * ((R0Param n : ℝ) + 1) ^ 2 := by positivity
            exact mul_nonneg h2 (by linarith only [h1, hln_ge])))
        have hR2 : (R0Param n : ℝ) + 2 ≤ 3 * Real.log (n : ℝ) := by linarith only [hR0_ln, hln_ge]
        have hfac : ((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ) ≤
            16 * Real.log (n : ℝ) := by nlinarith only [hR2, hl2_lt, hl2_gt, hR0_nn, hln_ge]
        have hsq : ((R0Param n : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
          nlinarith only [hR0_ln, hR0_nn, hln_ge]
        have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ (by linarith only [hln_ge])
        have hfac_nn : 0 ≤ ((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ) := by
          nlinarith only [hR0_nn, hl2_gt, hln_ge]
        have hsq_nn : 0 ≤ ((R0Param n : ℝ) + 1) ^ 2 := sq_nonneg _
        have hprod : 2 * ((R0Param n : ℝ) + 1) ^ 2 *
            (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) ≤
            2 * (4 * (Real.log (n : ℝ)) ^ 2) * (16 * Real.log (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq zero_le_two) hfac hfac_nn (by positivity)
        linarith only [hc, hprod, h1]
      have hpow50 : (200 * 50 ^ 3 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 50) := by
        calc (200 * 50 ^ 3 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (500 * ((3 : ℝ) / 50)) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (n : ℝ) ^ ((3 : ℝ) / 50) := two_pow_le_rpow_n hn (by norm_num)
      calc (K0Param n : ℝ) ≤ 200 * (Real.log (n : ℝ)) ^ 3 := hpoly
        _ ≤ 200 * (50 * (n : ℝ) ^ ((1 : ℝ) / 50)) ^ 3 := by gcongr
        _ = (200 * 50 ^ 3 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 50)) ^ 3 := by ring
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 50) * ((n : ℝ) ^ ((1 : ℝ) / 50)) ^ 3 := by gcongr
        _ = (n : ℝ) ^ ((3 : ℝ) / 25) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
    have hKpre_le : (K_pre n : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 50) := by
      have hl2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hl2_lt : Real.log 2 < 694 / 1000 := by linarith only [Real.log_two_lt_d9]
      have hL_ln : (L_max n : ℝ) + 1 ≤ 410 * (Real.log (n : ℝ)) ^ 2 := by
        have hlnln : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos hln_pos) (by linarith only [hln_ge])
        have hL1 := (L_max_add_one_le_rpow hn).1
        nlinarith only [hL1, hlnln, hln_ge]
      have hL_nn : (0 : ℝ) ≤ (L_max n : ℝ) := Nat.cast_nonneg _
      have hpoly : (K_pre n : ℝ) ≤ 2000000000 * (Real.log (n : ℝ)) ^ 6 := by
        unfold K_pre
        have hc : (Nat.ceil (2 * ((L_max n : ℝ) + 1) ^ 2 *
            (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ))) : ℝ) ≤
            2 * ((L_max n : ℝ) + 1) ^ 2 *
              (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) + 1 :=
          le_of_lt (Nat.ceil_lt_add_one (by
            have h1 : (0 : ℝ) ≤ ((L_max n : ℝ) + 2) * Real.log 2 :=
              mul_nonneg (by linarith only [hL_nn]) (by linarith only [hl2_gt])
            have h2 : (0 : ℝ) ≤ 2 * ((L_max n : ℝ) + 1) ^ 2 := by positivity
            exact mul_nonneg h2 (by linarith only [h1, hln_ge])))
        have hL2 : (L_max n : ℝ) + 2 ≤ 411 * (Real.log (n : ℝ)) ^ 2 := by
          nlinarith only [hL_ln, hln_ge]
        have hfac : ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) ≤
            300 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hL2, hl2_lt, hl2_gt, hL_nn, hln_ge]
        have hsq : ((L_max n : ℝ) + 1) ^ 2 ≤ 168100 * (Real.log (n : ℝ)) ^ 4 := by
          have := mul_le_mul hL_ln hL_ln (by linarith only [hL_nn]) (by positivity)
          linarith only [this]
        have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 6 := one_le_pow₀ (by linarith only [hln_ge])
        have hfac_nn : 0 ≤ ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) := by
          nlinarith only [hL_nn, hl2_gt, hln_ge]
        have hprod : 2 * ((L_max n : ℝ) + 1) ^ 2 *
            (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) ≤
            2 * (168100 * (Real.log (n : ℝ)) ^ 4) * (300 * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq zero_le_two) hfac hfac_nn (by positivity)
        linarith only [hc, hprod, h1]
      have hpow50 : (2000000000 * 50 ^ 6 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 50) := by
        calc (2000000000 * 50 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (65 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (500 * ((7 : ℝ) / 50)) := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (n : ℝ) ^ ((7 : ℝ) / 50) := two_pow_le_rpow_n hn (by norm_num)
      calc (K_pre n : ℝ) ≤ 2000000000 * (Real.log (n : ℝ)) ^ 6 := hpoly
        _ ≤ 2000000000 * (50 * (n : ℝ) ^ ((1 : ℝ) / 50)) ^ 6 := by gcongr
        _ = (2000000000 * 50 ^ 6 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 50)) ^ 6 := by ring
        _ ≤ (n : ℝ) ^ ((7 : ℝ) / 50) * ((n : ℝ) ^ ((1 : ℝ) / 50)) ^ 6 := by gcongr
        _ = (n : ℝ) ^ ((13 : ℝ) / 50) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
    have hKZ_le : (K_Z n : ℝ) ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((3 : ℝ) / 25) := by
      unfold K_Z; push_cast; gcongr
    have hrem : (18000000 : ℝ) ≤ (n : ℝ) ^ ((13 : ℝ) / 150) := by
      calc (18000000 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (500 * ((13 : ℝ) / 150)) := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (n : ℝ) ^ ((13 : ℝ) / 150) := two_pow_le_rpow_n hn (by norm_num)
    have hcomb : (n : ℝ) ^ ((1 : ℝ) / 5) * (18 * (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((3 : ℝ) / 25) *
        (n : ℝ) ^ ((13 : ℝ) / 50)) / (n : ℝ) ≤ 1 / 1000000 := by
      rw [div_le_iff₀ hn_pos]
      have hexp : (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((3 : ℝ) / 25) *
          (n : ℝ) ^ ((13 : ℝ) / 50) * (n : ℝ) ^ ((13 : ℝ) / 150) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
          ← Real.rpow_add hn_pos]
        norm_num
      calc (n : ℝ) ^ ((1 : ℝ) / 5) * (18 * (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((3 : ℝ) / 25) *
              (n : ℝ) ^ ((13 : ℝ) / 50))
          = (1 / 1000000 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 3) *
              (n : ℝ) ^ ((3 : ℝ) / 25) * (n : ℝ) ^ ((13 : ℝ) / 50) * 18000000) := by ring
        _ ≤ (1 / 1000000 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 3) *
              (n : ℝ) ^ ((3 : ℝ) / 25) * (n : ℝ) ^ ((13 : ℝ) / 50) * (n : ℝ) ^ ((13 : ℝ) / 150)) := by
            gcongr
        _ = (1 / 1000000 : ℝ) * (n : ℝ) := by rw [hexp]
    calc ((L_max n : ℝ) + 1) * (3 * (K_Z n : ℝ) * (K_pre n : ℝ) / (n : ℝ))
        ≤ (n : ℝ) ^ ((1 : ℝ) / 5) *
            (3 * (6 * (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((3 : ℝ) / 25)) *
              (n : ℝ) ^ ((13 : ℝ) / 50) / (n : ℝ)) := by gcongr
      _ = (n : ℝ) ^ ((1 : ℝ) / 5) *
            (18 * (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((3 : ℝ) / 25) *
              (n : ℝ) ^ ((13 : ℝ) / 50)) / (n : ℝ) := by ring
      _ ≤ 1 / 1000000 := hcomb
  linarith only [hterm1, hterm2]

private lemma s2_D2_expect_bound {n : ℕ} (hn : N0 ≤ n) :
    (h2Param n : ℝ) * Real.sqrt (222 / 100 * (2 : ℝ) ^ (s2Param n) / (n : ℝ)) ≤ 25 / 100000 := by
  have hn_pos := n_pos_of_N0 hn
  have h2s2 : (2 : ℝ) ^ (s2Param n) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have h6 := two_pow_six_R0_le_n hn
    have hle : (2 : ℝ) ^ (s2Param n) ≤ (2 : ℝ) ^ (R0Param n + 1) :=
      pow_le_pow_right₀ (by norm_num) (by unfold R0Param s1Param; omega)
    have h6' : ((2 : ℝ) ^ (s2Param n)) ^ 6 ≤ ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 := by
      calc ((2 : ℝ) ^ (s2Param n)) ^ 6 ≤ ((2 : ℝ) ^ (R0Param n + 1)) ^ 6 := by gcongr
        _ = (2 : ℝ) ^ (6 * (R0Param n + 1)) := by
            rw [← pow_mul, show (R0Param n + 1) * 6 = 6 * (R0Param n + 1) by ring]
        _ ≤ (n : ℝ) := h6
        _ = ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h6'
  have hh2_le : (h2Param n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have hts := tStar_add_one_le hn
    have hh2_ts : (h2Param n : ℝ) ≤ (tStar n : ℝ) + 1 := by
      have : h2Param n ≤ tStar n + 1 := by unfold tStar; omega
      exact_mod_cast this
    have hlog2_le : log2Real n ≤ 2 * Real.log (n : ℝ) := by
      have hl2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      unfold log2Real; rw [div_le_iff₀ (by linarith only [hl2_gt])]
      nlinarith only [hl2_gt, log_ge_346 hn]
    have hln_le : Real.log (n : ℝ) ≤ 20 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have := log_le_rpow_mul hn_pos (show (0 : ℝ) < 1 / 20 by norm_num); simpa using this
    have hc : (56 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
      calc (56 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
        _ = (2 : ℝ) ^ (500 * ((1 : ℝ) / 20)) := by rw [← Real.rpow_natCast]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := two_pow_le_rpow_n hn (by norm_num)
    calc (h2Param n : ℝ) ≤ (7 / 5 : ℝ) * (2 * (20 * (n : ℝ) ^ ((1 : ℝ) / 20))) := by
          linarith only [hts, hh2_ts, hlog2_le, hln_le]
      _ = 56 * (n : ℝ) ^ ((1 : ℝ) / 20) := by ring
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) := by gcongr
      _ = (n : ℝ) ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hsq : ((h2Param n : ℝ) * Real.sqrt (222 / 100 * (2 : ℝ) ^ (s2Param n) / (n : ℝ))) ^ 2 ≤
      (25 / 100000 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hrem : (222 / 100 : ℝ) / (25 / 100000 : ℝ) ^ 2 ≤ (n : ℝ) ^ ((19 : ℝ) / 30) := by
      calc (222 / 100 : ℝ) / (25 / 100000 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (26 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (500 * ((19 : ℝ) / 30)) := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (n : ℝ) ^ ((19 : ℝ) / 30) := two_pow_le_rpow_n hn (by norm_num)
    have hsum : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((19 : ℝ) / 30) =
        (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos,
        ← Real.rpow_add hn_pos]; norm_num
    rw [← mul_div_assoc, div_le_iff₀ hn_pos]
    calc (h2Param n : ℝ) ^ 2 * (222 / 100 * (2 : ℝ) ^ (s2Param n))
        ≤ ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 * (222 / 100 * (n : ℝ) ^ ((1 : ℝ) / 6)) := by gcongr
      _ = (25 / 100000 : ℝ) ^ 2 * (((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
            ((222 / 100 : ℝ) / (25 / 100000 : ℝ) ^ 2)) := by ring
      _ ≤ (25 / 100000 : ℝ) ^ 2 * (((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 6) *
            (n : ℝ) ^ ((19 : ℝ) / 30)) := by gcongr
      _ = (25 / 100000 : ℝ) ^ 2 * (n : ℝ) := by rw [hsum]
  have hnn : 0 ≤ (h2Param n : ℝ) * Real.sqrt (222 / 100 * (2 : ℝ) ^ (s2Param n) / (n : ℝ)) := by
    positivity
  nlinarith only [hsq, hnn]

/-- Deterministic defect decomposition `1 - ∑_z P_0^{t_0}(y, z) ≤ D_2(y) + D_3(y)` for `y ∈ S_⋆`. -/
private lemma one_sub_sum_P0Leaf_le_D2_add_D3 {n : ℕ} (A : BinaryDFA n) (y : Fin n)
    (s2 h2 : ℕ) (hs2 : 1 ≤ s2) (htx : treeExcess A y s2 = 0)
    (Mb τ : ℝ) (hτ_nn : 0 ≤ τ) (hdec : (16 / 25 : ℝ) ^ (s2 + 1) * τ ≤ Mb) :
    1 - ∑ z : Fin n, P0Leaf A y s2 h2 Mb z ≤ D2Leaf A y s2 h2 + D3Leaf A y s2 h2 τ := by
  have hprops := treeExcess_zero_props A y s2 hs2 htx
  set V := leafSet A y s2
  have hsum_w : ∑ u ∈ V, ∑ c : Bool,
      matPow (matP A) s2 y u * (if c then alphaTilt else 1 - alphaTilt) = 1 := by
    have h1 : ∀ u ∈ V, ∑ c : Bool,
        matPow (matP A) s2 y u * (if c then alphaTilt else 1 - alphaTilt) =
        matPow (matP A) s2 y u := fun u _ => by simp [Fintype.sum_bool]; ring
    rw [Finset.sum_congr rfl h1]
    exact hprops.2.2.2.1
  have hP0_swap : ∑ z : Fin n, P0Leaf A y s2 h2 Mb z =
      ∑ u ∈ V, ∑ c : Bool, ∑ z : Fin n,
        (let w := matPow (matP A) s2 y u * (if c then alphaTilt else 1 - alphaTilt)
         let t := w * matPow (matPKilled A V) h2 (A c u) z
         if t ≤ Mb then t else 0) := by
    unfold P0Leaf
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
  rw [hP0_swap]
  conv_lhs => arg 1; rw [← hsum_w]
  unfold D2Leaf D3Leaf
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun u hu => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun c _ => ?_)
  set w := matPow (matP A) s2 y u * (if c then alphaTilt else 1 - alphaTilt)
  have hw_nn : 0 ≤ w := mul_nonneg (matPow_nonneg (matP_nonneg A) _ _ _)
    (by cases c <;> norm_num [alphaTilt])
  have hw_le : w ≤ (16 / 25 : ℝ) ^ (s2 + 1) := by
    rw [pow_succ']
    have hu_le : matPow (matP A) s2 y u ≤ (16 / 25 : ℝ) ^ s2 := hprops.2.2.1 u hu
    have hc_le : (if c then alphaTilt else 1 - alphaTilt) ≤ 16 / 25 := by
      cases c <;> norm_num [alphaTilt]
    calc w = (if c then alphaTilt else 1 - alphaTilt) * matPow (matP A) s2 y u := by
          dsimp only [w]; ring
      _ ≤ (16 / 25 : ℝ) * (16 / 25 : ℝ) ^ s2 :=
          mul_le_mul hc_le hu_le (matPow_nonneg (matP_nonneg A) _ _ _) (by norm_num)
  have hrem : w * rowSum (matPow (matPKilled A V) h2) (A c u) -
      ∑ z : Fin n, (if w * matPow (matPKilled A V) h2 (A c u) z ≤ Mb then
        w * matPow (matPKilled A V) h2 (A c u) z else 0) ≤
      w * ∑ z : Fin n, rampG τ (matPow (matPKilled A V) h2 (A c u) z) := by
    unfold rowSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun z _ => ?_)
    set Kz := matPow (matPKilled A V) h2 (A c u) z
    have hKz_nn : 0 ≤ Kz := matPow_nonneg (matPKilled_nonneg A V) _ _ _
    split_ifs with hle
    · rw [sub_self]
      exact mul_nonneg hw_nn (rampG_nonneg hτ_nn hKz_nn)
    · rw [sub_zero]
      push Not at hle
      have htau_lt : τ < Kz := by
        have h1 : w * τ ≤ Mb := le_trans (mul_le_mul_of_nonneg_right hw_le hτ_nn) hdec
        by_contra hnot
        push Not at hnot
        have h2 : w * Kz ≤ w * τ := mul_le_mul_of_nonneg_left hnot hw_nn
        linarith only [hle, h1, h2]
      rw [rampG_eq_self_of_gt hτ_nn htau_lt]
  have hsplit : w - ∑ z : Fin n, (if w * matPow (matPKilled A V) h2 (A c u) z ≤ Mb then
      w * matPow (matPKilled A V) h2 (A c u) z else 0) =
      w * (1 - rowSum (matPow (matPKilled A V) h2) (A c u)) +
      (w * rowSum (matPow (matPKilled A V) h2) (A c u) -
        ∑ z : Fin n, (if w * matPow (matPKilled A V) h2 (A c u) z ≤ Mb then
          w * matPow (matPKilled A V) h2 (A c u) z else 0)) := by ring
  change w - ∑ z : Fin n, (if w * matPow (matPKilled A V) h2 (A c u) z ≤ Mb then
      w * matPow (matPKilled A V) h2 (A c u) z else 0) ≤
      w * (1 - rowSum (matPow (matPKilled A V) h2) (A c u)) +
      w * ∑ z : Fin n, rampG τ (matPow (matPKilled A V) h2 (A c u) z)
  linarith only [hsplit, hrem]

/-- The mixing & excision event `G_mix` (Theorem 5.2) stated via its operational conclusions. -/
def eventGmix (n : ℕ) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  (excisionB0 A).card ≤ K_Z n ∧
  (∀ x : Fin n, x ∉ excisionB0 A →
    tvDist (fun y => matPow (matP A) (tStar n) x y) (muDist A (h2Param n)) ≤ 101 / 1000) ∧
  (((L_max n : ℝ) + 1) * tvDist (muDist A (t1Param n)) (muDist A (t1Param n + 1)) ≤
    2 / 1000000) ∧
  (∀ U : Finset (Fin n),
    (∀ u ∈ U, χ u = false) → (U.card : ℝ) ≤ (1 / 100000 : ℝ) * (n : ℝ) →
    ∀ x : Fin n, x ∉ excisionB0 A →
      rowSum (matPow (matQUKilled A χ U (excisionB0 A)) (tEarly n)) x ≤ 58 / 10000)

/-- Theorem 5.2: For `n ≥ N₀ = 2^500`, `G_mix` fails with probability satisfying
`((L_max + 1) / (3 × 10^{-6})) · P(G_mix^c) ≤ n^{-4.5}` (and in particular `P(G_mix^c) ≤ n^{-4.5}`). -/
theorem theorem5_2_mixing_excision (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    let P := dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])
    (((L_max n : ℝ) + 1) / (3 / 1000000 : ℝ)) *
      P.prob (fun p => ¬ eventGmix n p.1 p.2) ≤
      (n : ℝ) ^ (-(9 : ℝ) / 2) := by
  classical
  intro P
  have hn2 : 2 ≤ n := n_ge_2_of_N0 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := n_pos_of_N0 hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hln_ge := log_ge_346 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hs2_ge1 : 1 ≤ s2Param n := by unfold s2Param; omega
  -- 1. Concentration of `P0Leaf`, `D2Leaf`, `D3Leaf` over all `y ∈ S_⋆`.
  let BadBen (A : BinaryDFA n) : Prop :=
    ∃ y ∈ S_star n A, ∃ z : Fin n,
      (1015 / 1000 : ℝ) * barMuV A (leafSet A y (s2Param n)) (h2Param n) z +
        (15 / 1000 : ℝ) / (n : ℝ) <
      P0Leaf A y (s2Param n) (h2Param n) (M_ben n) z
  let BadD2 (A : BinaryDFA n) : Prop :=
    ∃ y ∈ S_star n A,
      ((∑ v : Fin n, (1 - rowSum (matPow (matPKilled A (leafSet A y (s2Param n))) (h2Param n)) v)) /
        (n : ℝ)) + 5 / 10000 <
      D2Leaf A y (s2Param n) (h2Param n)
  let BadD3 (A : BinaryDFA n) : Prop :=
    ∃ y ∈ S_star n A,
      ((∑ v : Fin n, ∑ z : Fin n,
        rampG (tauParam n) (matPow (matPKilled A (leafSet A y (s2Param n))) (h2Param n) v z)) /
        (n : ℝ)) + 5 / 10000 <
      D3Leaf A y (s2Param n) (h2Param n) (tauParam n)
  have hprob_BadBen : (dfaProb n).prob BadBen ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
    have hsingle : ∀ y z : Fin n,
        (dfaProb n).prob (fun A =>
          treeExcess A y (s2Param n) = 0 ∧
          (1015 / 1000 : ℝ) * barMuV A (leafSet A y (s2Param n)) (h2Param n) z +
            (15 / 1000 : ℝ) / (n : ℝ) <
          P0Leaf A y (s2Param n) (h2Param n) (M_ben n) z) ≤ (n : ℝ) ^ (-(12 : ℤ)) := by
      intro y z
      refine prob_leaf_conditioned y (s2Param n) hs2_ge1 _ ((n : ℝ) ^ (-(12 : ℤ))) (by positivity)
        (fun V A_out hVcard hall => ?_)
      let mkA (A_in : {p : Bool × Fin n // p.2 ∈ V} → Fin n) : BinaryDFA n :=
        fun c v => if h : v ∈ V then A_in ⟨(c, v), h⟩ else A_out ⟨(c, v), h⟩
      let A0 : BinaryDFA n := mkA (fun _ => 0)
      have htx0 : treeExcess A0 y (s2Param n) = 0 := (hall (fun _ => 0)).1
      have hL0 : leafSet A0 y (s2Param n) = V := (hall (fun _ => 0)).2
      have hprops0 := treeExcess_zero_props A0 y (s2Param n) hs2_ge1 htx0
      -- Define independent summands indexed by `ι = {p : Bool × Fin n // p.2 ∈ V}`.
      let w (p : {p : Bool × Fin n // p.2 ∈ V}) : ℝ :=
        matPow (matP A0) (s2Param n) y p.1.2 * (if p.1.1 then alphaTilt else 1 - alphaTilt)
      let f (p : {p : Bool × Fin n // p.2 ∈ V}) (v : Fin n) : ℝ :=
        let t := w p * matPow (matPKilled A0 V) (h2Param n) v z
        if t ≤ M_ben n then t else 0
      have hw_nn : ∀ p, 0 ≤ w p := fun p => by
        refine mul_nonneg (matPow_nonneg (matP_nonneg A0) _ _ _) ?_
        split_ifs; exact alphaTilt_pos.le; exact one_sub_alphaTilt_nonneg
      have hsum_w : ∑ p : {p : Bool × Fin n // p.2 ∈ V}, w p = 1 := by
        let e : {p : Bool × Fin n // p.2 ∈ V} ≃ V × Bool :=
          { toFun := fun ⟨⟨c, u⟩, hu⟩ => (⟨u, hu⟩, c)
            invFun := fun ⟨⟨u, hu⟩, c⟩ => ⟨(c, u), hu⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        have h1 : ∀ u : V, ∑ c : Bool, w (e.symm (u, c)) = matPow (matP A0) (s2Param n) y u.1 := by
          intro u; simp [e, w, Fintype.sum_bool]; ring
        simp_rw [h1]
        rw [Finset.sum_coe_sort V (fun u => matPow (matP A0) (s2Param n) y u), ← hL0]
        exact hprops0.2.2.2.1
      have hP0_eq : ∀ A_in,
          P0Leaf (mkA A_in) y (s2Param n) (h2Param n) (M_ben n) z =
            ∑ p : {p : Bool × Fin n // p.2 ∈ V}, f p (A_in p) := by
        intro A_in
        have hinv := leaf_invariance A0 (mkA A_in) y (s2Param n) hs2_ge1 V
          (fun c v hv => by simp [A0, mkA, hv]) htx0 hL0
        let e : {p : Bool × Fin n // p.2 ∈ V} ≃ V × Bool :=
          { toFun := fun ⟨⟨c, u⟩, hu⟩ => (⟨u, hu⟩, c)
            invFun := fun ⟨⟨u, hu⟩, c⟩ => ⟨(c, u), hu⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        unfold P0Leaf
        rw [hinv.2.2.1, ← Finset.sum_coe_sort V]
        refine Finset.sum_congr rfl (fun ⟨u, hu⟩ _ => Finset.sum_congr rfl (fun c _ => ?_))
        have hPeq := hinv.2.2.2.1 u
        have hKeq := hinv.2.2.2.2
        simp [e, f, w, mkA, hu, hPeq, hKeq]
      have hbar_eq : ∀ A_in,
          barMuV (mkA A_in) (leafSet (mkA A_in) y (s2Param n)) (h2Param n) z =
            barMuV A0 V (h2Param n) z := by
        intro A_in
        have hinv := leaf_invariance A0 (mkA A_in) y (s2Param n) hs2_ge1 V
          (fun c v hv => by simp [A0, mkA, hv]) htx0 hL0
        unfold barMuV; rw [hinv.2.2.1, hinv.2.2.2.2]
      have hM_pos : 0 < M_ben n := by unfold M_ben; positivity
      have hbound : ∀ p v, 0 ≤ f p v ∧ f p v ≤ M_ben n := by
        intro p v; dsimp only [f]
        have ht_nn : 0 ≤ w p * matPow (matPKilled A0 V) (h2Param n) v z :=
          mul_nonneg (hw_nn p) (matPow_nonneg (matPKilled_nonneg A0 V) _ _ _)
        split_ifs with h
        · exact ⟨ht_nn, h⟩
        · exact ⟨le_rfl, hM_pos.le⟩
      have hEf_le : ∀ p, (FinProb.uniform (Ω := Fin n)).expect (f p) ≤
          w p * barMuV A0 V (h2Param n) z := by
        intro p
        have h1 : ∀ v : Fin n, f p v ≤ w p * matPow (matPKilled A0 V) (h2Param n) v z := by
          intro v; dsimp only [f]
          have ht_nn : 0 ≤ w p * matPow (matPKilled A0 V) (h2Param n) v z :=
            mul_nonneg (hw_nn p) (matPow_nonneg (matPKilled_nonneg A0 V) _ _ _)
          split_ifs <;> linarith
        calc (FinProb.uniform (Ω := Fin n)).expect (f p)
            ≤ (FinProb.uniform (Ω := Fin n)).expect
                (fun v => w p * matPow (matPKilled A0 V) (h2Param n) v z) :=
              FinProb.expect_mono _ h1
          _ = w p * barMuV A0 V (h2Param n) z := by
              simp only [FinProb.expect, FinProb.uniform, Fintype.card_fin, barMuV]
              rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      have hEsum_le : ∑ p, (FinProb.uniform (Ω := Fin n)).expect (f p) ≤
          barMuV A0 V (h2Param n) z := by
        calc ∑ p, (FinProb.uniform (Ω := Fin n)).expect (f p)
            ≤ ∑ p, w p * barMuV A0 V (h2Param n) z := Finset.sum_le_sum (fun p _ => hEf_le p)
          _ = (∑ p, w p) * barMuV A0 V (h2Param n) z := by rw [← Finset.sum_mul]
          _ = barMuV A0 V (h2Param n) z := by rw [hsum_w, one_mul]
      have hvar : ∑ p, (FinProb.uniform (Ω := Fin n)).expect (fun v => f p v ^ 2) ≤
          M_ben n * barMuV A0 V (h2Param n) z := by
        calc ∑ p, (FinProb.uniform (Ω := Fin n)).expect (fun v => f p v ^ 2)
            ≤ ∑ p, (FinProb.uniform (Ω := Fin n)).expect (fun v => M_ben n * f p v) := by
              refine Finset.sum_le_sum (fun p _ => FinProb.expect_mono _ (fun v => ?_))
              have hb := hbound p v; nlinarith only [hb]
          _ = M_ben n * ∑ p, (FinProb.uniform (Ω := Fin n)).expect (f p) := by
              simp_rw [FinProb.expect_const_mul, ← Finset.mul_sum]
          _ ≤ M_ben n * barMuV A0 V (h2Param n) z :=
              mul_le_mul_of_nonneg_left hEsum_le hM_pos.le
      set μ := barMuV A0 V (h2Param n) z
      have hμ_nn : 0 ≤ μ := barMuV_nonneg A0 V (h2Param n) z
      set t := (15 / 1000 : ℝ) * (μ + 1 / (n : ℝ))
      have ht_nn : 0 ≤ t := by positivity
      have hbern := FinProb.bernstein_pi_upper
        (fun _ : {p : Bool × Fin n // p.2 ∈ V} => FinProb.uniform (Ω := Fin n))
        f hM_pos (mul_nonneg hM_pos.le hμ_nn) ht_nn hbound hvar
      have hmono : (FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∈ V} =>
            FinProb.uniform (Ω := Fin n))).prob
          (fun A_in => (1015 / 1000 : ℝ) * barMuV (mkA A_in) (leafSet (mkA A_in) y (s2Param n))
              (h2Param n) z + (15 / 1000 : ℝ) / (n : ℝ) <
            P0Leaf (mkA A_in) y (s2Param n) (h2Param n) (M_ben n) z) ≤
          (FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∈ V} =>
            FinProb.uniform (Ω := Fin n))).prob
          (fun A_in => t ≤ (∑ p, f p (A_in p)) - ∑ p, (FinProb.uniform (Ω := Fin n)).expect (f p)) := by
        refine FinProb.prob_mono _ (fun A_in h => ?_)
        rw [hP0_eq A_in, hbar_eq A_in] at h
        have hteq : t = (15 / 1000 : ℝ) * barMuV A0 V (h2Param n) z + (15 / 1000 : ℝ) / (n : ℝ) := by
          dsimp only [t, μ]; ring
        linarith only [h, hEsum_le, hteq]
      have hexp : Real.exp (-t ^ 2 / (2 * (M_ben n * μ + M_ben n * t / 3))) ≤
          (n : ℝ) ^ (-(12 : ℤ)) := by
        have hden_pos : 0 < 2 * (M_ben n * μ + M_ben n * t / 3) := by positivity
        have hinv_pos : 0 < 1 / (n : ℝ) := by positivity
        have hden_le : 2 * (M_ben n * μ + M_ben n * t / 3) ≤
            (201 / 100 : ℝ) * M_ben n * (μ + 1 / (n : ℝ)) := by
          dsimp only [t]; nlinarith only [hM_pos, hμ_nn, hinv_pos]
        have hnum_ge : 12 * Real.log (n : ℝ) ≤ t ^ 2 / (2 * (M_ben n * μ + M_ben n * t / 3)) := by
          rw [le_div_iff₀ hden_pos]
          calc 12 * Real.log (n : ℝ) * (2 * (M_ben n * μ + M_ben n * t / 3))
              ≤ 12 * Real.log (n : ℝ) * ((201 / 100 : ℝ) * M_ben n * (μ + 1 / (n : ℝ))) := by
                gcongr
            _ = (12 * (201 / 100 : ℝ) / 110000) * (1 / (n : ℝ)) * (μ + 1 / (n : ℝ)) := by
                unfold M_ben; field_simp
            _ ≤ ((15 / 1000 : ℝ) ^ 2) * (μ + 1 / (n : ℝ)) * (μ + 1 / (n : ℝ)) := by
                have h1 : (12 * (201 / 100 : ℝ) / 110000) ≤ (15 / 1000 : ℝ) ^ 2 := by norm_num
                have h2 : 1 / (n : ℝ) ≤ μ + 1 / (n : ℝ) := by linarith only [hμ_nn]
                have h3 : 0 < μ + 1 / (n : ℝ) := by linarith only [hμ_nn, hinv_pos]
                nlinarith only [h1, h2, h3, hinv_pos]
            _ = t ^ 2 := by dsimp only [t]; ring
        have hnp : (n : ℝ) ^ (-(12 : ℤ)) = Real.exp (-12 * Real.log (n : ℝ)) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn_pos]; push_cast; ring_nf
        rw [hnp, Real.exp_le_exp]
        linarith [show -t ^ 2 / (2 * (M_ben n * μ + M_ben n * t / 3)) =
          -(t ^ 2 / (2 * (M_ben n * μ + M_ben n * t / 3))) by ring]
      exact le_trans hmono (le_trans hbern hexp)
    have hsub : ∀ A, BadBen A →
        ∃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
          treeExcess A p.1 (s2Param n) = 0 ∧
          (1015 / 1000 : ℝ) * barMuV A (leafSet A p.1 (s2Param n)) (h2Param n) p.2 +
            (15 / 1000 : ℝ) / (n : ℝ) <
          P0Leaf A p.1 (s2Param n) (h2Param n) (M_ben n) p.2 := by
      rintro A ⟨y, hy, z, hz⟩
      exact ⟨(y, z), Finset.mem_univ _, (Finset.mem_filter.mp hy).2, hz⟩
    calc (dfaProb n).prob BadBen
        ≤ (dfaProb n).prob (fun A => ∃ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
            treeExcess A p.1 (s2Param n) = 0 ∧
            (1015 / 1000 : ℝ) * barMuV A (leafSet A p.1 (s2Param n)) (h2Param n) p.2 +
              (15 / 1000 : ℝ) / (n : ℝ) <
            P0Leaf A p.1 (s2Param n) (h2Param n) (M_ben n) p.2) :=
          (dfaProb n).prob_mono hsub
      _ ≤ ∑ p : Fin n × Fin n, (dfaProb n).prob (fun A =>
            treeExcess A p.1 (s2Param n) = 0 ∧
            (1015 / 1000 : ℝ) * barMuV A (leafSet A p.1 (s2Param n)) (h2Param n) p.2 +
              (15 / 1000 : ℝ) / (n : ℝ) <
            P0Leaf A p.1 (s2Param n) (h2Param n) (M_ben n) p.2) :=
          (dfaProb n).prob_exists_finset_le _ _
      _ ≤ ∑ _p : Fin n × Fin n, (n : ℝ) ^ (-(12 : ℤ)) :=
          Finset.sum_le_sum (fun p _ => hsingle p.1 p.2)
      _ = (n : ℝ) ^ 2 * (n : ℝ) ^ (-(12 : ℤ)) := by simp [sq]
      _ = (n : ℝ) ^ (-(10 : ℤ)) := by
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
          rw [← zpow_natCast, ← zpow_add₀ hn0]; norm_num
  -- Shared Hoeffding helper for `D2Leaf` and `D3Leaf`:
  have hleaf_hoeffding : ∀ (y : Fin n) (F : BinaryDFA n → Finset (Fin n) → Fin n → ℝ),
      (∀ A V v, 0 ≤ F A V v ∧ F A V v ≤ 1) →
      (∀ A₁ A₂ V, (∀ c z, z ∉ V → A₁ c z = A₂ c z) → ∀ v, F A₁ V v = F A₂ V v) →
      (dfaProb n).prob (fun A =>
        treeExcess A y (s2Param n) = 0 ∧
        ((∑ v : Fin n, F A (leafSet A y (s2Param n)) v) / (n : ℝ)) + 5 / 10000 <
        ∑ u ∈ leafSet A y (s2Param n), ∑ c : Bool,
          matPow (matP A) (s2Param n) y u * (if c then alphaTilt else 1 - alphaTilt) *
            F A (leafSet A y (s2Param n)) (A c u)) ≤ (n : ℝ) ^ (-(11 : ℤ)) := by
    intro y F hF01 hFinv
    refine prob_leaf_conditioned y (s2Param n) hs2_ge1 _ ((n : ℝ) ^ (-(11 : ℤ))) (by positivity)
      (fun V A_out hVcard hall => ?_)
    let mkA (A_in : {p : Bool × Fin n // p.2 ∈ V} → Fin n) : BinaryDFA n :=
      fun c v => if h : v ∈ V then A_in ⟨(c, v), h⟩ else A_out ⟨(c, v), h⟩
    let A0 : BinaryDFA n := mkA (fun _ => 0)
    have htx0 : treeExcess A0 y (s2Param n) = 0 := (hall (fun _ => 0)).1
    have hL0 : leafSet A0 y (s2Param n) = V := (hall (fun _ => 0)).2
    have hprops0 := treeExcess_zero_props A0 y (s2Param n) hs2_ge1 htx0
    let w (p : {p : Bool × Fin n // p.2 ∈ V}) : ℝ :=
      matPow (matP A0) (s2Param n) y p.1.2 * (if p.1.1 then alphaTilt else 1 - alphaTilt)
    have hw_nn : ∀ p, 0 ≤ w p := fun p => by
      refine mul_nonneg (matPow_nonneg (matP_nonneg A0) _ _ _) ?_
      split_ifs; exact alphaTilt_pos.le; exact one_sub_alphaTilt_nonneg
    let e : {p : Bool × Fin n // p.2 ∈ V} ≃ V × Bool :=
      { toFun := fun ⟨⟨c, u⟩, hu⟩ => (⟨u, hu⟩, c)
        invFun := fun ⟨⟨u, hu⟩, c⟩ => ⟨(c, u), hu⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hsum_w : ∑ p : {p : Bool × Fin n // p.2 ∈ V}, w p = 1 := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have h1 : ∀ u : V, ∑ c : Bool, w (e.symm (u, c)) = matPow (matP A0) (s2Param n) y u.1 := by
        intro u; simp [e, w, Fintype.sum_bool]; ring
      simp_rw [h1]
      rw [Finset.sum_coe_sort V (fun u => matPow (matP A0) (s2Param n) y u), ← hL0]
      exact hprops0.2.2.2.1
    have hsum_w2 : ∑ p : {p : Bool × Fin n // p.2 ∈ V}, (w p - 0) ^ 2 = gammaAlpha ^ (s2Param n + 1) := by
      simp_rw [sub_zero]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have h1 : ∀ u : V, ∑ c : Bool, w (e.symm (u, c)) ^ 2 =
          gammaAlpha * matPow (matP A0) (s2Param n) y u.1 ^ 2 := by
        intro u
        simp only [e, w, Equiv.coe_fn_symm_mk, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        have hg : alphaTilt ^ 2 + (1 - alphaTilt) ^ 2 = gammaAlpha := by
          norm_num [alphaTilt, gammaAlpha]
        calc (matPow (matP A0) (s2Param n) y u.1 * alphaTilt) ^ 2 +
              (matPow (matP A0) (s2Param n) y u.1 * (1 - alphaTilt)) ^ 2
            = (alphaTilt ^ 2 + (1 - alphaTilt) ^ 2) * matPow (matP A0) (s2Param n) y u.1 ^ 2 := by ring
          _ = gammaAlpha * matPow (matP A0) (s2Param n) y u.1 ^ 2 := by rw [hg]
      simp_rw [h1, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort V (fun u => matPow (matP A0) (s2Param n) y u ^ 2), ← hL0,
        hprops0.2.2.2.2, pow_succ']
    let f (p : {p : Bool × Fin n // p.2 ∈ V}) (v : Fin n) : ℝ := w p * F A0 V v
    have hfab : ∀ p v, (0 : ℝ) ≤ f p v ∧ f p v ≤ w p := fun p v => by
      have hF := hF01 A0 V v
      exact ⟨mul_nonneg (hw_nn p) hF.1, by nlinarith only [hw_nn p, hF.2]⟩
    have hEsum : ∑ p, (FinProb.uniform (Ω := Fin n)).expect (f p) =
        (∑ v : Fin n, F A0 V v) / (n : ℝ) := by
      have h1 : ∀ p, (FinProb.uniform (Ω := Fin n)).expect (f p) =
          w p * ((∑ v : Fin n, F A0 V v) / (n : ℝ)) := by
        intro p
        simp only [FinProb.expect, FinProb.uniform, Fintype.card_fin, f]
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      simp_rw [h1, ← Finset.sum_mul, hsum_w, one_mul]
    have hden_pos : 0 < ∑ p : {p : Bool × Fin n // p.2 ∈ V}, (w p - 0) ^ 2 := by
      rw [hsum_w2]; unfold gammaAlpha; positivity
    have hhoeff := FinProb.hoeffding_pi_upper
      (fun _ : {p : Bool × Fin n // p.2 ∈ V} => FinProb.uniform (Ω := Fin n))
      f (fun _ => 0) w hfab (t := 5 / 10000) (by norm_num) hden_pos
    have hmono : (FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∈ V} =>
          FinProb.uniform (Ω := Fin n))).prob
        (fun A_in => ((∑ v : Fin n, F (mkA A_in) (leafSet (mkA A_in) y (s2Param n)) v) / (n : ℝ)) +
            5 / 10000 <
          ∑ u ∈ leafSet (mkA A_in) y (s2Param n), ∑ c : Bool,
            matPow (matP (mkA A_in)) (s2Param n) y u * (if c then alphaTilt else 1 - alphaTilt) *
              F (mkA A_in) (leafSet (mkA A_in) y (s2Param n)) (mkA A_in c u)) ≤
        (FinProb.pi (fun _ : {p : Bool × Fin n // p.2 ∈ V} =>
          FinProb.uniform (Ω := Fin n))).prob
        (fun A_in => (5 / 10000 : ℝ) ≤ (∑ p, f p (A_in p)) -
          ∑ p, (FinProb.uniform (Ω := Fin n)).expect (f p)) := by
      refine FinProb.prob_mono _ (fun A_in h => ?_)
      have hinv := leaf_invariance A0 (mkA A_in) y (s2Param n) hs2_ge1 V
        (fun c v hv => by simp [A0, mkA, hv]) htx0 hL0
      have hFeq : ∀ v, F (mkA A_in) V v = F A0 V v :=
        fun v => (hFinv A0 (mkA A_in) V (fun c z hz => by simp [A0, mkA, hz]) v).symm
      rw [hinv.2.2.1] at h
      simp_rw [hFeq] at h
      have hsum_eq : ∑ u ∈ V, ∑ c : Bool,
            matPow (matP (mkA A_in)) (s2Param n) y u * (if c then alphaTilt else 1 - alphaTilt) *
              F A0 V (mkA A_in c u) = ∑ p, f p (A_in p) := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, ← Finset.sum_coe_sort V]
        refine Finset.sum_congr rfl (fun ⟨u, hu⟩ _ => Finset.sum_congr rfl (fun c _ => ?_))
        simp [e, f, w, mkA, hu, hinv.2.2.2.1 u]
      rw [hsum_eq] at h
      rw [hEsum]
      linarith
    have hexp : Real.exp (-2 * (5 / 10000 : ℝ) ^ 2 /
        ∑ p : {p : Bool × Fin n // p.2 ∈ V}, (w p - 0) ^ 2) ≤ (n : ℝ) ^ (-(11 : ℤ)) := by
      rw [hsum_w2]
      have hnp : (n : ℝ) ^ (-(11 : ℤ)) = Real.exp (-11 * Real.log (n : ℝ)) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn_pos]; push_cast; ring_nf
      rw [hnp, Real.exp_le_exp]
      have hge := s2_hoeffding_exp_ge hn
      linarith [show -2 * (5 / 10000 : ℝ) ^ 2 / gammaAlpha ^ (s2Param n + 1) =
        -(2 * (5 / 10000 : ℝ) ^ 2 / gammaAlpha ^ (s2Param n + 1)) by ring]
    exact le_trans hmono (le_trans hhoeff hexp)
  have hprob_BadD2 : (dfaProb n).prob BadD2 ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
    have hsub : ∀ A, BadD2 A →
        ∃ y ∈ (Finset.univ : Finset (Fin n)),
          treeExcess A y (s2Param n) = 0 ∧
          ((∑ v : Fin n, (1 - rowSum (matPow (matPKilled A (leafSet A y (s2Param n))) (h2Param n)) v)) /
            (n : ℝ)) + 5 / 10000 <
          D2Leaf A y (s2Param n) (h2Param n) := by
      rintro A ⟨y, hy, hlt⟩
      exact ⟨y, Finset.mem_univ y, (Finset.mem_filter.mp hy).2, hlt⟩
    calc (dfaProb n).prob BadD2
        ≤ ∑ y : Fin n, (dfaProb n).prob (fun A =>
            treeExcess A y (s2Param n) = 0 ∧
            ((∑ v : Fin n, (1 - rowSum (matPow (matPKilled A (leafSet A y (s2Param n))) (h2Param n)) v)) /
              (n : ℝ)) + 5 / 10000 <
            D2Leaf A y (s2Param n) (h2Param n)) :=
          le_trans ((dfaProb n).prob_mono hsub) ((dfaProb n).prob_exists_finset_le _ _)
      _ ≤ ∑ _y : Fin n, (n : ℝ) ^ (-(11 : ℤ)) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          exact hleaf_hoeffding y (fun A V v => 1 - rowSum (matPow (matPKilled A V) (h2Param n)) v)
            (fun A V v => by
              have hle : rowSum (matPow (matPKilled A V) (h2Param n)) v ≤ 1 := by
                calc rowSum (matPow (matPKilled A V) (h2Param n)) v
                    ≤ rowSum (matPow (matP A) (h2Param n)) v :=
                      rowSum_mono (matPow_mono (matPKilled_nonneg A V) (matP_nonneg A)
                        (matPKilled_le_matP A V) _) v
                  _ = 1 := rowSum_matPow_matP A _ v
              have hnn := rowSum_nonneg (matPow_nonneg (matPKilled_nonneg A V) (h2Param n)) v
              exact ⟨by linarith, by linarith⟩)
            (fun A₁ A₂ V hagree v => by
              have hK : matPKilled A₁ V = matPKilled A₂ V := by
                funext a b
                by_cases ha : a ∉ V
                · simp only [matPKilled, ha, ↓reduceIte, matP, hagree false a ha, hagree true a ha]
                · simp only [matPKilled, ha, ↓reduceIte]
              rw [hK])
      _ = (n : ℝ) * (n : ℝ) ^ (-(11 : ℤ)) := by simp
      _ = (n : ℝ) ^ (-(10 : ℤ)) := by
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
          calc (n : ℝ) * (n : ℝ) ^ (-(11 : ℤ))
              = (n : ℝ) ^ (1 : ℤ) * (n : ℝ) ^ (-(11 : ℤ)) := by rw [zpow_one]
            _ = (n : ℝ) ^ (-(10 : ℤ)) := by rw [← zpow_add₀ hn0]; norm_num
  have hprob_BadD3 : (dfaProb n).prob BadD3 ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
    have hsub : ∀ A, BadD3 A →
        ∃ y ∈ (Finset.univ : Finset (Fin n)),
          treeExcess A y (s2Param n) = 0 ∧
          ((∑ v : Fin n, ∑ z : Fin n,
            rampG (tauParam n) (matPow (matPKilled A (leafSet A y (s2Param n))) (h2Param n) v z)) /
            (n : ℝ)) + 5 / 10000 <
          D3Leaf A y (s2Param n) (h2Param n) (tauParam n) := by
      rintro A ⟨y, hy, hlt⟩
      exact ⟨y, Finset.mem_univ y, (Finset.mem_filter.mp hy).2, hlt⟩
    have hτ_nn : 0 ≤ tauParam n := by unfold tauParam; positivity
    calc (dfaProb n).prob BadD3
        ≤ ∑ y : Fin n, (dfaProb n).prob (fun A =>
            treeExcess A y (s2Param n) = 0 ∧
            ((∑ v : Fin n, ∑ z : Fin n,
              rampG (tauParam n) (matPow (matPKilled A (leafSet A y (s2Param n))) (h2Param n) v z)) /
              (n : ℝ)) + 5 / 10000 <
            D3Leaf A y (s2Param n) (h2Param n) (tauParam n)) :=
          le_trans ((dfaProb n).prob_mono hsub) ((dfaProb n).prob_exists_finset_le _ _)
      _ ≤ ∑ _y : Fin n, (n : ℝ) ^ (-(11 : ℤ)) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          exact hleaf_hoeffding y
            (fun A V v => ∑ z : Fin n, rampG (tauParam n) (matPow (matPKilled A V) (h2Param n) v z))
            (fun A V v => by
              refine ⟨Finset.sum_nonneg (fun z _ =>
                rampG_nonneg hτ_nn (matPow_nonneg (matPKilled_nonneg A V) _ _ _)), ?_⟩
              calc ∑ z : Fin n, rampG (tauParam n) (matPow (matPKilled A V) (h2Param n) v z)
                  ≤ ∑ z : Fin n, matPow (matPKilled A V) (h2Param n) v z :=
                    Finset.sum_le_sum (fun z _ =>
                      rampG_le_self hτ_nn (matPow_nonneg (matPKilled_nonneg A V) _ _ _))
                _ ≤ ∑ z : Fin n, matPow (matP A) (h2Param n) v z :=
                    Finset.sum_le_sum (fun z _ =>
                      matPow_mono (matPKilled_nonneg A V) (matP_nonneg A) (matPKilled_le_matP A V) _ _ _)
                _ = 1 := rowSum_matPow_matP A _ v)
            (fun A₁ A₂ V hagree v => by
              have hK : matPKilled A₁ V = matPKilled A₂ V := by
                funext a b
                by_cases ha : a ∉ V
                · simp only [matPKilled, ha, ↓reduceIte, matP, hagree false a ha, hagree true a ha]
                · simp only [matPKilled, ha, ↓reduceIte]
              rw [hK])
      _ = (n : ℝ) * (n : ℝ) ^ (-(11 : ℤ)) := by simp
      _ = (n : ℝ) ^ (-(10 : ℤ)) := by
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
          calc (n : ℝ) * (n : ℝ) ^ (-(11 : ℤ))
              = (n : ℝ) ^ (1 : ℤ) * (n : ℝ) ^ (-(11 : ℤ)) := by rw [zpow_one]
            _ = (n : ℝ) ^ (-(10 : ℤ)) := by rw [← zpow_add₀ hn0]; norm_num
  -- 2. Deterministic implication: good events → `eventGmix n A χ`.
  have hdet : ∀ p : BinaryDFA n × (Fin n → Bool),
      goodPreimageEvent n (L_max n) (K_pre n) p.1 →
      goodPreimageEvent n (R0Param n) (K0Param n) p.1 →
      eventGL2 n p.1 →
      eventGGtau n p.1 →
      eventGred n p.1 p.2 →
      (sinkVerts p.1).card < 10 →
      ¬ hasSixDisjointTx3 n p.1 →
      ¬ BadBen p.1 →
      ¬ BadD2 p.1 →
      ¬ BadD3 p.1 →
      eventGmix n p.1 p.2 := by
    rintro ⟨A, χ⟩ hpreL hpreR hL2 hGtau hGred hsink hno6 hBen hD2 hD3
    have hB0_card : (excisionB0 A).card ≤ K_Z n := card_excisionB0_le_K_Z hsink hno6 hpreR
    have ht1_bounds := t1Param_add_one_le_L_max hn
    -- Leaf-truncated mixing for every `y ∈ S_star n A`:
    have hleaf_mix : ∀ y ∈ S_star n A,
        ∃ P0 : Fin n → ℝ,
          (∀ z, 0 ≤ P0 z ∧ P0 z ≤ matPow (matP A) (t0Param n) y z) ∧
          (1 - ∑ z : Fin n, P0 z ≤ 45 / 10000) ∧
          (∀ z, P0 z ≤ (1015 / 1000 : ℝ) * muDist A (h2Param n) z + (15 / 1000 : ℝ) / (n : ℝ)) := by
      intro y hy
      have htx : treeExcess A y (s2Param n) = 0 := (Finset.mem_filter.mp hy).2
      set V := leafSet A y (s2Param n)
      have hprops := treeExcess_zero_props A y (s2Param n) hs2_ge1 htx
      refine ⟨P0Leaf A y (s2Param n) (h2Param n) (M_ben n), ?_, ?_, ?_⟩
      · intro z
        refine ⟨Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun c _ => ?_)), ?_⟩
        · dsimp only
          have hc_nn : 0 ≤ if c then alphaTilt else 1 - alphaTilt := by
            cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, alphaTilt_pos.le,
              one_sub_alphaTilt_nonneg]
          by_cases hle : matPow (matP A) (s2Param n) y u * (if c then alphaTilt else 1 - alphaTilt) *
              matPow (matPKilled A (leafSet A y (s2Param n))) (h2Param n) (A c u) z ≤ M_ben n
          · simp only [hle, ↓reduceIte]
            exact mul_nonneg (mul_nonneg (matPow_nonneg (matP_nonneg A) _ _ _) hc_nn)
              (matPow_nonneg (matPKilled_nonneg A (leafSet A y (s2Param n))) _ _ _)
          · simp only [hle, ↓reduceIte]; exact le_rfl
        · -- `P0Leaf ≤ matPow (matP A) (s2 + 1 + h2) y z`:
          have ht0_eq : t0Param n = s2Param n + (1 + h2Param n) := by unfold t0Param; omega
          rw [ht0_eq, matPow_add, matMul]
          have hstep : ∀ u ∈ V, ∑ c : Bool,
              (let w := matPow (matP A) (s2Param n) y u * (if c then alphaTilt else 1 - alphaTilt)
               let t := w * matPow (matPKilled A V) (h2Param n) (A c u) z
               if t ≤ M_ben n then t else 0) ≤
              matPow (matP A) (s2Param n) y u * matPow (matP A) (1 + h2Param n) u z := by
            intro u _
            have h1h : matPow (matP A) (1 + h2Param n) u z =
                (1 - alphaTilt) * matPow (matP A) (h2Param n) (A false u) z +
                alphaTilt * matPow (matP A) (h2Param n) (A true u) z := by
              rw [show 1 + h2Param n = h2Param n + 1 by omega, matPow_succ_left]
              change ∑ v : Fin n, matP A u v * matPow (matP A) (h2Param n) v z = _
              have hterm : ∀ v : Fin n, matP A u v * matPow (matP A) (h2Param n) v z =
                  (if A false u = v then (1 - alphaTilt) * matPow (matP A) (h2Param n) v z else 0) +
                  (if A true u = v then alphaTilt * matPow (matP A) (h2Param n) v z else 0) := by
                intro v; unfold matP; split_ifs <;> ring
              simp_rw [hterm, Finset.sum_add_distrib]
              simp
            rw [h1h, Fintype.sum_bool]
            have hle_c : ∀ c : Bool,
                (let w := matPow (matP A) (s2Param n) y u * (if c then alphaTilt else 1 - alphaTilt)
                 let t := w * matPow (matPKilled A V) (h2Param n) (A c u) z
                 if t ≤ M_ben n then t else 0) ≤
                matPow (matP A) (s2Param n) y u * (if c then alphaTilt else 1 - alphaTilt) *
                  matPow (matP A) (h2Param n) (A c u) z := by
              intro c; dsimp only
              have hc_nn : 0 ≤ if c then alphaTilt else 1 - alphaTilt := by
                cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, alphaTilt_pos.le,
                  one_sub_alphaTilt_nonneg]
              have hnn1 : 0 ≤ matPow (matP A) (s2Param n) y u * (if c then alphaTilt else 1 - alphaTilt) :=
                mul_nonneg (matPow_nonneg (matP_nonneg A) _ _ _) hc_nn
              have hKle := matPow_mono (matPKilled_nonneg A V) (matP_nonneg A) (matPKilled_le_matP A V)
                (h2Param n) (A c u) z
              have hKnn := matPow_nonneg (matPKilled_nonneg A V) (h2Param n) (A c u) z
              by_cases hle : matPow (matP A) (s2Param n) y u * (if c then alphaTilt else 1 - alphaTilt) *
                  matPow (matPKilled A V) (h2Param n) (A c u) z ≤ M_ben n
              · simp only [hle, ↓reduceIte]
                exact mul_le_mul_of_nonneg_left hKle hnn1
              · simp only [hle, ↓reduceIte]
                exact mul_nonneg hnn1 (le_trans hKnn hKle)
            have hf := hle_c false
            have ht := hle_c true
            simp only [Bool.false_eq_true, ↓reduceIte] at hf ht ⊢
            have hdist : matPow (matP A) (s2Param n) y u *
                ((1 - alphaTilt) * matPow (matP A) (h2Param n) (A false u) z +
                  alphaTilt * matPow (matP A) (h2Param n) (A true u) z) =
                matPow (matP A) (s2Param n) y u * (1 - alphaTilt) *
                  matPow (matP A) (h2Param n) (A false u) z +
                matPow (matP A) (s2Param n) y u * alphaTilt *
                  matPow (matP A) (h2Param n) (A true u) z := by ring
            linarith only [hf, ht, hdist]
          calc P0Leaf A y (s2Param n) (h2Param n) (M_ben n) z
              ≤ ∑ u ∈ V, matPow (matP A) (s2Param n) y u * matPow (matP A) (1 + h2Param n) u z :=
                Finset.sum_le_sum hstep
            _ ≤ ∑ u : Fin n, matPow (matP A) (s2Param n) y u * matPow (matP A) (1 + h2Param n) u z :=
                Finset.sum_le_univ_sum_of_nonneg (fun u =>
                  mul_nonneg (matPow_nonneg (matP_nonneg A) _ _ _)
                    (matPow_nonneg (matP_nonneg A) _ _ _))
      · -- `1 - ∑_z P0Leaf ≤ D2Leaf + D3Leaf ≤ 45 / 10000`.
        have hq_le : 1 - ∑ z : Fin n, P0Leaf A y (s2Param n) (h2Param n) (M_ben n) z ≤
            D2Leaf A y (s2Param n) (h2Param n) + D3Leaf A y (s2Param n) (h2Param n) (tauParam n) :=
          one_sub_sum_P0Leaf_le_D2_add_D3 A y (s2Param n) (h2Param n) hs2_ge1 htx
            (M_ben n) (tauParam n) (by unfold tauParam; positivity) (s2_decay_tau_Mben hn)
        have hED2 : (∑ v : Fin n, (1 - rowSum (matPow (matPKilled A V) (h2Param n)) v)) / (n : ℝ) ≤
            25 / 100000 := by
          have h1 : (∑ v : Fin n, (1 - rowSum (matPow (matPKilled A V) (h2Param n)) v)) / (n : ℝ) ≤
              ∑ r ∈ Finset.range (h2Param n), ∑ z ∈ V, muDist A r z := by
            calc (∑ v : Fin n, (1 - rowSum (matPow (matPKilled A V) (h2Param n)) v)) / (n : ℝ)
                ≤ (∑ v : Fin n, ∑ r ∈ Finset.range (h2Param n), ∑ z ∈ V, matPow (matP A) r v z) / (n : ℝ) :=
                  div_le_div_of_nonneg_right
                    (Finset.sum_le_sum (fun v _ => one_sub_rowSum_matPKilled_le A V (h2Param n) v))
                    hn_pos.le
              _ = ∑ r ∈ Finset.range (h2Param n), ∑ z ∈ V, muDist A r z := by
                  rw [Finset.sum_comm, Finset.sum_div]
                  refine Finset.sum_congr rfl (fun r _ => ?_)
                  rw [Finset.sum_comm, Finset.sum_div]
                  rfl
          have h2 : ∀ r ∈ Finset.range (h2Param n),
              ∑ z ∈ V, muDist A r z ≤ Real.sqrt (222 / 100 * (2 : ℝ) ^ (s2Param n) / (n : ℝ)) := by
            intro r hr
            have hr_le : r ≤ t1Param n := le_trans (le_of_lt (Finset.mem_range.mp hr)) ht1_bounds.2
            have hcs : (∑ z ∈ V, muDist A r z) ^ 2 ≤ (V.card : ℝ) * ∑ z ∈ V, muDist A r z ^ 2 := by
              have h := Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ)) (fun z => muDist A r z)
              simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
              exact h
            have hsq : (∑ z ∈ V, muDist A r z) ^ 2 ≤ 222 / 100 * (2 : ℝ) ^ (s2Param n) / (n : ℝ) := by
              have hVc : (V.card : ℝ) = (2 : ℝ) ^ (s2Param n) := by exact_mod_cast hprops.1
              have hl2 := hL2 r hr_le
              have hsum_le : ∑ z ∈ V, muDist A r z ^ 2 ≤ l2NormSq (muDist A r) :=
                Finset.sum_le_univ_sum_of_nonneg (fun z => sq_nonneg _)
              calc (∑ z ∈ V, muDist A r z) ^ 2
                  ≤ (2 : ℝ) ^ (s2Param n) * l2NormSq (muDist A r) := by
                    rw [← hVc]; exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
                _ = ((n : ℝ) * l2NormSq (muDist A r)) * (2 : ℝ) ^ (s2Param n) / (n : ℝ) := by
                    field_simp
                _ ≤ 222 / 100 * (2 : ℝ) ^ (s2Param n) / (n : ℝ) := by gcongr
            exact Real.le_sqrt_of_sq_le hsq
          calc (∑ v : Fin n, (1 - rowSum (matPow (matPKilled A V) (h2Param n)) v)) / (n : ℝ)
              ≤ ∑ r ∈ Finset.range (h2Param n), ∑ z ∈ V, muDist A r z := h1
            _ ≤ ∑ _r ∈ Finset.range (h2Param n), Real.sqrt (222 / 100 * (2 : ℝ) ^ (s2Param n) / (n : ℝ)) :=
                Finset.sum_le_sum h2
            _ = (h2Param n : ℝ) * Real.sqrt (222 / 100 * (2 : ℝ) ^ (s2Param n) / (n : ℝ)) := by simp
            _ ≤ 25 / 100000 := s2_D2_expect_bound hn
        have hED3 : (∑ v : Fin n, ∑ z : Fin n,
            rampG (tauParam n) (matPow (matPKilled A V) (h2Param n) v z)) / (n : ℝ) ≤ 32 / 10000 := by
          calc (∑ v : Fin n, ∑ z : Fin n,
                  rampG (tauParam n) (matPow (matPKilled A V) (h2Param n) v z)) / (n : ℝ)
              ≤ heavyMassG A (tauParam n) (h2Param n) := by
                unfold heavyMassG
                refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ =>
                  Finset.sum_le_sum (fun z _ => rampG_mono (by unfold tauParam; positivity)
                    (matPow_mono (matPKilled_nonneg A V) (matP_nonneg A) (matPKilled_le_matP A V) _ _ _))))
                  hn_pos.le
            _ ≤ 32 / 10000 := hGtau
        have hD2_le : D2Leaf A y (s2Param n) (h2Param n) ≤ 75 / 100000 := by
          by_contra hgt; push Not at hgt
          exact hD2 ⟨y, hy, by linarith⟩
        have hD3_le : D3Leaf A y (s2Param n) (h2Param n) (tauParam n) ≤ 37 / 10000 := by
          by_contra hgt; push Not at hgt
          exact hD3 ⟨y, hy, by linarith⟩
        linarith
      · intro z
        have hBen_y : P0Leaf A y (s2Param n) (h2Param n) (M_ben n) z ≤
            (1015 / 1000 : ℝ) * barMuV A V (h2Param n) z + (15 / 1000 : ℝ) / (n : ℝ) := by
          by_contra hgt; push Not at hgt
          exact hBen ⟨y, hy, z, hgt⟩
        have hbar_le := barMuV_le_muDist A V (h2Param n) z
        linarith
    -- Deduce TV mixing `≤ 101 / 1000` for every `x ∉ B₀`:
    have hmix_off_B0 : ∀ x : Fin n, x ∉ excisionB0 A →
        tvDist (fun z => matPow (matP A) (tStar n) x z) (muDist A (h2Param n)) ≤ 101 / 1000 := by
      have hleaf_tv : ∀ y ∈ S_star n A,
          tvDist (fun z => matPow (matP A) (t0Param n) y z) (muDist A (h2Param n)) ≤ 345 / 10000 := by
        intro y hy
        rcases hleaf_mix y hy with ⟨P0, hP0_le, hq, hP0_ub⟩
        -- `tvDist p μ = ∑_z max (p z - μ z) 0` since `∑ p = ∑ μ = 1`.
        have htv_eq : tvDist (fun z => matPow (matP A) (t0Param n) y z) (muDist A (h2Param n)) =
            ∑ z : Fin n, max (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z) 0 := by
          unfold tvDist
          have hsum0 : ∑ z : Fin n, (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z) = 0 := by
            rw [Finset.sum_sub_distrib, show ∑ z, matPow (matP A) (t0Param n) y z =
              rowSum (matPow (matP A) (t0Param n)) y from rfl, rowSum_matPow_matP, sum_muDist, sub_self]
          have h2 : ∑ z : Fin n, |matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z| =
              2 * ∑ z : Fin n, max (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z) 0 -
                ∑ z : Fin n, (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rcases le_total 0 (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z) with h | h
            · rw [abs_of_nonneg h, max_eq_left h]; ring
            · rw [abs_of_nonpos h, max_eq_right h]; ring
          linarith
        rw [htv_eq]
        have hpt : ∀ z : Fin n,
            max (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z) 0 ≤
              (matPow (matP A) (t0Param n) y z - P0 z) +
              ((15 / 1000 : ℝ) * muDist A (h2Param n) z + (15 / 1000 : ℝ) / (n : ℝ)) := by
          intro z
          have h1 := (hP0_le z).2
          have h2 := hP0_ub z
          have h3 := muDist_nonneg A (h2Param n) z
          apply max_le <;> linarith [show 0 ≤ (15 / 1000 : ℝ) / (n : ℝ) by positivity]
        calc ∑ z : Fin n, max (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z) 0
            ≤ ∑ z : Fin n, ((matPow (matP A) (t0Param n) y z - P0 z) +
                ((15 / 1000 : ℝ) * muDist A (h2Param n) z + (15 / 1000 : ℝ) / (n : ℝ))) :=
              Finset.sum_le_sum (fun z _ => hpt z)
          _ = (1 - ∑ z : Fin n, P0 z) + (15 / 1000 : ℝ) + (15 / 1000 : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                show ∑ z, matPow (matP A) (t0Param n) y z = rowSum (matPow (matP A) (t0Param n)) y from rfl,
                rowSum_matPow_matP, ← Finset.mul_sum, sum_muDist, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
              field_simp; ring
          _ ≤ 345 / 10000 := by linarith
      intro x hx
      have hts_eq : tStar n = s1Param + t0Param n := by unfold tStar t0Param R0Param; omega
      have hconv : tvDist (fun z => matPow (matP A) (tStar n) x z) (muDist A (h2Param n)) ≤
          ∑ y : Fin n, matPow (matP A) s1Param x y *
            tvDist (fun z => matPow (matP A) (t0Param n) y z) (muDist A (h2Param n)) := by
        unfold tvDist
        rw [hts_eq]
        have hdiff : ∀ z : Fin n,
            matPow (matP A) (s1Param + t0Param n) x z - muDist A (h2Param n) z =
            ∑ y : Fin n, matPow (matP A) s1Param x y *
              (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z) := by
          intro z
          rw [matPow_add]
          change (∑ y : Fin n, matPow (matP A) s1Param x y * matPow (matP A) (t0Param n) y z) -
              muDist A (h2Param n) z = _
          have h1 : muDist A (h2Param n) z =
              ∑ y : Fin n, matPow (matP A) s1Param x y * muDist A (h2Param n) z := by
            rw [← Finset.sum_mul, show ∑ y, matPow (matP A) s1Param x y =
              rowSum (matPow (matP A) s1Param) x from rfl, rowSum_matPow_matP, one_mul]
          conv_lhs => rw [h1]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun y _ => by ring)
        calc (∑ z : Fin n, |matPow (matP A) (s1Param + t0Param n) x z - muDist A (h2Param n) z|) / 2
            = (∑ z : Fin n, |∑ y : Fin n, matPow (matP A) s1Param x y *
                (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z)|) / 2 := by
              congr 1; exact Finset.sum_congr rfl (fun z _ => by rw [hdiff z])
          _ ≤ (∑ z : Fin n, ∑ y : Fin n, |matPow (matP A) s1Param x y *
                (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z)|) / 2 :=
              div_le_div_of_nonneg_right
                (Finset.sum_le_sum (fun z _ => Finset.abs_sum_le_sum_abs _ _)) (by norm_num)
          _ = ∑ y : Fin n, matPow (matP A) s1Param x y *
                ((∑ z : Fin n, |matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z|) / 2) := by
              rw [Finset.sum_comm, Finset.sum_div]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              have hnn := matPow_nonneg (matP_nonneg A) s1Param x y
              have h1 : ∀ z, |matPow (matP A) s1Param x y *
                  (matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z)| =
                  matPow (matP A) s1Param x y * |matPow (matP A) (t0Param n) y z - muDist A (h2Param n) z| :=
                fun z => by rw [abs_mul, abs_of_nonneg hnn]
              simp_rw [h1, ← Finset.mul_sum]; ring
      calc tvDist (fun z => matPow (matP A) (tStar n) x z) (muDist A (h2Param n))
          ≤ ∑ y : Fin n, matPow (matP A) s1Param x y *
              tvDist (fun z => matPow (matP A) (t0Param n) y z) (muDist A (h2Param n)) := hconv
        _ = (∑ y ∈ S_star n A, matPow (matP A) s1Param x y *
              tvDist (fun z => matPow (matP A) (t0Param n) y z) (muDist A (h2Param n))) +
            (∑ y ∈ (S_star n A)ᶜ, matPow (matP A) s1Param x y *
              tvDist (fun z => matPow (matP A) (t0Param n) y z) (muDist A (h2Param n))) :=
            (Finset.sum_add_sum_compl (S_star n A) _).symm
        _ ≤ (∑ y ∈ S_star n A, matPow (matP A) s1Param x y * (345 / 10000 : ℝ)) +
            (∑ y ∈ (S_star n A)ᶜ, matPow (matP A) s1Param x y * 1) := by
            refine add_le_add
              (Finset.sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left (hleaf_tv y hy)
                (matPow_nonneg (matP_nonneg A) _ _ _)))
              (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                (tvDist_le_one (matPow_nonneg (matP_nonneg A) _ y) (muDist_nonneg A _)
                  (rowSum_matPow_matP A _ y) (sum_muDist A _))
                (matPow_nonneg (matP_nonneg A) _ _ _)))
        _ ≤ (345 / 10000 : ℝ) + 66 / 1000 := by
            have h1 : ∑ y ∈ S_star n A, matPow (matP A) s1Param x y * (345 / 10000 : ℝ) ≤
                345 / 10000 := by
              rw [← Finset.sum_mul]
              have hle1 : ∑ y ∈ S_star n A, matPow (matP A) s1Param x y ≤ 1 := by
                calc ∑ y ∈ S_star n A, matPow (matP A) s1Param x y
                    ≤ ∑ y : Fin n, matPow (matP A) s1Param x y :=
                      Finset.sum_le_univ_sum_of_nonneg (fun y => matPow_nonneg (matP_nonneg A) _ _ _)
                  _ = 1 := rowSum_matPow_matP A s1Param x
              linarith
            have h2 : ∑ y ∈ (S_star n A)ᶜ, matPow (matP A) s1Param x y * 1 ≤ 66 / 1000 := by
              simp_rw [mul_one]; exact tx_le_two_escape_off_B0 A x hx
            linarith
        _ ≤ 101 / 1000 := by norm_num
    -- Deduce Dobrushin bound & Pad escape:
    have hKpre_pos : 1 ≤ K_pre n := by
      unfold K_pre
      refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hdob := dobrushin_iter_bound hKpre_pos hpreL hB0_card hmix_off_B0 ht1_bounds.1
    have hstat : ((L_max n : ℝ) + 1) * tvDist (muDist A (t1Param n)) (muDist A (t1Param n + 1)) ≤
        2 / 1000000 :=
      le_trans (mul_le_mul_of_nonneg_left hdob (by positivity)) (dobrushin_tail_bound hn)
    exact ⟨hB0_card, hmix_off_B0, hstat, pad_escape_of_leaf_mixing hL2 hGred ht1_bounds.2 hleaf_mix⟩
  -- 3. Union bound on `P.prob (fun p => ¬ eventGmix n p.1 p.2)`.
  have hconc := lemma5_1_concentration n hn
  have hprob_total : P.prob (fun p => ¬ eventGmix n p.1 p.2) ≤
      9 * (n : ℝ) ^ (-(10 : ℤ)) + (n : ℝ) ^ (-(6 : ℤ)) := by
    have hsub : ∀ p : BinaryDFA n × (Fin n → Bool), ¬ eventGmix n p.1 p.2 →
        (¬ goodPreimageEvent n (L_max n) (K_pre n) p.1) ∨
        (¬ goodPreimageEvent n (R0Param n) (K0Param n) p.1) ∨
        (goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGL2 n p.1) ∨
        (goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGGtau n p.1) ∨
        (goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGred n p.1 p.2) ∨
        (10 ≤ (sinkVerts p.1).card) ∨
        (hasSixDisjointTx3 n p.1) ∨
        (BadBen p.1) ∨
        (BadD2 p.1) ∨
        (BadD3 p.1) := by
      intro p hng
      by_contra h
      push Not at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact hng (hdet p h1 h2 (h3 h1) (h4 h1) (h5 h1) h6 h7 h8 h9 h10)
    have h1 : P.prob (fun p => ¬ goodPreimageEvent n (L_max n) (K_pre n) p.1) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
      rw [show P.prob (fun p => ¬ goodPreimageEvent n (L_max n) (K_pre n) p.1) =
        (dfaProb n).prob (fun A => ¬ goodPreimageEvent n (L_max n) (K_pre n) A) from
        dfaColorProb_prob_dfa (fun A => ¬ goodPreimageEvent n (L_max n) (K_pre n) A)]
      exact prob_not_G_pre_Lmax n hn2
    have h2 : P.prob (fun p => ¬ goodPreimageEvent n (R0Param n) (K0Param n) p.1) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
      rw [show P.prob (fun p => ¬ goodPreimageEvent n (R0Param n) (K0Param n) p.1) =
        (dfaProb n).prob (fun A => ¬ goodPreimageEvent n (R0Param n) (K0Param n) A) from
        dfaColorProb_prob_dfa (fun A => ¬ goodPreimageEvent n (R0Param n) (K0Param n) A)]
      exact le_trans (prob_not_G_pre_R0 n hn2) (zpow_le_zpow_right₀ hn_ge1 (by norm_num))
    have h6 : P.prob (fun p => 10 ≤ (sinkVerts p.1).card) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
      rw [show P.prob (fun p => 10 ≤ (sinkVerts p.1).card) =
        (dfaProb n).prob (fun A => 10 ≤ (sinkVerts A).card) from
        dfaColorProb_prob_dfa (fun A => 10 ≤ (sinkVerts A).card)]
      exact prob_sinkVerts_ge_10 n
    have h7 : P.prob (fun p => hasSixDisjointTx3 n p.1) ≤ (n : ℝ) ^ (-(6 : ℤ)) := by
      change (dfaColorProb n thetaBlue _ _).prob _ ≤ _
      rw [dfaColorProb_prob_dfa]
      calc (dfaProb n).prob (hasSixDisjointTx3 n)
          ≤ (2 : ℝ) ^ (36 * (R0Param n + 1)) / (n : ℝ) ^ 12 := prob_hasSixDisjointTx3_le n
        _ = ((2 : ℝ) ^ (6 * (R0Param n + 1))) ^ 6 / (n : ℝ) ^ 12 := by
            rw [← pow_mul, show 6 * (R0Param n + 1) * 6 = 36 * (R0Param n + 1) by ring]
        _ ≤ (n : ℝ) ^ 6 / (n : ℝ) ^ 12 := by gcongr; exact two_pow_six_R0_le_n hn
        _ = (n : ℝ) ^ (-(6 : ℤ)) := by
            have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
            rw [zpow_neg, show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast]
            field_simp
    have h8 : P.prob (fun p => BadBen p.1) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
      change (dfaColorProb n thetaBlue _ _).prob _ ≤ _
      rw [dfaColorProb_prob_dfa]; exact hprob_BadBen
    have h9 : P.prob (fun p => BadD2 p.1) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
      change (dfaColorProb n thetaBlue _ _).prob _ ≤ _
      rw [dfaColorProb_prob_dfa]; exact hprob_BadD2
    have h10 : P.prob (fun p => BadD3 p.1) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
      change (dfaColorProb n thetaBlue _ _).prob _ ≤ _
      rw [dfaColorProb_prob_dfa]; exact hprob_BadD3
    let E1 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => ¬ goodPreimageEvent n (L_max n) (K_pre n) p.1
    let E2 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => ¬ goodPreimageEvent n (R0Param n) (K0Param n) p.1
    let E3 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGL2 n p.1
    let E4 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGGtau n p.1
    let E5 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ eventGred n p.1 p.2
    let E6 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => 10 ≤ (sinkVerts p.1).card
    let E7 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => hasSixDisjointTx3 n p.1
    let E8 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => BadBen p.1
    let E9 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => BadD2 p.1
    let E10 : BinaryDFA n × (Fin n → Bool) → Prop := fun p => BadD3 p.1
    have hub : P.prob (fun p => ¬ eventGmix n p.1 p.2) ≤
        P.prob (fun p => E1 p ∨ E2 p ∨ E3 p ∨ E4 p ∨ E5 p ∨ E6 p ∨ E7 p ∨ E8 p ∨ E9 p ∨ E10 p) :=
      P.prob_mono hsub
    have u1 := P.prob_or_le E1 (fun p => E2 p ∨ E3 p ∨ E4 p ∨ E5 p ∨ E6 p ∨ E7 p ∨ E8 p ∨ E9 p ∨ E10 p)
    have u2 := P.prob_or_le E2 (fun p => E3 p ∨ E4 p ∨ E5 p ∨ E6 p ∨ E7 p ∨ E8 p ∨ E9 p ∨ E10 p)
    have u3 := P.prob_or_le E3 (fun p => E4 p ∨ E5 p ∨ E6 p ∨ E7 p ∨ E8 p ∨ E9 p ∨ E10 p)
    have u4 := P.prob_or_le E4 (fun p => E5 p ∨ E6 p ∨ E7 p ∨ E8 p ∨ E9 p ∨ E10 p)
    have u5 := P.prob_or_le E5 (fun p => E6 p ∨ E7 p ∨ E8 p ∨ E9 p ∨ E10 p)
    have u6 := P.prob_or_le E6 (fun p => E7 p ∨ E8 p ∨ E9 p ∨ E10 p)
    have u7 := P.prob_or_le E7 (fun p => E8 p ∨ E9 p ∨ E10 p)
    have u8 := P.prob_or_le E8 (fun p => E9 p ∨ E10 p)
    have u9 := P.prob_or_le E9 E10
    linarith only [hub, u1, u2, u3, u4, u5, u6, u7, u8, u9, h1, h2, hconc.1, hconc.2.1, hconc.2.2.1,
      h6, h7, h8, h9, h10]
  -- 4. Final scaling: `((L_max + 1) / (3e-6)) * (9 n^{-10} + n^{-6}) ≤ n^{-9/2}`.
  have h10_le : 9 * (n : ℝ) ^ (-(10 : ℤ)) + (n : ℝ) ^ (-(6 : ℤ)) ≤ 10 * (n : ℝ) ^ (-(6 : ℤ)) := by
    have : (n : ℝ) ^ (-(10 : ℤ)) ≤ (n : ℝ) ^ (-(6 : ℤ)) := zpow_le_zpow_right₀ hn_ge1 (by norm_num)
    linarith
  have hL_le := (L_max_add_one_le_rpow hn).2
  have hconst : (10 / (3 / 1000000 : ℝ)) ≤ (n : ℝ) ^ ((13 : ℝ) / 10) := by
    calc (10 / (3 / 1000000 : ℝ)) ≤ (2 : ℝ) ^ (22 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (500 * ((13 : ℝ) / 10)) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (n : ℝ) ^ ((13 : ℝ) / 10) := two_pow_le_rpow_n hn (by norm_num)
  calc (((L_max n : ℝ) + 1) / (3 / 1000000 : ℝ)) * P.prob (fun p => ¬ eventGmix n p.1 p.2)
      ≤ (((L_max n : ℝ) + 1) / (3 / 1000000 : ℝ)) * (10 * (n : ℝ) ^ (-(6 : ℤ))) :=
        mul_le_mul_of_nonneg_left (le_trans hprob_total h10_le) (by positivity)
    _ = (10 / (3 / 1000000 : ℝ)) * ((L_max n : ℝ) + 1) * (n : ℝ) ^ (-(6 : ℤ)) := by ring
    _ ≤ (n : ℝ) ^ ((13 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ (-(6 : ℤ)) := by gcongr
    _ = (n : ℝ) ^ (-(9 : ℝ) / 2) := by
        rw [← Real.rpow_intCast, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; norm_num

/-! ## Theorem 5.3: Deferred-Decisions Reveal Filtration & Chronological-Bernstein Resolvent -/

/-- The blue observation `G_blue(A, χ)` revealing `δ_a`, `χ`, and `δ_b` restricted to Blue states. -/
def blueObs {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) :
    (Fin n → Fin n) × (Fin n → Bool) × (Fin n → Option (Fin n)) :=
  (A false, χ, fun v => if χ v then some (A true v) else none)

/-- A finite deferred-decisions reveal schedule of horizon `L_tot` on a space
`Ω = BinaryDFA n × (Fin n → Bool) × Ω_aux`: `G_blue` is measurable in `π 0`, the revealed Red
sets `U_rev t ⊆ R` are nested and adapted, and every newly queried batch `U_rev (t+1) \ U_rev t`
is determined strictly before inspecting `δ_b` on it. -/
structure DeferredRevealSchedule (n L_tot : ℕ) (Ω_aux : Type*) [Fintype Ω_aux] where
  auxProb : FinProb Ω_aux
  β : Fin (L_tot + 1) → Type
  obs : ∀ t : Fin (L_tot + 1), (BinaryDFA n × (Fin n → Bool) × Ω_aux) → β t
  refining : ∀ (t : Fin L_tot) (ω₁ ω₂),
    obs t.succ ω₁ = obs t.succ ω₂ → obs t.castSucc ω₁ = obs t.castSucc ω₂
  blue_meas : ∀ ω₁ ω₂,
    obs 0 ω₁ = obs 0 ω₂ → blueObs ω₁.1 ω₁.2.1 = blueObs ω₂.1 ω₂.2.1
  U_rev : Fin (L_tot + 1) → (BinaryDFA n × (Fin n → Bool) × Ω_aux) → Finset (Fin n)
  U_rev_red : ∀ t ω, ∀ u ∈ U_rev t ω, ω.2.1 u = false
  U_rev_mono : ∀ (t : Fin L_tot) ω, U_rev t.castSucc ω ⊆ U_rev t.succ ω
  U_rev_adapted : ∀ t ω₁ ω₂, obs t ω₁ = obs t ω₂ → U_rev t ω₁ = U_rev t ω₂
  unrevealed_indep : ∀ t ω₁ ω₂,
    ω₁.1 false = ω₂.1 false → ω₁.2.1 = ω₂.2.1 → ω₁.2.2 = ω₂.2.2 →
    (∀ v, (ω₁.2.1 v = true ∨ v ∈ U_rev t ω₁) → ω₁.1 true v = ω₂.1 true v) →
    obs t ω₁ = obs t ω₂
  revealed_meas : ∀ (t : Fin (L_tot + 1)) (ω₁ ω₂),
    obs t ω₁ = obs t ω₂ → ∀ u ∈ U_rev t ω₁, ω₁.1 true u = ω₂.1 true u

/-- Joint probability measure of `(A, χ, ω_aux)` for a deferred-decisions schedule. -/
noncomputable def DeferredRevealSchedule.jointProb {n L_tot : ℕ} [NeZero n]
    {Ω_aux : Type*} [Fintype Ω_aux] (S : DeferredRevealSchedule n L_tot Ω_aux) :
    FinProb (BinaryDFA n × (Fin n → Bool) × Ω_aux) :=
  let Pbase := dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])
  (Pbase.prod S.auxProb).mapEquiv
    { toFun := fun ((A, χ), a) => (A, χ, a)
      invFun := fun (A, χ, a) => ((A, χ), a)
      left_inv := fun ((_, _), _) => rfl
      right_inv := fun (_, _, _) => rfl }

/-- The `L`-independent `F_t`-measurable resolvent event `G_res(t)` (Theorem 5.3). -/
noncomputable def eventGres {n L_tot : ℕ} [NeZero n] {Ω_aux : Type*} [Fintype Ω_aux]
    (S : DeferredRevealSchedule n L_tot Ω_aux) (ε : ℝ) (t : Fin (L_tot + 1))
    (ω : BinaryDFA n × (Fin n → Bool) × Ω_aux) : Prop :=
  let P := S.jointProb
  let π := S.obs t
  P.condExpect π (fun ω' => max ((n : ℝ) * l2NormSq (muDist ω'.1 (t1Param n)) - 222 / 100) 0) ω ≤
    5 / 100 ∧
  P.condExpect π (fun ω' =>
    max ((247 / 1000 : ℝ) -
      ∑ v ∈ Finset.univ.filter (fun v => ω'.2.1 v = false), muDist ω'.1 (t1Param n) v) 0) ω ≤
    4 / 1000 ∧
  P.condExpect π (fun ω' => max (returnMassH ω'.1 (t1Param n) - 2 / 1000) 0) ω ≤
    2 / 1000 ∧
  P.condExpect π (fun ω' =>
    max ((((L_max n : ℝ) + 1) *
      tvDist (muDist ω'.1 (t1Param n)) (muDist ω'.1 (t1Param n + 1))) - 2 / 1000000) 0) ω ≤
    3 / 1000000 ∧
  (((S.U_rev t ω).card : ℝ) ≤ ε * (n : ℝ) →
    (∑ u ∈ S.U_rev t ω, psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) ^ 2) / (n : ℝ) ≤ 144 * ε)

/-! ## Private Helpers for Theorem 5.3(1): Marginals, Minkowski & Disjoint-Cylinder Tilting -/

private lemma jointProb_prob_base {n L_tot : ℕ} [NeZero n]
    {Ω_aux : Type*} [Fintype Ω_aux] (S : DeferredRevealSchedule n L_tot Ω_aux)
    (E : BinaryDFA n × (Fin n → Bool) → Prop) :
    S.jointProb.prob (fun ω => E (ω.1, ω.2.1)) =
      (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).prob E := by
  classical
  let Pbase := dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])
  rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
  change ∑ ω : BinaryDFA n × (Fin n → Bool) × Ω_aux,
      (Pbase.weight (ω.1, ω.2.1) * S.auxProb.weight ω.2.2) *
        (if E (ω.1, ω.2.1) then (1 : ℝ) else 0) =
    ∑ p : BinaryDFA n × (Fin n → Bool), Pbase.weight p * (if E p then (1 : ℝ) else 0)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun χ _ => ?_))
  have hfac : ∀ a : Ω_aux,
      Pbase.weight (A, χ) * S.auxProb.weight a * (if E (A, χ) then (1 : ℝ) else 0) =
      (Pbase.weight (A, χ) * (if E (A, χ) then (1 : ℝ) else 0)) * S.auxProb.weight a :=
    fun a => by ring
  simp_rw [hfac, ← Finset.mul_sum, S.auxProb.sum_one, mul_one]

private lemma prob_not_of_pre_and_cond {n : ℕ} [NeZero n] (hn : N0 ≤ n)
    (E : BinaryDFA n × (Fin n → Bool) → Prop)
    (hcond : (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).prob
      (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ E p) ≤ (n : ℝ) ^ (-(10 : ℤ))) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).prob
      (fun p => ¬ E p) ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := by
  let Pbase := dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])
  have hn2 : 2 ≤ n := le_trans (by unfold N0; exact le_self_pow₀ (by norm_num) (by norm_num)) hn
  have hpre : Pbase.prob (fun p => ¬ goodPreimageEvent n (L_max n) (K_pre n) p.1) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
    rw [dfaColorProb_prob_dfa (fun A => ¬ goodPreimageEvent n (L_max n) (K_pre n) A)]
    exact prob_not_G_pre_Lmax n hn2
  have hsub : ∀ p : BinaryDFA n × (Fin n → Bool),
      ¬ E p → (¬ goodPreimageEvent n (L_max n) (K_pre n) p.1) ∨
        (goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ E p) := fun p h => by
    by_cases hp : goodPreimageEvent n (L_max n) (K_pre n) p.1
    · exact Or.inr ⟨hp, h⟩
    · exact Or.inl hp
  calc Pbase.prob (fun p => ¬ E p)
      ≤ Pbase.prob (fun p => (¬ goodPreimageEvent n (L_max n) (K_pre n) p.1) ∨
          (goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ E p)) :=
        Pbase.prob_mono hsub
    _ ≤ Pbase.prob (fun p => ¬ goodPreimageEvent n (L_max n) (K_pre n) p.1) +
        Pbase.prob (fun p => goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧ ¬ E p) :=
        Pbase.prob_or_le _ _
    _ ≤ (n : ℝ) ^ (-(10 : ℤ)) + (n : ℝ) ^ (-(10 : ℤ)) := add_le_add hpre hcond
    _ = 2 * (n : ℝ) ^ (-(10 : ℤ)) := by ring

private lemma expect_le_mul_prob_of_zero_on {Ω : Type*} [Fintype Ω] (P : FinProb Ω)
    {X : Ω → ℝ} {E : Ω → Prop} {M : ℝ}
    (hX_le : ∀ ω, X ω ≤ M) (hX_zero : ∀ ω, E ω → X ω ≤ 0) :
    P.expect X ≤ M * P.prob (fun ω => ¬ E ω) := by
  classical
  rw [FinProb.prob_eq_expect_indicator, ← FinProb.expect_const_mul]
  refine P.expect_mono (fun ω => ?_)
  by_cases hE : E ω
  · simp only [hE, not_true_eq_false, ↓reduceIte, mul_zero]
    exact hX_zero ω hE
  · simp only [hE, not_false_eq_true, ↓reduceIte, mul_one]
    exact hX_le ω

private lemma sum_psiB_sq_div_n_le_of_eventEZ2 {n : ℕ} [NeZero n]
    {A : BinaryDFA n} {χ : Fin n → Bool} (hEZ2 : eventEZ2 n A χ) :
    (∑ x : Fin n, psiB A χ (L_max n) x ^ 2) / (n : ℝ) ≤ 135 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let R := Finset.range (L_max n + 1)
  let f : ℕ → Fin n → ℝ := fun d x => rowSum (matPow (matMB A χ) d) x
  have hf_nn : ∀ d x, 0 ≤ f d x := fun d x =>
    rowSum_nonneg (matPow_nonneg (matMB_nonneg A χ) d) x
  have hcs : ∀ d₁ d₂ : ℕ,
      (∑ x : Fin n, f d₁ x * f d₂ x) / (n : ℝ) ≤
        Real.sqrt (Z_d2 A χ d₁) * Real.sqrt (Z_d2 A χ d₂) := by
    intro d₁ d₂
    have h1 : (∑ x : Fin n, f d₁ x * f d₂ x) ^ 2 ≤
        (∑ x : Fin n, f d₁ x ^ 2) * (∑ x : Fin n, f d₂ x ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f d₁) (f d₂)
    have h2 : ((∑ x : Fin n, f d₁ x * f d₂ x) / (n : ℝ)) ^ 2 ≤
        Z_d2 A χ d₁ * Z_d2 A χ d₂ := by
      unfold Z_d2
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hZ1 : 0 ≤ Z_d2 A χ d₁ :=
      div_nonneg (Finset.sum_nonneg (fun x _ => sq_nonneg _)) (le_of_lt hn_pos)
    have hZ2 : 0 ≤ Z_d2 A χ d₂ :=
      div_nonneg (Finset.sum_nonneg (fun x _ => sq_nonneg _)) (le_of_lt hn_pos)
    rw [← Real.sqrt_mul hZ1]
    exact Real.le_sqrt_of_sq_le h2
  have hexp : (∑ x : Fin n, psiB A χ (L_max n) x ^ 2) / (n : ℝ) =
      ∑ d₁ ∈ R, ∑ d₂ ∈ R, (∑ x : Fin n, f d₁ x * f d₂ x) / (n : ℝ) := by
    have hsq : ∀ x : Fin n, psiB A χ (L_max n) x ^ 2 =
        ∑ d₁ ∈ R, ∑ d₂ ∈ R, f d₁ x * f d₂ x := fun x => by
      simp only [psiB, R, f, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := R)]
    simp only [Finset.sum_div]
  have hle : (∑ x : Fin n, psiB A χ (L_max n) x ^ 2) / (n : ℝ) ≤
      (∑ d ∈ R, Real.sqrt (Z_d2 A χ d)) ^ 2 := by
    rw [hexp, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun d₁ _ => Finset.sum_le_sum (fun d₂ _ => hcs d₁ d₂))
  have hsum_nn : 0 ≤ ∑ d ∈ R, Real.sqrt (Z_d2 A χ d) :=
    Finset.sum_nonneg (fun d _ => Real.sqrt_nonneg _)
  have hsum_lt : ∑ d ∈ R, Real.sqrt (Z_d2 A χ d) ≤ 116 / 10 := le_of_lt hEZ2.1
  calc (∑ x : Fin n, psiB A χ (L_max n) x ^ 2) / (n : ℝ)
      ≤ (∑ d ∈ R, Real.sqrt (Z_d2 A χ d)) ^ 2 := hle
    _ ≤ (116 / 10 : ℝ) ^ 2 := by nlinarith
    _ ≤ 135 := by norm_num

private lemma exp_le_one_add_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu0]; exact hu1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add] at hb
  have h1 := (abs_le.mp hb).2
  rw [abs_of_nonneg hu0] at h1
  have : ((2 : ℕ) + 1 : ℝ) / ((2 * 1 : ℕ) * (2 : ℕ) : ℝ) = 3 / 4 := by norm_num
  have hsq : 0 ≤ u ^ 2 := sq_nonneg u
  linarith [show u ^ 2 * (((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ))) ≤ u ^ 2 by
    have : (((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ))) = 3 / 4 := by norm_num
    rw [this]; nlinarith]

/-- Disjoint-cylinder exponential tilting bound on uniform product spaces `(ι → Fin n)`. -/
private lemma disjoint_cylinder_tilt_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} [NeZero n]
    (g : Fin n → ℝ) (hg : ∀ y, 0 ≤ g y)
    {lam Z_ub c : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hZ_le : (∑ y : Fin n, Real.exp (lam * g y)) / (n : ℝ) ≤ Z_ub)
    (E : (ι → Fin n) → Prop) (U : (ι → Fin n) → Finset ι)
    (hCyl : ∀ f, E f → ∀ f', (∀ u ∈ U f, f' u = f u) → E f' ∧ U f' = U f)
    (hBound : ∀ f, E f →
      c ≤ Real.exp (lam * ∑ u ∈ U f, g (f u)) / Z_ub ^ (U f).card) :
    (FinProb.pi (fun _ : ι => FinProb.uniform (Ω := Fin n))).prob E ≤ c⁻¹ := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let Z : ℝ := (∑ y : Fin n, Real.exp (lam * g y)) / (n : ℝ)
  have hZ_ge1 : 1 ≤ Z := by
    have hsum : (n : ℝ) ≤ ∑ y : Fin n, Real.exp (lam * g y) := by
      have hcard : (∑ _y : Fin n, (1 : ℝ)) = (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← hcard]
      exact Finset.sum_le_sum (fun y _ => Real.one_le_exp (mul_nonneg (le_of_lt hlam) (hg y)))
    exact (one_le_div hn_pos).mpr hsum
  have hZ_pos : 0 < Z := lt_of_lt_of_le one_pos hZ_ge1
  let qDist : FinProb (Fin n) :=
    { weight := fun y => Real.exp (lam * g y) / ((n : ℝ) * Z)
      nonneg := fun y => div_nonneg (Real.exp_nonneg _) (by positivity)
      sum_one := by
        rw [← Finset.sum_div]
        have hnum : ∑ y : Fin n, Real.exp (lam * g y) = (n : ℝ) * Z := by
          dsimp [Z]; field_simp [ne_of_gt hn_pos]
        rw [hnum, div_self (mul_ne_zero (ne_of_gt hn_pos) (ne_of_gt hZ_pos))] }
  let P := FinProb.pi (fun _ : ι => FinProb.uniform (Ω := Fin n))
  let Q := FinProb.pi (fun _ : ι => qDist)
  -- Group `E` by non-dependent fiber `φ f = (U f, fun i => if i ∈ U f then some (f i) else none)`
  let φ : (ι → Fin n) → Finset ι × (ι → Option (Fin n)) :=
    fun f => (U f, fun i => if i ∈ U f then some (f i) else none)
  have hfiber_le : ∀ k ∈ (Finset.univ.filter E).image φ,
      ∑ f ∈ (Finset.univ.filter E).filter (fun f => φ f = k), P.weight f ≤
        c⁻¹ * ∑ f ∈ (Finset.univ.filter E).filter (fun f => φ f = k), Q.weight f := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨f₀, hf₀E, rfl⟩
    have hE₀ : E f₀ := (Finset.mem_filter.mp hf₀E).2
    let s : Finset ι := U f₀
    have hF_eq : (Finset.univ.filter E).filter (fun f => φ f = φ f₀) =
        Finset.univ.filter (fun f : ι → Fin n => ∀ u ∈ s, f u = f₀ u) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hφ⟩ u hu
        have hUeq : U f = s := congrArg Prod.fst hφ
        have hfun := congrFun (congrArg Prod.snd hφ) u
        dsimp [φ] at hfun
        rw [hUeq, if_pos hu, if_pos hu] at hfun
        exact Option.some.inj hfun
      · intro hag
        have ⟨hEf, hUf⟩ := hCyl f₀ hE₀ f hag
        refine ⟨hEf, Prod.ext hUf ?_⟩
        funext i
        dsimp [φ]
        rw [hUf]
        by_cases hi : i ∈ s
        · rw [if_pos hi, if_pos hi, hag i hi]
        · rw [if_neg hi, if_neg hi]
    -- Compute cylinder probabilities under any product measure `FinProb.pi M`
    have hcyl_sum : ∀ (M : FinProb (Fin n)),
        ∑ f ∈ Finset.univ.filter (fun f : ι → Fin n => ∀ u ∈ s, f u = f₀ u),
          (FinProb.pi (fun _ : ι => M)).weight f =
        ∏ u ∈ s, M.weight (f₀ u) := by
      intro M
      let eFun : ({i : ι // i ∉ s} → Fin n) → (ι → Fin n) :=
        fun g i => if hi : i ∈ s then f₀ i else g ⟨i, hi⟩
      have he_inj : Function.Injective eFun := by
        intro g₁ g₂ h
        funext ⟨i, hi⟩
        have h1 := congrFun h i
        dsimp [eFun] at h1
        rw [dif_neg hi, dif_neg hi] at h1
        exact h1
      let e : ({i : ι // i ∉ s} → Fin n) ↪ (ι → Fin n) := ⟨eFun, he_inj⟩
      have hset : Finset.univ.filter (fun f : ι → Fin n => ∀ u ∈ s, f u = f₀ u) =
          Finset.univ.map e := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hf
          refine ⟨fun ⟨i, _⟩ => f i, ?_⟩
          funext i
          dsimp [e, eFun]
          split_ifs with hi
          · exact (hf i hi).symm
          · rfl
        · rintro ⟨g, rfl⟩ u hu
          dsimp [e, eFun]
          exact dite_eq_left_iff.mpr (fun h => (h hu).elim)
      rw [hset, Finset.sum_map]
      have hsplit : ∀ g : {i : ι // i ∉ s} → Fin n,
          (FinProb.pi (fun _ : ι => M)).weight (e g) =
          (∏ u ∈ s, M.weight (f₀ u)) * ∏ i : {i : ι // i ∉ s}, M.weight (g i) := by
        intro g
        change ∏ i : ι, M.weight (eFun g i) = _
        rw [← Finset.prod_mul_prod_compl s (fun i => M.weight (eFun g i))]
        congr 1
        · refine Finset.prod_congr rfl (fun u hu => ?_)
          dsimp [eFun]; rw [dif_pos hu]
        · refine Finset.prod_bij (fun i hi => ⟨i, Finset.mem_compl.mp hi⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_compl.mpr hi, rfl⟩)
            (fun i hi => ?_)
          have hi' : i ∉ s := Finset.mem_compl.mp hi
          dsimp [eFun]; rw [dif_neg hi']
      simp_rw [hsplit, ← Finset.mul_sum]
      have hsum1 : ∑ g : {i : ι // i ∉ s} → Fin n, ∏ i : {i : ι // i ∉ s}, M.weight (g i) = 1 :=
        (FinProb.pi (fun _ : {i : ι // i ∉ s} => M)).sum_one
      rw [hsum1, mul_one]
    rw [hF_eq, hcyl_sum FinProb.uniform, hcyl_sum qDist]
    -- Compare the two products
    have hq_prod : ∏ u ∈ s, qDist.weight (f₀ u) =
        (∏ u ∈ s, (FinProb.uniform (Ω := Fin n)).weight (f₀ u)) *
          (Real.exp (lam * ∑ u ∈ s, g (f₀ u)) / Z ^ s.card) := by
      have hq_each : ∀ u ∈ s,
          qDist.weight (f₀ u) =
            (FinProb.uniform (Ω := Fin n)).weight (f₀ u) * (Real.exp (lam * g (f₀ u)) / Z) := by
        intro u _
        change Real.exp (lam * g (f₀ u)) / ((n : ℝ) * Z) =
          (Fintype.card (Fin n) : ℝ)⁻¹ * (Real.exp (lam * g (f₀ u)) / Z)
        rw [Fintype.card_fin]
        ring
      rw [Finset.prod_congr rfl hq_each, Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum]
    rw [hq_prod]
    have hZ_pow : Z ^ s.card ≤ Z_ub ^ s.card :=
      pow_le_pow_left₀ (le_of_lt hZ_pos) hZ_le s.card
    have hc_le : c ≤ Real.exp (lam * ∑ u ∈ s, g (f₀ u)) / Z ^ s.card := by
      calc c ≤ Real.exp (lam * ∑ u ∈ s, g (f₀ u)) / Z_ub ^ s.card := hBound f₀ hE₀
        _ ≤ Real.exp (lam * ∑ u ∈ s, g (f₀ u)) / Z ^ s.card :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos hZ_pos _) hZ_pow
    have hPprod_nn : 0 ≤ ∏ u ∈ s, (FinProb.uniform (Ω := Fin n)).weight (f₀ u) :=
      Finset.prod_nonneg (fun u _ => FinProb.uniform.nonneg _)
    have h1 : (∏ u ∈ s, (FinProb.uniform (Ω := Fin n)).weight (f₀ u)) * c ≤
        (∏ u ∈ s, (FinProb.uniform (Ω := Fin n)).weight (f₀ u)) *
          (Real.exp (lam * ∑ u ∈ s, g (f₀ u)) / Z ^ s.card) :=
      mul_le_mul_of_nonneg_left hc_le hPprod_nn
    calc ∏ u ∈ s, (FinProb.uniform (Ω := Fin n)).weight (f₀ u)
        = c⁻¹ * ((∏ u ∈ s, (FinProb.uniform (Ω := Fin n)).weight (f₀ u)) * c) := by
          field_simp [ne_of_gt hc]
      _ ≤ c⁻¹ * ((∏ u ∈ s, (FinProb.uniform (Ω := Fin n)).weight (f₀ u)) *
            (Real.exp (lam * ∑ u ∈ s, g (f₀ u)) / Z ^ s.card)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hc))
  -- Sum over all fibers
  calc P.prob E = ∑ f ∈ Finset.univ.filter E, P.weight f := rfl
    _ = ∑ k ∈ (Finset.univ.filter E).image φ,
          ∑ f ∈ (Finset.univ.filter E).filter (fun f => φ f = k), P.weight f :=
        (Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image_of_mem φ hf) _).symm
    _ ≤ ∑ k ∈ (Finset.univ.filter E).image φ,
          c⁻¹ * ∑ f ∈ (Finset.univ.filter E).filter (fun f => φ f = k), Q.weight f :=
        Finset.sum_le_sum hfiber_le
    _ = c⁻¹ * ∑ k ∈ (Finset.univ.filter E).image φ,
          ∑ f ∈ (Finset.univ.filter E).filter (fun f => φ f = k), Q.weight f :=
        (Finset.mul_sum _ _ _).symm
    _ = c⁻¹ * Q.prob E := by
        rw [Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image_of_mem φ hf) _]; rfl
    _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left (Q.prob_le_one E) (inv_nonneg.mpr (le_of_lt hc))
    _ = c⁻¹ := mul_one _

/-- Theorem 5.3(1): `∀ t ≤ L_tot, G_res(t)` holds with probability `≥ 1 - 2 n^{-4.5}` for
`n ≥ N₀` and `ε ∈ [75 (L_max + 1)² ln n / n, 10^{-5}]`. -/
theorem theorem5_3_prob {n L_tot : ℕ} [NeZero n] (hn : N0 ≤ n)
    {Ω_aux : Type*} [Fintype Ω_aux] (S : DeferredRevealSchedule n L_tot Ω_aux)
    {ε : ℝ}
    (hε1 : 75 * ((L_max n : ℝ) + 1) ^ 2 * Real.log n / (n : ℝ) ≤ ε)
    (hε2 : ε ≤ 1 / 100000) :
    S.jointProb.prob (fun ω => ¬ ∀ t : Fin (L_tot + 1), eventGres S ε t ω) ≤
      2 * (n : ℝ) ^ (-(9 : ℝ) / 2) := by
  classical
  let P := S.jointProb
  let Pbase := dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hconc := lemma5_1_concentration n hn
  -- Split failure into 5 events
  let X₁ : BinaryDFA n × (Fin n → Bool) × Ω_aux → ℝ :=
    fun ω' => max ((n : ℝ) * l2NormSq (muDist ω'.1 (t1Param n)) - 222 / 100) 0
  let X₂ : BinaryDFA n × (Fin n → Bool) × Ω_aux → ℝ :=
    fun ω' => max ((247 / 1000 : ℝ) -
      ∑ v ∈ Finset.univ.filter (fun v => ω'.2.1 v = false), muDist ω'.1 (t1Param n) v) 0
  let X₃ : BinaryDFA n × (Fin n → Bool) × Ω_aux → ℝ :=
    fun ω' => max (returnMassH ω'.1 (t1Param n) - 2 / 1000) 0
  let X₄ : BinaryDFA n × (Fin n → Bool) × Ω_aux → ℝ :=
    fun ω' => max ((((L_max n : ℝ) + 1) *
      tvDist (muDist ω'.1 (t1Param n)) (muDist ω'.1 (t1Param n + 1))) - 2 / 1000000) 0
  let E₁ : BinaryDFA n × (Fin n → Bool) × Ω_aux → Prop :=
    fun ω => ∃ t : Fin (L_tot + 1), (5 / 100 : ℝ) ≤ P.condExpect (S.obs t) X₁ ω
  let E₂ : BinaryDFA n × (Fin n → Bool) × Ω_aux → Prop :=
    fun ω => ∃ t : Fin (L_tot + 1), (4 / 1000 : ℝ) ≤ P.condExpect (S.obs t) X₂ ω
  let E₃ : BinaryDFA n × (Fin n → Bool) × Ω_aux → Prop :=
    fun ω => ∃ t : Fin (L_tot + 1), (2 / 1000 : ℝ) ≤ P.condExpect (S.obs t) X₃ ω
  let E₄ : BinaryDFA n × (Fin n → Bool) × Ω_aux → Prop :=
    fun ω => ∃ t : Fin (L_tot + 1), (3 / 1000000 : ℝ) ≤ P.condExpect (S.obs t) X₄ ω
  let E₅ : BinaryDFA n × (Fin n → Bool) × Ω_aux → Prop :=
    fun ω => ∃ t : Fin (L_tot + 1), ((S.U_rev t ω).card : ℝ) ≤ ε * (n : ℝ) ∧
      144 * ε < (∑ u ∈ S.U_rev t ω, psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) ^ 2) / (n : ℝ)
  have hcov : ∀ ω, (¬ ∀ t : Fin (L_tot + 1), eventGres S ε t ω) →
      E₁ ω ∨ E₂ ω ∨ E₃ ω ∨ E₄ ω ∨ E₅ ω := by
    intro ω hnot
    push Not at hnot
    rcases hnot with ⟨t, ht⟩
    unfold eventGres at ht
    by_contra hall
    dsimp only [E₁, E₂, E₃, E₄, E₅] at hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3, h4, h5⟩
    apply ht
    refine ⟨le_of_lt (h1 t), le_of_lt (h2 t), le_of_lt (h3 t), le_of_lt (h4 t), fun hU => ?_⟩
    exact h5 t hU
  -- Bound 1: Doob on X₁
  have hE1 : P.prob E₁ ≤ 40 * (n : ℝ) ^ (-(9 : ℤ)) := by
    have hdoob := P.doob_maximal_condExpect S.obs S.refining
      (X := X₁) (fun _ => le_max_right _ _) (lam := 5 / 100) (by norm_num)
    have hX1_exp : P.expect X₁ ≤ (n : ℝ) * (2 * (n : ℝ) ^ (-(10 : ℤ))) := by
      have h1 : P.expect X₁ ≤ (n : ℝ) * P.prob (fun ω => ¬ eventGL2 n ω.1) := by
        refine expect_le_mul_prob_of_zero_on P (fun ω => ?_) (fun ω h => ?_)
        · apply max_le _ (Nat.cast_nonneg n)
          have hl2 := l2NormSq_muDist_le_one ω.1 (t1Param n)
          have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith only [hl2, hnn]
        · apply max_le _ le_rfl
          have h0 := h (t1Param n) le_rfl
          linarith only [h0]
      have h2 : P.prob (fun ω => ¬ eventGL2 n ω.1) ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := by
        rw [jointProb_prob_base S (fun p => ¬ eventGL2 n p.1)]
        exact prob_not_of_pre_and_cond hn (fun p => eventGL2 n p.1) hconc.1
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
    calc P.prob E₁ ≤ P.expect X₁ / (5 / 100) := hdoob
      _ ≤ ((n : ℝ) * (2 * (n : ℝ) ^ (-(10 : ℤ)))) / (5 / 100) :=
          div_le_div_of_nonneg_right hX1_exp (by norm_num)
      _ = 40 * ((n : ℝ) * (n : ℝ) ^ (-(10 : ℤ))) := by ring
      _ = 40 * (n : ℝ) ^ (-(9 : ℤ)) := by
          congr 1
          rw [← zpow_one_add₀ (ne_of_gt hn_pos)]
          norm_num
  -- Bound 2: Doob on X₂
  have hE2 : P.prob E₂ ≤ 500 * (n : ℝ) ^ (-(10 : ℤ)) := by
    have hdoob := P.doob_maximal_condExpect S.obs S.refining
      (X := X₂) (fun _ => le_max_right _ _) (lam := 4 / 1000) (by norm_num)
    have hX2_exp : P.expect X₂ ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := by
      have h1 : P.expect X₂ ≤ 1 * P.prob (fun ω => ¬ eventGred n ω.1 ω.2.1) := by
        refine expect_le_mul_prob_of_zero_on P (fun ω => ?_) (fun ω h => ?_)
        · apply max_le _ zero_le_one
          have hsum_nn : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false),
              muDist ω.1 (t1Param n) v :=
            Finset.sum_nonneg (fun v _ => muDist_nonneg ω.1 (t1Param n) v)
          linarith only [hsum_nn]
        · apply max_le _ le_rfl
          have h0 := h (t1Param n) (Or.inr rfl)
          linarith only [h0]
      have h2 : P.prob (fun ω => ¬ eventGred n ω.1 ω.2.1) ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := by
        rw [jointProb_prob_base S (fun p => ¬ eventGred n p.1 p.2)]
        exact prob_not_of_pre_and_cond hn (fun p => eventGred n p.1 p.2) hconc.2.2.1
      linarith only [h1, h2]
    calc P.prob E₂ ≤ P.expect X₂ / (4 / 1000) := hdoob
      _ ≤ (2 * (n : ℝ) ^ (-(10 : ℤ))) / (4 / 1000) :=
          div_le_div_of_nonneg_right hX2_exp (by norm_num)
      _ = 500 * (n : ℝ) ^ (-(10 : ℤ)) := by ring
  -- Bound 3: Doob on X₃
  have hE3 : P.prob E₃ ≤ 1000 * (n : ℝ) ^ (-(10 : ℤ)) := by
    have hdoob := P.doob_maximal_condExpect S.obs S.refining
      (X := X₃) (fun _ => le_max_right _ _) (lam := 2 / 1000) (by norm_num)
    have hX3_exp : P.expect X₃ ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := by
      have h1 : P.expect X₃ ≤ 1 * P.prob (fun ω => ¬ eventGret n ω.1) := by
        refine expect_le_mul_prob_of_zero_on P (fun ω => ?_) (fun ω h => ?_)
        · apply max_le _ zero_le_one
          linarith only [returnMassH_le_one ω.1 (t1Param n)]
        · apply max_le _ le_rfl
          unfold eventGret at h; linarith only [h]
      have h2 : P.prob (fun ω => ¬ eventGret n ω.1) ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := by
        rw [jointProb_prob_base S (fun p => ¬ eventGret n p.1)]
        exact prob_not_of_pre_and_cond hn (fun p => eventGret n p.1) hconc.2.2.2.1
      linarith only [h1, h2]
    calc P.prob E₃ ≤ P.expect X₃ / (2 / 1000) := hdoob
      _ ≤ (2 * (n : ℝ) ^ (-(10 : ℤ))) / (2 / 1000) :=
          div_le_div_of_nonneg_right hX3_exp (by norm_num)
      _ = 1000 * (n : ℝ) ^ (-(10 : ℤ)) := by ring
  -- Bound 4: Doob on X₄ using Theorem 5.2
  have hE4 : P.prob E₄ ≤ (n : ℝ) ^ (-(9 : ℝ) / 2) := by
    have hdoob := P.doob_maximal_condExpect S.obs S.refining
      (X := X₄) (fun _ => le_max_right _ _) (lam := 3 / 1000000) (by norm_num)
    have hX4_exp : P.expect X₄ ≤
        ((L_max n : ℝ) + 1) * Pbase.prob (fun p => ¬ eventGmix n p.1 p.2) := by
      have h1 : P.expect X₄ ≤ ((L_max n : ℝ) + 1) * P.prob (fun ω => ¬ eventGmix n ω.1 ω.2.1) := by
        refine expect_le_mul_prob_of_zero_on P (fun ω => ?_) (fun ω h => ?_)
        · apply max_le _ (by positivity)
          have htv := tvDist_le_one (muDist_nonneg ω.1 (t1Param n))
            (muDist_nonneg ω.1 (t1Param n + 1))
            (sum_muDist ω.1 (t1Param n)) (sum_muDist ω.1 (t1Param n + 1))
          have hLnn : (0 : ℝ) ≤ (L_max n : ℝ) + 1 := by positivity
          nlinarith only [htv, hLnn]
        · apply max_le _ le_rfl
          linarith only [h.2.2.1]
      rwa [jointProb_prob_base S (fun p => ¬ eventGmix n p.1 p.2)] at h1
    calc P.prob E₄ ≤ P.expect X₄ / (3 / 1000000) := hdoob
      _ ≤ (((L_max n : ℝ) + 1) * Pbase.prob (fun p => ¬ eventGmix n p.1 p.2)) / (3 / 1000000) :=
          div_le_div_of_nonneg_right hX4_exp (by norm_num)
      _ = (((L_max n : ℝ) + 1) / (3 / 1000000 : ℝ)) *
            Pbase.prob (fun p => ¬ eventGmix n p.1 p.2) := by ring
      _ ≤ (n : ℝ) ^ (-(9 : ℝ) / 2) := theorem5_2_mixing_excision n hn
  -- Bound 5: Disjoint-cylinder exponential tilting on `E₅` conditioned on `(δ_a, χ, δ_b|_B, ω_aux)`
  have hE5 : P.prob E₅ ≤ 3 * (n : ℝ) ^ (-(10 : ℤ)) := by
    have hnotEZ2 : P.prob (fun ω => ¬ eventEZ2 n ω.1 ω.2.1) ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := by
      rw [jointProb_prob_base S (fun p => ¬ eventEZ2 n p.1 p.2)]
      exact prob_not_of_pre_and_cond hn (fun p => eventEZ2 n p.1 p.2) hconc.2.2.2.2.2
    have hE5_on : P.prob (fun ω => eventEZ2 n ω.1 ω.2.1 ∧ E₅ ω) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
      -- Conditioning on `(fA, χ, fB, a)` where `fR : {v // χ v = false} → Fin n` is uniform
      let mkDFA (fA : Fin n → Fin n) (χ : Fin n → Bool)
          (fB : {v : Fin n // χ v = true} → Fin n)
          (fR : {v : Fin n // χ v = false} → Fin n) : BinaryDFA n :=
        fun c v =>
          if c = false then fA v
          else if h : χ v = true then fB ⟨v, h⟩
          else fR ⟨v, Bool.eq_false_iff.mpr h⟩
      -- `matMB` does not depend on `fR`
      have hMB_indep : ∀ fA χ fB fR₁ fR₂,
          matMB (mkDFA fA χ fB fR₁) χ = matMB (mkDFA fA χ fB fR₂) χ := by
        intro fA χ fB fR₁ fR₂
        funext x y
        unfold matMB mkDFA
        by_cases hx : χ x = true <;> simp [hx]
      have hpsiB_indep : ∀ fA χ fB fR₁ fR₂,
          psiB (mkDFA fA χ fB fR₁) χ (L_max n) = psiB (mkDFA fA χ fB fR₂) χ (L_max n) := by
        intro fA χ fB fR₁ fR₂
        funext x; unfold psiB; rw [hMB_indep fA χ fB fR₁ fR₂]
      have hEZ2_indep : ∀ fA χ fB fR₁ fR₂,
          eventEZ2 n (mkDFA fA χ fB fR₁) χ ↔ eventEZ2 n (mkDFA fA χ fB fR₂) χ := by
        intro fA χ fB fR₁ fR₂
        unfold eventEZ2 Z_d2; rw [hMB_indep fA χ fB fR₁ fR₂]
      -- Inner bound for any fixed `(fA, χ, fB, a)`
      have hinner : ∀ (fA : Fin n → Fin n) (χ : Fin n → Bool)
          (fB : {v : Fin n // χ v = true} → Fin n) (a : Ω_aux),
          (FinProb.pi (fun _ : {v : Fin n // χ v = false} => FinProb.uniform (Ω := Fin n))).prob
            (fun fR => eventEZ2 n (mkDFA fA χ fB fR) χ ∧ E₅ (mkDFA fA χ fB fR, χ, a)) ≤
            (n : ℝ) ^ (-(10 : ℤ)) := by
        intro fA χ fB a
        let fR0 : {v : Fin n // χ v = false} → Fin n := fun _ => ⟨0, NeZero.pos n⟩
        by_cases hEZ : eventEZ2 n (mkDFA fA χ fB fR0) χ
        · let g : Fin n → ℝ := fun y => psiB (mkDFA fA χ fB fR0) χ (L_max n) y ^ 2
          let M_g : ℝ := ((L_max n : ℝ) + 1) ^ 2
          let lam : ℝ := 1 / (30 * M_g)
          have hMg_pos : 0 < M_g := by positivity
          have hlam_pos : 0 < lam := by positivity
          have hg_nn : ∀ y, 0 ≤ g y := fun y => sq_nonneg _
          have hg_le : ∀ y, g y ≤ M_g := fun y => by
            have h1 := psiB_nonneg (mkDFA fA χ fB fR0) χ (L_max n) y
            have h2 := psiB_le (mkDFA fA χ fB fR0) χ (L_max n) y
            exact pow_le_pow_left₀ h1 h2 2
          have hμg : (∑ y : Fin n, g y) / (n : ℝ) ≤ 135 :=
            sum_psiB_sq_div_n_le_of_eventEZ2 hEZ
          let Z_ub : ℝ := Real.exp (1395 / (300 * M_g))
          have hZ_le : (∑ y : Fin n, Real.exp (lam * g y)) / (n : ℝ) ≤ Z_ub := by
            have hterm : ∀ y : Fin n, Real.exp (lam * g y) ≤
                1 + lam * g y + (lam ^ 2 * M_g) * g y := by
              intro y
              have hu0 : 0 ≤ lam * g y := mul_nonneg (le_of_lt hlam_pos) (hg_nn y)
              have hu1 : lam * g y ≤ 1 := by
                calc lam * g y ≤ lam * M_g := mul_le_mul_of_nonneg_left (hg_le y) (le_of_lt hlam_pos)
                  _ = 1 / 30 := by dsimp [lam]; field_simp [ne_of_gt hMg_pos]
                  _ ≤ 1 := by norm_num
              have h1 := exp_le_one_add_add_sq hu0 hu1
              have hsq : (lam * g y) ^ 2 ≤ (lam ^ 2 * M_g) * g y := by
                have : (lam * g y) ^ 2 = lam ^ 2 * g y * g y := by ring
                rw [this]
                have h2 : lam ^ 2 * g y * g y ≤ lam ^ 2 * g y * M_g :=
                  mul_le_mul_of_nonneg_left (hg_le y) (mul_nonneg (sq_nonneg _) (hg_nn y))
                linarith
              linarith
            have hsum_le : (∑ y : Fin n, Real.exp (lam * g y)) / (n : ℝ) ≤
                1 + (lam + lam ^ 2 * M_g) * ((∑ y : Fin n, g y) / (n : ℝ)) := by
              calc (∑ y : Fin n, Real.exp (lam * g y)) / (n : ℝ)
                  ≤ (∑ y : Fin n, (1 + lam * g y + (lam ^ 2 * M_g) * g y)) / (n : ℝ) :=
                    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => hterm y))
                      (le_of_lt hn_pos)
                _ = 1 + (lam + lam ^ 2 * M_g) * ((∑ y : Fin n, g y) / (n : ℝ)) := by
                    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
                    field_simp [ne_of_gt hn_pos]
                    ring
            have hcoef : (lam + lam ^ 2 * M_g) * 135 = 1395 / (300 * M_g) := by
              dsimp [lam]; field_simp [ne_of_gt hMg_pos]; ring
            calc (∑ y : Fin n, Real.exp (lam * g y)) / (n : ℝ)
                ≤ 1 + (lam + lam ^ 2 * M_g) * 135 := by
                  have hpos : 0 ≤ lam + lam ^ 2 * M_g := by positivity
                  nlinarith only [hsum_le, hμg, hpos]
              _ = 1 + 1395 / (300 * M_g) := by rw [hcoef]
              _ ≤ Real.exp (1395 / (300 * M_g)) := by
                  linarith only [Real.add_one_le_exp (1395 / (300 * M_g))]
          -- Define the bad predicate on `fR` and first hitting time `t*`
          let badAt (t : Fin (L_tot + 1)) (fR : {v : Fin n // χ v = false} → Fin n) : Prop :=
            let ω := (mkDFA fA χ fB fR, χ, a)
            ((S.U_rev t ω).card : ℝ) ≤ ε * (n : ℝ) ∧
            144 * ε < (∑ u ∈ S.U_rev t ω, g (ω.1 true u)) / (n : ℝ)
          let Ebad (fR : {v : Fin n // χ v = false} → Fin n) : Prop :=
            ∃ t : Fin (L_tot + 1), badAt t fR
          -- Lifting `U_rev t` into `Finset {v // χ v = false}`
          let liftU (t : Fin (L_tot + 1)) (fR : {v : Fin n // χ v = false} → Fin n) :
              Finset {v : Fin n // χ v = false} :=
            Finset.univ.filter (fun v => v.1 ∈ S.U_rev t (mkDFA fA χ fB fR, χ, a))
          have hlift_card : ∀ t fR,
              (liftU t fR).card = (S.U_rev t (mkDFA fA χ fB fR, χ, a)).card := by
            intro t fR
            refine Finset.card_bij (fun v _ => v.1) (fun v hv => (Finset.mem_filter.mp hv).2)
              (fun v₁ _ v₂ _ h => Subtype.ext h) (fun u hu => ?_)
            exact ⟨⟨u, S.U_rev_red t (mkDFA fA χ fB fR, χ, a) u hu⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
          have hlift_sum : ∀ t fR,
              ∑ v ∈ liftU t fR, g (fR v) =
                ∑ u ∈ S.U_rev t (mkDFA fA χ fB fR, χ, a), g ((mkDFA fA χ fB fR) true u) := by
            intro t fR
            refine Finset.sum_bij (fun v _ => v.1) (fun v hv => (Finset.mem_filter.mp hv).2)
              (fun v₁ _ v₂ _ h => Subtype.ext h) (fun u hu => ?_) (fun v _ => ?_)
            · exact ⟨⟨u, S.U_rev_red t (mkDFA fA χ fB fR, χ, a) u hu⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
            · dsimp [mkDFA]
              have hv : χ v.1 ≠ true := by rw [v.2]; decide
              simp [hv]
          -- Minimal bad time `tStar fR`
          let tMin (fR : {v : Fin n // χ v = false} → Fin n) : Fin (L_tot + 1) :=
            if h : Ebad fR then
              ⟨Nat.find (⟨(h.choose : ℕ), h.choose.isLt, h.choose_spec⟩ :
                ∃ k, ∃ hk : k < L_tot + 1, badAt ⟨k, hk⟩ fR),
               (Nat.find_spec (⟨(h.choose : ℕ), h.choose.isLt, h.choose_spec⟩ :
                ∃ k, ∃ hk : k < L_tot + 1, badAt ⟨k, hk⟩ fR)).1⟩
            else ⟨0, Nat.succ_pos _⟩
          have htMin_spec : ∀ fR, Ebad fR →
              badAt (tMin fR) fR ∧ ∀ t : Fin (L_tot + 1), t < tMin fR → ¬ badAt t fR := by
            intro fR h
            dsimp [tMin]
            split_ifs
            constructor
            · exact (Nat.find_spec (⟨(h.choose : ℕ), h.choose.isLt, h.choose_spec⟩ :
                ∃ k, ∃ hk : k < L_tot + 1, badAt ⟨k, hk⟩ fR)).2
            · intro t ht hbad
              exact Nat.find_min (⟨(h.choose : ℕ), h.choose.isLt, h.choose_spec⟩ :
                ∃ k, ∃ hk : k < L_tot + 1, badAt ⟨k, hk⟩ fR) ht ⟨t.isLt, hbad⟩
          -- Monotonicity of `obs` and `U_rev` for arbitrary `t₁ ≤ t₂`
          have href_le : ∀ {t₁ t₂ : Fin (L_tot + 1)}, t₁ ≤ t₂ →
              ∀ ω₁ ω₂, S.obs t₂ ω₁ = S.obs t₂ ω₂ → S.obs t₁ ω₁ = S.obs t₁ ω₂ := by
            intro t₁ t₂ hle ω₁ ω₂ hobs
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hle)
            induction k generalizing t₂ with
            | zero =>
              have : t₁ = t₂ := Fin.ext (by omega)
              rwa [this]
            | succ k ih =>
              let t₂' : Fin L_tot := ⟨t₂.val - 1, by omega⟩
              have ht2_eq : t₂ = t₂'.succ := Fin.ext (by simp [t₂']; omega)
              have ht2'_val : t₂'.castSucc.val = t₁.val + k := by simp [t₂']; omega
              rw [ht2_eq] at hobs
              have hprev := S.refining t₂' ω₁ ω₂ hobs
              exact ih (t₂ := t₂'.castSucc) (Fin.le_iff_val_le_val.mpr (by omega)) hprev ht2'_val
          have hU_mono_le : ∀ {t₁ t₂ : Fin (L_tot + 1)}, t₁ ≤ t₂ →
              ∀ ω, S.U_rev t₁ ω ⊆ S.U_rev t₂ ω := by
            intro t₁ t₂ hle ω
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hle)
            induction k generalizing t₂ with
            | zero =>
              have : t₁ = t₂ := Fin.ext (by omega)
              rw [this]
            | succ k ih =>
              let t₂' : Fin L_tot := ⟨t₂.val - 1, by omega⟩
              have ht2_eq : t₂ = t₂'.succ := Fin.ext (by simp [t₂']; omega)
              have ht2'_val : t₂'.castSucc.val = t₁.val + k := by simp [t₂']; omega
              rw [ht2_eq]
              exact Finset.Subset.trans
                (ih (t₂ := t₂'.castSucc) (Fin.le_iff_val_le_val.mpr (by omega)) ht2'_val)
                (S.U_rev_mono t₂' ω)
          -- Cylinder invariance for `U := fun fR => liftU (tMin fR) fR`
          have hCyl : ∀ fR, Ebad fR → ∀ fR',
              (∀ u ∈ liftU (tMin fR) fR, fR' u = fR u) →
              Ebad fR' ∧ liftU (tMin fR') fR' = liftU (tMin fR) fR := by
            intro fR hE fR' hag
            let ω := (mkDFA fA χ fB fR, χ, a)
            let ω' := (mkDFA fA χ fB fR', χ, a)
            have hag_all : ∀ v, (ω.2.1 v = true ∨ v ∈ S.U_rev (tMin fR) ω) →
                ω.1 true v = ω'.1 true v := by
              intro v hv
              dsimp [ω, ω', mkDFA]
              by_cases hχ : χ v = true
              · simp [hχ]
              · have hvR : χ v = false := Bool.eq_false_iff.mpr hχ
                have hvU : v ∈ S.U_rev (tMin fR) ω := hv.resolve_left hχ
                simp only [hχ, ↓reduceDIte]
                exact (hag ⟨v, hvR⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩)).symm
            have hobs_eq : S.obs (tMin fR) ω = S.obs (tMin fR) ω' :=
              S.unrevealed_indep (tMin fR) ω ω' rfl rfl rfl hag_all
            have hU_eq : S.U_rev (tMin fR) ω = S.U_rev (tMin fR) ω' :=
              S.U_rev_adapted (tMin fR) ω ω' hobs_eq
            have hbad' : badAt (tMin fR) fR' := by
              have hb := (htMin_spec fR hE).1
              dsimp [badAt] at hb ⊢
              rw [← hU_eq]
              refine ⟨hb.1, ?_⟩
              have hsum_eq : ∑ u ∈ S.U_rev (tMin fR) ω, g (ω'.1 true u) =
                  ∑ u ∈ S.U_rev (tMin fR) ω, g (ω.1 true u) :=
                Finset.sum_congr rfl (fun u hu => by rw [← hag_all u (Or.inr hu)])
              rw [hsum_eq]
              exact hb.2
            have hE' : Ebad fR' := ⟨tMin fR, hbad'⟩
            have hle' : tMin fR' ≤ tMin fR := by
              by_contra hgt
              push_neg at hgt
              exact (htMin_spec fR' hE').2 (tMin fR) hgt hbad'
            have heq_t : tMin fR' = tMin fR := by
              refine le_antisymm hle' ?_
              by_contra hlt
              push_neg at hlt
              -- If `tMin fR' < tMin fR`, then `ω` agrees with `ω'` at `tMin fR'` too!
              have hobs_t' : S.obs (tMin fR') ω = S.obs (tMin fR') ω' :=
                href_le (le_of_lt hlt) ω ω' hobs_eq
              have hU_t' : S.U_rev (tMin fR') ω = S.U_rev (tMin fR') ω' :=
                S.U_rev_adapted (tMin fR') ω ω' hobs_t'
              have hU_sub : S.U_rev (tMin fR') ω ⊆ S.U_rev (tMin fR) ω :=
                hU_mono_le (le_of_lt hlt) ω
              have hbad_t' : badAt (tMin fR') fR := by
                have hb' := (htMin_spec fR' hE').1
                dsimp [badAt] at hb' ⊢
                rw [hU_t']
                refine ⟨hb'.1, ?_⟩
                have hsum_eq : ∑ u ∈ S.U_rev (tMin fR') ω', g (ω.1 true u) =
                    ∑ u ∈ S.U_rev (tMin fR') ω', g (ω'.1 true u) :=
                  Finset.sum_congr rfl (fun u hu => by
                    rw [← hU_t'] at hu
                    rw [hag_all u (Or.inr (hU_sub hu))])
                rw [hsum_eq]
                exact hb'.2
              exact (htMin_spec fR hE).2 (tMin fR') hlt hbad_t'
            refine ⟨hE', ?_⟩
            rw [heq_t]
            dsimp [liftU]
            rw [← hU_eq]
          -- Lower bound `c = exp(0.15 * ε * n / M_g) ≥ n^10` on `Ebad`
          let c : ℝ := (n : ℝ) ^ (10 : ℕ)
          have hc_pos : 0 < c := pow_pos hn_pos 10
          have hBound : ∀ fR, Ebad fR →
              c ≤ Real.exp (lam * ∑ u ∈ liftU (tMin fR) fR, g (fR u)) /
                Z_ub ^ (liftU (tMin fR) fR).card := by
            intro fR hE
            have hb := (htMin_spec fR hE).1
            rw [hlift_card, hlift_sum]
            have hcard : ((S.U_rev (tMin fR) (mkDFA fA χ fB fR, χ, a)).card : ℝ) ≤ ε * (n : ℝ) := hb.1
            have hsum : 144 * ε * (n : ℝ) ≤
                ∑ u ∈ S.U_rev (tMin fR) (mkDFA fA χ fB fR, χ, a),
                  g ((mkDFA fA χ fB fR) true u) := by
              have := (lt_div_iff₀ hn_pos).mp hb.2
              linarith
            have hZpow : Z_ub ^ (S.U_rev (tMin fR) (mkDFA fA χ fB fR, χ, a)).card =
                Real.exp (((S.U_rev (tMin fR) (mkDFA fA χ fB fR, χ, a)).card : ℝ) *
                  (1395 / (300 * M_g))) := by
              dsimp [Z_ub]
              rw [← Real.exp_nat_mul]
            rw [hZpow, ← Real.exp_sub]
            have hexp_lb : 10 * Real.log (n : ℝ) ≤
                lam * (∑ u ∈ S.U_rev (tMin fR) (mkDFA fA χ fB fR, χ, a),
                  g ((mkDFA fA χ fB fR) true u)) -
                ((S.U_rev (tMin fR) (mkDFA fA χ fB fR, χ, a)).card : ℝ) *
                  (1395 / (300 * M_g)) := by
              have h1 : lam * (144 * ε * (n : ℝ)) ≤
                  lam * (∑ u ∈ S.U_rev (tMin fR) (mkDFA fA χ fB fR, χ, a),
                    g ((mkDFA fA χ fB fR) true u)) :=
                mul_le_mul_of_nonneg_left hsum (le_of_lt hlam_pos)
              have h2 : ((S.U_rev (tMin fR) (mkDFA fA χ fB fR, χ, a)).card : ℝ) *
                    (1395 / (300 * M_g)) ≤
                  (ε * (n : ℝ)) * (1395 / (300 * M_g)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
              have h3 : lam * (144 * ε * (n : ℝ)) - (ε * (n : ℝ)) * (1395 / (300 * M_g)) =
                  (3 / 20 : ℝ) * (ε * (n : ℝ) / M_g) := by
                dsimp [lam]; field_simp [ne_of_gt hMg_pos]; ring
              have h4 : 75 * Real.log (n : ℝ) ≤ ε * (n : ℝ) / M_g := by
                rw [le_div_iff₀ hMg_pos]
                have hε1' := (div_le_iff₀ hn_pos).mp hε1
                dsimp [M_g]; linarith
              have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
                Real.log_nonneg (Nat.one_le_cast.mpr (NeZero.one_le))
              linarith
            calc c = Real.exp (10 * Real.log (n : ℝ)) := by
                  dsimp [c]
                  rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos]
                  norm_cast
              _ ≤ Real.exp _ := Real.exp_le_exp.mpr hexp_lb
          have hprob_bad := disjoint_cylinder_tilt_prob g hg_nn hlam_pos hc_pos hZ_le
            Ebad (fun fR => liftU (tMin fR) fR) hCyl hBound
          have hmono : (FinProb.pi (fun _ : {v : Fin n // χ v = false} =>
              FinProb.uniform (Ω := Fin n))).prob
              (fun fR => eventEZ2 n (mkDFA fA χ fB fR) χ ∧ E₅ (mkDFA fA χ fB fR, χ, a)) ≤
            (FinProb.pi (fun _ : {v : Fin n // χ v = false} =>
              FinProb.uniform (Ω := Fin n))).prob Ebad := by
            refine FinProb.prob_mono _ (fun fR ⟨_, t, hU, hgt⟩ => ⟨t, hU, ?_⟩)
            have hpeq := hpsiB_indep fA χ fB fR fR0
            dsimp [g]; rw [← hpeq]; exact hgt
          have hc_inv : c⁻¹ = (n : ℝ) ^ (-(10 : ℤ)) := by
            dsimp [c]; rw [zpow_neg]; norm_cast
          exact le_trans hmono (hc_inv ▸ hprob_bad)
        · -- `¬ eventEZ2`: the event is empty, prob = 0
          have hempty : (FinProb.pi (fun _ : {v : Fin n // χ v = false} =>
              FinProb.uniform (Ω := Fin n))).prob
              (fun fR => eventEZ2 n (mkDFA fA χ fB fR) χ ∧ E₅ (mkDFA fA χ fB fR, χ, a)) = 0 := by
            rw [FinProb.prob_eq_expect_indicator]
            unfold FinProb.expect
            refine Finset.sum_eq_zero (fun fR _ => ?_)
            have hfalse : ¬ (eventEZ2 n (mkDFA fA χ fB fR) χ ∧ E₅ (mkDFA fA χ fB fR, χ, a)) :=
              fun h => hEZ ((hEZ2_indep fA χ fB fR fR0).mp h.1)
            dsimp only
            by_cases h : eventEZ2 n (mkDFA fA χ fB fR) χ ∧ E₅ (mkDFA fA χ fB fR, χ, a)
            · exact (hfalse h).elim
            · simp [h]
          rw [hempty]
          exact zpow_nonneg (le_of_lt hn_pos) _
      -- Integrate `hinner` over `(χ, a, fA, fB)`
      let Pchi := FinProb.pi (fun _ : Fin n =>
        FinProb.bernoulli thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue]))
      rw [FinProb.prob_eq_expect_indicator]
      have hP_wt : ∀ ω : BinaryDFA n × (Fin n → Bool) × Ω_aux,
          P.weight ω = (dfaProb n).weight ω.1 * Pchi.weight ω.2.1 * S.auxProb.weight ω.2.2 :=
        fun _ => rfl
      unfold FinProb.expect
      simp_rw [hP_wt]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      -- Swap `A` inside `(χ, a)`
      rw [Finset.sum_comm]
      have hswap : ∀ χ : Fin n → Bool,
          ∑ A : BinaryDFA n, ∑ a : Ω_aux,
            ((dfaProb n).weight A * Pchi.weight χ * S.auxProb.weight a) *
              (if eventEZ2 n A χ ∧ E₅ (A, χ, a) then (1 : ℝ) else 0) ≤
          Pchi.weight χ * (n : ℝ) ^ (-(10 : ℤ)) := by
        intro χ
        rw [Finset.sum_comm]
        have ha_le : ∀ a : Ω_aux,
            ∑ A : BinaryDFA n,
              ((dfaProb n).weight A * Pchi.weight χ * S.auxProb.weight a) *
                (if eventEZ2 n A χ ∧ E₅ (A, χ, a) then (1 : ℝ) else 0) ≤
            Pchi.weight χ * S.auxProb.weight a * (n : ℝ) ^ (-(10 : ℤ)) := by
          intro a
          -- Bijection `BinaryDFA n ≃ (Fin n → Fin n) × ({v // χ v = true} → Fin n) × ({v // χ v = false} → Fin n)`
          let eχ : ((Fin n → Fin n) × ({v : Fin n // χ v = true} → Fin n) ×
              ({v : Fin n // χ v = false} → Fin n)) ≃ BinaryDFA n :=
            { toFun := fun ⟨fA, fB, fR⟩ => mkDFA fA χ fB fR
              invFun := fun A => (A false, fun v => A true v.1, fun v => A true v.1)
              left_inv := fun ⟨fA, fB, fR⟩ => by
                refine Prod.ext (by funext v; simp [mkDFA]) (Prod.ext ?_ ?_)
                · funext ⟨v, hv⟩; simp [mkDFA, hv]
                · funext ⟨v, hv⟩
                  have hv' : χ v ≠ true := by rw [hv]; decide
                  simp [mkDFA, hv']
              right_inv := fun A => by
                funext c v
                cases c
                · simp [mkDFA]
                · dsimp [mkDFA]
                  split_ifs <;> rfl }
          rw [← Equiv.sum_comp eχ]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          have hcard_eq : (Fintype.card (BinaryDFA n) : ℝ) =
              (Fintype.card (Fin n → Fin n) : ℝ) *
              (Fintype.card ({v : Fin n // χ v = true} → Fin n) : ℝ) *
              (Fintype.card ({v : Fin n // χ v = false} → Fin n) : ℝ) := by
            have hc := Fintype.card_congr eχ
            rw [Fintype.card_prod, Fintype.card_prod] at hc
            rw [← hc]; push_cast; ring
          have hwt_const : ∀ A : BinaryDFA n,
              (dfaProb n).weight A =
                ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
                  (Fintype.card ({v : Fin n // χ v = true} → Fin n) : ℝ)⁻¹) *
                (Fintype.card ({v : Fin n // χ v = false} → Fin n) : ℝ)⁻¹ := by
            intro A
            change (Fintype.card (BinaryDFA n) : ℝ)⁻¹ = _
            rw [hcard_eq]
            ring
          have hpi_wt : ∀ fR : {v : Fin n // χ v = false} → Fin n,
              (FinProb.pi (fun _ : {v : Fin n // χ v = false} =>
                FinProb.uniform (Ω := Fin n))).weight fR =
              (Fintype.card ({v : Fin n // χ v = false} → Fin n) : ℝ)⁻¹ := by
            intro fR
            change ∏ _v : {v : Fin n // χ v = false}, (Fintype.card (Fin n) : ℝ)⁻¹ = _
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]
          have hinner_rewrite : ∀ fA fB,
              ∑ fR : {v : Fin n // χ v = false} → Fin n,
                ((dfaProb n).weight (eχ (fA, fB, fR)) * Pchi.weight χ * S.auxProb.weight a) *
                  (if eventEZ2 n (eχ (fA, fB, fR)) χ ∧ E₅ (eχ (fA, fB, fR), χ, a) then (1 : ℝ) else 0) ≤
              ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
                (Fintype.card ({v : Fin n // χ v = true} → Fin n) : ℝ)⁻¹ *
                Pchi.weight χ * S.auxProb.weight a) * (n : ℝ) ^ (-(10 : ℤ)) := by
            intro fA fB
            have hfac : ∀ fR : {v : Fin n // χ v = false} → Fin n,
                ((dfaProb n).weight (eχ (fA, fB, fR)) * Pchi.weight χ * S.auxProb.weight a) *
                  (if eventEZ2 n (eχ (fA, fB, fR)) χ ∧ E₅ (eχ (fA, fB, fR), χ, a) then (1 : ℝ) else 0) =
                ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
                  (Fintype.card ({v : Fin n // χ v = true} → Fin n) : ℝ)⁻¹ *
                  Pchi.weight χ * S.auxProb.weight a) *
                ((FinProb.pi (fun _ : {v : Fin n // χ v = false} =>
                  FinProb.uniform (Ω := Fin n))).weight fR *
                  (if eventEZ2 n (mkDFA fA χ fB fR) χ ∧ E₅ (mkDFA fA χ fB fR, χ, a) then (1 : ℝ) else 0)) := by
              intro fR
              rw [hwt_const, hpi_wt]
              dsimp [eχ]
              ring
            simp_rw [hfac, ← Finset.mul_sum]
            have hprob_eq : ∑ fR : {v : Fin n // χ v = false} → Fin n,
                (FinProb.pi (fun _ : {v : Fin n // χ v = false} =>
                  FinProb.uniform (Ω := Fin n))).weight fR *
                  (if eventEZ2 n (mkDFA fA χ fB fR) χ ∧ E₅ (mkDFA fA χ fB fR, χ, a) then (1 : ℝ) else 0) =
                (FinProb.pi (fun _ : {v : Fin n // χ v = false} =>
                  FinProb.uniform (Ω := Fin n))).prob
                  (fun fR => eventEZ2 n (mkDFA fA χ fB fR) χ ∧ E₅ (mkDFA fA χ fB fR, χ, a)) := by
              rw [FinProb.prob_eq_expect_indicator]; unfold FinProb.expect
              refine Finset.sum_congr rfl (fun fR _ => by dsimp only; congr 1; split_ifs <;> rfl)
            rw [hprob_eq]
            exact mul_le_mul_of_nonneg_left (hinner fA χ fB a)
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                (Pchi.nonneg χ)) (S.auxProb.nonneg a))
          calc ∑ fA : Fin n → Fin n, ∑ fB : {v : Fin n // χ v = true} → Fin n,
                ∑ fR : {v : Fin n // χ v = false} → Fin n,
                  ((dfaProb n).weight (eχ (fA, fB, fR)) * Pchi.weight χ * S.auxProb.weight a) *
                    (if eventEZ2 n (eχ (fA, fB, fR)) χ ∧ E₅ (eχ (fA, fB, fR), χ, a) then (1 : ℝ) else 0)
              ≤ ∑ _fA : Fin n → Fin n, ∑ _fB : {v : Fin n // χ v = true} → Fin n,
                  ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ *
                    (Fintype.card ({v : Fin n // χ v = true} → Fin n) : ℝ)⁻¹ *
                    Pchi.weight χ * S.auxProb.weight a) * (n : ℝ) ^ (-(10 : ℤ)) :=
                Finset.sum_le_sum (fun fA _ => Finset.sum_le_sum (fun fB _ => hinner_rewrite fA fB))
            _ = Pchi.weight χ * S.auxProb.weight a * (n : ℝ) ^ (-(10 : ℤ)) := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                have hc1 : (Fintype.card (Fin n → Fin n) : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                have hc2 : (Fintype.card ({v : Fin n // χ v = true} → Fin n) : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                field_simp [hc1, hc2]
        calc ∑ a : Ω_aux, ∑ A : BinaryDFA n,
              ((dfaProb n).weight A * Pchi.weight χ * S.auxProb.weight a) *
                (if eventEZ2 n A χ ∧ E₅ (A, χ, a) then (1 : ℝ) else 0)
            ≤ ∑ a : Ω_aux, Pchi.weight χ * S.auxProb.weight a * (n : ℝ) ^ (-(10 : ℤ)) :=
              Finset.sum_le_sum (fun a _ => ha_le a)
          _ = Pchi.weight χ * (n : ℝ) ^ (-(10 : ℤ)) * ∑ a : Ω_aux, S.auxProb.weight a := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
          _ = Pchi.weight χ * (n : ℝ) ^ (-(10 : ℤ)) := by rw [S.auxProb.sum_one, mul_one]
      have hdec_eq : (∑ χ : Fin n → Bool, ∑ A : BinaryDFA n, ∑ a : Ω_aux,
            ((dfaProb n).weight A * Pchi.weight χ * S.auxProb.weight a) *
              (@ite ℝ (eventEZ2 n A χ ∧ E₅ (A, χ, a)) (Classical.propDecidable _) 1 0)) =
          ∑ χ : Fin n → Bool, ∑ A : BinaryDFA n, ∑ a : Ω_aux,
            ((dfaProb n).weight A * Pchi.weight χ * S.auxProb.weight a) *
              (if eventEZ2 n A χ ∧ E₅ (A, χ, a) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
          Finset.sum_congr rfl (fun _ _ => by congr 1; split_ifs <;> rfl)))
      rw [hdec_eq]
      calc ∑ χ : Fin n → Bool, ∑ A : BinaryDFA n, ∑ a : Ω_aux,
            ((dfaProb n).weight A * Pchi.weight χ * S.auxProb.weight a) *
              (if eventEZ2 n A χ ∧ E₅ (A, χ, a) then (1 : ℝ) else 0)
          ≤ ∑ χ : Fin n → Bool, Pchi.weight χ * (n : ℝ) ^ (-(10 : ℤ)) :=
            Finset.sum_le_sum (fun χ _ => hswap χ)
        _ = (∑ χ : Fin n → Bool, Pchi.weight χ) * (n : ℝ) ^ (-(10 : ℤ)) :=
            (Finset.sum_mul _ _ _).symm
        _ = (n : ℝ) ^ (-(10 : ℤ)) := by rw [Pchi.sum_one, one_mul]
    have hsplit : ∀ ω, E₅ ω → (¬ eventEZ2 n ω.1 ω.2.1) ∨ (eventEZ2 n ω.1 ω.2.1 ∧ E₅ ω) :=
      fun ω h => by
        by_cases hE : eventEZ2 n ω.1 ω.2.1
        · exact Or.inr ⟨hE, h⟩
        · exact Or.inl hE
    calc P.prob E₅
        ≤ P.prob (fun ω => (¬ eventEZ2 n ω.1 ω.2.1) ∨ (eventEZ2 n ω.1 ω.2.1 ∧ E₅ ω)) :=
          P.prob_mono hsplit
      _ ≤ P.prob (fun ω => ¬ eventEZ2 n ω.1 ω.2.1) +
          P.prob (fun ω => eventEZ2 n ω.1 ω.2.1 ∧ E₅ ω) := P.prob_or_le _ _
      _ ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) + (n : ℝ) ^ (-(10 : ℤ)) := add_le_add hnotEZ2 hE5_on
      _ = 3 * (n : ℝ) ^ (-(10 : ℤ)) := by ring
  -- Combine all 5 bounds
  have hsum_all : P.prob (fun ω => ¬ ∀ t : Fin (L_tot + 1), eventGres S ε t ω) ≤
      40 * (n : ℝ) ^ (-(9 : ℤ)) + 500 * (n : ℝ) ^ (-(10 : ℤ)) + 1000 * (n : ℝ) ^ (-(10 : ℤ)) +
        (n : ℝ) ^ (-(9 : ℝ) / 2) + 3 * (n : ℝ) ^ (-(10 : ℤ)) := by
    have h1 := P.prob_mono hcov
    have h2 := P.prob_or_le E₁ (fun ω => E₂ ω ∨ E₃ ω ∨ E₄ ω ∨ E₅ ω)
    have h3 := P.prob_or_le E₂ (fun ω => E₃ ω ∨ E₄ ω ∨ E₅ ω)
    have h4 := P.prob_or_le E₃ (fun ω => E₄ ω ∨ E₅ ω)
    have h5 := P.prob_or_le E₄ E₅
    linarith
  -- Final arithmetic: `40 n^{-9} + 1503 n^{-10} ≤ n^{-9/2}` for `n ≥ N₀ = 2^500`
  have hn_ge : (1543 : ℝ) ≤ (n : ℝ) := by
    have h1 : (1543 : ℕ) ≤ 2 ^ 11 := by norm_num
    have h2 : 2 ^ 11 ≤ N0 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact_mod_cast le_trans (le_trans h1 h2) hn
  have h10_le_9 : (n : ℝ) ^ (-(10 : ℤ)) ≤ (n : ℝ) ^ (-(9 : ℤ)) :=
    zpow_le_zpow_right₀ (by linarith) (by norm_num)
  have h9_eq : (n : ℝ) ^ (-(9 : ℤ)) =
      (n : ℝ) ^ (-(9 : ℝ) / 2) * (n : ℝ) ^ (-(9 : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos]
    have h1 : -(9 : ℝ) / 2 + -(9 : ℝ) / 2 = ((-9 : ℤ) : ℝ) := by norm_num
    rw [h1, Real.rpow_intCast]
  have hsmall : 1543 * (n : ℝ) ^ (-(9 : ℝ) / 2) ≤ 1 := by
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 2) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hinv : (n : ℝ) ^ (-(9 : ℝ) / 2) = ((n : ℝ) ^ ((9 : ℝ) / 2))⁻¹ := by
      rw [show -(9 : ℝ) / 2 = -((9 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hn_pos)]
    rw [hinv]
    have hpos : 0 < (n : ℝ) ^ ((9 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    rw [mul_inv_le_iff₀ hpos]
    linarith
  have hnn : 0 ≤ (n : ℝ) ^ (-(9 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hn_pos) _
  have htail : 1543 * (n : ℝ) ^ (-(9 : ℤ)) ≤ (n : ℝ) ^ (-(9 : ℝ) / 2) := by
    rw [h9_eq]
    calc 1543 * ((n : ℝ) ^ (-(9 : ℝ) / 2) * (n : ℝ) ^ (-(9 : ℝ) / 2))
        = (1543 * (n : ℝ) ^ (-(9 : ℝ) / 2)) * (n : ℝ) ^ (-(9 : ℝ) / 2) := by ring
      _ ≤ 1 * (n : ℝ) ^ (-(9 : ℝ) / 2) := mul_le_mul_of_nonneg_right hsmall hnn
      _ = (n : ℝ) ^ (-(9 : ℝ) / 2) := one_mul _
  linarith

/-! ## Private Helpers & Corrected Statement for Theorem 5.3(2) -/

private lemma psiB_mono_L {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (x : Fin n) :
    psiB A χ L₁ x ≤ psiB A χ L₂ x := by
  unfold psiB
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hL))
    (fun m _ _ => rowSum_nonneg (matPow_nonneg (matMB_nonneg A χ) m) x)

private lemma sum_matMul_left_psi {n : ℕ} (M : Fin n → Fin n → ℝ) (L' : ℕ) (x : Fin n) :
    (∑ m ∈ Finset.range (L' + 1), rowSum (matPow M m) x) -
      ∑ y : Fin n, M x y * (∑ m ∈ Finset.range (L' + 1), rowSum (matPow M m) y) =
    1 - rowSum (matPow M (L' + 1)) x := by
  have hterm : ∀ m : ℕ, ∑ y : Fin n, M x y * rowSum (matPow M m) y =
      rowSum (matPow M (m + 1)) x := by
    intro m
    rw [← rowSum_matMul]
    unfold rowSum
    exact Finset.sum_congr rfl (fun y _ => (matPow_succ_left M m x y).symm)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hterm]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h0 : rowSum (matPow M 0) x = 1 := by simp [rowSum, matPow]
  rw [h0]
  ring

private lemma muDist_succ {n : ℕ} (A : BinaryDFA n) (r : ℕ) (y : Fin n) :
    muDist A (r + 1) y = ∑ x : Fin n, muDist A r x * matP A x y := by
  unfold muDist
  simp only [Finset.sum_div, matPow, matMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  exact Finset.sum_congr rfl (fun x _ => by ring)

private lemma sum_diff_mul_le_tvDist {n : ℕ} {π π' f : Fin n → ℝ} {M : ℝ}
    (hπ1 : ∑ y : Fin n, π y = 1) (hπ'1 : ∑ y : Fin n, π' y = 1)
    (hf0 : ∀ y, 0 ≤ f y) (hfM : ∀ y, f y ≤ M) :
    ∑ y : Fin n, (π' y - π y) * f y ≤ M * tvDist π π' := by
  classical
  have hpos_sum : ∑ y ∈ Finset.univ.filter (fun y => π y ≤ π' y), (π' y - π y) =
      tvDist π π' := by
    have h1 : ∑ y : Fin n, (π' y - π y) = 0 := by
      rw [Finset.sum_sub_distrib, hπ'1, hπ1, sub_self]
    have hsplit_diff := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y => π y ≤ π' y) (fun y => π' y - π y)
    have hsplit_abs := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y => π y ≤ π' y) (fun y => |π y - π' y|)
    have hA : ∑ y ∈ Finset.univ.filter (fun y => π y ≤ π' y), |π y - π' y| =
        ∑ y ∈ Finset.univ.filter (fun y => π y ≤ π' y), (π' y - π y) :=
      Finset.sum_congr rfl (fun y hy => by
        have hle := (Finset.mem_filter.mp hy).2
        rw [abs_of_nonpos (by linarith)]; ring)
    have hB : ∑ y ∈ Finset.univ.filter (fun y => ¬ π y ≤ π' y), |π y - π' y| =
        -(∑ y ∈ Finset.univ.filter (fun y => ¬ π y ≤ π' y), (π' y - π y)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun y hy => by
        have hgt : π' y < π y := lt_of_not_ge (Finset.mem_filter.mp hy).2
        rw [abs_of_pos (by linarith)]; ring)
    unfold tvDist
    linarith only [h1, hsplit_diff, hsplit_abs, hA, hB]
  calc ∑ y : Fin n, (π' y - π y) * f y
      ≤ ∑ y : Fin n, if π y ≤ π' y then (π' y - π y) * M else 0 := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (hfM y) (by linarith only [h])
        · have hlt : π' y < π y := lt_of_not_ge h
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hlt]) (hf0 y)
    _ = ∑ y ∈ Finset.univ.filter (fun y => π y ≤ π' y), (π' y - π y) * M := by
        rw [Finset.sum_filter]
    _ = M * ∑ y ∈ Finset.univ.filter (fun y => π y ≤ π' y), (π' y - π y) := by
        rw [← Finset.sum_mul, mul_comm]
    _ = M * tvDist π π' := by rw [hpos_sum]

/-- Deterministic resolvent inequality (Section 5, Theorem 5.3(2)). -/
private lemma resolvent_det_ineq {n : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool)
    (U : Finset (Fin n)) (hU_red : ∀ u ∈ U, χ u = false)
    (L' : ℕ) (hL' : L' ≤ L_max n) :
    alphaTilt * ∑ v ∈ Finset.univ.filter (fun v => χ v = false ∧ v ∉ U),
        underlineMu A (t1Param n) v * deltaPsiU A χ U L' (A true v) ≤
      alphaTilt * ∑ u ∈ U, muDist A (t1Param n) u * psiB A χ (L_max n) (A true u) +
        ((L_max n : ℝ) + 1) *
          tvDist (muDist A (t1Param n)) (muDist A (t1Param n + 1)) := by
  classical
  let μ := muDist A (t1Param n)
  let Δψ := deltaPsiU A χ U L'
  have hstep : ∀ x : Fin n,
      (Δψ x - ∑ y : Fin n, matP A x y * Δψ y) +
        (if χ x = false ∧ x ∉ U then alphaTilt * Δψ (A true x) else 0) ≤
      (if x ∈ U then alphaTilt * psiB A χ (L_max n) (A true x) else 0) := by
    intro x
    have hU_eq := sum_matMul_left_psi (matQU A χ U) L' x
    have hB_eq := sum_matMul_left_psi (matMB A χ) L' x
    have hrow_le : rowSum (matPow (matMB A χ) (L' + 1)) x ≤
        rowSum (matPow (matQU A χ U) (L' + 1)) x :=
      rowSum_mono (matPow_mono (matMB_nonneg A χ) (matQU_nonneg A χ U)
        (matMB_le_matQU A χ U) (L' + 1)) x
    have hdiff_Q : Δψ x - ∑ y : Fin n, matQU A χ U x y * Δψ y ≤
        ∑ y : Fin n, (matQU A χ U x y - matMB A χ x y) * psiB A χ L' y := by
      have hid : Δψ x - ∑ y : Fin n, matQU A χ U x y * Δψ y =
          (psiU A χ U L' x - ∑ y, matQU A χ U x y * psiU A χ U L' y) -
          (psiB A χ L' x - ∑ y, matMB A χ x y * psiB A χ L' y) +
          ∑ y, (matQU A χ U x y - matMB A χ x y) * psiB A χ L' y := by
        unfold Δψ deltaPsiU
        simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hid]
      change (∑ m ∈ Finset.range (L' + 1), rowSum (matPow (matQU A χ U) m) x -
          ∑ y, matQU A χ U x y * ∑ m ∈ Finset.range (L' + 1), rowSum (matPow (matQU A χ U) m) y) -
        (∑ m ∈ Finset.range (L' + 1), rowSum (matPow (matMB A χ) m) x -
          ∑ y, matMB A χ x y * ∑ m ∈ Finset.range (L' + 1), rowSum (matPow (matMB A χ) m) y) +
        ∑ y, (matQU A χ U x y - matMB A χ x y) * psiB A χ L' y ≤ _
      rw [hU_eq, hB_eq]
      linarith only [hrow_le]
    have hQB_sum : ∑ y : Fin n, (matQU A χ U x y - matMB A χ x y) * psiB A χ L' y =
        if x ∈ U then alphaTilt * psiB A χ L' (A true x) else 0 := by
      by_cases hxU : x ∈ U
      · have hxR : χ x = false := hU_red x hxU
        have hdiff_entry : ∀ y : Fin n,
            matQU A χ U x y - matMB A χ x y = if A true x = y then alphaTilt else 0 := by
          intro y; unfold matQU matMB; simp [hxU, hxR]
        simp_rw [hdiff_entry]
        rw [if_pos hxU]
        simp [Finset.sum_ite_eq]
      · have hdiff_entry : ∀ y : Fin n, matQU A χ U x y - matMB A χ x y = 0 := by
          intro y; unfold matQU matMB; simp [hxU]
        simp_rw [hdiff_entry, zero_mul, Finset.sum_const_zero, if_neg hxU]
    have hPQ_sum : ∑ y : Fin n, (matP A x y - matQU A χ U x y) * Δψ y =
        if χ x = false ∧ x ∉ U then alphaTilt * Δψ (A true x) else 0 := by
      by_cases hRU : χ x = false ∧ x ∉ U
      · have hdiff_entry : ∀ y : Fin n,
            matP A x y - matQU A χ U x y = if A true x = y then alphaTilt else 0 := by
          intro y; unfold matP matQU; simp [hRU.1, hRU.2]
        simp_rw [hdiff_entry]
        rw [if_pos hRU]
        simp [Finset.sum_ite_eq]
      · have hdiff_entry : ∀ y : Fin n, matP A x y - matQU A χ U x y = 0 := by
          intro y; unfold matP matQU
          have hdisj : χ x = true ∨ x ∈ U := by
            by_cases hx : χ x = true
            · exact Or.inl hx
            · right; by_contra hxU; exact hRU ⟨Bool.eq_false_iff.mpr hx, hxU⟩
          simp [hdisj]
        simp_rw [hdiff_entry, zero_mul, Finset.sum_const_zero, if_neg hRU]
    have hPQ_id : (Δψ x - ∑ y : Fin n, matP A x y * Δψ y) +
        (if χ x = false ∧ x ∉ U then alphaTilt * Δψ (A true x) else 0) =
        Δψ x - ∑ y : Fin n, matQU A χ U x y * Δψ y := by
      rw [← hPQ_sum]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hPQ_id]
    have hrhs : (if x ∈ U then alphaTilt * psiB A χ L' (A true x) else 0) ≤
        if x ∈ U then alphaTilt * psiB A χ (L_max n) (A true x) else 0 := by
      split_ifs
      · exact mul_le_mul_of_nonneg_left (psiB_mono_L A χ hL' _) (le_of_lt alphaTilt_pos)
      · exact le_rfl
    linarith only [hdiff_Q, hQB_sum, hrhs]
  -- Multiply by `μ x ≥ 0` and sum over `x : Fin n`
  have hweighted := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (hstep x) (muDist_nonneg A (t1Param n) x))
  have h1 : ∑ x : Fin n, μ x * (Δψ x - ∑ y : Fin n, matP A x y * Δψ y) =
      ∑ y : Fin n, (muDist A (t1Param n) y - muDist A (t1Param n + 1) y) * Δψ y := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    have hswap : ∑ x : Fin n, ∑ y : Fin n, μ x * (matP A x y * Δψ y) =
        ∑ y : Fin n, ∑ x : Fin n, μ x * (matP A x y * Δψ y) := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [muDist_succ, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  have htv : ∑ y : Fin n, (muDist A (t1Param n + 1) y - muDist A (t1Param n) y) * Δψ y ≤
      ((L_max n : ℝ) + 1) * tvDist (muDist A (t1Param n)) (muDist A (t1Param n + 1)) := by
    refine sum_diff_mul_le_tvDist (sum_muDist A (t1Param n)) (sum_muDist A (t1Param n + 1))
      (deltaPsiU_nonneg A χ U L') (fun y => ?_)
    have hL'R : (L' : ℝ) ≤ (L_max n : ℝ) := Nat.cast_le.mpr hL'
    linarith only [deltaPsiU_le A χ U L' y, hL'R]
  have h2 : ∑ x : Fin n, μ x * (if χ x = false ∧ x ∉ U then alphaTilt * Δψ (A true x) else 0) =
      alphaTilt * ∑ v ∈ Finset.univ.filter (fun v => χ v = false ∧ v ∉ U),
        μ v * Δψ (A true v) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> ring
  have h3 : ∑ x : Fin n, μ x * (if x ∈ U then alphaTilt * psiB A χ (L_max n) (A true x) else 0) =
      alphaTilt * ∑ u ∈ U, μ u * psiB A χ (L_max n) (A true u) := by
    rw [Finset.mul_sum]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun x : Fin n => x ∈ U) = U := by
      ext x; simp
    rw [hfilt]
    refine Finset.sum_congr rfl (fun u _ => by ring)
  have h4 : ∑ v ∈ Finset.univ.filter (fun v => χ v = false ∧ v ∉ U),
        underlineMu A (t1Param n) v * Δψ (A true v) ≤
      ∑ v ∈ Finset.univ.filter (fun v => χ v = false ∧ v ∉ U),
        μ v * Δψ (A true v) :=
    Finset.sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_right (underlineMu_le_muDist A (t1Param n) v)
        (deltaPsiU_nonneg A χ U L' _))
  have h5 : ∑ x : Fin n, μ x * ((Δψ x - ∑ y : Fin n, matP A x y * Δψ y) +
        (if χ x = false ∧ x ∉ U then alphaTilt * Δψ (A true x) else 0)) =
      (∑ x : Fin n, μ x * (Δψ x - ∑ y : Fin n, matP A x y * Δψ y)) +
      (∑ x : Fin n, μ x * (if χ x = false ∧ x ∉ U then alphaTilt * Δψ (A true x) else 0)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hneg : ∑ y : Fin n, (muDist A (t1Param n) y - muDist A (t1Param n + 1) y) * Δψ y =
      -(∑ y : Fin n, (muDist A (t1Param n + 1) y - muDist A (t1Param n) y) * Δψ y) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  have h4' := mul_le_mul_of_nonneg_left h4 (le_of_lt alphaTilt_pos)
  linarith only [hweighted, h5, h1, hneg, htv, h2, h3, h4']

/-- Corrected Theorem 5.3(2) with explicit positive-fiber-weight (`hdenom`) and
revealed-transition measurability (`hrev`) hypotheses. -/
private lemma theorem5_3_resolvent_bound_aux {n L_tot : ℕ} [NeZero n] (hn : N0 ≤ n)
    {Ω_aux : Type*} [Fintype Ω_aux] (S : DeferredRevealSchedule n L_tot Ω_aux)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 1 / 100000)
    (t : Fin (L_tot + 1)) (ω : BinaryDFA n × (Fin n → Bool) × Ω_aux)
    (hdenom : 0 < open Classical in
      ∑ ω' ∈ Finset.univ.filter (fun ω' => S.obs t ω' = S.obs t ω), S.jointProb.weight ω')
    (hrev : ∀ ω', S.obs t ω' = S.obs t ω →
      ∀ u ∈ S.U_rev t ω, ω'.1 true u = ω.1 true u)
    (hres : eventGres S ε t ω)
    (hU : ((S.U_rev t ω).card : ℝ) ≤ ε * (n : ℝ))
    (L : ℕ) (hL1 : 1 ≤ L) (hL2 : L ≤ L_max n - 1) :
    (∑ x : Fin n, deltaPsiU ω.1 ω.2.1 (S.U_rev t ω) (L + 1) x) / (n : ℝ) ≤
      78 * Real.sqrt ε + 1 / 10000 := by
  classical
  let P := S.jointProb
  let π := S.obs t
  let U := S.U_rev t ω
  let L' := L + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL'_le : L' ≤ L_max n := by
    have hLmax_pos : 1 ≤ L_max n := by
      have h500 : 500 ≤ log2Real n := log2Real_ge_500 hn
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmax : (2 : ℝ) ≤ max 2 (log2Real n) := le_max_left _ _
      have hlog_ge : 1 ≤ Real.log (max 2 (log2Real n)) / Real.log 2 := by
        rw [one_le_div hlog2_pos]
        exact Real.log_le_log (by norm_num) hmax
      have hprod : (1 : ℝ) ≤ 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) := by
        nlinarith only [h500, hlog_ge]
      unfold L_max
      exact Nat.le_ceil _ |> fun h => Nat.one_le_iff_ne_zero.mpr (by
        intro hz; rw [hz, Nat.cast_zero] at h; linarith only [h, hprod])
    omega
  let F := Finset.univ.filter (fun ω' => π ω' = π ω)
  let denom : ℝ := ∑ ω' ∈ F, P.weight ω'
  have hdenom_pos : 0 < denom := by
    convert hdenom using 1
  have hdenom_ne : denom ≠ 0 := ne_of_gt hdenom_pos
  -- Helper: `condExpect` on `F` as a normalized weighted average
  have hCE_eq : ∀ f : (BinaryDFA n × (Fin n → Bool) × Ω_aux) → ℝ,
      P.condExpect π f ω = (∑ ω' ∈ F, P.weight ω' * f ω') / denom := by
    intro f
    unfold FinProb.condExpect
    have hF : Finset.univ.filter (fun ω' => π ω' = π ω) = F := rfl
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h => (hdenom_ne (by convert h using 1)).elim)]
  have hCE_const : ∀ c : ℝ, P.condExpect π (fun _ => c) ω = c := by
    intro c
    rw [hCE_eq, ← Finset.sum_mul, mul_div_cancel_left₀ c hdenom_ne]
  have hCE_add : ∀ f g, P.condExpect π (fun ω' => f ω' + g ω') ω =
      P.condExpect π f ω + P.condExpect π g ω := by
    intro f g
    simp_rw [hCE_eq, mul_add, Finset.sum_add_distrib, add_div]
  have hCE_const_mul : ∀ c f, P.condExpect π (fun ω' => c * f ω') ω =
      c * P.condExpect π f ω := by
    intro c f
    simp_rw [hCE_eq, mul_left_comm (P.weight _), ← Finset.mul_sum, mul_div_assoc]
  have hCE_sum : ∀ (s : Finset (Fin n)) (f : Fin n → _ → ℝ),
      P.condExpect π (fun ω' => ∑ i ∈ s, f i ω') ω = ∑ i ∈ s, P.condExpect π (f i) ω := by
    intro s f
    simp_rw [hCE_eq, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  have hCE_sq_le : ∀ f, (P.condExpect π f ω) ^ 2 ≤ P.condExpect π (fun ω' => f ω' ^ 2) ω := by
    intro f
    rw [hCE_eq, hCE_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun ω' => Real.sqrt (P.weight ω'))
      (fun ω' => Real.sqrt (P.weight ω') * f ω')
    have h1 : ∑ ω' ∈ F, Real.sqrt (P.weight ω') * (Real.sqrt (P.weight ω') * f ω') =
        ∑ ω' ∈ F, P.weight ω' * f ω' :=
      Finset.sum_congr rfl (fun ω' _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (P.nonneg ω')])
    have h2 : ∑ ω' ∈ F, Real.sqrt (P.weight ω') ^ 2 = denom :=
      Finset.sum_congr rfl (fun ω' _ => Real.sq_sqrt (P.nonneg ω'))
    have h3 : ∑ ω' ∈ F, (Real.sqrt (P.weight ω') * f ω') ^ 2 =
        ∑ ω' ∈ F, P.weight ω' * f ω' ^ 2 :=
      Finset.sum_congr rfl (fun ω' _ => by
        rw [mul_pow, Real.sq_sqrt (P.nonneg ω')])
    rw [h1, h2, h3] at hcs
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hdenom_pos) hdenom_pos]
    nlinarith only [hcs, hdenom_pos]
  -- Fiber invariance of `δ_a, χ, δ_b|_{B ∪ U}, U_rev, psiB, deltaPsiU`
  have hobs0 : ∀ ω' ∈ F, S.obs 0 ω' = S.obs 0 ω := by
    intro ω' hω'
    have hπ := (Finset.mem_filter.mp hω').2
    -- `0 ≤ t` by induction
    have href0 : ∀ (k : ℕ) (hk : k < L_tot + 1),
        S.obs ⟨k, hk⟩ ω' = S.obs ⟨k, hk⟩ ω → S.obs 0 ω' = S.obs 0 ω := by
      intro k
      induction k with
      | zero => intro _ h; exact h
      | succ k ih =>
        intro hk h
        exact ih (Nat.lt_of_succ_lt hk) (S.refining ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ω' ω h)
    exact href0 t.val t.isLt hπ
  have hblue_eq : ∀ ω' ∈ F, blueObs ω'.1 ω'.2.1 = blueObs ω.1 ω.2.1 :=
    fun ω' hω' => S.blue_meas ω' ω (hobs0 ω' hω')
  have hfa_eq : ∀ ω' ∈ F, ω'.1 false = ω.1 false := fun ω' hω' =>
    congrArg Prod.fst (hblue_eq ω' hω')
  have hchi_eq : ∀ ω' ∈ F, ω'.2.1 = ω.2.1 := fun ω' hω' =>
    congrArg (fun x => x.2.1) (hblue_eq ω' hω')
  have hfb_B_eq : ∀ ω' ∈ F, ∀ v, ω.2.1 v = true → ω'.1 true v = ω.1 true v := by
    intro ω' hω' v hv
    have h3 := congrFun (congrArg (fun x => x.2.2) (hblue_eq ω' hω')) v
    dsimp [blueObs] at h3
    rw [hchi_eq ω' hω', if_pos hv, if_pos hv] at h3
    exact Option.some.inj h3
  have hU_eq : ∀ ω' ∈ F, S.U_rev t ω' = U := fun ω' hω' =>
    S.U_rev_adapted t ω' ω (Finset.mem_filter.mp hω').2
  have hMB_eq : ∀ ω' ∈ F, matMB ω'.1 ω'.2.1 = matMB ω.1 ω.2.1 := by
    intro ω' hω'
    funext x y; unfold matMB
    rw [hfa_eq ω' hω', hchi_eq ω' hω']
    by_cases hx : ω.2.1 x = true
    · rw [hfb_B_eq ω' hω' x hx]
    · simp [hx]
  have hQU_eq : ∀ ω' ∈ F, matQU ω'.1 ω'.2.1 U = matQU ω.1 ω.2.1 U := by
    intro ω' hω'
    funext x y; unfold matQU
    rw [hfa_eq ω' hω', hchi_eq ω' hω']
    by_cases hx : ω.2.1 x = true ∨ x ∈ U
    · rcases hx with hB | hU'
      · rw [hfb_B_eq ω' hω' x hB]
      · rw [hrev ω' (Finset.mem_filter.mp hω').2 x hU']
    · simp [hx]
  have hpsiB_eq : ∀ ω' ∈ F, psiB ω'.1 ω'.2.1 (L_max n) = psiB ω.1 ω.2.1 (L_max n) := by
    intro ω' hω'; funext x; unfold psiB; rw [hMB_eq ω' hω']
  have hΔψ_eq : ∀ ω' ∈ F, deltaPsiU ω'.1 ω'.2.1 U L' = deltaPsiU ω.1 ω.2.1 U L' := by
    intro ω' hω'; funext x; unfold deltaPsiU psiU psiB; rw [hQU_eq ω' hω', hMB_eq ω' hω']
  -- Unrevealed independence: for `v ∈ R \ U`, `E[underlineMu(v) * Δψ(δ_b(v)) | obs t] = E[underlineMu(v) | obs t] * (∑ Δψ)/n`
  let Δψ := deltaPsiU ω.1 ω.2.1 U L'
  have hunrev_factor : ∀ v : Fin n, ω.2.1 v = false → v ∉ U →
      P.condExpect π (fun ω' => underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v)) ω =
        P.condExpect π (fun ω' => underlineMu ω'.1 (t1Param n) v) ω *
          ((∑ y : Fin n, Δψ y) / (n : ℝ)) := by
    intro v hvR hvU
    rw [hCE_eq, hCE_eq]
    -- Re-index `F` by overwriting `δ_b(v)` to `y : Fin n`
    let upd (ω' : BinaryDFA n × (Fin n → Bool) × Ω_aux) (y : Fin n) :
        BinaryDFA n × (Fin n → Bool) × Ω_aux :=
      (fun c x => if c = true ∧ x = v then y else ω'.1 c x, ω'.2.1, ω'.2.2)
    have hupd_mem : ∀ ω' ∈ F, ∀ y : Fin n, upd ω' y ∈ F := by
      intro ω' hω' y
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hπ' := (Finset.mem_filter.mp hω').2
      have hind := S.unrevealed_indep t ω' (upd ω' y)
        (by funext x; simp [upd]) rfl rfl (fun w hw => by
          have hw_ne : w ≠ v := by
            rintro rfl
            rcases hw with hB | hU'
            · rw [hchi_eq ω' hω'] at hB; rw [hvR] at hB; exact Bool.false_ne_true hB
            · rw [hU_eq ω' hω'] at hU'; exact hvU hU'
          simp [upd, hw_ne])
      exact hind.symm.trans hπ'
    have hupd_wt : ∀ ω' y, P.weight (upd ω' y) = P.weight ω' := fun _ _ => rfl
    have hupd_uMu : ∀ ω' y, underlineMu (upd ω' y).1 (t1Param n) v = underlineMu ω'.1 (t1Param n) v := by
      intro ω' y
      unfold underlineMu
      have hdel : matPDelB (upd ω' y).1 v = matPDelB ω'.1 v := by
        funext x z; unfold matPDelB
        by_cases hxv : x = v <;> simp [upd, hxv]
      rw [hdel]
    -- Bijection `ω' ↦ upd ω' y` on `F`? Wait: it's not injective on `F`, rather `ω' ↦ (upd ω' y, ω'.1 true v)`!
    -- Even simpler: for each `y : Fin n`, `∑ ω' ∈ F, P.weight ω' * underlineMu ω'.1 t₁ v * Δψ (ω'.1 true v)`
    -- equals `∑ ω' ∈ F, P.weight ω' * underlineMu ω'.1 t₁ v * Δψ y` via the bijection `ω' ↦ swap(ω', y)`!
    -- Specifically, for any `δ : Fin n`, `ω' ↦ upd ω' (ω'.1 true v + δ)` IS a bijection on `F`!
    have hshift : ∀ δ : Fin n,
        ∑ ω' ∈ F, P.weight ω' * (underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v)) =
        ∑ ω' ∈ F, P.weight ω' * (underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v + δ)) := by
      intro δ
      refine Finset.sum_bij (fun ω' _ => upd ω' (ω'.1 true v - δ))
        (fun ω' hω' => hupd_mem ω' hω' _)
        (fun ω₁ _ ω₂ _ h => ?_)
        (fun ω' hω' => ⟨upd ω' (ω'.1 true v + δ), hupd_mem ω' hω' _, ?_⟩)
        (fun ω' _ => ?_)
      · have h2 := congrArg Prod.snd h
        have h1 := congrArg Prod.fst h
        refine Prod.ext (funext fun c => funext fun x => ?_) h2
        have hx := congrFun (congrFun h1 c) x
        dsimp [upd] at hx
        split_ifs at hx with hcv
        · rcases hcv with ⟨rfl, rfl⟩
          exact sub_left_inj.mp hx
        · exact hx
      · refine Prod.ext (funext fun c => funext fun x => ?_) rfl
        dsimp [upd]
        by_cases hcv : c = true ∧ x = v
        · rcases hcv with ⟨rfl, rfl⟩; simp
        · simp [hcv]
      · rw [hupd_wt, hupd_uMu]
        simp [upd]
    have havg : (n : ℝ) * ∑ ω' ∈ F, P.weight ω' * (underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v)) =
        (∑ ω' ∈ F, P.weight ω' * underlineMu ω'.1 (t1Param n) v) * ∑ y : Fin n, Δψ y := by
      calc (n : ℝ) * ∑ ω' ∈ F, P.weight ω' * (underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v))
          = ∑ δ : Fin n, ∑ ω' ∈ F, P.weight ω' * (underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ δ : Fin n, ∑ ω' ∈ F, P.weight ω' * (underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v + δ)) :=
            Finset.sum_congr rfl (fun δ _ => hshift δ)
        _ = ∑ ω' ∈ F, ∑ δ : Fin n, P.weight ω' * (underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v + δ)) :=
            Finset.sum_comm
        _ = ∑ ω' ∈ F, (P.weight ω' * underlineMu ω'.1 (t1Param n) v) * ∑ y : Fin n, Δψ y := by
            refine Finset.sum_congr rfl (fun ω' _ => ?_)
            have hre : ∑ δ : Fin n, Δψ (ω'.1 true v + δ) = ∑ y : Fin n, Δψ y :=
              Equiv.sum_comp (Equiv.addLeft (ω'.1 true v)) Δψ
            rw [← hre, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun δ _ => by ring)
        _ = (∑ ω' ∈ F, P.weight ω' * underlineMu ω'.1 (t1Param n) v) * ∑ y : Fin n, Δψ y :=
            (Finset.sum_mul _ _ _).symm
    have hdiv : ∑ ω' ∈ F, P.weight ω' * (underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v)) =
        (∑ ω' ∈ F, P.weight ω' * underlineMu ω'.1 (t1Param n) v) * ((∑ y : Fin n, Δψ y) / (n : ℝ)) := by
      rw [← mul_div_assoc, eq_div_iff (ne_of_gt hn_pos), mul_comm]
      exact havg
    rw [hdiv, mul_div_right_comm]
  -- Take conditional expectation of `resolvent_det_ineq` over `F`
  have hineq_F : P.condExpect π (fun ω' =>
      alphaTilt * ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
        underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v)) ω ≤
    P.condExpect π (fun ω' =>
      alphaTilt * ∑ u ∈ U, muDist ω'.1 (t1Param n) u * psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) +
        ((L_max n : ℝ) + 1) * tvDist (muDist ω'.1 (t1Param n)) (muDist ω'.1 (t1Param n + 1))) ω := by
    rw [hCE_eq, hCE_eq]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ω' hω' =>
      mul_le_mul_of_nonneg_left ?_ (P.nonneg ω'))) (le_of_lt hdenom_pos)
    have hdet := resolvent_det_ineq ω'.1 ω'.2.1 U (fun u hu => by
      rw [hchi_eq ω' hω']; exact S.U_rev_red t ω u hu) L' hL'_le
    rw [hΔψ_eq ω' hω', hpsiB_eq ω' hω', hchi_eq ω' hω'] at hdet
    have hsum_u : ∑ u ∈ U, muDist ω'.1 (t1Param n) u * psiB ω.1 ω.2.1 (L_max n) (ω'.1 true u) =
        ∑ u ∈ U, muDist ω'.1 (t1Param n) u * psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) :=
      Finset.sum_congr rfl (fun u hu => by rw [hrev ω' (Finset.mem_filter.mp hω').2 u hu])
    rw [hsum_u] at hdet
    exact hdet
  -- Extract bounds from `hres`
  have hS2 : P.condExpect π (fun ω' => (n : ℝ) * l2NormSq (muDist ω'.1 (t1Param n))) ω ≤ 227 / 100 := by
    have h1 : ∀ ω' : BinaryDFA n × (Fin n → Bool) × Ω_aux,
        (n : ℝ) * l2NormSq (muDist ω'.1 (t1Param n)) ≤
        max ((n : ℝ) * l2NormSq (muDist ω'.1 (t1Param n)) - 222 / 100) 0 + 222 / 100 :=
      fun ω' => by linarith only [le_max_left ((n : ℝ) * l2NormSq (muDist ω'.1 (t1Param n)) - 222 / 100) 0]
    have h2 := P.condExpect_mono π h1 ω
    rw [hCE_add, hCE_const] at h2
    linarith only [h2, hres.1]
  have hRed : (243 / 1000 : ℝ) ≤
      P.condExpect π (fun ω' => ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false),
        muDist ω'.1 (t1Param n) v) ω := by
    have h1 : ∀ ω' ∈ F,
        (247 / 1000 : ℝ) - max ((247 / 1000 : ℝ) -
          ∑ v ∈ Finset.univ.filter (fun v => ω'.2.1 v = false), muDist ω'.1 (t1Param n) v) 0 ≤
        ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false), muDist ω'.1 (t1Param n) v := by
      intro ω' hω'
      rw [hchi_eq ω' hω']
      linarith only [le_max_left ((247 / 1000 : ℝ) -
        ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false), muDist ω'.1 (t1Param n) v) 0]
    have h2 : (247 / 1000 : ℝ) - P.condExpect π (fun ω' => max ((247 / 1000 : ℝ) -
        ∑ v ∈ Finset.univ.filter (fun v => ω'.2.1 v = false), muDist ω'.1 (t1Param n) v) 0) ω ≤
        P.condExpect π (fun ω' => ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false),
          muDist ω'.1 (t1Param n) v) ω := by
      have hc : (247 / 1000 : ℝ) = (∑ ω' ∈ F, P.weight ω' * (247 / 1000 : ℝ)) / denom := by
        rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hdenom_ne]
      rw [hCE_eq, hCE_eq]
      conv_lhs => arg 1; rw [hc]
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hdenom_pos)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum (fun ω' hω' => ?_)
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h1 ω' hω') (P.nonneg ω')
    linarith only [h2, hres.2.1]
  have hRet : P.condExpect π (fun ω' => returnMassH ω'.1 (t1Param n)) ω ≤ 4 / 1000 := by
    have h1 : ∀ ω' : BinaryDFA n × (Fin n → Bool) × Ω_aux, returnMassH ω'.1 (t1Param n) ≤
        max (returnMassH ω'.1 (t1Param n) - 2 / 1000) 0 + 2 / 1000 :=
      fun ω' => by linarith only [le_max_left (returnMassH ω'.1 (t1Param n) - 2 / 1000) 0]
    have h2 := P.condExpect_mono π h1 ω
    rw [hCE_add, hCE_const] at h2
    linarith only [h2, hres.2.2.1]
  have hTV : P.condExpect π (fun ω' =>
      ((L_max n : ℝ) + 1) * tvDist (muDist ω'.1 (t1Param n)) (muDist ω'.1 (t1Param n + 1))) ω ≤
      5 / 1000000 := by
    have h1 : ∀ ω' : BinaryDFA n × (Fin n → Bool) × Ω_aux, ((L_max n : ℝ) + 1) *
        tvDist (muDist ω'.1 (t1Param n)) (muDist ω'.1 (t1Param n + 1)) ≤
        max ((((L_max n : ℝ) + 1) *
          tvDist (muDist ω'.1 (t1Param n)) (muDist ω'.1 (t1Param n + 1))) - 2 / 1000000) 0 +
        2 / 1000000 := fun ω' => by
      linarith only [le_max_left ((((L_max n : ℝ) + 1) *
        tvDist (muDist ω'.1 (t1Param n)) (muDist ω'.1 (t1Param n + 1))) - 2 / 1000000) 0]
    have h2 := P.condExpect_mono π h1 ω
    rw [hCE_add, hCE_const] at h2
    linarith only [h2, hres.2.2.2.1]
  -- Bound `∑ u ∈ U, E[μ(u) | obs t]^2 ≤ (227 / 100) / n`
  have hEmu_sq : ∑ u ∈ U, (P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω) ^ 2 ≤
      (227 / 100 : ℝ) / (n : ℝ) := by
    have h1 : ∑ u ∈ U, (P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω) ^ 2 ≤
        ∑ u : Fin n, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u ^ 2) ω := by
      calc ∑ u ∈ U, (P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω) ^ 2
          ≤ ∑ u ∈ U, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u ^ 2) ω :=
            Finset.sum_le_sum (fun u _ => hCE_sq_le _)
        _ ≤ ∑ u : Fin n, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u ^ 2) ω :=
            Finset.sum_le_univ_sum_of_nonneg (fun u => by
              rw [hCE_eq]
              exact div_nonneg (Finset.sum_nonneg (fun ω' _ => mul_nonneg (P.nonneg ω') (sq_nonneg _)))
                (le_of_lt hdenom_pos))
    have h2 : ∑ u : Fin n, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u ^ 2) ω =
        P.condExpect π (fun ω' => l2NormSq (muDist ω'.1 (t1Param n))) ω := (hCE_sum _ _).symm
    have h3 : (n : ℝ) * P.condExpect π (fun ω' => l2NormSq (muDist ω'.1 (t1Param n))) ω ≤ 227 / 100 := by
      rw [← hCE_const_mul]; exact hS2
    rw [le_div_iff₀ hn_pos]
    nlinarith only [h1, h2, h3, hn_pos]
  -- Bound `∑ u ∈ U, E[μ(u) | obs t] ≤ 48 / 10000` (since `√(2.27 * 10^{-5}) < 0.0048`)
  have hmuU_le : ∑ u ∈ U, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω ≤ 48 / 10000 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ))
      (fun u => P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq : (∑ u ∈ U, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω) ^ 2 ≤
        (48 / 10000 : ℝ) ^ 2 := by
      have hU_le : (U.card : ℝ) ≤ (1 / 100000 : ℝ) * (n : ℝ) := by
        nlinarith only [hU, hε2, hn_pos]
      have hcard_nn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
      have hmul : (U.card : ℝ) * ((227 / 100 : ℝ) / (n : ℝ)) ≤
          ((1 / 100000 : ℝ) * (n : ℝ)) * ((227 / 100 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hU_le (by positivity)
      have hsimp : ((1 / 100000 : ℝ) * (n : ℝ)) * ((227 / 100 : ℝ) / (n : ℝ)) = 227 / 10000000 := by
        field_simp [ne_of_gt hn_pos]; norm_num
      have hnum : (227 / 10000000 : ℝ) ≤ (48 / 10000 : ℝ) ^ 2 := by norm_num
      have hcs2 : (U.card : ℝ) * ∑ u ∈ U, (P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω) ^ 2 ≤
          (U.card : ℝ) * ((227 / 100 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hEmu_sq hcard_nn
      linarith only [hcs, hcs2, hmul, hsimp, hnum]
    nlinarith only [hsq]
  -- Lower bound `∑ v ∈ R \ U, E[underlineMu(v) | obs t] ≥ 2342 / 10000`
  have hcoeff_lb : (2342 / 10000 : ℝ) ≤
      ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
        P.condExpect π (fun ω' => underlineMu ω'.1 (t1Param n) v) ω := by
    have hpart : ∀ ω' : BinaryDFA n × (Fin n → Bool) × Ω_aux,
        ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false), muDist ω'.1 (t1Param n) v =
        (∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U), muDist ω'.1 (t1Param n) v) +
        (∑ u ∈ U, muDist ω'.1 (t1Param n) u) := by
      intro ω'
      have hdisj : Disjoint (Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U)) U :=
        Finset.disjoint_left.mpr (fun v hv hvU => (Finset.mem_filter.mp hv).2.2 hvU)
      have hunion : Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U) ∪ U =
          Finset.univ.filter (fun v => ω.2.1 v = false) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hR, _⟩ | hvU)
          · exact hR
          · exact S.U_rev_red t ω v hvU
        · intro hR; by_cases hvU : v ∈ U
          · exact Or.inr hvU
          · exact Or.inl ⟨hR, hvU⟩
      rw [← hunion, Finset.sum_union hdisj]
    have hdiff_le : ∀ ω' : BinaryDFA n × (Fin n → Bool) × Ω_aux,
        ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
          (muDist ω'.1 (t1Param n) v - underlineMu ω'.1 (t1Param n) v) ≤
        returnMassH ω'.1 (t1Param n) := fun ω' =>
      Finset.sum_le_univ_sum_of_nonneg (fun v =>
        sub_nonneg.mpr (underlineMu_le_muDist ω'.1 (t1Param n) v))
    have hE_part : P.condExpect π (fun ω' =>
        ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false), muDist ω'.1 (t1Param n) v) ω =
      (∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
        P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) v) ω) +
      (∑ u ∈ U, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω) := by
      have hfun : (fun ω' : BinaryDFA n × (Fin n → Bool) × Ω_aux =>
          ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false), muDist ω'.1 (t1Param n) v) =
        (fun ω' =>
          (∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U), muDist ω'.1 (t1Param n) v) +
          (∑ u ∈ U, muDist ω'.1 (t1Param n) u)) := funext hpart
      rw [hfun, hCE_add, hCE_sum, hCE_sum]
    have hE_diff : (∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
          P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) v) ω) -
        (∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
          P.condExpect π (fun ω' => underlineMu ω'.1 (t1Param n) v) ω) ≤
        P.condExpect π (fun ω' => returnMassH ω'.1 (t1Param n)) ω := by
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ v, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) v) ω -
          P.condExpect π (fun ω' => underlineMu ω'.1 (t1Param n) v) ω =
          P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) v - underlineMu ω'.1 (t1Param n) v) ω := by
        intro v; simp_rw [hCE_eq, mul_sub, Finset.sum_sub_distrib, sub_div]
      simp_rw [hsub, ← hCE_sum]
      exact P.condExpect_mono π hdiff_le ω
    linarith only [hRed, hE_part, hmuU_le, hE_diff, hRet]
  -- Upper bound `∑ u ∈ U, E[μ(u) | obs t] * psiB(δ_b(u)) ≤ (78 * 2342 / 10000) * √ε`
  have hrhs_U : ∑ u ∈ U, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω *
      psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) ≤ (78 * (2342 / 10000 : ℝ)) * Real.sqrt ε := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq U
      (fun u => P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω)
      (fun u => psiB ω.1 ω.2.1 (L_max n) (ω.1 true u))
    have hpsi_sq : ∑ u ∈ U, psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) ^ 2 ≤ 144 * ε * (n : ℝ) := by
      have h5 := hres.2.2.2.2 hU
      exact (div_le_iff₀ hn_pos).mp h5
    have hprod_le : (∑ u ∈ U, (P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω) ^ 2) *
        (∑ u ∈ U, psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) ^ 2) ≤
        ((227 / 100 : ℝ) / (n : ℝ)) * (144 * ε * (n : ℝ)) :=
      mul_le_mul hEmu_sq hpsi_sq
        (Finset.sum_nonneg (fun u _ => sq_nonneg _)) (by positivity)
    have hsimp : ((227 / 100 : ℝ) / (n : ℝ)) * (144 * ε * (n : ℝ)) = (32688 / 100 : ℝ) * ε := by
      field_simp [ne_of_gt hn_pos]; ring
    have hnum : (32688 / 100 : ℝ) * ε ≤ ((78 * (2342 / 10000 : ℝ)) * Real.sqrt ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε0]
      have hcoef : (32688 / 100 : ℝ) ≤ (78 * (2342 / 10000 : ℝ)) ^ 2 := by norm_num
      nlinarith only [hcoef, hε0]
    have hsq_le : (∑ u ∈ U, P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω *
        psiB ω.1 ω.2.1 (L_max n) (ω.1 true u)) ^ 2 ≤
        ((78 * (2342 / 10000 : ℝ)) * Real.sqrt ε) ^ 2 := by
      linarith only [hcs, hprod_le, hsimp, hnum]
    have hrhs_nn : 0 ≤ (78 * (2342 / 10000 : ℝ)) * Real.sqrt ε := by positivity
    nlinarith only [hsq_le, hrhs_nn]
  -- Assemble LHS and RHS of `hineq_F`
  have hLHS : P.condExpect π (fun ω' =>
      alphaTilt * ∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
        underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v)) ω =
      alphaTilt * (∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
        P.condExpect π (fun ω' => underlineMu ω'.1 (t1Param n) v) ω) *
      ((∑ x : Fin n, Δψ x) / (n : ℝ)) := by
    rw [hCE_const_mul, hCE_sum]
    have hfac : ∀ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
        P.condExpect π (fun ω' => underlineMu ω'.1 (t1Param n) v * Δψ (ω'.1 true v)) ω =
        P.condExpect π (fun ω' => underlineMu ω'.1 (t1Param n) v) ω *
          ((∑ x : Fin n, Δψ x) / (n : ℝ)) := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      exact hunrev_factor v hv'.1 hv'.2
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, mul_assoc]
  have hRHS : P.condExpect π (fun ω' =>
      alphaTilt * ∑ u ∈ U, muDist ω'.1 (t1Param n) u * psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) +
        ((L_max n : ℝ) + 1) * tvDist (muDist ω'.1 (t1Param n)) (muDist ω'.1 (t1Param n + 1))) ω ≤
      alphaTilt * ((78 * (2342 / 10000 : ℝ)) * Real.sqrt ε) + 5 / 1000000 := by
    rw [hCE_add, hCE_const_mul, hCE_sum]
    have hpull : ∀ u ∈ U,
        P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u * psiB ω.1 ω.2.1 (L_max n) (ω.1 true u)) ω =
        P.condExpect π (fun ω' => muDist ω'.1 (t1Param n) u) ω *
          psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) := by
      intro u _
      have hcomm : (fun ω' : BinaryDFA n × (Fin n → Bool) × Ω_aux =>
          muDist ω'.1 (t1Param n) u * psiB ω.1 ω.2.1 (L_max n) (ω.1 true u)) =
        (fun ω' => psiB ω.1 ω.2.1 (L_max n) (ω.1 true u) * muDist ω'.1 (t1Param n) u) := by
        funext ω'; ring
      rw [hcomm, hCE_const_mul, mul_comm]
    rw [Finset.sum_congr rfl hpull]
    have h1 := mul_le_mul_of_nonneg_left hrhs_U (le_of_lt alphaTilt_pos)
    linarith only [h1, hTV]
  have havg_nn : 0 ≤ (∑ x : Fin n, Δψ x) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun x _ => deltaPsiU_nonneg ω.1 ω.2.1 U L' x)) (le_of_lt hn_pos)
  have hLHS_lb : alphaTilt * (2342 / 10000 : ℝ) * ((∑ x : Fin n, Δψ x) / (n : ℝ)) ≤
      alphaTilt * (∑ v ∈ Finset.univ.filter (fun v => ω.2.1 v = false ∧ v ∉ U),
        P.condExpect π (fun ω' => underlineMu ω'.1 (t1Param n) v) ω) *
      ((∑ x : Fin n, Δψ x) / (n : ℝ)) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoeff_lb (le_of_lt alphaTilt_pos)) havg_nn
  have hfinal : alphaTilt * (2342 / 10000 : ℝ) * ((∑ x : Fin n, Δψ x) / (n : ℝ)) ≤
      alphaTilt * ((78 * (2342 / 10000 : ℝ)) * Real.sqrt ε) + 5 / 1000000 := by
    linarith only [hLHS_lb, hLHS, hineq_F, hRHS]
  have halpha : alphaTilt = 9 / 25 := rfl
  rw [halpha] at hfinal
  linarith only [hfinal]

/-- Theorem 5.3(2): On `G_res(t) ∩ {|U_rev(t)| ≤ ε n}`, simultaneously for every
`1 ≤ L ≤ L_max - 1`, `n⁻¹ 1^T Δψ_{U_rev(t), L + 1} ≤ 78 √ε + 10^{-4}`. -/
theorem theorem5_3_resolvent_bound {n L_tot : ℕ} [NeZero n] (hn : N0 ≤ n)
    {Ω_aux : Type*} [Fintype Ω_aux] (S : DeferredRevealSchedule n L_tot Ω_aux)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 1 / 100000)
    (t : Fin (L_tot + 1)) (ω : BinaryDFA n × (Fin n → Bool) × Ω_aux)
    (hdenom : 0 < open Classical in
      ∑ ω' ∈ Finset.univ.filter (fun ω' => S.obs t ω' = S.obs t ω), S.jointProb.weight ω')
    (hres : eventGres S ε t ω)
    (hU : ((S.U_rev t ω).card : ℝ) ≤ ε * (n : ℝ))
    (L : ℕ) (hL1 : 1 ≤ L) (hL2 : L ≤ L_max n - 1) :
    (∑ x : Fin n, deltaPsiU ω.1 ω.2.1 (S.U_rev t ω) (L + 1) x) / (n : ℝ) ≤
      78 * Real.sqrt ε + 1 / 10000 :=
  theorem5_3_resolvent_bound_aux hn S hε0 hε2 t ω hdenom
    (fun ω' hobs u hu => (S.revealed_meas t ω ω' hobs.symm u hu).symm)
    hres hU L hL1 hL2

end SzykulaAvgReset
