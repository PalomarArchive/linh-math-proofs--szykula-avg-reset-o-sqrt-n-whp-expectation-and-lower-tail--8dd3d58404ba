module

public import Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# FinProb: Elementary Finite-Space Probability & Concentration Toolkit

Provides a lightweight, measurability-free finite probability layer (`FinProb Ω`) with
uniform, Bernoulli, product (`pi`, `prod`), and tilted-word laws, finite-partition
conditional expectation (`condExpect`), and complete concentration machinery:
Markov, Chebyshev, Cauchy–Schwarz, Paley–Zygmund, Hoeffding, McDiarmid, Azuma–Hoeffding,
Bernstein, Doob's maximal inequality, multiplicative Chernoff, finite-product entropy
tensorization / KL-duality, and KL–Jensen lower bounds.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Core Finite Probability Structure -/

/-- A probability distribution on a finite type `Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  sum_one : ∑ ω, weight ω = 1

namespace FinProb

variable {Ω Ω₁ Ω₂ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

/-- Probability of an event `E : Ω → Prop`. -/
noncomputable def prob (P : FinProb Ω) (E : Ω → Prop) : ℝ :=
  open Classical in ∑ ω ∈ Finset.univ.filter E, P.weight ω

/-- Expectation of a real-valued function `f : Ω → ℝ`. -/
noncomputable def expect (P : FinProb Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, P.weight ω * f ω

/-- Variance of `f : Ω → ℝ`. -/
noncomputable def variance (P : FinProb Ω) (f : Ω → ℝ) : ℝ :=
  P.expect (fun ω => (f ω - P.expect f) ^ 2)

/-- Uniform probability distribution on a nonempty finite type. -/
noncomputable def uniform [Nonempty Ω] : FinProb Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]

/-- Bernoulli distribution on `Bool` (`true` with probability `p`, `false` with `1 - p`). -/
noncomputable def bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinProb Bool where
  weight b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp

/-- Independent product of two finite distributions. -/
noncomputable def prod (P : FinProb Ω₁) (Q : FinProb Ω₂) : FinProb (Ω₁ × Ω₂) where
  weight x := P.weight x.1 * Q.weight x.2
  nonneg x := mul_nonneg (P.nonneg x.1) (Q.nonneg x.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_one, mul_one]
    exact P.sum_one

/-- Independent product over a finite index type `ι`. -/
noncomputable def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) : FinProb (∀ i, α i) where
  weight x := ∏ i, (P i).weight (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (P i).nonneg (x i))
  sum_one := by
    rw [← Fintype.prod_sum]
    simp [FinProb.sum_one]

/-- Pushforward distribution along an equivalence `e : Ω₁ ≃ Ω₂`. -/
noncomputable def mapEquiv (P : FinProb Ω₁) (e : Ω₁ ≃ Ω₂) : FinProb Ω₂ where
  weight y := P.weight (e.symm y)
  nonneg y := P.nonneg (e.symm y)
  sum_one := by
    rw [Equiv.sum_comp e.symm (fun x => P.weight x)]
    exact P.sum_one

/-- Tilted word distribution `ℙ_α^{⊗ L}` on `Fin L → Bool`. -/
noncomputable def wordDist (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (L : ℕ) : FinProb (Fin L → Bool) :=
  FinProb.pi (fun _ : Fin L => FinProb.bernoulli α h0 h1)

/-! ## Basic Properties of `prob` and `expect` -/

lemma prob_nonneg (P : FinProb Ω) (E : Ω → Prop) : 0 ≤ P.prob E := by
  classical
  exact Finset.sum_nonneg (fun ω _ => P.nonneg ω)

lemma prob_le_one (P : FinProb Ω) (E : Ω → Prop) : P.prob E ≤ 1 := by
  classical
  calc P.prob E = ∑ ω ∈ Finset.univ.filter E, P.weight ω := rfl
    _ ≤ ∑ ω ∈ Finset.univ, P.weight ω :=
        Finset.sum_le_univ_sum_of_nonneg (fun ω => P.nonneg ω)
    _ = 1 := P.sum_one

lemma prob_mono (P : FinProb Ω) {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    P.prob E₁ ≤ P.prob E₂ := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => P.nonneg ω)
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

lemma prob_not (P : FinProb Ω) (E : Ω → Prop) :
    P.prob (fun ω => ¬ E ω) = 1 - P.prob E := by
  classical
  simp only [prob]
  have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Ω)) (p := E) P.weight
  rw [P.sum_one] at h
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), P.weight ω =
      1 - ∑ ω ∈ Finset.univ.filter E, P.weight ω := by linarith
  convert h1 using 1
  congr 1; ext ω; simp

lemma prob_or_le (P : FinProb Ω) (E₁ E₂ : Ω → Prop) :
    P.prob (fun ω => E₁ ω ∨ E₂ ω) ≤ P.prob E₁ + P.prob E₂ := by
  classical
  simp only [prob]
  have hunion : (Finset.univ.filter (fun ω => E₁ ω ∨ E₂ ω)) =
      Finset.univ.filter E₁ ∪ Finset.univ.filter E₂ := by
    ext ω; simp
  have h := Finset.sum_union_inter (s₁ := Finset.univ.filter E₁) (s₂ := Finset.univ.filter E₂)
    (f := P.weight)
  have hinter : 0 ≤ ∑ ω ∈ Finset.univ.filter E₁ ∩ Finset.univ.filter E₂, P.weight ω :=
    Finset.sum_nonneg (fun ω _ => P.nonneg ω)
  have hle : ∑ ω ∈ Finset.univ.filter (fun ω => E₁ ω ∨ E₂ ω), P.weight ω ≤
      ∑ ω ∈ Finset.univ.filter E₁, P.weight ω + ∑ ω ∈ Finset.univ.filter E₂, P.weight ω := by
    rw [hunion]; linarith
  convert hle using 1
  congr 1; ext ω; simp

lemma prob_exists_finset_le {ι : Type*} (P : FinProb Ω) (s : Finset ι)
    (E : ι → Ω → Prop) :
    P.prob (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, P.prob (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [prob]
  | @insert a s ha ih =>
      have hsub : P.prob (fun ω => ∃ i ∈ insert a s, E i ω) ≤
          P.prob (E a) + P.prob (fun ω => ∃ i ∈ s, E i ω) := by
        calc P.prob (fun ω => ∃ i ∈ insert a s, E i ω)
            ≤ P.prob (fun ω => E a ω ∨ ∃ i ∈ s, E i ω) := by
                refine P.prob_mono (fun ω hω => ?_)
                rcases hω with ⟨i, hi, hEi⟩
                rcases Finset.mem_insert.mp hi with rfl | his
                · exact Or.inl hEi
                · exact Or.inr ⟨i, his, hEi⟩
          _ ≤ P.prob (E a) + P.prob (fun ω => ∃ i ∈ s, E i ω) := P.prob_or_le _ _
      rw [Finset.sum_insert ha]
      linarith

lemma prob_eq_expect_indicator (P : FinProb Ω) (E : Ω → Prop) :
    P.prob E = open Classical in P.expect (fun ω => if E ω then (1 : ℝ) else 0) := by
  classical
  simp [prob, expect, Finset.sum_filter]

lemma expect_const (P : FinProb Ω) (c : ℝ) : P.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, P.sum_one]

lemma expect_add (P : FinProb Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

lemma expect_sub (P : FinProb Ω) (f g : Ω → ℝ) :
    P.expect (fun ω => f ω - g ω) = P.expect f - P.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

lemma expect_const_mul (P : FinProb Ω) (c : ℝ) (f : Ω → ℝ) :
    P.expect (fun ω => c * f ω) = c * P.expect f := by
  simp [expect, Finset.mul_sum, mul_left_comm]

lemma expect_mono (P : FinProb Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    P.expect f ≤ P.expect g :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω))

lemma expect_sum {ι : Type*} (P : FinProb Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    P.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

lemma expect_prod_eq_mul (P : FinProb Ω₁) (Q : FinProb Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    (P.prod Q).expect (fun x => f x.1 * g x.2) = P.expect f * Q.expect g := by
  simp only [expect, prod, Fintype.sum_prod_type]
  calc ∑ x : Ω₁, ∑ y : Ω₂, P.weight x * Q.weight y * (f x * g y)
      = ∑ x : Ω₁, (P.weight x * f x) * ∑ y : Ω₂, Q.weight y * g y := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => by ring)
    _ = (∑ x : Ω₁, P.weight x * f x) * ∑ y : Ω₂, Q.weight y * g y := by
          rw [← Finset.sum_mul]

lemma expect_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : ∀ i, α i → ℝ) :
    (FinProb.pi P).expect (fun x => ∏ i, f i (x i)) = ∏ i, (P i).expect (f i) := by
  simp only [expect, pi]
  calc ∑ x : ∀ i, α i, (∏ i, (P i).weight (x i)) * ∏ i, f i (x i)
      = ∑ x : ∀ i, α i, ∏ i, ((P i).weight (x i) * f i (x i)) := by
          refine Finset.sum_congr rfl (fun x _ => (Finset.prod_mul_distrib).symm)
    _ = ∏ i, ∑ y : α i, (P i).weight y * f i y :=
          (Fintype.prod_sum (fun i y => (P i).weight y * f i y)).symm

/-! ## Conditional Expectation on Finite Partitions -/

/-- Conditional expectation of `f` given a finite observation map `π : Ω → β`. -/
noncomputable def condExpect {β : Type*} (P : FinProb Ω) (π : Ω → β) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  open Classical in
  let denom := ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = π ω), P.weight ω'
  if denom = 0 then 0
  else (∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = π ω), P.weight ω' * f ω') / denom

/-- Conditional probability of an event `E` given `π : Ω → β`. -/
noncomputable def condProb {β : Type*} (P : FinProb Ω) (π : Ω → β) (E : Ω → Prop) (ω : Ω) : ℝ :=
  open Classical in P.condExpect π (fun ω' => if E ω' then 1 else 0) ω

lemma expect_condExpect {β : Type*} (P : FinProb Ω) (π : Ω → β) (f : Ω → ℝ) :
    P.expect (P.condExpect π f) = P.expect f := by
  classical
  simp only [expect]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image π)
    (g := π) (fun ω _ => Finset.mem_image_of_mem π (Finset.mem_univ ω))]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image π)
    (g := π) (fun ω _ => Finset.mem_image_of_mem π (Finset.mem_univ ω))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  set F := Finset.univ.filter (fun ω => π ω = b)
  set W := ∑ ω' ∈ F, P.weight ω'
  have hcond : ∀ ω ∈ F, P.condExpect π f ω =
      if W = 0 then 0 else (∑ ω' ∈ F, P.weight ω' * f ω') / W := by
    intro ω hω
    have hπ : π ω = b := (Finset.mem_filter.mp hω).2
    simp only [condExpect, hπ, F, W]
  calc ∑ ω ∈ F, P.weight ω * P.condExpect π f ω
      = ∑ ω ∈ F, P.weight ω * (if W = 0 then 0 else (∑ ω' ∈ F, P.weight ω' * f ω') / W) :=
          Finset.sum_congr rfl (fun ω hω => by rw [hcond ω hω])
    _ = W * (if W = 0 then 0 else (∑ ω' ∈ F, P.weight ω' * f ω') / W) := by
          rw [← Finset.sum_mul]
    _ = ∑ ω' ∈ F, P.weight ω' * f ω' := by
          by_cases hW : W = 0
          · simp only [hW, ↓reduceIte, zero_mul]
            symm
            refine Finset.sum_eq_zero (fun ω' hω' => ?_)
            have h0 : P.weight ω' = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => P.nonneg x)).mp hW ω' hω'
            simp [h0]
          · simp only [hW, ↓reduceIte, mul_div_cancel₀ _ hW]

lemma condExpect_mono {β : Type*} (P : FinProb Ω) (π : Ω → β) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) (ω : Ω) :
    P.condExpect π f ω ≤ P.condExpect π g ω := by
  classical
  simp only [condExpect]
  split_ifs with hW
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg (fun ω' _ => P.nonneg ω'))
    exact Finset.sum_le_sum (fun ω' _ => mul_le_mul_of_nonneg_left (h ω') (P.nonneg ω'))

lemma condExpect_mul_of_measurable {β : Type*} (P : FinProb Ω) (π : Ω → β)
    (g : β → ℝ) (f : Ω → ℝ) (ω : Ω) :
    P.condExpect π (fun ω' => g (π ω') * f ω') ω = g (π ω) * P.condExpect π f ω := by
  classical
  simp only [condExpect]
  split_ifs with hW
  · ring
  · rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun ω' hω' => ?_)
    have hπ : π ω' = π ω := (Finset.mem_filter.mp hω').2
    rw [hπ]; ring

lemma expect_mul_condExpect_eq {β : Type*} (P : FinProb Ω) (π : Ω → β)
    (g : β → ℝ) (f : Ω → ℝ) :
    P.expect (fun ω => g (π ω) * P.condExpect π f ω) =
      P.expect (fun ω => g (π ω) * f ω) := by
  have h : (fun ω => g (π ω) * P.condExpect π f ω) =
      P.condExpect π (fun ω' => g (π ω') * f ω') := by
    ext ω
    exact (P.condExpect_mul_of_measurable π g f ω).symm
  rw [h]
  exact P.expect_condExpect π _

/-! ## Moment & Classical Concentration Inequalities -/

/-- Markov's inequality. -/
lemma markov (P : FinProb Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    P.prob (fun ω => t ≤ f ω) ≤ P.expect f / t := by
  classical
  rw [le_div_iff₀ ht]
  calc P.prob (fun ω => t ≤ f ω) * t
      = ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), P.weight ω * t := by
          rw [prob, Finset.sum_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), P.weight ω * f ω := by
          refine Finset.sum_le_sum (fun ω hω => ?_)
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (P.nonneg ω)
    _ ≤ ∑ ω ∈ Finset.univ, P.weight ω * f ω :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => mul_nonneg (P.nonneg ω) (hf ω))

/-- Cauchy–Schwarz inequality for finite expectations. -/
lemma expect_mul_sq_le (P : FinProb Ω) (f g : Ω → ℝ) :
    (P.expect (fun ω => f ω * g ω)) ^ 2 ≤
      P.expect (fun ω => f ω ^ 2) * P.expect (fun ω => g ω ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Ω))
    (fun ω => Real.sqrt (P.weight ω) * f ω) (fun ω => Real.sqrt (P.weight ω) * g ω)
  have h1 : (∑ ω : Ω, (Real.sqrt (P.weight ω) * f ω) * (Real.sqrt (P.weight ω) * g ω)) =
      P.expect (fun ω => f ω * g ω) := by
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hsq : Real.sqrt (P.weight ω) * Real.sqrt (P.weight ω) = P.weight ω :=
      Real.mul_self_sqrt (P.nonneg ω)
    calc (Real.sqrt (P.weight ω) * f ω) * (Real.sqrt (P.weight ω) * g ω)
        = (Real.sqrt (P.weight ω) * Real.sqrt (P.weight ω)) * (f ω * g ω) := by ring
      _ = P.weight ω * (f ω * g ω) := by rw [hsq]
  have h2 : (∑ ω : Ω, (Real.sqrt (P.weight ω) * f ω) ^ 2) = P.expect (fun ω => f ω ^ 2) := by
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [mul_pow, Real.sq_sqrt (P.nonneg ω)]
  have h3 : (∑ ω : Ω, (Real.sqrt (P.weight ω) * g ω) ^ 2) = P.expect (fun ω => g ω ^ 2) := by
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [mul_pow, Real.sq_sqrt (P.nonneg ω)]
  rw [h1, h2, h3] at h
  exact h

/-- Paley–Zygmund inequality. -/
lemma paley_zygmund (P : FinProb Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (P.expect f) ^ 2 ≤
      P.expect (fun ω => f ω ^ 2) * P.prob (fun ω => θ * P.expect f < f ω) := by
  classical
  set μ := P.expect f
  have hμ : 0 ≤ μ := Finset.sum_nonneg (fun ω _ => mul_nonneg (P.nonneg ω) (hf ω))
  set ind : Ω → ℝ := fun ω => if θ * μ < f ω then 1 else 0
  have hsplit : ∀ ω, f ω ≤ θ * μ + f ω * ind ω := by
    intro ω
    by_cases h : θ * μ < f ω
    · simp only [ind, h, ↓reduceIte, mul_one]
      have : 0 ≤ θ * μ := mul_nonneg hθ0 hμ
      linarith
    · simp only [ind, h, ↓reduceIte, mul_zero, add_zero]
      exact le_of_not_gt h
  have hE : μ ≤ θ * μ + P.expect (fun ω => f ω * ind ω) := by
    calc μ = P.expect f := rfl
      _ ≤ P.expect (fun ω => θ * μ + f ω * ind ω) := P.expect_mono hsplit
      _ = θ * μ + P.expect (fun ω => f ω * ind ω) := by
            rw [P.expect_add, P.expect_const]
  have hlin : (1 - θ) * μ ≤ P.expect (fun ω => f ω * ind ω) := by linarith
  have hnonneg : 0 ≤ (1 - θ) * μ := mul_nonneg (by linarith) hμ
  have hcs := P.expect_mul_sq_le f ind
  have hind_sq : P.expect (fun ω => ind ω ^ 2) = P.prob (fun ω => θ * μ < f ω) := by
    rw [P.prob_eq_expect_indicator]
    congr 1; ext ω
    by_cases h : θ * μ < f ω <;> simp [ind, h]
  rw [hind_sq] at hcs
  calc (1 - θ) ^ 2 * μ ^ 2
      = ((1 - θ) * μ) ^ 2 := by ring
    _ ≤ (P.expect (fun ω => f ω * ind ω)) ^ 2 :=
          pow_le_pow_left₀ hnonneg hlin 2
    _ ≤ P.expect (fun ω => f ω ^ 2) * P.prob (fun ω => θ * μ < f ω) := hcs

/-- Helper: Hoeffding's elementary analytic inequality
`(1 - p) + p * exp u ≤ exp (p * u + u ^ 2 / 8)` for `p ∈ [0, 1]` and `u : ℝ`. -/
private lemma hoeffding_analytic (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    (1 - p) + p * Real.exp u ≤ Real.exp (p * u + u ^ 2 / 8) := by
  have hpos : ∀ x : ℝ, 0 < (1 - p) + p * Real.exp x := by
    intro x
    rcases eq_or_lt_of_le hp0 with rfl | hp0'
    · simp
    · have : 0 < p * Real.exp x := mul_pos hp0' (Real.exp_pos x)
      linarith
  -- Equivalent to `φ u ≤ 0` where `φ x = log ((1 - p) + p * exp x) - p * x - x^2 / 8`.
  set φ : ℝ → ℝ := fun x => Real.log ((1 - p) + p * Real.exp x) - p * x - x ^ 2 / 8
  set ψ : ℝ → ℝ := fun x => (p * Real.exp x) / ((1 - p) + p * Real.exp x) - p - x / 4
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (ψ x) x := by
    intro x
    have h1 : HasDerivAt (fun t => (1 - p) + p * Real.exp t) (p * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
    have h2 : HasDerivAt (fun t => Real.log ((1 - p) + p * Real.exp t))
        ((p * Real.exp x) / ((1 - p) + p * Real.exp x)) x :=
      h1.log (ne_of_gt (hpos x))
    have h3 : HasDerivAt (fun t => p * t) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h4 : HasDerivAt (fun t => t ^ 2 / 8) (x / 4) x := by
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const (8 : ℝ) using 1
      ring
    exact (h2.sub h3).sub h4
  have hψ_deriv : ∀ x : ℝ,
      HasDerivAt ψ
        (((p * Real.exp x) / ((1 - p) + p * Real.exp x)) *
          (1 - (p * Real.exp x) / ((1 - p) + p * Real.exp x)) - 1 / 4) x := by
    intro x
    have hden_ne : (1 - p) + p * Real.exp x ≠ 0 := ne_of_gt (hpos x)
    have hnum : HasDerivAt (fun t => p * Real.exp t) (p * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun t => (1 - p) + p * Real.exp t) (p * Real.exp x) x := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden hden_ne
    have hlin : HasDerivAt (fun t => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const (4 : ℝ)
    convert (hq.sub_const p).sub hlin using 1
    field_simp [hden_ne]
  have hψ_anti : Antitone ψ := by
    refine antitone_of_deriv_nonpos (fun x => (hψ_deriv x).differentiableAt) (fun x => ?_)
    rw [(hψ_deriv x).deriv]
    set q := (p * Real.exp x) / ((1 - p) + p * Real.exp x)
    have : q * (1 - q) - 1 / 4 = -((q - 1 / 2) ^ 2) := by ring
    rw [this]
    nlinarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_le : φ u ≤ 0 := by
    rcases le_total 0 u with hu | hu
    · have hanti : AntitoneOn φ (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => (hφ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hφ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [(hφ_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        linarith [hψ_anti hx0, hψ0]
      simpa [hφ0] using hanti (Set.mem_Ici.mpr le_rfl) hu hu
    · have hmono : MonotoneOn φ (Set.Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun x _ => (hφ_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hφ_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [(hφ_deriv x).deriv]
        have hx0 : x ≤ 0 := le_of_lt (by simpa [interior_Iic] using hx)
        linarith [hψ_anti hx0, hψ0]
      simpa [hφ0] using hmono hu (Set.mem_Iic.mpr le_rfl) hu
  have hlog : Real.log ((1 - p) + p * Real.exp u) ≤ p * u + u ^ 2 / 8 := by
    dsimp only [φ] at hφ_le
    linarith
  calc (1 - p) + p * Real.exp u
      = Real.exp (Real.log ((1 - p) + p * Real.exp u)) := (Real.exp_log (hpos u)).symm
    _ ≤ Real.exp (p * u + u ^ 2 / 8) := Real.exp_le_exp.mpr hlog

/-- Hoeffding's MGF lemma for bounded random variables on `[a, b]`. -/
lemma hoeffding_mgf (P : FinProb Ω) {f : Ω → ℝ} {a b : ℝ}
    (hfab : ∀ ω, a ≤ f ω ∧ f ω ≤ b) (s : ℝ) :
    P.expect (fun ω => Real.exp (s * (f ω - P.expect f))) ≤
      Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
  have hne : Nonempty Ω := by
    by_contra h
    have : IsEmpty Ω := not_nonempty_iff.mp h
    have := P.sum_one
    simp at this
  obtain ⟨ω₀⟩ := hne
  have hab : a ≤ b := le_trans (hfab ω₀).1 (hfab ω₀).2
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hf_eq : ∀ ω, f ω = a := fun ω => le_antisymm (hfab ω).2 (hfab ω).1
    have hE : P.expect f = a := by
      calc P.expect f = P.expect (fun _ => a) := by congr 1; ext ω; exact hf_eq ω
        _ = a := P.expect_const a
    simp [hf_eq, hE, P.expect_const]
  · have hba : 0 < b - a := sub_pos.mpr hlt
    set μ := P.expect f
    have haμ : a ≤ μ := by
      calc a = P.expect (fun _ => a) := (P.expect_const a).symm
        _ ≤ P.expect f := P.expect_mono (fun ω => (hfab ω).1)
    have hμb : μ ≤ b := by
      calc P.expect f ≤ P.expect (fun _ => b) := P.expect_mono (fun ω => (hfab ω).2)
        _ = b := P.expect_const b
    have hconv : ∀ ω, Real.exp (s * f ω) ≤
        ((b - f ω) / (b - a)) * Real.exp (s * a) + ((f ω - a) / (b - a)) * Real.exp (s * b) := by
      intro ω
      have h1 : 0 ≤ (b - f ω) / (b - a) := div_nonneg (sub_nonneg.mpr (hfab ω).2) hba.le
      have h2 : 0 ≤ (f ω - a) / (b - a) := div_nonneg (sub_nonneg.mpr (hfab ω).1) hba.le
      have hsum : (b - f ω) / (b - a) + (f ω - a) / (b - a) = 1 := by
        field_simp [hba.ne']; ring
      have hcomb : ((b - f ω) / (b - a)) * (s * a) + ((f ω - a) / (b - a)) * (s * b) = s * f ω := by
        field_simp [hba.ne']; ring
      have hc := convexOn_exp.2 (Set.mem_univ (s * a)) (Set.mem_univ (s * b)) h1 h2 hsum
      simpa [smul_eq_mul, hcomb] using hc
    have hEexp : P.expect (fun ω => Real.exp (s * f ω)) ≤
        ((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b) := by
      calc P.expect (fun ω => Real.exp (s * f ω))
          ≤ P.expect (fun ω =>
              ((b - f ω) / (b - a)) * Real.exp (s * a) +
                ((f ω - a) / (b - a)) * Real.exp (s * b)) := P.expect_mono hconv
        _ = ((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b) := by
              simp only [expect, mul_add, Finset.sum_add_distrib]
              have hA : ∑ ω, P.weight ω * ((b - f ω) / (b - a) * Real.exp (s * a)) =
                  (b - μ) / (b - a) * Real.exp (s * a) := by
                have : ∑ ω, P.weight ω * ((b - f ω) / (b - a) * Real.exp (s * a)) =
                    (∑ ω, P.weight ω * (b - f ω)) / (b - a) * Real.exp (s * a) := by
                  rw [Finset.sum_div, Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun ω _ => by ring)
                rw [this]
                have hsub : ∑ ω, P.weight ω * (b - f ω) = b - μ := by
                  change P.expect (fun ω => b - f ω) = b - P.expect f
                  rw [P.expect_sub, P.expect_const]
                rw [hsub]
              have hB : ∑ ω, P.weight ω * ((f ω - a) / (b - a) * Real.exp (s * b)) =
                  (μ - a) / (b - a) * Real.exp (s * b) := by
                have : ∑ ω, P.weight ω * ((f ω - a) / (b - a) * Real.exp (s * b)) =
                    (∑ ω, P.weight ω * (f ω - a)) / (b - a) * Real.exp (s * b) := by
                  rw [Finset.sum_div, Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun ω _ => by ring)
                rw [this]
                have hsub : ∑ ω, P.weight ω * (f ω - a) = μ - a := by
                  change P.expect (fun ω => f ω - a) = P.expect f - a
                  rw [P.expect_sub, P.expect_const]
                rw [hsub]
              rw [hA, hB]
    set p := (μ - a) / (b - a)
    have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr haμ) hba.le
    have hp1 : p ≤ 1 := (div_le_one hba).mpr (by linarith)
    have h1p : 1 - p = (b - μ) / (b - a) := by
      dsimp only [p]; field_simp [hba.ne']; ring
    set u := s * (b - a)
    have hshift : P.expect (fun ω => Real.exp (s * (f ω - μ))) =
        Real.exp (-s * μ) * P.expect (fun ω => Real.exp (s * f ω)) := by
      rw [← P.expect_const_mul]
      congr 1; ext ω
      rw [← Real.exp_add]
      congr 1; ring
    rw [hshift]
    have hstep1 : Real.exp (-s * μ) * P.expect (fun ω => Real.exp (s * f ω)) ≤
        Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := by
      have heq : Real.exp (-s * μ) *
          (((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b)) =
          Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := by
        rw [← h1p]
        have hpu : -p * u = s * a - s * μ := by
          dsimp only [p, u]; field_simp [hba.ne']; ring
        have hsb : -s * μ + s * b = -p * u + u := by
          rw [hpu]; dsimp only [u]; ring
        have hsa : -s * μ + s * a = -p * u := by rw [hpu]; ring
        calc Real.exp (-s * μ) * ((1 - p) * Real.exp (s * a) + p * Real.exp (s * b))
            = (1 - p) * (Real.exp (-s * μ) * Real.exp (s * a)) +
                p * (Real.exp (-s * μ) * Real.exp (s * b)) := by ring
          _ = (1 - p) * Real.exp (-s * μ + s * a) + p * Real.exp (-s * μ + s * b) := by
                rw [← Real.exp_add, ← Real.exp_add]
          _ = (1 - p) * Real.exp (-p * u) + p * Real.exp (-p * u + u) := by
                rw [hsa, hsb]
          _ = Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := by
                rw [Real.exp_add]; ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hEexp (Real.exp_pos _).le
    calc Real.exp (-s * μ) * P.expect (fun ω => Real.exp (s * f ω))
        ≤ Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := hstep1
      _ ≤ Real.exp (-p * u) * Real.exp (p * u + u ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left (hoeffding_analytic p hp0 hp1 u) (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
            rw [← Real.exp_add]
            congr 1; dsimp only [u]; ring

/-- Hoeffding's upper-tail inequality for sums of independent bounded functions. -/
lemma hoeffding_pi_upper {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : ∀ i, α i → ℝ) (a b : ι → ℝ)
    (hfab : ∀ i x, a i ≤ f i x ∧ f i x ≤ b i) {t : ℝ} (ht : 0 ≤ t)
    (hden : 0 < ∑ i, (b i - a i) ^ 2) :
    (FinProb.pi P).prob
      (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, (P i).expect (f i)) ≤
      Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  set D := ∑ i, (b i - a i) ^ 2
  set s := 4 * t / D
  have hs : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hmono : (FinProb.pi P).prob (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, (P i).expect (f i)) ≤
      (FinProb.pi P).prob (fun x =>
        Real.exp (s * t) ≤ Real.exp (s * ((∑ i, f i (x i)) - ∑ i, (P i).expect (f i)))) := by
    refine (FinProb.pi P).prob_mono (fun x hx => ?_)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs)
  have hmarkov := (FinProb.pi P).markov
    (f := fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, (P i).expect (f i))))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos (s * t))
  have hprod : (FinProb.pi P).expect
      (fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, (P i).expect (f i)))) =
      ∏ i, (P i).expect (fun y => Real.exp (s * (f i y - (P i).expect (f i)))) := by
    rw [← expect_pi_prod]
    congr 1; ext x
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have hmgf : ∏ i, (P i).expect (fun y => Real.exp (s * (f i y - (P i).expect (f i)))) ≤
      ∏ i, Real.exp (s ^ 2 * (b i - a i) ^ 2 / 8) := by
    gcongr with i _
    · intro i _
      exact Finset.sum_nonneg (fun y _ => mul_nonneg ((P i).nonneg y) (Real.exp_pos _).le)
    · exact (P i).hoeffding_mgf (hfab i) s
  have hprod_exp : ∏ i, Real.exp (s ^ 2 * (b i - a i) ^ 2 / 8) = Real.exp (s ^ 2 * D / 8) := by
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum]
  calc (FinProb.pi P).prob (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, (P i).expect (f i))
      ≤ (FinProb.pi P).expect
          (fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, (P i).expect (f i)))) /
          Real.exp (s * t) := le_trans hmono hmarkov
    _ ≤ Real.exp (s ^ 2 * D / 8) / Real.exp (s * t) := by
          rw [hprod]
          exact div_le_div_of_nonneg_right (le_trans hmgf hprod_exp.le) (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / D) := by
          rw [← Real.exp_sub]
          congr 1
          dsimp only [s]
          field_simp [hden.ne']
          ring

/-- Helper: resampling one coordinate `i₀` in a product distribution `FinProb.pi P`
does not change the expectation. -/
private lemma expect_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (i₀ : ι) (F : (∀ i, α i) → ℝ) :
    (FinProb.pi P).expect F =
      (FinProb.pi P).expect (fun x => (P i₀).expect (fun y => F (Function.update x i₀ y))) := by
  classical
  set e := Equiv.piSplitAt i₀ α
  have hweight : ∀ x : ∀ i, α i,
      (FinProb.pi P).weight x =
        (P i₀).weight (x i₀) * ∏ j : {j : ι // j ≠ i₀}, (P j.1).weight (x j.1) := by
    intro x
    simp only [FinProb.pi]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (P i).weight (x i)) (Finset.mem_univ i₀)]
    congr 1
    refine Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j => j ≠ i₀)
      (by simp) (fun i => (P i).weight (x i))
  have hLHS : (FinProb.pi P).expect F =
      ∑ p : α i₀ × (∀ j : {j // j ≠ i₀}, α j.1),
        ((P i₀).weight p.1 * ∏ j, (P j.1).weight (p.2 j)) * F (e.symm p) := by
    simp only [expect]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hweight (e.symm p)]
    have h1 : e.symm p i₀ = p.1 := by
      have := e.apply_symm_apply p
      exact congrArg Prod.fst this
    have h2 : ∀ j : {j // j ≠ i₀}, e.symm p j.1 = p.2 j := by
      intro j
      have := e.apply_symm_apply p
      exact congrFun (congrArg Prod.snd this) j
    simp [h1, h2]
  have hRHS : (FinProb.pi P).expect (fun x => (P i₀).expect (fun y => F (Function.update x i₀ y))) =
      ∑ p : α i₀ × (∀ j : {j // j ≠ i₀}, α j.1),
        ((P i₀).weight p.1 * ∏ j, (P j.1).weight (p.2 j)) *
          ∑ y : α i₀, (P i₀).weight y * F (e.symm (y, p.2)) := by
    simp only [expect]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hweight (e.symm p)]
    have h1 : e.symm p i₀ = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
    have h2 : ∀ j : {j // j ≠ i₀}, e.symm p j.1 = p.2 j :=
      fun j => congrFun (congrArg Prod.snd (e.apply_symm_apply p)) j
    have hupd : ∀ y : α i₀, Function.update (e.symm p) i₀ y = e.symm (y, p.2) := by
      intro y
      apply e.injective
      rw [e.apply_symm_apply]
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [e]
      · simp only [e, Equiv.piSplitAt_apply]
        rw [Function.update_of_ne j.2]
        exact h2 j
    simp [h1, h2, hupd]
  rw [hLHS, hRHS, Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc ∑ a : α i₀, ∑ b : ∀ j : {j // j ≠ i₀}, α j.1,
        ((P i₀).weight a * ∏ j, (P j.1).weight (b j)) * F (e.symm (a, b))
      = ∑ b : ∀ j : {j // j ≠ i₀}, α j.1,
          (∏ j, (P j.1).weight (b j)) * ∑ y : α i₀, (P i₀).weight y * F (e.symm (y, b)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by ring)
    _ = ∑ a : α i₀, (P i₀).weight a *
          ∑ b : ∀ j : {j // j ≠ i₀}, α j.1,
            (∏ j, (P j.1).weight (b j)) * ∑ y : α i₀, (P i₀).weight y * F (e.symm (y, b)) := by
            rw [← Finset.sum_mul, (P i₀).sum_one, one_mul]
    _ = ∑ a : α i₀, ∑ b : ∀ j : {j // j ≠ i₀}, α j.1,
          ((P i₀).weight a * ∏ j, (P j.1).weight (b j)) *
            ∑ y : α i₀, (P i₀).weight y * F (e.symm (y, b)) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => by ring)

/-- One-sided upper McDiarmid bounded-differences inequality on a finite product space. -/
lemma mcdiarmid_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : (∀ i, α i) → ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (x : ∀ i, α i) (i : ι) (y : α i),
      |f x - f (Function.update x i y)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) (hden : 0 < ∑ i, c i ^ 2) :
    (FinProb.pi P).prob (fun x => t ≤ f x - (FinProb.pi P).expect f) ≤
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  classical
  set T := Fintype.card ι
  set e : ι ≃ Fin T := Fintype.equivFin ι
  -- Prefix-conditioned Doob martingale `M k x = E_z[f(x_{<k}, z_{≥k})]`.
  let M : (k : ℕ) → (∀ i, α i) → ℝ := fun k x =>
    (FinProb.pi P).expect (fun z => f (fun i => if (e i).1 < k then x i else z i))
  have hM0 : ∀ x, M 0 x = (FinProb.pi P).expect f := by
    intro x
    simp [M]
  have hMT : ∀ x, M T x = f x := by
    intro x
    simp [M, expect_const]
  -- Each step increment `D k x = M (k+1) x - M k x` has mean 0 under resampling `e.symm k`
  -- and range at most `c (e.symm k)`.
  have hmgf_step : ∀ (k : Fin T) (s : ℝ),
      (FinProb.pi P).expect (fun x => Real.exp (s * (M (k.1 + 1) x - M 0 x))) ≤
        Real.exp (s ^ 2 * c (e.symm k) ^ 2 / 8) *
          (FinProb.pi P).expect (fun x => Real.exp (s * (M k.1 x - M 0 x))) := by
    intro k s
    set i₀ := e.symm k
    have hi₀ : (e i₀).1 = k.1 := by simp [i₀]
    rw [expect_pi_update P i₀]
    have hM_indep : ∀ (x : ∀ i, α i) (y : α i₀), M k.1 (Function.update x i₀ y) = M k.1 x := by
      intro x y
      simp only [M]
      congr 1; ext z; congr 1; ext i
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simp [Function.update_of_ne hi]
    have hM_avg : ∀ (x : ∀ i, α i),
        (P i₀).expect (fun y => M (k.1 + 1) (Function.update x i₀ y)) = M k.1 x := by
      intro x
      simp only [M]
      -- Swap the two expectations via `expect_pi_update` on `z`.
      have h1 : (FinProb.pi P).expect (fun z => f (fun i => if (e i).1 < k.1 then x i else z i)) =
          (FinProb.pi P).expect (fun z => (P i₀).expect (fun y =>
            f (fun i => if (e i).1 < k.1 then x i else Function.update z i₀ y i))) :=
        expect_pi_update P i₀ _
      rw [h1]
      -- Commute the two finite sums (`expect` over `P i₀` and `expect` over `FinProb.pi P`).
      simp only [expect, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))
      have harg : (fun i => if (e i).1 < k.1 + 1 then Function.update x i₀ y i else z i) =
          (fun i => if (e i).1 < k.1 then x i else Function.update z i₀ y i) := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · have hne : (e i).1 ≠ k.1 := by
            intro heq
            apply hi
            apply e.injective
            exact Fin.ext (heq.trans hi₀.symm)
          have hiff : (e i).1 < k.1 + 1 ↔ (e i).1 < k.1 := by omega
          simp [hiff, Function.update_of_ne hi]
      rw [harg]; ring
    have hD_osc : ∀ (x : ∀ i, α i) (y₁ y₂ : α i₀),
        M (k.1 + 1) (Function.update x i₀ y₁) - M (k.1 + 1) (Function.update x i₀ y₂) ≤ c i₀ := by
      intro x y₁ y₂
      simp only [M, ← expect_sub]
      calc (FinProb.pi P).expect (fun z =>
              f (fun i => if (e i).1 < k.1 + 1 then Function.update x i₀ y₁ i else z i) -
              f (fun i => if (e i).1 < k.1 + 1 then Function.update x i₀ y₂ i else z i))
          ≤ (FinProb.pi P).expect (fun _ => c i₀) := by
              refine (FinProb.pi P).expect_mono (fun z => ?_)
              set u₁ : ∀ i, α i := fun i =>
                if (e i).1 < k.1 + 1 then Function.update x i₀ y₁ i else z i
              have hu₂ : (fun i => if (e i).1 < k.1 + 1 then Function.update x i₀ y₂ i else z i) =
                  Function.update u₁ i₀ y₂ := by
                ext i
                by_cases hi : i = i₀
                · subst hi; simp [hi₀]
                · simp [u₁, Function.update_of_ne hi]
              rw [hu₂]
              exact le_trans (le_abs_self _) (hdiff u₁ i₀ y₂)
        _ = c i₀ := (FinProb.pi P).expect_const (c i₀)
    have hinner : ∀ x : ∀ i, α i,
        (P i₀).expect (fun y =>
          Real.exp (s * (M (k.1 + 1) (Function.update x i₀ y) - M 0 (Function.update x i₀ y)))) ≤
        Real.exp (s ^ 2 * c i₀ ^ 2 / 8) * Real.exp (s * (M k.1 x - M 0 x)) := by
      intro x
      have hne : Nonempty (α i₀) := by
        by_contra h
        have : IsEmpty (α i₀) := not_nonempty_iff.mp h
        have := (P i₀).sum_one
        simp at this
      have hne_u : (Finset.univ : Finset (α i₀)).Nonempty := Finset.univ_nonempty
      set g : α i₀ → ℝ := fun y => M (k.1 + 1) (Function.update x i₀ y)
      obtain ⟨y_min, _, hy_min⟩ := Finset.exists_min_image Finset.univ g hne_u
      have hgab : ∀ y : α i₀, g y_min ≤ g y ∧ g y ≤ g y_min + c i₀ := fun y =>
        ⟨hy_min y (Finset.mem_univ y), by linarith [hD_osc x y y_min]⟩
      have hhoeff := (P i₀).hoeffding_mgf hgab s
      have hsub_len : g y_min + c i₀ - g y_min = c i₀ := by ring
      rw [hsub_len] at hhoeff
      have hEg : (P i₀).expect g = M k.1 x := hM_avg x
      rw [hEg] at hhoeff
      calc (P i₀).expect (fun y =>
              Real.exp (s * (M (k.1 + 1) (Function.update x i₀ y) - M 0 (Function.update x i₀ y))))
          = Real.exp (s * (M k.1 x - M 0 x)) *
              (P i₀).expect (fun y => Real.exp (s * (g y - M k.1 x))) := by
              rw [← (P i₀).expect_const_mul]
              congr 1; ext y
              rw [← Real.exp_add, hM0, hM0]
              congr 1; ring
        _ ≤ Real.exp (s * (M k.1 x - M 0 x)) * Real.exp (s ^ 2 * c i₀ ^ 2 / 8) :=
              mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos _).le
        _ = Real.exp (s ^ 2 * c i₀ ^ 2 / 8) * Real.exp (s * (M k.1 x - M 0 x)) := mul_comm _ _
    calc (FinProb.pi P).expect (fun x =>
            (P i₀).expect (fun y =>
              Real.exp (s * (M (k.1 + 1) (Function.update x i₀ y) -
                M 0 (Function.update x i₀ y)))))
        ≤ (FinProb.pi P).expect (fun x =>
            Real.exp (s ^ 2 * c i₀ ^ 2 / 8) * Real.exp (s * (M k.1 x - M 0 x))) :=
            (FinProb.pi P).expect_mono hinner
      _ = Real.exp (s ^ 2 * c i₀ ^ 2 / 8) *
            (FinProb.pi P).expect (fun x => Real.exp (s * (M k.1 x - M 0 x))) :=
            (FinProb.pi P).expect_const_mul _ _
  have hmgf_all : ∀ (m : ℕ) (hm : m ≤ T) (s : ℝ),
      (FinProb.pi P).expect (fun x => Real.exp (s * (M m x - M 0 x))) ≤
        Real.exp (s ^ 2 / 8 * ∑ k : Fin m, c (e.symm ⟨k.1, lt_of_lt_of_le k.2 hm⟩) ^ 2) := by
    intro m hm s
    induction m with
    | zero =>
        simp [expect_const]
    | succ m ih =>
        have hm' : m ≤ T := Nat.le_of_succ_le hm
        have hstep := hmgf_step ⟨m, hm⟩ s
        have hih := ih hm'
        calc (FinProb.pi P).expect (fun x => Real.exp (s * (M (m + 1) x - M 0 x)))
            ≤ Real.exp (s ^ 2 * c (e.symm ⟨m, hm⟩) ^ 2 / 8) *
                (FinProb.pi P).expect (fun x => Real.exp (s * (M m x - M 0 x))) := hstep
          _ ≤ Real.exp (s ^ 2 * c (e.symm ⟨m, hm⟩) ^ 2 / 8) *
                Real.exp (s ^ 2 / 8 * ∑ k : Fin m, c (e.symm ⟨k.1, lt_of_lt_of_le k.2 hm'⟩) ^ 2) :=
                mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
          _ = Real.exp (s ^ 2 / 8 *
                ∑ k : Fin (m + 1), c (e.symm ⟨k.1, lt_of_lt_of_le k.2 hm⟩) ^ 2) := by
                rw [← Real.exp_add, Fin.sum_univ_castSucc]
                congr 1
                simp only [Fin.val_castSucc, Fin.val_last]
                ring
  have hsum_c : (∑ k : Fin T, c (e.symm k) ^ 2) = ∑ i : ι, c i ^ 2 :=
    Equiv.sum_comp e.symm (fun i => c i ^ 2)
  set D := ∑ i, c i ^ 2
  set s := 4 * t / D
  have hs : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hmono : (FinProb.pi P).prob (fun x => t ≤ f x - (FinProb.pi P).expect f) ≤
      (FinProb.pi P).prob (fun x =>
        Real.exp (s * t) ≤ Real.exp (s * (f x - (FinProb.pi P).expect f))) :=
    (FinProb.pi P).prob_mono (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs))
  have hmarkov := (FinProb.pi P).markov
    (f := fun x => Real.exp (s * (f x - (FinProb.pi P).expect f)))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos (s * t))
  have hmgfT := hmgf_all T le_rfl s
  simp only [hMT, hM0] at hmgfT
  rw [show (∑ k : Fin T, c (e.symm ⟨k.1, lt_of_lt_of_le k.2 le_rfl⟩) ^ 2) = D by
    simpa [D] using hsum_c] at hmgfT
  calc (FinProb.pi P).prob (fun x => t ≤ f x - (FinProb.pi P).expect f)
      ≤ (FinProb.pi P).expect (fun x => Real.exp (s * (f x - (FinProb.pi P).expect f))) /
          Real.exp (s * t) := le_trans hmono hmarkov
    _ ≤ Real.exp (s ^ 2 / 8 * D) / Real.exp (s * t) :=
          div_le_div_of_nonneg_right hmgfT (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / D) := by
          rw [← Real.exp_sub]
          congr 1
          dsimp only [s]
          field_simp [hden.ne']
          ring

/-- One-sided lower McDiarmid bounded-differences inequality on a finite product space. -/
lemma mcdiarmid_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : (∀ i, α i) → ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (x : ∀ i, α i) (i : ι) (y : α i),
      |f x - f (Function.update x i y)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) (hden : 0 < ∑ i, c i ^ 2) :
    (FinProb.pi P).prob (fun x => t ≤ (FinProb.pi P).expect f - f x) ≤
      Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  have hdiff' : ∀ (x : ∀ i, α i) (i : ι) (y : α i),
      |(-f x) - (-f (Function.update x i y))| ≤ c i := by
    intro x i y
    have : (-f x) - (-f (Function.update x i y)) = -(f x - f (Function.update x i y)) := by ring
    rw [this, abs_neg]
    exact hdiff x i y
  have hEneg : (FinProb.pi P).expect (fun x => -f x) = -(FinProb.pi P).expect f := by
    have := (FinProb.pi P).expect_const_mul (-1) f
    simpa using this
  have h := mcdiarmid_upper P (fun x => -f x) c hc hdiff' ht hden
  have heq : (fun x => t ≤ (FinProb.pi P).expect f - f x) =
      (fun x => t ≤ -f x - (FinProb.pi P).expect (fun x => -f x)) := by
    ext x; rw [hEneg]; ring_nf
  rw [heq]
  exact h

/-- Helper: Bernstein elementary exponential inequality
`exp u - 1 - u ≤ u ^ 2 / (2 * (1 - u / 3))` for `0 ≤ u < 3`. -/
private lemma bernstein_exp_ineq {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u < 3) :
    Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - u / 3)) := by
  have h1u : 0 < 1 - u / 3 := by linarith
  rw [le_div_iff₀ (by linarith)]
  -- Equivalently, `g u ≤ 0` where `g x = (1 - x / 3) * (exp x - 1 - x) - x^2 / 2`.
  set g : ℝ → ℝ := fun x => (1 - x / 3) * (Real.exp x - 1 - x) - x ^ 2 / 2
  set g' : ℝ → ℝ := fun x => (2 / 3 - x / 3) * Real.exp x - 2 / 3 - x / 3
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun t => 1 - t / 3) (-(1 / 3)) x := by
      simpa using ((hasDerivAt_id x).div_const (3 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun t => Real.exp t - 1 - t) (Real.exp x - 1) x := by
      have ha := (Real.hasDerivAt_exp x).sub_const (1 : ℝ)
      exact ha.sub (hasDerivAt_id x)
    have h3 : HasDerivAt (fun t => t ^ 2 / 2) x x := by
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const (2 : ℝ) using 1
      ring
    convert (h1.mul h2).sub h3 using 1
    dsimp only [g']; ring
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' ((1 - x) / 3 * Real.exp x - 1 / 3) x := by
    intro x
    have h1 : HasDerivAt (fun t => 2 / 3 - t / 3) (-(1 / 3)) x := by
      simpa using ((hasDerivAt_id x).div_const (3 : ℝ)).const_sub (2 / 3)
    have h2 := Real.hasDerivAt_exp x
    have h3 : HasDerivAt (fun t => t / 3) (1 / 3) x := by
      simpa using (hasDerivAt_id x).div_const (3 : ℝ)
    convert ((h1.mul h2).sub_const (2 / 3)).sub h3 using 1
    ring
  have hg'_anti : AntitoneOn g' (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hg'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg'_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [(hg'_deriv x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    have hprod_le : (1 - x) * Real.exp x ≤ 1 := by
      have h := Real.add_one_le_exp (-x)
      have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    linarith
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [(hg_deriv x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    linarith [hg'_anti (Set.mem_Ici.mpr le_rfl) hx0 hx0, hg'0]
  have hg0 : g 0 = 0 := by simp [g]
  have hgu : g u ≤ 0 := by simpa [hg0] using hg_anti (Set.mem_Ici.mpr le_rfl) hu0 hu0
  dsimp only [g] at hgu
  linarith

/-- Bernstein's upper-tail inequality for independent bounded nonnegative random variables. -/
lemma bernstein_pi_upper {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : ∀ i, α i → ℝ) {M v t : ℝ}
    (hM : 0 < M) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hbound : ∀ i x, 0 ≤ f i x ∧ f i x ≤ M)
    (hvar : ∑ i, (P i).expect (fun x => f i x ^ 2) ≤ v) :
    (FinProb.pi P).prob
      (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, (P i).expect (f i)) ≤
      Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [prob_le_one]
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · -- When `v = 0`, every `f i` vanishes on the support of `P i`, so the event has probability 0.
    have hzero_i : ∀ i, (P i).expect (fun x => f i x ^ 2) = 0 := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (P j).expect (fun x => f j x ^ 2) :=
        fun j _ => Finset.sum_nonneg (fun x _ => mul_nonneg ((P j).nonneg x) (sq_nonneg _))
      have hsum0 : ∑ j, (P j).expect (fun x => f j x ^ 2) = 0 :=
        le_antisymm hvar (Finset.sum_nonneg hnn)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    have hzero_pt : ∀ i x, (P i).weight x ≠ 0 → f i x = 0 := by
      intro i x hwx
      have hnn : ∀ y ∈ (Finset.univ : Finset (α i)), 0 ≤ (P i).weight y * f i y ^ 2 :=
        fun y _ => mul_nonneg ((P i).nonneg y) (sq_nonneg _)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hzero_i i) x (Finset.mem_univ x)
      rcases mul_eq_zero.mp h0 with hw0 | hf2
      · exact absurd hw0 hwx
      · exact sq_eq_zero_iff.mp hf2
    have hE0 : ∀ i, (P i).expect (f i) = 0 := by
      intro i
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases hwx : (P i).weight x = 0
      · simp [hwx]
      · simp [hzero_pt i x hwx]
    have hprob0 : (FinProb.pi P).prob
        (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, (P i).expect (f i)) = 0 := by
      classical
      simp only [prob]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      by_contra hwx
      have hwx_i : ∀ i, (P i).weight (x i) ≠ 0 := by
        intro i hi
        apply hwx
        simp only [FinProb.pi]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      have hfx : ∀ i, f i (x i) = 0 := fun i => hzero_pt i (x i) (hwx_i i)
      have ht_le := (Finset.mem_filter.mp hx).2
      simp [hfx, hE0] at ht_le
      linarith
    rw [hprob0]
    exact (Real.exp_pos _).le
  · -- Main case: `v > 0` and `t > 0`.
    set denom := v + M * t / 3
    have hdenom : 0 < denom := by positivity
    set s := t / denom
    have hs : 0 < s := div_pos ht_pos hdenom
    have hsM : s * M < 3 := by
      dsimp only [s]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom]
      dsimp only [denom]
      linarith
    have h1sM : 0 < 1 - s * M / 3 := by linarith
    have hmgf_i : ∀ i, (P i).expect (fun y => Real.exp (s * (f i y - (P i).expect (f i)))) ≤
        Real.exp (s ^ 2 * (P i).expect (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) := by
      intro i
      have hpt : ∀ y : α i, Real.exp (s * f i y) ≤
          1 + s * f i y + s ^ 2 * f i y ^ 2 / (2 * (1 - s * M / 3)) := by
        intro y
        have hsy0 : 0 ≤ s * f i y := mul_nonneg hs.le (hbound i y).1
        have hsyM : s * f i y ≤ s * M := mul_le_mul_of_nonneg_left (hbound i y).2 hs.le
        have hsy3 : s * f i y < 3 := lt_of_le_of_lt hsyM hsM
        have hineq := bernstein_exp_ineq hsy0 hsy3
        have hden_le : 2 * (1 - s * M / 3) ≤ 2 * (1 - s * f i y / 3) := by linarith
        have hdiv_le : (s * f i y) ^ 2 / (2 * (1 - s * f i y / 3)) ≤
            (s * f i y) ^ 2 / (2 * (1 - s * M / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hden_le
        have hsq : (s * f i y) ^ 2 = s ^ 2 * f i y ^ 2 := by ring
        rw [hsq] at hineq hdiv_le
        linarith
      have hE : (P i).expect (fun y => Real.exp (s * f i y)) ≤
          1 + s * (P i).expect (f i) +
            s ^ 2 * (P i).expect (fun y => f i y ^ 2) / (2 * (1 - s * M / 3)) := by
        calc (P i).expect (fun y => Real.exp (s * f i y))
            ≤ (P i).expect (fun y =>
                1 + s * f i y + s ^ 2 * f i y ^ 2 / (2 * (1 - s * M / 3))) :=
                (P i).expect_mono hpt
          _ = 1 + s * (P i).expect (f i) +
                s ^ 2 * (P i).expect (fun y => f i y ^ 2) / (2 * (1 - s * M / 3)) := by
                rw [(P i).expect_add, (P i).expect_add, (P i).expect_const,
                  (P i).expect_const_mul]
                have : (fun y => s ^ 2 * f i y ^ 2 / (2 * (1 - s * M / 3))) =
                    (fun y => (s ^ 2 / (2 * (1 - s * M / 3))) * f i y ^ 2) := by
                  ext y; ring
                rw [this, (P i).expect_const_mul]
                ring
      have hE_exp : (P i).expect (fun y => Real.exp (s * f i y)) ≤
          Real.exp (s * (P i).expect (f i) +
            s ^ 2 * (P i).expect (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) := by
        have h1 := Real.add_one_le_exp (s * (P i).expect (f i) +
          s ^ 2 * (P i).expect (fun y => f i y ^ 2) / (2 * (1 - s * M / 3)))
        linarith
      have hshift : (P i).expect (fun y => Real.exp (s * (f i y - (P i).expect (f i)))) =
          Real.exp (-s * (P i).expect (f i)) * (P i).expect (fun y => Real.exp (s * f i y)) := by
        rw [← (P i).expect_const_mul]
        congr 1; ext y; rw [← Real.exp_add]; congr 1; ring
      rw [hshift]
      calc Real.exp (-s * (P i).expect (f i)) * (P i).expect (fun y => Real.exp (s * f i y))
          ≤ Real.exp (-s * (P i).expect (f i)) *
              Real.exp (s * (P i).expect (f i) +
                s ^ 2 * (P i).expect (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) :=
              mul_le_mul_of_nonneg_left hE_exp (Real.exp_pos _).le
        _ = Real.exp (s ^ 2 * (P i).expect (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) := by
              rw [← Real.exp_add]; congr 1; ring
    have hmono : (FinProb.pi P).prob (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, (P i).expect (f i)) ≤
        (FinProb.pi P).prob (fun x =>
          Real.exp (s * t) ≤ Real.exp (s * ((∑ i, f i (x i)) - ∑ i, (P i).expect (f i)))) :=
      (FinProb.pi P).prob_mono (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs.le))
    have hmarkov := (FinProb.pi P).markov
      (f := fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, (P i).expect (f i))))
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos (s * t))
    have hprod : (FinProb.pi P).expect
        (fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, (P i).expect (f i)))) =
        ∏ i, (P i).expect (fun y => Real.exp (s * (f i y - (P i).expect (f i)))) := by
      rw [← expect_pi_prod]
      congr 1; ext x; rw [← Real.exp_sum]; congr 1
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hmgf_prod : ∏ i, (P i).expect (fun y => Real.exp (s * (f i y - (P i).expect (f i)))) ≤
        Real.exp (s ^ 2 * v / (2 * (1 - s * M / 3))) := by
      calc ∏ i, (P i).expect (fun y => Real.exp (s * (f i y - (P i).expect (f i))))
          ≤ ∏ i, Real.exp (s ^ 2 * (P i).expect (fun y => f i y ^ 2) / (2 * (1 - s * M / 3))) := by
              gcongr with i _
              · intro i _
                exact Finset.sum_nonneg (fun y _ => mul_nonneg ((P i).nonneg y) (Real.exp_pos _).le)
              · exact hmgf_i i
        _ = Real.exp (s ^ 2 * (∑ i, (P i).expect (fun y => f i y ^ 2)) / (2 * (1 - s * M / 3))) := by
              rw [← Real.exp_sum]; congr 1
              rw [← Finset.sum_div, ← Finset.mul_sum]
        _ ≤ Real.exp (s ^ 2 * v / (2 * (1 - s * M / 3))) := by
              refine Real.exp_le_exp.mpr ?_
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hvar (sq_nonneg s)) (by linarith)
    calc (FinProb.pi P).prob (fun x => t ≤ (∑ i, f i (x i)) - ∑ i, (P i).expect (f i))
        ≤ (FinProb.pi P).expect
            (fun x => Real.exp (s * ((∑ i, f i (x i)) - ∑ i, (P i).expect (f i)))) /
            Real.exp (s * t) := le_trans hmono hmarkov
      _ ≤ Real.exp (s ^ 2 * v / (2 * (1 - s * M / 3))) / Real.exp (s * t) := by
            rw [hprod]
            exact div_le_div_of_nonneg_right hmgf_prod (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2 / (2 * denom)) := by
            rw [← Real.exp_sub]
            congr 1
            have h1sM_eq : 1 - s * M / 3 = v / denom := by
              dsimp only [s, denom]; field_simp [hdenom.ne']; ring
            rw [h1sM_eq]
            dsimp only [s]
            field_simp [hdenom.ne', hv_pos.ne']
            ring

omit [Fintype Ω] in
/-- Helper: refining filtration implies monotonicity of partition equality. -/
private lemma filtration_refine_le {T : ℕ} {β : Fin (T + 1) → Type*}
    (π : ∀ k : Fin (T + 1), Ω → β k)
    (href : ∀ (k : Fin T) (ω₁ ω₂ : Ω),
      π k.succ ω₁ = π k.succ ω₂ → π k.castSucc ω₁ = π k.castSucc ω₂)
    {j k : Fin (T + 1)} (hjk : j ≤ k) {ω₁ ω₂ : Ω}
    (h : π k ω₁ = π k ω₂) : π j ω₁ = π j ω₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hjk)
  induction d generalizing k with
  | zero =>
      have : j = k := Fin.ext (by omega)
      subst this; exact h
  | succ d ih =>
      have hk_pos : 0 < k.1 := by omega
      let k' : Fin T := ⟨k.1 - 1, by omega⟩
      have hk'_succ : k'.succ = k := Fin.ext (by simp [k']; omega)
      have hprev : π k'.castSucc ω₁ = π k'.castSucc ω₂ :=
        href k' ω₁ ω₂ (hk'_succ.symm ▸ h)
      exact ih (k := k'.castSucc) (Fin.le_def.mpr (by simp [k']; omega)) hprev (by simp [k']; omega)

/-- Helper: a function constant on fibers of `π` factors through `π`. -/
private lemma exists_factor_of_fiber_const {β : Type*} (π : Ω → β) (h : Ω → ℝ)
    (hconst : ∀ ω₁ ω₂, π ω₁ = π ω₂ → h ω₁ = h ω₂) :
    ∃ g : β → ℝ, ∀ ω, h ω = g (π ω) := by
  classical
  refine ⟨fun b => if hb : ∃ ω, π ω = b then h hb.choose else 0, fun ω => ?_⟩
  have hb : ∃ ω', π ω' = π ω := ⟨ω, rfl⟩
  simp only [hb, ↓reduceDIte]
  exact hconst ω hb.choose hb.choose_spec.symm

/-- Helper: conditional expectation of `exp (s * D)` given `π` under boundedness `[a, b]`
and supermartingale condition `condExpect π D ≤ 0` for `s ≥ 0`. -/
private lemma condExpect_exp_le_hoeffding {β : Type*} (P : FinProb Ω) (π : Ω → β)
    {D : Ω → ℝ} {a b s : ℝ} (hD : ∀ ω, a ≤ D ω ∧ D ω ≤ b)
    (hsuper : ∀ ω, P.condExpect π D ω ≤ 0) (hs : 0 ≤ s) (ω : Ω) :
    P.condExpect π (fun ω' => Real.exp (s * D ω')) ω ≤ Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
  classical
  set F := Finset.univ.filter (fun ω' => π ω' = π ω)
  set W := ∑ ω' ∈ F, P.weight ω'
  by_cases hW : W = 0
  · simp only [condExpect, F, W, hW, ↓reduceIte]
    exact (Real.exp_pos _).le
  · have hW_pos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg (fun ω' _ => P.nonneg ω')) (Ne.symm hW)
    let Q : FinProb Ω :=
      { weight := fun ω' => if ω' ∈ F then P.weight ω' / W else 0
        nonneg := fun ω' => by
          split_ifs
          · exact div_nonneg (P.nonneg ω') hW_pos.le
          · exact le_rfl
        sum_one := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
            Finset.univ_inter, ← Finset.sum_div, div_self hW] }
    have hQ_expect : ∀ g : Ω → ℝ, Q.expect g = P.condExpect π g ω := by
      intro g
      simp only [expect, Q, condExpect, F, W, hW, ↓reduceIte]
      calc ∑ ω', (if ω' ∈ F then P.weight ω' / W else 0) * g ω'
          = ∑ ω' ∈ F, P.weight ω' / W * g ω' := by
              simp_rw [ite_mul, zero_mul]
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = (∑ ω' ∈ F, P.weight ω' * g ω') / W := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl (fun ω' _ => by ring)
    have hhoeff := Q.hoeffding_mgf hD s
    have hQD : Q.expect D ≤ 0 := by rw [hQ_expect]; exact hsuper ω
    have hshift : Q.expect (fun ω' => Real.exp (s * D ω')) =
        Real.exp (s * Q.expect D) * Q.expect (fun ω' => Real.exp (s * (D ω' - Q.expect D))) := by
      rw [← Q.expect_const_mul]
      congr 1; ext ω'; rw [← Real.exp_add]; congr 1; ring
    rw [← hQ_expect, hshift]
    calc Real.exp (s * Q.expect D) * Q.expect (fun ω' => Real.exp (s * (D ω' - Q.expect D)))
        ≤ 1 * Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
            refine mul_le_mul ?_ hhoeff
              (Finset.sum_nonneg (fun ω' _ => mul_nonneg (Q.nonneg ω') (Real.exp_pos _).le))
              zero_le_one
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hs hQD)
      _ = Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := one_mul _

/-- Azuma–Hoeffding upper-tail inequality for a finite refining filtration of partitions. -/
lemma azuma_hoeffding_upper {T : ℕ} {β : Fin (T + 1) → Type*}
    (P : FinProb Ω) (π : ∀ k : Fin (T + 1), Ω → β k)
    (href : ∀ (k : Fin T) (ω₁ ω₂ : Ω),
      π k.succ ω₁ = π k.succ ω₂ → π k.castSucc ω₁ = π k.castSucc ω₂)
    (D : Fin T → Ω → ℝ) (a b : Fin T → ℝ)
    (hadapt : ∀ (k : Fin T) (ω₁ ω₂ : Ω), π k.succ ω₁ = π k.succ ω₂ → D k ω₁ = D k ω₂)
    (hbound : ∀ (k : Fin T) (ω : Ω), a k ≤ D k ω ∧ D k ω ≤ b k)
    (hsuper : ∀ (k : Fin T) (ω : Ω), P.condExpect (π k.castSucc) (D k) ω ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) (hden : 0 < ∑ k : Fin T, (b k - a k) ^ 2) :
    P.prob (fun ω => t ≤ ∑ k : Fin T, D k ω) ≤
      Real.exp (-2 * t ^ 2 / ∑ k : Fin T, (b k - a k) ^ 2) := by
  have hmgf : ∀ (m : ℕ) (hm : m ≤ T) {s : ℝ} (hs : 0 ≤ s),
      P.expect (fun ω => Real.exp (s * ∑ k : Fin m, D ⟨k.1, lt_of_lt_of_le k.2 hm⟩ ω)) ≤
        Real.exp (s ^ 2 / 8 * ∑ k : Fin m, (b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ -
          a ⟨k.1, lt_of_lt_of_le k.2 hm⟩) ^ 2) := by
    intro m hm s hs
    induction m with
    | zero =>
        simp [expect_const]
    | succ m ih =>
        have hm' : m ≤ T := Nat.le_of_succ_le hm
        let km : Fin T := ⟨m, hm⟩
        set S : Ω → ℝ := fun ω =>
          Real.exp (s * ∑ k : Fin m, D ⟨k.1, lt_of_lt_of_le k.2 hm'⟩ ω)
        have hS_const : ∀ ω₁ ω₂, π km.castSucc ω₁ = π km.castSucc ω₂ → S ω₁ = S ω₂ := by
          intro ω₁ ω₂ hπ
          dsimp only [S]
          congr 2
          refine Finset.sum_congr rfl (fun k _ => ?_)
          let kj : Fin T := ⟨k.1, lt_of_lt_of_le k.2 hm'⟩
          have hle : kj.succ ≤ km.castSucc := Fin.le_def.mpr (by simp [kj, km])
          exact hadapt kj ω₁ ω₂ (filtration_refine_le π href hle hπ)
        obtain ⟨g, hg⟩ := exists_factor_of_fiber_const (π km.castSucc) S hS_const
        have hsplit : P.expect (fun ω =>
              Real.exp (s * ∑ k : Fin (m + 1), D ⟨k.1, lt_of_lt_of_le k.2 hm⟩ ω)) =
            P.expect (fun ω => g (π km.castSucc ω) * Real.exp (s * D km ω)) := by
          congr 1; ext ω
          rw [← hg ω, Fin.sum_univ_castSucc, mul_add, Real.exp_add]
          simp only [Fin.val_castSucc, Fin.val_last, S, km]
        rw [hsplit, ← P.expect_mul_condExpect_eq (π km.castSucc) g]
        have hstep : P.expect (fun ω =>
              g (π km.castSucc ω) * P.condExpect (π km.castSucc) (fun ω' => Real.exp (s * D km ω')) ω) ≤
            Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) * P.expect S := by
          calc P.expect (fun ω =>
                  g (π km.castSucc ω) *
                    P.condExpect (π km.castSucc) (fun ω' => Real.exp (s * D km ω')) ω)
              ≤ P.expect (fun ω =>
                  Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) * S ω) := by
                  refine P.expect_mono (fun ω => ?_)
                  rw [← hg ω, mul_comm (Real.exp _) (S ω)]
                  exact mul_le_mul_of_nonneg_left
                    (P.condExpect_exp_le_hoeffding (π km.castSucc) (hbound km) (hsuper km) hs ω)
                    (Real.exp_pos _).le
            _ = Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) * P.expect S :=
                  P.expect_const_mul _ _
        calc P.expect (fun ω =>
                g (π km.castSucc ω) *
                  P.condExpect (π km.castSucc) (fun ω' => Real.exp (s * D km ω')) ω)
            ≤ Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) * P.expect S := hstep
          _ ≤ Real.exp (s ^ 2 * (b km - a km) ^ 2 / 8) *
                Real.exp (s ^ 2 / 8 * ∑ k : Fin m, (b ⟨k.1, lt_of_lt_of_le k.2 hm'⟩ -
                  a ⟨k.1, lt_of_lt_of_le k.2 hm'⟩) ^ 2) :=
                mul_le_mul_of_nonneg_left (ih hm') (Real.exp_pos _).le
          _ = Real.exp (s ^ 2 / 8 * ∑ k : Fin (m + 1), (b ⟨k.1, lt_of_lt_of_le k.2 hm⟩ -
                a ⟨k.1, lt_of_lt_of_le k.2 hm⟩) ^ 2) := by
                rw [← Real.exp_add, Fin.sum_univ_castSucc]
                congr 1
                simp only [Fin.val_castSucc, Fin.val_last]
                ring
  set V := ∑ k : Fin T, (b k - a k) ^ 2
  set s := 4 * t / V
  have hs : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hmono : P.prob (fun ω => t ≤ ∑ k : Fin T, D k ω) ≤
      P.prob (fun ω => Real.exp (s * t) ≤ Real.exp (s * ∑ k : Fin T, D k ω)) :=
    P.prob_mono (fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hs))
  have hmarkov := P.markov (f := fun ω => Real.exp (s * ∑ k : Fin T, D k ω))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos (s * t))
  have hmgfT := hmgf T le_rfl hs
  calc P.prob (fun ω => t ≤ ∑ k : Fin T, D k ω)
      ≤ P.expect (fun ω => Real.exp (s * ∑ k : Fin T, D k ω)) / Real.exp (s * t) :=
          le_trans hmono hmarkov
    _ ≤ Real.exp (s ^ 2 / 8 * V) / Real.exp (s * t) :=
          div_le_div_of_nonneg_right hmgfT (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / V) := by
          rw [← Real.exp_sub]
          congr 1
          dsimp only [s]
          field_simp [hden.ne']
          ring

/-- Doob's maximal inequality for the conditional expectation martingale `E[X | π_t]` of `X ≥ 0`. -/
lemma doob_maximal_condExpect {T : ℕ} {β : Fin (T + 1) → Type*}
    (P : FinProb Ω) (π : ∀ k : Fin (T + 1), Ω → β k)
    (href : ∀ (k : Fin T) (ω₁ ω₂ : Ω),
      π k.succ ω₁ = π k.succ ω₂ → π k.castSucc ω₁ = π k.castSucc ω₂)
    {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {lam : ℝ} (hlam : 0 < lam) :
    P.prob (fun ω => ∃ k : Fin (T + 1), lam ≤ P.condExpect (π k) X ω) ≤
      P.expect X / lam := by
  classical
  -- First-hitting events `A k`: `k` is the smallest index with `lam ≤ E[X | π k]`.
  let A : Fin (T + 1) → Ω → Prop := fun k ω =>
    lam ≤ P.condExpect (π k) X ω ∧ ∀ j : Fin (T + 1), j < k → P.condExpect (π j) X ω < lam
  have hA_disj : ∀ k₁ k₂ ω, A k₁ ω → A k₂ ω → k₁ = k₂ := by
    intro k₁ k₂ ω h1 h2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · linarith [h1.1, h2.2 k₁ hlt]
    · rfl
    · linarith [h2.1, h1.2 k₂ hgt]
  have hA_cover : ∀ ω, (∃ k : Fin (T + 1), lam ≤ P.condExpect (π k) X ω) ↔
      ∃ k : Fin (T + 1), A k ω := by
    intro ω
    constructor
    · rintro ⟨k, hk⟩
      let S : Finset (Fin (T + 1)) := Finset.univ.filter (fun j => lam ≤ P.condExpect (π j) X ω)
      have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let k₀ := S.min' hS
      have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS
      refine ⟨k₀, (Finset.mem_filter.mp hk₀_mem).2, fun j hj => ?_⟩
      by_contra hnot
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hnot⟩
      exact not_le_of_gt hj (Finset.min'_le S j hj_mem)
    · rintro ⟨k, hk⟩
      exact ⟨k, hk.1⟩
  have hA_meas : ∀ k : Fin (T + 1),
      ∃ g : β k → ℝ, ∀ ω, (if A k ω then (1 : ℝ) else 0) = g (π k ω) := by
    intro k
    refine exists_factor_of_fiber_const (π k) (fun ω => if A k ω then (1 : ℝ) else 0) ?_
    intro ω₁ ω₂ hπ
    have hce_eq : ∀ j : Fin (T + 1), j ≤ k → P.condExpect (π j) X ω₁ = P.condExpect (π j) X ω₂ := by
      intro j hjk
      have hπj := filtration_refine_le π href hjk hπ
      simp only [condExpect, hπj]
    have hiff : A k ω₁ ↔ A k ω₂ := by
      simp only [A, hce_eq k le_rfl]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun j hj => ?_⟩
      · rw [← hce_eq j hj.le]; exact h2 j hj
      · rw [hce_eq j hj.le]; exact h2 j hj
    simp [hiff]
  have hstep : ∀ k : Fin (T + 1),
      lam * P.prob (A k) ≤ P.expect (fun ω => (if A k ω then (1 : ℝ) else 0) * X ω) := by
    intro k
    obtain ⟨g, hg⟩ := hA_meas k
    have hprob_eq : lam * P.prob (A k) = P.expect (fun ω => lam * (if A k ω then (1 : ℝ) else 0)) := by
      rw [P.prob_eq_expect_indicator, ← P.expect_const_mul]
      congr 1; ext ω; by_cases h : A k ω <;> simp [h]
    rw [hprob_eq]
    calc P.expect (fun ω => lam * (if A k ω then (1 : ℝ) else 0))
        ≤ P.expect (fun ω => (if A k ω then (1 : ℝ) else 0) * P.condExpect (π k) X ω) := by
            refine P.expect_mono (fun ω => ?_)
            by_cases h : A k ω
            · simp only [h, ↓reduceIte, mul_one, one_mul]
              exact h.1
            · simp [h]
      _ = P.expect (fun ω => g (π k ω) * P.condExpect (π k) X ω) := by
            congr 1; ext ω; rw [hg ω]
      _ = P.expect (fun ω => g (π k ω) * X ω) := P.expect_mul_condExpect_eq (π k) g X
      _ = P.expect (fun ω => (if A k ω then (1 : ℝ) else 0) * X ω) := by
            congr 1; ext ω; rw [hg ω]
  rw [le_div_iff₀ hlam, mul_comm]
  calc lam * P.prob (fun ω => ∃ k : Fin (T + 1), lam ≤ P.condExpect (π k) X ω)
      ≤ lam * ∑ k : Fin (T + 1), P.prob (A k) := by
          refine mul_le_mul_of_nonneg_left ?_ hlam.le
          calc P.prob (fun ω => ∃ k : Fin (T + 1), lam ≤ P.condExpect (π k) X ω)
              ≤ P.prob (fun ω => ∃ k ∈ (Finset.univ : Finset (Fin (T + 1))), A k ω) := by
                  refine P.prob_mono (fun ω hω => ?_)
                  obtain ⟨k, hk⟩ := (hA_cover ω).mp hω
                  exact ⟨k, Finset.mem_univ k, hk⟩
            _ ≤ ∑ k : Fin (T + 1), P.prob (A k) := P.prob_exists_finset_le Finset.univ A
    _ = ∑ k : Fin (T + 1), lam * P.prob (A k) := Finset.mul_sum _ _ _
    _ ≤ ∑ k : Fin (T + 1), P.expect (fun ω => (if A k ω then (1 : ℝ) else 0) * X ω) :=
          Finset.sum_le_sum (fun k _ => hstep k)
    _ = P.expect (fun ω => ∑ k : Fin (T + 1), (if A k ω then (1 : ℝ) else 0) * X ω) :=
          (P.expect_sum Finset.univ _).symm
    _ ≤ P.expect X := by
          refine P.expect_mono (fun ω => ?_)
          rw [← Finset.sum_mul]
          have hsum_le : (∑ k : Fin (T + 1), if A k ω then (1 : ℝ) else 0) ≤ 1 := by
            by_cases h : ∃ k : Fin (T + 1), A k ω
            · obtain ⟨k₀, hk₀⟩ := h
              have : (∑ k : Fin (T + 1), if A k ω then (1 : ℝ) else 0) = 1 := by
                rw [Finset.sum_eq_single k₀]
                · simp [hk₀]
                · intro k _ hne
                  have : ¬ A k ω := fun hk => hne (hA_disj k k₀ ω hk hk₀)
                  simp [this]
                · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
              linarith
            · push Not at h
              simp [h]
          calc (∑ k : Fin (T + 1), if A k ω then (1 : ℝ) else 0) * X ω
              ≤ 1 * X ω := mul_le_mul_of_nonneg_right hsum_le (hX ω)
            _ = X ω := one_mul _

/-- Helper: `exp (-y) ≤ 1 - y + y ^ 2 / 2` for `y ≥ 0`. -/
private lemma exp_neg_le_quadratic {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  set h : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun t => t ^ 2 / 2) x x := by
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hp2.div_const (2 : ℝ) using 1
      ring
    have h3 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
      convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x) using 1
      · rfl
      · ring
    convert (h1.add h2).sub h3 using 1
    ring
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ => ?_)
    rw [(hh_deriv x).deriv]
    linarith [Real.add_one_le_exp (-x)]
  have hh0 : h 0 = 0 := by simp [h]
  have hhy : 0 ≤ h y := by simpa [hh0] using hh_mono (Set.mem_Ici.mpr le_rfl) hy hy
  dsimp only [h] at hhy
  linarith

/-- Multiplicative Chernoff lower tail for sums of independent `[0, 1]` variables. -/
lemma chernoff_pi_lower {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (f : ∀ i, α i → ℝ)
    (h01 : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    {μ δ : ℝ} (hμ : μ ≤ ∑ i, (P i).expect (f i)) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (FinProb.pi P).prob (fun x => ∑ i, f i (x i) ≤ (1 - δ) * μ) ≤
      Real.exp (-δ ^ 2 * μ / 2) := by
  rcases le_or_gt μ 0 with hμ0 | hμ_pos
  · have hexp : 0 ≤ -δ ^ 2 * μ / 2 := by nlinarith
    exact le_trans ((FinProb.pi P).prob_le_one _) (Real.one_le_exp hexp)
  · have hmgf_i : ∀ i, (P i).expect (fun y => Real.exp (-δ * f i y)) ≤
        Real.exp ((-δ + δ ^ 2 / 2) * (P i).expect (f i)) := by
      intro i
      have hpt : ∀ y : α i, Real.exp (-δ * f i y) ≤ 1 + (-δ + δ ^ 2 / 2) * f i y := by
        intro y
        have hdy : 0 ≤ δ * f i y := mul_nonneg hδ0 (h01 i y).1
        have hq := exp_neg_le_quadratic hdy
        have hsq : f i y ^ 2 ≤ f i y := by nlinarith [(h01 i y).1, (h01 i y).2]
        have hsq' : (δ * f i y) ^ 2 / 2 ≤ δ ^ 2 / 2 * f i y := by
          have : (δ * f i y) ^ 2 = δ ^ 2 * f i y ^ 2 := by ring
          rw [this]
          nlinarith
        have hneg : -(δ * f i y) = -δ * f i y := by ring
        rw [hneg] at hq
        linarith
      have hE : (P i).expect (fun y => Real.exp (-δ * f i y)) ≤
          1 + (-δ + δ ^ 2 / 2) * (P i).expect (f i) := by
        calc (P i).expect (fun y => Real.exp (-δ * f i y))
            ≤ (P i).expect (fun y => 1 + (-δ + δ ^ 2 / 2) * f i y) := (P i).expect_mono hpt
          _ = 1 + (-δ + δ ^ 2 / 2) * (P i).expect (f i) := by
                rw [(P i).expect_add, (P i).expect_const, (P i).expect_const_mul]
      linarith [Real.add_one_le_exp ((-δ + δ ^ 2 / 2) * (P i).expect (f i))]
    have hmono : (FinProb.pi P).prob (fun x => ∑ i, f i (x i) ≤ (1 - δ) * μ) ≤
        (FinProb.pi P).prob (fun x =>
          Real.exp (-δ * ((1 - δ) * μ)) ≤ Real.exp (-δ * ∑ i, f i (x i))) := by
      refine (FinProb.pi P).prob_mono (fun x hx => Real.exp_le_exp.mpr ?_)
      nlinarith
    have hmarkov := (FinProb.pi P).markov
      (f := fun x => Real.exp (-δ * ∑ i, f i (x i)))
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos (-δ * ((1 - δ) * μ)))
    have hprod : (FinProb.pi P).expect (fun x => Real.exp (-δ * ∑ i, f i (x i))) =
        ∏ i, (P i).expect (fun y => Real.exp (-δ * f i y)) := by
      rw [← expect_pi_prod]
      congr 1; ext x; rw [← Real.exp_sum, Finset.mul_sum]
    have hmgf_prod : ∏ i, (P i).expect (fun y => Real.exp (-δ * f i y)) ≤
        Real.exp ((-δ + δ ^ 2 / 2) * μ) := by
      calc ∏ i, (P i).expect (fun y => Real.exp (-δ * f i y))
          ≤ ∏ i, Real.exp ((-δ + δ ^ 2 / 2) * (P i).expect (f i)) := by
              gcongr with i _
              · intro i _
                exact Finset.sum_nonneg (fun y _ => mul_nonneg ((P i).nonneg y) (Real.exp_pos _).le)
              · exact hmgf_i i
        _ = Real.exp ((-δ + δ ^ 2 / 2) * ∑ i, (P i).expect (f i)) := by
              rw [← Real.exp_sum, ← Finset.mul_sum]
        _ ≤ Real.exp ((-δ + δ ^ 2 / 2) * μ) := by
              refine Real.exp_le_exp.mpr ?_
              have hneg : -δ + δ ^ 2 / 2 ≤ 0 := by nlinarith
              exact mul_le_mul_of_nonpos_left hμ hneg
    calc (FinProb.pi P).prob (fun x => ∑ i, f i (x i) ≤ (1 - δ) * μ)
        ≤ (FinProb.pi P).expect (fun x => Real.exp (-δ * ∑ i, f i (x i))) /
            Real.exp (-δ * ((1 - δ) * μ)) := le_trans hmono hmarkov
      _ ≤ Real.exp ((-δ + δ ^ 2 / 2) * μ) / Real.exp (-δ * ((1 - δ) * μ)) := by
            rw [hprod]
            exact div_le_div_of_nonneg_right hmgf_prod (Real.exp_pos _).le
      _ = Real.exp (-δ ^ 2 * μ / 2) := by
            rw [← Real.exp_sub]; congr 1; ring

/-! ## Finite Entropy Tensorization, KL-Duality & KL–Jensen -/

/-- Finite-space entropy `Ent_P(g) = E[g ln g] - E[g] ln E[g]` for positive `g`. -/
noncomputable def entropy (P : FinProb Ω) (g : Ω → ℝ) : ℝ :=
  P.expect (fun ω => g ω * Real.log (g ω)) - P.expect g * Real.log (P.expect g)

/-- Coordinatewise conditional entropy of `g` along coordinate `i` of a product space. -/
noncomputable def coordEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) (i : ι) (g : (∀ j, α j) → ℝ) (x : ∀ j, α j) : ℝ :=
  (P i).entropy (fun y => g (Function.update x i y))

/-- Helper: expectation of a strictly positive function is strictly positive. -/
private lemma expect_pos_of_pos (P : FinProb Ω) {g : Ω → ℝ} (hg : ∀ ω, 0 < g ω) :
    0 < P.expect g := by
  have hex : ∃ ω : Ω, 0 < P.weight ω := by
    by_contra h
    push Not at h
    have h0 : ∀ ω, P.weight ω = 0 := fun ω => le_antisymm (h ω) (P.nonneg ω)
    have hsum : ∑ ω, P.weight ω = 0 := Finset.sum_eq_zero (fun ω _ => h0 ω)
    linarith [P.sum_one]
  obtain ⟨ω₀, hω₀⟩ := hex
  have hterm : 0 < P.weight ω₀ * g ω₀ := mul_pos hω₀ (hg ω₀)
  have hle : P.weight ω₀ * g ω₀ ≤ ∑ ω, P.weight ω * g ω :=
    Finset.single_le_sum (fun ω _ => mul_nonneg (P.nonneg ω) (hg ω).le) (Finset.mem_univ ω₀)
  exact lt_of_lt_of_le hterm hle

/-- Helper: variational KL-duality `E[g · h] ≤ Ent(g) + E[g] ln E[e^h]`. -/
private lemma kl_duality_aux (P : FinProb Ω) {g : Ω → ℝ} (hg : ∀ ω, 0 < g ω) (h : Ω → ℝ) :
    P.expect (fun ω => g ω * h ω) ≤
      P.entropy g + P.expect g * Real.log (P.expect (fun ω => Real.exp (h ω))) := by
  have hEg : 0 < P.expect g := P.expect_pos_of_pos hg
  have hEexp : 0 < P.expect (fun ω => Real.exp (h ω)) :=
    P.expect_pos_of_pos (fun ω => Real.exp_pos (h ω))
  have hpt : ∀ ω,
      g ω * (h ω - Real.log (P.expect (fun ω' => Real.exp (h ω'))) -
        (Real.log (g ω) - Real.log (P.expect g))) ≤
      P.expect g * (Real.exp (h ω) / P.expect (fun ω' => Real.exp (h ω'))) - g ω := by
    intro ω
    set a := g ω / P.expect g
    set b := Real.exp (h ω) / P.expect (fun ω' => Real.exp (h ω'))
    have ha : 0 < a := div_pos (hg ω) hEg
    have hb : 0 < b := div_pos (Real.exp_pos (h ω)) hEexp
    have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have hmul : a * Real.log (b / a) ≤ b - a := by
      have := mul_le_mul_of_nonneg_left hlog ha.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at this
    have hmul2 : P.expect g * (a * Real.log (b / a)) ≤ P.expect g * (b - a) :=
      mul_le_mul_of_nonneg_left hmul hEg.le
    have hlog_eq : Real.log (b / a) =
        h ω - Real.log (P.expect (fun ω' => Real.exp (h ω'))) -
          (Real.log (g ω) - Real.log (P.expect g)) := by
      rw [Real.log_div hb.ne' ha.ne']
      dsimp only [a, b]
      rw [Real.log_div (Real.exp_pos _).ne' hEexp.ne', Real.log_exp,
        Real.log_div (hg ω).ne' hEg.ne']
    have hga : P.expect g * a = g ω := mul_div_cancel₀ _ hEg.ne'
    have hlhs : P.expect g * (a * Real.log (b / a)) =
        g ω * (h ω - Real.log (P.expect (fun ω' => Real.exp (h ω'))) -
          (Real.log (g ω) - Real.log (P.expect g))) := by
      rw [← mul_assoc, hga, hlog_eq]
    have hrhs : P.expect g * (b - a) =
        P.expect g * (Real.exp (h ω) / P.expect (fun ω' => Real.exp (h ω'))) - g ω := by
      rw [mul_sub, hga]
    linarith
  have hE := P.expect_mono hpt
  have hRHS_eq : P.expect (fun ω =>
      P.expect g * (Real.exp (h ω) / P.expect (fun ω' => Real.exp (h ω'))) - g ω) = 0 := by
    rw [P.expect_sub, P.expect_const_mul]
    have hdiv : P.expect (fun ω => Real.exp (h ω) / P.expect (fun ω' => Real.exp (h ω'))) = 1 := by
      have : (fun ω => Real.exp (h ω) / P.expect (fun ω' => Real.exp (h ω'))) =
          (fun ω => (P.expect (fun ω' => Real.exp (h ω')))⁻¹ * Real.exp (h ω)) := by
        ext ω; rw [div_eq_inv_mul]
      rw [this, P.expect_const_mul, inv_mul_cancel₀ hEexp.ne']
    rw [hdiv, mul_one, sub_self]
  have hLHS_eq : P.expect (fun ω =>
      g ω * (h ω - Real.log (P.expect (fun ω' => Real.exp (h ω'))) -
        (Real.log (g ω) - Real.log (P.expect g)))) =
      P.expect (fun ω => g ω * h ω) -
        P.expect g * Real.log (P.expect (fun ω' => Real.exp (h ω'))) - P.entropy g := by
    have h1 : (fun ω => g ω * (h ω - Real.log (P.expect (fun ω' => Real.exp (h ω'))) -
        (Real.log (g ω) - Real.log (P.expect g)))) =
        (fun ω => g ω * h ω - Real.log (P.expect (fun ω' => Real.exp (h ω'))) * g ω -
          g ω * Real.log (g ω) + Real.log (P.expect g) * g ω) := by
      ext ω; ring
    rw [h1, P.expect_add, P.expect_sub, P.expect_sub, P.expect_const_mul, P.expect_const_mul, entropy]
    ring
  linarith

/-- Helper: two-factor product tensorization of entropy. -/
private lemma entropy_prod (P : FinProb Ω₁) (Q : FinProb Ω₂)
    {g : Ω₁ × Ω₂ → ℝ} (hg : ∀ p, 0 < g p) :
    (P.prod Q).entropy g ≤
      P.expect (fun x => Q.entropy (fun y => g (x, y))) +
      Q.expect (fun y => P.entropy (fun x => g (x, y))) := by
  set g₁ : Ω₁ → ℝ := fun x => Q.expect (fun y => g (x, y))
  have hg₁ : ∀ x, 0 < g₁ x := fun x => Q.expect_pos_of_pos (fun y => hg (x, y))
  have hEg₁ : P.expect g₁ = (P.prod Q).expect g := by
    simp only [g₁, expect, prod, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  -- Chain rule: `Ent_{P×Q}(g) = E_P[Ent_Q(g(x, ·))] + Ent_P(g₁)`.
  have hchain : (P.prod Q).entropy g =
      P.expect (fun x => Q.entropy (fun y => g (x, y))) + P.entropy g₁ := by
    simp only [entropy, hEg₁]
    have h1 : (P.prod Q).expect (fun p => g p * Real.log (g p)) =
        P.expect (fun x => Q.expect (fun y => g (x, y) * Real.log (g (x, y)))) := by
      simp only [expect, prod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [h1]
    have h2 : P.expect (fun x => Q.expect (fun y => g (x, y) * Real.log (g (x, y))) -
        g₁ x * Real.log (g₁ x)) =
        P.expect (fun x => Q.expect (fun y => g (x, y) * Real.log (g (x, y)))) -
        P.expect (fun x => g₁ x * Real.log (g₁ x)) := P.expect_sub _ _
    linarith
  -- Convexity of entropy via variational duality: `Ent_P(g₁) ≤ E_Q[Ent_P(g(·, y))]`.
  have hEg₁_pos : 0 < P.expect g₁ := P.expect_pos_of_pos hg₁
  set h : Ω₁ → ℝ := fun x => Real.log (g₁ x / P.expect g₁)
  have hEexp_one : P.expect (fun x => Real.exp (h x)) = 1 := by
    have hpt : (fun x => Real.exp (h x)) = (fun x => (P.expect g₁)⁻¹ * g₁ x) := by
      ext x
      dsimp only [h]
      rw [Real.exp_log (div_pos (hg₁ x) hEg₁_pos), div_eq_inv_mul]
    rw [hpt, P.expect_const_mul, inv_mul_cancel₀ hEg₁_pos.ne']
  have hEnt_eq : P.entropy g₁ = P.expect (fun x => g₁ x * h x) := by
    simp only [entropy, h]
    have hpt : ∀ x, g₁ x * Real.log (g₁ x / P.expect g₁) =
        g₁ x * Real.log (g₁ x) - Real.log (P.expect g₁) * g₁ x := by
      intro x
      rw [Real.log_div (hg₁ x).ne' hEg₁_pos.ne']
      ring
    simp_rw [hpt]
    rw [P.expect_sub, P.expect_const_mul]
    ring
  have hfub : P.expect (fun x => g₁ x * h x) = Q.expect (fun y => P.expect (fun x => g (x, y) * h x)) := by
    simp only [g₁, expect, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by ring))
  have hconv : P.entropy g₁ ≤ Q.expect (fun y => P.entropy (fun x => g (x, y))) := by
    rw [hEnt_eq, hfub]
    refine Q.expect_mono (fun y => ?_)
    have hd := P.kl_duality_aux (fun x => hg (x, y)) h
    rw [hEexp_one, Real.log_one, mul_zero, add_zero] at hd
    exact hd
  linarith

/-- Helper: entropy tensorization on `Fin n` by induction on `n`. -/
private lemma entropy_tensorization_fin :
    ∀ (n : ℕ) {α : Fin n → Type*} [∀ i, Fintype (α i)]
      (P : ∀ i, FinProb (α i)) {g : (∀ j, α j) → ℝ} (_hg : ∀ x, 0 < g x),
      (FinProb.pi P).entropy g ≤ ∑ i, (FinProb.pi P).expect (coordEntropy P i g)
  | 0, α, _, P, g, _ => by
      let x₀ : ∀ j : Fin 0, α j := fun j => Fin.elim0 j
      have huniq : ∀ x : ∀ j : Fin 0, α j, x = x₀ := fun x => by
        ext j; exact Fin.elim0 j
      have hEg : (FinProb.pi P).expect g = g x₀ := by
        calc (FinProb.pi P).expect g = (FinProb.pi P).expect (fun _ => g x₀) := by
                congr 1; ext x; rw [huniq x]
          _ = g x₀ := (FinProb.pi P).expect_const _
      have hEglog : (FinProb.pi P).expect (fun x => g x * Real.log (g x)) =
          g x₀ * Real.log (g x₀) := by
        calc (FinProb.pi P).expect (fun x => g x * Real.log (g x))
            = (FinProb.pi P).expect (fun _ => g x₀ * Real.log (g x₀)) := by
                congr 1; ext x; rw [huniq x]
          _ = g x₀ * Real.log (g x₀) := (FinProb.pi P).expect_const _
      simp [entropy, hEg, hEglog]
  | n + 1, α, _, P, g, hg => by
      let P' : ∀ j : Fin n, FinProb (α j.succ) := fun j => P j.succ
      let e : (∀ i : Fin (n + 1), α i) ≃ α 0 × (∀ j : Fin n, α j.succ) :=
        { toFun := fun x => (x 0, fun j => x j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by
            ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
          right_inv := fun p => by
            ext
            · simp
            · simp }
      have hw : ∀ p : α 0 × (∀ j : Fin n, α j.succ),
          (FinProb.pi P).weight (e.symm p) = ((P 0).prod (FinProb.pi P')).weight p := by
        intro p
        simp only [FinProb.pi, FinProb.prod, Fin.prod_univ_succ, e, P',
          Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
      have hE_eq : ∀ F : (∀ i : Fin (n + 1), α i) → ℝ,
          (FinProb.pi P).expect F = ((P 0).prod (FinProb.pi P')).expect (fun p => F (e.symm p)) := by
        intro F
        simp only [expect]
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl (fun p _ => by rw [hw p])
      have hEnt_eq : (FinProb.pi P).entropy g =
          ((P 0).prod (FinProb.pi P')).entropy (fun p => g (e.symm p)) := by
        simp only [entropy, hE_eq]
      rw [hEnt_eq]
      have hprod := entropy_prod (P 0) (FinProb.pi P') (g := fun p => g (e.symm p))
        (fun p => hg (e.symm p))
      -- Apply IH to `(FinProb.pi P').entropy (fun z => g (Fin.cons y z))` for each `y : α 0`.
      have hih_y : ∀ y : α 0,
          (FinProb.pi P').entropy (fun z => g (e.symm (y, z))) ≤
            ∑ j : Fin n, (FinProb.pi P').expect (coordEntropy P' j (fun z => g (e.symm (y, z)))) :=
        fun y => entropy_tensorization_fin n P' (fun z => hg (e.symm (y, z)))
      have hfirst : (FinProb.pi P').expect (fun z => (P 0).entropy (fun y => g (e.symm (y, z)))) =
          (FinProb.pi P).expect (coordEntropy P 0 g) := by
        rw [hE_eq]
        simp only [expect, prod, Fintype.sum_prod_type]
        calc ∑ z : ∀ j : Fin n, α j.succ,
              (FinProb.pi P').weight z * (P 0).entropy (fun y => g (e.symm (y, z)))
            = ∑ y : α 0, (P 0).weight y *
                ∑ z : ∀ j : Fin n, α j.succ,
                  (FinProb.pi P').weight z * (P 0).entropy (fun y' => g (e.symm (y', z))) := by
                rw [← Finset.sum_mul, (P 0).sum_one, one_mul]
          _ = ∑ y : α 0, ∑ z : ∀ j : Fin n, α j.succ,
                (P 0).weight y * (FinProb.pi P').weight z * coordEntropy P 0 g (e.symm (y, z)) := by
                refine Finset.sum_congr rfl (fun y _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun z _ => ?_)
                have hce : coordEntropy P 0 g (e.symm (y, z)) =
                    (P 0).entropy (fun y' => g (e.symm (y', z))) := by
                  simp only [coordEntropy]
                  congr 1; ext y'
                  congr 1; ext i
                  refine Fin.cases ?_ (fun j => ?_) i
                  · simp [e]
                  · simp [e]
                rw [hce]; ring
      have hsecond : (P 0).expect (fun y =>
            ∑ j : Fin n, (FinProb.pi P').expect (coordEntropy P' j (fun z => g (e.symm (y, z))))) =
          ∑ j : Fin n, (FinProb.pi P).expect (coordEntropy P j.succ g) := by
        rw [(P 0).expect_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hE_eq]
        simp only [expect, prod, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have hce : coordEntropy P' j (fun z => g (e.symm (y, z))) z =
            coordEntropy P j.succ g (e.symm (y, z)) := by
          simp only [coordEntropy, P']
          congr 1; ext w
          congr 1; ext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [e, Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases hkj : k = j
            · subst hkj; simp [e]
            · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
              simp [e, Function.update_of_ne hkj, Function.update_of_ne hne]
        rw [hce]; ring
      rw [Fin.sum_univ_succ]
      have hterm1 : (P 0).expect (fun y => (FinProb.pi P').entropy (fun z => g (e.symm (y, z)))) ≤
          ∑ j : Fin n, (FinProb.pi P).expect (coordEntropy P j.succ g) := by
        rw [← hsecond]
        exact (P 0).expect_mono hih_y
      linarith

/-- Subadditivity (tensorization) of entropy on finite product spaces. -/
lemma entropy_tensorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, FinProb (α i)) {g : (∀ j, α j) → ℝ} (hg : ∀ x, 0 < g x) :
    (FinProb.pi P).entropy g ≤ ∑ i, (FinProb.pi P).expect (coordEntropy P i g) := by
  classical
  set n := Fintype.card ι
  set e : ι ≃ Fin n := Fintype.equivFin ι
  let α' : Fin n → Type _ := fun k => α (e.symm k)
  let P' : ∀ k : Fin n, FinProb (α' k) := fun k => P (e.symm k)
  let eqv : (∀ i : ι, α i) ≃ (∀ k : Fin n, α' k) :=
    { toFun := fun x k => x (e.symm k)
      invFun := fun y i => cast (by simp [α']) (y (e i))
      left_inv := fun x => by
        ext i
        simp only [α']
        exact cast_eq_iff_heq.mpr (by rw [e.symm_apply_apply])
      right_inv := fun y => by
        ext k
        simp only [α']
        exact cast_eq_iff_heq.mpr (by rw [e.apply_symm_apply]) }
  have hw : ∀ y : ∀ k : Fin n, α' k,
      (FinProb.pi P).weight (eqv.symm y) = (FinProb.pi P').weight y := by
    intro y
    simp only [FinProb.pi, P']
    rw [← Equiv.prod_comp e.symm]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    have hval : eqv.symm y (e.symm k) = y k := congrFun (eqv.apply_symm_apply y) k
    rw [hval]
  have hE_eq : ∀ F : (∀ i : ι, α i) → ℝ,
      (FinProb.pi P).expect F = (FinProb.pi P').expect (fun y => F (eqv.symm y)) := by
    intro F
    simp only [expect]
    rw [← Equiv.sum_comp eqv.symm]
    refine Finset.sum_congr rfl (fun y _ => by rw [hw y])
  have hEnt_eq : (FinProb.pi P).entropy g = (FinProb.pi P').entropy (fun y => g (eqv.symm y)) := by
    simp only [entropy, hE_eq]
  rw [hEnt_eq]
  have hfin := entropy_tensorization_fin n P' (g := fun y => g (eqv.symm y)) (fun y => hg (eqv.symm y))
  have hsum_eq : ∑ k : Fin n, (FinProb.pi P').expect (coordEntropy P' k (fun y => g (eqv.symm y))) =
      ∑ i : ι, (FinProb.pi P).expect (coordEntropy P i g) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hE_eq]
    congr 1; ext y
    simp only [coordEntropy, P']
    congr 1; ext w
    congr 1
    apply eqv.injective
    rw [eqv.apply_symm_apply]
    ext j
    symm
    change Function.update (eqv.symm y) (e.symm k) w (e.symm j) = Function.update y k w j
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : e.symm j ≠ e.symm k := fun h => hjk (e.symm.injective h)
      rw [Function.update_of_ne hne, Function.update_of_ne hjk]
      exact congrFun (eqv.apply_symm_apply y) j
  rw [← hsum_eq]
  exact hfin

/-- Variational KL-duality: `E[g · h] ≤ Ent(g) + E[g] ln E[e^h]`. -/
lemma kl_duality (P : FinProb Ω) {g : Ω → ℝ} (hg : ∀ ω, 0 < g ω) (h : Ω → ℝ) :
    P.expect (fun ω => g ω * h ω) ≤
      P.entropy g + P.expect g * Real.log (P.expect (fun ω => Real.exp (h ω))) :=
  P.kl_duality_aux hg h

/-- Symmetrized exponential entropy bound: `Ent(e^{sY}) ≤ s² E[e^{sY} (Y - Y')_+²]` for `s ≥ 0`. -/
lemma entropy_exp_symm_le (P : FinProb Ω) (Y : Ω → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P.entropy (fun ω => Real.exp (s * Y ω)) ≤
      s ^ 2 * (P.prod P).expect
        (fun p => Real.exp (s * Y p.1) * (max (Y p.1 - Y p.2) 0) ^ 2) := by
  set g : Ω → ℝ := fun ω => Real.exp (s * Y ω)
  have hg : ∀ ω, 0 < g ω := fun ω => Real.exp_pos (s * Y ω)
  have hEg : 0 < P.expect g := P.expect_pos_of_pos hg
  -- For every fixed `ω'`, `Ent(g) ≤ E_ω[g(ω) (s(Y(ω) - Y(ω')) - 1) + g(ω')]`.
  have hfixed : ∀ ω' : Ω,
      P.entropy g ≤ P.expect (fun ω => g ω * (s * (Y ω - Y ω') - 1) + g ω') := by
    intro ω'
    have hlog_le : Real.log (g ω' / P.expect g) ≤ g ω' / P.expect g - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hg ω') hEg)
    have hmul : P.expect g * Real.log (g ω' / P.expect g) ≤ g ω' - P.expect g := by
      have := mul_le_mul_of_nonneg_left hlog_le hEg.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ hEg.ne'] at this
    have hlog_g : ∀ ω, Real.log (g ω) = s * Y ω := fun ω => Real.log_exp (s * Y ω)
    have hRHS : P.expect (fun ω => g ω * (s * (Y ω - Y ω') - 1) + g ω') =
        P.expect (fun ω => g ω * Real.log (g ω)) - (s * Y ω' + 1) * P.expect g + g ω' := by
      have hpt : (fun ω => g ω * (s * (Y ω - Y ω') - 1) + g ω') =
          (fun ω => g ω * Real.log (g ω) - (s * Y ω' + 1) * g ω + g ω') := by
        ext ω; rw [hlog_g ω]; ring
      rw [hpt, P.expect_add, P.expect_sub, P.expect_const_mul, P.expect_const]
    rw [hRHS, entropy]
    rw [Real.log_div (hg ω').ne' hEg.ne', hlog_g ω'] at hmul
    linarith
  set F : Ω → Ω → ℝ := fun ω ω' => g ω * (s * (Y ω - Y ω') - 1) + g ω'
  have havg : P.entropy g ≤ (P.prod P).expect (fun p => F p.1 p.2) := by
    have h1 : P.entropy g ≤ P.expect (fun ω' => P.expect (fun ω => F ω ω')) := by
      calc P.entropy g = P.expect (fun _ => P.entropy g) := (P.expect_const _).symm
        _ ≤ P.expect (fun ω' => P.expect (fun ω => F ω ω')) := P.expect_mono hfixed
    have h2 : P.expect (fun ω' => P.expect (fun ω => F ω ω')) =
        (P.prod P).expect (fun p => F p.1 p.2) := by
      simp only [expect, prod, Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun ω' _ => by ring))
    linarith
  have hswap : ∀ H : Ω → Ω → ℝ,
      (P.prod P).expect (fun p => H p.1 p.2) = (P.prod P).expect (fun p => H p.2 p.1) := by
    intro H
    simp only [expect, prod, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun ω' _ => by ring))
  have hpt_symm : ∀ ω ω' : Ω,
      F ω ω' + F ω' ω ≤
        s ^ 2 * (g ω * (max (Y ω - Y ω') 0) ^ 2 + g ω' * (max (Y ω' - Y ω) 0) ^ 2) := by
    intro ω ω'
    have hsum : F ω ω' + F ω' ω = s * (Y ω - Y ω') * (g ω - g ω') := by
      dsimp only [F]; ring
    rw [hsum]
    have hcase : ∀ a b : Ω, Y b ≤ Y a →
        s * (Y a - Y b) * (g a - g b) ≤ s ^ 2 * (g a * (Y a - Y b) ^ 2) := by
      intro a b hab
      set u := s * (Y a - Y b)
      have hu : 0 ≤ u := mul_nonneg hs (sub_nonneg.mpr hab)
      have hexp : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have hdiff_eq : g a - g b = g a * (1 - Real.exp (-u)) := by
        dsimp only [g, u]
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      rw [hdiff_eq]
      have hle : u * (g a * (1 - Real.exp (-u))) ≤ u * (g a * u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (hg a).le) hu
      calc u * (g a * (1 - Real.exp (-u))) ≤ u * (g a * u) := hle
        _ = s ^ 2 * (g a * (Y a - Y b) ^ 2) := by dsimp only [u]; ring
    rcases le_total (Y ω') (Y ω) with hle | hle
    · have h1 := hcase ω ω' hle
      have hmax1 : max (Y ω - Y ω') 0 = Y ω - Y ω' := max_eq_left (sub_nonneg.mpr hle)
      have hnonneg : 0 ≤ s ^ 2 * (g ω' * (max (Y ω' - Y ω) 0) ^ 2) := by positivity
      rw [hmax1]
      linarith
    · have h1 := hcase ω' ω hle
      have hsym : s * (Y ω - Y ω') * (g ω - g ω') = s * (Y ω' - Y ω) * (g ω' - g ω) := by ring
      have hmax2 : max (Y ω' - Y ω) 0 = Y ω' - Y ω := max_eq_left (sub_nonneg.mpr hle)
      have hnonneg : 0 ≤ s ^ 2 * (g ω * (max (Y ω - Y ω') 0) ^ 2) := by positivity
      rw [hsym, hmax2]
      linarith
  have h2 : 2 * P.entropy g ≤
      2 * (s ^ 2 * (P.prod P).expect (fun p => g p.1 * (max (Y p.1 - Y p.2) 0) ^ 2)) := by
    calc 2 * P.entropy g
        = P.entropy g + P.entropy g := by ring
      _ ≤ (P.prod P).expect (fun p => F p.1 p.2) + (P.prod P).expect (fun p => F p.2 p.1) := by
            rw [← hswap F]; linarith
      _ = (P.prod P).expect (fun p => F p.1 p.2 + F p.2 p.1) := ((P.prod P).expect_add _ _).symm
      _ ≤ (P.prod P).expect (fun p =>
            s ^ 2 * (g p.1 * (max (Y p.1 - Y p.2) 0) ^ 2 + g p.2 * (max (Y p.2 - Y p.1) 0) ^ 2)) :=
            (P.prod P).expect_mono (fun p => hpt_symm p.1 p.2)
      _ = s ^ 2 * ((P.prod P).expect (fun p => g p.1 * (max (Y p.1 - Y p.2) 0) ^ 2) +
            (P.prod P).expect (fun p => g p.2 * (max (Y p.2 - Y p.1) 0) ^ 2)) := by
            rw [(P.prod P).expect_const_mul, (P.prod P).expect_add]
      _ = 2 * (s ^ 2 * (P.prod P).expect (fun p => g p.1 * (max (Y p.1 - Y p.2) 0) ^ 2)) := by
            rw [← hswap (fun ω ω' => g ω * (max (Y ω - Y ω') 0) ^ 2)]; ring
  linarith

/-- KL divergence `D_KL(Q ‖ P)` for finite probability distributions. -/
noncomputable def klDiv (Q P : FinProb Ω) : ℝ :=
  ∑ ω, if Q.weight ω = 0 then 0 else Q.weight ω * Real.log (Q.weight ω / P.weight ω)

/-- KL–Jensen lower bound: if `Q ≪ P` and `Q(E) > 0`, then
`P(E) ≥ Q(E) exp(-(D_KL(Q ‖ P) + e^{-1}) / Q(E))`. -/
lemma kl_jensen_lower (Q P : FinProb Ω) (E : Ω → Prop)
    (habs : ∀ ω, P.weight ω = 0 → Q.weight ω = 0)
    (hQE : 0 < Q.prob E) :
    Q.prob E * Real.exp (-(klDiv Q P + Real.exp (-1)) / Q.prob E) ≤ P.prob E := by
  classical
  -- First note `P(E) > 0` since `Q(E) > 0` and `Q ≪ P`.
  have hPE : 0 < P.prob E := by
    by_contra h
    have h0 : P.prob E = 0 := le_antisymm (not_lt.mp h) (P.prob_nonneg E)
    have hP0 : ∀ ω ∈ Finset.univ.filter E, P.weight ω = 0 := by
      intro ω hω
      have hsum0 : ∑ ω' ∈ Finset.univ.filter E, P.weight ω' = 0 := by
        simpa [prob] using h0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => P.nonneg x)).mp hsum0 ω hω
    have hQ0 : Q.prob E = 0 := by
      simp only [prob]
      exact Finset.sum_eq_zero (fun ω hω => habs ω (hP0 ω hω))
    linarith
  set term : Ω → ℝ := fun ω =>
    if Q.weight ω = 0 then 0 else Q.weight ω * Real.log (Q.weight ω / P.weight ω)
  have hsplit : klDiv Q P =
      (∑ ω ∈ Finset.univ.filter E, term ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), term ω) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ E term).symm
  -- Elementary bound `u * log u ≥ -e^{-1}` for `u > 0`.
  have hulogu : ∀ u : ℝ, 0 < u → -Real.exp (-1) ≤ u * Real.log u := by
    intro u hu
    have hpos : 0 < (u * Real.exp 1)⁻¹ := inv_pos.mpr (mul_pos hu (Real.exp_pos 1))
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv, Real.log_mul hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
    have hinv : (u * Real.exp 1)⁻¹ = Real.exp (-1) / u := by
      rw [Real.exp_neg, div_eq_mul_inv, mul_comm, mul_inv]
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at hmul
    linarith
  -- Bound on `¬ E`: each term is `≥ -e^{-1} * P.weight ω`.
  have hnotE_pt : ∀ ω, -Real.exp (-1) * P.weight ω ≤ term ω := by
    intro ω
    dsimp only [term]
    split_ifs with hQ0
    · have : 0 ≤ Real.exp (-1) * P.weight ω := mul_nonneg (Real.exp_pos _).le (P.nonneg ω)
      linarith
    · have hP_ne : P.weight ω ≠ 0 := fun hP0 => hQ0 (habs ω hP0)
      have hP_pos : 0 < P.weight ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hP_ne)
      have hQ_pos : 0 < Q.weight ω := lt_of_le_of_ne (Q.nonneg ω) (Ne.symm hQ0)
      have h1 := hulogu (Q.weight ω / P.weight ω) (div_pos hQ_pos hP_pos)
      have hmul := mul_le_mul_of_nonneg_left h1 hP_pos.le
      have hEq : P.weight ω * (Q.weight ω / P.weight ω * Real.log (Q.weight ω / P.weight ω)) =
          Q.weight ω * Real.log (Q.weight ω / P.weight ω) := by
        field_simp [hP_pos.ne']
      linarith
  have hnotE : -Real.exp (-1) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), term ω := by
    have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), (-Real.exp (-1) * P.weight ω) ≤
        ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), term ω :=
      Finset.sum_le_sum (fun ω _ => hnotE_pt ω)
    rw [← Finset.mul_sum] at h1
    have hP_le : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), P.weight ω ≤ 1 := by
      calc ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), P.weight ω
          ≤ ∑ ω ∈ Finset.univ, P.weight ω := Finset.sum_le_univ_sum_of_nonneg P.nonneg
        _ = 1 := P.sum_one
    have h2 : -Real.exp (-1) ≤ -Real.exp (-1) * ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E ω), P.weight ω := by
      have := mul_le_mul_of_nonneg_left hP_le (Real.exp_pos (-1)).le
      linarith
    linarith
  -- Log-sum bound on `E`: `∑_{ω ∈ E} term ω ≥ Q(E) log(Q(E) / P(E))`.
  have hE_pt : ∀ ω,
      Q.weight ω * Real.log (Q.prob E / P.prob E) + Q.weight ω -
        (Q.prob E / P.prob E) * P.weight ω ≤ term ω := by
    intro ω
    dsimp only [term]
    split_ifs with hQ0
    · rw [hQ0, zero_mul, add_zero, zero_sub]
      have : 0 ≤ (Q.prob E / P.prob E) * P.weight ω :=
        mul_nonneg (div_pos hQE hPE).le (P.nonneg ω)
      linarith
    · have hP_ne : P.weight ω ≠ 0 := fun hP0 => hQ0 (habs ω hP0)
      have hP_pos : 0 < P.weight ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hP_ne)
      have hQ_pos : 0 < Q.weight ω := lt_of_le_of_ne (Q.nonneg ω) (Ne.symm hQ0)
      set r := (P.weight ω / P.prob E) / (Q.weight ω / Q.prob E)
      have hr : 0 < r := div_pos (div_pos hP_pos hPE) (div_pos hQ_pos hQE)
      have hlog := Real.log_le_sub_one_of_pos hr
      have hmul := mul_le_mul_of_nonneg_left hlog hQ_pos.le
      have hlog_eq : Real.log r =
          Real.log (Q.prob E / P.prob E) - Real.log (Q.weight ω / P.weight ω) := by
        dsimp only [r]
        rw [Real.log_div (div_pos hP_pos hPE).ne' (div_pos hQ_pos hQE).ne',
          Real.log_div hP_pos.ne' hPE.ne', Real.log_div hQ_pos.ne' hQE.ne',
          Real.log_div hQE.ne' hPE.ne', Real.log_div hQ_pos.ne' hP_pos.ne']
        ring
      have hQr : Q.weight ω * r = (Q.prob E / P.prob E) * P.weight ω := by
        dsimp only [r]
        field_simp [hP_pos.ne', hQ_pos.ne', hPE.ne', hQE.ne']
      rw [hlog_eq, mul_sub, mul_sub, mul_one, hQr] at hmul
      linarith
  have hE : Q.prob E * Real.log (Q.prob E / P.prob E) ≤ ∑ ω ∈ Finset.univ.filter E, term ω := by
    have h1 := Finset.sum_le_sum (s := Finset.univ.filter E) (fun ω _ => hE_pt ω)
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h1
    have hQsum : ∑ ω ∈ Finset.univ.filter E, Q.weight ω = Q.prob E := by
      simp only [prob]
    have hPsum : ∑ ω ∈ Finset.univ.filter E, P.weight ω = P.prob E := by
      simp only [prob]
    rw [hQsum, hPsum, div_mul_cancel₀ _ hPE.ne'] at h1
    linarith
  have hcomb : Q.prob E * Real.log (Q.prob E / P.prob E) ≤ klDiv Q P + Real.exp (-1) := by
    linarith
  have hdiv : -(klDiv Q P + Real.exp (-1)) / Q.prob E ≤ Real.log (P.prob E / Q.prob E) := by
    rw [div_le_iff₀ hQE]
    have hneg : Real.log (P.prob E / Q.prob E) = -Real.log (Q.prob E / P.prob E) := by
      rw [Real.log_div hPE.ne' hQE.ne', Real.log_div hQE.ne' hPE.ne']; ring
    rw [hneg]
    linarith
  calc Q.prob E * Real.exp (-(klDiv Q P + Real.exp (-1)) / Q.prob E)
      ≤ Q.prob E * Real.exp (Real.log (P.prob E / Q.prob E)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) hQE.le
    _ = Q.prob E * (P.prob E / Q.prob E) := by rw [Real.exp_log (div_pos hPE hQE)]
    _ = P.prob E := mul_div_cancel₀ _ hQE.ne'

end FinProb

end SzykulaAvgReset
