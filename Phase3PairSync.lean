module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import PreimageAndCycles
public import BlueGraph
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Phase3PairSync: Submodularity, `18 log₂ n` Pair-Sync & `O(n^{-4})` Reachability on `S ∩ C_{≤ 3}`

Formalizes Section 7 (Part A):
- **Lemma 7.1a:** Exact submodularity of outer boundary `d^+(U) = |N^+(U) \ U|`, pairwise
  disjointness of inclusion-maximal traps in `U_trap(K)`, and single-edge-deleted BFS
  expansion in `G^{(-u, b)}`.
- **Theorem 7.1:** 2-color stage-2-free `O(n^{-4})` pair-synchronization within `18 log₂ n`
  outside `C_{≤ 3}` (`≤ 6 × 10^5 / n⁴` for `n ≥ N₀`).
- **Proposition 7.2(1):** `O(n^{-4})` reachability within `18 log₂ n` to the unique minimal
  closed set `T` (`|T| ≤ 3`) on `S ∩ C_{≤ 3}` (`≤ 1 / n⁴` for `n ≥ N₀`), plus
  `P(C_{≤ 3}) ≤ 2 / n` for `n ≥ 15`.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Closed-Set Events & Outer Boundary Submodularity (Lemma 7.1a) -/

/-- Event `C_k`: `A` admits a closed subset of cardinality `k`. -/
def hasClosedSetOfCard {n : ℕ} (k : ℕ) (A : BinaryDFA n) : Prop :=
  ∃ T : Finset (Fin n), T.card = k ∧ IsClosedSet A T

/-- Event `C_{≤ K}`: `A` admits a nonempty closed subset of cardinality `≤ K`. -/
def hasSmallClosedSet {n : ℕ} (K : ℕ) (A : BinaryDFA n) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ K ∧ hasClosedSetOfCard k A

/-- Out-neighborhood `N^+(U) = δ_a(U) ∪ δ_b(U)`. -/
def outNeighborhood {n : ℕ} (A : BinaryDFA n) (U : Finset (Fin n)) : Finset (Fin n) :=
  U.image (A false) ∪ U.image (A true)

/-- Outer boundary size `d^+(U) = |N^+(U) \ U|`. -/
def outBoundary {n : ℕ} (A : BinaryDFA n) (U : Finset (Fin n)) : ℕ :=
  (outNeighborhood A U \ U).card

/-- Lemma 7.1a(1): Exact submodularity `d^+(X ∪ Y) + d^+(X ∩ Y) ≤ d^+(X) + d^+(Y)`. -/
theorem outBoundary_submodular {n : ℕ} (A : BinaryDFA n) (X Y : Finset (Fin n)) :
    outBoundary A (X ∪ Y) + outBoundary A (X ∩ Y) ≤ outBoundary A X + outBoundary A Y := by
  have hcard : ∀ U : Finset (Fin n),
      outBoundary A U = ∑ v : Fin n, if v ∈ outNeighborhood A U \ U then 1 else 0 := by
    intro U
    rw [outBoundary, Finset.sum_boole]
    congr 1
    ext v
    simp
  rw [hcard, hcard, hcard, hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hN_union : outNeighborhood A (X ∪ Y) = outNeighborhood A X ∪ outNeighborhood A Y := by
    ext z
    simp [outNeighborhood, Finset.image_union]
    grind
  have hN_inter : outNeighborhood A (X ∩ Y) ⊆ outNeighborhood A X ∩ outNeighborhood A Y := by
    intro z hz
    simp only [outNeighborhood, Finset.mem_union, Finset.mem_image, Finset.mem_inter] at hz ⊢
    rcases hz with ⟨w, ⟨hwX, hwY⟩, rfl⟩ | ⟨w, ⟨hwX, hwY⟩, rfl⟩
    · exact ⟨Or.inl ⟨w, hwX, rfl⟩, Or.inl ⟨w, hwY, rfl⟩⟩
    · exact ⟨Or.inr ⟨w, hwX, rfl⟩, Or.inr ⟨w, hwY, rfl⟩⟩
  by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y
  · simp [hvX, hvY]
  · have h1 : v ∉ outNeighborhood A (X ∪ Y) \ (X ∪ Y) := by simp [hvX]
    have h2 : v ∉ outNeighborhood A X \ X := by simp [hvX]
    simp only [h1, h2, ↓reduceIte, zero_add]
    split_ifs with h3 h4
    · exact le_rfl
    · exfalso
      apply h4
      rw [Finset.mem_sdiff] at h3 ⊢
      exact ⟨(Finset.mem_inter.mp (hN_inter h3.1)).2, hvY⟩
    · exact Nat.zero_le _
    · exact le_rfl
  · have h1 : v ∉ outNeighborhood A (X ∪ Y) \ (X ∪ Y) := by simp [hvY]
    have h2 : v ∉ outNeighborhood A Y \ Y := by simp [hvY]
    simp only [h1, h2, ↓reduceIte, zero_add, add_zero]
    split_ifs with h3 h4
    · exact le_rfl
    · exfalso
      apply h4
      rw [Finset.mem_sdiff] at h3 ⊢
      exact ⟨(Finset.mem_inter.mp (hN_inter h3.1)).1, hvX⟩
    · exact Nat.zero_le _
    · exact le_rfl
  · have hNX : v ∈ outNeighborhood A (X ∪ Y) \ (X ∪ Y) ↔
        v ∈ outNeighborhood A X \ X ∨ v ∈ outNeighborhood A Y \ Y := by
      simp [hN_union, hvX, hvY]
    have hNI : v ∈ outNeighborhood A (X ∩ Y) \ (X ∩ Y) →
        v ∈ outNeighborhood A X \ X ∧ v ∈ outNeighborhood A Y \ Y := by
      intro h
      rw [Finset.mem_sdiff] at h
      have h' := Finset.mem_inter.mp (hN_inter h.1)
      exact ⟨Finset.mem_sdiff.mpr ⟨h'.1, hvX⟩, Finset.mem_sdiff.mpr ⟨h'.2, hvY⟩⟩
    by_cases hX' : v ∈ outNeighborhood A X \ X <;> by_cases hY' : v ∈ outNeighborhood A Y \ Y
    · simp only [hX', hY', ↓reduceIte]
      have hU : v ∈ outNeighborhood A (X ∪ Y) \ (X ∪ Y) := hNX.mpr (Or.inl hX')
      simp only [hU, ↓reduceIte]
      split_ifs <;> omega
    · have hU : v ∈ outNeighborhood A (X ∪ Y) \ (X ∪ Y) := hNX.mpr (Or.inl hX')
      have hI : v ∉ outNeighborhood A (X ∩ Y) \ (X ∩ Y) := fun h => hY' (hNI h).2
      simp [hX', hY', hU, hI]
    · have hU : v ∈ outNeighborhood A (X ∪ Y) \ (X ∪ Y) := hNX.mpr (Or.inr hY')
      have hI : v ∉ outNeighborhood A (X ∩ Y) \ (X ∩ Y) := fun h => hX' (hNI h).1
      simp [hX', hY', hU, hI]
    · have hU : v ∉ outNeighborhood A (X ∪ Y) \ (X ∪ Y) := by simp [hNX, hX', hY']
      have hI : v ∉ outNeighborhood A (X ∩ Y) \ (X ∩ Y) := fun h => hX' (hNI h).1
      simp [hX', hY', hU, hI]

/-- Small trap family `U_trap(K) = {U : 1 ≤ |U| ≤ K ∧ d^+(U) ≤ 1}`. -/
def isSmallTrap {n : ℕ} (A : BinaryDFA n) (K : ℕ) (U : Finset (Fin n)) : Prop :=
  1 ≤ U.card ∧ U.card ≤ K ∧ outBoundary A U ≤ 1

/-- Inclusion-maximal trap predicate in `U_trap(K)`. -/
def isMaximalTrap {n : ℕ} (A : BinaryDFA n) (K : ℕ) (M : Finset (Fin n)) : Prop :=
  isSmallTrap A K M ∧ ∀ U : Finset (Fin n), isSmallTrap A K U → M ⊆ U → U = M

/-- Out-boundary is zero iff the set is closed. -/
private lemma outBoundary_eq_zero_iff_isClosedSet {n : ℕ} (A : BinaryDFA n) (U : Finset (Fin n)) :
    outBoundary A U = 0 ↔ IsClosedSet A U := by
  simp only [outBoundary, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset,
    outNeighborhood, Finset.union_subset_iff, Finset.image_subset_iff, IsClosedSet]
  constructor
  · rintro ⟨ha, hb⟩ c x hx
    cases c
    · exact ha x hx
    · exact hb x hx
  · intro h
    exact ⟨fun x hx => h false x hx, fun x hx => h true x hx⟩

/-- Lemma 7.1a(2): Under expansion hypotheses, distinct inclusion-maximal traps in `U_trap(K)`
are pairwise disjoint. -/
theorem maximalTraps_pairwise_disjoint {n K s_min : ℕ} (A : BinaryDFA n)
    (hK1 : 1 ≤ K) (hKs : 2 * K < s_min) (hsmin : 11 ≤ s_min)
    (hclosed : ¬ hasSmallClosedSet K A)
    (hmid : ∀ U : Finset (Fin n), K + 1 ≤ U.card → U.card < s_min → 2 ≤ outBoundary A U)
    {M₁ M₂ : Finset (Fin n)} (hM₁ : isMaximalTrap A K M₁) (hM₂ : isMaximalTrap A K M₂)
    (hne : M₁ ≠ M₂) :
    Disjoint M₁ M₂ := by
  by_contra hnot
  have hne_inter : (M₁ ∩ M₂).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnot
  have hinter_pos : 1 ≤ (M₁ ∩ M₂).card := Finset.one_le_card.mpr hne_inter
  have hinter_le : (M₁ ∩ M₂).card ≤ K :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hM₁.1.2.1
  have hd_inter : 1 ≤ outBoundary A (M₁ ∩ M₂) := by
    by_contra h0
    have hzero : outBoundary A (M₁ ∩ M₂) = 0 := by omega
    have hcl : IsClosedSet A (M₁ ∩ M₂) := (outBoundary_eq_zero_iff_isClosedSet A _).mp hzero
    exact hclosed ⟨(M₁ ∩ M₂).card, hinter_pos, hinter_le, M₁ ∩ M₂, rfl, hcl⟩
  have hsub := outBoundary_submodular A M₁ M₂
  have hd_union : outBoundary A (M₁ ∪ M₂) ≤ 1 := by
    have h1 := hM₁.1.2.2
    have h2 := hM₂.1.2.2
    omega
  have hcard_union_lt : (M₁ ∪ M₂).card < s_min := by
    have hcu := Finset.card_union_add_card_inter M₁ M₂
    have h1 := hM₁.1.2.1
    have h2 := hM₂.1.2.1
    omega
  have hcard_union_le : (M₁ ∪ M₂).card ≤ K := by
    by_contra hgt
    have hge : K + 1 ≤ (M₁ ∪ M₂).card := by omega
    have h2 := hmid (M₁ ∪ M₂) hge hcard_union_lt
    omega
  have hunion_trap : isSmallTrap A K (M₁ ∪ M₂) :=
    ⟨le_trans hM₁.1.1 (Finset.card_le_card Finset.subset_union_left), hcard_union_le, hd_union⟩
  have heq₁ : M₁ ∪ M₂ = M₁ := hM₁.2 (M₁ ∪ M₂) hunion_trap Finset.subset_union_left
  have heq₂ : M₁ ∪ M₂ = M₂ := hM₂.2 (M₁ ∪ M₂) hunion_trap Finset.subset_union_right
  exact hne (heq₁.symm.trans heq₂)

/-! ## Exact Cylinder-Event Probabilities & Closed-Set Union Bound -/

/-- Pushforward probability along an equivalence. -/
private lemma prob_mapEquiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P : FinProb Ω₁) (e : Ω₁ ≃ Ω₂) (E : Ω₂ → Prop) :
    (P.mapEquiv e).prob E = P.prob (fun x => E (e x)) := by
  classical
  simp only [FinProb.prob, FinProb.mapEquiv]
  refine Finset.sum_bij (fun y _ => e.symm y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa using hy
  · intro y₁ _ y₂ _ h
    exact e.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨e x, by simp [hx], by simp⟩
  · intro y _
    rfl

/-- Exact probability of a cylinder event `∀ p ∈ S, A p.1 p.2 ∈ target p` under `dfaProb n`. -/
private lemma dfaProb_forall_mem {n : ℕ} [NeZero n]
    (S : Finset (Bool × Fin n)) (target : Bool × Fin n → Finset (Fin n)) :
    (dfaProb n).prob (fun A => ∀ p ∈ S, A p.1 p.2 ∈ target p) =
      ∏ p ∈ S, ((target p).card : ℝ) / (n : ℝ) := by
  classical
  rw [dfaProb_eq_mapEquiv_pi n, prob_mapEquiv]
  rw [FinProb.prob_eq_expect_indicator]
  let f : (Bool × Fin n) → Fin n → ℝ := fun p q =>
    if p ∈ S then (if q ∈ target p then 1 else 0) else 1
  have hprod : ∀ x : (Bool × Fin n) → Fin n,
      (if (∀ p ∈ S, (dfaEquivPi n).symm x p.1 p.2 ∈ target p) then (1 : ℝ) else 0) =
        ∏ p : Bool × Fin n, f p (x p) := by
    intro x
    by_cases h : ∀ p ∈ S, x p ∈ target p
    · have h' : ∀ p ∈ S, (dfaEquivPi n).symm x p.1 p.2 ∈ target p := h
      rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn)]
      symm
      refine Finset.prod_eq_one fun p _ => ?_
      by_cases hp : p ∈ S
      · simp [f, hp, h p hp]
      · simp [f, hp]
    · have h' : ¬ ∀ p ∈ S, (dfaEquivPi n).symm x p.1 p.2 ∈ target p := h
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h')]
      push Not at h
      rcases h with ⟨p₀, hp₀S, hp₀not⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [f, hp₀S, hp₀not])
  trans (FinProb.pi (fun _ : Bool × Fin n => FinProb.uniform (Ω := Fin n))).expect
      (fun x => ∏ p : Bool × Fin n, f p (x p))
  · congr 1
    ext x
    rw [← hprod x]
    split_ifs <;> rfl
  rw [FinProb.expect_pi_prod]
  have hexp : ∀ p : Bool × Fin n,
      (FinProb.uniform (Ω := Fin n)).expect (f p) =
        if p ∈ S then ((target p).card : ℝ) / (n : ℝ) else 1 := by
    intro p
    by_cases hp : p ∈ S
    · simp only [hp, ↓reduceIte, FinProb.expect, FinProb.uniform, Fintype.card_fin, f]
      rw [← Finset.mul_sum]
      have hsum : (∑ q : Fin n, if q ∈ target p then (1 : ℝ) else 0) = ((target p).card : ℝ) := by
        simp
      rw [hsum, inv_mul_eq_div]
    · simp only [hp, ↓reduceIte, f]
      exact FinProb.expect_const _ 1
  simp_rw [hexp]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- Exact probability that a fixed subset `T` is closed under `dfaProb n`. -/
private lemma dfaProb_isClosedSet {n : ℕ} [NeZero n] (T : Finset (Fin n)) :
    (dfaProb n).prob (fun A => IsClosedSet A T) =
      (((T.card : ℝ) / (n : ℝ)) ^ (2 * T.card)) := by
  have heq : (fun A : BinaryDFA n => IsClosedSet A T) =
      (fun A : BinaryDFA n => ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ T, A p.1 p.2 ∈ T) := by
    ext A
    simp only [IsClosedSet, Finset.mem_product, Finset.mem_univ, true_and, Prod.forall]
  rw [heq, dfaProb_forall_mem, Finset.prod_const, Finset.card_product, Finset.card_univ,
    Fintype.card_bool]

/-- Union bound for `hasClosedSetOfCard k`: `P(C_k) ≤ C(n, k) * (k / n)^{2k}`. -/
private lemma prob_hasClosedSetOfCard_le {n : ℕ} [NeZero n] (k : ℕ) :
    (dfaProb n).prob (hasClosedSetOfCard k) ≤
      (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (2 * k) := by
  have heq : hasClosedSetOfCard (n := n) k =
      fun A => ∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, IsClosedSet A T := by
    ext A
    simp only [hasClosedSetOfCard, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [heq]
  calc (dfaProb n).prob (fun A => ∃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, IsClosedSet A T)
      ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (dfaProb n).prob (fun A => IsClosedSet A T) :=
        FinProb.prob_exists_finset_le _ _ _
    _ = ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((k : ℝ) / (n : ℝ)) ^ (2 * k) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [dfaProb_isClosedSet, (Finset.mem_powersetCard.mp hT).2]
    _ = (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (2 * k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-! ## Elementary Factorial, Binomial, and `N₀` Arithmetic Helpers -/

/-- `x^k / k! ≤ exp x` for `x ≥ 0`. -/
private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  exact le_trans (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem) hsum

/-- `C(n, k) ≤ n^k / k!`. -/
private lemma choose_le_pow_div_factorial (n k : ℕ) :
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have h1 : n.choose k * k.factorial = n.descFactorial k := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have h3 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast h1.le.trans h2
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  exact (le_div_iff₀ hfac).mpr h3

/-- `C(n, k) ≤ (e * n / k)^k` for `k ≥ 1`. -/
private lemma choose_le_exp_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 := choose_le_pow_div_factorial n k
  have h2 := pow_div_factorial_le_exp (x := (k : ℝ)) (le_of_lt hkpos) k
  have he : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (n.choose k : ℝ)
      ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := h1
    _ = ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
        rw [div_pow]
        have hk0 : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hkpos)
        field_simp
    _ ≤ ((n : ℝ) / (k : ℝ)) ^ k * Real.exp (k : ℝ) := by
        gcongr
    _ = ((n : ℝ) / (k : ℝ)) ^ k * (Real.exp 1) ^ k := by rw [he]
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]
        ring_nf

/-- For `n ≥ N₀ = 2^500` and `k ≤ 500`, `2^k ≤ n` as reals. -/
private lemma two_pow_le_of_N0 {n : ℕ} (hn : N0 ≤ n) {k : ℕ} (hk : k ≤ 500) :
    (2 : ℝ) ^ k ≤ (n : ℝ) := by
  have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (500 : ℕ) := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact le_trans h1 h2

/-- `Real.log x ≤ x^a / a` for `x > 0`, `a > 0`. -/
private lemma log_le_rpow_div_pos {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  have h1 : Real.log (x ^ a) ≤ x ^ a - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)
  rw [Real.log_rpow hx] at h1
  have h2 : a * Real.log x ≤ x ^ a := by linarith
  exact (le_div_iff₀ ha).mpr (by linarith)

/-! ## Global Expansion Event `E_exp` & Its Probability Bounds -/

/-- Exact union bound for `d^+(U) < b`: `P(d^+(U) < b) ≤ C(n - |U|, b - 1) * ((|U| + b - 1) / n)^{2|U|}`. -/
private lemma prob_outBoundary_lt_le {n : ℕ} [NeZero n] (U : Finset (Fin n)) (b : ℕ)
    (hb1 : 1 ≤ b) (hbn : U.card + b - 1 ≤ n) :
    (dfaProb n).prob (fun A => outBoundary A U < b) ≤
      ((n - U.card).choose (b - 1) : ℝ) *
        (((U.card + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * U.card) := by
  have hsub : ∀ A : BinaryDFA n, outBoundary A U < b →
      ∃ Z ∈ (Finset.univ \ U).powersetCard (b - 1),
        ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ U, A p.1 p.2 ∈ U ∪ Z := by
    intro A hlt
    have hle : (outNeighborhood A U \ U).card ≤ b - 1 := by
      unfold outBoundary at hlt; omega
    have hsub_u : outNeighborhood A U \ U ⊆ Finset.univ \ U := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    have hcard_u : b - 1 ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
      omega
    have hle_diff : b - 1 - (outNeighborhood A U \ U).card ≤
        ((Finset.univ \ U) \ (outNeighborhood A U \ U)).card := by
      rw [Finset.card_sdiff_of_subset hsub_u]
      omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hle_diff
    let Z := (outNeighborhood A U \ U) ∪ W
    have hdisjW : Disjoint (outNeighborhood A U \ U) W :=
      Finset.disjoint_of_subset_right hWsub disjoint_sdiff_self_right
    have hsubZ : outNeighborhood A U \ U ⊆ Z := Finset.subset_union_left
    have hZsub : Z ⊆ Finset.univ \ U :=
      Finset.union_subset hsub_u (hWsub.trans Finset.sdiff_subset)
    have hZcard : Z.card = b - 1 := by
      rw [Finset.card_union_of_disjoint hdisjW, hWcard]; omega
    refine ⟨Z, Finset.mem_powersetCard.mpr ⟨hZsub, hZcard⟩, ?_⟩
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨_, hxU⟩
    by_cases hmem : A p.1 p.2 ∈ U
    · exact Finset.mem_union_left Z hmem
    · apply Finset.mem_union_right U
      apply hsubZ
      rw [Finset.mem_sdiff]
      refine ⟨?_, hmem⟩
      unfold outNeighborhood
      cases hc : p.1
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, hxU, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2, hxU, rfl⟩)
  calc (dfaProb n).prob (fun A => outBoundary A U < b)
      ≤ (dfaProb n).prob (fun A => ∃ Z ∈ (Finset.univ \ U).powersetCard (b - 1),
          ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ U, A p.1 p.2 ∈ U ∪ Z) :=
        FinProb.prob_mono _ hsub
    _ ≤ ∑ Z ∈ (Finset.univ \ U).powersetCard (b - 1),
          (dfaProb n).prob (fun A => ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ U, A p.1 p.2 ∈ U ∪ Z) :=
        FinProb.prob_exists_finset_le _ _ _
    _ = ∑ Z ∈ (Finset.univ \ U).powersetCard (b - 1),
          (((U.card + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * U.card) := by
        refine Finset.sum_congr rfl fun Z hZ => ?_
        rw [dfaProb_forall_mem, Finset.prod_const, Finset.card_product, Finset.card_univ,
          Fintype.card_bool]
        rcases Finset.mem_powersetCard.mp hZ with ⟨hZsub, hZcard⟩
        have hdisj : Disjoint U Z := by
          rw [Finset.disjoint_left]
          intro x hxU hxZ
          exact (Finset.mem_sdiff.mp (hZsub hxZ)).2 hxU
        rw [Finset.card_union_of_disjoint hdisj, hZcard]
        have : U.card + (b - 1) = U.card + b - 1 := by omega
        rw [this]
    _ = ((n - U.card).choose (b - 1) : ℝ) *
          (((U.card + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * U.card) := by
        rw [Finset.sum_const, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- `P(C_4) ≤ 2731 / n^4` for `n ≥ N₀`. -/
private lemma prob_hasClosedSetOfCard_four (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    (dfaProb n).prob (hasClosedSetOfCard 4) ≤ 2731 / (n : ℝ) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num)
    linarith
  calc (dfaProb n).prob (hasClosedSetOfCard 4)
      ≤ (n.choose 4 : ℝ) * ((4 : ℝ) / (n : ℝ)) ^ (2 * 4) := prob_hasClosedSetOfCard_le 4
    _ ≤ ((n : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * ((4 : ℝ) / (n : ℝ)) ^ 8 := by
        gcongr
        exact choose_le_pow_div_factorial n 4
    _ = (65536 / 24 : ℝ) / (n : ℝ) ^ 4 := by
        have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
        rw [hfac]
        field_simp
        ring
    _ ≤ 2731 / (n : ℝ) ^ 4 := by
        gcongr
        norm_num

/-- Mid-range expansion event: every set `5 ≤ |U| ≤ 19` has `d^+(U) ≥ 2`. -/
private def midExpandEvent (n : ℕ) (A : BinaryDFA n) : Prop :=
  ∀ U : Finset (Fin n), 5 ≤ U.card → U.card ≤ 19 → 2 ≤ outBoundary A U

/-- `P(¬ midExpandEvent n) ≤ 504000 / n^4` for `n ≥ N₀`. -/
private lemma prob_not_midExpandEvent (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    (dfaProb n).prob (fun A => ¬ midExpandEvent n A) ≤ 504000 / (n : ℝ) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  have hn_big : (2 : ℝ) ^ 200 ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 200) (by norm_num)
  have hsub : ∀ A : BinaryDFA n, ¬ midExpandEvent n A →
      ∃ s ∈ Finset.Icc 5 19, ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        outBoundary A U < 2 := by
    intro A hnot
    unfold midExpandEvent at hnot
    push Not at hnot
    rcases hnot with ⟨U, h5, h19, hlt⟩
    exact ⟨U.card, Finset.mem_Icc.mpr ⟨h5, h19⟩,
      U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩, hlt⟩
  have hstep : ∀ s ∈ Finset.Icc 5 19,
      (dfaProb n).prob (fun A => ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        outBoundary A U < 2) ≤
      (n.choose s : ℝ) * (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) := by
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨hs5, hs19⟩
    calc (dfaProb n).prob (fun A => ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            outBoundary A U < 2)
        ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (dfaProb n).prob (fun A => outBoundary A U < 2) :=
          FinProb.prob_exists_finset_le _ _ _
      _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) := by
          refine Finset.sum_le_sum fun U hU => ?_
          have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
          have hbn : U.card + 2 - 1 ≤ n := by
            have hn20 : (20 : ℝ) ≤ (n : ℝ) := by
              have h1 : (20 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
              linarith only [h1, two_pow_le_of_N0 hn (k := 5) (by norm_num)]
            have hn20N : 20 ≤ n := by exact_mod_cast hn20
            omega
          have h1 := prob_outBoundary_lt_le U 2 (by norm_num) hbn
          rw [hUc] at h1
          have hch : ((n - s).choose 1 : ℝ) ≤ (n : ℝ) := by
            rw [Nat.choose_one_right]
            exact_mod_cast Nat.sub_le n s
          have hadd : s + 2 - 1 = s + 1 := by omega
          rw [hadd] at h1
          calc (dfaProb n).prob (fun A => outBoundary A U < 2)
              ≤ ((n - s).choose 1 : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) := h1
            _ ≤ (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) := by gcongr
      _ = (n.choose s : ℝ) * ((n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = _ := by ring
  have hsum_le : ∑ s ∈ Finset.Icc 5 19,
      (n.choose s : ℝ) * (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) ≤
      504000 / (n : ℝ) ^ 4 := by
    have hsplit : Finset.Icc 5 19 = insert 5 (Finset.Icc 6 19) := by decide
    rw [hsplit, Finset.sum_insert (by decide)]
    have h5 : (n.choose 5 : ℝ) * (n : ℝ) * (((5 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * 5) ≤
        503885 / (n : ℝ) ^ 4 := by
      calc (n.choose 5 : ℝ) * (n : ℝ) * (((5 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * 5)
          ≤ ((n : ℝ) ^ 5 / ((5 : ℕ).factorial : ℝ)) * (n : ℝ) * ((6 : ℝ) / (n : ℝ)) ^ 10 := by
            gcongr
            · exact choose_le_pow_div_factorial n 5
            · norm_num
        _ = (6 ^ 10 / 120 : ℝ) / (n : ℝ) ^ 4 := by
            have hfac : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num
            rw [hfac]; field_simp
        _ ≤ 503885 / (n : ℝ) ^ 4 := by gcongr; norm_num
    have h6_19 : ∑ s ∈ Finset.Icc 6 19,
        (n.choose s : ℝ) * (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) ≤
        14 / (n : ℝ) ^ 4 := by
      calc ∑ s ∈ Finset.Icc 6 19,
            (n.choose s : ℝ) * (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s)
          ≤ ∑ _s ∈ Finset.Icc 6 19, (1 : ℝ) / (n : ℝ) ^ 4 := by
            refine Finset.sum_le_sum fun s hs => ?_
            rcases Finset.mem_Icc.mp hs with ⟨hs6, hs19⟩
            have hch : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by
              calc (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) :=
                    choose_le_pow_div_factorial n s
                _ ≤ (n : ℝ) ^ s / 1 := by
                    gcongr
                    exact_mod_cast Nat.factorial_pos s
                _ = (n : ℝ) ^ s := div_one _
            have hs1 : ((s + 1 : ℕ) : ℝ) ≤ 20 := by exact_mod_cast (show s + 1 ≤ 20 by omega)
            have h20 : ((s + 1 : ℕ) : ℝ) ^ (2 * s) ≤ (20 : ℝ) ^ 38 := by
              calc ((s + 1 : ℕ) : ℝ) ^ (2 * s)
                  ≤ (20 : ℝ) ^ (2 * s) := pow_le_pow_left₀ (by positivity) hs1 _
                _ ≤ (20 : ℝ) ^ 38 := pow_le_pow_right₀ (by norm_num) (by omega)
            have hpow_n : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ (s - 1) := by
              refine pow_le_pow_right₀ ?_ (by omega)
              linarith [two_pow_le_of_N0 hn (k := 1) (by norm_num)]
            have h20_le_n : (20 : ℝ) ^ 38 ≤ (n : ℝ) := by
              have h1 : (20 : ℝ) ^ 38 ≤ (32 : ℝ) ^ 38 :=
                pow_le_pow_left₀ (by norm_num) (by norm_num) 38
              have h2 : (32 : ℝ) ^ 38 = (2 : ℝ) ^ 190 := by norm_num
              have h3 : (2 : ℝ) ^ 190 ≤ (2 : ℝ) ^ 200 :=
                pow_le_pow_right₀ (by norm_num) (by norm_num)
              linarith
            calc (n.choose s : ℝ) * (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s)
                ≤ (n : ℝ) ^ s * (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) := by gcongr
              _ = ((s + 1 : ℕ) : ℝ) ^ (2 * s) / (n : ℝ) ^ (s - 1) := by
                  rw [div_pow]
                  have heq : 2 * s = (s + 1) + (s - 1) := by omega
                  rw [heq, pow_add, pow_succ]
                  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
                  field_simp
                  ring
              _ ≤ (20 : ℝ) ^ 38 / (n : ℝ) ^ 5 := by gcongr
              _ ≤ (n : ℝ) / (n : ℝ) ^ 5 := by gcongr
              _ = 1 / (n : ℝ) ^ 4 := by field_simp
        _ = 14 / (n : ℝ) ^ 4 := by
            rw [Finset.sum_const]
            have hc : (Finset.Icc 6 19).card = 14 := by decide
            rw [hc, nsmul_eq_mul]; ring
    have hbound : 503885 / (n : ℝ) ^ 4 + 14 / (n : ℝ) ^ 4 ≤ 504000 / (n : ℝ) ^ 4 := by
      have hpos4 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos hn_pos 4
      rw [← add_div]
      gcongr
      norm_num
    linarith only [h5, h6_19, hbound]
  calc (dfaProb n).prob (fun A => ¬ midExpandEvent n A)
      ≤ (dfaProb n).prob (fun A => ∃ s ∈ Finset.Icc 5 19,
          ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, outBoundary A U < 2) :=
        FinProb.prob_mono _ hsub
    _ ≤ ∑ s ∈ Finset.Icc 5 19,
          (dfaProb n).prob (fun A => ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            outBoundary A U < 2) :=
        FinProb.prob_exists_finset_le _ _ _
    _ ≤ ∑ s ∈ Finset.Icc 5 19,
          (n.choose s : ℝ) * (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) :=
        Finset.sum_le_sum hstep
    _ ≤ 504000 / (n : ℝ) ^ 4 := hsum_le

/-- Large-range expansion event `E_{exp, 20}`: every `20 ≤ |U| ≤ 0.05 n` has `d^+(U) ≥ ⌈|U|/10⌉`. -/
private def largeExpandEvent (n : ℕ) (A : BinaryDFA n) : Prop :=
  ∀ U : Finset (Fin n), 20 ≤ U.card → (U.card : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) →
    (U.card + 9) / 10 ≤ outBoundary A U

/-- `P(¬ E_{exp, 20}) ≤ n^{-10}` for `n ≥ N₀`. -/
private lemma prob_not_largeExpandEvent (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    (dfaProb n).prob (fun A => ¬ largeExpandEvent n A) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  have hsub : ∀ A : BinaryDFA n, ¬ largeExpandEvent n A →
      ∃ s ∈ Finset.Icc 20 (n / 20),
        ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          outBoundary A U < (s + 9) / 10 := by
    intro A hnot
    unfold largeExpandEvent at hnot
    push Not at hnot
    rcases hnot with ⟨U, h20, h05, hlt⟩
    have hdiv : U.card ≤ n / 20 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : (U.card : ℝ) * 20 ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    exact ⟨U.card, Finset.mem_Icc.mpr ⟨h20, hdiv⟩,
      U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩, hlt⟩
  have hterm : ∀ s ∈ Finset.Icc 20 (n / 20),
      (dfaProb n).prob (fun A => ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        outBoundary A U < (s + 9) / 10) ≤ (n : ℝ) ^ (-(11 : ℤ)) := by
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨hs20, hs05⟩
    set b := (s + 9) / 10
    have hb1 : 1 ≤ b := by omega
    have hb_sub : 1 ≤ b - 1 := by omega
    have hbm1_le : ((b - 1 : ℕ) : ℝ) ≤ (s : ℝ) / 10 := by
      have h1 : 10 * (b - 1) ≤ s := by omega
      have h2 : (10 : ℝ) * ((b - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
      linarith
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hbm1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by positivity
    have hs05_mul : s * 20 ≤ n := (Nat.le_div_iff_mul_le (by norm_num : 0 < 20)).mp hs05
    have hs05R : (s : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
      have : (s : ℝ) * 20 ≤ (n : ℝ) := by exact_mod_cast hs05_mul
      linarith only [this]
    have hbn : s + b - 1 ≤ n := by omega
    have hstep1 : (dfaProb n).prob (fun A => ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          outBoundary A U < b) ≤
        (n.choose s : ℝ) * ((n - s).choose (b - 1) : ℝ) *
          (((s + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) := by
      calc _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              (dfaProb n).prob (fun A => outBoundary A U < b) :=
            FinProb.prob_exists_finset_le _ _ _
        _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              ((n - s).choose (b - 1) : ℝ) *
                (((s + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) := by
            refine Finset.sum_le_sum fun U hU => ?_
            have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
            simpa [hUc] using prob_outBoundary_lt_le U b hb1 (by rw [hUc]; exact hbn)
        _ = (n.choose s : ℝ) * (((n - s).choose (b - 1) : ℝ) *
              (((s + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = _ := by ring
    -- Bound C(n, s) ≤ (e n / s)^s and C(n - s, b - 1) ≤ (10 e n / s)^(s/10)
    have hch1 : (n.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s :=
      choose_le_exp_pow n s (by omega)
    have hch2 : ((n - s).choose (b - 1) : ℝ) ≤
        (10 * Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 10) := by
      have hle_n : ((n - s).choose (b - 1) : ℝ) ≤ (n.choose (b - 1) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose (b - 1) (Nat.sub_le n s)
      have h2 := choose_le_exp_pow n (b - 1) hb_sub
      -- Show (e n / (b-1))^(b-1) ≤ (10 e n / s)^(s/10) via log monotonicity of x ↦ x * log(e n / x) on (0, n]
      have hlog_mono : ((b - 1 : ℕ) : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / ((b - 1 : ℕ) : ℝ)) ≤
          ((s : ℝ) / 10) * Real.log (Real.exp 1 * (n : ℝ) / ((s : ℝ) / 10)) := by
        -- f(t) = t * log(e n / t) = t * (1 + log n - log t), f'(t) = log(n / t) ≥ 0 on (0, n]
        set t₁ : ℝ := ((b - 1 : ℕ) : ℝ)
        set t₂ : ℝ := (s : ℝ) / 10
        have ht12 : t₁ ≤ t₂ := hbm1_le
        have ht2n : t₂ ≤ (n : ℝ) := by
          have : (s : ℝ) / 10 ≤ (n : ℝ) := by linarith only [hs05R, hn_pos]
          exact this
        have h1 : Real.log (t₂ / t₁) ≤ t₂ / t₁ - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by positivity) hbm1_pos)
        -- Equivalently: t₂ (1 + log n - log t₂) - t₁ (1 + log n - log t₁)
        -- = (t₂ - t₁) log(n / t₂) + (t₂ - t₁) - t₁ log(t₂ / t₁) ≥ 0
        have hlog_nt2 : 0 ≤ Real.log ((n : ℝ) / t₂) :=
          Real.log_nonneg ((one_le_div (by positivity)).mpr ht2n)
        have hdiff : 0 ≤ (t₂ - t₁) * Real.log ((n : ℝ) / t₂) +
            ((t₂ - t₁) - t₁ * Real.log (t₂ / t₁)) := by
          have hA : 0 ≤ (t₂ - t₁) * Real.log ((n : ℝ) / t₂) :=
            mul_nonneg (sub_nonneg.mpr ht12) hlog_nt2
          have hB : t₁ * Real.log (t₂ / t₁) ≤ t₂ - t₁ := by
            have := mul_le_mul_of_nonneg_left h1 (le_of_lt hbm1_pos)
            have hmul : t₁ * (t₂ / t₁ - 1) = t₂ - t₁ := by field_simp
            linarith
          linarith
        have hrewrite : t₂ * Real.log (Real.exp 1 * (n : ℝ) / t₂) -
            t₁ * Real.log (Real.exp 1 * (n : ℝ) / t₁) =
            (t₂ - t₁) * Real.log ((n : ℝ) / t₂) + ((t₂ - t₁) - t₁ * Real.log (t₂ / t₁)) := by
          have ht2p : 0 < t₂ := by positivity
          have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
          rw [Real.log_div (mul_ne_zero he (ne_of_gt hn_pos)) (ne_of_gt ht2p),
              Real.log_mul he (ne_of_gt hn_pos), Real.log_exp,
              Real.log_div (mul_ne_zero he (ne_of_gt hn_pos)) (ne_of_gt hbm1_pos),
              Real.log_mul he (ne_of_gt hn_pos), Real.log_exp,
              Real.log_div (ne_of_gt hn_pos) (ne_of_gt ht2p),
              Real.log_div (ne_of_gt ht2p) (ne_of_gt hbm1_pos)]
          ring
        linarith
      have hexp_mono := Real.exp_le_exp.mpr hlog_mono
      have hlhs : Real.exp (((b - 1 : ℕ) : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / ((b - 1 : ℕ) : ℝ))) =
          (Real.exp 1 * (n : ℝ) / ((b - 1 : ℕ) : ℝ)) ^ (b - 1) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by positivity), Real.rpow_natCast]
      have hrhs : Real.exp (((s : ℝ) / 10) * Real.log (Real.exp 1 * (n : ℝ) / ((s : ℝ) / 10))) =
          (10 * Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 10) := by
        have heq : Real.exp 1 * (n : ℝ) / ((s : ℝ) / 10) = 10 * Real.exp 1 * (n : ℝ) / (s : ℝ) := by
          field_simp
        rw [heq, mul_comm, ← Real.rpow_def_of_pos (by positivity)]
      rw [hlhs, hrhs] at hexp_mono
      exact le_trans hle_n (le_trans h2 hexp_mono)
    have hsb : (((s + b - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ (11 / 10 : ℝ) * ((s : ℝ) / (n : ℝ)) := by
      have h1 : ((s + b - 1 : ℕ) : ℝ) = (s : ℝ) + ((b - 1 : ℕ) : ℝ) := by
        have : s + b - 1 = s + (b - 1) := by omega
        rw [this, Nat.cast_add]
      rw [h1]
      have : (s : ℝ) + ((b - 1 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * (s : ℝ) := by linarith
      calc ((s : ℝ) + ((b - 1 : ℕ) : ℝ)) / (n : ℝ)
          ≤ ((11 / 10 : ℝ) * (s : ℝ)) / (n : ℝ) := by gcongr
        _ = (11 / 10 : ℝ) * ((s : ℝ) / (n : ℝ)) := by ring
    -- Combine into (5 * (s/n)^0.9)^s
    have hcomb : (n.choose s : ℝ) * ((n - s).choose (b - 1) : ℝ) *
        (((s + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) ≤
        (5 * ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ s := by
      have hprod1 : (n.choose s : ℝ) * ((n - s).choose (b - 1) : ℝ) *
          (((s + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) ≤
          (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
          (10 * Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 10) *
          ((11 / 10 : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (2 * s) := by
        gcongr
      -- Simplify RHS = (e * (10 e)^(1/10) * (11/10)^2 * (s/n)^(9/10))^s
      have hconst : Real.exp 1 * (10 * Real.exp 1) ^ ((1 : ℝ) / 10) * (11 / 10 : ℝ) ^ 2 ≤ 5 := by
        have he : Real.exp 1 ≤ 272 / 100 := by
          have := Real.exp_one_lt_d9; linarith
        have h10e : (10 * Real.exp 1) ^ ((1 : ℝ) / 10) ≤ 3 / 2 := by
          have hpos : (0 : ℝ) ≤ 10 * Real.exp 1 := by positivity
          have hpow : 10 * Real.exp 1 ≤ (3 / 2 : ℝ) ^ (10 : ℕ) := by
            have : (3 / 2 : ℝ) ^ (10 : ℕ) = 59049 / 1024 := by norm_num
            linarith
          calc (10 * Real.exp 1) ^ ((1 : ℝ) / 10)
              ≤ ((3 / 2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) :=
                Real.rpow_le_rpow hpos hpow (by norm_num)
            _ = (3 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                norm_num
        have he_nonneg : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
        have h10e_nonneg : 0 ≤ (10 * Real.exp 1) ^ ((1 : ℝ) / 10) := by positivity
        nlinarith only [he, h10e, he_nonneg, h10e_nonneg]
      have hrw : (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
          (10 * Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 10) *
          ((11 / 10 : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (2 * s) =
          (Real.exp 1 * (10 * Real.exp 1) ^ ((1 : ℝ) / 10) * (11 / 10 : ℝ) ^ 2 *
            ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ s := by
        have hsn_pos : 0 < (s : ℝ) / (n : ℝ) := div_pos hs_pos hn_pos
        have hns_pos : 0 < (n : ℝ) / (s : ℝ) := div_pos hn_pos hs_pos
        rw [← Real.rpow_natCast _ s, ← Real.rpow_natCast _ (2 * s), ← Real.rpow_natCast _ s]
        rw [show (10 * Real.exp 1 * (n : ℝ) / (s : ℝ)) = (10 * Real.exp 1) * ((n : ℝ) / (s : ℝ)) by ring]
        rw [show (Real.exp 1 * (n : ℝ) / (s : ℝ)) = Real.exp 1 * ((n : ℝ) / (s : ℝ)) by ring]
        rw [Real.mul_rpow (by positivity) (le_of_lt hns_pos)]
        rw [Real.mul_rpow (by positivity) (le_of_lt hns_pos)]
        rw [Real.mul_rpow (by positivity) (le_of_lt hsn_pos)]
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [Real.mul_rpow (by positivity) (by positivity)]
        rw [← Real.rpow_mul (by positivity) ((1 : ℝ) / 10) (s : ℝ)]
        rw [← Real.rpow_mul (le_of_lt hsn_pos) ((9 : ℝ) / 10) (s : ℝ)]
        rw [show ((1 : ℝ) / 10) * (s : ℝ) = (s : ℝ) / 10 by ring]
        rw [show ((n : ℝ) / (s : ℝ)) = ((s : ℝ) / (n : ℝ))⁻¹ by rw [inv_div]]
        rw [Real.inv_rpow (le_of_lt hsn_pos), Real.inv_rpow (le_of_lt hsn_pos)]
        rw [← Real.rpow_neg (le_of_lt hsn_pos), ← Real.rpow_neg (le_of_lt hsn_pos)]
        have h11 : ((11 / 10 : ℝ) ^ (2 : ℕ)) ^ (s : ℝ) = (11 / 10 : ℝ) ^ ((2 * s : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast (11 / 10 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
          push_cast; ring_nf
        rw [h11]
        have hcombine_sn : ((s : ℝ) / (n : ℝ)) ^ (-(s : ℝ)) *
            ((s : ℝ) / (n : ℝ)) ^ (-((s : ℝ) / 10)) *
            ((s : ℝ) / (n : ℝ)) ^ ((2 * s : ℕ) : ℝ) =
            ((s : ℝ) / (n : ℝ)) ^ (((9 : ℝ) / 10) * (s : ℝ)) := by
          rw [← Real.rpow_add hsn_pos, ← Real.rpow_add hsn_pos]
          congr 1; push_cast; ring
        have h10e_s : (10 * Real.exp 1) ^ ((s : ℝ) / 10) =
            (10 : ℝ) ^ ((s : ℝ) / 10) * (Real.exp 1) ^ ((s : ℝ) / 10) :=
          Real.mul_rpow (by norm_num) (by positivity)
        rw [h10e_s]
        calc (Real.exp 1) ^ (s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ (-(s : ℝ)) *
              ((10 : ℝ) ^ ((s : ℝ) / 10) * (Real.exp 1) ^ ((s : ℝ) / 10) *
                ((s : ℝ) / (n : ℝ)) ^ (-((s : ℝ) / 10))) *
              ((11 / 10 : ℝ) ^ ((2 * s : ℕ) : ℝ) * ((s : ℝ) / (n : ℝ)) ^ ((2 * s : ℕ) : ℝ))
            = (Real.exp 1) ^ (s : ℝ) * ((10 : ℝ) ^ ((s : ℝ) / 10) * (Real.exp 1) ^ ((s : ℝ) / 10)) *
              (11 / 10 : ℝ) ^ ((2 * s : ℕ) : ℝ) *
              (((s : ℝ) / (n : ℝ)) ^ (-(s : ℝ)) * ((s : ℝ) / (n : ℝ)) ^ (-((s : ℝ) / 10)) *
                ((s : ℝ) / (n : ℝ)) ^ ((2 * s : ℕ) : ℝ)) := by ring
          _ = (Real.exp 1) ^ (s : ℝ) * ((10 : ℝ) ^ ((s : ℝ) / 10) * (Real.exp 1) ^ ((s : ℝ) / 10)) *
              (11 / 10 : ℝ) ^ ((2 * s : ℕ) : ℝ) *
              ((s : ℝ) / (n : ℝ)) ^ (((9 : ℝ) / 10) * (s : ℝ)) := by rw [hcombine_sn]
      calc (n.choose s : ℝ) * ((n - s).choose (b - 1) : ℝ) *
            (((s + b - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s)
          ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
            (10 * Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ ((s : ℝ) / 10) *
            ((11 / 10 : ℝ) * ((s : ℝ) / (n : ℝ))) ^ (2 * s) := hprod1
        _ = (Real.exp 1 * (10 * Real.exp 1) ^ ((1 : ℝ) / 10) * (11 / 10 : ℝ) ^ 2 *
              ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ s := hrw
        _ ≤ (5 * ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ s := by gcongr
    -- Split at s ≤ n^(1/4) vs s > n^(1/4)
    have hfinal : (5 * ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ s ≤ (n : ℝ) ^ (-(11 : ℤ)) := by
      have hbase_le_half : 5 * ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10) ≤ 1 / 2 := by
        have hsn : (s : ℝ) / (n : ℝ) ≤ 1 / 20 := (div_le_iff₀ hn_pos).mpr (by linarith)
        have hpow : ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10) ≤ (1 / 20 : ℝ) ^ ((9 : ℝ) / 10) :=
          Real.rpow_le_rpow (by positivity) hsn (by norm_num)
        have h20 : (1 / 20 : ℝ) ^ ((9 : ℝ) / 10) ≤ 1 / 10 := by
          have h10 : ((1 / 20 : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℕ) ≤ (1 / 10 : ℝ) ^ (10 : ℕ) := by
            rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h10
        linarith
      by_cases hsmall : (s : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4)
      · have hsn : (s : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(3 : ℝ) / 4) := by
          rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one (ne_of_gt hn_pos)]
          simpa [show (-(3 : ℝ) / 4) + 1 = (1 : ℝ) / 4 by norm_num] using hsmall
        have hpow9 : ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10) ≤ (n : ℝ) ^ (-(27 : ℝ) / 40) := by
          calc ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)
              ≤ ((n : ℝ) ^ (-(3 : ℝ) / 4)) ^ ((9 : ℝ) / 10) :=
                Real.rpow_le_rpow (by positivity) hsn (by norm_num)
            _ = (n : ℝ) ^ (-(27 : ℝ) / 40) := by
                rw [← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
        have h20pow : (5 * ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ s ≤
            (5 * ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ 20 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) hs20
        have h5_20 : (5 : ℝ) ^ 20 ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := by
          have h1 : (5 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 50 := by norm_num
          have h2 : (2 : ℝ) ^ 50 ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 50) (by norm_num)
          have h3 : (n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
              have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
            simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
          linarith
        calc (5 * ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ s
            ≤ (5 * ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ 20 := h20pow
          _ ≤ (5 * (n : ℝ) ^ (-(27 : ℝ) / 40)) ^ 20 := by gcongr
          _ = (5 : ℝ) ^ 20 * (n : ℝ) ^ (-(27 : ℝ) / 2) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(27 : ℝ) / 40)) 20,
                ← Real.rpow_mul (le_of_lt hn_pos)]
              norm_num
          _ ≤ (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ (-(27 : ℝ) / 2) := by gcongr
          _ = (n : ℝ) ^ (-(11 : ℤ)) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_intCast]
              norm_num
      · push Not at hsmall
        have hhalf : (5 * ((s : ℝ) / (n : ℝ)) ^ ((9 : ℝ) / 10)) ^ s ≤ (1 / 2 : ℝ) ^ s :=
          pow_le_pow_left₀ (by positivity) hbase_le_half s
        have hexp_s : (1 / 2 : ℝ) ^ s = Real.exp (-(s : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
          congr 1
          rw [one_div, Real.log_inv]; ring
        have hexp_n : (n : ℝ) ^ (-(11 : ℤ)) = Real.exp (-11 * Real.log (n : ℝ)) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn_pos]
          congr 1; push_cast; ring
        rw [hexp_s] at hhalf
        rw [hexp_n]
        refine le_trans hhalf (Real.exp_le_exp.mpr ?_)
        -- Need 11 * log n ≤ s * log 2. Since s > n^(1/4), log n ≤ 8 n^(1/8), n^(1/8) ≥ 2^62.
        have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) / ((1 : ℝ) / 8) :=
          log_le_rpow_div_pos hn_pos (by norm_num)
        have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        have hn18 : (2 : ℝ) ^ 62 ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
          have h496 : (2 : ℝ) ^ 496 ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 496) (by norm_num)
          calc (2 : ℝ) ^ 62 = ((2 : ℝ) ^ 496) ^ ((1 : ℝ) / 8) := by
                rw [← Real.rpow_natCast (2 : ℝ) 496, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast (2 : ℝ) 62]
                norm_num
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) h496 (by norm_num)
        have hn14 : (n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h2_62 : (200 : ℝ) ≤ (2 : ℝ) ^ 62 := by norm_num
        have hs_ge : (200 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (s : ℝ) := by
          have : (200 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← hn14]
            have : (200 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := le_trans h2_62 hn18
            gcongr
          linarith only [this, hsmall]
        have hn18_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 8)
        nlinarith only [hlogn, hlog2, hs_ge, hn18_pos]
    exact le_trans hstep1 (le_trans hcomb hfinal)
  calc (dfaProb n).prob (fun A => ¬ largeExpandEvent n A)
      ≤ (dfaProb n).prob (fun A => ∃ s ∈ Finset.Icc 20 (n / 20),
          ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            outBoundary A U < (s + 9) / 10) := FinProb.prob_mono _ hsub
    _ ≤ ∑ s ∈ Finset.Icc 20 (n / 20),
          (dfaProb n).prob (fun A => ∃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            outBoundary A U < (s + 9) / 10) := FinProb.prob_exists_finset_le _ _ _
    _ ≤ ∑ _s ∈ Finset.Icc 20 (n / 20), (n : ℝ) ^ (-(11 : ℤ)) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 20 (n / 20)).card : ℝ) * (n : ℝ) ^ (-(11 : ℤ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-(11 : ℤ)) := by
        gcongr
        have hc : (Finset.Icc 20 (n / 20)).card ≤ n := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast hc
    _ = (n : ℝ) ^ (-(10 : ℤ)) := by
        rw [show (n : ℝ) * (n : ℝ) ^ (-(11 : ℤ)) = (n : ℝ) ^ (1 : ℤ) * (n : ℝ) ^ (-(11 : ℤ)) by
          rw [zpow_one], ← zpow_add₀ (ne_of_gt hn_pos)]
        norm_num

/-- Pair-synchronization event `E_pair`: every pair `(x, y)` merges within `⌊18 log₂ n⌋` steps. -/
noncomputable def pairSyncEvent (n : ℕ) (A : BinaryDFA n) : Prop :=
  ∀ x y : Fin n, ∃ w : List Bool,
    (w.length : ℝ) ≤ 18 * log2Real n ∧ applyWord A w x = applyWord A w y

/-- Reachability event `E_reach` on `S ∩ C_{≤ 3}`: there is a nonempty closed set `T` of size `≤ 3`
such that every state reaches `T` within `⌊18 log₂ n⌋` steps. -/
noncomputable def smallClosedReachEvent (n : ℕ) (A : BinaryDFA n) : Prop :=
  ∃ T : Finset (Fin n), T.Nonempty ∧ T.card ≤ 3 ∧ IsClosedSet A T ∧
    ∀ x : Fin n, ∃ w : List Bool, (w.length : ℝ) ≤ 18 * log2Real n ∧ applyWord A w x ∈ T

/-! ## Small Closed-Set Bound `P(C_{≤ 3}) ≤ 2 / n` -/

/-- Small closed-set probability bound: `P(C_{≤ 3}) ≤ 2 / n` for `n ≥ 15`. -/
theorem prob_hasSmallClosedSet_three (n : ℕ) [NeZero n] (hn : 15 ≤ n) :
    (dfaProb n).prob (hasSmallClosedSet 3) ≤ 2 / (n : ℝ) := by
  have hsub : ∀ A : BinaryDFA n, hasSmallClosedSet 3 A →
      hasClosedSetOfCard 1 A ∨ (hasClosedSetOfCard 2 A ∨ hasClosedSetOfCard 3 A) := by
    rintro A ⟨k, hk1, hk3, h⟩
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hprob : (dfaProb n).prob (hasSmallClosedSet 3) ≤
      (dfaProb n).prob (hasClosedSetOfCard 1) +
      (dfaProb n).prob (hasClosedSetOfCard 2) +
      (dfaProb n).prob (hasClosedSetOfCard 3) := by
    calc (dfaProb n).prob (hasSmallClosedSet 3)
        ≤ (dfaProb n).prob (fun A =>
            hasClosedSetOfCard 1 A ∨ (hasClosedSetOfCard 2 A ∨ hasClosedSetOfCard 3 A)) :=
          FinProb.prob_mono _ hsub
      _ ≤ (dfaProb n).prob (hasClosedSetOfCard 1) +
            (dfaProb n).prob (fun A => hasClosedSetOfCard 2 A ∨ hasClosedSetOfCard 3 A) :=
          FinProb.prob_or_le _ _ _
      _ ≤ (dfaProb n).prob (hasClosedSetOfCard 1) +
            ((dfaProb n).prob (hasClosedSetOfCard 2) + (dfaProb n).prob (hasClosedSetOfCard 3)) := by
          gcongr
          exact FinProb.prob_or_le _ _ _
      _ = _ := by ring
  have h1 := prob_hasClosedSetOfCard_le (n := n) 1
  have h2 := prob_hasClosedSetOfCard_le (n := n) 2
  have h3 := prob_hasClosedSetOfCard_le (n := n) 3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn15 : (15 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc1 : (n.choose 1 : ℝ) = (n : ℝ) := by simp
  have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hge1 : 1 ≤ n := by omega
    have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_one]
    ring
  have hc3 : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    have hmul : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 3
      have h3 : Nat.factorial 3 = 6 := by decide
      have hdf : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
        simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
        ring
      rw [h3] at hdesc
      linarith
    have hmulR : (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have h1' : 1 ≤ n := by omega
      have h2' : 2 ≤ n := by omega
      have := congrArg (fun m : ℕ => (m : ℝ)) hmul
      push_cast [h1', h2'] at this
      exact this
    linarith
  have hcomb : (n.choose 1 : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ 2 +
      (n.choose 2 : ℝ) * ((2 : ℝ) / (n : ℝ)) ^ 4 +
      (n.choose 3 : ℝ) * ((3 : ℝ) / (n : ℝ)) ^ 6 ≤ 2 / (n : ℝ) := by
    rw [hc1, hc2, hc3]
    have hnum : 16 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) + 243 * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤
        2 * (n : ℝ) ^ 4 := by
      have hd : 0 ≤ (n : ℝ) - 15 := by linarith
      nlinarith [sq_nonneg ((n : ℝ) - 15), sq_nonneg (n : ℝ)]
    have hn5 : (0 : ℝ) < 2 * (n : ℝ) ^ 5 := by positivity
    rw [← sub_nonneg]
    have hident : 2 / (n : ℝ) - ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ 2 +
        (n : ℝ) * ((n : ℝ) - 1) / 2 * ((2 : ℝ) / (n : ℝ)) ^ 4 +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * ((3 : ℝ) / (n : ℝ)) ^ 6) =
        (2 * (n : ℝ) ^ 4 - (16 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) +
          243 * ((n : ℝ) - 1) * ((n : ℝ) - 2))) / (2 * (n : ℝ) ^ 5) := by
      field_simp
      ring
    rw [hident]
    exact div_nonneg (by linarith) (le_of_lt hn5)
  linarith

/-! ## Theorem 7.1: Trap Bound, Forward BFS, 3-Coloring, Edge-Deleted Expansion & Pair-Sync -/

/-- Trap vertex set `V_trap(K) = ⋃_{U ∈ U_trap(K)} U`. -/
private noncomputable def trapVertices {n : ℕ} (A : BinaryDFA n) (K : ℕ) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun v => ∃ U : Finset (Fin n), v ∈ U ∧ isSmallTrap A K U)

/-- Every small trap is contained in an inclusion-maximal trap in `U_trap(K)`. -/
private lemma exists_maximalTrap_superset {n K : ℕ} (A : BinaryDFA n) {U : Finset (Fin n)}
    (hU : isSmallTrap A K U) :
    ∃ M : Finset (Fin n), U ⊆ M ∧ isMaximalTrap A K M := by
  classical
  let F : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun W => U ⊆ W ∧ isSmallTrap A K W)
  have hFne : F.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hU⟩⟩
  obtain ⟨M, hMF, hMmax⟩ := Finset.exists_max_image F Finset.card hFne
  rcases (Finset.mem_filter.mp hMF).2 with ⟨hUM, hMtrap⟩
  refine ⟨M, hUM, hMtrap, fun W hWtrap hMW => ?_⟩
  have hWF : W ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUM.trans hMW, hWtrap⟩
  have hcard_le : W.card ≤ M.card := hMmax W hWF
  exact (Finset.eq_of_subset_of_card_le hMW hcard_le).symm


/-- Forward BFS ball `W_t(S)` from a starting set `S`. -/
private def fwdBall {n : ℕ} (A : BinaryDFA n) (S : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => S
  | t + 1 => fwdBall A S t ∪ outNeighborhood A (fwdBall A S t)

private lemma fwdBall_subset_succ {n : ℕ} (A : BinaryDFA n) (S : Finset (Fin n)) (t : ℕ) :
    fwdBall A S t ⊆ fwdBall A S (t + 1) :=
  Finset.subset_union_left

private lemma fwdBall_mono {n : ℕ} (A : BinaryDFA n) (S : Finset (Fin n)) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) : fwdBall A S t₁ ⊆ fwdBall A S t₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (fwdBall_subset_succ A S _)


/-- Forward BFS from `{w₀}` avoiding the single edge `(u, b)` (`b = true`). -/
private def delEdgeStep {n : ℕ} (A : BinaryDFA n) (u : Fin n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  S ∪ S.image (A false) ∪ (S.erase u).image (A true)

private def delEdgeBall {n : ℕ} (A : BinaryDFA n) (u w₀ : Fin n) : ℕ → Finset (Fin n)
  | 0 => {w₀}
  | t + 1 => delEdgeStep A u (delEdgeBall A u w₀ t)

/-- Lemma 7.1a(2) (single-edge-deleted growth): if `u ∉ V_trap(4)`, then deleting `(u, b)`
drops `outBoundary` by at most `1`, and `|S_{t+1}| ≥ |S_t| + d^+(S_t) - 1`. -/
private lemma card_delEdgeStep_ge {n : ℕ} (A : BinaryDFA n) (u : Fin n) (S : Finset (Fin n)) :
    S.card + outBoundary A S ≤ (delEdgeStep A u S).card + 1 := by
  have hsub : (S ∪ (outNeighborhood A S \ S)) ⊆ insert (A true u) (delEdgeStep A u S) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hyS | hyN
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hyS))
    · rw [Finset.mem_sdiff] at hyN
      simp only [outNeighborhood, Finset.mem_union, Finset.mem_image] at hyN
      rcases hyN.1 with ⟨v, hvS, rfl⟩ | ⟨v, hvS, rfl⟩
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)))
      · by_cases hvu : v = u
        · subst hvu; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvu, hvS⟩, rfl⟩))
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint disjoint_sdiff_self_right] at hc1
  have hc2 := Finset.card_insert_le (A true u) (delEdgeStep A u S)
  unfold outBoundary
  omega


/-! ### `G^{(-J)}`-Invariance, Conditioning & Proof of Theorem 7.1 -/

/-- A word `w` starting at `q` avoids all `b`-edges leaving `J`. -/
private def avoidsBEdges {n : ℕ} (A : BinaryDFA n) (J : Finset (Fin n)) : List Bool → Fin n → Prop
  | [], _ => True
  | c :: ws, q => (c = true → q ∉ J) ∧ avoidsBEdges A J ws (A c q)

/-- Two DFAs `A, A'` agree off `{true} × J`. -/
private def agreesOffJ {n : ℕ} (J : Finset (Fin n)) (A A' : BinaryDFA n) : Prop :=
  ∀ c : Bool, ∀ v : Fin n, (c = false ∨ v ∉ J) → A c v = A' c v

private lemma avoidsBEdges_and_applyWord_of_agreesOffJ {n : ℕ} {J : Finset (Fin n)}
    {A A' : BinaryDFA n} (h : agreesOffJ J A A') (w : List Bool) (q : Fin n) :
    (avoidsBEdges A J w q ↔ avoidsBEdges A' J w q) ∧
    (avoidsBEdges A J w q → applyWord A w q = applyWord A' w q) := by
  induction w generalizing q with
  | nil => simp [avoidsBEdges]
  | cons c ws ih =>
    have hstep : (c = true → q ∉ J) → A c q = A' c q := fun hc => by
      cases c
      · exact h false q (Or.inl rfl)
      · exact h true q (Or.inr (hc rfl))
    constructor
    · constructor
      · rintro ⟨hc, hws⟩
        refine ⟨hc, ?_⟩
        rw [← hstep hc]
        exact (ih (A c q)).1.mp hws
      · rintro ⟨hc, hws⟩
        refine ⟨hc, ?_⟩
        rw [hstep hc]
        exact (ih (A' c q)).1.mpr hws
    · rintro ⟨hc, hws⟩
      simp only [applyWord_cons, hstep hc]
      rw [← hstep hc]
      exact (ih (A c q)).2 hws

/-- If all vertices of `J` are Red (`χ u = false`), then `isBlueSafe` and `denseBlueSyncSet`
are invariant under `agreesOffJ J`. -/
private lemma denseBlueSyncSet_of_agreesOffJ {n : ℕ} {J : Finset (Fin n)} {χ : Fin n → Bool}
    (hJred : ∀ u ∈ J, χ u = false) {A A' : BinaryDFA n} (h : agreesOffJ J A A') (d₁ : ℕ) :
    denseBlueSyncSet A χ d₁ = denseBlueSyncSet A' χ d₁ := by
  have hblue : ∀ w : List Bool, ∀ q : Fin n,
      (isBlueSafe A χ w q ↔ isBlueSafe A' χ w q) ∧
      (isBlueSafe A χ w q → applyWord A w q = applyWord A' w q) := by
    intro w
    induction w with
    | nil => intro q; simp [isBlueSafe]
    | cons c ws ih =>
      intro q
      have hstep : (c = true → χ q = true) → A c q = A' c q := fun hc => by
        cases c
        · exact h false q (Or.inl rfl)
        · refine h true q (Or.inr fun hqJ => ?_)
          have h1 := hc rfl
          have h2 := hJred q hqJ
          rw [h1] at h2; exact Bool.noConfusion h2
      constructor
      · constructor
        · rintro ⟨hc, hws⟩
          exact ⟨hc, by rw [← hstep hc]; exact (ih (A c q)).1.mp hws⟩
        · rintro ⟨hc, hws⟩
          exact ⟨hc, by rw [hstep hc]; exact (ih (A' c q)).1.mpr hws⟩
      · rintro ⟨hc, hws⟩
        simp only [applyWord_cons, hstep hc]
        rw [← hstep hc]
        exact (ih (A c q)).2 hws
  ext p
  simp only [denseBlueSyncSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (heq | ⟨u, h1, h2, h3⟩)
    · exact Or.inl heq
    · refine Or.inr ⟨u, (hblue _ _).1.mp h1, (hblue _ _).1.mp h2, ?_⟩
      rw [← (hblue _ _).2 h1, ← (hblue _ _).2 h2, h3]
  · rintro (heq | ⟨u, h1, h2, h3⟩)
    · exact Or.inl heq
    · have h1' := (hblue _ _).1.mpr h1
      have h2' := (hblue _ _).1.mpr h2
      refine Or.inr ⟨u, h1', h2', ?_⟩
      rw [(hblue _ _).2 h1', (hblue _ _).2 h2', h3]


/-- Vertices visited along the `w`-walk from `q`. -/
private def walkSources {n : ℕ} (A : BinaryDFA n) : List Bool → Fin n → Finset (Fin n)
  | [], _ => ∅
  | c :: ws, q => insert q (walkSources A ws (A c q))

private lemma card_walkSources_le {n : ℕ} (A : BinaryDFA n) (w : List Bool) (q : Fin n) :
    (walkSources A w q).card ≤ w.length := by
  induction w generalizing q with
  | nil => simp [walkSources]
  | cons c ws ih =>
    simp only [walkSources, List.length_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

private lemma avoidsBEdges_of_disjoint_walkSources {n : ℕ} (A : BinaryDFA n) (J : Finset (Fin n))
    (w : List Bool) (q : Fin n) (h : Disjoint J (walkSources A w q)) :
    avoidsBEdges A J w q := by
  induction w generalizing q with
  | nil => trivial
  | cons c ws ih =>
    simp only [walkSources, Finset.disjoint_insert_right] at h
    exact ⟨fun _ => h.1, ih (A c q) h.2⟩

/-- Marginal probability lemma: `(dfaProb n).prob E = (dfaColorProb n θ h0 h1).prob (fun p => E p.1)`. -/
private lemma dfaProb_eq_dfaColorProb_fst {n : ℕ} [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (E : BinaryDFA n → Prop) :
    (dfaProb n).prob E = (dfaColorProb n θ h0 h1).prob (fun p => E p.1) := by
  classical
  rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
  unfold dfaColorProb
  have h := FinProb.expect_prod_eq_mul (dfaProb n)
    (FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1))
    (fun A => open Classical in if E A then (1 : ℝ) else 0) (fun _ => (1 : ℝ))
  rw [FinProb.expect_const, mul_one] at h
  rw [← h]
  congr 1; ext p; simp


/-- Bound on `V_trap(4)`: off `C_{≤ 4}` and `¬ midExpandEvent`, `|V_trap(4)| > 40 ln n` has
probability `≤ n^{-10}` for `n ≥ N₀`. -/
private lemma prob_trapVertices_gt (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    (dfaProb n).prob (fun A =>
      ¬ hasSmallClosedSet 4 A ∧ midExpandEvent n A ∧
      40 * Real.log (n : ℝ) < ((trapVertices A 4).card : ℝ)) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  have hlogn_ge : (345 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : (2 : ℝ) ^ 500 ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 500) le_rfl
    have h2 : Real.log ((2 : ℝ) ^ 500) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    push_cast at h2
    linarith
  set r₀ : ℕ := Nat.ceil (10 * Real.log (n : ℝ)) with hr₀_def
  have hr₀_ge : (10 : ℝ) * Real.log (n : ℝ) ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr₀_ge_3450 : (3450 : ℝ) ≤ (r₀ : ℝ) := by linarith
  have hr₀_pos : 0 < r₀ := by
    have : (0 : ℝ) < (r₀ : ℝ) := by linarith
    exact_mod_cast this
  let T4 : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Finset (Fin n))).filter (fun U => 1 ≤ U.card ∧ U.card ≤ 4)
  let ValidTuples : Finset (Fin r₀ → Finset (Fin n)) :=
    (Finset.univ : Finset (Fin r₀ → Finset (Fin n))).filter (fun f =>
      (∀ i, f i ∈ T4) ∧ ∀ i j, i ≠ j → Disjoint (f i) (f j))
  let GoodSeq (A : BinaryDFA n) : Finset (Fin r₀ → Finset (Fin n)) :=
    ValidTuples.filter (fun f => ∀ i, outBoundary A (f i) ≤ 1)
  -- Step 1: On the target event, `r₀! ≤ (GoodSeq A).card`.
  have hcount : ∀ A : BinaryDFA n,
      (¬ hasSmallClosedSet 4 A ∧ midExpandEvent n A ∧
        40 * Real.log (n : ℝ) < ((trapVertices A 4).card : ℝ)) →
      (r₀.factorial : ℝ) ≤ ((GoodSeq A).card : ℝ) := by
    rintro A ⟨hclosed, hmid, hgt⟩
    let Mset : Finset (Finset (Fin n)) :=
      (Finset.univ : Finset (Finset (Fin n))).filter (fun M => isMaximalTrap A 4 M)
    have hsub_biUnion : trapVertices A 4 ⊆ Mset.biUnion id := by
      intro v hv
      simp only [trapVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨U, hvU, hUtrap⟩
      obtain ⟨M, hUM, hMmax⟩ := exists_maximalTrap_superset A hUtrap
      exact Finset.mem_biUnion.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMmax⟩, hUM hvU⟩
    have hcard_le : (trapVertices A 4).card ≤ 4 * Mset.card := by
      calc (trapVertices A 4).card
          ≤ (Mset.biUnion id).card := Finset.card_le_card hsub_biUnion
        _ ≤ ∑ M ∈ Mset, M.card := Finset.card_biUnion_le
        _ ≤ ∑ _M ∈ Mset, 4 := Finset.sum_le_sum fun M hM => (Finset.mem_filter.mp hM).2.1.2.1
        _ = 4 * Mset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hMcard_ge : r₀ ≤ Mset.card := by
      have h1 : (10 : ℝ) * Real.log (n : ℝ) < (Mset.card : ℝ) := by
        have h2 : ((trapVertices A 4).card : ℝ) ≤ 4 * (Mset.card : ℝ) := by exact_mod_cast hcard_le
        linarith
      exact Nat.ceil_le.mpr (le_of_lt h1)
    obtain ⟨F, hFM, hFcard⟩ := Finset.exists_subset_card_eq hMcard_ge
    have hFeq : Fintype.card F = r₀ := by rw [Fintype.card_coe, hFcard]
    let e : Fin r₀ ≃ F := (Fintype.equivFinOfCardEq hFeq).symm
    let embed : Equiv.Perm (Fin r₀) → (Fin r₀ → Finset (Fin n)) := fun σ i => (e (σ i)).1
    have hinj : Function.Injective embed := fun σ₁ σ₂ h =>
      Equiv.ext fun i => e.injective (Subtype.ext (congrFun h i))
    have hmem : ∀ σ : Equiv.Perm (Fin r₀), embed σ ∈ GoodSeq A := by
      intro σ
      have hM : ∀ i, isMaximalTrap A 4 (embed σ i) := fun i =>
        (Finset.mem_filter.mp (hFM (e (σ i)).2)).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hM i).1.1, (hM i).1.2.1⟩
      · intro i j hij
        have hne : embed σ i ≠ embed σ j := fun heq =>
          hij (σ.injective (e.injective (Subtype.ext heq)))
        exact maximalTraps_pairwise_disjoint A (by norm_num) (by norm_num : 2 * 4 < 20)
          (by norm_num) hclosed (fun U h5 h20 => hmid U h5 (by omega)) (hM i) (hM j) hne
      · intro i
        exact (hM i).1.2.2
    have hcard_perm : (Finset.univ.image embed).card ≤ (GoodSeq A).card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr fun σ _ => hmem σ)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin] at hcard_perm
    exact_mod_cast hcard_perm
  -- Step 2: For any fixed `f ∈ ValidTuples`, bound `P(∀ i, outBoundary A (f i) ≤ 1)`.
  let g : Finset (Fin n) → ℝ := fun U =>
    ((n - U.card : ℕ) : ℝ) * (((U.card + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * U.card)
  have htuple_prob : ∀ f ∈ ValidTuples,
      (dfaProb n).prob (fun A => ∀ i : Fin r₀, outBoundary A (f i) ≤ 1) ≤
        ∏ i : Fin r₀, g (f i) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hfT4, hfdisj⟩
    have hcard_lt : ∀ i : Fin r₀, (f i).card < n := by
      intro i
      have h4 : (f i).card ≤ 4 := (Finset.mem_filter.mp (hfT4 i)).2.2
      have hn8 : (8 : ℝ) ≤ (n : ℝ) := by
        have h1 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        linarith only [h1, two_pow_le_of_N0 hn (k := 3) (by norm_num)]
      have hn8N : 8 ≤ n := by exact_mod_cast hn8
      omega
    let Zspace : Finset (Fin r₀ → Fin n) :=
      Fintype.piFinset (fun i : Fin r₀ => Finset.univ \ f i)
    have hsub : ∀ A : BinaryDFA n, (∀ i : Fin r₀, outBoundary A (f i) ≤ 1) →
        ∃ z ∈ Zspace, ∀ i : Fin r₀, ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ f i,
          A p.1 p.2 ∈ insert (z i) (f i) := by
      intro A hbd
      have hex : ∀ i : Fin r₀, ∃ zi ∈ Finset.univ \ f i,
          ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ f i, A p.1 p.2 ∈ insert zi (f i) := by
        intro i
        have hle : (outNeighborhood A (f i) \ f i).card ≤ 1 := hbd i
        by_cases hemp : (outNeighborhood A (f i) \ f i).Nonempty
        · obtain ⟨zi, hzi⟩ := hemp
          have hcard1 : (outNeighborhood A (f i) \ f i).card = 1 :=
            le_antisymm hle (Finset.one_le_card.mpr ⟨zi, hzi⟩)
          have heq : outNeighborhood A (f i) \ f i = {zi} :=
            (Finset.card_eq_one.mp hcard1).elim fun w hw => by
              rw [hw] at hzi ⊢
              simp [Finset.mem_singleton.mp hzi]
          refine ⟨zi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hzi).2⟩, ?_⟩
          intro p hp
          rcases Finset.mem_product.mp hp with ⟨_, hpf⟩
          by_cases hm : A p.1 p.2 ∈ f i
          · exact Finset.mem_insert_of_mem hm
          · have hmemN : A p.1 p.2 ∈ outNeighborhood A (f i) \ f i := by
              refine Finset.mem_sdiff.mpr ⟨?_, hm⟩
              cases hc : p.1
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, hpf, rfl⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2, hpf, rfl⟩)
            rw [heq, Finset.mem_singleton] at hmemN
            exact hmemN ▸ Finset.mem_insert_self _ _
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hne_comp : (Finset.univ \ f i).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
            have := hcard_lt i; omega
          obtain ⟨zi, hzi⟩ := hne_comp
          refine ⟨zi, hzi, fun p hp => Finset.mem_insert_of_mem ?_⟩
          rcases Finset.mem_product.mp hp with ⟨_, hpf⟩
          by_contra hm
          have hmemN : A p.1 p.2 ∈ outNeighborhood A (f i) \ f i := by
            refine Finset.mem_sdiff.mpr ⟨?_, hm⟩
            cases hc : p.1
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, hpf, rfl⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2, hpf, rfl⟩)
          rw [hemp] at hmemN
          exact Finset.notMem_empty _ hmemN
      choose z hz using hex
      exact ⟨z, Fintype.mem_piFinset.mpr fun i => (hz i).1, fun i => (hz i).2⟩
    have hfixed_z : ∀ z ∈ Zspace,
        (dfaProb n).prob (fun A => ∀ i : Fin r₀, ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ f i,
          A p.1 p.2 ∈ insert (z i) (f i)) =
        ∏ i : Fin r₀, (((f i).card + 1 : ℕ) : ℝ) ^ (2 * (f i).card) /
          (n : ℝ) ^ (2 * (f i).card) := by
      intro z hz
      have hz_not : ∀ i, z i ∉ f i := fun i => (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hz i)).2
      let S : Finset (Bool × Fin n) :=
        Finset.univ.biUnion (fun i : Fin r₀ => (Finset.univ : Finset Bool) ×ˢ f i)
      let target : Bool × Fin n → Finset (Fin n) := fun p =>
        if h : ∃ i : Fin r₀, p.2 ∈ f i then insert (z (Classical.choose h)) (f (Classical.choose h))
        else Finset.univ
      have htarget_eq : ∀ (i : Fin r₀) (p : Bool × Fin n), p ∈ (Finset.univ : Finset Bool) ×ˢ f i →
          target p = insert (z i) (f i) := by
        intro i p hp
        have hp2 : p.2 ∈ f i := (Finset.mem_product.mp hp).2
        have hex : ∃ j : Fin r₀, p.2 ∈ f j := ⟨i, hp2⟩
        have hch : Classical.choose hex = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hfdisj _ _ hne) (Classical.choose_spec hex) hp2
        simp only [target, dif_pos hex, hch]
      have hev : (fun A : BinaryDFA n => ∀ i : Fin r₀, ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ f i,
            A p.1 p.2 ∈ insert (z i) (f i)) =
          (fun A : BinaryDFA n => ∀ p ∈ S, A p.1 p.2 ∈ target p) := by
        ext A
        constructor
        · intro h p hp
          rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
          rw [htarget_eq i p hpi]
          exact h i p hpi
        · intro h i p hpi
          rw [← htarget_eq i p hpi]
          exact h p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hpi⟩)
      rw [hev, dfaProb_forall_mem]
      have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r₀)))
          (fun i => (Finset.univ : Finset Bool) ×ˢ f i) := by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpi hpj
        exact Finset.disjoint_left.mp (hfdisj i j hij)
          (Finset.mem_product.mp hpi).2 (Finset.mem_product.mp hpj).2
      rw [Finset.prod_biUnion hpw]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hinner : ∏ p ∈ (Finset.univ : Finset Bool) ×ˢ f i, ((target p).card : ℝ) / (n : ℝ) =
          ∏ _p ∈ (Finset.univ : Finset Bool) ×ˢ f i, (((f i).card + 1 : ℕ) : ℝ) / (n : ℝ) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [htarget_eq i p hp, Finset.card_insert_of_notMem (hz_not i)]
      rw [hinner, Finset.prod_const, Finset.card_product, Finset.card_univ, Fintype.card_bool,
        div_pow]
    calc (dfaProb n).prob (fun A => ∀ i : Fin r₀, outBoundary A (f i) ≤ 1)
        ≤ (dfaProb n).prob (fun A => ∃ z ∈ Zspace, ∀ i : Fin r₀,
            ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ f i, A p.1 p.2 ∈ insert (z i) (f i)) :=
          FinProb.prob_mono _ hsub
      _ ≤ ∑ z ∈ Zspace, (dfaProb n).prob (fun A => ∀ i : Fin r₀,
            ∀ p ∈ (Finset.univ : Finset Bool) ×ˢ f i, A p.1 p.2 ∈ insert (z i) (f i)) :=
          FinProb.prob_exists_finset_le _ _ _
      _ = (Zspace.card : ℝ) * ∏ i : Fin r₀,
            (((f i).card + 1 : ℕ) : ℝ) ^ (2 * (f i).card) / (n : ℝ) ^ (2 * (f i).card) := by
          rw [Finset.sum_congr rfl hfixed_z, Finset.sum_const, nsmul_eq_mul]
      _ = ∏ i : Fin r₀, g (f i) := by
          have hZc : (Zspace.card : ℝ) = ∏ i : Fin r₀, ((n - (f i).card : ℕ) : ℝ) := by
            rw [Fintype.card_piFinset, Nat.cast_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin]
          rw [hZc, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [g, div_pow]
  -- Step 3: Bound `∑ U ∈ T4, g U ≤ 5`.
  have hsum_T4 : ∑ U ∈ T4, g U ≤ 5 := by
    have hT4_eq : T4 = (Finset.Icc 1 4).biUnion
        (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
      ext U
      simp only [T4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun ⟨h1, h4⟩ => ⟨U.card, ⟨h1, h4⟩, rfl⟩, fun ⟨s, hs, hUc⟩ => hUc ▸ hs⟩
    have hpw : Set.PairwiseDisjoint (↑(Finset.Icc 1 4))
        (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro U h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    rw [hT4_eq, Finset.sum_biUnion hpw]
    have hsplit : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hsplit, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hterm_s : ∀ s : ℕ, ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, g U ≤
        (n.choose s : ℝ) * (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) := by
      intro s
      calc ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, g U
          ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              (n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s) := by
            refine Finset.sum_le_sum fun U hU => ?_
            have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
            simp only [g, hUc]
            gcongr
            exact_mod_cast Nat.sub_le n s
        _ = (n.choose s : ℝ) * ((n : ℝ) * (((s + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * s)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = _ := by ring
    have hn100 : (2 : ℝ) ^ 100 ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 100) (by norm_num)
    have ht1 : (n.choose 1 : ℝ) * (n : ℝ) * (((1 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * 1) ≤ 4 := by
      rw [Nat.choose_one_right]; push_cast; rw [div_pow]; field_simp; norm_num
    have ht2 : (n.choose 2 : ℝ) * (n : ℝ) * (((2 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * 2) ≤ 1 / 3 := by
      calc (n.choose 2 : ℝ) * (n : ℝ) * (((2 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * 2)
          ≤ ((n : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) * (n : ℝ) * ((3 : ℝ) / (n : ℝ)) ^ 4 := by
            gcongr; exact choose_le_pow_div_factorial n 2; norm_num
        _ = (81 / 2 : ℝ) / (n : ℝ) := by
            have : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
            rw [this]; field_simp; ring
        _ ≤ 1 / 3 := by
            rw [div_le_iff₀ hn_pos]; linarith [show (200 : ℝ) ≤ (2 : ℝ) ^ 100 by norm_num]
    have ht3 : (n.choose 3 : ℝ) * (n : ℝ) * (((3 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * 3) ≤ 1 / 3 := by
      calc (n.choose 3 : ℝ) * (n : ℝ) * (((3 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * 3)
          ≤ ((n : ℝ) ^ 3 / ((3 : ℕ).factorial : ℝ)) * (n : ℝ) * ((4 : ℝ) / (n : ℝ)) ^ 6 := by
            gcongr; exact choose_le_pow_div_factorial n 3; norm_num
        _ = (4096 / 6 : ℝ) / (n : ℝ) ^ 2 := by
            have : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
            rw [this]; field_simp; ring
        _ ≤ 1 / 3 := by
            rw [div_le_iff₀ (pow_pos hn_pos 2)]
            have h1 : (4096 : ℝ) ≤ (n : ℝ) := by
              linarith [show (4096 : ℝ) ≤ (2 : ℝ) ^ 100 by norm_num]
            nlinarith only [h1, hn_pos]
    have ht4 : (n.choose 4 : ℝ) * (n : ℝ) * (((4 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * 4) ≤ 1 / 3 := by
      calc (n.choose 4 : ℝ) * (n : ℝ) * (((4 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * 4)
          ≤ ((n : ℝ) ^ 4 / ((4 : ℕ).factorial : ℝ)) * (n : ℝ) * ((5 : ℝ) / (n : ℝ)) ^ 8 := by
            gcongr; exact choose_le_pow_div_factorial n 4; norm_num
        _ = (390625 / 24 : ℝ) / (n : ℝ) ^ 3 := by
            have : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
            rw [this]; field_simp; ring
        _ ≤ 1 / 3 := by
            rw [div_le_iff₀ (pow_pos hn_pos 3)]
            have h1 : (390625 : ℝ) ≤ (n : ℝ) := by
              linarith [show (390625 : ℝ) ≤ (2 : ℝ) ^ 100 by norm_num]
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
            have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
              have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
              nlinarith only [hsq, hn1]
            linarith only [h1, hn2]
    linarith [hterm_s 1, hterm_s 2, hterm_s 3, hterm_s 4, ht1, ht2, ht3, ht4]
  -- Step 4: Markov + sum over `ValidTuples` ≤ `5^{r₀} / r₀! ≤ n^{-10}`.
  have hfac_pos : (0 : ℝ) < (r₀.factorial : ℝ) := by positivity
  have hmarkov : (r₀.factorial : ℝ) * (dfaProb n).prob (fun A =>
      ¬ hasSmallClosedSet 4 A ∧ midExpandEvent n A ∧
      40 * Real.log (n : ℝ) < ((trapVertices A 4).card : ℝ)) ≤
      (dfaProb n).expect (fun A => ((GoodSeq A).card : ℝ)) := by
    rw [FinProb.prob_eq_expect_indicator, ← FinProb.expect_const_mul]
    refine FinProb.expect_mono _ fun A => ?_
    split_ifs with hA
    · rw [mul_one]; exact hcount A hA
    · rw [mul_zero]; exact Nat.cast_nonneg _
  have hexp_eq : (dfaProb n).expect (fun A => ((GoodSeq A).card : ℝ)) =
      ∑ f ∈ ValidTuples, (dfaProb n).prob (fun A => ∀ i : Fin r₀, outBoundary A (f i) ≤ 1) := by
    have hpt : (fun A : BinaryDFA n => ((GoodSeq A).card : ℝ)) =
        (fun A => ∑ f ∈ ValidTuples, if ∀ i : Fin r₀, outBoundary A (f i) ≤ 1 then (1 : ℝ) else 0) := by
      funext A
      simp [GoodSeq]
    rw [hpt, FinProb.expect_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [FinProb.prob_eq_expect_indicator]
    congr 1; ext A; split_ifs <;> rfl
  have hsum_valid : ∑ f ∈ ValidTuples, ∏ i : Fin r₀, g (f i) ≤ (5 : ℝ) ^ r₀ := by
    let g' : Finset (Fin n) → ℝ := fun U => if U ∈ T4 then g U else 0
    have hsubV : ValidTuples ⊆ Fintype.piFinset (fun _ : Fin r₀ => T4) := by
      intro f hf
      exact Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hf).2.1
    have hnonneg : ∀ f : Fin r₀ → Finset (Fin n), 0 ≤ ∏ i : Fin r₀, g' (f i) := fun f =>
      Finset.prod_nonneg fun i _ => by simp only [g', g]; split_ifs <;> positivity
    have hpi_eq : ∑ f ∈ Fintype.piFinset (fun _ : Fin r₀ => T4), ∏ i : Fin r₀, g (f i) =
        ∑ f : Fin r₀ → Finset (Fin n), ∏ i : Fin r₀, g' (f i) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun f hf => Finset.prod_congr rfl fun i _ => ?_
        simp only [g', Fintype.mem_piFinset.mp hf i, ↓reduceIte]
      · intro f _ hf
        rw [Fintype.mem_piFinset] at hf
        push Not at hf
        rcases hf with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g', hi₀])
    calc ∑ f ∈ ValidTuples, ∏ i : Fin r₀, g (f i)
        ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin r₀ => T4), ∏ i : Fin r₀, g (f i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubV (fun f _ _ =>
            Finset.prod_nonneg fun i _ => by simp only [g]; positivity)
      _ = ∑ f : Fin r₀ → Finset (Fin n), ∏ i : Fin r₀, g' (f i) := hpi_eq
      _ = ∏ _i : Fin r₀, ∑ U : Finset (Fin n), g' U :=
          (Fintype.prod_sum (fun (_ : Fin r₀) U => g' U)).symm
      _ = ∏ _i : Fin r₀, ∑ U ∈ T4, g U := by
          refine Finset.prod_congr rfl fun _ _ => ?_
          simp only [g', Finset.sum_ite_mem, Finset.univ_inter]
      _ = (∑ U ∈ T4, g U) ^ r₀ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (5 : ℝ) ^ r₀ := pow_le_pow_left₀ (Finset.sum_nonneg fun U _ => by simp only [g]; positivity) hsum_T4 r₀
  have h5_bound : (5 : ℝ) ^ r₀ / (r₀.factorial : ℝ) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
    have hr₀R_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀_pos
    have h1 := pow_div_factorial_le_exp (x := (r₀ : ℝ)) (le_of_lt hr₀R_pos) r₀
    have he : Real.exp (r₀ : ℝ) = (Real.exp 1) ^ r₀ := by rw [← Real.exp_nat_mul, mul_one]
    have hbase : 5 * Real.exp 1 / (r₀ : ℝ) ≤ Real.exp (-1) := by
      rw [div_le_iff₀ hr₀R_pos, Real.exp_neg]
      have he_le : Real.exp 1 ≤ 272 / 100 := by have := Real.exp_one_lt_d9; linarith
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hsq : Real.exp 1 * Real.exp 1 ≤ 8 := by nlinarith only [he_le, he_pos]
      have hmul : 5 * Real.exp 1 * Real.exp 1 ≤ (r₀ : ℝ) := by linarith only [hsq, hr₀_ge_3450]
      calc 5 * Real.exp 1 = (5 * Real.exp 1 * Real.exp 1) * (Real.exp 1)⁻¹ := by
            field_simp [ne_of_gt he_pos]
        _ ≤ (r₀ : ℝ) * (Real.exp 1)⁻¹ := by gcongr
        _ = (Real.exp 1)⁻¹ * (r₀ : ℝ) := by ring
    calc (5 : ℝ) ^ r₀ / (r₀.factorial : ℝ)
        = (5 / (r₀ : ℝ)) ^ r₀ * ((r₀ : ℝ) ^ r₀ / (r₀.factorial : ℝ)) := by
          rw [div_pow]
          have h0 : (r₀ : ℝ) ^ r₀ ≠ 0 := pow_ne_zero r₀ (ne_of_gt hr₀R_pos)
          field_simp
      _ ≤ (5 / (r₀ : ℝ)) ^ r₀ * Real.exp (r₀ : ℝ) := by gcongr
      _ = (5 * Real.exp 1 / (r₀ : ℝ)) ^ r₀ := by rw [he, ← mul_pow]; ring_nf
      _ ≤ (Real.exp (-1)) ^ r₀ := pow_le_pow_left₀ (by positivity) hbase r₀
      _ = Real.exp (-(r₀ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-10 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (-(10 : ℤ)) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn_pos]; congr 1; push_cast; ring
  have hprob_le : (dfaProb n).prob (fun A =>
      ¬ hasSmallClosedSet 4 A ∧ midExpandEvent n A ∧
      40 * Real.log (n : ℝ) < ((trapVertices A 4).card : ℝ)) ≤
      (5 : ℝ) ^ r₀ / (r₀.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]
    calc (r₀.factorial : ℝ) * _ ≤ (dfaProb n).expect (fun A => ((GoodSeq A).card : ℝ)) := hmarkov
      _ = ∑ f ∈ ValidTuples, (dfaProb n).prob (fun A => ∀ i : Fin r₀, outBoundary A (f i) ≤ 1) := hexp_eq
      _ ≤ ∑ f ∈ ValidTuples, ∏ i : Fin r₀, g (f i) := Finset.sum_le_sum htuple_prob
      _ ≤ (5 : ℝ) ^ r₀ := hsum_valid
  exact le_trans hprob_le h5_bound

/-! ### Forward BFS, 3-Coloring, Edge-Deleted Expansion & `G^{(-J)}`-Conditioning -/

private lemma mem_fwdBall_iff {n : ℕ} (A : BinaryDFA n) (S : Finset (Fin n)) (t : ℕ) (v : Fin n) :
    v ∈ fwdBall A S t ↔ ∃ s ∈ S, ∃ w : List Bool, w.length ≤ t ∧ applyWord A w s = v := by
  induction t generalizing v with
  | zero =>
    simp only [fwdBall, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun hv => ⟨v, hv, [], rfl, rfl⟩, fun ⟨s, hs, w, hw, hEq⟩ => by
      subst hw; simp only [applyWord_nil] at hEq; exact hEq ▸ hs⟩
  | succ t ih =>
    simp only [fwdBall, Finset.mem_union, outNeighborhood, Finset.mem_image]
    constructor
    · rintro (hv | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · obtain ⟨s, hs, w, hw, hEq⟩ := (ih v).mp hv
        exact ⟨s, hs, w, Nat.le_succ_of_le hw, hEq⟩
      · obtain ⟨s, hs, w, hw, hEq⟩ := (ih u).mp hu
        refine ⟨s, hs, w ++ [false], ?_, ?_⟩
        · simp; omega
        · rw [applyWord_append, hEq]; rfl
      · obtain ⟨s, hs, w, hw, hEq⟩ := (ih u).mp hu
        refine ⟨s, hs, w ++ [true], ?_, ?_⟩
        · simp; omega
        · rw [applyWord_append, hEq]; rfl
    · rintro ⟨s, hs, w, hw, rfl⟩
      refine List.reverseRecOn w ?_ ?_ hw
      · intro _; exact Or.inl ((ih s).mpr ⟨s, hs, [], Nat.zero_le _, rfl⟩)
      · intro ws c _ hlen
        rw [List.length_append, List.length_singleton] at hlen
        have hws : applyWord A ws s ∈ fwdBall A S t := (ih _).mpr ⟨s, hs, ws, by omega, rfl⟩
        rw [applyWord_append, applyWord_cons, applyWord_nil]
        cases c
        · exact Or.inr (Or.inl ⟨applyWord A ws s, hws, rfl⟩)
        · exact Or.inr (Or.inr ⟨applyWord A ws s, hws, rfl⟩)

private lemma card_fwdBall_succ {n : ℕ} (A : BinaryDFA n) (S : Finset (Fin n)) (t : ℕ) :
    (fwdBall A S (t + 1)).card = (fwdBall A S t).card + outBoundary A (fwdBall A S t) := by
  have heq : fwdBall A S (t + 1) =
      fwdBall A S t ∪ (outNeighborhood A (fwdBall A S t) \ fwdBall A S t) := by
    simp [fwdBall]
  rw [heq, Finset.card_union_of_disjoint disjoint_sdiff_self_right, outBoundary]

/-- Forward BFS from any `S` (`|S| ≥ 2`) reaches `≥ n / 20` within `⌊(37/5) log₂ n⌋` steps
under `¬ hasSmallClosedSet 4 ∧ midExpandEvent ∧ largeExpandEvent`. -/
private lemma fwdBall_reaches_ge_005 {n : ℕ} (hn : N0 ≤ n) (A : BinaryDFA n)
    (hclosed : ¬ hasSmallClosedSet 4 A) (hmid : midExpandEvent n A) (hlarge : largeExpandEvent n A)
    {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    (1 / 20 : ℝ) * (n : ℝ) ≤
      ((fwdBall A S (Nat.floor ((37 / 5 : ℝ) * log2Real n))).card : ℝ) := by
  have hlog2 : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  set T := Nat.floor ((37 / 5 : ℝ) * log2Real n) with hT_def
  by_contra hlt
  push Not at hlt
  have hall_lt : ∀ t ≤ T, ((fwdBall A S t).card : ℝ) < (1 / 20 : ℝ) * (n : ℝ) := fun t ht =>
    lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card (fwdBall_mono A S ht)) hlt
  have hstep1 : ∀ t, t < T → (fwdBall A S t).card < 20 →
      (fwdBall A S t).card + 1 ≤ (fwdBall A S (t + 1)).card := by
    intro t _ h20
    rw [card_fwdBall_succ]
    have hge1 : 1 ≤ (fwdBall A S t).card := by
      have h0 : S.card ≤ (fwdBall A S t).card :=
        Finset.card_le_card (fwdBall_mono A S (Nat.zero_le t))
      omega
    by_cases h4 : (fwdBall A S t).card ≤ 4
    · have hbd : 1 ≤ outBoundary A (fwdBall A S t) := by
        by_contra h0
        have hzero : outBoundary A (fwdBall A S t) = 0 := by omega
        exact hclosed ⟨(fwdBall A S t).card, hge1, h4, fwdBall A S t, rfl,
          (outBoundary_eq_zero_iff_isClosedSet A _).mp hzero⟩
      omega
    · have hbd : 2 ≤ outBoundary A (fwdBall A S t) := hmid _ (by omega) (by omega)
      omega
  have hT_ge18 : 18 ≤ T := by
    have h1 : (18 : ℝ) ≤ (37 / 5 : ℝ) * log2Real n := by linarith
    exact Nat.le_floor h1
  have hreach20 : ∀ t ≤ 18, min 20 (2 + t) ≤ (fwdBall A S t).card := by
    intro t ht
    induction t with
    | zero => simp [fwdBall]; omega
    | succ t ih =>
      have ht' : t ≤ 18 := by omega
      have hih := ih ht'
      by_cases h20 : (fwdBall A S t).card < 20
      · have hs := hstep1 t (by omega) h20
        omega
      · have hm := Finset.card_le_card (fwdBall_subset_succ A S t)
        omega
  have h18 : 20 ≤ (fwdBall A S 18).card := by
    have h := hreach20 18 le_rfl
    omega
  have hmult : ∀ k, 18 + k ≤ T →
      (20 : ℝ) * (11 / 10 : ℝ) ^ k ≤ ((fwdBall A S (18 + k)).card : ℝ) := by
    intro k hk
    induction k with
    | zero => simp; exact_mod_cast h18
    | succ k ih =>
      have hk' : 18 + k ≤ T := by omega
      have hih := ih hk'
      have hge20 : 20 ≤ (fwdBall A S (18 + k)).card :=
        le_trans h18 (Finset.card_le_card (fwdBall_mono A S (by omega)))
      have hle05 : ((fwdBall A S (18 + k)).card : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) :=
        le_of_lt (hall_lt (18 + k) hk')
      have hbd := hlarge (fwdBall A S (18 + k)) hge20 hle05
      have hsucc : (11 : ℝ) / 10 * ((fwdBall A S (18 + k)).card : ℝ) ≤
          ((fwdBall A S (18 + (k + 1))).card : ℝ) := by
        have heq : 18 + (k + 1) = (18 + k) + 1 := by omega
        rw [heq, card_fwdBall_succ, Nat.cast_add]
        have hbdR : (((fwdBall A S (18 + k)).card : ℝ) / 10) ≤
            (((fwdBall A S (18 + k)).card + 9) / 10 : ℕ) := by
          have hnat : (fwdBall A S (18 + k)).card ≤ 10 * (((fwdBall A S (18 + k)).card + 9) / 10) := by omega
          have hnatR : ((fwdBall A S (18 + k)).card : ℝ) ≤
              10 * ((((fwdBall A S (18 + k)).card + 9) / 10 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hbdR2 : ((((fwdBall A S (18 + k)).card + 9) / 10 : ℕ) : ℝ) ≤
            (outBoundary A (fwdBall A S (18 + k)) : ℝ) := by exact_mod_cast hbd
        linarith
      calc (20 : ℝ) * (11 / 10 : ℝ) ^ (k + 1)
          = (11 / 10 : ℝ) * ((20 : ℝ) * (11 / 10 : ℝ) ^ k) := by ring
        _ ≤ (11 / 10 : ℝ) * ((fwdBall A S (18 + k)).card : ℝ) := by gcongr
        _ ≤ ((fwdBall A S (18 + (k + 1))).card : ℝ) := hsucc
  have hfinal := hmult (T - 18) (by omega)
  have hsub_add : 18 + (T - 18) = T := by omega
  rw [hsub_add] at hfinal
  -- `(11/10)^22 ≥ 8 = 2^3`, so `(11/10)^(T - 18) ≥ 2^(3*(T-18)/22) ≥ n`.
  have h11_22 : (8 : ℝ) ≤ (11 / 10 : ℝ) ^ (22 : ℕ) := by norm_num
  have hk_ge : log2Real n ≤ (3 : ℝ) * ((T - 18 : ℕ) : ℝ) / 22 := by
    have hT_gt : (37 / 5 : ℝ) * log2Real n - 1 < (T : ℝ) := by
      have := Nat.lt_floor_add_one ((37 / 5 : ℝ) * log2Real n)
      linarith
    have hsubR : ((T - 18 : ℕ) : ℝ) = (T : ℝ) - 18 := by
      rw [Nat.cast_sub hT_ge18]; norm_num
    rw [hsubR]
    linarith only [hT_gt, hlog2]
  have h2pow : (n : ℝ) ≤ (11 / 10 : ℝ) ^ (T - 18) := by
    have h1 : (n : ℝ) = (2 : ℝ) ^ (log2Real n) := by
      rw [Real.rpow_def_of_pos (by norm_num), log2Real]
      have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      rw [mul_div_cancel₀ _ hlog2_ne, Real.exp_log hn_pos]
    have h2 : (2 : ℝ) ^ (log2Real n) ≤ (2 : ℝ) ^ ((3 : ℝ) * ((T - 18 : ℕ) : ℝ) / 22) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
    have h3 : (2 : ℝ) ^ ((3 : ℝ) * ((T - 18 : ℕ) : ℝ) / 22) =
        ((8 : ℝ) ^ ((1 : ℝ) / 22)) ^ ((T - 18 : ℕ) : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h4 : (8 : ℝ) ^ ((1 : ℝ) / 22) ≤ (11 / 10 : ℝ) := by
      calc (8 : ℝ) ^ ((1 : ℝ) / 22)
          ≤ ((11 / 10 : ℝ) ^ (22 : ℕ)) ^ ((1 : ℝ) / 22) :=
            Real.rpow_le_rpow (by norm_num) h11_22 (by norm_num)
        _ = 11 / 10 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (n : ℝ) = (2 : ℝ) ^ (log2Real n) := h1
      _ ≤ ((8 : ℝ) ^ ((1 : ℝ) / 22)) ^ ((T - 18 : ℕ) : ℝ) := h3 ▸ h2
      _ ≤ (11 / 10 : ℝ) ^ ((T - 18 : ℕ) : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = (11 / 10 : ℝ) ^ (T - 18) := Real.rpow_natCast _ _
  linarith only [hlt, hfinal, h2pow, hn_pos]

/-- 3-coloring / independent-set lemma for loopless out-degree `≤ 1` digraphs. -/
private lemma exists_indep_set_outDeg_le_one {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α) (hloopless : ∀ u ∈ S, f u ≠ u) :
    ∃ I : Finset α, I ⊆ S ∧ S.card ≤ 3 * I.card ∧ ∀ u ∈ I, f u ∉ I := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hemp : S = ∅
    · subst hemp; exact ⟨∅, Subset.rfl, by simp [← hn], by simp⟩
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      -- Find `u ∈ S` with in-degree `≤ 1` inside `S`.
      have hex_u : ∃ u ∈ S, (S.filter (fun w => f w = u)).card ≤ 1 := by
        by_contra hall
        push Not at hall
        have hsum_ge : 2 * S.card ≤ ∑ u ∈ S, (S.filter (fun w => f w = u)).card := by
          calc 2 * S.card = ∑ _u ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ u ∈ S, (S.filter (fun w => f w = u)).card :=
              Finset.sum_le_sum fun u hu => hall u hu
        have hsum_le : ∑ u ∈ S, (S.filter (fun w => f w = u)).card ≤ S.card := by
          have hfib := Finset.card_eq_sum_card_fiberwise (s := S.filter (fun w => f w ∈ S))
            (t := S) (f := f) (fun w hw => (Finset.mem_filter.mp hw).2)
          have heq : ∑ u ∈ S, (S.filter (fun w => f w = u)).card =
              (S.filter (fun w => f w ∈ S)).card := by
            rw [hfib]
            refine Finset.sum_congr rfl fun u hu => ?_
            congr 1; ext w
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨hwS, hfw⟩ => ⟨⟨hwS, hfw ▸ hu⟩, hfw⟩, fun ⟨⟨hwS, _⟩, hfw⟩ => ⟨hwS, hfw⟩⟩
          rw [heq]
          exact Finset.card_filter_le S _
        have hpos : 0 < S.card := Finset.card_pos.mpr hne
        omega
      obtain ⟨u, huS, hinDeg⟩ := hex_u
      let D : Finset α := ({u} ∪ {f u}) ∪ S.filter (fun w => f w = u)
      have hDcard : D.card ≤ 3 := by
        calc D.card ≤ ({u} ∪ {f u} : Finset α).card + (S.filter (fun w => f w = u)).card :=
              Finset.card_union_le _ _
          _ ≤ (({u} : Finset α).card + ({f u} : Finset α).card) + 1 := by
              have := Finset.card_union_le ({u} : Finset α) {f u}; omega
          _ = 3 := by simp
      have huD : u ∈ D := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self u))
      let S' : Finset α := S \ D
      have hS'lt : S'.card < m := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ huS)).2 huD⟩)
      obtain ⟨I', hI'sub, hI'card, hI'ind⟩ :=
        ih S'.card hS'lt S' (fun w hw => hloopless w (Finset.sdiff_subset hw)) rfl
      refine ⟨insert u I', Finset.insert_subset huS (hI'sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · have hu_not : u ∉ I' := fun huI' => (Finset.mem_sdiff.mp (hI'sub huI')).2 huD
        rw [Finset.card_insert_of_notMem hu_not]
        have hS_le : S.card ≤ S'.card + D.card := by
          have hsub : S ⊆ S' ∪ D := by
            intro w hw
            by_cases hwD : w ∈ D
            · exact Finset.mem_union_right _ hwD
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwD⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le S' D)
        omega
      · intro w hw hfw
        rcases Finset.mem_insert.mp hw with hwu | hwI'
        · subst hwu
          rcases Finset.mem_insert.mp hfw with hfu | hfuI'
          · exact hloopless w huS hfu
          · exact (Finset.mem_sdiff.mp (hI'sub hfuI')).2
              (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self (f w))))
        · rcases Finset.mem_insert.mp hfw with hfwu | hfwI'
          · exact (Finset.mem_sdiff.mp (hI'sub hwI')).2
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hI'sub hwI')).1, hfwu⟩))
          · exact hI'ind w hwI' hfwI'

private lemma card_delEdgeStep_eq_of_notMem {n : ℕ} (A : BinaryDFA n) (u : Fin n)
    (S : Finset (Fin n)) (hu : u ∉ S) :
    (delEdgeStep A u S).card = S.card + outBoundary A S := by
  have heq : delEdgeStep A u S = S ∪ (outNeighborhood A S \ S) := by
    simp only [delEdgeStep, Finset.erase_eq_of_notMem hu, outNeighborhood]
    ext x; simp
  rw [heq, Finset.card_union_of_disjoint disjoint_sdiff_self_right, outBoundary]

private lemma delEdgeBall_subset_succ {n : ℕ} (A : BinaryDFA n) (u w₀ : Fin n) (t : ℕ) :
    delEdgeBall A u w₀ t ⊆ delEdgeBall A u w₀ (t + 1) := by
  simp only [delEdgeBall, delEdgeStep]
  exact Finset.subset_union_left.trans Finset.subset_union_left

private lemma delEdgeBall_mono {n : ℕ} (A : BinaryDFA n) (u w₀ : Fin n) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) : delEdgeBall A u w₀ t₁ ⊆ delEdgeBall A u w₀ t₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (delEdgeBall_subset_succ A u w₀ _)

/-- Lemma 7.1a(2) consequence: for `u ∉ V_trap(4)` and any start `w₀`, single-edge-deleted BFS
reaches `> (1/20) * n` within `⌊8 log₂ n⌋` steps. -/
private lemma delEdgeBall_reaches_gt_005 {n : ℕ} (hn : N0 ≤ n) (A : BinaryDFA n)
    (hclosed : ¬ hasSmallClosedSet 4 A) (hmid : midExpandEvent n A) (hlarge : largeExpandEvent n A)
    {u : Fin n} (hu : u ∉ trapVertices A 4) (w₀ : Fin n) :
    (1 / 20 : ℝ) * (n : ℝ) <
      ((delEdgeBall A u w₀ (Nat.floor (8 * log2Real n))).card : ℝ) := by
  classical
  have hlog2 : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  set T := Nat.floor (8 * log2Real n) with hT_def
  by_contra hle
  push Not at hle
  have hall_le : ∀ t ≤ T, ((delEdgeBall A u w₀ t).card : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := fun t ht =>
    le_trans (by exact_mod_cast Finset.card_le_card (delEdgeBall_mono A u w₀ ht)) hle
  have hstep1 : ∀ t, t < T → (delEdgeBall A u w₀ t).card < 20 →
      (delEdgeBall A u w₀ t).card + 1 ≤ (delEdgeBall A u w₀ (t + 1)).card := by
    intro t _ h20
    have hge1 : 1 ≤ (delEdgeBall A u w₀ t).card := by
      have h0 : 1 ≤ (delEdgeBall A u w₀ 0).card := by simp [delEdgeBall]
      exact le_trans h0 (Finset.card_le_card (delEdgeBall_mono A u w₀ (Nat.zero_le t)))
    by_cases h4 : (delEdgeBall A u w₀ t).card ≤ 4
    · by_cases huS : u ∈ delEdgeBall A u w₀ t
      · have hbd : 2 ≤ outBoundary A (delEdgeBall A u w₀ t) := by
          by_contra hlt2
          have htrap : isSmallTrap A 4 (delEdgeBall A u w₀ t) := ⟨hge1, h4, by omega⟩
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, delEdgeBall A u w₀ t, huS, htrap⟩)
        have hstep := card_delEdgeStep_ge A u (delEdgeBall A u w₀ t)
        change (delEdgeBall A u w₀ t).card + outBoundary A (delEdgeBall A u w₀ t) ≤
          (delEdgeBall A u w₀ (t + 1)).card + 1 at hstep
        omega
      · rw [delEdgeBall, card_delEdgeStep_eq_of_notMem A u _ huS]
        have hbd : 1 ≤ outBoundary A (delEdgeBall A u w₀ t) := by
          by_contra h0
          exact hclosed ⟨(delEdgeBall A u w₀ t).card, hge1, h4, delEdgeBall A u w₀ t, rfl,
            (outBoundary_eq_zero_iff_isClosedSet A _).mp (by omega)⟩
        omega
    · have hbd : 2 ≤ outBoundary A (delEdgeBall A u w₀ t) := hmid _ (by omega) (by omega)
      have hstep := card_delEdgeStep_ge A u (delEdgeBall A u w₀ t)
      change (delEdgeBall A u w₀ t).card + outBoundary A (delEdgeBall A u w₀ t) ≤
        (delEdgeBall A u w₀ (t + 1)).card + 1 at hstep
      omega
  have hT_ge67 : 67 ≤ T := Nat.le_floor (by norm_num; linarith)
  have hreach20 : ∀ t ≤ 19, min 20 (1 + t) ≤ (delEdgeBall A u w₀ t).card := by
    intro t ht
    induction t with
    | zero => simp [delEdgeBall]
    | succ t ih =>
      have hih := ih (by omega)
      by_cases h20 : (delEdgeBall A u w₀ t).card < 20
      · have hs := hstep1 t (by omega) h20; omega
      · have hm := Finset.card_le_card (delEdgeBall_subset_succ A u w₀ t); omega
  have h19 : 20 ≤ (delEdgeBall A u w₀ 19).card := by
    have h := hreach20 19 le_rfl
    omega
  -- From 20 to 200 in 48 steps via factor `21/20`.
  have hmid_mult : ∀ k, k ≤ 48 →
      (20 : ℝ) * (21 / 20 : ℝ) ^ k ≤ ((delEdgeBall A u w₀ (19 + k)).card : ℝ) := by
    intro k hk
    induction k with
    | zero => simp only [pow_zero, mul_one, add_zero]; exact_mod_cast h19
    | succ k ih =>
      have hih := ih (by omega)
      have hge20 : 20 ≤ (delEdgeBall A u w₀ (19 + k)).card :=
        le_trans h19 (Finset.card_le_card (delEdgeBall_mono A u w₀ (by omega)))
      have hbd := hlarge (delEdgeBall A u w₀ (19 + k)) hge20 (hall_le (19 + k) (by omega))
      have hstep := card_delEdgeStep_ge A u (delEdgeBall A u w₀ (19 + k))
      have hsucc : (21 / 20 : ℝ) * ((delEdgeBall A u w₀ (19 + k)).card : ℝ) ≤
          ((delEdgeBall A u w₀ (19 + (k + 1))).card : ℝ) := by
        have heq : 19 + (k + 1) = (19 + k) + 1 := by omega
        rw [heq]
        change (delEdgeBall A u w₀ (19 + k)).card + outBoundary A (delEdgeBall A u w₀ (19 + k)) ≤
          (delEdgeBall A u w₀ ((19 + k) + 1)).card + 1 at hstep
        have hnat : 21 * (delEdgeBall A u w₀ (19 + k)).card ≤
            20 * (delEdgeBall A u w₀ ((19 + k) + 1)).card := by omega
        have hnatR : (21 : ℝ) * ((delEdgeBall A u w₀ (19 + k)).card : ℝ) ≤
            20 * ((delEdgeBall A u w₀ ((19 + k) + 1)).card : ℝ) := by exact_mod_cast hnat
        linarith
      calc (20 : ℝ) * (21 / 20 : ℝ) ^ (k + 1)
          = (21 / 20 : ℝ) * ((20 : ℝ) * (21 / 20 : ℝ) ^ k) := by ring
        _ ≤ (21 / 20 : ℝ) * ((delEdgeBall A u w₀ (19 + k)).card : ℝ) := by gcongr
        _ ≤ ((delEdgeBall A u w₀ (19 + (k + 1))).card : ℝ) := hsucc
  have h67 : 200 ≤ (delEdgeBall A u w₀ 67).card := by
    have h48 := hmid_mult 48 le_rfl
    have h21_48 : (200 : ℝ) ≤ (20 : ℝ) * (21 / 20 : ℝ) ^ (48 : ℕ) := by norm_num
    have h67eq : 19 + 48 = 67 := rfl
    rw [h67eq] at h48
    exact_mod_cast le_trans h21_48 h48
  -- From 200 upward via factor `219/200`.
  have hhigh_mult : ∀ k, 67 + k ≤ T →
      (200 : ℝ) * (219 / 200 : ℝ) ^ k ≤ ((delEdgeBall A u w₀ (67 + k)).card : ℝ) := by
    intro k hk
    induction k with
    | zero => simp only [pow_zero, mul_one, add_zero]; exact_mod_cast h67
    | succ k ih =>
      have hih := ih (by omega)
      have hge200 : 200 ≤ (delEdgeBall A u w₀ (67 + k)).card :=
        le_trans h67 (Finset.card_le_card (delEdgeBall_mono A u w₀ (by omega)))
      have hbd := hlarge (delEdgeBall A u w₀ (67 + k)) (by omega) (hall_le (67 + k) (by omega))
      have hstep := card_delEdgeStep_ge A u (delEdgeBall A u w₀ (67 + k))
      have hsucc : (219 / 200 : ℝ) * ((delEdgeBall A u w₀ (67 + k)).card : ℝ) ≤
          ((delEdgeBall A u w₀ (67 + (k + 1))).card : ℝ) := by
        have heq : 67 + (k + 1) = (67 + k) + 1 := by omega
        rw [heq]
        change (delEdgeBall A u w₀ (67 + k)).card + outBoundary A (delEdgeBall A u w₀ (67 + k)) ≤
          (delEdgeBall A u w₀ ((67 + k) + 1)).card + 1 at hstep
        have hnat : 219 * (delEdgeBall A u w₀ (67 + k)).card ≤
            200 * (delEdgeBall A u w₀ ((67 + k) + 1)).card := by omega
        have hnatR : (219 : ℝ) * ((delEdgeBall A u w₀ (67 + k)).card : ℝ) ≤
            200 * ((delEdgeBall A u w₀ ((67 + k) + 1)).card : ℝ) := by exact_mod_cast hnat
        linarith
      calc (200 : ℝ) * (219 / 200 : ℝ) ^ (k + 1)
          = (219 / 200 : ℝ) * ((200 : ℝ) * (219 / 200 : ℝ) ^ k) := by ring
        _ ≤ (219 / 200 : ℝ) * ((delEdgeBall A u w₀ (67 + k)).card : ℝ) := by gcongr
        _ ≤ ((delEdgeBall A u w₀ (67 + (k + 1))).card : ℝ) := hsucc
  have hfinal := hhigh_mult (T - 67) (by omega)
  have hsub_add : 67 + (T - 67) = T := by omega
  rw [hsub_add] at hfinal
  have h219_23 : (8 : ℝ) ≤ (219 / 200 : ℝ) ^ (23 : ℕ) := by norm_num
  have hk_ge : log2Real n ≤ (3 : ℝ) * ((T - 67 : ℕ) : ℝ) / 23 := by
    have hT_gt : 8 * log2Real n - 1 < (T : ℝ) := by
      have := Nat.lt_floor_add_one (8 * log2Real n); linarith
    have hsubR : ((T - 67 : ℕ) : ℝ) = (T : ℝ) - 67 := by
      rw [Nat.cast_sub hT_ge67]; norm_num
    rw [hsubR]
    linarith only [hT_gt, hlog2]
  have h2pow : (n : ℝ) ≤ (219 / 200 : ℝ) ^ (T - 67) := by
    have h1 : (n : ℝ) = (2 : ℝ) ^ (log2Real n) := by
      rw [Real.rpow_def_of_pos (by norm_num), log2Real]
      have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      rw [mul_div_cancel₀ _ hlog2_ne, Real.exp_log hn_pos]
    have h2 : (2 : ℝ) ^ (log2Real n) ≤ (2 : ℝ) ^ ((3 : ℝ) * ((T - 67 : ℕ) : ℝ) / 23) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
    have h3 : (2 : ℝ) ^ ((3 : ℝ) * ((T - 67 : ℕ) : ℝ) / 23) =
        ((8 : ℝ) ^ ((1 : ℝ) / 23)) ^ ((T - 67 : ℕ) : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h4 : (8 : ℝ) ^ ((1 : ℝ) / 23) ≤ (219 / 200 : ℝ) := by
      calc (8 : ℝ) ^ ((1 : ℝ) / 23)
          ≤ ((219 / 200 : ℝ) ^ (23 : ℕ)) ^ ((1 : ℝ) / 23) :=
            Real.rpow_le_rpow (by norm_num) h219_23 (by norm_num)
        _ = 219 / 200 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (n : ℝ) = (2 : ℝ) ^ (log2Real n) := h1
      _ ≤ ((8 : ℝ) ^ ((1 : ℝ) / 23)) ^ ((T - 67 : ℕ) : ℝ) := h3 ▸ h2
      _ ≤ (219 / 200 : ℝ) ^ ((T - 67 : ℕ) : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = (219 / 200 : ℝ) ^ (T - 67) := Real.rpow_natCast _ _
  linarith only [hle, hfinal, h2pow, hn_pos]

private lemma avoidsBEdges_append {n : ℕ} (A : BinaryDFA n) (J : Finset (Fin n))
    (w₁ w₂ : List Bool) (q : Fin n) :
    avoidsBEdges A J (w₁ ++ w₂) q ↔
      avoidsBEdges A J w₁ q ∧ avoidsBEdges A J w₂ (applyWord A w₁ q) := by
  induction w₁ generalizing q with
  | nil => simp [avoidsBEdges]
  | cons c ws ih =>
    simp only [List.cons_append, avoidsBEdges, applyWord_cons, ih]
    tauto

private lemma mem_delEdgeBall_imp_exists_word {n : ℕ} (A : BinaryDFA n) (u w₀ : Fin n) (t : ℕ)
    {z : Fin n} (hz : z ∈ delEdgeBall A u w₀ t) :
    ∃ w : List Bool, w.length ≤ t ∧ avoidsBEdges A {u} w w₀ ∧ applyWord A w w₀ = z := by
  induction t generalizing z with
  | zero =>
    simp only [delEdgeBall, Finset.mem_singleton] at hz
    exact ⟨[], le_rfl, trivial, hz.symm⟩
  | succ t ih =>
    simp only [delEdgeBall, delEdgeStep, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hz
    rcases hz with (hz | ⟨v, hv, rfl⟩) | ⟨v, ⟨hvu, hv⟩, rfl⟩
    · obtain ⟨w, hw, hav, hEq⟩ := ih hz
      exact ⟨w, Nat.le_succ_of_le hw, hav, hEq⟩
    · obtain ⟨w, hw, hav, hEq⟩ := ih hv
      refine ⟨w ++ [false], by simp; omega, ?_, by rw [applyWord_append, hEq]; rfl⟩
      rw [avoidsBEdges_append]
      exact ⟨hav, fun h => Bool.noConfusion h, trivial⟩
    · obtain ⟨w, hw, hav, hEq⟩ := ih hv
      refine ⟨w ++ [true], by simp; omega, ?_, by rw [applyWord_append, hEq]; rfl⟩
      rw [avoidsBEdges_append]
      exact ⟨hav, fun _ => by rw [hEq, Finset.mem_singleton]; exact hvu, trivial⟩

private lemma avoidsBEdges_of_avoid_singleton_and_disjoint {n : ℕ} (A : BinaryDFA n)
    (J : Finset (Fin n)) (u : Fin n) (w : List Bool) (q : Fin n)
    (h1 : avoidsBEdges A {u} w q) (h2 : Disjoint (J.erase u) (walkSources A w q)) :
    avoidsBEdges A J w q := by
  induction w generalizing q with
  | nil => trivial
  | cons c ws ih =>
    simp only [avoidsBEdges] at h1 ⊢
    simp only [walkSources, Finset.disjoint_insert_right] at h2
    refine ⟨fun hc => ?_, ih (A c q) h1.2 h2.2⟩
    have hne : q ≠ u := by simpa using h1.1 hc
    intro hqJ
    exact h2.1 (Finset.mem_erase.mpr ⟨hne, hqJ⟩)

/-- Shift `A` on `{true} × J` by `g : J → Fin n`. -/
private def shiftJ {n : ℕ} (J : Finset (Fin n)) (A : BinaryDFA n) (g : J → Fin n) : BinaryDFA n :=
  fun c v => if h : c = true ∧ v ∈ J then A c v + g ⟨v, h.2⟩ else A c v

private lemma agreesOffJ_shiftJ {n : ℕ} (J : Finset (Fin n)) (A : BinaryDFA n) (g : J → Fin n) :
    agreesOffJ J A (shiftJ J A g) := by
  intro c v h
  simp only [shiftJ]
  split_ifs with hcv
  · rcases h with rfl | hvJ
    · exact Bool.noConfusion hcv.1
    · exact absurd hcv.2 hvJ
  · rfl

private lemma shiftJ_bijective {n : ℕ} [NeZero n] (J : Finset (Fin n)) (g : J → Fin n) :
    Function.Bijective (fun A : BinaryDFA n => shiftJ J A g) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun A => shiftJ J A (fun u => -g u), ?_, ?_⟩
  · intro A; funext c v; by_cases h : c = true ∧ v ∈ J
    · simp only [shiftJ, h, and_self, ↓reduceDIte]; abel
    · simp only [shiftJ, h, ↓reduceDIte]
  · intro A; funext c v; by_cases h : c = true ∧ v ∈ J
    · simp only [shiftJ, h, and_self, ↓reduceDIte]; abel
    · simp only [shiftJ, h, ↓reduceDIte]

/-- Exact `G^{(-J)}`-conditioning under `dfaProb n` via group-action averaging (`shiftJ`). -/
private lemma dfaProb_cond_J (n : ℕ) [NeZero n] (J : Finset (Fin n))
    (W : BinaryDFA n → ℝ)
    (hW_nonneg : ∀ A, 0 ≤ W A)
    (hW_inv : ∀ A A', agreesOffJ J A A' → W A = W A')
    (Bad : BinaryDFA n → Fin n → Finset (Fin n))
    (hBad_inv : ∀ A A', ∀ u ∈ J, agreesOffJ J A A' → Bad A u = Bad A' u)
    (B : ℝ) (hB : ∀ A, ∀ u ∈ J, ((Bad A u).card : ℝ) ≤ B) :
    (dfaProb n).expect (fun A =>
      W A * (open Classical in if ∀ u ∈ J, A true u ∈ Bad A u then (1 : ℝ) else 0)) ≤
      (dfaProb n).expect W * (B / (n : ℝ)) ^ J.card := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hcard_pos : (0 : ℝ) < (n : ℝ) ^ J.card := pow_pos hn_pos J.card
  -- For each `g : J → Fin n`, `shiftJ J · g` preserves the uniform expectation.
  have hshift_eq : ∀ g : J → Fin n,
      (dfaProb n).expect (fun A =>
        W A * (if ∀ u ∈ J, A true u ∈ Bad A u then (1 : ℝ) else 0)) =
      (dfaProb n).expect (fun A =>
        W A * (if ∀ u : J, A true u.1 + g u ∈ Bad A u.1 then (1 : ℝ) else 0)) := by
    intro g
    have hbij := shiftJ_bijective J g
    have h1 : (dfaProb n).expect (fun A =>
        W A * (if ∀ u ∈ J, A true u ∈ Bad A u then (1 : ℝ) else 0)) =
      (dfaProb n).expect (fun A =>
        W (shiftJ J A g) * (if ∀ u ∈ J, shiftJ J A g true u ∈ Bad (shiftJ J A g) u then (1 : ℝ) else 0)) := by
      simp only [FinProb.expect, dfaProb, FinProb.uniform]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      exact (Fintype.sum_bijective (fun A => shiftJ J A g) hbij _ _ (fun _ => rfl)).symm
    rw [h1]
    congr 1; funext A
    have hinv := agreesOffJ_shiftJ J A g
    rw [← hW_inv A (shiftJ J A g) hinv]
    congr 1
    refine if_congr ?_ rfl rfl
    constructor
    · intro h u
      have hu := h u.1 u.2
      rw [← hBad_inv A (shiftJ J A g) u.1 u.2 hinv] at hu
      simpa [shiftJ, u.2] using hu
    · intro h u huJ
      have hu := h ⟨u, huJ⟩
      rw [← hBad_inv A (shiftJ J A g) u huJ hinv]
      simpa [shiftJ, huJ] using hu
  -- Average over all `g : J → Fin n`.
  have havg : (n : ℝ) ^ J.card *
      (dfaProb n).expect (fun A =>
        W A * (if ∀ u ∈ J, A true u ∈ Bad A u then (1 : ℝ) else 0)) =
      (dfaProb n).expect (fun A =>
        W A * ∑ g : J → Fin n, if ∀ u : J, A true u.1 + g u ∈ Bad A u.1 then (1 : ℝ) else 0) := by
    have hcardG : (Fintype.card (J → Fin n) : ℝ) = (n : ℝ) ^ J.card := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
    calc (n : ℝ) ^ J.card *
          (dfaProb n).expect (fun A =>
            W A * (if ∀ u ∈ J, A true u ∈ Bad A u then (1 : ℝ) else 0))
        = ∑ g : J → Fin n, (dfaProb n).expect (fun A =>
            W A * (if ∀ u : J, A true u.1 + g u ∈ Bad A u.1 then (1 : ℝ) else 0)) := by
          rw [← hcardG, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun g _ => hshift_eq g
      _ = (dfaProb n).expect (fun A =>
            ∑ g : J → Fin n, W A * (if ∀ u : J, A true u.1 + g u ∈ Bad A u.1 then (1 : ℝ) else 0)) :=
          (FinProb.expect_sum _ _ _).symm
      _ = _ := by
          congr 1; funext A; rw [← Finset.mul_sum]
  -- For fixed `A`, the inner sum over `g` equals `∏ u : J, |Bad A u| ≤ B ^ |J|`.
  have hinner : ∀ A : BinaryDFA n,
      (∑ g : J → Fin n, if ∀ u : J, A true u.1 + g u ∈ Bad A u.1 then (1 : ℝ) else 0) ≤
        B ^ J.card := by
    intro A
    have hprod : (∑ g : J → Fin n, if ∀ u : J, A true u.1 + g u ∈ Bad A u.1 then (1 : ℝ) else 0) =
        ∏ u : J, ((Bad A u.1).card : ℝ) := by
      have hite : ∀ g : J → Fin n,
          (if ∀ u : J, A true u.1 + g u ∈ Bad A u.1 then (1 : ℝ) else 0) =
          ∏ u : J, if A true u.1 + g u ∈ Bad A u.1 then (1 : ℝ) else 0 := by
        intro g
        by_cases h : ∀ u : J, A true u.1 + g u ∈ Bad A u.1
        · rw [if_pos h]; symm; exact Finset.prod_eq_one fun u _ => by simp [h u]
        · rw [if_neg h]; push Not at h; rcases h with ⟨u₀, hu₀⟩
          symm; exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀])
      simp_rw [hite]
      rw [← Fintype.prod_sum (fun (u : J) (x : Fin n) =>
        if A true u.1 + x ∈ Bad A u.1 then (1 : ℝ) else 0)]
      refine Finset.prod_congr rfl fun u _ => ?_
      have hbij : Function.Bijective (fun x : Fin n => A true u.1 + x) :=
        (Equiv.addLeft (A true u.1)).bijective
      rw [Fintype.sum_bijective (fun x : Fin n => A true u.1 + x) hbij _
        (fun y => if y ∈ Bad A u.1 then (1 : ℝ) else 0) (fun _ => rfl)]
      simp
    rw [hprod]
    calc ∏ u : J, ((Bad A u.1).card : ℝ)
        ≤ ∏ _u : J, B := by
          gcongr with u _
          exact hB A u.1 u.2
      _ = B ^ J.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hle : (n : ℝ) ^ J.card *
      (dfaProb n).expect (fun A =>
        W A * (if ∀ u ∈ J, A true u ∈ Bad A u then (1 : ℝ) else 0)) ≤
      (dfaProb n).expect W * B ^ J.card := by
    rw [havg]
    calc (dfaProb n).expect (fun A =>
            W A * ∑ g : J → Fin n, if ∀ u : J, A true u.1 + g u ∈ Bad A u.1 then (1 : ℝ) else 0)
        ≤ (dfaProb n).expect (fun A => W A * B ^ J.card) :=
          FinProb.expect_mono _ fun A => mul_le_mul_of_nonneg_left (hinner A) (hW_nonneg A)
      _ = (dfaProb n).expect W * B ^ J.card := by
          simp_rw [mul_comm (W _) (B ^ J.card)]
          rw [FinProb.expect_const_mul, mul_comm]
  rw [div_pow, mul_div_assoc', le_div_iff₀ hcard_pos]
  linarith only [hle]

/-- Exact `G^{(-J)}`-conditioning under `dfaColorProb n θ`. -/
private lemma dfaColorProb_cond_J (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (J : Finset (Fin n))
    (W : BinaryDFA n × (Fin n → Bool) → ℝ)
    (hW_nonneg : ∀ p, 0 ≤ W p)
    (hW_inv : ∀ A A' χ, agreesOffJ J A A' → W (A, χ) = W (A', χ))
    (Bad : BinaryDFA n × (Fin n → Bool) → Fin n → Finset (Fin n))
    (hBad_inv : ∀ A A' χ, ∀ u ∈ J, agreesOffJ J A A' → Bad (A, χ) u = Bad (A', χ) u)
    (B : ℝ) (hB : ∀ p, ∀ u ∈ J, ((Bad p u).card : ℝ) ≤ B) :
    (dfaColorProb n θ h0 h1).expect (fun p =>
      W p * (open Classical in if ∀ u ∈ J, p.1 true u ∈ Bad p u then (1 : ℝ) else 0)) ≤
      (dfaColorProb n θ h0 h1).expect W * (B / (n : ℝ)) ^ J.card := by
  classical
  let Q := FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1)
  have hexp_prod : ∀ F : BinaryDFA n × (Fin n → Bool) → ℝ,
      (dfaColorProb n θ h0 h1).expect F =
        ∑ χ : Fin n → Bool, Q.weight χ * (dfaProb n).expect (fun A => F (A, χ)) := by
    intro F
    simp only [dfaColorProb, FinProb.expect, FinProb.prod, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    ring
  rw [hexp_prod, hexp_prod, Finset.sum_mul]
  refine Finset.sum_le_sum fun χ _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Q.nonneg χ)
  exact dfaProb_cond_J n J (fun A => W (A, χ)) (fun A => hW_nonneg (A, χ))
    (fun A A' h => hW_inv A A' χ h) (fun A u => Bad (A, χ) u)
    (fun A A' u hu h => hBad_inv A A' χ u hu h) B (fun A u hu => hB (A, χ) u hu)

/-- `G^{(-J)}`-invariant preimage set and preimage-cap event. -/
private noncomputable def preimageOffJ {n : ℕ} (A : BinaryDFA n) (J : Finset (Fin n))
    (w : List Bool) (z : Fin n) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun q => avoidsBEdges A J w q ∧ applyWord A w q = z)

private def goodPreimageOffJ (n D K : ℕ) (J : Finset (Fin n)) (A : BinaryDFA n) : Prop :=
  ∀ z : Fin n, ∀ w : List Bool, 1 ≤ w.length → w.length ≤ D → (preimageOffJ A J w z).card ≤ K

private lemma goodPreimageOffJ_of_goodPreimage {n D K : ℕ} {J : Finset (Fin n)} {A : BinaryDFA n}
    (h : goodPreimageEvent n D K A) : goodPreimageOffJ n D K J A := by
  intro z w hw1 hwD
  refine le_trans (Finset.card_le_card ?_) (h z w hw1 hwD)
  intro q hq
  simp only [preimageOffJ, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩

private lemma goodPreimageOffJ_of_agreesOffJ {n D K : ℕ} {J : Finset (Fin n)}
    {A A' : BinaryDFA n} (h : agreesOffJ J A A') :
    goodPreimageOffJ n D K J A ↔ goodPreimageOffJ n D K J A' := by
  have hpre : ∀ w z, preimageOffJ A J w z = preimageOffJ A' J w z := by
    intro w z; ext q
    simp only [preimageOffJ, Finset.mem_filter, Finset.mem_univ, true_and]
    have hq := avoidsBEdges_and_applyWord_of_agreesOffJ h w q
    exact ⟨fun ⟨h1, h2⟩ => ⟨hq.1.mp h1, (hq.2 h1).symm.trans h2⟩,
      fun ⟨h1, h2⟩ => ⟨hq.1.mpr h1, (hq.2 (hq.1.mpr h1)).trans h2⟩⟩
  simp only [goodPreimageOffJ, hpre]

/-! ### Fixed-Pair Failure Bound & Proof of Theorem 7.1 -/

private lemma log_le_rpow_div_e_mul {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / (Real.exp 1 * a) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx a
  have h1 : Real.log (x ^ a / Real.exp 1) ≤ x ^ a / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hxa he)
  rw [Real.log_div (ne_of_gt hxa) (ne_of_gt he), Real.log_rpow hx, Real.log_exp] at h1
  have h2 : a * Real.log x ≤ x ^ a / Real.exp 1 := by linarith
  rw [le_div_iff₀ (mul_pos he ha)]
  have h3 := (le_div_iff₀ he).mp h2
  linarith

private lemma K_pair_pos {n : ℕ} (hn : N0 ≤ n) : 1 ≤ K_pair n := by
  have hlog : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
  positivity

private lemma K_pair_le {n : ℕ} (hn : N0 ≤ n) :
    (K_pair n : ℝ) ≤ 10000 * (Real.log (n : ℝ)) ^ 3 := by
  have hlog : (346 : ℝ) ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2_lt : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hD_le : (D_pair n : ℝ) ≤ 9 * log2Real n + 1 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 9 * log2Real n by
      unfold log2Real; positivity)
    exact le_of_lt hlt
  have h9log2 : 9 * log2Real n ≤ 13 * Real.log (n : ℝ) := by
    unfold log2Real
    rw [mul_div_assoc', div_le_iff₀ hlog2_pos]
    nlinarith only [hlog2_gt, hlog_pos]
  have hD1 : (D_pair n : ℝ) + 1 ≤ 14 * Real.log (n : ℝ) := by linarith only [hD_le, h9log2, hlog]
  have hD2 : ((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ) ≤
      23 * Real.log (n : ℝ) := by
    have hmul : 9 * log2Real n * Real.log 2 = 9 * Real.log (n : ℝ) := by
      unfold log2Real; rw [mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
    have h1 : ((D_pair n : ℝ) + 2) * Real.log 2 ≤ (9 * log2Real n + 3) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hD_le]) (le_of_lt hlog2_pos)
    nlinarith only [h1, hmul, hlog2_lt, hlog]
  have hinner_nonneg : (0 : ℝ) ≤ 2 * ((D_pair n : ℝ) + 1) ^ 2 *
      (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) := by positivity
  have hceil : (K_pair n : ℝ) ≤ 2 * ((D_pair n : ℝ) + 1) ^ 2 *
      (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hinner_nonneg)
  have hprod : 2 * ((D_pair n : ℝ) + 1) ^ 2 *
      (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) ≤
      9016 * (Real.log (n : ℝ)) ^ 3 := by
    calc 2 * ((D_pair n : ℝ) + 1) ^ 2 *
          (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ))
        ≤ 2 * (14 * Real.log (n : ℝ)) ^ 2 * (23 * Real.log (n : ℝ)) := by gcongr
      _ = 9016 * (Real.log (n : ℝ)) ^ 3 := by ring
  have h1le : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
    have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
    nlinarith only [h1, sq_nonneg (Real.log (n : ℝ) - 1)]
  linarith only [hceil, hprod, h1le]

private noncomputable def B_pair (n : ℕ) : ℝ :=
  51 * (K_pair n : ℝ) * (n : ℝ) ^ ((22 : ℝ) / 25)

private lemma two_mul_B_pair_div_pow_300_le {n : ℕ} (hn : N0 ≤ n) :
    2 * (B_pair n / (n : ℝ)) ^ 300 + (n : ℝ) ^ (-(10 : ℤ)) ≤ (n : ℝ) ^ (-(6 : ℤ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  have hlogn : Real.log (n : ℝ) ≤ 130 * (n : ℝ) ^ ((1 : ℝ) / 350) := by
    have h1 := log_le_rpow_div_e_mul hn_pos (a := (1 : ℝ) / 350) (by norm_num)
    have he : (271 / 100 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hden : (1 : ℝ) / 130 ≤ Real.exp 1 * ((1 : ℝ) / 350) := by linarith
    have hdiv : (n : ℝ) ^ ((1 : ℝ) / 350) / (Real.exp 1 * ((1 : ℝ) / 350)) ≤
        (n : ℝ) ^ ((1 : ℝ) / 350) / ((1 : ℝ) / 130) := by
      gcongr
    rw [div_div_eq_mul_div, div_one] at hdiv
    linarith only [h1, hdiv]
  have h51K : 51 * (K_pair n : ℝ) ≤ (2 : ℝ) ^ 41 * (n : ℝ) ^ ((3 : ℝ) / 350) := by
    have hK := K_pair_le hn
    have hlog3 : (Real.log (n : ℝ)) ^ 3 ≤ (130 : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 350) := by
      calc (Real.log (n : ℝ)) ^ 3
          ≤ (130 * (n : ℝ) ^ ((1 : ℝ) / 350)) ^ 3 :=
            pow_le_pow_left₀ (Real.log_nonneg (by
              have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith)) hlogn 3
        _ = (130 : ℝ) ^ 3 * ((n : ℝ) ^ ((1 : ℝ) / 350)) ^ (3 : ℕ) := mul_pow _ _ 3
        _ = (130 : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 350) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 350)) 3,
              ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
    have hnum : (51 : ℝ) * 10000 * (130 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 41 := by norm_num
    calc 51 * (K_pair n : ℝ)
        ≤ 51 * (10000 * (Real.log (n : ℝ)) ^ 3) := by gcongr
      _ ≤ 51 * (10000 * ((130 : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 350))) := by gcongr
      _ = (51 * 10000 * (130 : ℝ) ^ 3) * (n : ℝ) ^ ((3 : ℝ) / 350) := by ring
      _ ≤ (2 : ℝ) ^ 41 * (n : ℝ) ^ ((3 : ℝ) / 350) := by gcongr
  have h2_41 : (2 : ℝ) ^ 41 ≤ (n : ℝ) ^ ((377 : ℝ) / 4200) := by
    have hn500 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 500) le_rfl
    calc (2 : ℝ) ^ 41
        = (2 : ℝ) ^ (41 : ℝ) := (Real.rpow_natCast 2 41).symm
      _ ≤ (2 : ℝ) ^ ((500 : ℝ) * ((377 : ℝ) / 4200)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (500 : ℕ)) ^ ((377 : ℝ) / 4200) := by
          rw [← Real.rpow_natCast 2 500, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (n : ℝ) ^ ((377 : ℝ) / 4200) :=
          Real.rpow_le_rpow (by positivity) hn500 (by norm_num)
  have hbase : B_pair n / (n : ℝ) ≤ (n : ℝ) ^ (-(13 : ℝ) / 600) := by
    unfold B_pair
    calc 51 * (K_pair n : ℝ) * (n : ℝ) ^ ((22 : ℝ) / 25) / (n : ℝ)
        ≤ ((2 : ℝ) ^ 41 * (n : ℝ) ^ ((3 : ℝ) / 350)) * (n : ℝ) ^ ((22 : ℝ) / 25) / (n : ℝ) := by
          gcongr
      _ ≤ ((n : ℝ) ^ ((377 : ℝ) / 4200) * (n : ℝ) ^ ((3 : ℝ) / 350)) *
            (n : ℝ) ^ ((22 : ℝ) / 25) / (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ (-(13 : ℝ) / 600) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ),
            ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; norm_num
  have hpow300 : (B_pair n / (n : ℝ)) ^ 300 ≤ (n : ℝ) ^ (-(13 : ℝ) / 2) := by
    have hB0 : 0 ≤ B_pair n / (n : ℝ) := by unfold B_pair; positivity
    calc (B_pair n / (n : ℝ)) ^ 300
        ≤ ((n : ℝ) ^ (-(13 : ℝ) / 600)) ^ (300 : ℕ) := pow_le_pow_left₀ hB0 hbase 300
      _ = (n : ℝ) ^ (-(13 : ℝ) / 2) := by
          rw [← Real.rpow_natCast _ 300, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
  have hhalf1 : 2 * (n : ℝ) ^ (-(13 : ℝ) / 2) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(6 : ℤ)) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hn4 : (16 : ℝ) ≤ (n : ℝ) := by
        have h1 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        linarith only [h1, two_pow_le_of_N0 hn (k := 4) (by norm_num)]
      calc (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hn4 (by norm_num)
    have hmul : (n : ℝ) ^ (-(13 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ (-(6 : ℤ)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_intCast]; norm_num
    have hpos : 0 < (n : ℝ) ^ (-(13 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    nlinarith only [h4, hmul, hpos]
  have hhalf2 : (n : ℝ) ^ (-(10 : ℤ)) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(6 : ℤ)) := by
    have hn4 : (2 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := by simpa using two_pow_le_of_N0 hn (k := 1) (by norm_num)
      have h2 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      calc (2 : ℝ) ≤ (n : ℝ) := h1
        _ ≤ (n : ℝ) ^ (4 : ℕ) := le_self_pow₀ h2 (by norm_num)
    have hmul : (n : ℝ) ^ (-(10 : ℤ)) * (n : ℝ) ^ (4 : ℕ) = (n : ℝ) ^ (-(6 : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hn_pos)]; norm_num
    have hpos : 0 < (n : ℝ) ^ (-(10 : ℤ)) := zpow_pos hn_pos _
    nlinarith only [hn4, hmul, hpos]
  linarith only [hpow300, hhalf1, hhalf2]

/-- Pair-merge predicate for a fixed pair `(x, y)` within `18 log₂ n`. -/
private noncomputable def pairMerges (n : ℕ) (x y : Fin n) (A : BinaryDFA n) : Prop :=
  ∃ w : List Bool, (w.length : ℝ) ≤ 18 * log2Real n ∧ applyWord A w x = applyWord A w y

/-- Global good event `E_global` for Theorem 7.1. -/
private noncomputable def globalGoodPair (n : ℕ) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  ¬ hasSmallClosedSet 4 A ∧
  midExpandEvent n A ∧
  largeExpandEvent n A ∧
  ((trapVertices A 4).card : ℝ) ≤ 40 * Real.log (n : ℝ) ∧
  goodPreimageEvent n (D_pair n) (K_pair n) A ∧
  ((Finset.univ \ denseBlueSyncSet A χ (d1Pair n)).card : ℝ) ≤
    2 * (n : ℝ) ^ ((47 : ℝ) / 25)

/-- Canonical stopping time `t*` for forward BFS from `{x, y}` reaching `≥ n / 20`. -/
private noncomputable def pairStopTime (n : ℕ) (x y : Fin n) (A : BinaryDFA n) : ℕ :=
  open Classical in
  if h : ∃ t ≤ Nat.floor ((37 / 5 : ℝ) * log2Real n),
      (1 / 20 : ℝ) * (n : ℝ) ≤ ((fwdBall A ({x, y} : Finset (Fin n)) t).card : ℝ) then
    Nat.find h
  else 0

/-- Fresh frontier `L* = W_{t*} \ W_{t* - 1}`. -/
private noncomputable def pairFrontier (n : ℕ) (x y : Fin n) (A : BinaryDFA n) : Finset (Fin n) :=
  fwdBall A ({x, y} : Finset (Fin n)) (pairStopTime n x y A) \
    fwdBall A ({x, y} : Finset (Fin n)) (pairStopTime n x y A - 1)

/-- Canonical length-`t*` word reaching `u` from `{x, y}`. -/
private noncomputable def pairWord (n : ℕ) (x y : Fin n) (A : BinaryDFA n) (u : Fin n) : List Bool :=
  open Classical in
  if h : ∃ w : List Bool, w.length = pairStopTime n x y A ∧
      (applyWord A w x = u ∨ applyWord A w y = u) then
    Classical.choose h
  else []

/-- Partner vertex `v_u` paired with `u` by `pairWord`. -/
private noncomputable def pairPartner (n : ℕ) (x y : Fin n) (A : BinaryDFA n) (u : Fin n) : Fin n :=
  if applyWord A (pairWord n x y A u) x = u then applyWord A (pairWord n x y A u) y
  else applyWord A (pairWord n x y A u) x

/-- Canonical 3-coloring independent set `I₀ ⊆ L*` for `u ↦ pairPartner u`. -/
private noncomputable def pairIndepSet (n : ℕ) (x y : Fin n) (A : BinaryDFA n) : Finset (Fin n) :=
  open Classical in
  if h : ∃ I : Finset (Fin n), I ⊆ pairFrontier n x y A ∧
      (pairFrontier n x y A).card ≤ 3 * I.card ∧
      ∀ u ∈ I, pairPartner n x y A u ∉ I then
    Classical.choose h
  else ∅

/-- Red independent set `I = I₀ ∩ R`. -/
private noncomputable def pairRedIndepSet (n : ℕ) (x y : Fin n) (A : BinaryDFA n)
    (χ : Fin n → Bool) : Finset (Fin n) :=
  (pairIndepSet n x y A).filter (fun u => χ u = false)

/-- Good dense-blue-sync vertices `V_good(A, χ)`. -/
private noncomputable def goodSyncVertices (n : ℕ) (A : BinaryDFA n) (χ : Fin n → Bool) :
    Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun z : Fin n =>
    ((Finset.univ.filter (fun z' : Fin n =>
      (z, z') ∉ denseBlueSyncSet A χ (d1Pair n))).card : ℝ) ≤
      50 * (n : ℝ) ^ ((22 : ℝ) / 25))

private lemma goodSyncVertices_of_agreesOffJ {n : ℕ} {J : Finset (Fin n)} {χ : Fin n → Bool}
    (hJred : ∀ u ∈ J, χ u = false) {A A' : BinaryDFA n} (h : agreesOffJ J A A') :
    goodSyncVertices n A χ = goodSyncVertices n A' χ := by
  unfold goodSyncVertices
  rw [denseBlueSyncSet_of_agreesOffJ hJred h (d1Pair n)]

private lemma card_compl_goodSyncVertices_le {n : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool)
    (hdense : ((Finset.univ \ denseBlueSyncSet A χ (d1Pair n)).card : ℝ) ≤
      2 * (n : ℝ) ^ ((47 : ℝ) / 25)) :
    ((Finset.univ \ goodSyncVertices n A χ).card : ℝ) ≤ (1 / 25 : ℝ) * (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h50_pos : (0 : ℝ) < 50 * (n : ℝ) ^ ((22 : ℝ) / 25) := by positivity
  let badDeg (z : Fin n) : ℕ :=
    (Finset.univ.filter (fun z' : Fin n => (z, z') ∉ denseBlueSyncSet A χ (d1Pair n))).card
  have hsum_eq : (∑ z : Fin n, badDeg z) = (Finset.univ \ denseBlueSyncSet A χ (d1Pair n)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ \ denseBlueSyncSet A χ (d1Pair n))
      (t := (Finset.univ : Finset (Fin n))) (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine Finset.card_bij (fun z' _ => (z, z')) ?_ ?_ ?_
    · intro z' hz'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hz' ⊢
      exact ⟨hz', trivial⟩
    · intro z₁ _ z₂ _ h; exact (Prod.mk.inj h).2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
      exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hp.2]; exact hp.1⟩,
        Prod.ext hp.2.symm rfl⟩
  have hmarkov : ((Finset.univ \ goodSyncVertices n A χ).card : ℝ) *
      (50 * (n : ℝ) ^ ((22 : ℝ) / 25)) ≤
      ((Finset.univ \ denseBlueSyncSet A χ (d1Pair n)).card : ℝ) := by
    calc ((Finset.univ \ goodSyncVertices n A χ).card : ℝ) * (50 * (n : ℝ) ^ ((22 : ℝ) / 25))
        = ∑ _z ∈ Finset.univ \ goodSyncVertices n A χ, 50 * (n : ℝ) ^ ((22 : ℝ) / 25) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Finset.univ \ goodSyncVertices n A χ, (badDeg z : ℝ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hz_not : z ∉ goodSyncVertices n A χ := (Finset.mem_sdiff.mp hz).2
          simp only [goodSyncVertices, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz_not
          exact le_of_lt hz_not
      _ ≤ ∑ z : Fin n, (badDeg z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ = ((Finset.univ \ denseBlueSyncSet A χ (d1Pair n)).card : ℝ) := by
          rw [← Nat.cast_sum, hsum_eq]
  have hle : ((Finset.univ \ goodSyncVertices n A χ).card : ℝ) *
      (50 * (n : ℝ) ^ ((22 : ℝ) / 25)) ≤ 2 * (n : ℝ) ^ ((47 : ℝ) / 25) :=
    le_trans hmarkov hdense
  rw [← le_div_iff₀ h50_pos] at hle
  refine le_trans hle (le_of_eq ?_)
  have hrpow : (n : ℝ) ^ ((47 : ℝ) / 25) = (n : ℝ) * (n : ℝ) ^ ((22 : ℝ) / 25) := by
    rw [← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num)]; norm_num
  rw [hrpow]
  have hpos22 : (n : ℝ) ^ ((22 : ℝ) / 25) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
  field_simp
  ring

/-- `G^{(-J)}`-invariance of `pairStopTime`, `pairFrontier`, `applyWord` up to `t*`,
`pairWord`, `pairPartner`, and `pairIndepSet` whenever `J ⊆ pairFrontier` and `1 ≤ t*`. -/
private lemma pair_data_of_agreesOffJ {n : ℕ} {x y : Fin n} {J : Finset (Fin n)}
    {A A' : BinaryDFA n} (h : agreesOffJ J A A')
    (ht1 : 1 ≤ pairStopTime n x y A) (hJL : J ⊆ pairFrontier n x y A) :
    pairStopTime n x y A = pairStopTime n x y A' ∧
    pairFrontier n x y A = pairFrontier n x y A' ∧
    (∀ s ∈ ({x, y} : Finset (Fin n)), ∀ w : List Bool, w.length ≤ pairStopTime n x y A →
      applyWord A w s = applyWord A' w s) ∧
    pairWord n x y A = pairWord n x y A' ∧
    pairPartner n x y A = pairPartner n x y A' ∧
    pairIndepSet n x y A = pairIndepSet n x y A' := by
  classical
  set tStar := pairStopTime n x y A with htStar_def
  have hdisj : ∀ t < tStar, Disjoint J (fwdBall A ({x, y} : Finset (Fin n)) t) := by
    intro t ht
    rw [Finset.disjoint_left]
    intro u huJ huB
    have huF := Finset.mem_sdiff.mp (hJL huJ)
    exact huF.2 (fwdBall_mono A {x, y} (by omega) huB)
  have hball : ∀ t ≤ tStar,
      fwdBall A ({x, y} : Finset (Fin n)) t = fwdBall A' ({x, y} : Finset (Fin n)) t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have ht' : t < tStar := by omega
      have hprev := ih (by omega)
      simp only [fwdBall, ← hprev]
      congr 1
      have hdisjt := hdisj t ht'
      ext z
      simp only [outNeighborhood, Finset.mem_union, Finset.mem_image]
      have hAg : ∀ c : Bool, ∀ v ∈ fwdBall A {x, y} t, A c v = A' c v := fun c v hv =>
        h c v (Or.inr fun hvJ => Finset.disjoint_left.mp hdisjt hvJ hv)
      constructor
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact Or.inl ⟨v, hv, (hAg false v hv).symm⟩
        · exact Or.inr ⟨v, hv, (hAg true v hv).symm⟩
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact Or.inl ⟨v, hv, hAg false v hv⟩
        · exact Or.inr ⟨v, hv, hAg true v hv⟩
  have htStar_eq : tStar = pairStopTime n x y A' := by
    have hexA : ∃ t ≤ Nat.floor ((37 / 5 : ℝ) * log2Real n),
        (1 / 20 : ℝ) * (n : ℝ) ≤ ((fwdBall A ({x, y} : Finset (Fin n)) t).card : ℝ) := by
      by_contra hno
      have : tStar = 0 := by simp only [htStar_def, pairStopTime, hno, ↓reduceDIte]
      omega
    have htStar_find : tStar = Nat.find hexA := by simp only [htStar_def, pairStopTime, hexA, ↓reduceDIte]
    have htStar_spec := Nat.find_spec hexA
    rw [← htStar_find] at htStar_spec
    have hexA' : ∃ t ≤ Nat.floor ((37 / 5 : ℝ) * log2Real n),
        (1 / 20 : ℝ) * (n : ℝ) ≤ ((fwdBall A' ({x, y} : Finset (Fin n)) t).card : ℝ) :=
      ⟨tStar, htStar_spec.1, by rw [← hball tStar le_rfl]; exact htStar_spec.2⟩
    have htA'_find : pairStopTime n x y A' = Nat.find hexA' := by
      simp only [pairStopTime, hexA', ↓reduceDIte]
    rw [htA'_find]
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hsp := Nat.find_spec hexA'
      have hmin := Nat.find_min hexA (by rw [← htStar_find]; exact hlt)
      apply hmin
      exact ⟨hsp.1, by rw [hball (Nat.find hexA') (le_of_lt hlt)]; exact hsp.2⟩
    · exact Nat.find_min' hexA' ⟨htStar_spec.1, by rw [← hball tStar le_rfl]; exact htStar_spec.2⟩
  have hfront_eq : pairFrontier n x y A = pairFrontier n x y A' := by
    unfold pairFrontier
    rw [← htStar_eq, hball tStar le_rfl, hball (tStar - 1) (Nat.sub_le _ _)]
  have happly : ∀ s ∈ ({x, y} : Finset (Fin n)), ∀ w : List Bool, w.length ≤ tStar →
      applyWord A w s = applyWord A' w s := by
    intro s hs w hw
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton ws c ih =>
      rw [List.length_append, List.length_singleton] at hw
      have hws := ih (by omega)
      rw [applyWord_append, applyWord_append, hws, applyWord_cons, applyWord_cons,
        applyWord_nil, applyWord_nil]
      have hmem : applyWord A ws s ∈ fwdBall A {x, y} ws.length :=
        (mem_fwdBall_iff A {x, y} ws.length _).mpr ⟨s, hs, ws, le_rfl, rfl⟩
      rw [← hws]
      exact h c _ (Or.inr fun hJ => Finset.disjoint_left.mp (hdisj ws.length (by omega)) hJ hmem)
  have hword_eq : pairWord n x y A = pairWord n x y A' := by
    funext u
    unfold pairWord
    have hpred : (fun w : List Bool => w.length = pairStopTime n x y A ∧
          (applyWord A w x = u ∨ applyWord A w y = u)) =
        (fun w : List Bool => w.length = pairStopTime n x y A' ∧
          (applyWord A' w x = u ∨ applyWord A' w y = u)) := by
      funext w
      apply propext
      rw [← htStar_eq]
      constructor
      · rintro ⟨hlen, hxy⟩
        refine ⟨hlen, ?_⟩
        rw [← happly x (by simp) w (le_of_eq hlen), ← happly y (by simp) w (le_of_eq hlen)]
        exact hxy
      · rintro ⟨hlen, hxy⟩
        refine ⟨hlen, ?_⟩
        rw [happly x (by simp) w (le_of_eq hlen), happly y (by simp) w (le_of_eq hlen)]
        exact hxy
    simp only [hpred]
  have hpart_eq : pairPartner n x y A = pairPartner n x y A' := by
    funext u
    unfold pairPartner
    rw [← hword_eq]
    by_cases hw : (pairWord n x y A u).length ≤ tStar
    · rw [happly x (by simp) _ hw, happly y (by simp) _ hw]
    · exfalso
      apply hw
      unfold pairWord
      split_ifs with hex
      · exact le_of_eq (Classical.choose_spec hex).1
      · simp
  have hindep_eq : pairIndepSet n x y A = pairIndepSet n x y A' := by
    unfold pairIndepSet
    rw [hfront_eq, hpart_eq]
  exact ⟨htStar_eq, hfront_eq, happly, hword_eq, hpart_eq, hindep_eq⟩

private lemma pairIndepSet_subset_frontier {n : ℕ} (x y : Fin n) (A : BinaryDFA n) :
    pairIndepSet n x y A ⊆ pairFrontier n x y A := by
  classical
  unfold pairIndepSet
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact Finset.empty_subset _

private lemma pairIndepSet_indep {n : ℕ} (x y : Fin n) (A : BinaryDFA n) {u : Fin n}
    (hu : u ∈ pairIndepSet n x y A) : pairPartner n x y A u ∉ pairIndepSet n x y A := by
  classical
  unfold pairIndepSet at hu ⊢
  by_cases h : ∃ I : Finset (Fin n), I ⊆ pairFrontier n x y A ∧
      (pairFrontier n x y A).card ≤ 3 * I.card ∧
      ∀ u ∈ I, pairPartner n x y A u ∉ I
  · simp only [h, ↓reduceDIte] at hu ⊢
    exact (Classical.choose_spec h).2.2 u hu
  · simp only [h, ↓reduceDIte] at hu
    exact absurd hu (Finset.notMem_empty _)

private lemma pairRedIndepSet_of_agreesOffJ {n : ℕ} {x y : Fin n} {J : Finset (Fin n)}
    (hJne : J.Nonempty) {A A' : BinaryDFA n} (χ : Fin n → Bool) (h : agreesOffJ J A A') :
    (J ⊆ pairRedIndepSet n x y A χ ↔ J ⊆ pairRedIndepSet n x y A' χ) ∧
    (J ⊆ pairRedIndepSet n x y A χ →
      pairStopTime n x y A = pairStopTime n x y A' ∧
      pairWord n x y A = pairWord n x y A' ∧
      pairPartner n x y A = pairPartner n x y A' ∧
      pairIndepSet n x y A = pairIndepSet n x y A' ∧
      pairRedIndepSet n x y A χ = pairRedIndepSet n x y A' χ) := by
  have hsymm : agreesOffJ J A' A := fun c v hcv => (h c v hcv).symm
  have hfwd : ∀ (B B' : BinaryDFA n), agreesOffJ J B B' → J ⊆ pairRedIndepSet n x y B χ →
      pairStopTime n x y B = pairStopTime n x y B' ∧
      pairWord n x y B = pairWord n x y B' ∧
      pairPartner n x y B = pairPartner n x y B' ∧
      pairIndepSet n x y B = pairIndepSet n x y B' ∧
      pairRedIndepSet n x y B χ = pairRedIndepSet n x y B' χ := by
    intro B B' hBB' hJsub
    have hJind : J ⊆ pairIndepSet n x y B := hJsub.trans (Finset.filter_subset _ _)
    have hJL : J ⊆ pairFrontier n x y B := hJind.trans (pairIndepSet_subset_frontier x y B)
    have ht1 : 1 ≤ pairStopTime n x y B := by
      by_contra h0
      have ht0 : pairStopTime n x y B = 0 := by omega
      obtain ⟨u, huJ⟩ := hJne
      have huF := hJL huJ
      simp [pairFrontier, ht0] at huF
    have hdata := pair_data_of_agreesOffJ hBB' ht1 hJL
    refine ⟨hdata.1, hdata.2.2.2.1, hdata.2.2.2.2.1, hdata.2.2.2.2.2, ?_⟩
    unfold pairRedIndepSet
    rw [hdata.2.2.2.2.2]
  constructor
  · constructor
    · intro hJ; rw [← (hfwd A A' h hJ).2.2.2.2]; exact hJ
    · intro hJ; rw [← (hfwd A' A hsymm hJ).2.2.2.2]; exact hJ
  · exact hfwd A A' h

/-- Existence of a `J`-avoiding path of length `≤ ⌊8 log₂ n⌋` from `A true (pairPartner u)` to
`V_good(A, χ)`. -/
private noncomputable def hasGoodPathJ (n : ℕ) (x y : Fin n) (J : Finset (Fin n))
    (A : BinaryDFA n) (χ : Fin n → Bool) (u : Fin n) : Prop :=
  ∃ p : List Bool, p.length ≤ Nat.floor (8 * log2Real n) ∧
    avoidsBEdges A J p (A true (pairPartner n x y A u)) ∧
    applyWord A p (A true (pairPartner n x y A u)) ∈ goodSyncVertices n A χ

/-- Canonical chosen `J`-avoiding path `p_u` for `u`. -/
private noncomputable def chosenPathJ (n : ℕ) (x y : Fin n) (J : Finset (Fin n))
    (A : BinaryDFA n) (χ : Fin n → Bool) (u : Fin n) : List Bool :=
  open Classical in
  if h : hasGoodPathJ n x y J A χ u then Classical.choose h else []

/-- Bad target set `Bad_J(A, χ, u)` for `A true u`. -/
private noncomputable def badTargetJ (n : ℕ) (x y : Fin n) (J : Finset (Fin n))
    (A : BinaryDFA n) (χ : Fin n → Bool) (u : Fin n) : Finset (Fin n) :=
  open Classical in
  if J ⊆ pairRedIndepSet n x y A χ ∧ goodPreimageOffJ n (D_pair n) (K_pair n) J A ∧
      hasGoodPathJ n x y J A χ u then
    let p := chosenPathJ n x y J A χ u
    let z := applyWord A p (A true (pairPartner n x y A u))
    Finset.univ.filter (fun q : Fin n =>
      ¬ avoidsBEdges A J p q ∨ (z, applyWord A p q) ∉ denseBlueSyncSet A χ (d1Pair n))
  else ∅

/-- `G^{(-J)}`-invariance of `hasGoodPathJ`, `chosenPathJ`, and `badTargetJ`. -/
private lemma path_and_badTargetJ_of_agreesOffJ {n : ℕ} {x y : Fin n} {J : Finset (Fin n)}
    (hJne : J.Nonempty) {A A' : BinaryDFA n} (χ : Fin n → Bool) (h : agreesOffJ J A A')
    {u : Fin n} (huJ : u ∈ J) :
    (J ⊆ pairRedIndepSet n x y A χ →
      (hasGoodPathJ n x y J A χ u ↔ hasGoodPathJ n x y J A' χ u) ∧
      chosenPathJ n x y J A χ u = chosenPathJ n x y J A' χ u) ∧
    badTargetJ n x y J A χ u = badTargetJ n x y J A' χ u := by
  classical
  have hred := pairRedIndepSet_of_agreesOffJ (x := x) (y := y) hJne χ h
  have hpart_and_path : J ⊆ pairRedIndepSet n x y A χ →
      (hasGoodPathJ n x y J A χ u ↔ hasGoodPathJ n x y J A' χ u) ∧
      chosenPathJ n x y J A χ u = chosenPathJ n x y J A' χ u ∧
      A true (pairPartner n x y A u) = A' true (pairPartner n x y A' u) ∧
      (∀ v ∈ J, χ v = false) := by
    intro hJsub
    have hdata := hred.2 hJsub
    have hJred : ∀ v ∈ J, χ v = false := fun v hv =>
      (Finset.mem_filter.mp (hJsub hv)).2
    have hvu_not_J : pairPartner n x y A u ∉ J := fun hmem =>
      pairIndepSet_indep x y A (Finset.mem_filter.mp (hJsub huJ)).1
        (Finset.mem_filter.mp (hJsub hmem)).1
    have hAv : A true (pairPartner n x y A u) = A' true (pairPartner n x y A' u) := by
      rw [← hdata.2.2.1]
      exact h true _ (Or.inr hvu_not_J)
    have hVgood : goodSyncVertices n A χ = goodSyncVertices n A' χ :=
      goodSyncVertices_of_agreesOffJ hJred h
    have hpred : (fun p : List Bool => p.length ≤ Nat.floor (8 * log2Real n) ∧
          avoidsBEdges A J p (A true (pairPartner n x y A u)) ∧
          applyWord A p (A true (pairPartner n x y A u)) ∈ goodSyncVertices n A χ) =
        (fun p : List Bool => p.length ≤ Nat.floor (8 * log2Real n) ∧
          avoidsBEdges A' J p (A' true (pairPartner n x y A' u)) ∧
          applyWord A' p (A' true (pairPartner n x y A' u)) ∈ goodSyncVertices n A' χ) := by
      funext p
      apply propext
      rw [← hAv, ← hVgood]
      have hp := avoidsBEdges_and_applyWord_of_agreesOffJ h p (A true (pairPartner n x y A u))
      exact ⟨fun ⟨hl, hav, hm⟩ => ⟨hl, hp.1.mp hav, by rwa [← hp.2 hav]⟩,
        fun ⟨hl, hav, hm⟩ => ⟨hl, hp.1.mpr hav, by rwa [hp.2 (hp.1.mpr hav)]⟩⟩
    have hhas : hasGoodPathJ n x y J A χ u ↔ hasGoodPathJ n x y J A' χ u := by
      unfold hasGoodPathJ
      simp only [hpred]
    have hch : chosenPathJ n x y J A χ u = chosenPathJ n x y J A' χ u := by
      unfold chosenPathJ hasGoodPathJ
      simp only [hpred]
    exact ⟨hhas, hch, hAv, hJred⟩
  refine ⟨fun hJ => ⟨(hpart_and_path hJ).1, (hpart_and_path hJ).2.1⟩, ?_⟩
  unfold badTargetJ
  by_cases hJ : J ⊆ pairRedIndepSet n x y A χ
  · have hJ' : J ⊆ pairRedIndepSet n x y A' χ := hred.1.mp hJ
    obtain ⟨hhas, hch, hAv, hJred⟩ := hpart_and_path hJ
    have hpre : goodPreimageOffJ n (D_pair n) (K_pair n) J A ↔
        goodPreimageOffJ n (D_pair n) (K_pair n) J A' :=
      goodPreimageOffJ_of_agreesOffJ h
    have hcond : (J ⊆ pairRedIndepSet n x y A χ ∧ goodPreimageOffJ n (D_pair n) (K_pair n) J A ∧
          hasGoodPathJ n x y J A χ u) ↔
        (J ⊆ pairRedIndepSet n x y A' χ ∧ goodPreimageOffJ n (D_pair n) (K_pair n) J A' ∧
          hasGoodPathJ n x y J A' χ u) :=
      ⟨fun ⟨_, b, c⟩ => ⟨hJ', hpre.mp b, hhas.mp c⟩,
       fun ⟨_, b, c⟩ => ⟨hJ, hpre.mpr b, hhas.mpr c⟩⟩
    by_cases hc : J ⊆ pairRedIndepSet n x y A χ ∧ goodPreimageOffJ n (D_pair n) (K_pair n) J A ∧
        hasGoodPathJ n x y J A χ u
    · have hc' := hcond.mp hc
      rw [ite_eq_left_iff.mpr (fun h => absurd hc h), ite_eq_left_iff.mpr (fun h => absurd hc' h)]
      have hp_eq : chosenPathJ n x y J A χ u = chosenPathJ n x y J A' χ u := hch
      have hp_av : avoidsBEdges A J (chosenPathJ n x y J A χ u) (A true (pairPartner n x y A u)) := by
        have hchA : chosenPathJ n x y J A χ u = Classical.choose hc.2.2 := by
          simp only [chosenPathJ, hc.2.2, ↓reduceDIte]
        rw [hchA]
        exact (Classical.choose_spec hc.2.2).2.1
      have hz_eq : applyWord A (chosenPathJ n x y J A χ u) (A true (pairPartner n x y A u)) =
          applyWord A' (chosenPathJ n x y J A' χ u) (A' true (pairPartner n x y A' u)) := by
        rw [← hp_eq, ← hAv]
        exact (avoidsBEdges_and_applyWord_of_agreesOffJ h _ _).2 hp_av
      dsimp only
      rw [hz_eq, ← hp_eq, denseBlueSyncSet_of_agreesOffJ hJred h (d1Pair n)]
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hq := avoidsBEdges_and_applyWord_of_agreesOffJ h (chosenPathJ n x y J A χ u) q
      by_cases hav : avoidsBEdges A J (chosenPathJ n x y J A χ u) q
      · have hav' := hq.1.mp hav
        simp only [hav, hav', not_true_eq_false, false_or, hq.2 hav]
      · have hav' : ¬ avoidsBEdges A' J (chosenPathJ n x y J A χ u) q := fun h' => hav (hq.1.mpr h')
        simp only [hav, hav', not_false_eq_true, true_or]
    · have hc' : ¬ (J ⊆ pairRedIndepSet n x y A' χ ∧ goodPreimageOffJ n (D_pair n) (K_pair n) J A' ∧
          hasGoodPathJ n x y J A' χ u) := fun h' => hc (hcond.mpr h')
      rw [ite_eq_right_iff.mpr (fun h => absurd h hc), ite_eq_right_iff.mpr (fun h => absurd h hc')]
  · have hJ' : ¬ J ⊆ pairRedIndepSet n x y A' χ := fun h' => hJ (hred.1.mpr h')
    rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hJ), ite_eq_right_iff.mpr (fun h => absurd h.1 hJ')]

/-- Splitting `¬ avoidsBEdges A J p q` by the first hitting index `k < p.length`. -/
private lemma not_avoidsBEdges_exists_first {n : ℕ} (A : BinaryDFA n) (J : Finset (Fin n))
    (p : List Bool) (q : Fin n) (h : ¬ avoidsBEdges A J p q) :
    ∃ k < p.length, avoidsBEdges A J (p.take k) q ∧ applyWord A (p.take k) q ∈ J := by
  induction p generalizing q with
  | nil => exact absurd trivial h
  | cons c ws ih =>
    simp only [avoidsBEdges, not_and] at h
    by_cases hq : c = true → q ∉ J
    · obtain ⟨k, hk, hav, hmem⟩ := ih (A c q) (h hq)
      refine ⟨k + 1, by simp; omega, ?_, ?_⟩
      · simp only [List.take_succ_cons, avoidsBEdges]; exact ⟨hq, hav⟩
      · simp only [List.take_succ_cons, applyWord_cons]; exact hmem
    · push Not at hq
      exact ⟨0, by simp, trivial, hq.2⟩

/-- Cardinality bound on `badTargetJ`: `|Bad_J(A, χ, u)| ≤ B_pair n` for `|J| = 300`. -/
private lemma card_badTargetJ_le {n : ℕ} (hn : N0 ≤ n) (x y : Fin n) {J : Finset (Fin n)}
    (hJcard : J.card = 300) (A : BinaryDFA n) (χ : Fin n → Bool) (u : Fin n) :
    ((badTargetJ n x y J A χ u).card : ℝ) ≤ B_pair n := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  have hB0 : 0 ≤ B_pair n := by unfold B_pair; positivity
  unfold badTargetJ
  split_ifs with hc
  · rcases hc with ⟨_, hpre, hhas⟩
    set p := chosenPathJ n x y J A χ u with hp_def
    set z := applyWord A p (A true (pairPartner n x y A u)) with hz_def
    have hp_spec : p.length ≤ Nat.floor (8 * log2Real n) ∧
        avoidsBEdges A J p (A true (pairPartner n x y A u)) ∧
        z ∈ goodSyncVertices n A χ := by
      have : p = Classical.choose hhas := by simp [hp_def, chosenPathJ, hhas]
      rw [hz_def, this]
      exact Classical.choose_spec hhas
    have hp_le_D : p.length ≤ D_pair n := by
      have h1 : (p.length : ℝ) ≤ 8 * log2Real n :=
        le_trans (by exact_mod_cast hp_spec.1) (Nat.floor_le (by
          have := log2Real_ge_500 hn; linarith))
      have h2 : (8 : ℝ) * log2Real n ≤ 9 * log2Real n := by
        have := log2Real_ge_500 hn; linarith
      exact Nat.le_ceil _ |> fun hc => by
        have : (p.length : ℝ) ≤ (D_pair n : ℝ) := le_trans (le_trans h1 h2) hc
        exact_mod_cast this
    have hK1 : 1 ≤ K_pair n := K_pair_pos hn
    -- Split into `S1` (`¬ avoidsBEdges`) and `S2` (`avoidsBEdges ∧ (z, applyWord A p q) ∉ S_dense`).
    let S1 : Finset (Fin n) := Finset.univ.filter (fun q => ¬ avoidsBEdges A J p q)
    let S2 : Finset (Fin n) := Finset.univ.filter (fun q =>
      avoidsBEdges A J p q ∧ (z, applyWord A p q) ∉ denseBlueSyncSet A χ (d1Pair n))
    have hsub12 : Finset.univ.filter (fun q : Fin n =>
        ¬ avoidsBEdges A J p q ∨ (z, applyWord A p q) ∉ denseBlueSyncSet A χ (d1Pair n)) ⊆
        S1 ∪ S2 := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      by_cases hav : avoidsBEdges A J p q
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hav, hq.resolve_left (not_not.mpr hav)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩)
    -- Bound `|S1| ≤ 300 * (p.length + 1) * K_pair n`.
    have hS1_le : S1.card ≤ 300 * (p.length + 1) * K_pair n := by
      have hS1_sub : S1 ⊆ J ∪ (Finset.Ico 1 p.length).biUnion (fun k =>
          J.biUnion (fun j => preimageOffJ A J (p.take k) j)) := by
        intro q hq
        have hnot := (Finset.mem_filter.mp hq).2
        obtain ⟨k, hk, hav, hmem⟩ := not_avoidsBEdges_exists_first A J p q hnot
        by_cases hk0 : k = 0
        · subst hk0; exact Finset.mem_union_left _ (by simpa using hmem)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨by omega, hk⟩,
            Finset.mem_biUnion.mpr ⟨applyWord A (p.take k) q, hmem,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, rfl⟩⟩⟩)
      calc S1.card
          ≤ (J ∪ (Finset.Ico 1 p.length).biUnion (fun k =>
              J.biUnion (fun j => preimageOffJ A J (p.take k) j))).card :=
            Finset.card_le_card hS1_sub
        _ ≤ J.card + ((Finset.Ico 1 p.length).biUnion (fun k =>
              J.biUnion (fun j => preimageOffJ A J (p.take k) j))).card :=
            Finset.card_union_le _ _
        _ ≤ J.card + ∑ k ∈ Finset.Ico 1 p.length,
              (J.biUnion (fun j => preimageOffJ A J (p.take k) j)).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ J.card + ∑ k ∈ Finset.Ico 1 p.length,
              ∑ j ∈ J, (preimageOffJ A J (p.take k) j).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le) _
        _ ≤ J.card + ∑ k ∈ Finset.Ico 1 p.length, ∑ _j ∈ J, K_pair n := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j _ => ?_) _
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hklt : k < p.length := (Finset.mem_Ico.mp hk).2
            have hlen : (p.take k).length = k := List.length_take_of_le (le_of_lt hklt)
            exact hpre j (p.take k) (by omega) (by omega)
        _ = 300 + (p.length - 1) * (300 * K_pair n) := by
            simp [hJcard, Nat.card_Ico, smul_eq_mul]
        _ ≤ 300 * (p.length + 1) * K_pair n := by
            have h1 : 300 ≤ 300 * K_pair n := Nat.le_mul_of_pos_right 300 hK1
            have h2 : p.length - 1 ≤ p.length := Nat.sub_le _ _
            nlinarith
    -- Bound `|S2| ≤ 50 * K_pair n * n^{22/25}`.
    have hS2_le : (S2.card : ℝ) ≤ 50 * (K_pair n : ℝ) * (n : ℝ) ^ ((22 : ℝ) / 25) := by
      let Zbad : Finset (Fin n) :=
        Finset.univ.filter (fun z' => (z, z') ∉ denseBlueSyncSet A χ (d1Pair n))
      have hZbad : (Zbad.card : ℝ) ≤ 50 * (n : ℝ) ^ ((22 : ℝ) / 25) :=
        (Finset.mem_filter.mp hp_spec.2.2).2
      by_cases hp0 : p.length = 0
      · have hpnil : p = [] := List.length_eq_zero_iff.mp hp0
        have hsubZ : S2 ⊆ Zbad := by
          intro q hq
          have hq' := (Finset.mem_filter.mp hq).2.2
          rw [hpnil, applyWord_nil] at hq'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩
        have h1 : (S2.card : ℝ) ≤ (Zbad.card : ℝ) := by exact_mod_cast Finset.card_le_card hsubZ
        have hK1R : (1 : ℝ) ≤ (K_pair n : ℝ) := by exact_mod_cast hK1
        have hpos : 0 ≤ 50 * (n : ℝ) ^ ((22 : ℝ) / 25) := by positivity
        nlinarith only [h1, hZbad, hK1R, hpos]
      · have hS2_sub : S2 ⊆ Zbad.biUnion (fun z' => preimageOffJ A J p z') := by
          intro q hq
          rcases (Finset.mem_filter.mp hq).2 with ⟨hav, hnot⟩
          exact Finset.mem_biUnion.mpr ⟨applyWord A p q,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, rfl⟩⟩
        have hcard : S2.card ≤ Zbad.card * K_pair n := by
          calc S2.card
              ≤ (Zbad.biUnion (fun z' => preimageOffJ A J p z')).card := Finset.card_le_card hS2_sub
            _ ≤ ∑ z' ∈ Zbad, (preimageOffJ A J p z').card := Finset.card_biUnion_le
            _ ≤ ∑ _z' ∈ Zbad, K_pair n := Finset.sum_le_sum fun z' _ => hpre z' p (by omega) hp_le_D
            _ = Zbad.card * K_pair n := by rw [Finset.sum_const, smul_eq_mul]
        calc (S2.card : ℝ) ≤ (Zbad.card : ℝ) * (K_pair n : ℝ) := by exact_mod_cast hcard
          _ ≤ (50 * (n : ℝ) ^ ((22 : ℝ) / 25)) * (K_pair n : ℝ) := by gcongr
          _ = 50 * (K_pair n : ℝ) * (n : ℝ) ^ ((22 : ℝ) / 25) := by ring
    -- Bound `300 * (p.length + 1) ≤ n^{22/25}`.
    have hS1_small : (300 * (p.length + 1) : ℝ) ≤ (n : ℝ) ^ ((22 : ℝ) / 25) := by
      have hpR : (p.length : ℝ) ≤ 8 * log2Real n :=
        le_trans (by exact_mod_cast hp_spec.1) (Nat.floor_le (by
          have := log2Real_ge_500 hn; linarith))
      have hlog2 : log2Real n ≤ 2 * Real.log (n : ℝ) := by
        unfold log2Real
        have hgt : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hpos : 0 < Real.log 2 := by linarith
        rw [div_le_iff₀ hpos]
        have hln : 0 ≤ Real.log (n : ℝ) := by have := log_ge_346 hn; linarith
        nlinarith only [hgt, hln]
      have hlogn : Real.log (n : ℝ) ≤ 25 * (n : ℝ) ^ ((1 : ℝ) / 25) := by
        have h1 := log_le_rpow_div_pos hn_pos (a := (1 : ℝ) / 25) (by norm_num)
        linarith
      have h25 : (1000000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 25) ≤ (n : ℝ) ^ ((22 : ℝ) / 25) := by
        have hpow : (1000000 : ℝ) ≤ (n : ℝ) ^ ((21 : ℝ) / 25) := by
          have hn500 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 500) le_rfl
          calc (1000000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
            _ ≤ (2 : ℝ) ^ (420 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ = ((2 : ℝ) ^ (500 : ℕ)) ^ ((21 : ℝ) / 25) := by
                rw [← Real.rpow_natCast 2 500, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast 2 420]; norm_num
            _ ≤ (n : ℝ) ^ ((21 : ℝ) / 25) := Real.rpow_le_rpow (by positivity) hn500 (by norm_num)
        have hmul : (n : ℝ) ^ ((21 : ℝ) / 25) * (n : ℝ) ^ ((1 : ℝ) / 25) =
            (n : ℝ) ^ ((22 : ℝ) / 25) := by rw [← Real.rpow_add hn_pos]; norm_num
        rw [← hmul]
        gcongr
      have hpos1 : 0 < (n : ℝ) ^ ((1 : ℝ) / 25) := Real.rpow_pos_of_pos hn_pos _
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 25) :=
        Real.one_le_rpow (by have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith) (by norm_num)
      linarith only [hpR, hlog2, hlogn, h25, hpos1, hge1]
    have hcard_total : ((Finset.univ.filter (fun q : Fin n =>
        ¬ avoidsBEdges A J p q ∨ (z, applyWord A p q) ∉ denseBlueSyncSet A χ (d1Pair n))).card : ℝ) ≤
        (S1.card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub12).trans (Finset.card_union_le S1 S2)
    have hS1R : (S1.card : ℝ) ≤ (K_pair n : ℝ) * (n : ℝ) ^ ((22 : ℝ) / 25) := by
      have h1 : (S1.card : ℝ) ≤ (300 * ((p.length : ℝ) + 1)) * (K_pair n : ℝ) := by
        exact_mod_cast hS1_le
      calc (S1.card : ℝ) ≤ (300 * ((p.length : ℝ) + 1)) * (K_pair n : ℝ) := h1
        _ ≤ (n : ℝ) ^ ((22 : ℝ) / 25) * (K_pair n : ℝ) := by gcongr
        _ = (K_pair n : ℝ) * (n : ℝ) ^ ((22 : ℝ) / 25) := by ring
    unfold B_pair
    linarith only [hcard_total, hS1R, hS2_le]
  · simp only [Finset.card_empty, Nat.cast_zero]; exact hB0

private noncomputable def M_min_pair (n : ℕ) : ℝ :=
  (3 / 4000 : ℝ) * (n : ℝ) ^ ((17 : ℝ) / 20)

private lemma M_min_pair_ge_pow400 {n : ℕ} (hn : N0 ≤ n) : (2 : ℝ) ^ (400 : ℕ) ≤ M_min_pair n := by
  have hn500 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 500) le_rfl
  have hn17 : (2 : ℝ) ^ (425 : ℕ) ≤ (n : ℝ) ^ ((17 : ℝ) / 20) := by
    calc (2 : ℝ) ^ (425 : ℕ) = ((2 : ℝ) ^ (500 : ℕ)) ^ ((17 : ℝ) / 20) := by
          rw [← Real.rpow_natCast 2 500, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast 2 425]; norm_num
      _ ≤ (n : ℝ) ^ ((17 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) hn500 (by norm_num)
  have h25 : (1 : ℝ) ≤ (3 / 4000 : ℝ) * (2 : ℝ) ^ (25 : ℕ) := by norm_num
  unfold M_min_pair
  calc (2 : ℝ) ^ (400 : ℕ)
      = (2 : ℝ) ^ (400 : ℕ) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (400 : ℕ) * ((3 / 4000 : ℝ) * (2 : ℝ) ^ (25 : ℕ)) := by gcongr
    _ = (3 / 4000 : ℝ) * (2 : ℝ) ^ (425 : ℕ) := by
        rw [show (425 : ℕ) = 400 + 25 by norm_num, pow_add]; ring
    _ ≤ (3 / 4000 : ℝ) * (n : ℝ) ^ ((17 : ℝ) / 20) := by gcongr

/-- Step 1 of fixed-pair bound: on `E_global ∧ ¬ pairMerges x y`, `|pairIndepSet| ≥ (3/2000) * n`. -/
private lemma card_pairIndepSet_ge {n : ℕ} (hn : N0 ≤ n) (x y : Fin n) (hxy : x ≠ y)
    (A : BinaryDFA n) (χ : Fin n → Bool)
    (hglob : globalGoodPair n A χ) (hnotM : ¬ pairMerges n x y A) :
    (3 / 2000 : ℝ) * (n : ℝ) ≤ ((pairIndepSet n x y A).card : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  have hlog2 : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  rcases hglob with ⟨hclosed, hmid, hlarge, _, _, _⟩
  have hS2 : 2 ≤ ({x, y} : Finset (Fin n)).card := by rw [Finset.card_pair hxy]
  have hreach := fwdBall_reaches_ge_005 hn A hclosed hmid hlarge hS2
  have hex : ∃ t ≤ Nat.floor ((37 / 5 : ℝ) * log2Real n),
      (1 / 20 : ℝ) * (n : ℝ) ≤ ((fwdBall A ({x, y} : Finset (Fin n)) t).card : ℝ) :=
    ⟨Nat.floor ((37 / 5 : ℝ) * log2Real n), le_rfl, hreach⟩
  have htStar_eq : pairStopTime n x y A = Nat.find hex := by
    simp only [pairStopTime, hex, ↓reduceDIte]
  have htStar_spec := Nat.find_spec hex
  rw [← htStar_eq] at htStar_spec
  have htStar_ge1 : 1 ≤ pairStopTime n x y A := by
    by_contra h0'
    have ht0 : pairStopTime n x y A = 0 := by omega
    have hcard0 : ((fwdBall A ({x, y} : Finset (Fin n)) 0).card : ℝ) = 2 := by
      simp [fwdBall, Finset.card_pair hxy]
    rw [ht0, hcard0] at htStar_spec
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by
      have h1 : (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
      linarith only [h1, two_pow_le_of_N0 hn (k := 7) (by norm_num)]
    linarith only [htStar_spec.2, hn100]
  have hprev_lt : ((fwdBall A ({x, y} : Finset (Fin n)) (pairStopTime n x y A - 1)).card : ℝ) <
      (1 / 20 : ℝ) * (n : ℝ) := by
    have hmin := Nat.find_min hex (m := pairStopTime n x y A - 1) (by omega)
    push Not at hmin
    exact hmin (by omega)
  -- Frontier size `|L*| ≥ n / 220`.
  have hL_ge : (1 / 220 : ℝ) * (n : ℝ) ≤ ((pairFrontier n x y A).card : ℝ) := by
    have hcard_F : (pairFrontier n x y A).card =
        (fwdBall A {x, y} (pairStopTime n x y A)).card -
        (fwdBall A {x, y} (pairStopTime n x y A - 1)).card := by
      unfold pairFrontier
      exact Finset.card_sdiff_of_subset (fwdBall_mono A {x, y} (Nat.sub_le _ _))
    have hsucc : pairStopTime n x y A = (pairStopTime n x y A - 1) + 1 := by omega
    have hcard_F_eq : (pairFrontier n x y A).card =
        outBoundary A (fwdBall A {x, y} (pairStopTime n x y A - 1)) := by
      have h1 := card_fwdBall_succ A {x, y} (pairStopTime n x y A - 1)
      rw [← hsucc] at h1
      omega
    by_cases h20 : (fwdBall A {x, y} (pairStopTime n x y A - 1)).card < 20
    · have h20R : ((fwdBall A {x, y} (pairStopTime n x y A - 1)).card : ℝ) ≤ 20 := by
        exact_mod_cast le_of_lt h20
      have hsubR : ((pairFrontier n x y A).card : ℝ) =
          ((fwdBall A {x, y} (pairStopTime n x y A)).card : ℝ) -
          ((fwdBall A {x, y} (pairStopTime n x y A - 1)).card : ℝ) := by
        rw [hcard_F, Nat.cast_sub (Finset.card_le_card (fwdBall_mono A {x, y} (Nat.sub_le _ _)))]
      have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by
        have h1 : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
        linarith only [h1, two_pow_le_of_N0 hn (k := 10) (by norm_num)]
      linarith only [hsubR, htStar_spec.2, h20R, hn1000]
    · have hbd := hlarge (fwdBall A {x, y} (pairStopTime n x y A - 1)) (by omega)
        (le_of_lt hprev_lt)
      have h10 : (fwdBall A {x, y} (pairStopTime n x y A - 1)).card ≤
          10 * (pairFrontier n x y A).card := by
        rw [hcard_F_eq]; omega
      have h10R : ((fwdBall A {x, y} (pairStopTime n x y A - 1)).card : ℝ) ≤
          10 * ((pairFrontier n x y A).card : ℝ) := by exact_mod_cast h10
      have hsumR : ((fwdBall A {x, y} (pairStopTime n x y A)).card : ℝ) =
          ((fwdBall A {x, y} (pairStopTime n x y A - 1)).card : ℝ) +
          ((pairFrontier n x y A).card : ℝ) := by
        have h1 := card_fwdBall_succ A {x, y} (pairStopTime n x y A - 1)
        rw [← hsucc, ← hcard_F_eq] at h1
        exact_mod_cast h1
      linarith only [h10R, hsumR, htStar_spec.2]
  have hloopless : ∀ u ∈ pairFrontier n x y A, pairPartner n x y A u ≠ u := by
    intro u huF
    have huMem := (Finset.mem_sdiff.mp huF).1
    have huNot := (Finset.mem_sdiff.mp huF).2
    obtain ⟨s, hs, w, hwle, hws⟩ := (mem_fwdBall_iff A {x, y} _ u).mp huMem
    have hwlen : w.length = pairStopTime n x y A := by
      by_contra hne
      exact huNot ((mem_fwdBall_iff A {x, y} _ u).mpr ⟨s, hs, w, by omega, hws⟩)
    have hexW : ∃ w' : List Bool, w'.length = pairStopTime n x y A ∧
        (applyWord A w' x = u ∨ applyWord A w' y = u) := by
      rcases Finset.mem_insert.mp hs with rfl | hsy
      · exact ⟨w, hwlen, Or.inl hws⟩
      · exact ⟨w, hwlen, Or.inr (Finset.mem_singleton.mp hsy ▸ hws)⟩
    have hpw_spec : (pairWord n x y A u).length = pairStopTime n x y A ∧
        (applyWord A (pairWord n x y A u) x = u ∨ applyWord A (pairWord n x y A u) y = u) := by
      have : pairWord n x y A u = Classical.choose hexW := by
        simp only [pairWord, hexW, ↓reduceDIte]
      rw [this]; exact Classical.choose_spec hexW
    have hne_xy : applyWord A (pairWord n x y A u) x ≠ applyWord A (pairWord n x y A u) y := by
      intro heq
      apply hnotM
      refine ⟨pairWord n x y A u, ?_, heq⟩
      have h1 : ((pairWord n x y A u).length : ℝ) ≤ (37 / 5 : ℝ) * log2Real n := by
        rw [hpw_spec.1]
        exact le_trans (by exact_mod_cast htStar_spec.1) (Nat.floor_le (by linarith))
      linarith only [h1, hlog2]
    unfold pairPartner
    split_ifs with hfx
    · intro hfy; exact hne_xy (hfx.trans hfy.symm)
    · exact hfx
  obtain ⟨I, hIsub, hIcard, hIind⟩ :=
    exists_indep_set_outDeg_le_one (pairFrontier n x y A) (pairPartner n x y A) hloopless
  have hexI : ∃ I : Finset (Fin n), I ⊆ pairFrontier n x y A ∧
      (pairFrontier n x y A).card ≤ 3 * I.card ∧
      ∀ u ∈ I, pairPartner n x y A u ∉ I := ⟨I, hIsub, hIcard, hIind⟩
  have hcard_ind : (pairFrontier n x y A).card ≤ 3 * (pairIndepSet n x y A).card := by
    have : pairIndepSet n x y A = Classical.choose hexI := by
      simp only [pairIndepSet, hexI, ↓reduceDIte]
    rw [this]; exact (Classical.choose_spec hexI).2.1
  have hcard_indR : ((pairFrontier n x y A).card : ℝ) ≤ 3 * ((pairIndepSet n x y A).card : ℝ) := by
    exact_mod_cast hcard_ind
  linarith only [hL_ge, hcard_indR, hn_pos]

/-- Step 2 of fixed-pair bound: Chernoff lower tail for `|pairRedIndepSet| < M_min_pair n`. -/
private lemma prob_pairRedIndepSet_lt (n : ℕ) [NeZero n] (hn : N0 ≤ n)
    (x y : Fin n) (hxy : x ≠ y)
    (h0 : 0 ≤ 1 - p0Pair n) (h1 : 1 - p0Pair n ≤ 1) :
    (dfaColorProb n (1 - p0Pair n) h0 h1).prob (fun p =>
      globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
      ((pairRedIndepSet n x y p.1 p.2).card : ℝ) < M_min_pair n) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  set θ := 1 - p0Pair n
  let Q := FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1)
  have hprob_sum : (dfaColorProb n θ h0 h1).prob (fun p =>
      globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
      ((pairRedIndepSet n x y p.1 p.2).card : ℝ) < M_min_pair n) ≤
    (dfaProb n).expect (fun A =>
      if (3 / 2000 : ℝ) * (n : ℝ) ≤ ((pairIndepSet n x y A).card : ℝ) then
        Q.prob (fun χ => ((pairRedIndepSet n x y A χ).card : ℝ) ≤ M_min_pair n)
      else 0) := by
    rw [FinProb.prob_eq_expect_indicator]
    simp only [dfaColorProb, FinProb.expect, FinProb.prod, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun A _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ((dfaProb n).nonneg A)
    split_ifs with hI
    · rw [FinProb.prob_eq_expect_indicator]
      simp only [FinProb.expect]
      refine Finset.sum_le_sum fun χ _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (Q.nonneg χ)
      split_ifs with h1' h2'
      · exact le_rfl
      · exact absurd (le_of_lt h1'.2.2) h2'
      · exact zero_le_one
      · exact le_rfl
    · refine le_of_eq ?_
      refine Finset.sum_eq_zero fun χ _ => ?_
      have hfalse : ¬ (globalGoodPair n A χ ∧ ¬ pairMerges n x y A ∧
          ((pairRedIndepSet n x y A χ).card : ℝ) < M_min_pair n) := fun h' =>
        hI (card_pairIndepSet_ge hn x y hxy A χ h'.1 h'.2.1)
      simp [hfalse]
  have hinner : ∀ A : BinaryDFA n,
      (3 / 2000 : ℝ) * (n : ℝ) ≤ ((pairIndepSet n x y A).card : ℝ) →
      Q.prob (fun χ => ((pairRedIndepSet n x y A χ).card : ℝ) ≤ M_min_pair n) ≤
        (n : ℝ) ^ (-(10 : ℤ)) := by
    intro A hI
    let f : Fin n → Bool → ℝ := fun v b =>
      if v ∈ pairIndepSet n x y A ∧ b = false then 1 else 0
    have hf01 : ∀ v b, 0 ≤ f v b ∧ f v b ≤ 1 := fun v b => by
      simp only [f]; split_ifs <;> norm_num
    have hsum_eq : ∀ χ : Fin n → Bool,
        (∑ v : Fin n, f v (χ v)) = ((pairRedIndepSet n x y A χ).card : ℝ) := by
      intro χ
      simp only [f, Finset.sum_boole]
      congr 2; ext v
      simp [pairRedIndepSet]
    have hμ : 2 * M_min_pair n ≤ ∑ v : Fin n, (FinProb.bernoulli θ h0 h1).expect (f v) := by
      have hexp_v : ∀ v : Fin n,
          (FinProb.bernoulli θ h0 h1).expect (f v) =
            if v ∈ pairIndepSet n x y A then p0Pair n else 0 := by
        intro v
        by_cases hv : v ∈ pairIndepSet n x y A
        · simp only [hv, ↓reduceIte, FinProb.expect, FinProb.bernoulli, Fintype.sum_bool, f,
            true_and, θ, Bool.true_eq_false, Bool.false_eq_true, mul_zero, zero_add, add_zero,
            mul_one]
          ring
        · simp only [hv, ↓reduceIte, FinProb.expect, f, false_and, ↓reduceIte, mul_zero,
            Finset.sum_const_zero]
      simp_rw [hexp_v, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hmul : (n : ℝ) * p0Pair n = (n : ℝ) ^ ((17 : ℝ) / 20) := by
        unfold p0Pair
        rw [← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num)]; norm_num
      have hp0_pos : 0 ≤ p0Pair n := by unfold p0Pair; positivity
      calc 2 * M_min_pair n = (3 / 2000 : ℝ) * (n : ℝ) * p0Pair n := by
            unfold M_min_pair; rw [mul_assoc, hmul]; ring
        _ ≤ ((pairIndepSet n x y A).card : ℝ) * p0Pair n := by gcongr
    have hch := FinProb.chernoff_pi_lower (fun _ : Fin n => FinProb.bernoulli θ h0 h1) f hf01
      (μ := 2 * M_min_pair n) (δ := 1 / 2) hμ (by norm_num) (by norm_num)
    have hev : (fun χ : Fin n → Bool => ((pairRedIndepSet n x y A χ).card : ℝ) ≤ M_min_pair n) =
        (fun χ => ∑ v : Fin n, f v (χ v) ≤ (1 - 1 / 2) * (2 * M_min_pair n)) := by
      funext χ; rw [hsum_eq χ]; ring_nf
    rw [hev]
    refine le_trans hch ?_
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      log_le_rpow_div_pos hn_pos (by norm_num)
    have h1000 : (200000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((17 : ℝ) / 20) := by
      have hn720 : (200000 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := by
        have hn500 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 500) le_rfl
        calc (200000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (175 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (500 : ℕ)) ^ ((7 : ℝ) / 20) := by
              rw [← Real.rpow_natCast 2 500, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast 2 175]; norm_num
          _ ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) hn500 (by norm_num)
      have hmul : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 2) =
          (n : ℝ) ^ ((17 : ℝ) / 20) := by rw [← Real.rpow_add hn_pos]; norm_num
      rw [← hmul]; gcongr
    have hpos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    unfold M_min_pair
    push_cast
    linarith only [hlogn, h1000, hpos]
  calc (dfaColorProb n θ h0 h1).prob _
      ≤ (dfaProb n).expect (fun A =>
          if (3 / 2000 : ℝ) * (n : ℝ) ≤ ((pairIndepSet n x y A).card : ℝ) then
            Q.prob (fun χ => ((pairRedIndepSet n x y A χ).card : ℝ) ≤ M_min_pair n)
          else 0) := hprob_sum
    _ ≤ (dfaProb n).expect (fun _ => (n : ℝ) ^ (-(10 : ℤ))) := by
        refine FinProb.expect_mono _ fun A => ?_
        split_ifs with hI
        · exact hinner A hI
        · exact zpow_nonneg (le_of_lt hn_pos) _
    _ = (n : ℝ) ^ (-(10 : ℤ)) := FinProb.expect_const _ _

/-- Weight `W_J(A, χ)` for averaging over 300-subsets `J ⊆ pairRedIndepSet`. -/
private noncomputable def weightWJ (n : ℕ) (x y : Fin n) (J : Finset (Fin n))
    (p : BinaryDFA n × (Fin n → Bool)) : ℝ :=
  open Classical in
  if J ⊆ pairRedIndepSet n x y p.1 p.2 ∧
      M_min_pair n ≤ ((pairRedIndepSet n x y p.1 p.2).card : ℝ) ∧
      goodPreimageOffJ n (D_pair n) (K_pair n) J p.1 ∧
      (∀ u ∈ J, hasGoodPathJ n x y J p.1 p.2 u) then
    (((pairRedIndepSet n x y p.1 p.2).card.choose 300 : ℕ) : ℝ)⁻¹
  else 0

/-- Generic `powersetCard` counting bound for subsets meeting a forbidden set `V`. -/
private lemma card_powersetCard_not_disjoint_le {α : Type*} [DecidableEq α]
    (I V : Finset α) (m : ℕ) (hm : 1 ≤ m) :
    (open Classical in ((I.powersetCard m).filter (fun J => ¬ Disjoint J V))).card ≤
      V.card * (I.card - 1).choose (m - 1) := by
  classical
  have hsub : (I.powersetCard m).filter (fun J => ¬ Disjoint J V) ⊆
      V.biUnion (fun v => (I.powersetCard m).filter (fun J => v ∈ J)) := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJI, hnotD⟩
    rw [Finset.not_disjoint_iff] at hnotD
    rcases hnotD with ⟨v, hvJ, hvT⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_filter.mpr ⟨hJI, hvJ⟩⟩
  calc ((I.powersetCard m).filter (fun J => ¬ Disjoint J V)).card
      ≤ (V.biUnion (fun v => (I.powersetCard m).filter (fun J => v ∈ J))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V, ((I.powersetCard m).filter (fun J => v ∈ J)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ V, (I.card - 1).choose (m - 1) := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hvI : v ∈ I
        · have hbij : ((I.powersetCard m).filter (fun J => v ∈ J)).card =
              ((I.erase v).powersetCard (m - 1)).card := by
            refine Finset.card_bij (fun J _ => J.erase v) ?_ ?_ ?_
            · intro J hJ
              rcases Finset.mem_filter.mp hJ with ⟨hJI, hvJ⟩
              rcases Finset.mem_powersetCard.mp hJI with ⟨hsubI, hJc⟩
              refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v hsubI, ?_⟩
              rw [Finset.card_erase_of_mem hvJ, hJc]
            · intro J₁ hJ₁ J₂ hJ₂ hEq
              have hv1 := (Finset.mem_filter.mp hJ₁).2
              have hv2 := (Finset.mem_filter.mp hJ₂).2
              rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, hEq]
            · intro K hK
              rcases Finset.mem_powersetCard.mp hK with ⟨hsubK, hKc⟩
              have hvK : v ∉ K := fun h => (Finset.mem_erase.mp (hsubK h)).1 rfl
              refine ⟨insert v K, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset hvI (hsubK.trans (Finset.erase_subset v I)),
                 by rw [Finset.card_insert_of_notMem hvK, hKc]; omega⟩, Finset.mem_insert_self v K⟩,
                Finset.erase_insert hvK⟩
          rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hvI]
        · have hemp : (I.powersetCard m).filter (fun J => v ∈ J) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro J hJ hvJ; exact hvI ((Finset.mem_powersetCard.mp hJ).1 hvJ)
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    _ = V.card * (I.card - 1).choose (m - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Generic `powersetCard` counting bound for subsets containing `u` and a neighbor `w ∈ S u`. -/
private lemma card_powersetCard_pair_hit_le {α : Type*} [DecidableEq α]
    (I : Finset α) (S : α → Finset α) (m L : ℕ) (hm : 2 ≤ m)
    (hS : ∀ u ∈ I, (S u).card ≤ L) :
    (open Classical in ((I.powersetCard m).filter (fun J => ∃ u ∈ J, ¬ Disjoint (J.erase u) (S u)))).card ≤
      I.card * L * (I.card - 2).choose (m - 2) := by
  classical
  let BadPair (u w : α) : Finset (Finset α) :=
    (I.powersetCard m).filter (fun J => u ∈ J ∧ w ∈ J ∧ u ≠ w)
  have hsub : (I.powersetCard m).filter (fun J => ∃ u ∈ J, ¬ Disjoint (J.erase u) (S u)) ⊆
      I.biUnion (fun u => (S u).biUnion (fun w => BadPair u w)) := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJI, u, huJ, hnotD⟩
    rw [Finset.not_disjoint_iff] at hnotD
    rcases hnotD with ⟨w, hwE, hwS⟩
    rcases Finset.mem_erase.mp hwE with ⟨hwu, hwJ⟩
    exact Finset.mem_biUnion.mpr ⟨u, (Finset.mem_powersetCard.mp hJI).1 huJ,
      Finset.mem_biUnion.mpr ⟨w, hwS, Finset.mem_filter.mpr ⟨hJI, huJ, hwJ, hwu.symm⟩⟩⟩
  have hpair_le : ∀ u w : α, (BadPair u w).card ≤ (I.card - 2).choose (m - 2) := by
    intro u w
    by_cases huw : u ∈ I ∧ w ∈ I ∧ u ≠ w
    · rcases huw with ⟨huI, hwI, hne⟩
      have hbij : (BadPair u w).card = (((I.erase u).erase w).powersetCard (m - 2)).card := by
        refine Finset.card_bij (fun J _ => (J.erase u).erase w) ?_ ?_ ?_
        · intro J hJ
          rcases Finset.mem_filter.mp hJ with ⟨hJI, huJ, hwJ, _⟩
          rcases Finset.mem_powersetCard.mp hJI with ⟨hsubI, hJc⟩
          have hwEu : w ∈ J.erase u := Finset.mem_erase.mpr ⟨hne.symm, hwJ⟩
          refine Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase w (Finset.erase_subset_erase u hsubI), ?_⟩
          rw [Finset.card_erase_of_mem hwEu, Finset.card_erase_of_mem huJ, hJc]; omega
        · intro J₁ hJ₁ J₂ hJ₂ hEq
          rcases Finset.mem_filter.mp hJ₁ with ⟨_, hu1, hw1, _⟩
          rcases Finset.mem_filter.mp hJ₂ with ⟨_, hu2, hw2, _⟩
          have hw1' : w ∈ J₁.erase u := Finset.mem_erase.mpr ⟨hne.symm, hw1⟩
          have hw2' : w ∈ J₂.erase u := Finset.mem_erase.mpr ⟨hne.symm, hw2⟩
          have h1 : J₁.erase u = J₂.erase u := by
            rw [← Finset.insert_erase hw1', ← Finset.insert_erase hw2', hEq]
          rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, h1]
        · intro K hK
          rcases Finset.mem_powersetCard.mp hK with ⟨hsubK, hKc⟩
          have hwK : w ∉ K := fun h => (Finset.mem_erase.mp (hsubK h)).1 rfl
          have huK : u ∉ K := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp (hsubK h)).2).1 rfl
          have huIns : u ∉ insert w K := by simp [hne, huK]
          let J := insert u (insert w K)
          refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            hne⟩, ?_⟩
          · exact Finset.insert_subset huI (Finset.insert_subset hwI
              (hsubK.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))
          · rw [Finset.card_insert_of_notMem huIns, Finset.card_insert_of_notMem hwK, hKc]; omega
          · rw [Finset.erase_insert huIns, Finset.erase_insert hwK]
      rw [hbij, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hwI⟩),
        Finset.card_erase_of_mem huI]
      have : I.card - 1 - 1 = I.card - 2 := by omega
      rw [this]
    · have hemp : BadPair u w = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro J hJ ⟨huJ, hwJ, hne⟩
        exact huw ⟨(Finset.mem_powersetCard.mp hJ).1 huJ,
          (Finset.mem_powersetCard.mp hJ).1 hwJ, hne⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  calc ((I.powersetCard m).filter (fun J => ∃ u ∈ J, ¬ Disjoint (J.erase u) (S u))).card
      ≤ (I.biUnion (fun u => (S u).biUnion (fun w => BadPair u w))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ I, ((S u).biUnion (fun w => BadPair u w)).card := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ I, ∑ w ∈ S u, (BadPair u w).card := Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ u ∈ I, ∑ _w ∈ S u, (I.card - 2).choose (m - 2) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => hpair_le u w
    _ ≤ ∑ _u ∈ I, L * (I.card - 2).choose (m - 2) := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hS u hu)
    _ = I.card * L * (I.card - 2).choose (m - 2) := by
        rw [Finset.sum_const, smul_eq_mul, mul_assoc]

/-- Polymorphic good `300`-subset family avoiding trap set `V` and mutual walk-source sets `S`. -/
private noncomputable def goodJSet {α : Type*} [DecidableEq α]
    (I V : Finset α) (S : α → Finset α) : Finset (Finset α) :=
  open Classical in
  (I.powersetCard 300).filter (fun J =>
    Disjoint J V ∧ ∀ u ∈ J, Disjoint (J.erase u) (S u))

private lemma mem_goodJSet {α : Type*} [DecidableEq α]
    (I V : Finset α) (S : α → Finset α) (J : Finset α) :
    J ∈ goodJSet I V S ↔
      J ∈ I.powersetCard 300 ∧ Disjoint J V ∧ ∀ u ∈ J, Disjoint (J.erase u) (S u) := by
  classical
  simp only [goodJSet, Finset.mem_filter]

private lemma card_goodJSet_ge {α : Type*} [DecidableEq α]
    (I V : Finset α) (S : α → Finset α) (L : ℕ)
    (hS : ∀ u ∈ I, (S u).card ≤ L) :
    I.card.choose 300 ≤
      (goodJSet I V S).card +
      V.card * (I.card - 1).choose 299 +
      I.card * L * (I.card - 2).choose 298 := by
  classical
  have h1 := card_powersetCard_not_disjoint_le I V 300 (by norm_num)
  have h2 := card_powersetCard_pair_hit_le I S 300 L (by norm_num) hS
  have hcov : I.powersetCard 300 ⊆
      goodJSet I V S ∪
      ((I.powersetCard 300).filter (fun J => ¬ Disjoint J V) ∪
       (I.powersetCard 300).filter (fun J => ∃ u ∈ J, ¬ Disjoint (J.erase u) (S u))) := by
    intro J hJ
    by_cases hD : Disjoint J V
    · by_cases hW : ∀ u ∈ J, Disjoint (J.erase u) (S u)
      · exact Finset.mem_union_left _ ((mem_goodJSet I V S J).mpr ⟨hJ, hD, hW⟩)
      · push Not at hW
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hJ, hW⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hJ, hD⟩))
  have hcard : (I.powersetCard 300).card ≤
      (goodJSet I V S).card +
      ((I.powersetCard 300).filter (fun J => ¬ Disjoint J V)).card +
      ((I.powersetCard 300).filter (fun J => ∃ u ∈ J, ¬ Disjoint (J.erase u) (S u))).card := by
    have := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  rw [Finset.card_powersetCard] at hcard
  have h1' : ((I.powersetCard 300).filter (fun J => ¬ Disjoint J V)).card ≤
      V.card * (I.card - 1).choose 299 := h1
  have h2' : ((I.powersetCard 300).filter (fun J => ∃ u ∈ J, ¬ Disjoint (J.erase u) (S u))).card ≤
      I.card * L * (I.card - 2).choose 298 := h2
  omega

set_option maxHeartbeats 800000 in
/-- Step 3a of fixed-pair bound: deterministic pointwise lower bound for `1/2 ≤ ∑ J, W_J * 1_{bad}`. -/
private lemma pair_goodJ_pointwise {n : ℕ} [NeZero n] (hn : N0 ≤ n)
    (x y : Fin n) (hxy : x ≠ y) (p : BinaryDFA n × (Fin n → Bool))
    (hp : globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
      M_min_pair n ≤ ((pairRedIndepSet n x y p.1 p.2).card : ℝ)) :
    (1 / 2 : ℝ) ≤
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard 300,
        weightWJ n x y J p *
          (open Classical in if ∀ u ∈ J, p.1 true u ∈ badTargetJ n x y J p.1 p.2 u then (1 : ℝ) else 0) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  have hlog2 : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hM_min_big : (2 : ℝ) ^ (400 : ℕ) ≤ M_min_pair n := M_min_pair_ge_pow400 hn
  rcases hp with ⟨hglob, hnotM, hIge⟩
  rcases hglob with ⟨hclosed, hmid, hlarge, htrap, hpre, hdense⟩
  let A := p.1
  let χ := p.2
  let I := pairRedIndepSet n x y A χ
  have hIge' : M_min_pair n ≤ (I.card : ℝ) := hIge
  let Jspace : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 300
  have hIcard_ge : 300 ≤ I.card := by
    have h1 : (300 : ℝ) ≤ (I.card : ℝ) := by
      have h300 : (300 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
      have h10 : (2 : ℝ) ^ (10 : ℕ) ≤ (2 : ℝ) ^ (400 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact le_trans (le_trans (le_trans h300 h10) hM_min_big) hIge'
    exact_mod_cast h1
  have hch_pos : 0 < I.card.choose 300 := Nat.choose_pos hIcard_ge
  have hch_posR : (0 : ℝ) < ((I.card.choose 300 : ℕ) : ℝ) := by exact_mod_cast hch_pos
  have hqu_ex : ∀ u : Fin n, u ∈ I \ trapVertices A 4 →
      ∃ q : List Bool, q.length ≤ Nat.floor (8 * log2Real n) ∧
        avoidsBEdges A {u} q (A true (pairPartner n x y A u)) ∧
        applyWord A q (A true (pairPartner n x y A u)) ∈ goodSyncVertices n A χ := by
    intro u hu
    have huNotTrap : u ∉ trapVertices A 4 := (Finset.mem_sdiff.mp hu).2
    have hball := delEdgeBall_reaches_gt_005 hn A hclosed hmid hlarge huNotTrap
      (A true (pairPartner n x y A u))
    have hcompl := card_compl_goodSyncVertices_le A χ hdense
    have hne_inter : (delEdgeBall A u (A true (pairPartner n x y A u))
        (Nat.floor (8 * log2Real n)) ∩ goodSyncVertices n A χ).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsubC : delEdgeBall A u (A true (pairPartner n x y A u))
          (Nat.floor (8 * log2Real n)) ⊆ Finset.univ \ goodSyncVertices n A χ := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzG => ?_⟩
        have : z ∈ delEdgeBall A u (A true (pairPartner n x y A u))
            (Nat.floor (8 * log2Real n)) ∩ goodSyncVertices n A χ :=
          Finset.mem_inter.mpr ⟨hz, hzG⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      have hle : ((delEdgeBall A u (A true (pairPartner n x y A u))
          (Nat.floor (8 * log2Real n))).card : ℝ) ≤
          ((Finset.univ \ goodSyncVertices n A χ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubC
      linarith only [hball, hcompl, hle, hn_pos]
    obtain ⟨z, hz⟩ := hne_inter
    obtain ⟨q, hqlen, hqav, hqeq⟩ :=
      mem_delEdgeBall_imp_exists_word A u (A true (pairPartner n x y A u)) _
        (Finset.mem_inter.mp hz).1
    exact ⟨q, hqlen, hqav, hqeq.symm ▸ (Finset.mem_inter.mp hz).2⟩
  obtain ⟨q_of, hq_of_len, hq_of_spec⟩ :
      ∃ q_of : Fin n → List Bool,
        (∀ u : Fin n, (q_of u).length ≤ Nat.floor (8 * log2Real n)) ∧
        (∀ u ∈ I \ trapVertices A 4,
          avoidsBEdges A {u} (q_of u) (A true (pairPartner n x y A u)) ∧
          applyWord A (q_of u) (A true (pairPartner n x y A u)) ∈ goodSyncVertices n A χ) := by
    refine ⟨fun u => if h : u ∈ I \ trapVertices A 4 then Classical.choose (hqu_ex u h) else [],
      fun u => ?_, fun u hu => ?_⟩
    · dsimp only
      split_ifs with hu
      · exact (Classical.choose_spec (hqu_ex u hu)).1
      · simp
    · dsimp only
      rw [dif_pos hu]
      exact (Classical.choose_spec (hqu_ex u hu)).2
  let S_walk : Fin n → Finset (Fin n) :=
    fun u => walkSources A (q_of u) (A true (pairPartner n x y A u))
  let GoodJ : Finset (Finset (Fin n)) := goodJSet I (trapVertices A 4) S_walk
  have hcard_good_nat : I.card.choose 300 ≤
      GoodJ.card +
      (trapVertices A 4).card * (I.card - 1).choose 299 +
      I.card * Nat.floor (8 * log2Real n) * (I.card - 2).choose 298 := by
    refine card_goodJSet_ge I (trapVertices A 4) S_walk (Nat.floor (8 * log2Real n)) fun u _ =>
      le_trans (card_walkSources_le A _ _) (hq_of_len u)
  have hGoodJ_ge : (1 / 2 : ℝ) * ((I.card.choose 300 : ℕ) : ℝ) ≤ (GoodJ.card : ℝ) := by
    have hch1 : 300 * I.card.choose 300 = I.card * (I.card - 1).choose 299 := by
      have := Nat.add_one_mul_choose_eq (I.card - 1) 299
      have hsub : I.card - 1 + 1 = I.card := by omega
      rw [hsub] at this; linarith only [this]
    have hch2 : 299 * (I.card - 1).choose 299 = (I.card - 1) * (I.card - 2).choose 298 := by
      have := Nat.add_one_mul_choose_eq (I.card - 2) 298
      have hsub : I.card - 2 + 1 = I.card - 1 := by omega
      rw [hsub] at this; linarith only [this]
    have hch12 : 300 * 299 * I.card.choose 300 =
        I.card * (I.card - 1) * (I.card - 2).choose 298 := by
      calc 300 * 299 * I.card.choose 300
          = 299 * (300 * I.card.choose 300) := by ring
        _ = 299 * (I.card * (I.card - 1).choose 299) := by rw [hch1]
        _ = I.card * (299 * (I.card - 1).choose 299) := by ring
        _ = I.card * ((I.card - 1) * (I.card - 2).choose 298) := by rw [hch2]
        _ = I.card * (I.card - 1) * (I.card - 2).choose 298 := by ring
    have hlogn_small : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      log_le_rpow_div_pos hn_pos (by norm_num)
    have hn720_big : (100000000000 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := by
      have hn500 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 500) le_rfl
      calc (100000000000 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (175 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (500 : ℕ)) ^ ((7 : ℝ) / 20) := by
            rw [← Real.rpow_natCast 2 500, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast 2 175]; norm_num
        _ ≤ (n : ℝ) ^ ((7 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) hn500 (by norm_num)
    have h17_big : (100000000000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((17 : ℝ) / 20) := by
      have hmul : (n : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 2) =
          (n : ℝ) ^ ((17 : ℝ) / 20) := by rw [← Real.rpow_add hn_pos]; norm_num
      rw [← hmul]; gcongr
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith only [this])
        (by norm_num)
    have h1_4 : ((trapVertices A 4).card : ℝ) * (((I.card - 1).choose 299 : ℕ) : ℝ) ≤
        (1 / 4 : ℝ) * ((I.card.choose 300 : ℕ) : ℝ) := by
      have hch1R : (300 : ℝ) * ((I.card.choose 300 : ℕ) : ℝ) =
          (I.card : ℝ) * (((I.card - 1).choose 299 : ℕ) : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun m : ℕ => (m : ℝ)) hch1
      have htrap_le : 4 * 300 * ((trapVertices A 4).card : ℝ) ≤ (I.card : ℝ) := by
        unfold M_min_pair at hIge
        linarith only [htrap, hlogn_small, h17_big, hIge, hge1]
      have hnn : 0 ≤ (((I.card - 1).choose 299 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hch1R, htrap_le, hnn]
    have h2_4 : (I.card : ℝ) * ((Nat.floor (8 * log2Real n) : ℕ) : ℝ) *
        (((I.card - 2).choose 298 : ℕ) : ℝ) ≤
        (1 / 4 : ℝ) * ((I.card.choose 300 : ℕ) : ℝ) := by
      have hch12R : (300 : ℝ) * 299 * ((I.card.choose 300 : ℕ) : ℝ) =
          (I.card : ℝ) * ((I.card : ℝ) - 1) * (((I.card - 2).choose 298 : ℕ) : ℝ) := by
        have h := congrArg (fun m : ℕ => (m : ℝ)) hch12
        have hsub1 : ((I.card - 1 : ℕ) : ℝ) = (I.card : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ I.card by omega), Nat.cast_one]
        simpa only [Nat.cast_mul, Nat.cast_ofNat, hsub1] using h
      have hfl : ((Nat.floor (8 * log2Real n) : ℕ) : ℝ) ≤ 16 * Real.log (n : ℝ) := by
        have hf := Nat.floor_le (show (0 : ℝ) ≤ 8 * log2Real n by linarith only [hlog2])
        have hlog2_le : log2Real n ≤ 2 * Real.log (n : ℝ) := by
          unfold log2Real
          have hgt : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
          have hpos : 0 < Real.log 2 := by linarith only [hgt]
          rw [div_le_iff₀ hpos]
          have hln : 0 ≤ Real.log (n : ℝ) := by have := log_ge_346 hn; linarith only [this]
          nlinarith only [hgt, hln]
        linarith only [hf, hlog2_le]
      have hbound : 4 * 300 * 299 * ((Nat.floor (8 * log2Real n) : ℕ) : ℝ) ≤
          (I.card : ℝ) - 1 := by
        unfold M_min_pair at hIge
        linarith only [hfl, hlogn_small, h17_big, hIge, hge1]
      have hnn : 0 ≤ (I.card : ℝ) * (((I.card - 2).choose 298 : ℕ) : ℝ) := by positivity
      nlinarith only [hch12R, hbound, hnn]
    have hcard_cov : ((I.card.choose 300 : ℕ) : ℝ) ≤
        (GoodJ.card : ℝ) +
        ((trapVertices A 4).card : ℝ) * (((I.card - 1).choose 299 : ℕ) : ℝ) +
        (I.card : ℝ) * ((Nat.floor (8 * log2Real n) : ℕ) : ℝ) *
          (((I.card - 2).choose 298 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hcard_good_nat
    linarith only [hcard_cov, h1_4, h2_4]
  have hGoodJ_term : ∀ J ∈ GoodJ,
      weightWJ n x y J p *
        (if ∀ u ∈ J, A true u ∈ badTargetJ n x y J A χ u then (1 : ℝ) else 0) =
        ((I.card.choose 300 : ℕ) : ℝ)⁻¹ := by
    intro J hJ
    rcases (mem_goodJSet I (trapVertices A 4) S_walk J).mp hJ with ⟨hJI, hDtrap, hDwalk⟩
    have hJsub : J ⊆ I := (Finset.mem_powersetCard.mp hJI).1
    have hpreJ : goodPreimageOffJ n (D_pair n) (K_pair n) J A :=
      goodPreimageOffJ_of_goodPreimage hpre
    have hhasJ : ∀ u ∈ J, hasGoodPathJ n x y J A χ u := by
      intro u huJ
      have huS : u ∈ I \ trapVertices A 4 :=
        Finset.mem_sdiff.mpr ⟨hJsub huJ, Finset.disjoint_left.mp hDtrap huJ⟩
      have hqs := hq_of_spec u huS
      exact ⟨q_of u, hq_of_len u,
        avoidsBEdges_of_avoid_singleton_and_disjoint A J u (q_of u)
          (A true (pairPartner n x y A u)) hqs.1 (hDwalk u huJ),
        hqs.2⟩
    have hWJ_val : weightWJ n x y J p = ((I.card.choose 300 : ℕ) : ℝ)⁻¹ := by
      unfold weightWJ
      exact ite_eq_left_iff.mpr fun h => absurd ⟨hJsub, hIge, hpreJ, hhasJ⟩ h
    have hall_bad : ∀ u ∈ J, A true u ∈ badTargetJ n x y J A χ u := by
      intro u huJ
      have hhu := hhasJ u huJ
      unfold badTargetJ
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hJsub, hpreJ, hhu⟩ h)]
      dsimp only
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨_, hsync⟩
      have huF : u ∈ pairFrontier n x y A :=
        pairIndepSet_subset_frontier x y A (Finset.mem_filter.mp (hJsub huJ)).1
      have hS2 : 2 ≤ ({x, y} : Finset (Fin n)).card := by rw [Finset.card_pair hxy]
      have hreach := fwdBall_reaches_ge_005 hn A hclosed hmid hlarge hS2
      have hex : ∃ t ≤ Nat.floor ((37 / 5 : ℝ) * log2Real n),
          (1 / 20 : ℝ) * (n : ℝ) ≤ ((fwdBall A ({x, y} : Finset (Fin n)) t).card : ℝ) :=
        ⟨Nat.floor ((37 / 5 : ℝ) * log2Real n), le_rfl, hreach⟩
      have htStar_le : pairStopTime n x y A ≤ Nat.floor ((37 / 5 : ℝ) * log2Real n) := by
        have : pairStopTime n x y A = Nat.find hex := by simp only [pairStopTime, hex, ↓reduceDIte]
        rw [this]; exact (Nat.find_spec hex).1
      obtain ⟨s, hs, w0, hw0le, hw0eq⟩ :=
        (mem_fwdBall_iff A {x, y} _ u).mp (Finset.mem_sdiff.mp huF).1
      have hw0len : w0.length = pairStopTime n x y A := by
        by_contra hne
        have hnot := (Finset.mem_sdiff.mp huF).2
        exact hnot ((mem_fwdBall_iff A {x, y} _ u).mpr ⟨s, hs, w0, by omega, hw0eq⟩)
      have hexW : ∃ w' : List Bool, w'.length = pairStopTime n x y A ∧
          (applyWord A w' x = u ∨ applyWord A w' y = u) := by
        rcases Finset.mem_insert.mp hs with rfl | hsy
        · exact ⟨w0, hw0len, Or.inl hw0eq⟩
        · exact ⟨w0, hw0len, Or.inr (Finset.mem_singleton.mp hsy ▸ hw0eq)⟩
      have hpw_spec : (pairWord n x y A u).length = pairStopTime n x y A ∧
          (applyWord A (pairWord n x y A u) x = u ∨
           applyWord A (pairWord n x y A u) y = u) := by
        have : pairWord n x y A u = Classical.choose hexW := by
          simp only [pairWord, hexW, ↓reduceDIte]
        rw [this]; exact Classical.choose_spec hexW
      have hp_len : (chosenPathJ n x y J A χ u).length ≤ Nat.floor (8 * log2Real n) := by
        have : chosenPathJ n x y J A χ u = Classical.choose hhu := by
          simp only [chosenPathJ, hhu, ↓reduceDIte]
        rw [this]; exact (Classical.choose_spec hhu).1
      have hwb_ex : ∃ wb : List Bool, wb.length ≤ d1Pair n ∧
          applyWord A wb (applyWord A (chosenPathJ n x y J A χ u)
            (A true (pairPartner n x y A u))) =
          applyWord A wb (applyWord A (chosenPathJ n x y J A χ u) (A true u)) := by
        simp only [denseBlueSyncSet, Finset.mem_filter, Finset.mem_univ, true_and] at hsync
        rcases hsync with heq | ⟨ub, _, _, heq⟩
        · exact ⟨[], Nat.zero_le _, by simpa using heq⟩
        · exact ⟨List.ofFn ub, by simp, heq⟩
      obtain ⟨wb, hwb_len, hwb_eq⟩ := hwb_ex
      let w_full := pairWord n x y A u ++ [true] ++ chosenPathJ n x y J A χ u ++ wb
      apply hnotM
      refine ⟨w_full, ?_, ?_⟩
      · have h1 : ((pairWord n x y A u).length : ℝ) ≤ (37 / 5 : ℝ) * log2Real n := by
          rw [hpw_spec.1]
          exact le_trans (by exact_mod_cast htStar_le) (Nat.floor_le (by linarith))
        have h2 : ((chosenPathJ n x y J A χ u).length : ℝ) ≤ 8 * log2Real n :=
          le_trans (by exact_mod_cast hp_len) (Nat.floor_le (by linarith))
        have h3 : (wb.length : ℝ) ≤ (23 / 20 : ℝ) * log2Real n := by
          have hd1 : (d1Pair n : ℝ) ≤ (23 / 20 : ℝ) * log2Real n :=
            Nat.floor_le (by linarith)
          exact le_trans (by exact_mod_cast hwb_len) hd1
        have hlen : (w_full.length : ℝ) =
            ((pairWord n x y A u).length : ℝ) + 1 +
            ((chosenPathJ n x y J A χ u).length : ℝ) + (wb.length : ℝ) := by
          simp only [w_full, List.length_append, List.length_singleton]; push_cast; ring
        linarith only [hlen, h1, h2, h3, hlog2]
      · simp only [w_full, applyWord_append, applyWord_cons, applyWord_nil]
        unfold pairPartner at hwb_eq
        split_ifs at hwb_eq with hfx
        · rw [hfx]; exact hwb_eq.symm
        · have hfy : applyWord A (pairWord n x y A u) y = u :=
            hpw_spec.2.resolve_left hfx
          rw [hfy]; exact hwb_eq
    rw [hWJ_val, ite_eq_left_iff.mpr (fun h => absurd hall_bad h), mul_one]
  have hGoodJ_sub : GoodJ ⊆ Jspace := fun J hJ =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.mem_powersetCard.mp ((mem_goodJSet I (trapVertices A 4) S_walk J).mp hJ).1).2⟩
  calc (1 / 2 : ℝ)
      = ((1 / 2 : ℝ) * ((I.card.choose 300 : ℕ) : ℝ)) *
          ((I.card.choose 300 : ℕ) : ℝ)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hch_posR), mul_one]
    _ ≤ (GoodJ.card : ℝ) * ((I.card.choose 300 : ℕ) : ℝ)⁻¹ := by gcongr
    _ = ∑ _J ∈ GoodJ, ((I.card.choose 300 : ℕ) : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ J ∈ GoodJ, weightWJ n x y J p *
          (if ∀ u ∈ J, A true u ∈ badTargetJ n x y J A χ u then (1 : ℝ) else 0) :=
        (Finset.sum_congr rfl hGoodJ_term).symm
    _ ≤ ∑ J ∈ Jspace, weightWJ n x y J p *
          (if ∀ u ∈ J, p.1 true u ∈ badTargetJ n x y J p.1 p.2 u then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hGoodJ_sub fun J _ _ =>
          mul_nonneg (by unfold weightWJ; split_ifs <;> positivity) (by split_ifs <;> norm_num)

/-- Fixed-pair failure bound: for `x ≠ y`, `P(E_global ∧ ¬ pairMerges x y) ≤ n^{-6}`. -/
private lemma prob_pair_sync_fail_fixed (n : ℕ) [NeZero n] (hn : N0 ≤ n)
    (x y : Fin n) (hxy : x ≠ y)
    (h0 : 0 ≤ 1 - p0Pair n) (h1 : 1 - p0Pair n ≤ 1) :
    (dfaColorProb n (1 - p0Pair n) h0 h1).prob
      (fun p => globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1) ≤
      (n : ℝ) ^ (-(6 : ℤ)) := by
  classical
  set θ := 1 - p0Pair n
  let Jspace : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 300
  have hWJ_nonneg : ∀ J ∈ Jspace, ∀ p, 0 ≤ weightWJ n x y J p := fun J _ p => by
    unfold weightWJ; split_ifs <;> positivity
  have hWJ_inv : ∀ J ∈ Jspace, ∀ A A' χ, agreesOffJ J A A' →
      weightWJ n x y J (A, χ) = weightWJ n x y J (A', χ) := by
    intro J hJ A A' χ h
    have hJne : J.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hJ).2]; norm_num)
    have hred := pairRedIndepSet_of_agreesOffJ (x := x) (y := y) hJne χ h
    unfold weightWJ
    by_cases hsub : J ⊆ pairRedIndepSet n x y A χ
    · have hsub' := hred.1.mp hsub
      have hIeq := (hred.2 hsub).2.2.2.2
      have hpre := goodPreimageOffJ_of_agreesOffJ (n := n) (D := D_pair n) (K := K_pair n) h
      have hpath : (∀ u ∈ J, hasGoodPathJ n x y J A χ u) ↔
          (∀ u ∈ J, hasGoodPathJ n x y J A' χ u) :=
        forall₂_congr fun u hu => (path_and_badTargetJ_of_agreesOffJ hJne χ h hu).1 hsub |>.1
      dsimp only
      rw [hIeq]
      refine if_congr ?_ rfl rfl
      exact ⟨fun ⟨_, b, c, d⟩ => ⟨hsub', b, hpre.mp c, hpath.mp d⟩,
        fun ⟨_, b, c, d⟩ => ⟨hsub', b, hpre.mpr c, hpath.mpr d⟩⟩
    · have hsub' : ¬ J ⊆ pairRedIndepSet n x y A' χ := fun h' => hsub (hred.1.mpr h')
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h' => absurd h'.1 hsub),
          ite_eq_right_iff.mpr (fun h' => absurd h'.1 hsub')]
  have hsum_WJ_le_one : ∀ p : BinaryDFA n × (Fin n → Bool), ∑ J ∈ Jspace, weightWJ n x y J p ≤ 1 := by
    intro p
    let I := pairRedIndepSet n x y p.1 p.2
    have hsubI : I.powersetCard 300 ⊆ Jspace := fun J hJ =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hJ).2⟩
    have hzero : ∀ J ∈ Jspace, J ∉ I.powersetCard 300 → weightWJ n x y J p = 0 := by
      intro J hJ hnot
      have hnotSub : ¬ J ⊆ I := fun hs => hnot (Finset.mem_powersetCard.mpr
        ⟨hs, (Finset.mem_powersetCard.mp hJ).2⟩)
      unfold weightWJ
      exact ite_eq_right_iff.mpr fun h' => absurd h'.1 hnotSub
    rw [← Finset.sum_subset hsubI hzero]
    calc ∑ J ∈ I.powersetCard 300, weightWJ n x y J p
        ≤ ∑ _J ∈ I.powersetCard 300, ((I.card.choose 300 : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun J _ => ?_
          unfold weightWJ; split_ifs
          · exact le_rfl
          · positivity
      _ = ((I.card.choose 300 : ℕ) : ℝ) * ((I.card.choose 300 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ 1 := by
          by_cases hc0 : I.card.choose 300 = 0
          · simp [hc0]
          · rw [mul_inv_cancel₀ (by exact_mod_cast hc0)]
  have hmain : (dfaColorProb n θ h0 h1).prob (fun p =>
      globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
      M_min_pair n ≤ ((pairRedIndepSet n x y p.1 p.2).card : ℝ)) ≤
      2 * (B_pair n / (n : ℝ)) ^ 300 := by
    have hhalf_le : (1 / 2 : ℝ) * (dfaColorProb n θ h0 h1).prob (fun p =>
        globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
        M_min_pair n ≤ ((pairRedIndepSet n x y p.1 p.2).card : ℝ)) ≤
        (B_pair n / (n : ℝ)) ^ 300 := by
      have hlhs : (1 / 2 : ℝ) * (dfaColorProb n θ h0 h1).prob (fun p =>
          globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
          M_min_pair n ≤ ((pairRedIndepSet n x y p.1 p.2).card : ℝ)) =
          (dfaColorProb n θ h0 h1).expect (fun p =>
            if globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
              M_min_pair n ≤ ((pairRedIndepSet n x y p.1 p.2).card : ℝ) then (1 / 2 : ℝ) else 0) := by
        rw [FinProb.prob_eq_expect_indicator, ← FinProb.expect_const_mul]
        congr 1; funext p; split_ifs <;> ring
      rw [hlhs]
      calc (dfaColorProb n θ h0 h1).expect (fun p =>
            if globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
              M_min_pair n ≤ ((pairRedIndepSet n x y p.1 p.2).card : ℝ) then (1 / 2 : ℝ) else 0)
          ≤ (dfaColorProb n θ h0 h1).expect (fun p => ∑ J ∈ Jspace, weightWJ n x y J p *
              (if ∀ u ∈ J, p.1 true u ∈ badTargetJ n x y J p.1 p.2 u then (1 : ℝ) else 0)) := by
            refine FinProb.expect_mono _ fun p => ?_
            split_ifs with hp
            · exact pair_goodJ_pointwise hn x y hxy p hp
            · exact Finset.sum_nonneg fun J hJ =>
                mul_nonneg (hWJ_nonneg J hJ p) (by split_ifs <;> norm_num)
        _ = ∑ J ∈ Jspace, (dfaColorProb n θ h0 h1).expect (fun p => weightWJ n x y J p *
              (if ∀ u ∈ J, p.1 true u ∈ badTargetJ n x y J p.1 p.2 u then (1 : ℝ) else 0)) :=
            FinProb.expect_sum _ _ _
        _ ≤ ∑ J ∈ Jspace, (dfaColorProb n θ h0 h1).expect (weightWJ n x y J) *
              (B_pair n / (n : ℝ)) ^ 300 := by
            refine Finset.sum_le_sum fun J hJ => ?_
            have hJc : J.card = 300 := (Finset.mem_powersetCard.mp hJ).2
            have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
            have hcond := dfaColorProb_cond_J n θ h0 h1 J (weightWJ n x y J) (hWJ_nonneg J hJ)
              (hWJ_inv J hJ) (fun p u => badTargetJ n x y J p.1 p.2 u)
              (fun A A' χ u huJ h => (path_and_badTargetJ_of_agreesOffJ hJne χ h huJ).2)
              (B_pair n) (fun p u _ => card_badTargetJ_le hn x y hJc p.1 p.2 u)
            rwa [hJc] at hcond
        _ = (∑ J ∈ Jspace, (dfaColorProb n θ h0 h1).expect (weightWJ n x y J)) *
              (B_pair n / (n : ℝ)) ^ 300 := (Finset.sum_mul _ _ _).symm
        _ = (dfaColorProb n θ h0 h1).expect (fun p => ∑ J ∈ Jspace, weightWJ n x y J p) *
              (B_pair n / (n : ℝ)) ^ 300 := by rw [FinProb.expect_sum]
        _ ≤ 1 * (B_pair n / (n : ℝ)) ^ 300 := by
            gcongr
            calc (dfaColorProb n θ h0 h1).expect (fun p => ∑ J ∈ Jspace, weightWJ n x y J p)
                ≤ (dfaColorProb n θ h0 h1).expect (fun _ => (1 : ℝ)) :=
                  FinProb.expect_mono _ hsum_WJ_le_one
              _ = 1 := FinProb.expect_const _ 1
        _ = (B_pair n / (n : ℝ)) ^ 300 := one_mul _
    linarith only [hhalf_le]
  have hchernoff := prob_pairRedIndepSet_lt n hn x y hxy h0 h1
  have hsplit : (dfaColorProb n θ h0 h1).prob
      (fun p => globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1) ≤
      (dfaColorProb n θ h0 h1).prob (fun p =>
        globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
        M_min_pair n ≤ ((pairRedIndepSet n x y p.1 p.2).card : ℝ)) +
      (dfaColorProb n θ h0 h1).prob (fun p =>
        globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
        ((pairRedIndepSet n x y p.1 p.2).card : ℝ) < M_min_pair n) := by
    calc _ ≤ (dfaColorProb n θ h0 h1).prob (fun p =>
            (globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
              M_min_pair n ≤ ((pairRedIndepSet n x y p.1 p.2).card : ℝ)) ∨
            (globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n x y p.1 ∧
              ((pairRedIndepSet n x y p.1 p.2).card : ℝ) < M_min_pair n)) := by
          refine FinProb.prob_mono _ fun p ⟨hg, hnm⟩ => ?_
          rcases le_or_gt (M_min_pair n) ((pairRedIndepSet n x y p.1 p.2).card : ℝ) with hge | hlt
          · exact Or.inl ⟨hg, hnm, hge⟩
          · exact Or.inr ⟨hg, hnm, hlt⟩
      _ ≤ _ := FinProb.prob_or_le _ _ _
  exact le_trans hsplit (le_trans (add_le_add hmain hchernoff) (two_mul_B_pair_div_pow_300_le hn))

/-- Theorem 7.1: `P(E_pair^c \ C_{≤ 3}) ≤ 6 × 10^5 / n⁴` for all `n ≥ N₀ = 2^500`. -/
theorem theorem7_1_pair_sync (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    (dfaProb n).prob (fun A => ¬ pairSyncEvent n A ∧ ¬ hasSmallClosedSet 3 A) ≤
      600000 / ((n : ℝ) ^ 4) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith
  have h0 : 0 ≤ 1 - p0Pair n := by
    unfold p0Pair
    have : (n : ℝ) ^ (-(3 : ℝ) / 20) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    linarith
  have h1 : 1 - p0Pair n ≤ 1 := by
    unfold p0Pair
    have : 0 ≤ (n : ℝ) ^ (-(3 : ℝ) / 20) := by positivity
    linarith
  rw [dfaProb_eq_dfaColorProb_fst (1 - p0Pair n) h0 h1]
  -- Split into `¬ globalGoodPair ∧ ¬ hasSmallClosedSet 3` and `globalGoodPair ∧ ¬ pairSyncEvent`.
  have hsplit : (dfaColorProb n (1 - p0Pair n) h0 h1).prob
      (fun p => ¬ pairSyncEvent n p.1 ∧ ¬ hasSmallClosedSet 3 p.1) ≤
      (dfaColorProb n (1 - p0Pair n) h0 h1).prob
        (fun p => ¬ globalGoodPair n p.1 p.2 ∧ ¬ hasSmallClosedSet 3 p.1) +
      (dfaColorProb n (1 - p0Pair n) h0 h1).prob
        (fun p => globalGoodPair n p.1 p.2 ∧ ¬ pairSyncEvent n p.1) := by
    calc _ ≤ (dfaColorProb n (1 - p0Pair n) h0 h1).prob (fun p =>
            (¬ globalGoodPair n p.1 p.2 ∧ ¬ hasSmallClosedSet 3 p.1) ∨
            (globalGoodPair n p.1 p.2 ∧ ¬ pairSyncEvent n p.1)) := by
          refine FinProb.prob_mono _ fun p ⟨hnp, hn3⟩ => ?_
          by_cases hg : globalGoodPair n p.1 p.2
          · exact Or.inr ⟨hg, hnp⟩
          · exact Or.inl ⟨hg, hn3⟩
      _ ≤ _ := FinProb.prob_or_le _ _ _
  -- Part A: Global failure probability `≤ 507000 / n^4`.
  have hglob_fail : (dfaColorProb n (1 - p0Pair n) h0 h1).prob
      (fun p => ¬ globalGoodPair n p.1 p.2 ∧ ¬ hasSmallClosedSet 3 p.1) ≤
      507000 / ((n : ℝ) ^ 4) := by
    have h1_4 : ∀ A : BinaryDFA n, ¬ hasSmallClosedSet 3 A → hasSmallClosedSet 4 A → hasClosedSetOfCard 4 A := by
      rintro A hn3 ⟨k, hk1, hk4, hk⟩
      by_cases h4 : k = 4
      · exact h4 ▸ hk
      · exact absurd ⟨k, hk1, by omega, hk⟩ hn3
    have hd1_le_D : d1Pair n ≤ D_pair n := by
      have hlog2 : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
      have h1' : (d1Pair n : ℝ) ≤ (23 / 20 : ℝ) * log2Real n := Nat.floor_le (by linarith)
      have h2' : (9 : ℝ) * log2Real n ≤ (D_pair n : ℝ) := Nat.le_ceil _
      have : (d1Pair n : ℝ) ≤ (D_pair n : ℝ) := by linarith only [h1', h2', hlog2]
      exact_mod_cast this
    have hpre_mono : ∀ A, goodPreimageEvent n (D_pair n) (K_pair n) A →
        goodPreimageEvent n (d1Pair n) (K_pair n) A := fun A h z w hw1 hwd1 =>
      h z w hw1 (le_trans hwd1 hd1_le_D)
    have hcover : ∀ p : BinaryDFA n × (Fin n → Bool),
        (¬ globalGoodPair n p.1 p.2 ∧ ¬ hasSmallClosedSet 3 p.1) →
        hasClosedSetOfCard 4 p.1 ∨
        ¬ midExpandEvent n p.1 ∨
        ¬ largeExpandEvent n p.1 ∨
        (¬ hasSmallClosedSet 4 p.1 ∧ midExpandEvent n p.1 ∧
          40 * Real.log (n : ℝ) < ((trapVertices p.1 4).card : ℝ)) ∨
        ¬ goodPreimageEvent n (D_pair n) (K_pair n) p.1 ∨
        (goodPreimageEvent n (d1Pair n) (K_pair n) p.1 ∧
          2 * (n : ℝ) ^ ((47 : ℝ) / 25) <
            ((Finset.univ \ denseBlueSyncSet p.1 p.2 (d1Pair n)).card : ℝ)) := by
      rintro p ⟨hng, hn3⟩
      by_cases h4 : hasSmallClosedSet 4 p.1
      · exact Or.inl (h1_4 p.1 hn3 h4)
      · by_cases hmid : midExpandEvent n p.1
        · by_cases hlarge : largeExpandEvent n p.1
          · by_cases htrap : ((trapVertices p.1 4).card : ℝ) ≤ 40 * Real.log (n : ℝ)
            · by_cases hpre : goodPreimageEvent n (D_pair n) (K_pair n) p.1
              · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpre_mono p.1 hpre, ?_⟩))))
                by_contra hle
                push Not at hle
                exact hng ⟨h4, hmid, hlarge, htrap, hpre, hle⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpre))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hmid, lt_of_not_ge htrap⟩)))
          · exact Or.inr (Or.inr (Or.inl hlarge))
        · exact Or.inr (Or.inl hmid)
    have hunion : (dfaColorProb n (1 - p0Pair n) h0 h1).prob
        (fun p => ¬ globalGoodPair n p.1 p.2 ∧ ¬ hasSmallClosedSet 3 p.1) ≤
        (dfaProb n).prob (hasClosedSetOfCard 4) +
        (dfaProb n).prob (fun A => ¬ midExpandEvent n A) +
        (dfaProb n).prob (fun A => ¬ largeExpandEvent n A) +
        (dfaProb n).prob (fun A => ¬ hasSmallClosedSet 4 A ∧ midExpandEvent n A ∧
          40 * Real.log (n : ℝ) < ((trapVertices A 4).card : ℝ)) +
        (dfaProb n).prob (fun A => ¬ goodPreimageEvent n (D_pair n) (K_pair n) A) +
        (dfaColorProb n (1 - p0Pair n) h0 h1).prob (fun p =>
          goodPreimageEvent n (d1Pair n) (K_pair n) p.1 ∧
          2 * (n : ℝ) ^ ((47 : ℝ) / 25) <
            ((Finset.univ \ denseBlueSyncSet p.1 p.2 (d1Pair n)).card : ℝ)) := by
      let P := dfaColorProb n (1 - p0Pair n) h0 h1
      let E1 (p : BinaryDFA n × (Fin n → Bool)) := hasClosedSetOfCard 4 p.1
      let E2 (p : BinaryDFA n × (Fin n → Bool)) := ¬ midExpandEvent n p.1
      let E3 (p : BinaryDFA n × (Fin n → Bool)) := ¬ largeExpandEvent n p.1
      let E4 (p : BinaryDFA n × (Fin n → Bool)) :=
        ¬ hasSmallClosedSet 4 p.1 ∧ midExpandEvent n p.1 ∧
        40 * Real.log (n : ℝ) < ((trapVertices p.1 4).card : ℝ)
      let E5 (p : BinaryDFA n × (Fin n → Bool)) := ¬ goodPreimageEvent n (D_pair n) (K_pair n) p.1
      let E6 (p : BinaryDFA n × (Fin n → Bool)) :=
        goodPreimageEvent n (d1Pair n) (K_pair n) p.1 ∧
        2 * (n : ℝ) ^ ((47 : ℝ) / 25) <
          ((Finset.univ \ denseBlueSyncSet p.1 p.2 (d1Pair n)).card : ℝ)
      have h0' := FinProb.prob_mono P hcover
      have h1' := FinProb.prob_or_le P E1 (fun p => E2 p ∨ E3 p ∨ E4 p ∨ E5 p ∨ E6 p)
      have h2' := FinProb.prob_or_le P E2 (fun p => E3 p ∨ E4 p ∨ E5 p ∨ E6 p)
      have h3' := FinProb.prob_or_le P E3 (fun p => E4 p ∨ E5 p ∨ E6 p)
      have h4' := FinProb.prob_or_le P E4 (fun p => E5 p ∨ E6 p)
      have h5' := FinProb.prob_or_le P E5 E6
      have hP1 : P.prob E1 = (dfaProb n).prob (hasClosedSetOfCard 4) :=
        (dfaProb_eq_dfaColorProb_fst (n := n) (1 - p0Pair n) h0 h1 (hasClosedSetOfCard 4)).symm
      have hP2 : P.prob E2 = (dfaProb n).prob (fun A => ¬ midExpandEvent n A) :=
        (dfaProb_eq_dfaColorProb_fst (n := n) (1 - p0Pair n) h0 h1 (fun A => ¬ midExpandEvent n A)).symm
      have hP3 : P.prob E3 = (dfaProb n).prob (fun A => ¬ largeExpandEvent n A) :=
        (dfaProb_eq_dfaColorProb_fst (n := n) (1 - p0Pair n) h0 h1 (fun A => ¬ largeExpandEvent n A)).symm
      have hP4 : P.prob E4 = (dfaProb n).prob (fun A => ¬ hasSmallClosedSet 4 A ∧
          midExpandEvent n A ∧ 40 * Real.log (n : ℝ) < ((trapVertices A 4).card : ℝ)) :=
        (dfaProb_eq_dfaColorProb_fst (n := n) (1 - p0Pair n) h0 h1 (fun A => ¬ hasSmallClosedSet 4 A ∧
          midExpandEvent n A ∧ 40 * Real.log (n : ℝ) < ((trapVertices A 4).card : ℝ))).symm
      have hP5 : P.prob E5 = (dfaProb n).prob (fun A => ¬ goodPreimageEvent n (D_pair n) (K_pair n) A) :=
        (dfaProb_eq_dfaColorProb_fst (n := n) (1 - p0Pair n) h0 h1 (fun A => ¬ goodPreimageEvent n (D_pair n) (K_pair n) A)).symm
      linarith only [h0', h1', h2', h3', h4', h5', hP1, hP2, hP3, hP4, hP5]
    have hb1 := prob_hasClosedSetOfCard_four n hn
    have hb2 := prob_not_midExpandEvent n hn
    have hb3 := prob_not_largeExpandEvent n hn
    have hb4 := prob_trapVertices_gt n hn
    have hn2 : 2 ≤ n := by
      have : (2 : ℝ) ≤ (n : ℝ) := by simpa using two_pow_le_of_N0 hn (k := 1) (by norm_num)
      exact_mod_cast this
    have hb5 := prob_not_G_pre_Dpair n hn2
    have hb6 := prob_not_denseBlueSync n hn h0 h1
    have hn10 : (n : ℝ) ^ (-(10 : ℤ)) ≤ 1 / ((n : ℝ) ^ 4) := by
      rw [one_div, ← zpow_natCast (n : ℝ) 4, ← zpow_neg]
      exact zpow_le_zpow_right₀ hn1 (by norm_num)
    have hn12 : (n : ℝ) ^ (-(12 : ℤ)) ≤ 1 / ((n : ℝ) ^ 4) := by
      rw [one_div, ← zpow_natCast (n : ℝ) 4, ← zpow_neg]
      exact zpow_le_zpow_right₀ hn1 (by norm_num)
    have hsum_num : 2731 / (n : ℝ) ^ 4 + 504000 / (n : ℝ) ^ 4 +
        1 / (n : ℝ) ^ 4 + 1 / (n : ℝ) ^ 4 + 1 / (n : ℝ) ^ 4 + 1 / (n : ℝ) ^ 4 ≤
        507000 / (n : ℝ) ^ 4 := by
      have hpos4 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos hn_pos 4
      rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
      gcongr; norm_num
    linarith only [hunion, hb1, hb2, hb3, hb4, hb5, hb6, hn10, hn12, hsum_num]
  -- Part B: Union bound over all `x ≠ y` gives `≤ n^2 * n^{-6} = 1 / n^4`.
  have hpair_fail : (dfaColorProb n (1 - p0Pair n) h0 h1).prob
      (fun p => globalGoodPair n p.1 p.2 ∧ ¬ pairSyncEvent n p.1) ≤
      1 / ((n : ℝ) ^ 4) := by
    let OffDiag : Finset (Fin n × Fin n) := Finset.univ.filter (fun q => q.1 ≠ q.2)
    have hsub : ∀ p : BinaryDFA n × (Fin n → Bool),
        (globalGoodPair n p.1 p.2 ∧ ¬ pairSyncEvent n p.1) →
        ∃ q ∈ OffDiag, globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n q.1 q.2 p.1 := by
      rintro p ⟨hg, hnp⟩
      unfold pairSyncEvent at hnp
      push Not at hnp
      rcases hnp with ⟨x, y, hxy_fail⟩
      have hne : x ≠ y := by
        intro heq; subst heq
        exact hxy_fail [] (by have := log2Real_ge_500 hn; simp; linarith) rfl
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hg,
        fun ⟨w, hw, hm⟩ => hxy_fail w hw hm⟩
    calc (dfaColorProb n (1 - p0Pair n) h0 h1).prob
          (fun p => globalGoodPair n p.1 p.2 ∧ ¬ pairSyncEvent n p.1)
        ≤ (dfaColorProb n (1 - p0Pair n) h0 h1).prob (fun p =>
            ∃ q ∈ OffDiag, globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n q.1 q.2 p.1) :=
          FinProb.prob_mono _ hsub
      _ ≤ ∑ q ∈ OffDiag, (dfaColorProb n (1 - p0Pair n) h0 h1).prob
            (fun p => globalGoodPair n p.1 p.2 ∧ ¬ pairMerges n q.1 q.2 p.1) :=
          FinProb.prob_exists_finset_le _ _ _
      _ ≤ ∑ _q ∈ OffDiag, (n : ℝ) ^ (-(6 : ℤ)) :=
          Finset.sum_le_sum fun q hq =>
            prob_pair_sync_fail_fixed n hn q.1 q.2 (Finset.mem_filter.mp hq).2 h0 h1
      _ = (OffDiag.card : ℝ) * (n : ℝ) ^ (-(6 : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 2) * (n : ℝ) ^ (-(6 : ℤ)) := by
          gcongr
          have hc : OffDiag.card ≤ n * n := by
            calc OffDiag.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
                  Finset.card_filter_le _ _
              _ = n * n := by simp
          have hcR : (OffDiag.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hc
          linarith only [hcR]
      _ = 1 / ((n : ℝ) ^ 4) := by
          rw [← zpow_natCast (n : ℝ) 2, ← zpow_add₀ (ne_of_gt hn_pos)]
          norm_num [zpow_neg, one_div]
  have hfinal : 507000 / ((n : ℝ) ^ 4) + 1 / ((n : ℝ) ^ 4) ≤ 600000 / ((n : ℝ) ^ 4) := by
    have hpos4 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos hn_pos 4
    rw [← add_div]; gcongr; norm_num
  linarith only [hsplit, hglob_fail, hpair_fail, hfinal]

/-! ## Proposition 7.2(1): Backward BFS & `O(n^{-4})` Reachability on `S ∩ C_{≤ 3}` -/

/-- Backward BFS ball `B_d^-(T)` of states reaching `T` in at most `d` steps. -/
private def backBall {n : ℕ} (A : BinaryDFA n) (T : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => T
  | d + 1 =>
    let B := backBall A T d
    B ∪ Finset.univ.filter (fun v => A false v ∈ B ∨ A true v ∈ B)

/-- Backward BFS layer `L_d^-(T)`: states at exact distance `d` to `T`. -/
private def backLayer {n : ℕ} (A : BinaryDFA n) (T : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => T
  | d + 1 => backBall A T (d + 1) \ backBall A T d

/-- Unreached states `U_d = [n] \ B_d^-(T)`. -/
private def backRem {n : ℕ} (A : BinaryDFA n) (T : Finset (Fin n)) (d : ℕ) : Finset (Fin n) :=
  Finset.univ \ backBall A T d

private lemma backBall_subset_succ {n : ℕ} (A : BinaryDFA n) (T : Finset (Fin n)) (d : ℕ) :
    backBall A T d ⊆ backBall A T (d + 1) :=
  Finset.subset_union_left

private lemma backBall_mono {n : ℕ} (A : BinaryDFA n) (T : Finset (Fin n)) {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) : backBall A T d₁ ⊆ backBall A T d₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (backBall_subset_succ A T _)

private lemma mem_backBall_iff {n : ℕ} (A : BinaryDFA n) (T : Finset (Fin n)) (d : ℕ) (x : Fin n) :
    x ∈ backBall A T d ↔ ∃ w : List Bool, w.length ≤ d ∧ applyWord A w x ∈ T := by
  induction d generalizing x with
  | zero =>
    simp only [backBall, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun hx => ⟨[], rfl, hx⟩, fun ⟨w, hw, hx⟩ => by subst hw; exact hx⟩
  | succ d ih =>
    simp only [backBall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hx | hstep)
      · obtain ⟨w, hw, hT⟩ := (ih x).mp hx
        exact ⟨w, by omega, hT⟩
      · rcases hstep with hf | ht
        · obtain ⟨w, hw, hT⟩ := (ih (A false x)).mp hf
          exact ⟨false :: w, by simp; omega, hT⟩
        · obtain ⟨w, hw, hT⟩ := (ih (A true x)).mp ht
          exact ⟨true :: w, by simp; omega, hT⟩
    · rintro ⟨w, hw, hT⟩
      cases w with
      | nil => exact Or.inl ((ih x).mpr ⟨[], by simp, hT⟩)
      | cons c ws =>
        simp only [List.length_cons, applyWord_cons] at hw hT
        right
        cases c
        · exact Or.inl ((ih (A false x)).mpr ⟨ws, by omega, hT⟩)
        · exact Or.inr ((ih (A true x)).mpr ⟨ws, by omega, hT⟩)

/-- Every state in a synchronizing DFA reaches any nonempty closed set `T`. -/
private lemma exists_word_mem_closed_of_sync {n : ℕ} {A : BinaryDFA n} (hA : IsSynchronizing A)
    {T : Finset (Fin n)} (hTne : T.Nonempty) (hTclosed : IsClosedSet A T) (x : Fin n) :
    ∃ w : List Bool, applyWord A w x ∈ T := by
  rcases hA with ⟨w, target, htarget⟩
  rcases hTne with ⟨t₀, ht₀⟩
  have hmem : ∀ u : List Bool, ∀ t ∈ T, applyWord A u t ∈ T := by
    intro u
    induction u with
    | nil => intro t ht; exact ht
    | cons c us ih =>
      intro t ht
      exact ih (A c t) (hTclosed c t ht)
  have ht_in : target ∈ T := by
    rw [← htarget t₀]
    exact hmem w t₀ ht₀
  exact ⟨w, by rw [htarget x]; exact ht_in⟩

/-- In a synchronizing DFA with nonempty closed `T`, any nonempty subset disjoint from `T`
has `outBoundary A U ≥ 1`. -/
private lemma one_le_outBoundary_of_disjoint_closed {n : ℕ} {A : BinaryDFA n}
    (hA : IsSynchronizing A) {T U : Finset (Fin n)} (hTne : T.Nonempty)
    (hTclosed : IsClosedSet A T) (hUne : U.Nonempty) (hdisj : Disjoint U T) :
    1 ≤ outBoundary A U := by
  by_contra h0
  have hzero : outBoundary A U = 0 := by omega
  have hUclosed : IsClosedSet A U := (outBoundary_eq_zero_iff_isClosedSet A U).mp hzero
  rcases hUne with ⟨u₀, hu₀⟩
  obtain ⟨w, hw⟩ := exists_word_mem_closed_of_sync hA hTne hTclosed u₀
  have hu_in : ∀ u : List Bool, ∀ x ∈ U, applyWord A u x ∈ U := by
    intro u
    induction u with
    | nil => intro x hx; exact hx
    | cons c us ih => intro x hx; exact ih (A c x) (hUclosed c x hx)
  exact Finset.disjoint_left.mp hdisj (hu_in w u₀ hu₀) hw

/-- Backward BFS step containment: `U_{t} ⊔ (N^+(U_t) \ U_t) ⊆ U_{t-1}`. -/
private lemma backRem_card_add_outBoundary_le {n : ℕ} (A : BinaryDFA n) (T : Finset (Fin n))
    (t : ℕ) :
    (backRem A T (t + 1)).card + outBoundary A (backRem A T (t + 1)) ≤
      (backRem A T t).card := by
  have hdisj : Disjoint (backRem A T (t + 1))
      (outNeighborhood A (backRem A T (t + 1)) \ backRem A T (t + 1)) :=
    disjoint_sdiff_self_right
  have hsub : backRem A T (t + 1) ∪
      (outNeighborhood A (backRem A T (t + 1)) \ backRem A T (t + 1)) ⊆ backRem A T t := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy1 | hy2
    · rw [backRem, Finset.mem_sdiff] at hy1 ⊢
      exact ⟨Finset.mem_univ _, fun h => hy1.2 (backBall_subset_succ A T t h)⟩
    · rw [Finset.mem_sdiff] at hy2
      rw [backRem, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hyt => ?_⟩
      simp only [outNeighborhood, Finset.mem_union, Finset.mem_image] at hy2
      rcases hy2.1 with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · rw [backRem, Finset.mem_sdiff] at hv
        apply hv.2
        simp only [backBall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl hyt)
      · rw [backRem, Finset.mem_sdiff] at hv
        apply hv.2
        simp only [backBall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr hyt)
  rw [outBoundary, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

/-- Phase 3 deterministic completion: on `IsSynchronizing ∧ largeExpandEvent`, once
`|U_{d₂}| ≤ n / 20`, every state reaches `T` within `d₂ + ⌈7.3 log₂ n⌉ + 20` steps. -/
private lemma phase3_reach_of_largeExpand {n : ℕ} (hn : N0 ≤ n) {A : BinaryDFA n}
    (hA : IsSynchronizing A) (hexp : largeExpandEvent n A)
    {T : Finset (Fin n)} (hTne : T.Nonempty) (hTclosed : IsClosedSet A T)
    {d₂ : ℕ} (hu : (backRem A T d₂).card ≤ n / 20) :
    backRem A T (d₂ + (Nat.ceil ((73 / 10 : ℝ) * log2Real n) + 20)) = ∅ := by
  set D₃ := Nat.ceil ((73 / 10 : ℝ) * log2Real n)
  by_contra hne
  have hpos_end : 1 ≤ (backRem A T (d₂ + (D₃ + 20))).card :=
    Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  -- For any t ≥ d₂, |U_t| ≤ n / 20
  have hrem_le : ∀ t ≥ d₂, (backRem A T t).card ≤ n / 20 := fun t ht => by
    have hsub : backRem A T t ⊆ backRem A T d₂ :=
      Finset.sdiff_subset_sdiff Subset.rfl (backBall_mono A T ht)
    exact (Finset.card_le_card hsub).trans hu
  -- Every nonempty U_t is disjoint from T, so d^+(U_t) ≥ 1
  have hd1 : ∀ t, 1 ≤ (backRem A T (t + 1)).card →
      (backRem A T (t + 1)).card + 1 ≤ (backRem A T t).card := by
    intro t hpos
    have hdisj : Disjoint (backRem A T (t + 1)) T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      exact (Finset.mem_sdiff.mp hx).2 (backBall_mono A T (Nat.zero_le _) hxT)
    have h1 := one_le_outBoundary_of_disjoint_closed hA hTne hTclosed
      (Finset.card_pos.mp hpos) hdisj
    have h2 := backRem_card_add_outBoundary_le A T t
    omega
  -- Going backwards 19 steps from d₂ + D₃ + 20 reaches size ≥ 20 at d₂ + D₃ + 1
  have hge20 : 20 ≤ (backRem A T (d₂ + D₃ + 1)).card := by
    suffices ∀ k ≤ 19, 1 + k ≤ (backRem A T (d₂ + D₃ + 20 - k)).card by
      simpa using this 19 (le_rfl)
    intro k hk
    induction k with
    | zero => simpa [Nat.add_assoc] using hpos_end
    | succ k ih =>
      have hk1 : k ≤ 19 := by omega
      have hprev := ih hk1
      have hidx : d₂ + D₃ + 20 - k = (d₂ + D₃ + 20 - (k + 1)) + 1 := by omega
      rw [hidx] at hprev
      have hstep := hd1 (d₂ + D₃ + 20 - (k + 1)) (by omega)
      omega
  -- Going backwards D₃ steps from d₂ + D₃ + 1 multiplies size by ≥ 11/10 at each step
  have hgeom : ∀ k ≤ D₃,
      (20 : ℝ) * (11 / 10 : ℝ) ^ k ≤ ((backRem A T (d₂ + D₃ + 1 - k)).card : ℝ) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, mul_one]
      exact_mod_cast hge20
    | succ k ih =>
      have hprev := ih (by omega)
      have hidx : d₂ + D₃ + 1 - k = (d₂ + D₃ + 1 - (k + 1)) + 1 := by omega
      rw [hidx] at hprev
      set t := d₂ + D₃ + 1 - (k + 1)
      have h20 : 20 ≤ (backRem A T (t + 1)).card := by
        have h1 : (1 : ℝ) ≤ (11 / 10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h2 : (20 : ℝ) ≤ ((backRem A T (t + 1)).card : ℝ) := by nlinarith only [hprev, h1]
        exact_mod_cast h2
      have hle05 : ((backRem A T (t + 1)).card : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
        have h1 := hrem_le (t + 1) (by omega)
        have h2 : (backRem A T (t + 1)).card * 20 ≤ n :=
          (Nat.le_div_iff_mul_le (by norm_num : 0 < 20)).mp h1
        have h3 : ((backRem A T (t + 1)).card : ℝ) * 20 ≤ (n : ℝ) := by exact_mod_cast h2
        linarith only [h3]
      have hbd := hexp (backRem A T (t + 1)) h20 hle05
      have hstep := backRem_card_add_outBoundary_le A T t
      have hstepN : (backRem A T (t + 1)).card + ((backRem A T (t + 1)).card + 9) / 10 ≤
          (backRem A T t).card := by omega
      have hmul10 : 11 * (backRem A T (t + 1)).card ≤ 10 * (backRem A T t).card := by omega
      have hmul10R : (11 / 10 : ℝ) * ((backRem A T (t + 1)).card : ℝ) ≤
          ((backRem A T t).card : ℝ) := by
        have : (11 : ℝ) * ((backRem A T (t + 1)).card : ℝ) ≤
            (10 : ℝ) * ((backRem A T t).card : ℝ) := by exact_mod_cast hmul10
        linarith only [this]
      calc (20 : ℝ) * (11 / 10 : ℝ) ^ (k + 1)
          = (11 / 10 : ℝ) * ((20 : ℝ) * (11 / 10 : ℝ) ^ k) := by ring
        _ ≤ (11 / 10 : ℝ) * ((backRem A T (t + 1)).card : ℝ) := by gcongr
        _ ≤ ((backRem A T t).card : ℝ) := hmul10R
  have hD3 := hgeom D₃ le_rfl
  have hidx0 : d₂ + D₃ + 1 - D₃ = d₂ + 1 := by omega
  rw [hidx0] at hD3
  have hupper : ((backRem A T (d₂ + 1)).card : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
    have h1 := hrem_le (d₂ + 1) (by omega)
    have h2 : (backRem A T (d₂ + 1)).card * 20 ≤ n :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 20)).mp h1
    have h3 : ((backRem A T (d₂ + 1)).card : ℝ) * 20 ≤ (n : ℝ) := by exact_mod_cast h2
    linarith only [h3]
  -- Contradiction: 20 * (11/10)^D₃ > n ≥ 0.05 n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith only [this]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD3_ge : (73 / 10 : ℝ) * log2Real n ≤ (D₃ : ℝ) := Nat.le_ceil _
  -- (11/10)^8 > 2 (since 11^8 = 214358881 > 2 * 10^8), Wait: 11^7.3 = 2.005 > 2!
  -- Specifically (11/10)^73 > 2^10 = 1024! Check: (11/10)^73 = 1051.15 > 1024!
  have h11_73 : (2 : ℝ) ^ (10 : ℕ) ≤ (11 / 10 : ℝ) ^ (73 : ℕ) := by norm_num
  have hlog11 : (10 / 73 : ℝ) * Real.log 2 ≤ Real.log (11 / 10 : ℝ) := by
    have h := Real.log_le_log (by positivity) h11_73
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith only [h]
  have hexp_ge : (n : ℝ) ≤ (11 / 10 : ℝ) ^ D₃ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have hlogn : Real.log (n : ℝ) ≤ (D₃ : ℝ) * Real.log (11 / 10 : ℝ) := by
      unfold log2Real at hD3_ge
      have h1 : (73 / 10 : ℝ) * (Real.log (n : ℝ) / Real.log 2) * Real.log (11 / 10 : ℝ) ≤
          (D₃ : ℝ) * Real.log (11 / 10 : ℝ) := by
        have hpos11 : 0 < Real.log (11 / 10 : ℝ) := Real.log_pos (by norm_num)
        exact mul_le_mul_of_nonneg_right hD3_ge (le_of_lt hpos11)
      have h2 : Real.log (n : ℝ) ≤
          (73 / 10 : ℝ) * (Real.log (n : ℝ) / Real.log 2) * Real.log (11 / 10 : ℝ) := by
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) := by
          have := log_ge_346 hn; linarith only [this]
        have hmul := mul_le_mul_of_nonneg_left hlog11
          (show 0 ≤ (73 / 10 : ℝ) * (Real.log (n : ℝ) / Real.log 2) by positivity)
        have hsimp : (73 / 10 : ℝ) * (Real.log (n : ℝ) / Real.log 2) *
            ((10 / 73 : ℝ) * Real.log 2) = Real.log (n : ℝ) := by
          field_simp
        linarith only [hmul, hsimp]
      linarith only [h1, h2]
    calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      _ ≤ Real.exp ((D₃ : ℝ) * Real.log (11 / 10 : ℝ)) := Real.exp_le_exp.mpr hlogn
      _ = Real.exp (Real.log (11 / 10 : ℝ) * (D₃ : ℝ)) := by rw [mul_comm]
  linarith only [hD3, hupper, hexp_ge, hn_pos]

/-! ### Exact Binomial Distribution & Potential Contraction for Backward BFS -/

/-- Distribution of `u` i.i.d. `Bernoulli(p)` trials on `Fin u → Bool`. -/
private noncomputable def binomProb (u : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinProb (Fin u → Bool) :=
  FinProb.pi (fun _ : Fin u => FinProb.bernoulli p hp0 hp1)

/-- Number of `true` coordinates in `x : Fin u → Bool`. -/
private def binomCount {u : ℕ} (x : Fin u → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin u => x i = true)).card

/-- Binomial expectation `E_{Y ~ Bin(u, p)}[f(Y)]`. -/
private noncomputable def binomExpect (u : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℕ → ℝ) : ℝ :=
  (binomProb u p hp0 hp1).expect (fun x => f (binomCount x))

/-- Exact PMF formula for `binomExpect`:
`E_{Y ~ Bin(u, p)}[f(Y)] = ∑_{k=0}^u C(u, k) p^k (1 - p)^{u - k} f(k)`. -/
private lemma binomExpect_eq_sum (u : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℕ → ℝ) :
    binomExpect u p hp0 hp1 f =
      ∑ k ∈ Finset.range (u + 1),
        (u.choose k : ℝ) * p ^ k * (1 - p) ^ (u - k) * f k := by
  unfold binomExpect binomProb FinProb.expect FinProb.pi FinProb.bernoulli
  -- Rewrite weight of x in terms of S = {i | x i = true}
  have hwt : ∀ x : Fin u → Bool,
      (∏ i : Fin u, if x i = true then p else 1 - p) =
        p ^ binomCount x * (1 - p) ^ (u - binomCount x) := by
    intro x
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun i : Fin u => x i = true)).card = binomCount x := rfl
    have h2 : (Finset.univ.filter (fun i : Fin u => ¬ x i = true)).card = u - binomCount x := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin u))) (p := fun i => x i = true)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      unfold binomCount
      omega
    rw [h1, h2]
  simp_rw [hwt]
  -- Group by binomCount x ∈ Finset.range (u + 1)
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin u → Bool)), binomCount x ∈ Finset.range (u + 1) := by
    intro x _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_univ _).trans (by simp)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hku : k ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin u → Bool => binomCount x = k),
      p ^ binomCount x * (1 - p) ^ (u - binomCount x) * f (binomCount x) =
        p ^ k * (1 - p) ^ (u - k) * f k := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Bijection between {x : Fin u → Bool | binomCount x = k} and powersetCard k univ
  have hcard : (Finset.univ.filter (fun x : Fin u → Bool => binomCount x = k)).card = u.choose k := by
    have hbij : (Finset.univ.filter (fun x : Fin u → Bool => binomCount x = k)).card =
        ((Finset.univ : Finset (Fin u)).powersetCard k).card := by
      refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i : Fin u => x i = true)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h
        funext i
        have hi : i ∈ Finset.univ.filter (fun j : Fin u => x₁ j = true) ↔
            i ∈ Finset.univ.filter (fun j : Fin u => x₂ j = true) := by rw [h]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
      · intro S hS
        rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
        refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold binomCount
          have heq : Finset.univ.filter (fun i : Fin u => decide (i ∈ S) = true) = S := by
            ext i; simp
          rw [heq, hScard]
        · ext i; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]; ring

/-- Exact binomial identity for `Φ(Y) = 1 / (Y + 1)`:
`E[1_{Y ≥ 1} / (Y + 1)] = (1 - (1 + u p) (1 - p)^u) / ((u + 1) p)` for `p > 0`. -/
private lemma binomExpect_inv_add_one (u : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    binomExpect u p (le_of_lt hp0) hp1 (fun y => if 1 ≤ y then (1 : ℝ) / ((y : ℝ) + 1) else 0) =
      (1 - (1 + (u : ℝ) * p) * (1 - p) ^ u) / (((u : ℝ) + 1) * p) := by
  rw [binomExpect_eq_sum]
  have hden : ((u : ℝ) + 1) * p ≠ 0 := by positivity
  rw [eq_div_iff hden, Finset.sum_mul]
  -- Each term k ≥ 1 gives C(u + 1, k + 1) p^(k + 1) (1 - p)^(u - k)
  have hterm : ∀ k ∈ Finset.range (u + 1),
      (u.choose k : ℝ) * p ^ k * (1 - p) ^ (u - k) *
        (if 1 ≤ k then (1 : ℝ) / ((k : ℝ) + 1) else 0) * (((u : ℝ) + 1) * p) =
      if 1 ≤ k then ((u + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ ((u + 1) - (k + 1))
      else 0 := by
    intro k _
    split_ifs with hk
    · have hch : (u + 1).choose (k + 1) * (k + 1) = (u + 1) * u.choose k := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (u + 1) (k + 1)
        have h2 := Nat.descFactorial_eq_factorial_mul_choose u k
        have h3 : (u + 1).descFactorial (k + 1) = (u + 1) * u.descFactorial k :=
          Nat.succ_descFactorial_succ u k
        have h4 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        have hpos : 0 < k.factorial := Nat.factorial_pos k
        have hmul : k.factorial * ((u + 1).choose (k + 1) * (k + 1)) =
            k.factorial * ((u + 1) * u.choose k) := by
          calc k.factorial * ((u + 1).choose (k + 1) * (k + 1))
              = (k + 1).factorial * (u + 1).choose (k + 1) := by rw [h4]; ring
            _ = (u + 1).descFactorial (k + 1) := h1.symm
            _ = (u + 1) * u.descFactorial k := h3
            _ = (u + 1) * (k.factorial * u.choose k) := by rw [h2]
            _ = k.factorial * ((u + 1) * u.choose k) := by ring
        exact Nat.eq_of_mul_eq_mul_left hpos hmul
      have hchR : ((u + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
          ((u : ℝ) + 1) * (u.choose k : ℝ) := by
        exact_mod_cast hch
      have hkpos : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hsub : (u + 1) - (k + 1) = u - k := by omega
      rw [hsub, pow_succ]
      field_simp
      calc (u.choose k : ℝ) * (1 - p) ^ (u - k) * ((u : ℝ) + 1)
          = (1 - p) ^ (u - k) * (((u : ℝ) + 1) * (u.choose k : ℝ)) := by ring
        _ = (1 - p) ^ (u - k) * (((u + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) := by rw [← hchR]
        _ = (1 - p) ^ (u - k) * ((k : ℝ) + 1) * ((u + 1).choose (k + 1) : ℝ) := by ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  -- Compare with binomial expansion of (p + (1 - p))^(u + 1) = 1
  have hbinom : ∑ j ∈ Finset.range (u + 2),
      ((u + 1).choose j : ℝ) * p ^ j * (1 - p) ^ ((u + 1) - j) = 1 := by
    have h1 := add_pow p (1 - p) (u + 1)
    rw [add_sub_cancel, one_pow] at h1
    trans ∑ m ∈ Finset.range (u + 1 + 1), p ^ m * (1 - p) ^ (u + 1 - m) * ↑((u + 1).choose m)
    · refine Finset.sum_congr rfl fun j _ => by ring
    · exact h1.symm
  -- Peel off j = 0 and j = 1 from Finset.range (u + 2)
  rw [Finset.sum_range_succ'] at hbinom
  rw [Finset.sum_range_succ'] at hbinom
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    Nat.add_sub_cancel_right] at hbinom
  have hch1 : ((u + 1).choose 1 : ℝ) = (u : ℝ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  rw [hch1, pow_one] at hbinom
  -- Also peel off k = 0 from LHS
  rw [Finset.sum_range_succ']
  have h0 : ¬ (1 ≤ 0) := by omega
  simp only [h0, ↓reduceIte, add_zero]
  have hge1 : ∀ k ∈ Finset.range u,
      (if 1 ≤ k + 1 then ((u + 1).choose (k + 1 + 1) : ℝ) * p ^ (k + 1 + 1) *
          (1 - p) ^ ((u + 1) - (k + 1 + 1)) else 0) =
      ((u + 1).choose (k + 1 + 1) : ℝ) * p ^ (k + 1 + 1) *
        (1 - p) ^ ((u + 1) - (k + 1 + 1)) := by
    intro k _
    simp
  rw [Finset.sum_congr rfl hge1]
  have halg : ((u : ℝ) + 1) * p * (1 - p) ^ u + (1 - p) ^ (u + 1) =
      (1 + (u : ℝ) * p) * (1 - p) ^ u := by
    rw [pow_succ]; ring
  linarith only [hbinom, halg]

/-- Potential contraction: for `s ≥ 1`, `u ≥ 19 * s` (which holds when `u ≥ 0.95 n`, `s ≤ 0.05 n`),
`(s + 1) * E_{Y ~ Bin(u, 1 - (u / (u + s))^2)}[1_{Y ≥ 1} / (Y + 1)] ≤ 3 / 4`. -/
private lemma binomExpect_potential_contraction {u s : ℕ} (hs : 1 ≤ s) (hu : 19 * s ≤ u) :
    let p : ℝ := 1 - ((u : ℝ) / ((u : ℝ) + (s : ℝ))) ^ 2
    have hp0 : 0 ≤ p := by
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have hle : (u : ℝ) / ((u : ℝ) + (s : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      have hnn : 0 ≤ (u : ℝ) / ((u : ℝ) + (s : ℝ)) := by positivity
      dsimp only [p]
      nlinarith only [hle, hnn]
    have hp1 : p ≤ 1 := by
      have : 0 ≤ ((u : ℝ) / ((u : ℝ) + (s : ℝ))) ^ 2 := sq_nonneg _
      dsimp only [p]
      linarith only [this]
    ((s : ℝ) + 1) *
      binomExpect u p hp0 hp1 (fun y => if 1 ≤ y then (1 : ℝ) / ((y : ℝ) + 1) else 0) ≤
      3 / 4 := by
  intro p hp0 hp1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hus_pos : (0 : ℝ) < (u : ℝ) + (s : ℝ) := by positivity
  have hp_pos : 0 < p := by
    have hlt : (u : ℝ) / ((u : ℝ) + (s : ℝ)) < 1 := (div_lt_one hus_pos).mpr (by linarith)
    have hnn : 0 ≤ (u : ℝ) / ((u : ℝ) + (s : ℝ)) := by positivity
    dsimp only [p]
    nlinarith only [hlt, hnn]
  rw [binomExpect_inv_add_one u hp_pos hp1]
  set μ : ℝ := (u : ℝ) * p
  -- 1. Lower bound μ ≥ 1.8525 * s = (741 / 400) * s
  have hratio : (19 / 20 : ℝ) ≤ (u : ℝ) / ((u : ℝ) + (s : ℝ)) := by
    rw [le_div_iff₀ hus_pos]
    have huR : (19 : ℝ) * (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith only [huR]
  have hμ_ge : (741 / 400 : ℝ) * (s : ℝ) ≤ μ := by
    have hident : μ = (s : ℝ) * (((u : ℝ) / ((u : ℝ) + (s : ℝ))) *
        (1 + (u : ℝ) / ((u : ℝ) + (s : ℝ)))) := by
      dsimp only [μ, p]
      field_simp
      ring
    rw [hident]
    have hq : (741 / 400 : ℝ) ≤ ((u : ℝ) / ((u : ℝ) + (s : ℝ))) *
        (1 + (u : ℝ) / ((u : ℝ) + (s : ℝ))) := by
      nlinarith only [hratio]
    have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hs_pos)
    linarith only [hmul]
  have hμ_pos : 0 < μ := by positivity
  -- 2. Lower bound (1 - p)^u ≥ exp(-2 * s)
  have h1mp_eq : 1 - p = ((u : ℝ) / ((u : ℝ) + (s : ℝ))) ^ 2 := by dsimp only [p]; ring
  have hexp_lb : Real.exp (-2 * (s : ℝ)) ≤ (1 - p) ^ u := by
    rw [h1mp_eq, ← pow_mul]
    have hinv : ((u : ℝ) / ((u : ℝ) + (s : ℝ))) ^ (2 * u) =
        ((1 + (s : ℝ) / (u : ℝ)) ^ (2 * u))⁻¹ := by
      rw [← inv_pow]
      congr 1
      field_simp
    rw [hinv, show (-2 * (s : ℝ)) = -(2 * (s : ℝ)) by ring, Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have h1 : 1 + (s : ℝ) / (u : ℝ) ≤ Real.exp ((s : ℝ) / (u : ℝ)) := by
      linarith only [Real.add_one_le_exp ((s : ℝ) / (u : ℝ))]
    calc (1 + (s : ℝ) / (u : ℝ)) ^ (2 * u)
        ≤ (Real.exp ((s : ℝ) / (u : ℝ))) ^ (2 * u) := pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (((2 * u : ℕ) : ℝ) * ((s : ℝ) / (u : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (2 * (s : ℝ)) := by congr 1; push_cast; field_simp
  -- 3. Bound (1 - (1 + μ)(1 - p)^u) / ((u + 1) p) ≤ (1 - (1 + μ) e^{-2s}) / μ ≤ (1 - (1 + μ₀) e^{-2s}) / μ₀
  set μ₀ : ℝ := (741 / 400 : ℝ) * (s : ℝ)
  have hμ₀_pos : 0 < μ₀ := by positivity
  have hstep1 : (1 - (1 + μ) * (1 - p) ^ u) / (((u : ℝ) + 1) * p) ≤
      (1 - (1 + μ₀) * Real.exp (-2 * (s : ℝ))) / μ₀ := by
    have hnum_le : 1 - (1 + μ) * (1 - p) ^ u ≤ 1 - (1 + μ) * Real.exp (-2 * (s : ℝ)) := by
      have : (1 + μ) * Real.exp (-2 * (s : ℝ)) ≤ (1 + μ) * (1 - p) ^ u :=
        mul_le_mul_of_nonneg_left hexp_lb (by positivity)
      linarith only [this]
    have hnum_nn : 0 ≤ 1 - (1 + μ) * (1 - p) ^ u := by
      -- Since LHS = binomExpect ≥ 0 and denom > 0
      have h1 : 1 - (1 + μ) * (1 - p) ^ u =
          (((u : ℝ) + 1) * p) *
            binomExpect u p hp0 hp1 (fun y => if 1 ≤ y then (1 : ℝ) / ((y : ℝ) + 1) else 0) := by
        rw [binomExpect_inv_add_one u hp_pos hp1]
        have hden : ((u : ℝ) + 1) * p ≠ 0 := by positivity
        field_simp
        dsimp only [μ]
        ring
      rw [h1]
      refine mul_nonneg (by positivity) ?_
      unfold binomExpect FinProb.expect
      refine Finset.sum_nonneg fun x _ => mul_nonneg ((binomProb u p hp0 hp1).nonneg x) ?_
      dsimp only
      split_ifs <;> positivity
    have hden_ge : μ ≤ ((u : ℝ) + 1) * p := by dsimp only [μ]; nlinarith only [hp_pos]
    have hdiv1 : (1 - (1 + μ) * (1 - p) ^ u) / (((u : ℝ) + 1) * p) ≤
        (1 - (1 + μ) * Real.exp (-2 * (s : ℝ))) / μ := by
      calc (1 - (1 + μ) * (1 - p) ^ u) / (((u : ℝ) + 1) * p)
          ≤ (1 - (1 + μ) * (1 - p) ^ u) / μ :=
            div_le_div_of_nonneg_left hnum_nn hμ_pos hden_ge
        _ ≤ (1 - (1 + μ) * Real.exp (-2 * (s : ℝ))) / μ :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt hμ_pos)
    have hdiv2 : (1 - (1 + μ) * Real.exp (-2 * (s : ℝ))) / μ ≤
        (1 - (1 + μ₀) * Real.exp (-2 * (s : ℝ))) / μ₀ := by
      have he_le1 : Real.exp (-2 * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [show (1 - (1 + μ) * Real.exp (-2 * (s : ℝ))) / μ =
          (1 - Real.exp (-2 * (s : ℝ))) / μ - Real.exp (-2 * (s : ℝ)) by field_simp; ring]
      rw [show (1 - (1 + μ₀) * Real.exp (-2 * (s : ℝ))) / μ₀ =
          (1 - Real.exp (-2 * (s : ℝ))) / μ₀ - Real.exp (-2 * (s : ℝ)) by field_simp; ring]
      have hsub_nn : 0 ≤ 1 - Real.exp (-2 * (s : ℝ)) := by linarith
      have := div_le_div_of_nonneg_left hsub_nn hμ₀_pos hμ_ge
      linarith only [this]
    exact le_trans hdiv1 hdiv2
  -- 4. Case split s = 1, s = 2, s ≥ 3
  have hfinal : ((s : ℝ) + 1) * ((1 - (1 + μ₀) * Real.exp (-2 * (s : ℝ))) / μ₀) ≤ 3 / 4 := by
    have he1 : Real.exp 1 ≤ 272 / 100 := by have := Real.exp_one_lt_d9; linarith only [this]
    by_cases hs1 : s = 1
    · subst hs1
      have he2 : (1 / (272 / 100 : ℝ) ^ 2) ≤ Real.exp (-2 * (1 : ℝ)) := by
        rw [show (-2 * (1 : ℝ)) = -(2 : ℝ) by ring, Real.exp_neg, one_div]
        refine inv_anti₀ (by positivity) ?_
        have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 2
      have he2' : (135 / 1000 : ℝ) ≤ Real.exp (-2 * (1 : ℝ)) := by
        have hnum : (135 / 1000 : ℝ) ≤ 1 / (272 / 100 : ℝ) ^ 2 := by norm_num
        linarith only [he2, hnum]
      dsimp only [μ₀]; push_cast
      rw [mul_div_assoc', div_le_iff₀ (by norm_num : (0 : ℝ) < 741 / 400 * 1)]
      nlinarith only [he2']
    · by_cases hs2 : s = 2
      · subst hs2
        have he4 : (1 / (272 / 100 : ℝ) ^ 4) ≤ Real.exp (-2 * (2 : ℝ)) := by
          rw [show (-2 * (2 : ℝ)) = -(4 : ℝ) by ring, Real.exp_neg, one_div]
          refine inv_anti₀ (by positivity) ?_
          have h4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [h4]
          exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 4
        have he4' : (182 / 10000 : ℝ) ≤ Real.exp (-2 * (2 : ℝ)) := by
          have hnum : (182 / 10000 : ℝ) ≤ 1 / (272 / 100 : ℝ) ^ 4 := by norm_num
          linarith only [he4, hnum]
        dsimp only [μ₀]; push_cast
        rw [mul_div_assoc', div_le_iff₀ (by norm_num : (0 : ℝ) < 741 / 400 * 2)]
        nlinarith only [he4']
      · have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 3 ≤ s by omega)
        have hexp_nn : 0 ≤ (1 + μ₀) * Real.exp (-2 * (s : ℝ)) := by positivity
        have hle1 : (1 - (1 + μ₀) * Real.exp (-2 * (s : ℝ))) / μ₀ ≤ 1 / μ₀ := by
          gcongr; linarith only [hexp_nn]
        calc ((s : ℝ) + 1) * ((1 - (1 + μ₀) * Real.exp (-2 * (s : ℝ))) / μ₀)
            ≤ ((s : ℝ) + 1) * (1 / μ₀) := by gcongr
          _ ≤ 3 / 4 := by
              rw [mul_one_div, div_le_iff₀ hμ₀_pos]
              dsimp only [μ₀]
              linarith only [hs3]
  calc ((s : ℝ) + 1) * ((1 - (1 + μ) * (1 - p) ^ u) / (((u : ℝ) + 1) * p))
      ≤ ((s : ℝ) + 1) * ((1 - (1 + μ₀) * Real.exp (-2 * (s : ℝ))) / μ₀) := by gcongr
    _ ≤ 3 / 4 := hfinal

/-! ### Exact One-Step Binomial Conditioning for Backward BFS -/

/-- Equivalence `BinaryDFA n ≃ (Fin n → Fin n × Fin n)` pairing `(δ_a(v), δ_b(v))` per vertex. -/
private def dfaEquivPairs (n : ℕ) : BinaryDFA n ≃ (Fin n → Fin n × Fin n) where
  toFun A v := (A false v, A true v)
  invFun f c v := if c then (f v).2 else (f v).1
  left_inv A := by
    funext c v; cases c <;> rfl
  right_inv f := by
    funext v; rfl

/-- Exact probability of a vertex-factored predicate `∀ v, P v (A false v, A true v)`. -/
private lemma dfaProb_forall_pair {n : ℕ} [NeZero n]
    (P : Fin n → Fin n × Fin n → Prop) :
    (dfaProb n).prob (fun A => ∀ v : Fin n, P v (A false v, A true v)) =
      ∏ v : Fin n,
        ((open Classical in (Finset.univ.filter (P v)).card : ℝ) / ((n : ℝ) ^ 2)) := by
  classical
  have hlaw : dfaProb n =
      (FinProb.pi (fun _ : Fin n => FinProb.uniform (Ω := Fin n × Fin n))).mapEquiv
        (dfaEquivPairs n).symm := by
    cases h1 : dfaProb n
    cases h2 : (FinProb.pi (fun _ : Fin n => FinProb.uniform (Ω := Fin n × Fin n))).mapEquiv
        (dfaEquivPairs n).symm
    congr 1
    funext A
    have hw1 : (dfaProb n).weight A = ((Fintype.card (BinaryDFA n) : ℝ))⁻¹ := rfl
    have hw2 : ((FinProb.pi (fun _ : Fin n => FinProb.uniform (Ω := Fin n × Fin n))).mapEquiv
        (dfaEquivPairs n).symm).weight A =
        ∏ _v : Fin n, ((Fintype.card (Fin n × Fin n) : ℝ))⁻¹ := rfl
    rw [h1] at hw1; rw [h2] at hw2
    dsimp only at hw1 hw2
    rw [hw1, hw2]
    simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, ← pow_mul]
    rw [inv_pow]
    congr 1
    push_cast
    rw [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring, ← pow_mul, mul_comm]
  rw [hlaw, prob_mapEquiv, FinProb.prob_eq_expect_indicator]
  let f : Fin n → (Fin n × Fin n) → ℝ := fun v p => if P v p then 1 else 0
  trans (FinProb.pi (fun _ : Fin n => FinProb.uniform (Ω := Fin n × Fin n))).expect
      (fun x => ∏ v : Fin n, f v (x v))
  · congr 1
    ext x
    by_cases h : ∀ v : Fin n, P v (x v)
    · have h' : ∀ v : Fin n, P v ((dfaEquivPairs n).symm x false v, (dfaEquivPairs n).symm x true v) := h
      have hr : (∏ v : Fin n, f v (x v)) = 1 :=
        Finset.prod_eq_one fun v _ => by dsimp only [f]; exact if_pos (h v)
      rw [hr]
      simp [h']
    · have h' : ¬ ∀ v : Fin n, P v ((dfaEquivPairs n).symm x false v, (dfaEquivPairs n).symm x true v) := h
      push Not at h
      rcases h with ⟨v₀, hv₀⟩
      have hr : (∏ v : Fin n, f v (x v)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀) (by dsimp only [f]; exact if_neg hv₀)
      rw [hr]
      simp [h']
  rw [FinProb.expect_pi_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [FinProb.expect, FinProb.uniform, Fintype.card_prod, Fintype.card_fin, f]
  rw [← Finset.mul_sum]
  have hsum : (∑ p : Fin n × Fin n, if P v p then (1 : ℝ) else 0) =
      ((Finset.univ.filter (P v)).card : ℝ) := by
    simp
  rw [hsum, inv_mul_eq_div]
  congr 1
  push_cast
  ring

/-- Backward BFS trace up to depth `d`: `A` has `T` closed and `B_j^-(T) = tr j` for all `j ≤ d`. -/
private def hasBackTrace {n : ℕ} (T : Finset (Fin n)) (d : ℕ)
    (tr : Fin (d + 1) → Finset (Fin n)) (A : BinaryDFA n) : Prop :=
  IsClosedSet A T ∧ ∀ j : Fin (d + 1), backBall A T j.val = tr j

/-- Layer `L_d` extracted from trace `tr`. -/
private def traceLayer {n : ℕ} (T : Finset (Fin n)) (d : ℕ)
    (tr : Fin (d + 1) → Finset (Fin n)) : Finset (Fin n) :=
  if h : d = 0 then T else tr (Fin.last d) \ tr ⟨d - 1, by omega⟩

/-- Unreached set `U_d` extracted from trace `tr`. -/
private def traceRem {n : ℕ} (d : ℕ) (tr : Fin (d + 1) → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ tr (Fin.last d)

/-- Step hit probability `p_d = 1 - (u_d / (u_d + s_d))^2` extracted from trace `tr`. -/
private noncomputable def traceProb {n : ℕ} (T : Finset (Fin n)) (d : ℕ)
    (tr : Fin (d + 1) → Finset (Fin n)) : ℝ :=
  let u := (traceRem d tr).card
  let s := (traceLayer T d tr).card
  if u + s = 0 then 0 else 1 - ((u : ℝ) / ((u : ℝ) + (s : ℝ))) ^ 2

private lemma traceProb_nonneg {n : ℕ} (T : Finset (Fin n)) (d : ℕ)
    (tr : Fin (d + 1) → Finset (Fin n)) : 0 ≤ traceProb T d tr := by
  unfold traceProb
  dsimp only
  split_ifs with h
  · exact le_rfl
  · have hpos : (0 : ℝ) < ((traceRem d tr).card : ℝ) + ((traceLayer T d tr).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h
    have hle : ((traceRem d tr).card : ℝ) /
        (((traceRem d tr).card : ℝ) + ((traceLayer T d tr).card : ℝ)) ≤ 1 :=
      (div_le_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (traceLayer T d tr).card])
    have hnn : 0 ≤ ((traceRem d tr).card : ℝ) /
        (((traceRem d tr).card : ℝ) + ((traceLayer T d tr).card : ℝ)) := by positivity
    nlinarith only [hle, hnn]

private lemma traceProb_le_one {n : ℕ} (T : Finset (Fin n)) (d : ℕ)
    (tr : Fin (d + 1) → Finset (Fin n)) : traceProb T d tr ≤ 1 := by
  unfold traceProb
  dsimp only
  split_ifs
  · norm_num
  · linarith [sq_nonneg (((traceRem d tr).card : ℝ) /
      (((traceRem d tr).card : ℝ) + ((traceLayer T d tr).card : ℝ)))]

/-- Exact one-step binomial law for `|L_{d+1}^-(T)|` conditioned on `hasBackTrace T d tr`. -/
private lemma expect_backLayer_of_trace {n : ℕ} [NeZero n] (T : Finset (Fin n))
    (d : ℕ) (tr : Fin (d + 1) → Finset (Fin n)) (f : ℕ → ℝ) :
    (dfaProb n).expect (fun A => open Classical in if hasBackTrace T d tr A then f (backLayer A T (d + 1)).card else 0) =
      (dfaProb n).prob (hasBackTrace T d tr) *
        binomExpect (traceRem d tr).card (traceProb T d tr)
          (traceProb_nonneg T d tr) (traceProb_le_one T d tr) f := by
  classical
  by_cases hex : ∃ A₀ : BinaryDFA n, hasBackTrace T d tr A₀
  · rcases hex with ⟨A₀, hA₀cl, hA₀tr⟩
    have htr0 : tr 0 = T := by
      have := hA₀tr 0; simpa [backBall] using this.symm
    have htr_mono : ∀ i j : Fin (d + 1), i ≤ j → tr i ⊆ tr j := by
      intro i j hij
      rw [← hA₀tr i, ← hA₀tr j]
      exact backBall_mono A₀ T hij
    set B := tr (Fin.last d)
    set U := traceRem d tr
    set L := traceLayer T d tr
    set S := U ∪ L
    have hUL_disj : Disjoint U L := by
      rw [Finset.disjoint_left]
      intro v hvU hvL
      have hvnotB : v ∉ B := (Finset.mem_sdiff.mp hvU).2
      have hLsubB : L ⊆ B := by
        dsimp only [L, traceLayer]
        split_ifs with hd
        · subst hd; rw [← htr0]; rfl
        · exact Finset.sdiff_subset
      exact hvnotB (hLsubB hvL)
    have hS_eq : S = if h : d = 0 then Finset.univ else Finset.univ \ tr ⟨d - 1, by omega⟩ := by
      ext v
      dsimp only [S, U, L, traceRem, traceLayer]
      by_cases hd : d = 0
      · subst hd
        simp only [↓reduceDIte]
        have hB : B = T := by dsimp only [B]; rw [← htr0]; rfl
        simp [hB, htr0, Classical.em]
      · simp only [hd, ↓reduceDIte]
        have hsub : tr ⟨d - 1, by omega⟩ ⊆ B := htr_mono ⟨d - 1, by omega⟩ (Fin.last d) (by
          simp only [Fin.le_def, Fin.val_last]; omega)
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro (hnotB | ⟨_, hnotprev⟩)
          · exact fun h => hnotB (hsub h)
          · exact hnotprev
        · intro hnotprev
          by_cases hB : v ∈ B
          · exact Or.inr ⟨hB, hnotprev⟩
          · exact Or.inl hB
    -- Vertex-factored characterization of hasBackTrace T d tr A
    let vCond : Fin n → Fin n × Fin n → Prop := fun v p =>
      (v ∈ T → p.1 ∈ T ∧ p.2 ∈ T) ∧
      ∀ k : Fin d, (v ∈ tr k.succ ↔ v ∈ tr k.castSucc ∨ p.1 ∈ tr k.castSucc ∨ p.2 ∈ tr k.castSucc)
    have htrace_iff : ∀ A : BinaryDFA n,
        hasBackTrace T d tr A ↔ ∀ v : Fin n, vCond v (A false v, A true v) := by
      intro A
      constructor
      · rintro ⟨hcl, htr⟩ v
        refine ⟨fun hv => ⟨hcl false v hv, hcl true v hv⟩, fun k => ?_⟩
        have hsucc := htr k.succ
        have hcast := htr k.castSucc
        rw [← hsucc, ← hcast]
        simp [backBall]
      · intro hv
        refine ⟨fun c x hx => by cases c; exact (hv x).1 hx |>.1; exact (hv x).1 hx |>.2, ?_⟩
        intro j
        rcases j with ⟨m, hm⟩
        induction m with
        | zero => simpa [backBall] using htr0.symm
        | succ m ih =>
          have ihm := ih (by omega)
          ext v
          have hk := (hv v).2 ⟨m, by omega⟩
          simp only [Fin.succ_mk, Fin.castSucc_mk] at hk
          rw [hk, ← ihm]
          simp [backBall]
    -- For v ∈ U, vCond v p ↔ p.1 ∈ S ∧ p.2 ∈ S
    have hvCond_U : ∀ v ∈ U, ∀ p : Fin n × Fin n, vCond v p ↔ p.1 ∈ S ∧ p.2 ∈ S := by
      intro v hvU p
      have hvnotB : v ∉ B := (Finset.mem_sdiff.mp hvU).2
      have hvnotT : v ∉ T := fun h => hvnotB (htr_mono 0 (Fin.last d) (Fin.zero_le _) (htr0.symm ▸ h))
      have hvnot_tr : ∀ j : Fin (d + 1), v ∉ tr j :=
        fun j hj => hvnotB (htr_mono j (Fin.last d) (Fin.le_last j) hj)
      dsimp only [vCond]
      rw [hS_eq]
      split_ifs with hd
      · subst hd
        simp [hvnotT]
      · constructor
        · rintro ⟨_, hk⟩
          have hlast := hk ⟨d - 1, by omega⟩
          have h1 : v ∉ tr ⟨d - 1, by omega⟩ := hvnot_tr _
          have h2 : v ∉ tr (Fin.succ ⟨d - 1, by omega⟩) := hvnot_tr _
          simp only [Fin.castSucc_mk, h1, h2, false_iff, not_or] at hlast
          simp [hlast.2.1, hlast.2.2]
        · rintro ⟨h1, h2⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
          refine ⟨fun h => absurd h hvnotT, fun k => ?_⟩
          have hk_le : k.castSucc ≤ ⟨d - 1, by omega⟩ := by
            simp only [Fin.le_def, Fin.val_castSucc]; omega
          have hsub := htr_mono k.castSucc ⟨d - 1, by omega⟩ hk_le
          have hp1 : p.1 ∉ tr k.castSucc := fun h => h1 (hsub h)
          have hp2 : p.2 ∉ tr k.castSucc := fun h => h2 (hsub h)
          simp [hvnot_tr, hp1, hp2]
    -- Also for A satisfying hasBackTrace T d tr A, backLayer A T (d + 1) = U.filter (fun v => A false v ∈ L ∨ A true v ∈ L)
    have hlayer_eq : ∀ A : BinaryDFA n, hasBackTrace T d tr A →
        backLayer A T (d + 1) = U.filter (fun v => A false v ∈ L ∨ A true v ∈ L) := by
      intro A hA
      have hBd : backBall A T d = B := hA.2 (Fin.last d)
      have hU_cond : ∀ v ∈ U, A false v ∈ S ∧ A true v ∈ S :=
        fun v hv => (hvCond_U v hv _).mp ((htrace_iff A).mp hA v)
      ext v
      simp only [backLayer, backBall, hBd, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, U, traceRem]
      constructor
      · rintro ⟨h | (hf | ht), hvnotB⟩
        · exact absurd h hvnotB
        · refine ⟨hvnotB, Or.inl ?_⟩
          have hS := (hU_cond v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnotB⟩)).1
          rcases Finset.mem_union.mp hS with hU | hL
          · exact absurd hf (Finset.mem_sdiff.mp hU).2
          · exact hL
        · refine ⟨hvnotB, Or.inr ?_⟩
          have hS := (hU_cond v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnotB⟩)).2
          rcases Finset.mem_union.mp hS with hU | hL
          · exact absurd ht (Finset.mem_sdiff.mp hU).2
          · exact hL
      · rintro ⟨hvnotB, hf | ht⟩
        · have hLsubB : L ⊆ B := by
            dsimp only [L, traceLayer]
            split_ifs with hd
            · subst hd; rw [← htr0]; rfl
            · exact Finset.sdiff_subset
          exact ⟨Or.inr (Or.inl (hLsubB hf)), hvnotB⟩
        · have hLsubB : L ⊆ B := by
            dsimp only [L, traceLayer]
            split_ifs with hd
            · subst hd; rw [← htr0]; rfl
            · exact Finset.sdiff_subset
          exact ⟨Or.inr (Or.inr (hLsubB ht)), hvnotB⟩
    -- Compute P(hasBackTrace T d tr ∧ backLayer A T (d + 1) = K) for any K ⊆ U
    have hprob_K : ∀ K : Finset (Fin n), K ⊆ U →
        (dfaProb n).prob (fun A => hasBackTrace T d tr A ∧ backLayer A T (d + 1) = K) =
          (dfaProb n).prob (hasBackTrace T d tr) *
            (traceProb T d tr) ^ K.card * (1 - traceProb T d tr) ^ (U.card - K.card) := by
      intro K hKU
      -- Handle S = ∅ case (Wait: U ⊆ S, so if S = ∅ then U = ∅, K = ∅)
      by_cases hS0 : S.card = 0
      · have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by
          calc U.card ≤ S.card := Finset.card_le_card Finset.subset_union_left
            _ = 0 := hS0))
        have hK0 : K = ∅ := Finset.subset_empty.mp (hU0 ▸ hKU)
        subst hK0
        have heq : (fun A : BinaryDFA n => hasBackTrace T d tr A ∧ backLayer A T (d + 1) = ∅) =
            hasBackTrace T d tr := by
          ext A
          simp only [and_iff_left_iff_imp]
          intro hA; rw [hlayer_eq A hA, hU0]; simp
        rw [heq, hU0]; simp
      · have hS_card : S.card = U.card + L.card := Finset.card_union_of_disjoint hUL_disj
        have hUS_ne : U.card + L.card ≠ 0 := by omega
        have hp_eq : traceProb T d tr =
            (((S.card : ℝ) ^ 2 - (U.card : ℝ) ^ 2) / (S.card : ℝ) ^ 2) := by
          unfold traceProb; dsimp only
          rw [if_neg hUS_ne, ← Nat.cast_add, ← hS_card]
          have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS0
          rw [div_pow, one_sub_div (pow_ne_zero 2 hS_ne)]
        have h1mp_eq : 1 - traceProb T d tr = ((U.card : ℝ) ^ 2 / (S.card : ℝ) ^ 2) := by
          rw [hp_eq]
          have hS_ne : (S.card : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hS0)
          rw [one_sub_div hS_ne]
          ring
        -- Express both probabilities via dfaProb_forall_pair
        let P_K : Fin n → Fin n × Fin n → Prop := fun v p =>
          if v ∈ K then (p.1 ∈ S ∧ p.2 ∈ S) ∧ (p.1 ∈ L ∨ p.2 ∈ L)
          else if v ∈ U then p.1 ∈ U ∧ p.2 ∈ U
          else vCond v p
        have hK_iff : ∀ A : BinaryDFA n,
            (hasBackTrace T d tr A ∧ backLayer A T (d + 1) = K) ↔
              ∀ v : Fin n, P_K v (A false v, A true v) := by
          intro A
          constructor
          · rintro ⟨hA, hlayer⟩ v
            have hv := (htrace_iff A).mp hA v
            dsimp only [P_K]
            split_ifs with hvK hvU
            · have hvU' := hKU hvK
              have hS := (hvCond_U v hvU' _).mp hv
              have hvL : v ∈ backLayer A T (d + 1) := hlayer ▸ hvK
              rw [hlayer_eq A hA, Finset.mem_filter] at hvL
              exact ⟨hS, hvL.2⟩
            · have hS := (hvCond_U v hvU _).mp hv
              have hvnotK : v ∉ backLayer A T (d + 1) := hlayer ▸ hvK
              rw [hlayer_eq A hA, Finset.mem_filter] at hvnotK
              have hnotL : ¬ (A false v ∈ L ∨ A true v ∈ L) := fun h => hvnotK ⟨hvU, h⟩
              push Not at hnotL
              exact ⟨by rcases Finset.mem_union.mp hS.1 with h | h; exact h; exact absurd h hnotL.1,
                     by rcases Finset.mem_union.mp hS.2 with h | h; exact h; exact absurd h hnotL.2⟩
            · exact hv
          · intro hPK
            have hA : hasBackTrace T d tr A := by
              rw [htrace_iff]
              intro v
              have hv := hPK v
              dsimp only [P_K] at hv
              split_ifs at hv with hvK hvU
              · exact (hvCond_U v (hKU hvK) _).mpr hv.1
              · exact (hvCond_U v hvU _).mpr
                  ⟨Finset.mem_union_left L hv.1, Finset.mem_union_left L hv.2⟩
              · exact hv
            refine ⟨hA, ?_⟩
            rw [hlayer_eq A hA]
            ext v
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hvU, hvL⟩
              by_contra hvnotK
              have hv := hPK v
              simp only [P_K, if_neg hvnotK, if_pos hvU] at hv
              rcases hvL with h | h
              · exact Finset.disjoint_left.mp hUL_disj hv.1 h
              · exact Finset.disjoint_left.mp hUL_disj hv.2 h
            · intro hvK
              have hv := hPK v
              simp only [P_K, if_pos hvK] at hv
              exact ⟨hKU hvK, hv.2⟩
        have hprob_tr : (dfaProb n).prob (hasBackTrace T d tr) =
            (∏ v ∈ B, ((Finset.univ.filter (vCond v)).card : ℝ) / ((n : ℝ) ^ 2)) *
              (((S.card : ℝ) ^ 2 / ((n : ℝ) ^ 2)) ^ U.card) := by
          rw [show hasBackTrace T d tr = (fun A => ∀ v : Fin n, vCond v (A false v, A true v)) from
            funext (fun A => propext (htrace_iff A))]
          rw [dfaProb_forall_pair]
          have hBU : Finset.univ = B ∪ U := by
            ext v; simp [B, U, traceRem, Classical.em]
          have hBU_disj : Disjoint B U := disjoint_sdiff_self_right
          rw [hBU, Finset.prod_union hBU_disj]
          congr 1
          · refine Finset.prod_congr rfl fun v _ => ?_
            congr 1; congr 1; congr 1; ext p; simp
          · conv_rhs => rw [← Finset.prod_const]
            refine Finset.prod_congr rfl fun v hvU => ?_
            congr 1
            have hcard : (open Classical in (Finset.univ.filter (vCond v)).card) = S.card * S.card := by
              rw [← Finset.card_product]
              congr 1; ext p; simp [hvCond_U v hvU p]
            have hcardR : (open Classical in ((Finset.univ.filter (vCond v)).card : ℝ)) =
                (S.card : ℝ) ^ 2 := by
              rw [hcard]; push_cast; ring
            convert hcardR using 2
            congr 1; ext p; simp
        have hprob_PK : (dfaProb n).prob (fun A => hasBackTrace T d tr A ∧ backLayer A T (d + 1) = K) =
            (∏ v ∈ B, ((Finset.univ.filter (vCond v)).card : ℝ) / ((n : ℝ) ^ 2)) *
              ((((S.card : ℝ) ^ 2 - (U.card : ℝ) ^ 2) / ((n : ℝ) ^ 2)) ^ K.card) *
              (((U.card : ℝ) ^ 2 / ((n : ℝ) ^ 2)) ^ (U.card - K.card)) := by
          rw [show (fun A : BinaryDFA n => hasBackTrace T d tr A ∧ backLayer A T (d + 1) = K) =
              (fun A => ∀ v : Fin n, P_K v (A false v, A true v)) from
            funext (fun A => propext (hK_iff A))]
          rw [dfaProb_forall_pair]
          have hBU : Finset.univ = B ∪ (K ∪ (U \ K)) := by
            ext v
            by_cases hB : v ∈ B
            · simp [hB]
            · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hB⟩
              by_cases hvK : v ∈ K <;> simp [hB, hvK, hvU]
          have hdisj1 : Disjoint B (K ∪ (U \ K)) := by
            rw [Finset.disjoint_union_right]
            exact ⟨Finset.disjoint_of_subset_right hKU disjoint_sdiff_self_right,
                   Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_sdiff_self_right⟩
          have hdisj2 : Disjoint K (U \ K) := disjoint_sdiff_self_right
          rw [hBU, Finset.prod_union hdisj1, Finset.prod_union hdisj2, mul_assoc]
          congr 1
          · refine Finset.prod_congr rfl fun v hvB => ?_
            have hvnotU : v ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hvB
            have hvnotK : v ∉ K := fun h => hvnotU (hKU h)
            congr 1; congr 1; congr 1; ext p; simp [P_K, hvnotK, hvnotU]
          · congr 1
            · conv_rhs => rw [← Finset.prod_const]
              refine Finset.prod_congr rfl fun v hvK => ?_
              congr 1
              have hfilt : (open Classical in Finset.univ.filter (P_K v)) = (S ×ˢ S) \ (U ×ˢ U) := by
                ext p
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_K, if_pos hvK,
                  Finset.mem_sdiff, Finset.mem_product]
                constructor
                · rintro ⟨⟨h1, h2⟩, hL⟩
                  refine ⟨⟨h1, h2⟩, fun ⟨hu1, hu2⟩ => ?_⟩
                  rcases hL with h | h
                  · exact Finset.disjoint_left.mp hUL_disj hu1 h
                  · exact Finset.disjoint_left.mp hUL_disj hu2 h
                · rintro ⟨⟨h1, h2⟩, hnotU⟩
                  refine ⟨⟨h1, h2⟩, ?_⟩
                  by_contra hnotL
                  push Not at hnotL
                  apply hnotU
                  exact ⟨by rcases Finset.mem_union.mp h1 with h | h; exact h; exact absurd h hnotL.1,
                         by rcases Finset.mem_union.mp h2 with h | h; exact h; exact absurd h hnotL.2⟩
              have hsubUU : U ×ˢ U ⊆ S ×ˢ S :=
                Finset.product_subset_product Finset.subset_union_left Finset.subset_union_left
              have hcard : (open Classical in (Finset.univ.filter (P_K v)).card) =
                  S.card * S.card - U.card * U.card := by
                rw [← Finset.card_product, ← Finset.card_product, ← Finset.card_sdiff_of_subset hsubUU]
                congr 1
              have hle : U.card * U.card ≤ S.card * S.card :=
                Nat.mul_le_mul (Finset.card_le_card Finset.subset_union_left)
                  (Finset.card_le_card Finset.subset_union_left)
              have hcardR : (open Classical in ((Finset.univ.filter (P_K v)).card : ℝ)) =
                  (S.card : ℝ) ^ 2 - (U.card : ℝ) ^ 2 := by
                rw [hcard, Nat.cast_sub hle]; push_cast; ring
              convert hcardR using 2
              congr 1; ext p; simp
            · have hcardUK : (U \ K).card = U.card - K.card := Finset.card_sdiff_of_subset hKU
              rw [← hcardUK]
              conv_rhs => rw [← Finset.prod_const]
              refine Finset.prod_congr rfl fun v hvUK => ?_
              rcases Finset.mem_sdiff.mp hvUK with ⟨hvU, hvnotK⟩
              congr 1
              have hcard : (open Classical in (Finset.univ.filter (P_K v)).card) = U.card * U.card := by
                rw [← Finset.card_product]
                congr 1; ext p; simp [P_K, hvnotK, hvU]
              have hcardR : (open Classical in ((Finset.univ.filter (P_K v)).card : ℝ)) =
                  (U.card : ℝ) ^ 2 := by
                rw [hcard]; push_cast; ring
              convert hcardR using 2
              congr 1; ext p; simp
        rw [hprob_PK, hprob_tr, h1mp_eq, hp_eq]
        have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS0
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        have hK_le : K.card ≤ U.card := Finset.card_le_card hKU
        have hpow_split : ((S.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ U.card =
            ((S.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ K.card *
            ((S.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ (U.card - K.card) := by
          rw [← pow_add, Nat.add_sub_of_le hK_le]
        rw [hpow_split]
        have h1 : ((S.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ K.card *
            (((S.card : ℝ) ^ 2 - (U.card : ℝ) ^ 2) / (S.card : ℝ) ^ 2) ^ K.card =
            (((S.card : ℝ) ^ 2 - (U.card : ℝ) ^ 2) / (n : ℝ) ^ 2) ^ K.card := by
          rw [← mul_pow]; congr 1; field_simp
        have h2 : ((S.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ (U.card - K.card) *
            ((U.card : ℝ) ^ 2 / (S.card : ℝ) ^ 2) ^ (U.card - K.card) =
            ((U.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ (U.card - K.card) := by
          rw [← mul_pow]; congr 1; field_simp
        calc (∏ v ∈ B, ((Finset.univ.filter (vCond v)).card : ℝ) / (n : ℝ) ^ 2) *
              (((S.card : ℝ) ^ 2 - (U.card : ℝ) ^ 2) / (n : ℝ) ^ 2) ^ K.card *
              ((U.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ (U.card - K.card)
            = (∏ v ∈ B, ((Finset.univ.filter (vCond v)).card : ℝ) / (n : ℝ) ^ 2) *
              (((S.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ K.card *
                (((S.card : ℝ) ^ 2 - (U.card : ℝ) ^ 2) / (S.card : ℝ) ^ 2) ^ K.card) *
              (((S.card : ℝ) ^ 2 / (n : ℝ) ^ 2) ^ (U.card - K.card) *
                ((U.card : ℝ) ^ 2 / (S.card : ℝ) ^ 2) ^ (U.card - K.card)) := by
              rw [h1, h2]
          _ = _ := by ring
    -- Sum over K ⊆ U grouped by K.card = k
    rw [binomExpect_eq_sum, Finset.mul_sum]
    -- Partition LHS by K = backLayer A T (d + 1) ∈ U.powerset
    have hLHS : (dfaProb n).expect
        (fun A => if hasBackTrace T d tr A then f (backLayer A T (d + 1)).card else 0) =
        ∑ K ∈ U.powerset,
          (dfaProb n).prob (fun A => hasBackTrace T d tr A ∧ backLayer A T (d + 1) = K) *
            f K.card := by
      unfold FinProb.expect FinProb.prob
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hA : hasBackTrace T d tr A
      · rw [if_pos hA]
        have hKmem : backLayer A T (d + 1) ∈ U.powerset := by
          rw [Finset.mem_powerset, hlayer_eq A hA]
          exact Finset.filter_subset _ _
        symm
        rw [Finset.sum_eq_single (backLayer A T (d + 1))]
        · simp [hA]
        · intro K _ hKne
          simp [Ne.symm hKne]
        · intro hnot; exact absurd hKmem hnot
      · rw [if_neg hA, mul_zero]
        symm
        refine Finset.sum_eq_zero fun K _ => ?_
        simp [hA]
    rw [hLHS]
    have hmaps : ∀ K ∈ U.powerset, K.card ∈ Finset.range (U.card + 1) := by
      intro K hK
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Finset.card_le_card (Finset.mem_powerset.mp hK)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hfilt_eq : U.powerset.filter (fun K => K.card = k) = U.powersetCard k := by
      ext K; simp [Finset.mem_powersetCard]
    rw [hfilt_eq]
    have hterm : ∀ K ∈ U.powersetCard k,
        (dfaProb n).prob (fun A => hasBackTrace T d tr A ∧ backLayer A T (d + 1) = K) * f K.card =
        (dfaProb n).prob (hasBackTrace T d tr) *
          (traceProb T d tr) ^ k * (1 - traceProb T d tr) ^ (U.card - k) * f k := by
      intro K hK
      rcases Finset.mem_powersetCard.mp hK with ⟨hKU, hKcard⟩
      rw [hprob_K K hKU, hKcard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  · -- No A satisfies hasBackTrace T d tr
    have h0 : ∀ A : BinaryDFA n, ¬ hasBackTrace T d tr A := fun A hA => hex ⟨A, hA⟩
    have hL : (dfaProb n).expect
        (fun A => if hasBackTrace T d tr A then f (backLayer A T (d + 1)).card else 0) = 0 := by
      unfold FinProb.expect
      exact Finset.sum_eq_zero fun A _ => by simp [h0 A]
    have hR : (dfaProb n).prob (hasBackTrace T d tr) = 0 := by
      unfold FinProb.prob
      exact Finset.sum_eq_zero fun A hA => absurd (Finset.mem_filter.mp hA).2 (h0 A)
    rw [hL, hR, zero_mul]

/-! ### Phases 1a, 1b, 2 Bounds & Proof of Proposition 7.2(1) -/

/-- Summing a trace-weighted expectation over all traces `tr : Fin (d + 1) → Finset (Fin n)`. -/
private lemma expect_eq_sum_traces {n : ℕ} [NeZero n] (T : Finset (Fin n)) (d : ℕ)
    (g : BinaryDFA n → ℝ) :
    (dfaProb n).expect (fun A => open Classical in if IsClosedSet A T then g A else 0) =
      ∑ tr : Fin (d + 1) → Finset (Fin n),
        (dfaProb n).expect (fun A => open Classical in if hasBackTrace T d tr A then g A else 0) := by
  classical
  unfold FinProb.expect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hcl : IsClosedSet A T
  · have hl : (dfaProb n).weight A * (open Classical in if IsClosedSet A T then g A else 0) =
        (dfaProb n).weight A * g A := by simp [hcl]
    trans (dfaProb n).weight A * g A
    · exact hl
    let trA : Fin (d + 1) → Finset (Fin n) := fun j => backBall A T j.val
    symm
    rw [Finset.sum_eq_single trA]
    · have htrA : hasBackTrace T d trA A := ⟨hcl, fun j => rfl⟩
      simp [htrA]
    · intro tr _ hne
      have hnot : ¬ hasBackTrace T d tr A := by
        rintro ⟨_, htr⟩
        apply hne
        funext j; exact (htr j).symm
      simp [hnot]
    · intro hnot; exact absurd (Finset.mem_univ trA) hnot
  · trans (0 : ℝ)
    · simp [hcl]
    symm
    refine Finset.sum_eq_zero fun tr _ => ?_
    have hnot : ¬ hasBackTrace T d tr A := fun h => hcl h.1
    simp [hnot]

/-- Summing `P(hasBackTrace T d tr)` over all traces `tr` equals `P(IsClosedSet A T)`. -/
private lemma sum_prob_traces {n : ℕ} [NeZero n] (T : Finset (Fin n)) (d : ℕ) :
    ∑ tr : Fin (d + 1) → Finset (Fin n), (dfaProb n).prob (hasBackTrace T d tr) =
      (dfaProb n).prob (fun A => IsClosedSet A T) := by
  classical
  have h1 := expect_eq_sum_traces T d (fun _ => (1 : ℝ))
  rw [FinProb.prob_eq_expect_indicator]
  simp_rw [FinProb.prob_eq_expect_indicator]
  symm
  exact h1

/-- Phase 1a potential contraction: for `T` (`1 ≤ |T| ≤ 3`) and `K₀' = ⌈100 ln n⌉`,
`t₁' = ⌈7.5 log₂ n⌉`, staying in `1 ≤ s_j < K₀'` with `m_{t₁'} < n / 20` has
probability `≤ P(IsClosedSet A T) / (16 n³)`. -/
private lemma prob_phase1a_bad_for_T {n : ℕ} [NeZero n] (hn : N0 ≤ n)
    (T : Finset (Fin n)) (hT1 : 1 ≤ T.card) :
    let K0' := Nat.ceil (100 * Real.log (n : ℝ))
    let t1' := Nat.ceil ((15 / 2 : ℝ) * log2Real n)
    (dfaProb n).prob (fun A =>
      IsClosedSet A T ∧
      (∀ j ≤ t1', 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
      (backBall A T t1').card < n / 20) ≤
    (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) := by
  classical
  intro K0' t1'
  let Ψ : ℕ → BinaryDFA n → ℝ := fun d A =>
    if IsClosedSet A T ∧
        (∀ j ≤ d, 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
        (backBall A T d).card < n / 20
    then (1 : ℝ) / (((backLayer A T d).card : ℝ) + 1)
    else 0
  -- One-step contraction: E[Ψ (d + 1)] ≤ (3 / 4) * E[Ψ d]
  have hstep : ∀ d : ℕ, (dfaProb n).expect (Ψ (d + 1)) ≤ (3 / 4 : ℝ) * (dfaProb n).expect (Ψ d) := by
    intro d
    have hLHS : (dfaProb n).expect (Ψ (d + 1)) =
        ∑ tr : Fin (d + 1) → Finset (Fin n),
          (dfaProb n).expect (fun A => if hasBackTrace T d tr A then Ψ (d + 1) A else 0) := by
      have h1 := expect_eq_sum_traces T d (Ψ (d + 1))
      convert h1 using 1
      congr 1; ext A; dsimp only [Ψ]; split_ifs <;> simp_all
    have hRHS : (dfaProb n).expect (Ψ d) =
        ∑ tr : Fin (d + 1) → Finset (Fin n),
          (dfaProb n).expect (fun A => if hasBackTrace T d tr A then Ψ d A else 0) := by
      have h1 := expect_eq_sum_traces T d (Ψ d)
      convert h1 using 1
      congr 1; ext A; dsimp only [Ψ]; split_ifs <;> simp_all
    rw [hLHS, hRHS, Finset.mul_sum]
    refine Finset.sum_le_sum fun tr _ => ?_
    by_cases hgood : ∃ A₀ : BinaryDFA n, hasBackTrace T d tr A₀ ∧
        (∀ j ≤ d, 1 ≤ (backLayer A₀ T j).card ∧ (backLayer A₀ T j).card < K0') ∧
        (backBall A₀ T d).card < n / 20
    · rcases hgood with ⟨A₀, hA₀tr, hA₀L, hA₀B⟩
      -- For every A with hasBackTrace T d tr A, backLayer A T j = backLayer A₀ T j (j ≤ d) and backBall A T d = backBall A₀ T d
      have hsameB : ∀ A, hasBackTrace T d tr A → ∀ j ≤ d, backBall A T j = backBall A₀ T j := by
        intro A hA j hj
        have h1 := hA.2 ⟨j, by omega⟩
        have h2 := hA₀tr.2 ⟨j, by omega⟩
        exact h1.trans h2.symm
      have hsameL : ∀ A, hasBackTrace T d tr A → ∀ j ≤ d, backLayer A T j = backLayer A₀ T j := by
        intro A hA j hj
        cases j with
        | zero => rfl
        | succ k => simp [backLayer, hsameB A hA (k + 1) hj, hsameB A hA k (by omega)]
      -- On hasBackTrace T d tr A, Ψ (d + 1) A ≤ if 1 ≤ s_{d+1} then 1 / (s_{d+1} + 1) else 0
      have hle_next : (dfaProb n).expect (fun A => if hasBackTrace T d tr A then Ψ (d + 1) A else 0) ≤
          (dfaProb n).expect (fun A =>
            if hasBackTrace T d tr A then
              (if 1 ≤ (backLayer A T (d + 1)).card then (1 : ℝ) / (((backLayer A T (d + 1)).card : ℝ) + 1) else 0)
            else 0) := by
        refine FinProb.expect_mono _ fun A => ?_
        by_cases hA : hasBackTrace T d tr A
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn),
              ite_eq_left_iff.mpr (fun hn => absurd hA hn)]
          dsimp only [Ψ]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 (h1.2.1 (d + 1) le_rfl).1
          · positivity
          · exact le_rfl
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hA),
              ite_eq_right_iff.mpr (fun hp => absurd hp hA)]
      have hle_next2 : (dfaProb n).expect (fun A => if hasBackTrace T d tr A then Ψ (d + 1) A else 0) ≤
          (dfaProb n).prob (hasBackTrace T d tr) *
            binomExpect (traceRem d tr).card (traceProb T d tr)
              (traceProb_nonneg T d tr) (traceProb_le_one T d tr)
              (fun y => if 1 ≤ y then (1 : ℝ) / ((y : ℝ) + 1) else 0) := by
        rw [← expect_backLayer_of_trace]
        refine le_trans hle_next (le_of_eq ?_)
        congr 1
      -- Show traceLayer T d tr = backLayer A₀ T d and traceRem d tr = backRem A₀ T d
      have hL_eq : traceLayer T d tr = backLayer A₀ T d := by
        unfold traceLayer
        split_ifs with hd
        · subst hd; rfl
        · cases d with
          | zero => contradiction
          | succ k =>
            have h1 := hA₀tr.2 (Fin.last (k + 1))
            have h2 := hA₀tr.2 ⟨k, by omega⟩
            simpa [backLayer] using congrArg₂ (· \ ·) h1.symm h2.symm
      have hU_eq : traceRem d tr = backRem A₀ T d := by
        simpa [traceRem, backRem] using congrArg (Finset.univ \ ·) (hA₀tr.2 (Fin.last d)).symm
      set u := (traceRem d tr).card
      set s := (traceLayer T d tr).card
      have hs1 : 1 ≤ s := by dsimp only [s]; rw [hL_eq]; exact (hA₀L d le_rfl).1
      have hBcard : (backBall A₀ T d).card < n / 20 := hA₀B
      have hu_ge : 19 * s ≤ u := by
        have hsu : s ≤ (backBall A₀ T d).card := by
          dsimp only [s]; rw [hL_eq]
          cases d with
          | zero => exact le_rfl
          | succ k => exact Finset.card_le_card Finset.sdiff_subset
        have huc : u = n - (backBall A₀ T d).card := by
          dsimp only [u]; rw [hU_eq, backRem, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
        omega
      have hp_eq : traceProb T d tr = 1 - ((u : ℝ) / ((u : ℝ) + (s : ℝ))) ^ 2 := by
        unfold traceProb; dsimp only
        have hne : u + s ≠ 0 := by omega
        exact if_neg hne
      have hpot := binomExpect_potential_contraction hs1 hu_ge
      -- Rewrite binomExpect using hp_eq
      have hbe_le : binomExpect u (traceProb T d tr) (traceProb_nonneg T d tr) (traceProb_le_one T d tr)
          (fun y => if 1 ≤ y then (1 : ℝ) / ((y : ℝ) + 1) else 0) ≤
          (3 / 4 : ℝ) * (1 / ((s : ℝ) + 1)) := by
        have h1 : ((s : ℝ) + 1) *
            binomExpect u (traceProb T d tr) (traceProb_nonneg T d tr) (traceProb_le_one T d tr)
              (fun y => if 1 ≤ y then (1 : ℝ) / ((y : ℝ) + 1) else 0) ≤ 3 / 4 := by
          convert hpot using 2
          unfold binomExpect binomProb FinProb.expect FinProb.pi FinProb.bernoulli
          simp_rw [hp_eq]
        have hspos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
        rw [mul_one_div, le_div_iff₀ hspos]
        linarith only [h1]
      -- Now evaluate RHS for this tr: E[Ψ d · 1_{tr}] = P(tr) * (1 / (s + 1))
      have hRHS_tr : (dfaProb n).expect (fun A => if hasBackTrace T d tr A then Ψ d A else 0) =
          (dfaProb n).prob (hasBackTrace T d tr) * ((1 : ℝ) / ((s : ℝ) + 1)) := by
        rw [FinProb.prob_eq_expect_indicator, mul_comm, ← FinProb.expect_const_mul]
        congr 1; ext A
        by_cases hA : hasBackTrace T d tr A
        · have hcond : IsClosedSet A T ∧
              (∀ j ≤ d, 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
              (backBall A T d).card < n / 20 := by
            refine ⟨hA.1, fun j hj => ?_, ?_⟩
            · rw [hsameL A hA j hj]; exact hA₀L j hj
            · rw [hsameB A hA d le_rfl]; exact hA₀B
          have hsA : (backLayer A T d).card = s := by
            rw [hsameL A hA d le_rfl, ← hL_eq]
          have hL : (if hasBackTrace T d tr A then Ψ d A else 0) = (1 : ℝ) / ((s : ℝ) + 1) := by
            rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn)]
            dsimp only [Ψ]; rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn), hsA]
          have hR : ((1 : ℝ) / ((s : ℝ) + 1)) * (open Classical in if hasBackTrace T d tr A then (1 : ℝ) else 0) =
              (1 : ℝ) / ((s : ℝ) + 1) := by simp [hA]
          exact hL.trans hR.symm
        · have hL : (if hasBackTrace T d tr A then Ψ d A else 0) = 0 :=
            ite_eq_right_iff.mpr (fun hp => absurd hp hA)
          have hR : ((1 : ℝ) / ((s : ℝ) + 1)) * (open Classical in if hasBackTrace T d tr A then (1 : ℝ) else 0) = 0 := by
            simp [hA]
          exact hL.trans hR.symm
      rw [hRHS_tr]
      have hPnn : 0 ≤ (dfaProb n).prob (hasBackTrace T d tr) := FinProb.prob_nonneg _ _
      calc (dfaProb n).expect (fun A => if hasBackTrace T d tr A then Ψ (d + 1) A else 0)
          ≤ (dfaProb n).prob (hasBackTrace T d tr) *
              binomExpect u (traceProb T d tr) (traceProb_nonneg T d tr) (traceProb_le_one T d tr)
                (fun y => if 1 ≤ y then (1 : ℝ) / ((y : ℝ) + 1) else 0) := hle_next2
        _ ≤ (dfaProb n).prob (hasBackTrace T d tr) * ((3 / 4 : ℝ) * (1 / ((s : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hbe_le hPnn
        _ = (3 / 4 : ℝ) * ((dfaProb n).prob (hasBackTrace T d tr) * (1 / ((s : ℝ) + 1))) := by ring
    · -- On this trace tr, Ψ (d + 1) A = 0 for all A with hasBackTrace T d tr A
      have hzero : (dfaProb n).expect (fun A => if hasBackTrace T d tr A then Ψ (d + 1) A else 0) = 0 := by
        unfold FinProb.expect
        refine Finset.sum_eq_zero fun A _ => ?_
        by_cases hA : hasBackTrace T d tr A
        · have hnot : ¬ (IsClosedSet A T ∧
              (∀ j ≤ d + 1, 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
              (backBall A T (d + 1)).card < n / 20) := by
            rintro ⟨_, hL, hB⟩
            apply hgood
            refine ⟨A, hA, fun j hj => hL j (by omega), ?_⟩
            exact lt_of_le_of_lt (Finset.card_le_card (backBall_subset_succ A T d)) hB
          have hΨ0' : Ψ (d + 1) A = 0 := by dsimp only [Ψ]; exact ite_eq_right_iff.mpr (fun hp => absurd hp hnot)
          have hite : (if hasBackTrace T d tr A then Ψ (d + 1) A else 0) = 0 := by
            rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn)]; exact hΨ0'
          dsimp only; rw [hite, mul_zero]
        · have hite : (if hasBackTrace T d tr A then Ψ (d + 1) A else 0) = 0 :=
            ite_eq_right_iff.mpr (fun hp => absurd hp hA)
          dsimp only; rw [hite, mul_zero]
      rw [hzero]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun A _ => mul_nonneg ((dfaProb n).nonneg A) ?_)
      by_cases hA : hasBackTrace T d tr A
      · simp only [hA, ↓reduceIte, Ψ]; split_ifs <;> positivity
      · simp [hA]
  -- Iterate hstep t1' times
  have hiter : ∀ d : ℕ, (dfaProb n).expect (Ψ d) ≤ (3 / 4 : ℝ) ^ d * (dfaProb n).expect (Ψ 0) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc (dfaProb n).expect (Ψ (d + 1))
          ≤ (3 / 4 : ℝ) * (dfaProb n).expect (Ψ d) := hstep d
        _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ d * (dfaProb n).expect (Ψ 0)) := by gcongr
        _ = (3 / 4 : ℝ) ^ (d + 1) * (dfaProb n).expect (Ψ 0) := by rw [pow_succ]; ring
  -- Bound E[Ψ 0] ≤ (1 / 2) * P(IsClosedSet A T)
  have hΨ0 : (dfaProb n).expect (Ψ 0) ≤ (1 / 2 : ℝ) * (dfaProb n).prob (fun A => IsClosedSet A T) := by
    rw [FinProb.prob_eq_expect_indicator, ← FinProb.expect_const_mul]
    refine FinProb.expect_mono _ fun A => ?_
    dsimp only [Ψ]
    split_ifs with h1 h2
    · have hT1R : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT1
      have : (1 : ℝ) / ((T.card : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hT1R]
      simpa [backLayer] using this
    · exfalso; exact h2 h1.1
    · positivity
    · norm_num
  -- Lower bound E[Ψ t1'] ≥ (1 / K0') * P(bad1a)
  have hK0_pos : (0 : ℝ) < (K0' : ℝ) := by
    have hlog := log_ge_346 hn
    have : (1 : ℝ) ≤ (K0' : ℝ) := le_trans (by linarith only [hlog]) (Nat.le_ceil _)
    linarith only [this]
  have hmarkov : (1 / (K0' : ℝ)) * (dfaProb n).prob (fun A =>
      IsClosedSet A T ∧
      (∀ j ≤ t1', 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
      (backBall A T t1').card < n / 20) ≤ (dfaProb n).expect (Ψ t1') := by
    rw [FinProb.prob_eq_expect_indicator, ← FinProb.expect_const_mul]
    refine FinProb.expect_mono _ fun A => ?_
    dsimp only [Ψ]
    split_ifs with h
    · have hlt : (backLayer A T t1').card < K0' := (h.2.1 t1' le_rfl).2
      have hle : ((backLayer A T t1').card : ℝ) + 1 ≤ (K0' : ℝ) := by exact_mod_cast hlt
      rw [mul_one]
      exact one_div_le_one_div_of_le (by positivity) hle
    · simp
  -- Numerical bound: (K0' / 2) * (3/4)^t1' ≤ 1 / (16 * n^3)
  have hnum : ((K0' : ℝ) / 2) * (3 / 4 : ℝ) ^ t1' ≤ 1 / (16 * (n : ℝ) ^ 3) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith only [this]
    -- (3/4)^t1' ≤ n^(-31/10) since (4/3)^29 ≥ 2^12 and 7.5 * 12 / 29 > 3.1
    have h43 : (2 : ℝ) ^ (12 : ℕ) ≤ (4 / 3 : ℝ) ^ (29 : ℕ) := by norm_num
    have hlog43 : (12 / 29 : ℝ) * Real.log 2 ≤ Real.log (4 / 3 : ℝ) := by
      have h := Real.log_le_log (by positivity) h43
      rw [Real.log_pow, Real.log_pow] at h
      push_cast at h; linarith only [h]
    have ht1_ge : (15 / 2 : ℝ) * log2Real n ≤ (t1' : ℝ) := Nat.le_ceil _
    have hpow34 : (3 / 4 : ℝ) ^ t1' ≤ (n : ℝ) ^ (-(31 : ℝ) / 10) := by
      have hinv : (3 / 4 : ℝ) ^ t1' = Real.exp (-(t1' : ℝ) * Real.log (4 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        congr 1
        rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
      rw [hinv, Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [log_ge_346 hn]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
      have h1 : (15 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log 2) * Real.log (4 / 3 : ℝ) ≤
          (t1' : ℝ) * Real.log (4 / 3 : ℝ) := by
        unfold log2Real at ht1_ge
        exact mul_le_mul_of_nonneg_right ht1_ge (le_of_lt hlog43_pos)
      have h2 : (31 / 10 : ℝ) * Real.log (n : ℝ) ≤
          (15 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log 2) * Real.log (4 / 3 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog43
          (show 0 ≤ (15 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log 2) by positivity)
        have hsimp : (15 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log 2) * ((12 / 29 : ℝ) * Real.log 2) =
            (90 / 29 : ℝ) * Real.log (n : ℝ) := by field_simp; ring
        have h90 : (31 / 10 : ℝ) * Real.log (n : ℝ) ≤ (90 / 29 : ℝ) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hlogn_nn
        linarith only [hmul, hsimp, h90]
      linarith only [h1, h2]
    -- Bound K0' ≤ 4000 * n^(1/20)
    have hK0_le : (K0' : ℝ) ≤ 4000 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have hceil : (K0' : ℝ) < 100 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by
        have := log_ge_346 hn; linarith only [this])
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) / ((1 : ℝ) / 20) :=
        log_le_rpow_div_pos hn_pos (by norm_num)
      have hn120 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by simpa using two_pow_le_of_N0 hn (k := 1) (by norm_num)
        exact Real.one_le_rpow (by linarith only [h2]) (by norm_num)
      linarith only [hceil, hlog, hn120]
    -- 2000 * 16 = 32000 ≤ 2^25 ≤ n^(1/20)
    have h32000 : (32000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
      have h500 : (2 : ℝ) ^ 500 ≤ (n : ℝ) := two_pow_le_of_N0 hn (k := 500) le_rfl
      have h1 : (2 : ℝ) ^ 25 ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
        calc (2 : ℝ) ^ 25 = ((2 : ℝ) ^ 500) ^ ((1 : ℝ) / 20) := by
              rw [← Real.rpow_natCast (2 : ℝ) 500, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (2 : ℝ) 25]; norm_num
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) h500 (by norm_num)
      have h2 : (32000 : ℝ) ≤ (2 : ℝ) ^ 25 := by norm_num
      linarith only [h1, h2]
    calc ((K0' : ℝ) / 2) * (3 / 4 : ℝ) ^ t1'
        ≤ (2000 * (n : ℝ) ^ ((1 : ℝ) / 20)) * (n : ℝ) ^ (-(31 : ℝ) / 10) := by
          gcongr; linarith only [hK0_le]
      _ = 2000 * (n : ℝ) ^ (-(61 : ℝ) / 20) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
      _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 20) / 16) * (n : ℝ) ^ (-(61 : ℝ) / 20) := by
          gcongr; linarith only [h32000]
      _ = 1 / (16 * (n : ℝ) ^ 3) := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]
          rw [show (1 : ℝ) / 20 + -(61 : ℝ) / 20 = -(3 : ℝ) by norm_num,
              Real.rpow_neg (le_of_lt hn_pos),
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp
  have hPnn : 0 ≤ (dfaProb n).prob (fun A => IsClosedSet A T) := FinProb.prob_nonneg _ _
  have hmain : (dfaProb n).prob (fun A =>
      IsClosedSet A T ∧
      (∀ j ≤ t1', 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
      (backBall A T t1').card < n / 20) ≤
      (K0' : ℝ) * ((3 / 4 : ℝ) ^ t1' * ((1 / 2 : ℝ) * (dfaProb n).prob (fun A => IsClosedSet A T))) := by
    have h1 := le_trans hmarkov (le_trans (hiter t1') (mul_le_mul_of_nonneg_left hΨ0 (by positivity)))
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hK0_pos)
    have h3 : (K0' : ℝ) * (1 / (K0' : ℝ) * (dfaProb n).prob (fun A =>
        IsClosedSet A T ∧
        (∀ j ≤ t1', 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
        (backBall A T t1').card < n / 20)) =
        (dfaProb n).prob (fun A =>
        IsClosedSet A T ∧
        (∀ j ≤ t1', 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
        (backBall A T t1').card < n / 20) := by field_simp
    linarith only [h2, h3]
  calc (dfaProb n).prob (fun A =>
        IsClosedSet A T ∧
        (∀ j ≤ t1', 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
        (backBall A T t1').card < n / 20)
      ≤ ((K0' : ℝ) / 2 * (3 / 4 : ℝ) ^ t1') * (dfaProb n).prob (fun A => IsClosedSet A T) := by
        linarith only [hmain]
    _ ≤ (1 / (16 * (n : ℝ) ^ 3)) * (dfaProb n).prob (fun A => IsClosedSet A T) :=
        mul_le_mul_of_nonneg_right hnum hPnn
    _ = (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) := by ring

/-- Phase 1b single-step Chernoff bound: when `s_d ≥ K₀'` and `m_d < n / 20`,
`P(s_{d+1} < 1.5 s_d | H_d) ≤ n^{-3.3}`. -/
private lemma prob_phase1b_step_bad_for_T {n : ℕ} [NeZero n] (hn : N0 ≤ n)
    (T : Finset (Fin n)) (d : ℕ) :
    let K0' := Nat.ceil (100 * Real.log (n : ℝ))
    (dfaProb n).prob (fun A =>
      IsClosedSet A T ∧
      K0' ≤ (backLayer A T d).card ∧
      (backBall A T d).card < n / 20 ∧
      ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)) ≤
    (dfaProb n).prob (fun A => IsClosedSet A T) * (n : ℝ) ^ (-(33 : ℝ) / 10) := by
  intro K0'
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith only [this]
  rw [FinProb.prob_eq_expect_indicator]
  have hsplit := expect_eq_sum_traces T d (fun A =>
    if K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
        ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)
    then (1 : ℝ) else 0)
  have hLHS : (dfaProb n).expect (fun A =>
      open Classical in if IsClosedSet A T ∧ K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
          ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)
      then (1 : ℝ) else 0) =
      ∑ tr : Fin (d + 1) → Finset (Fin n),
        (dfaProb n).expect (fun A =>
          if hasBackTrace T d tr A then
            (if K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
                ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)
            then (1 : ℝ) else 0)
          else 0) := by
    calc _ = (dfaProb n).expect (fun A => open Classical in if IsClosedSet A T then
            (if K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
                ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)
            then (1 : ℝ) else 0) else 0) := by congr 1; ext A; split_ifs <;> simp_all
      _ = ∑ tr : Fin (d + 1) → Finset (Fin n),
            (dfaProb n).expect (fun A => open Classical in if hasBackTrace T d tr A then
              (if K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
                  ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)
              then (1 : ℝ) else 0) else 0) := hsplit
      _ = _ := Finset.sum_congr rfl fun tr _ => by congr 1
  have hgoal_eq : (dfaProb n).expect (fun ω =>
      open Classical in if IsClosedSet ω T ∧ K0' ≤ (backLayer ω T d).card ∧
          (backBall ω T d).card < n / 20 ∧
          ((backLayer ω T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer ω T d).card : ℝ)
      then (1 : ℝ) else 0) =
      ∑ tr : Fin (d + 1) → Finset (Fin n),
        (dfaProb n).expect (fun A =>
          if hasBackTrace T d tr A then
            (if K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
                ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)
            then (1 : ℝ) else 0)
          else 0) := hLHS
  suffices hstep_sum : ∑ tr : Fin (d + 1) → Finset (Fin n),
        (dfaProb n).expect (fun A =>
          if hasBackTrace T d tr A then
            (if K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
                ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)
            then (1 : ℝ) else 0)
          else 0) ≤
      (dfaProb n).prob (fun A => IsClosedSet A T) * (n : ℝ) ^ (-(33 : ℝ) / 10) by
    calc _ = (dfaProb n).expect (fun ω =>
            open Classical in if IsClosedSet ω T ∧ K0' ≤ (backLayer ω T d).card ∧
              (backBall ω T d).card < n / 20 ∧
              ((backLayer ω T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer ω T d).card : ℝ)
            then (1 : ℝ) else 0) := by congr 1; ext A; split_ifs <;> rfl
      _ = _ := hgoal_eq
      _ ≤ _ := hstep_sum
  rw [← sum_prob_traces T d, Finset.sum_mul]
  refine Finset.sum_le_sum fun tr _ => ?_
  by_cases hgood : ∃ A₀ : BinaryDFA n, hasBackTrace T d tr A₀ ∧
      K0' ≤ (backLayer A₀ T d).card ∧ (backBall A₀ T d).card < n / 20
  · rcases hgood with ⟨A₀, hA₀tr, hA₀K, hA₀B⟩
    have hL_eq : traceLayer T d tr = backLayer A₀ T d := by
      unfold traceLayer
      split_ifs with hd
      · subst hd; rfl
      · cases d with
        | zero => contradiction
        | succ k =>
          simpa [backLayer] using congrArg₂ (· \ ·) (hA₀tr.2 (Fin.last (k + 1))).symm
            (hA₀tr.2 ⟨k, by omega⟩).symm
    have hU_eq : traceRem d tr = backRem A₀ T d := by
      simpa [traceRem, backRem] using congrArg (Finset.univ \ ·) (hA₀tr.2 (Fin.last d)).symm
    set u := (traceRem d tr).card
    set s := (traceLayer T d tr).card
    have hsame : ∀ A, hasBackTrace T d tr A →
        backLayer A T d = traceLayer T d tr ∧ backBall A T d = backBall A₀ T d := by
      intro A hA
      refine ⟨?_, (hA.2 (Fin.last d)).trans (hA₀tr.2 (Fin.last d)).symm⟩
      rw [hL_eq]
      cases d with
      | zero => rfl
      | succ k =>
        have h1 : backBall A T (k + 1) = backBall A₀ T (k + 1) :=
          (hA.2 (Fin.last (k + 1))).trans (hA₀tr.2 (Fin.last (k + 1))).symm
        have h2 : backBall A T k = backBall A₀ T k :=
          (hA.2 ⟨k, by omega⟩).trans (hA₀tr.2 ⟨k, by omega⟩).symm
        simp [backLayer, h1, h2]
    have heq_f : (dfaProb n).expect (fun A =>
        if hasBackTrace T d tr A then
          (if K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
              ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)
          then (1 : ℝ) else 0)
        else 0) =
        (dfaProb n).expect (fun A =>
          if hasBackTrace T d tr A then
            (if ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * (s : ℝ) then (1 : ℝ) else 0)
          else 0) := by
      congr 1; ext A
      by_cases hA : hasBackTrace T d tr A
      · have hsA := hsame A hA
        have hK' : K0' ≤ (backLayer A T d).card := by rw [hsA.1, hL_eq]; exact hA₀K
        have hB' : (backBall A T d).card < n / 20 := by rw [hsA.2]; exact hA₀B
        have hs_eq : (backLayer A T d).card = s := by dsimp only [s]; rw [hsA.1]
        have hKs : K0' ≤ s := hs_eq ▸ hK'
        rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn),
            ite_eq_left_iff.mpr (fun hn => absurd hA hn)]
        simp [hKs, hB', hs_eq]
      · simp [hA]
    have heq_trace : (dfaProb n).expect (fun A =>
        if hasBackTrace T d tr A then
          (if ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * (s : ℝ) then (1 : ℝ) else 0)
        else 0) =
        (dfaProb n).prob (hasBackTrace T d tr) *
          binomExpect (traceRem d tr).card (traceProb T d tr)
            (traceProb_nonneg T d tr) (traceProb_le_one T d tr)
            (fun y => if (y : ℝ) < (3 / 2 : ℝ) * (s : ℝ) then (1 : ℝ) else 0) := by
      rw [← expect_backLayer_of_trace]
    rw [heq_f, heq_trace]
    refine mul_le_mul_of_nonneg_left ?_ (FinProb.prob_nonneg _ _)
    -- Apply FinProb.chernoff_pi_lower to binomProb u (traceProb T d tr)
    set p := traceProb T d tr
    have hp0 := traceProb_nonneg T d tr
    have hp1 := traceProb_le_one T d tr
    have hsK : K0' ≤ s := by dsimp only [s]; rw [hL_eq]; exact hA₀K
    have hK0_ge : 100 * Real.log (n : ℝ) ≤ (K0' : ℝ) := Nat.le_ceil _
    have hs1 : 1 ≤ s := by
      have hlog := log_ge_346 hn
      have : (1 : ℝ) ≤ (s : ℝ) := by
        have hsK' : (K0' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsK
        linarith only [hlog, hK0_ge, hsK']
      exact_mod_cast this
    have hu_ge : 19 * s ≤ u := by
      have hsu : s ≤ (backBall A₀ T d).card := by
        dsimp only [s]; rw [hL_eq]
        cases d with
        | zero => exact le_rfl
        | succ k => exact Finset.card_le_card Finset.sdiff_subset
      have huc : u = n - (backBall A₀ T d).card := by
        dsimp only [u]; rw [hU_eq, backRem, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
      omega
    have hp_eq : p = 1 - ((u : ℝ) / ((u : ℝ) + (s : ℝ))) ^ 2 := by
      dsimp only [p, traceProb]
      have hne : u + s ≠ 0 := by omega
      exact ite_eq_right_iff.mpr (fun hp => absurd hp hne)
    have hμ_ge : (741 / 400 : ℝ) * (s : ℝ) ≤ (u : ℝ) * p := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      have hus_pos : (0 : ℝ) < (u : ℝ) + (s : ℝ) := add_pos hu_pos hs_pos
      have hratio : (19 / 20 : ℝ) ≤ (u : ℝ) / ((u : ℝ) + (s : ℝ)) := by
        rw [le_div_iff₀ hus_pos]
        have huR : (19 : ℝ) * (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
        linarith only [huR]
      have hident : (u : ℝ) * p = (s : ℝ) * (((u : ℝ) / ((u : ℝ) + (s : ℝ))) *
          (1 + (u : ℝ) / ((u : ℝ) + (s : ℝ)))) := by
        rw [hp_eq]; field_simp; ring
      rw [hident]
      have hq : (741 / 400 : ℝ) ≤ ((u : ℝ) / ((u : ℝ) + (s : ℝ))) *
          (1 + (u : ℝ) / ((u : ℝ) + (s : ℝ))) := by nlinarith only [hratio]
      have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hs_pos)
      linarith only [hmul]
    let f_ind : Fin u → Bool → ℝ := fun _ b => if b = true then 1 else 0
    have hsum_exp : ∑ i : Fin u, (FinProb.bernoulli p hp0 hp1).expect (f_ind i) = (u : ℝ) * p := by
      have h1 : ∀ i : Fin u, (FinProb.bernoulli p hp0 hp1).expect (f_ind i) = p := fun _ => by
        simp [FinProb.expect, FinProb.bernoulli, f_ind]
      simp [h1]
    have hcher := FinProb.chernoff_pi_lower
      (P := fun _ : Fin u => FinProb.bernoulli p hp0 hp1)
      (f := f_ind)
      (h01 := fun _ b => by dsimp only [f_ind]; split_ifs <;> norm_num)
      (μ := (741 / 400 : ℝ) * (s : ℝ))
      (δ := 19 / 100)
      (hμ := by rw [hsum_exp]; exact hμ_ge)
      (hδ0 := by norm_num) (hδ1 := by norm_num)
    have hbe_le_prob : binomExpect u p hp0 hp1
        (fun y => if (y : ℝ) < (3 / 2 : ℝ) * (s : ℝ) then (1 : ℝ) else 0) ≤
        (binomProb u p hp0 hp1).prob
          (fun x => ∑ i : Fin u, f_ind i (x i) ≤ (1 - 19 / 100 : ℝ) * ((741 / 400 : ℝ) * (s : ℝ))) := by
      unfold binomExpect
      rw [← FinProb.prob_eq_expect_indicator]
      refine FinProb.prob_mono _ fun x hx => ?_
      have hsum_eq : ∑ i : Fin u, f_ind i (x i) = (binomCount x : ℝ) := by
        simp [f_ind, binomCount]
      rw [hsum_eq]
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith only [hx, hs_nn]
    calc binomExpect u p hp0 hp1 (fun y => if (y : ℝ) < (3 / 2 : ℝ) * (s : ℝ) then 1 else 0)
        ≤ Real.exp (-(19 / 100 : ℝ) ^ 2 * ((741 / 400 : ℝ) * (s : ℝ)) / 2) :=
          le_trans hbe_le_prob hcher
      _ ≤ (n : ℝ) ^ (-(33 : ℝ) / 10) := by
          rw [Real.rpow_def_of_pos hn_pos]
          apply Real.exp_le_exp.mpr
          have hs_ge : 100 * Real.log (n : ℝ) ≤ (s : ℝ) := by
            have hsK' : (K0' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsK
            linarith only [hK0_ge, hsK']
          have hlog_pos : 0 ≤ Real.log (n : ℝ) := by linarith only [log_ge_346 hn]
          nlinarith only [hs_ge, hlog_pos]
  · have hzero : (dfaProb n).expect (fun A =>
        if hasBackTrace T d tr A then
          (if K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
              ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)
          then (1 : ℝ) else 0)
        else 0) = 0 := by
      unfold FinProb.expect
      refine Finset.sum_eq_zero fun A _ => ?_
      by_cases hA : hasBackTrace T d tr A
      · have hnot : ¬ (K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
            ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)) := by
          rintro ⟨h1, h2, _⟩; exact hgood ⟨A, hA, h1, h2⟩
        simp [hA, hnot]
      · simp [hA]
    rw [hzero]
    exact mul_nonneg (FinProb.prob_nonneg _ _) (by positivity)

/-- Phase 2 single-step Hoeffding bound: when `u_d > n / 20`,
`P(u_{d+1} > u_d (u_d / (u_d + s_d))² + n / 1000 | H_d) ≤ n^{-5}`. -/
private lemma prob_phase2_step_bad_for_T {n : ℕ} [NeZero n] (hn : N0 ≤ n)
    (T : Finset (Fin n)) (d : ℕ) :
    (dfaProb n).prob (fun A =>
      IsClosedSet A T ∧
      n / 20 < (backRem A T d).card ∧
      ((backRem A T d).card : ℝ) *
        (((backRem A T d).card : ℝ) /
          (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
        (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)) ≤
    (dfaProb n).prob (fun A => IsClosedSet A T) * (n : ℝ) ^ (-(5 : ℤ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith only [this]
  rw [FinProb.prob_eq_expect_indicator]
  have hsplit := expect_eq_sum_traces T d (fun A =>
    if n / 20 < (backRem A T d).card ∧
      ((backRem A T d).card : ℝ) *
        (((backRem A T d).card : ℝ) /
          (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
        (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)
    then (1 : ℝ) else 0)
  have hLHS : (dfaProb n).expect (fun A =>
      open Classical in if IsClosedSet A T ∧ n / 20 < (backRem A T d).card ∧
        ((backRem A T d).card : ℝ) *
          (((backRem A T d).card : ℝ) /
            (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
          (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)
      then (1 : ℝ) else 0) =
      ∑ tr : Fin (d + 1) → Finset (Fin n),
        (dfaProb n).expect (fun A =>
          if hasBackTrace T d tr A then
            (if n / 20 < (backRem A T d).card ∧
              ((backRem A T d).card : ℝ) *
                (((backRem A T d).card : ℝ) /
                  (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
                (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)
            then (1 : ℝ) else 0)
          else 0) := by
    calc _ = (dfaProb n).expect (fun A => open Classical in if IsClosedSet A T then
            (if n / 20 < (backRem A T d).card ∧
              ((backRem A T d).card : ℝ) *
                (((backRem A T d).card : ℝ) /
                  (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
                (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)
            then (1 : ℝ) else 0) else 0) := by congr 1; ext A; split_ifs <;> simp_all
      _ = ∑ tr : Fin (d + 1) → Finset (Fin n),
            (dfaProb n).expect (fun A => open Classical in if hasBackTrace T d tr A then
              (if n / 20 < (backRem A T d).card ∧
                ((backRem A T d).card : ℝ) *
                  (((backRem A T d).card : ℝ) /
                    (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
                  (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)
              then (1 : ℝ) else 0) else 0) := hsplit
      _ = _ := Finset.sum_congr rfl fun tr _ => by congr 1
  have hgoal_eq : (dfaProb n).expect (fun ω =>
      open Classical in if IsClosedSet ω T ∧ n / 20 < (backRem ω T d).card ∧
        ((backRem ω T d).card : ℝ) *
          (((backRem ω T d).card : ℝ) /
            (((backRem ω T d).card : ℝ) + ((backLayer ω T d).card : ℝ))) ^ 2 +
          (n : ℝ) / 1000 < ((backRem ω T (d + 1)).card : ℝ)
      then (1 : ℝ) else 0) =
      ∑ tr : Fin (d + 1) → Finset (Fin n),
        (dfaProb n).expect (fun A =>
          if hasBackTrace T d tr A then
            (if n / 20 < (backRem A T d).card ∧
              ((backRem A T d).card : ℝ) *
                (((backRem A T d).card : ℝ) /
                  (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
                (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)
            then (1 : ℝ) else 0)
          else 0) := hLHS
  suffices hstep_sum : ∑ tr : Fin (d + 1) → Finset (Fin n),
        (dfaProb n).expect (fun A =>
          if hasBackTrace T d tr A then
            (if n / 20 < (backRem A T d).card ∧
              ((backRem A T d).card : ℝ) *
                (((backRem A T d).card : ℝ) /
                  (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
                (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)
            then (1 : ℝ) else 0)
          else 0) ≤
      (dfaProb n).prob (fun A => IsClosedSet A T) * (n : ℝ) ^ (-(5 : ℤ)) by
    calc _ = (dfaProb n).expect (fun ω =>
            open Classical in if IsClosedSet ω T ∧ n / 20 < (backRem ω T d).card ∧
              ((backRem ω T d).card : ℝ) *
                (((backRem ω T d).card : ℝ) /
                  (((backRem ω T d).card : ℝ) + ((backLayer ω T d).card : ℝ))) ^ 2 +
                (n : ℝ) / 1000 < ((backRem ω T (d + 1)).card : ℝ)
            then (1 : ℝ) else 0) := by congr 1; ext A; split_ifs <;> rfl
      _ = _ := hgoal_eq
      _ ≤ _ := hstep_sum
  rw [← sum_prob_traces T d, Finset.sum_mul]
  refine Finset.sum_le_sum fun tr _ => ?_
  by_cases hgood : ∃ A₀ : BinaryDFA n, hasBackTrace T d tr A₀ ∧ n / 20 < (backRem A₀ T d).card
  · rcases hgood with ⟨A₀, hA₀tr, hA₀u⟩
    have hL_eq : traceLayer T d tr = backLayer A₀ T d := by
      unfold traceLayer
      split_ifs with hd
      · subst hd; rfl
      · cases d with
        | zero => contradiction
        | succ k =>
          simpa [backLayer] using congrArg₂ (· \ ·) (hA₀tr.2 (Fin.last (k + 1))).symm
            (hA₀tr.2 ⟨k, by omega⟩).symm
    have hU_eq : traceRem d tr = backRem A₀ T d := by
      simpa [traceRem, backRem] using congrArg (Finset.univ \ ·) (hA₀tr.2 (Fin.last d)).symm
    set u := (traceRem d tr).card
    set s := (traceLayer T d tr).card
    have hu_posN : 0 < u := by dsimp only [u]; rw [hU_eq]; omega
    have hu_le_n : u ≤ n := by
      dsimp only [u]; rw [hU_eq, backRem]; exact (Finset.card_le_univ _).trans (by simp)
    have hrem_succ : ∀ A, hasBackTrace T d tr A →
        (backRem A T (d + 1)).card = u - (backLayer A T (d + 1)).card := by
      intro A hA
      have hB : backBall A T d = tr (Fin.last d) := hA.2 (Fin.last d)
      have hdisj : Disjoint (backBall A T d) (backLayer A T (d + 1)) := by
        simp [backLayer, disjoint_sdiff_self_right]
      have hunion : backBall A T (d + 1) = backBall A T d ∪ backLayer A T (d + 1) := by
        simp [backLayer, Finset.union_sdiff_of_subset (backBall_subset_succ A T d)]
      have hc1 : (backRem A T (d + 1)).card = n - (backBall A T (d + 1)).card := by
        rw [backRem, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
      have hc2 : u = n - (backBall A T d).card := by
        unfold u traceRem
        rw [← hB, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
      have hc3 : (backBall A T (d + 1)).card = (backBall A T d).card + (backLayer A T (d + 1)).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      omega
    have hlayer_le : ∀ A, hasBackTrace T d tr A → (backLayer A T (d + 1)).card ≤ u := by
      intro A hA
      have hB : backBall A T d = tr (Fin.last d) := hA.2 (Fin.last d)
      have hsub : backLayer A T (d + 1) ⊆ traceRem d tr := by
        intro v hv
        rw [backLayer, Finset.mem_sdiff] at hv
        rw [traceRem, Finset.mem_sdiff, ← hB]
        exact ⟨Finset.mem_univ _, hv.2⟩
      exact Finset.card_le_card hsub
    have heq_f : (dfaProb n).expect (fun A =>
        if hasBackTrace T d tr A then
          (if n / 20 < (backRem A T d).card ∧
            ((backRem A T d).card : ℝ) *
              (((backRem A T d).card : ℝ) /
                (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
              (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)
          then (1 : ℝ) else 0)
        else 0) =
        (dfaProb n).expect (fun A =>
          if hasBackTrace T d tr A then
            (if (u : ℝ) * (1 - traceProb T d tr) + (n : ℝ) / 1000 <
                ((u - (backLayer A T (d + 1)).card : ℕ) : ℝ)
            then (1 : ℝ) else 0)
          else 0) := by
      congr 1; ext A
      by_cases hA : hasBackTrace T d tr A
      · have hU_A : backRem A T d = traceRem d tr := by
          simpa [backRem, traceRem] using congrArg (Finset.univ \ ·) (hA.2 (Fin.last d))
        have hL_A : backLayer A T d = traceLayer T d tr := by
          rw [hL_eq]
          cases d with
          | zero => rfl
          | succ k =>
            have h1 : backBall A T (k + 1) = backBall A₀ T (k + 1) :=
              (hA.2 (Fin.last (k + 1))).trans (hA₀tr.2 (Fin.last (k + 1))).symm
            have h2 : backBall A T k = backBall A₀ T k :=
              (hA.2 ⟨k, by omega⟩).trans (hA₀tr.2 ⟨k, by omega⟩).symm
            simp [backLayer, h1, h2]
        have hu_gt : n / 20 < (backRem A T d).card := by rw [hU_A, hU_eq]; exact hA₀u
        have h1mp : 1 - traceProb T d tr = ((u : ℝ) / ((u : ℝ) + (s : ℝ))) ^ 2 := by
          unfold traceProb; dsimp only
          have hne : u + s ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne)]; ring
        rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn),
            ite_eq_left_iff.mpr (fun hn => absurd hA hn),
            hrem_succ A hA, h1mp, hU_A, hL_A]
        simp [u, s, show n / 20 < (traceRem d tr).card by rw [hU_eq]; exact hA₀u]
      · simp [hA]
    have heq_trace : (dfaProb n).expect (fun A =>
        if hasBackTrace T d tr A then
          (if (u : ℝ) * (1 - traceProb T d tr) + (n : ℝ) / 1000 <
              ((u - (backLayer A T (d + 1)).card : ℕ) : ℝ)
          then (1 : ℝ) else 0)
        else 0) =
        (dfaProb n).prob (hasBackTrace T d tr) *
          binomExpect (traceRem d tr).card (traceProb T d tr)
            (traceProb_nonneg T d tr) (traceProb_le_one T d tr)
            (fun y => if (u : ℝ) * (1 - traceProb T d tr) + (n : ℝ) / 1000 < ((u - y : ℕ) : ℝ)
              then (1 : ℝ) else 0) := by
      rw [← expect_backLayer_of_trace]
    rw [heq_f, heq_trace]
    refine mul_le_mul_of_nonneg_left ?_ (FinProb.prob_nonneg _ _)
    set p := traceProb T d tr
    have hp0 := traceProb_nonneg T d tr
    have hp1 := traceProb_le_one T d tr
    let f_zero : Fin u → Bool → ℝ := fun _ b => if b = true then 0 else 1
    have hsum_exp : ∑ i : Fin u, (FinProb.bernoulli p hp0 hp1).expect (f_zero i) = (u : ℝ) * (1 - p) := by
      have h1 : ∀ i : Fin u, (FinProb.bernoulli p hp0 hp1).expect (f_zero i) = 1 - p := fun _ => by
        simp [FinProb.expect, FinProb.bernoulli, f_zero]
      simp [h1]; ring
    have hhoeff := FinProb.hoeffding_pi_upper
      (P := fun _ : Fin u => FinProb.bernoulli p hp0 hp1)
      (f := f_zero)
      (a := fun _ => 0) (b := fun _ => 1)
      (hfab := fun _ b => by dsimp only [f_zero]; split_ifs <;> norm_num)
      (t := (n : ℝ) / 1000) (ht := by positivity)
      (hden := by
        simp only [sub_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        exact_mod_cast hu_posN)
    have hbe_le_prob : binomExpect u p hp0 hp1
        (fun y => if (u : ℝ) * (1 - p) + (n : ℝ) / 1000 < ((u - y : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        (binomProb u p hp0 hp1).prob
          (fun x => (n : ℝ) / 1000 ≤ (∑ i : Fin u, f_zero i (x i)) -
            ∑ i : Fin u, (FinProb.bernoulli p hp0 hp1).expect (f_zero i)) := by
      unfold binomExpect
      rw [← FinProb.prob_eq_expect_indicator]
      refine FinProb.prob_mono _ fun x hx => ?_
      rw [hsum_exp]
      have hsum_eq : ∑ i : Fin u, f_zero i (x i) = ((u - binomCount x : ℕ) : ℝ) := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin u))) (p := fun i => x i = true)
        rw [Finset.card_univ, Fintype.card_fin] at htot
        have hc : (Finset.univ.filter (fun i : Fin u => ¬ x i = true)).card = u - binomCount x := by
          unfold binomCount; omega
        rw [← hc]
        simp [f_zero, Finset.sum_ite]
      rw [hsum_eq]
      linarith only [hx]
    calc binomExpect u p hp0 hp1
          (fun y => if (u : ℝ) * (1 - p) + (n : ℝ) / 1000 < ((u - y : ℕ) : ℝ) then 1 else 0)
        ≤ Real.exp (-2 * ((n : ℝ) / 1000) ^ 2 / ∑ _i : Fin u, ((1 : ℝ) - 0) ^ 2) :=
          le_trans hbe_le_prob hhoeff
      _ ≤ (n : ℝ) ^ (-(5 : ℤ)) := by
          simp only [sub_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn_pos]
          apply Real.exp_le_exp.mpr
          have hu_posR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_posN
          have hu_leR : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hu_le_n
          have h1 : -2 * ((n : ℝ) / 1000) ^ 2 / (u : ℝ) ≤ -2 * ((n : ℝ) / 1000) ^ 2 / (n : ℝ) := by
            have hnum : 0 ≤ 2 * ((n : ℝ) / 1000) ^ 2 := by positivity
            have hdiv := div_le_div_of_nonneg_left hnum hu_posR hu_leR
            rw [show -2 * ((n : ℝ) / 1000) ^ 2 / (u : ℝ) = -(2 * ((n : ℝ) / 1000) ^ 2 / (u : ℝ)) by ring,
                show -2 * ((n : ℝ) / 1000) ^ 2 / (n : ℝ) = -(2 * ((n : ℝ) / 1000) ^ 2 / (n : ℝ)) by ring]
            linarith only [hdiv]
          have h2 : -2 * ((n : ℝ) / 1000) ^ 2 / (n : ℝ) = -(n : ℝ) / 500000 := by
            field_simp; ring
          have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
            log_le_rpow_div_pos hn_pos (by norm_num)
          have hn12 : (2 : ℝ) ^ 250 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
            have h500 := two_pow_le_of_N0 hn (k := 500) le_rfl
            calc (2 : ℝ) ^ 250 = ((2 : ℝ) ^ 500) ^ ((1 : ℝ) / 2) := by
                  rw [← Real.rpow_natCast (2 : ℝ) 500, ← Real.rpow_mul (by norm_num),
                    ← Real.rpow_natCast (2 : ℝ) 250]; norm_num
              _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h500 (by norm_num)
          have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hbig : (5000000 : ℝ) ≤ (2 : ℝ) ^ 250 := by
            have h1' : (5000000 : ℝ) ≤ (2 : ℝ) ^ 23 := by norm_num
            have h2' : (2 : ℝ) ^ 23 ≤ (2 : ℝ) ^ 250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
            linarith only [h1', h2']
          have h5log : 5 * Real.log (n : ℝ) ≤ (n : ℝ) / 500000 := by
            have hsqrt_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
            have h5 : (5000000 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
              conv_rhs => rw [← hmul]
              have : (5000000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := le_trans hbig hn12
              gcongr
            linarith only [hlog, h5]
          push_cast
          linarith only [h1, h2, h5log]
  · have hzero : (dfaProb n).expect (fun A =>
        if hasBackTrace T d tr A then
          (if n / 20 < (backRem A T d).card ∧
            ((backRem A T d).card : ℝ) *
              (((backRem A T d).card : ℝ) /
                (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
              (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)
          then (1 : ℝ) else 0)
        else 0) = 0 := by
      unfold FinProb.expect
      refine Finset.sum_eq_zero fun A _ => ?_
      by_cases hA : hasBackTrace T d tr A
      · have hnot : ¬ (n / 20 < (backRem A T d).card ∧
            ((backRem A T d).card : ℝ) *
              (((backRem A T d).card : ℝ) /
                (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
              (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)) := by
          rintro ⟨hu, _⟩; exact hgood ⟨A, hA, hu⟩
        simp [hA, hnot]
      · simp [hA]
    rw [hzero]
    exact mul_nonneg (FinProb.prob_nonneg _ _) (by positivity)

/-- Deterministic Phases 1 + 2: if none of the Phase 1a, 1b, 2 bad events occur for a
synchronizing DFA `A` with nonempty closed `T` (`|T| ≤ 3`), then `|U_{t₁' + t₁'' + 31}| ≤ n / 20`. -/
private lemma phase12_reach_of_good {n : ℕ} (hn : N0 ≤ n) {A : BinaryDFA n}
    (hA : IsSynchronizing A) {T : Finset (Fin n)} (hT1 : 1 ≤ T.card) (hT3 : T.card ≤ 3)
    (hTcl : IsClosedSet A T)
    (h1a : ¬ ((∀ j ≤ Nat.ceil ((15 / 2 : ℝ) * log2Real n),
        1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < Nat.ceil (100 * Real.log (n : ℝ))) ∧
      (backBall A T (Nat.ceil ((15 / 2 : ℝ) * log2Real n))).card < n / 20))
    (h1b : ∀ d < Nat.ceil ((15 / 2 : ℝ) * log2Real n) + Nat.ceil ((9 / 5 : ℝ) * log2Real n),
      Nat.ceil (100 * Real.log (n : ℝ)) ≤ (backLayer A T d).card →
      (backBall A T d).card < n / 20 →
      (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ) ≤ ((backLayer A T (d + 1)).card : ℝ))
    (h2 : ∀ d < Nat.ceil ((15 / 2 : ℝ) * log2Real n) + Nat.ceil ((9 / 5 : ℝ) * log2Real n) + 31,
      n / 20 < (backRem A T d).card →
      ((backRem A T (d + 1)).card : ℝ) ≤
        ((backRem A T d).card : ℝ) *
          (((backRem A T d).card : ℝ) /
            (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
          (n : ℝ) / 1000) :
    (backRem A T (Nat.ceil ((15 / 2 : ℝ) * log2Real n) +
      Nat.ceil ((9 / 5 : ℝ) * log2Real n) + 31)).card ≤ n / 20 := by
  set K0' := Nat.ceil (100 * Real.log (n : ℝ))
  set t1' := Nat.ceil ((15 / 2 : ℝ) * log2Real n)
  set t1'' := Nat.ceil ((9 / 5 : ℝ) * log2Real n)
  set D12 := t1' + t1'' + 31
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith only [this]
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  -- Helper: while backRem A T d is nonempty, backLayer A T (d + 1) is nonempty
  have hlayer_pos : ∀ d : ℕ, (backRem A T d).Nonempty → 1 ≤ (backLayer A T (d + 1)).card := by
    intro d hne
    have hdisj : Disjoint (backRem A T d) T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      exact (Finset.mem_sdiff.mp hx).2 (backBall_mono A T (Nat.zero_le _) hxT)
    have hbd := one_le_outBoundary_of_disjoint_closed hA hTne hTcl hne hdisj
    -- Any y ∈ N^+(U_d) \ U_d has some v ∈ U_d with A c v = y ∈ B_d, so v ∈ L_{d+1}
    have hne_bd : (outNeighborhood A (backRem A T d) \ backRem A T d).Nonempty :=
      Finset.card_pos.mp (by unfold outBoundary at hbd; omega)
    rcases hne_bd with ⟨y, hy⟩
    rw [Finset.mem_sdiff] at hy
    have hyB : y ∈ backBall A T d := by
      by_contra hnot
      exact hy.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    simp only [outNeighborhood, Finset.mem_union, Finset.mem_image] at hy
    have hv_in : ∃ v ∈ backRem A T d, A false v ∈ backBall A T d ∨ A true v ∈ backBall A T d := by
      rcases hy.1 with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact ⟨v, hv, Or.inl hyB⟩
      · exact ⟨v, hv, Or.inr hyB⟩
    rcases hv_in with ⟨v, hvU, hvstep⟩
    have hvnotB : v ∉ backBall A T d := (Finset.mem_sdiff.mp hvU).2
    have hvL : v ∈ backLayer A T (d + 1) := by
      rw [backLayer, Finset.mem_sdiff]
      refine ⟨?_, hvnotB⟩
      simp only [backBall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr hvstep
    exact Finset.one_le_card.mpr ⟨v, hvL⟩
  -- Helper: backBall A T d + backRem A T d = n
  have hsum_card : ∀ d : ℕ, (backBall A T d).card + (backRem A T d).card = n := by
    intro d
    rw [backRem, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : (backBall A T d).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    omega
  -- Helper: backBall A T (d + 1) = backBall A T d + backLayer A T (d + 1)
  have hball_succ : ∀ d : ℕ, (backBall A T (d + 1)).card = (backBall A T d).card + (backLayer A T (d + 1)).card := by
    intro d
    have hunion : backBall A T (d + 1) = backBall A T d ∪ backLayer A T (d + 1) := by
      simp [backLayer, Finset.union_sdiff_of_subset (backBall_subset_succ A T d)]
    have hdisj : Disjoint (backBall A T d) (backLayer A T (d + 1)) := by
      simp [backLayer, disjoint_sdiff_self_right]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Step A: Find d₁ ≤ t1' + t1'' with (backBall A T d₁).card ≥ n / 20 and (backLayer A T d₁).card ≥ 0.013 n
  -- (or already backRem A T D12 ≤ n / 20)
  by_contra hnot_done
  push Not at hnot_done
  have hrem_gt : ∀ d ≤ D12, n / 20 < (backRem A T d).card := fun d hd => by
    have hsub : backRem A T D12 ⊆ backRem A T d :=
      Finset.sdiff_subset_sdiff Subset.rfl (backBall_mono A T hd)
    exact lt_of_lt_of_le hnot_done (Finset.card_le_card hsub)
  have hall_L_pos : ∀ d ≤ D12, 1 ≤ (backLayer A T d).card := by
    intro d hd
    cases d with
    | zero => exact hT1
    | succ k =>
      have hgt := hrem_gt k (by omega)
      exact hlayer_pos k (Finset.card_pos.mp (by omega))
  -- Also (backBall A T d).card < n - n/20, and in particular at some d₀ ≤ t1', K0' ≤ s_{d₀} or m_{t1'} ≥ n/20
  -- First note: t1' * K0' ≤ n / 1000
  have ht1K0 : ((t1' : ℝ) * (K0' : ℝ) + 3) ≤ (n : ℝ) / 1000 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_ge : (69 / 100 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have hlogn_ge : 346 ≤ Real.log (n : ℝ) := log_ge_346 hn
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) :=
      log_le_rpow_div_pos hn_pos (by norm_num)
    have ht1_le : (t1' : ℝ) ≤ 12 * Real.log (n : ℝ) := by
      have hc : (t1' : ℝ) < (15 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 1 :=
        Nat.ceil_lt_add_one (by unfold log2Real; positivity)
      have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ Real.log (n : ℝ) / (69 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (by linarith only [hlogn_ge]) (by norm_num) hlog2_ge
      linarith only [hc, hdiv, hlogn_ge]
    have hK0_le : (K0' : ℝ) ≤ 101 * Real.log (n : ℝ) := by
      have hc : (K0' : ℝ) < 100 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith only [hlogn_ge])
      linarith only [hc, hlogn_ge]
    have hprod : (t1' : ℝ) * (K0' : ℝ) ≤ 1212 * (Real.log (n : ℝ)) ^ 2 := by
      have ht1_nn : (0 : ℝ) ≤ (t1' : ℝ) := by positivity
      have hK0_nn : (0 : ℝ) ≤ (K0' : ℝ) := by positivity
      nlinarith only [ht1_le, hK0_le, ht1_nn, hK0_nn, hlogn_ge]
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [hlogn_ge]
      have hsq1 : (Real.log (n : ℝ)) ^ 2 ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
        nlinarith only [hlogn_le, hlog_nn]
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
      linarith only [hsq1, hpow]
    have hn12 : (2 : ℝ) ^ 250 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h500 := two_pow_le_of_N0 hn (k := 500) le_rfl
      calc (2 : ℝ) ^ 250 = ((2 : ℝ) ^ 500) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (2 : ℝ) 500, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (2 : ℝ) 250]; norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h500 (by norm_num)
    have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hbig : (20000000000 : ℝ) ≤ (2 : ℝ) ^ 250 := by
      have h1' : (20000000000 : ℝ) ≤ (2 : ℝ) ^ 35 := by norm_num
      have h2' : (2 : ℝ) ^ 35 ≤ (2 : ℝ) ^ 250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [h1', h2']
    have hfinal : 20000000 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) / 1000 := by
      conv_rhs => rw [← hmul]
      have : (20000000000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := le_trans hbig hn12
      have hpos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
      nlinarith only [this, hpos]
    have hn12_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      linarith only [hn12, (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 250)]
    linarith only [hprod, hsq, hfinal, hn12_ge1]
  -- Existence of first d₀ ≤ t1' with K0' ≤ (backLayer A T d₀).card
  have hex_d0 : ∃ d₀ ≤ t1', K0' ≤ (backLayer A T d₀).card := by
    by_contra hno
    push Not at hno
    -- Then ∀ j ≤ t1', 1 ≤ s_j < K0', so m_{t1'} ≤ 3 + t1' * K0' ≤ n/1000 < n/20, contradicting h1a!
    have hm_le : (backBall A T t1').card ≤ T.card + t1' * K0' := by
      suffices ∀ d ≤ t1', (backBall A T d).card ≤ T.card + d * K0' from this t1' le_rfl
      intro d hd
      induction d with
      | zero => simp [backBall]
      | succ k ih =>
        have hprev := ih (by omega)
        have hlt := hno (k + 1) hd
        rw [hball_succ, Nat.succ_mul]
        omega
    have hm_lt : (backBall A T t1').card < n / 20 := by
      have hmR : ((backBall A T t1').card : ℝ) ≤ (n : ℝ) / 1000 := by
        have h1 : ((backBall A T t1').card : ℝ) ≤ (T.card : ℝ) + (t1' : ℝ) * (K0' : ℝ) := by
          exact_mod_cast hm_le
        have h3 : (T.card : ℝ) ≤ 3 := by exact_mod_cast hT3
        linarith only [h1, h3, ht1K0]
      have hn40 : 40 ≤ n := by
        have : (40 : ℝ) ≤ (n : ℝ) := le_trans (by norm_num) (two_pow_le_of_N0 hn (k := 6) (by norm_num))
        exact_mod_cast this
      have h1 : n < 20 * (n / 20) + 20 := by omega
      have h1R : (n : ℝ) < 20 * ((n / 20 : ℕ) : ℝ) + 20 := by exact_mod_cast h1
      have hdiv : (n : ℝ) / 1000 < ((n / 20 : ℕ) : ℝ) := by
        have hn40R : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
        linarith only [h1R, hn40R]
      exact_mod_cast lt_of_le_of_lt hmR hdiv
    exact h1a ⟨fun j hj => ⟨hall_L_pos j (by omega), hno j hj⟩, hm_lt⟩
  -- Pick minimal d₀ ≤ t1' with K0' ≤ s_{d₀}
  let d₀ := Nat.find hex_d0
  have hd₀_spec : d₀ ≤ t1' ∧ K0' ≤ (backLayer A T d₀).card := Nat.find_spec hex_d0
  have hd₀_min : ∀ j < d₀, (backLayer A T j).card < K0' := fun j hj => by
    by_contra hge
    push Not at hge
    exact Nat.find_min hex_d0 hj ⟨by omega, hge⟩
  -- Bound m_{d₀ - 1} (or 0 if d₀ = 0) ≤ 3 + t1' * K0' ≤ n / 1000
  have hpre_mass : ∀ d ≤ d₀, (backBall A T d).card - (backLayer A T d).card ≤ 3 + t1' * K0' := by
    intro d hd
    cases d with
    | zero => simp [backBall, backLayer]
    | succ k =>
      have hk : k < d₀ := by omega
      rw [hball_succ, Nat.add_sub_cancel]
      have hm_le : (backBall A T k).card ≤ T.card + k * K0' := by
        suffices ∀ m ≤ k, (backBall A T m).card ≤ T.card + m * K0' from this k le_rfl
        intro m hm
        induction m with
        | zero => simp [backBall]
        | succ r ih =>
          have hprev := ih (by omega)
          have hlt := hd₀_min (r + 1) (by omega)
          rw [hball_succ, Nat.succ_mul]; omega
      have hmul : k * K0' ≤ t1' * K0' := Nat.mul_le_mul_right K0' (by omega)
      omega
  -- Step B: Find first d₁ ≥ d₀ with (backBall A T d₁).card ≥ n / 20, and show d₁ ≤ d₀ + t1'' and s_{d₁} ≥ 0.013 n
  have hex_d1 : ∃ k ≤ t1'', n / 20 ≤ (backBall A T (d₀ + k)).card := by
    by_contra hno
    push Not at hno
    -- Then for all k ≤ t1'', s_{d₀ + k} ≥ (3/2)^k * K0'
    have hgrow : ∀ k ≤ t1'',
        (3 / 2 : ℝ) ^ k * (K0' : ℝ) ≤ ((backLayer A T (d₀ + k)).card : ℝ) := by
      intro k hk
      induction k with
      | zero => simp; exact_mod_cast hd₀_spec.2
      | succ k ih =>
        have hprev := ih (by omega)
        have hK_le : K0' ≤ (backLayer A T (d₀ + k)).card := by
          have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have hK0_nn : (0 : ℝ) ≤ (K0' : ℝ) := by positivity
          have : (K0' : ℝ) ≤ ((backLayer A T (d₀ + k)).card : ℝ) := by nlinarith only [hprev, h1, hK0_nn]
          exact_mod_cast this
        have hm_lt : (backBall A T (d₀ + k)).card < n / 20 := hno k (by omega)
        have hstep := h1b (d₀ + k) (by omega) hK_le hm_lt
        rw [show d₀ + (k + 1) = (d₀ + k) + 1 by omega]
        calc (3 / 2 : ℝ) ^ (k + 1) * (K0' : ℝ)
            = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * (K0' : ℝ)) := by rw [pow_succ]; ring
          _ ≤ (3 / 2 : ℝ) * ((backLayer A T (d₀ + k)).card : ℝ) := by gcongr
          _ ≤ ((backLayer A T ((d₀ + k) + 1)).card : ℝ) := hstep
    have ht1''_grow := hgrow t1'' le_rfl
    -- (3/2)^t1'' ≥ n since (3/2)^9 > 2^5 = 32 (actually 3^9 = 19683, 2^9 = 512, 19683 / 512 > 38 > 32 = 2^5!)
    have h32_9 : (2 : ℝ) ^ (5 : ℕ) ≤ (3 / 2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hlog32 : (5 / 9 : ℝ) * Real.log 2 ≤ Real.log (3 / 2 : ℝ) := by
      have h := Real.log_le_log (by positivity) h32_9
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith only [h]
    have hpow_ge : (n : ℝ) ≤ (3 / 2 : ℝ) ^ t1'' := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      have ht_ge : (9 / 5 : ℝ) * log2Real n ≤ (t1'' : ℝ) := Nat.le_ceil _
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [log_ge_346 hn]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
      have h1 : (9 / 5 : ℝ) * (Real.log (n : ℝ) / Real.log 2) * Real.log (3 / 2 : ℝ) ≤
          (t1'' : ℝ) * Real.log (3 / 2 : ℝ) := by
        unfold log2Real at ht_ge
        exact mul_le_mul_of_nonneg_right ht_ge (le_of_lt hlog32_pos)
      have h2 : Real.log (n : ℝ) ≤
          (9 / 5 : ℝ) * (Real.log (n : ℝ) / Real.log 2) * Real.log (3 / 2 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog32
          (show 0 ≤ (9 / 5 : ℝ) * (Real.log (n : ℝ) / Real.log 2) by positivity)
        have hsimp : (9 / 5 : ℝ) * (Real.log (n : ℝ) / Real.log 2) * ((5 / 9 : ℝ) * Real.log 2) =
            Real.log (n : ℝ) := by field_simp
        linarith only [hmul, hsimp]
      calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
        _ ≤ Real.exp ((t1'' : ℝ) * Real.log (3 / 2 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [h1, h2])
        _ = Real.exp (Real.log (3 / 2 : ℝ) * (t1'' : ℝ)) := by rw [mul_comm]
    have hK0_ge1 : (1 : ℝ) ≤ (K0' : ℝ) := by
      have := log_ge_346 hn
      exact le_trans (by linarith only [this]) (Nat.le_ceil _)
    have hle_n : ((backLayer A T (d₀ + t1'')).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    have hlt_n : ((backBall A T (d₀ + t1'')).card : ℝ) < (n : ℝ) := by
      have h1 := hno t1'' le_rfl
      have h2 : (backBall A T (d₀ + t1'')).card < n := by
        have : n / 20 < n := by
          have : 20 ≤ n := by
            have := two_pow_le_of_N0 hn (k := 5) (by norm_num)
            have : (20 : ℝ) ≤ (n : ℝ) := by linarith only [this, (by norm_num : (20 : ℝ) ≤ (2 : ℝ) ^ 5)]
            exact_mod_cast this
          omega
        omega
      exact_mod_cast h2
    have hL_le_B : (backLayer A T (d₀ + t1'')).card ≤ (backBall A T (d₀ + t1'')).card := by
      cases h : d₀ + t1'' with
      | zero => exact le_rfl
      | succ m => exact Finset.card_le_card Finset.sdiff_subset
    have hL_lt_n : ((backLayer A T (d₀ + t1'')).card : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast hL_le_B) hlt_n
    nlinarith only [ht1''_grow, hpow_ge, hK0_ge1, hL_lt_n, hn_pos]
  let k₁ := Nat.find hex_d1
  have hk₁_spec : k₁ ≤ t1'' ∧ n / 20 ≤ (backBall A T (d₀ + k₁)).card := Nat.find_spec hex_d1
  have hk₁_min : ∀ k < k₁, (backBall A T (d₀ + k)).card < n / 20 := fun k hk => by
    by_contra hge; push Not at hge
    exact Nat.find_min hex_d1 hk ⟨by omega, hge⟩
  set d₁ := d₀ + k₁
  -- Geometric series bound: (backBall A T d₁).card ≤ (3 + t1' * K0') + 3 * (backLayer A T d₁).card
  have hgeom_sum : ∀ k ≤ k₁,
      ((backBall A T (d₀ + k)).card : ℝ) ≤
        ((3 + t1' * K0' : ℕ) : ℝ) + 3 * ((backLayer A T (d₀ + k)).card : ℝ) := by
    -- Also track K0' ≤ s_{d₀ + k}
    suffices ∀ k ≤ k₁,
        K0' ≤ (backLayer A T (d₀ + k)).card ∧
        ((backBall A T (d₀ + k)).card : ℝ) ≤
          ((3 + t1' * K0' : ℕ) : ℝ) + 3 * ((backLayer A T (d₀ + k)).card : ℝ) from
      fun k hk => (this k hk).2
    intro k hk
    induction k with
    | zero =>
      refine ⟨hd₀_spec.2, ?_⟩
      have hpre := hpre_mass d₀ le_rfl
      have hLleB : (backLayer A T d₀).card ≤ (backBall A T d₀).card := by
        cases d₀ with
        | zero => exact le_rfl
        | succ m => exact Finset.card_le_card Finset.sdiff_subset
      have h1 : (backBall A T d₀).card ≤ (3 + t1' * K0') + (backLayer A T d₀).card := by omega
      have h1R : ((backBall A T d₀).card : ℝ) ≤ ((3 + t1' * K0' : ℕ) : ℝ) + ((backLayer A T d₀).card : ℝ) := by
        exact_mod_cast h1
      have hLnn : (0 : ℝ) ≤ ((backLayer A T d₀).card : ℝ) := Nat.cast_nonneg _
      simp only [Nat.add_zero]
      linarith only [h1R, hLnn]
    | succ k ih =>
      rcases ih (by omega) with ⟨hKprev, hBprev⟩
      have hm_lt : (backBall A T (d₀ + k)).card < n / 20 := hk₁_min k (by omega)
      have hstep := h1b (d₀ + k) (by omega) hKprev hm_lt
      rw [show d₀ + (k + 1) = (d₀ + k) + 1 by omega]
      have hKnext : K0' ≤ (backLayer A T ((d₀ + k) + 1)).card := by
        have hKprevR : (K0' : ℝ) ≤ ((backLayer A T (d₀ + k)).card : ℝ) := by exact_mod_cast hKprev
        have : (K0' : ℝ) ≤ ((backLayer A T ((d₀ + k) + 1)).card : ℝ) := by linarith only [hKprevR, hstep]
        exact_mod_cast this
      refine ⟨hKnext, ?_⟩
      have hBnext : ((backBall A T ((d₀ + k) + 1)).card : ℝ) =
          ((backBall A T (d₀ + k)).card : ℝ) + ((backLayer A T ((d₀ + k) + 1)).card : ℝ) := by
        exact_mod_cast hball_succ (d₀ + k)
      linarith only [hBnext, hBprev, hstep]
  have hs_d1 : (13 / 1000 : ℝ) * (n : ℝ) ≤ ((backLayer A T d₁).card : ℝ) := by
    have hgs := hgeom_sum k₁ le_rfl
    have hBd1 : (n : ℝ) / 20 - 1 ≤ ((backBall A T d₁).card : ℝ) := by
      have h1 : n < 20 * (n / 20) + 20 := by omega
      have h2 : n / 20 ≤ (backBall A T d₁).card := hk₁_spec.2
      have h3 : n ≤ 20 * (backBall A T d₁).card + 20 := by omega
      have h3R : (n : ℝ) ≤ 20 * ((backBall A T d₁).card : ℝ) + 20 := by exact_mod_cast h3
      linarith only [h3R]
    have hpreR : ((3 + t1' * K0' : ℕ) : ℝ) ≤ (n : ℝ) / 1000 := by
      push_cast; linarith only [ht1K0]
    have hn_ge_10000 : (10000 : ℝ) ≤ (n : ℝ) :=
      le_trans (by norm_num : (10000 : ℝ) ≤ (2 : ℝ) ^ 14) (two_pow_le_of_N0 hn (k := 14) (by norm_num))
    linarith only [hgs, hBd1, hpreR, hn_ge_10000]
  -- Step C: Phase 2 deterministic analysis from d₁ for 31 steps (d₁ + 31 ≤ D12)
  let x : ℕ → ℝ := fun k => ((backRem A T (d₁ + k)).card : ℝ) / (n : ℝ)
  let y : ℕ → ℝ := fun k => ((backLayer A T (d₁ + k)).card : ℝ) / (n : ℝ)
  have hx_gt : ∀ k ≤ 31, (1 / 20 : ℝ) < x k := fun k hk => by
    dsimp only [x]
    rw [lt_div_iff₀ hn_pos]
    have hgt := hrem_gt (d₁ + k) (by omega)
    have h1 : n < 20 * (backRem A T (d₁ + k)).card := by omega
    have h1R : (n : ℝ) < 20 * ((backRem A T (d₁ + k)).card : ℝ) := by exact_mod_cast h1
    linarith only [h1R]
  have hx_le : ∀ k ≤ 31, x k ≤ 96 / 100 := fun k hk => by
    dsimp only [x]
    rw [div_le_iff₀ hn_pos]
    have hB : n / 20 ≤ (backBall A T (d₁ + k)).card :=
      hk₁_spec.2.trans (Finset.card_le_card (backBall_mono A T (by omega)))
    have hsum := hsum_card (d₁ + k)
    have h1 : 20 * (backRem A T (d₁ + k)).card ≤ 19 * n + 20 := by omega
    have h1R : 20 * ((backRem A T (d₁ + k)).card : ℝ) ≤ 19 * (n : ℝ) + 20 := by exact_mod_cast h1
    have hn_ge : (2000 : ℝ) ≤ (n : ℝ) :=
      le_trans (by norm_num : (2000 : ℝ) ≤ (2 : ℝ) ^ 11) (two_pow_le_of_N0 hn (k := 11) (by norm_num))
    linarith only [h1R, hn_ge]
  have hy0 : (13 / 1000 : ℝ) ≤ y 0 := by
    dsimp only [y]
    rw [le_div_iff₀ hn_pos]
    simpa using hs_d1
  have hy_eq : ∀ k, y (k + 1) = x k - x (k + 1) := fun k => by
    dsimp only [x, y]
    rw [show d₁ + (k + 1) = (d₁ + k) + 1 by omega]
    have h1 := hsum_card (d₁ + k)
    have h2 := hsum_card ((d₁ + k) + 1)
    have h3 := hball_succ (d₁ + k)
    have hnat : (backLayer A T ((d₁ + k) + 1)).card + (backRem A T ((d₁ + k) + 1)).card =
        (backRem A T (d₁ + k)).card := by omega
    have hR : ((backLayer A T ((d₁ + k) + 1)).card : ℝ) +
        ((backRem A T ((d₁ + k) + 1)).card : ℝ) = ((backRem A T (d₁ + k)).card : ℝ) := by
      exact_mod_cast hnat
    rw [← sub_div]; congr 1; linarith only [hR]
  have hstep_x : ∀ k < 31, x (k + 1) ≤ x k * (x k / (x k + y k)) ^ 2 + 1 / 1000 := fun k hk => by
    have hgt := hrem_gt (d₁ + k) (by omega)
    have hst := h2 (d₁ + k) (by omega) hgt
    dsimp only [x, y]
    rw [show d₁ + (k + 1) = (d₁ + k) + 1 by omega]
    have hratio : ((backRem A T (d₁ + k)).card : ℝ) /
        (((backRem A T (d₁ + k)).card : ℝ) + ((backLayer A T (d₁ + k)).card : ℝ)) =
        ((backRem A T (d₁ + k)).card : ℝ) / (n : ℝ) /
          (((backRem A T (d₁ + k)).card : ℝ) / (n : ℝ) + ((backLayer A T (d₁ + k)).card : ℝ) / (n : ℝ)) := by
      field_simp
    rw [← hratio]
    rw [div_le_iff₀ hn_pos]
    calc ((backRem A T ((d₁ + k) + 1)).card : ℝ)
        ≤ ((backRem A T (d₁ + k)).card : ℝ) *
            (((backRem A T (d₁ + k)).card : ℝ) /
              (((backRem A T (d₁ + k)).card : ℝ) + ((backLayer A T (d₁ + k)).card : ℝ))) ^ 2 +
            (n : ℝ) / 1000 := hst
      _ = _ := by field_simp
  -- Subphase 2a: while y k < (2/5) * x k and y k ≥ 13/1000, y (k + 1) ≥ (114/100) * y k
  have hsub2a : ∀ k < 31, (13 / 1000 : ℝ) ≤ y k → y k < (2 / 5 : ℝ) * x k →
      (114 / 100 : ℝ) * y k ≤ y (k + 1) := by
    intro k hk hy_lb hy_lt
    have hxk_pos : 0 < x k := lt_trans (by norm_num) (hx_gt k (by omega))
    have hyk_pos : 0 < y k := lt_of_lt_of_le (by norm_num) hy_lb
    have hxy_pos : 0 < x k + y k := by linarith only [hxk_pos, hyk_pos]
    have hstep := hstep_x k hk
    rw [hy_eq k]
    -- x k - x k * (x k / (x k + y k))^2 = y k * (x k * (2 x k + y k) / (x k + y k)^2)
    have hident : x k - x k * (x k / (x k + y k)) ^ 2 =
        y k * (x k * (2 * x k + y k) / (x k + y k) ^ 2) := by
      field_simp; ring
    have hfrac : (122 / 100 : ℝ) ≤ x k * (2 * x k + y k) / (x k + y k) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hxy_pos)]
      -- 1.22 (x + y)^2 ≤ x (2 x + y) ⟺ 0.78 x^2 - 1.44 x y - 1.22 y^2 ≥ 0
      -- Since y < 0.4 x: 1.44 x y + 1.22 y^2 < (0.576 + 0.1952) x^2 = 0.7712 x^2 < 0.78 x^2!
      nlinarith only [hxk_pos, hyk_pos, hy_lt]
    have hmul : (122 / 100 : ℝ) * y k ≤ y k * (x k * (2 * x k + y k) / (x k + y k) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hfrac (le_of_lt hyk_pos)
      linarith only [this]
    linarith only [hstep, hident, hmul, hy_lb]
  -- Subphase 2b: once y k ≥ (2/5) * x k, x (k + 1) ≤ (54/100) * x k and y (k + 1) ≥ (2/5) * x (k + 1)
  have hsub2b : ∀ k < 31, (2 / 5 : ℝ) * x k ≤ y k →
      x (k + 1) ≤ (54 / 100 : ℝ) * x k ∧ (2 / 5 : ℝ) * x (k + 1) ≤ y (k + 1) := by
    intro k hk hy_ge
    have hxk_gt : (1 / 20 : ℝ) < x k := hx_gt k (by omega)
    have hxk_pos : 0 < x k := lt_trans (by norm_num) hxk_gt
    have hyk_pos : 0 < y k := by linarith only [hxk_pos, hy_ge]
    have hxy_pos : 0 < x k + y k := by linarith only [hxk_pos, hyk_pos]
    have hratio : x k / (x k + y k) ≤ 5 / 7 := by
      rw [div_le_iff₀ hxy_pos]; linarith only [hy_ge]
    have hsq : (x k / (x k + y k)) ^ 2 ≤ 25 / 49 := by
      have hnn : 0 ≤ x k / (x k + y k) := div_nonneg (le_of_lt hxk_pos) (le_of_lt hxy_pos)
      nlinarith only [hratio, hnn]
    have hstep := hstep_x k hk
    have hx_next : x (k + 1) ≤ (54 / 100 : ℝ) * x k := by
      have h1 : x k * (x k / (x k + y k)) ^ 2 ≤ x k * (25 / 49 : ℝ) :=
        mul_le_mul_of_nonneg_left hsq (le_of_lt hxk_pos)
      linarith only [hstep, h1, hxk_gt]
    refine ⟨hx_next, ?_⟩
    rw [hy_eq k]
    linarith only [hx_next, hxk_pos]
  -- There must exist k₂ ≤ 26 with (2/5) * x k₂ ≤ y k₂
  have hex_k2 : ∃ k ≤ 26, (2 / 5 : ℝ) * x k ≤ y k := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ k ≤ 26, (13 / 1000 : ℝ) * (114 / 100 : ℝ) ^ k ≤ y k := by
      intro k hk
      induction k with
      | zero => simpa using hy0
      | succ k ih =>
        have hprev := ih (by omega)
        have h1 : (1 : ℝ) ≤ (114 / 100 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hy_lb : (13 / 1000 : ℝ) ≤ y k := by nlinarith only [hprev, h1]
        have hstep := hsub2a k (by omega) hy_lb (hno k (by omega))
        calc (13 / 1000 : ℝ) * (114 / 100 : ℝ) ^ (k + 1)
            = (114 / 100 : ℝ) * ((13 / 1000 : ℝ) * (114 / 100 : ℝ) ^ k) := by rw [pow_succ]; ring
          _ ≤ (114 / 100 : ℝ) * y k := by gcongr
          _ ≤ y (k + 1) := hstep
    have h26 := hgrow 26 le_rfl
    have hnum : (39 / 100 : ℝ) ≤ (13 / 1000 : ℝ) * (114 / 100 : ℝ) ^ (26 : ℕ) := by norm_num
    have hx26 := hx_le 26 (by norm_num)
    have hlt26 := hno 26 le_rfl
    linarith only [h26, hnum, hx26, hlt26]
  rcases hex_k2 with ⟨k₂, hk₂_le, hk₂_ge⟩
  -- From k₂, 5 steps of Subphase 2b give x (k₂ + 5) ≤ (54/100)^5 * x k₂ < 1/20, contradicting hx_gt!
  have hshrink : ∀ j ≤ 5, x (k₂ + j) ≤ (54 / 100 : ℝ) ^ j * x k₂ ∧ (2 / 5 : ℝ) * x (k₂ + j) ≤ y (k₂ + j) := by
    intro j hj
    induction j with
    | zero => simpa using hk₂_ge
    | succ j ih =>
      rcases ih (by omega) with ⟨hxj, hyj⟩
      have hst := hsub2b (k₂ + j) (by omega) hyj
      rw [show k₂ + (j + 1) = (k₂ + j) + 1 by omega]
      refine ⟨?_, hst.2⟩
      calc x ((k₂ + j) + 1)
          ≤ (54 / 100 : ℝ) * x (k₂ + j) := hst.1
        _ ≤ (54 / 100 : ℝ) * ((54 / 100 : ℝ) ^ j * x k₂) := by gcongr
        _ = (54 / 100 : ℝ) ^ (j + 1) * x k₂ := by rw [pow_succ]; ring
  have h5 := (hshrink 5 le_rfl).1
  have hxk2 := hx_le k₂ (by omega)
  have hx5_gt := hx_gt (k₂ + 5) (by omega)
  have hnum5 : (54 / 100 : ℝ) ^ (5 : ℕ) * (96 / 100 : ℝ) ≤ 1 / 20 := by norm_num
  have hpow5_nn : (0 : ℝ) ≤ (54 / 100 : ℝ) ^ (5 : ℕ) := by positivity
  nlinarith only [h5, hxk2, hx5_gt, hnum5, hpow5_nn]

/-- Proposition 7.2(1): `P(S ∩ C_{≤ 3} ∩ E_reach^c) ≤ 1 / n⁴` for all `n ≥ N₀ = 2^500`. -/
theorem prop7_2_reach_small_closed (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    (dfaProb n).prob (fun A =>
      IsSynchronizing A ∧ hasSmallClosedSet 3 A ∧ ¬ smallClosedReachEvent n A) ≤
      1 / ((n : ℝ) ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith only [this]
  set K0' := Nat.ceil (100 * Real.log (n : ℝ))
  set t1' := Nat.ceil ((15 / 2 : ℝ) * log2Real n)
  set t1'' := Nat.ceil ((9 / 5 : ℝ) * log2Real n)
  set D12 := t1' + t1'' + 31
  set D3 := Nat.ceil ((73 / 10 : ℝ) * log2Real n) + 20
  -- Total step budget D12 + D3 ≤ 18 log₂ n
  have hD_le : ((D12 + D3 : ℕ) : ℝ) ≤ 18 * log2Real n := by
    have hlog2_ge : 500 ≤ log2Real n := log2Real_ge_500 hn
    have h1 : (t1' : ℝ) < (15 / 2 : ℝ) * log2Real n + 1 := Nat.ceil_lt_add_one (by linarith only [hlog2_ge])
    have h2 : (t1'' : ℝ) < (9 / 5 : ℝ) * log2Real n + 1 := Nat.ceil_lt_add_one (by linarith only [hlog2_ge])
    have h3 : (Nat.ceil ((73 / 10 : ℝ) * log2Real n) : ℝ) < (73 / 10 : ℝ) * log2Real n + 1 :=
      Nat.ceil_lt_add_one (by linarith only [hlog2_ge])
    dsimp only [D12, D3]
    push_cast
    linarith only [h1, h2, h3, hlog2_ge]
  -- Define small nonempty sets family F_small = {T | 1 ≤ |T| ≤ 3}
  let F_small : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard 1 ∪
    (Finset.univ : Finset (Fin n)).powersetCard 2 ∪
    (Finset.univ : Finset (Fin n)).powersetCard 3
  -- Bad event for a fixed T ∈ F_small
  let badT : Finset (Fin n) → BinaryDFA n → Prop := fun T A =>
    IsClosedSet A T ∧ (
      ((∀ j ≤ t1', 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
        (backBall A T t1').card < n / 20) ∨
      (∃ d ∈ Finset.range (t1' + t1''),
        K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
        ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)) ∨
      (∃ d ∈ Finset.range D12,
        n / 20 < (backRem A T d).card ∧
        ((backRem A T d).card : ℝ) *
          (((backRem A T d).card : ℝ) /
            (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
          (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)))
  -- Deterministic inclusion: S ∩ C_{≤ 3} ∩ E_reach^c ⊆ (¬ largeExpandEvent) ∪ (∃ T ∈ F_small, badT T A)
  have hsub : ∀ A : BinaryDFA n,
      (IsSynchronizing A ∧ hasSmallClosedSet 3 A ∧ ¬ smallClosedReachEvent n A) →
      (¬ largeExpandEvent n A ∨ ∃ T ∈ F_small, badT T A) := by
    rintro A ⟨hA, ⟨k, hk1, hk3, T, hTcard, hTcl⟩, hnotReach⟩
    by_cases hexp : largeExpandEvent n A
    · right
      have hTmem : T ∈ F_small := by
        dsimp only [F_small]
        have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩))
        · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩)
      refine ⟨T, hTmem, hTcl, ?_⟩
      by_contra hgood
      push Not at hgood
      rcases hgood with ⟨h1a, h1b, h2⟩
      have hu := phase12_reach_of_good hn hA (by omega) (by omega) hTcl
        (fun ⟨hL, hB⟩ => absurd hB (not_lt.mpr (h1a hL)))
        (fun d hd hK hB => h1b d (Finset.mem_range.mpr hd) hK hB)
        (fun d hd hu => h2 d (Finset.mem_range.mpr hd) hu)
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hempty := phase3_reach_of_largeExpand hn hA hexp hTne hTcl hu
      apply hnotReach
      refine ⟨T, hTne, by omega, hTcl, fun x => ?_⟩
      have hxB : x ∈ backBall A T (D12 + D3) := by
        by_contra hnot
        have hxR : x ∈ backRem A T (D12 + D3) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hempty] at hxR
        exact Finset.notMem_empty x hxR
      obtain ⟨w, hwlen, hwT⟩ := (mem_backBall_iff A T (D12 + D3) x).mp hxB
      exact ⟨w, le_trans (by exact_mod_cast hwlen) hD_le, hwT⟩
    · exact Or.inl hexp
  -- Probability bound for each T ∈ F_small: P(badT T) ≤ P(IsClosedSet A T) / (4 n^3)
  have hbadT : ∀ T ∈ F_small,
      (dfaProb n).prob (badT T) ≤
        (dfaProb n).prob (fun A => IsClosedSet A T) / (4 * (n : ℝ) ^ 3) := by
    intro T hT
    have hT1 : 1 ≤ T.card := by
      dsimp only [F_small] at hT
      rcases Finset.mem_union.mp hT with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rw [(Finset.mem_powersetCard.mp h1).2]
        · rw [(Finset.mem_powersetCard.mp h2).2]; norm_num
      · rw [(Finset.mem_powersetCard.mp h3).2]; norm_num
    have hp1a := prob_phase1a_bad_for_T hn T hT1
    have hp1b : (dfaProb n).prob (fun A =>
        ∃ d ∈ Finset.range (t1' + t1''),
          IsClosedSet A T ∧ K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
          ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)) ≤
        (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) := by
      calc _ ≤ ∑ d ∈ Finset.range (t1' + t1''),
              (dfaProb n).prob (fun A =>
                IsClosedSet A T ∧ K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
                ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)) :=
            FinProb.prob_exists_finset_le _ _ _
        _ ≤ ∑ _d ∈ Finset.range (t1' + t1''),
              (dfaProb n).prob (fun A => IsClosedSet A T) * (n : ℝ) ^ (-(33 : ℝ) / 10) :=
            Finset.sum_le_sum fun d _ => prob_phase1b_step_bad_for_T hn T d
        _ = ((t1' + t1'' : ℕ) : ℝ) * ((dfaProb n).prob (fun A => IsClosedSet A T) *
              (n : ℝ) ^ (-(33 : ℝ) / 10)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) := by
            -- Need 16 * (t1' + t1'') * n^(-0.3) ≤ 1
            have hnum : ((t1' + t1'' : ℕ) : ℝ) * (n : ℝ) ^ (-(33 : ℝ) / 10) ≤ 1 / (16 * (n : ℝ) ^ 3) := by
              have hlog2_ge := log2Real_ge_500 hn
              have h1 : (t1' : ℝ) < (15 / 2 : ℝ) * log2Real n + 1 := Nat.ceil_lt_add_one (by linarith only [hlog2_ge])
              have h2 : (t1'' : ℝ) < (9 / 5 : ℝ) * log2Real n + 1 := Nat.ceil_lt_add_one (by linarith only [hlog2_ge])
              have hlog2_le : log2Real n ≤ 2 * Real.log (n : ℝ) := by
                unfold log2Real
                have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
                have hlogn_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [log_ge_346 hn]
                rw [div_le_iff₀ (Real.log_pos (by norm_num))]
                nlinarith only [hlog2, hlogn_nn]
              have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) / ((1 : ℝ) / 10) :=
                log_le_rpow_div_pos hn_pos (by norm_num)
              have hn110 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
                Real.one_le_rpow (by linarith only [two_pow_le_of_N0 hn (k := 1) (by norm_num)]) (by norm_num)
              have hsum_le : ((t1' + t1'' : ℕ) : ℝ) ≤ 200 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
                push_cast; linarith only [h1, h2, hlog2_le, hlog_le, hn110]
              have h3200 : (3200 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
                have h500 := two_pow_le_of_N0 hn (k := 500) le_rfl
                have h1' : (2 : ℝ) ^ 100 ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
                  calc (2 : ℝ) ^ 100 = ((2 : ℝ) ^ 500) ^ ((1 : ℝ) / 5) := by
                        rw [← Real.rpow_natCast (2 : ℝ) 500, ← Real.rpow_mul (by norm_num),
                          ← Real.rpow_natCast (2 : ℝ) 100]; norm_num
                    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) h500 (by norm_num)
                have h2' : (3200 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
                have h3' : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 100 := pow_le_pow_right₀ (by norm_num) (by norm_num)
                linarith only [h1', h2', h3']
              calc ((t1' + t1'' : ℕ) : ℝ) * (n : ℝ) ^ (-(33 : ℝ) / 10)
                  ≤ (200 * (n : ℝ) ^ ((1 : ℝ) / 10)) * (n : ℝ) ^ (-(33 : ℝ) / 10) := by gcongr
                _ = 200 * (n : ℝ) ^ (-(16 : ℝ) / 5) := by
                    rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
                _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 5) / 16) * (n : ℝ) ^ (-(16 : ℝ) / 5) := by
                    gcongr; linarith only [h3200]
                _ = 1 / (16 * (n : ℝ) ^ 3) := by
                    rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos]
                    rw [show (1 : ℝ) / 5 + -(16 : ℝ) / 5 = -(3 : ℝ) by norm_num,
                        Real.rpow_neg (le_of_lt hn_pos),
                        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                    field_simp
            have hPnn := FinProb.prob_nonneg (dfaProb n) (fun A => IsClosedSet A T)
            calc ((t1' + t1'' : ℕ) : ℝ) * ((dfaProb n).prob (fun A => IsClosedSet A T) *
                  (n : ℝ) ^ (-(33 : ℝ) / 10))
                = (dfaProb n).prob (fun A => IsClosedSet A T) *
                  (((t1' + t1'' : ℕ) : ℝ) * (n : ℝ) ^ (-(33 : ℝ) / 10)) := by ring
              _ ≤ (dfaProb n).prob (fun A => IsClosedSet A T) * (1 / (16 * (n : ℝ) ^ 3)) :=
                  mul_le_mul_of_nonneg_left hnum hPnn
              _ = _ := by ring
    have hp2 : (dfaProb n).prob (fun A =>
        ∃ d ∈ Finset.range D12,
          IsClosedSet A T ∧ n / 20 < (backRem A T d).card ∧
          ((backRem A T d).card : ℝ) *
            (((backRem A T d).card : ℝ) /
              (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
            (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)) ≤
        (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) := by
      calc _ ≤ ∑ d ∈ Finset.range D12,
              (dfaProb n).prob (fun A =>
                IsClosedSet A T ∧ n / 20 < (backRem A T d).card ∧
                ((backRem A T d).card : ℝ) *
                  (((backRem A T d).card : ℝ) /
                    (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
                  (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)) :=
            FinProb.prob_exists_finset_le _ _ _
        _ ≤ ∑ _d ∈ Finset.range D12,
              (dfaProb n).prob (fun A => IsClosedSet A T) * (n : ℝ) ^ (-(5 : ℤ)) :=
            Finset.sum_le_sum fun d _ => prob_phase2_step_bad_for_T hn T d
        _ = (D12 : ℝ) * ((dfaProb n).prob (fun A => IsClosedSet A T) * (n : ℝ) ^ (-(5 : ℤ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) := by
            have hD12_le : (D12 : ℝ) ≤ (n : ℝ) / 16 := by
              have h1 : (D12 : ℝ) ≤ 18 * log2Real n := by
                have : (D12 : ℝ) ≤ ((D12 + D3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right D12 D3
                linarith only [this, hD_le]
              have hlog2_le : log2Real n ≤ 2 * Real.log (n : ℝ) := by
                unfold log2Real
                have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
                have hlogn_nn : 0 ≤ Real.log (n : ℝ) := by linarith only [log_ge_346 hn]
                rw [div_le_iff₀ (Real.log_pos (by norm_num))]
                nlinarith only [hlog2, hlogn_nn]
              have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
                log_le_rpow_div_pos hn_pos (by norm_num)
              have hn12 : (2 : ℝ) ^ 250 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
                have h500 := two_pow_le_of_N0 hn (k := 500) le_rfl
                calc (2 : ℝ) ^ 250 = ((2 : ℝ) ^ 500) ^ ((1 : ℝ) / 2) := by
                      rw [← Real.rpow_natCast (2 : ℝ) 500, ← Real.rpow_mul (by norm_num),
                        ← Real.rpow_natCast (2 : ℝ) 250]; norm_num
                  _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h500 (by norm_num)
              have hmul : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
                rw [← Real.rpow_add hn_pos]; norm_num
              have hbig : (1152 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
                have h1' : (1152 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
                have h2' : (2 : ℝ) ^ 11 ≤ (2 : ℝ) ^ 250 := pow_le_pow_right₀ (by norm_num) (by norm_num)
                linarith only [h1', h2', hn12]
              have hsqrt_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
              have hprod : 1152 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
                conv_rhs => rw [← hmul]
                nlinarith only [hbig, hsqrt_pos]
              linarith only [h1, hlog2_le, hlog_le, hprod]
            have hnum : (D12 : ℝ) * (n : ℝ) ^ (-(5 : ℤ)) ≤ 1 / (16 * (n : ℝ) ^ 3) := by
              calc (D12 : ℝ) * (n : ℝ) ^ (-(5 : ℤ))
                  ≤ ((n : ℝ) / 16) * (n : ℝ) ^ (-(5 : ℤ)) := by gcongr
                _ = 1 / (16 * (n : ℝ) ^ 4) := by
                    rw [zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, zpow_natCast]
                    field_simp
                _ ≤ 1 / (16 * (n : ℝ) ^ 3) := by
                    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
                      have := two_pow_le_of_N0 hn (k := 1) (by norm_num); linarith only [this]
                    have h34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
                      rw [pow_succ]; nlinarith only [hn1, pow_pos hn_pos 3]
                    gcongr
            have hPnn := FinProb.prob_nonneg (dfaProb n) (fun A => IsClosedSet A T)
            calc (D12 : ℝ) * ((dfaProb n).prob (fun A => IsClosedSet A T) * (n : ℝ) ^ (-(5 : ℤ)))
                = (dfaProb n).prob (fun A => IsClosedSet A T) * ((D12 : ℝ) * (n : ℝ) ^ (-(5 : ℤ))) := by ring
              _ ≤ (dfaProb n).prob (fun A => IsClosedSet A T) * (1 / (16 * (n : ℝ) ^ 3)) :=
                  mul_le_mul_of_nonneg_left hnum hPnn
              _ = _ := by ring
    -- Union bound over the 3 parts of badT T
    have hsplit_bad : ∀ A, badT T A →
        (IsClosedSet A T ∧ (∀ j ≤ t1', 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
          (backBall A T t1').card < n / 20) ∨
        ((∃ d ∈ Finset.range (t1' + t1''),
            IsClosedSet A T ∧ K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
            ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)) ∨
          (∃ d ∈ Finset.range D12,
            IsClosedSet A T ∧ n / 20 < (backRem A T d).card ∧
            ((backRem A T d).card : ℝ) *
              (((backRem A T d).card : ℝ) /
                (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
              (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ))) := by
      rintro A ⟨hcl, h1 | h2 | h3⟩
      · exact Or.inl ⟨hcl, h1⟩
      · rcases h2 with ⟨d, hd, hK, hB, hlt⟩
        exact Or.inr (Or.inl ⟨d, hd, hcl, hK, hB, hlt⟩)
      · rcases h3 with ⟨d, hd, hu, hlt⟩
        exact Or.inr (Or.inr ⟨d, hd, hcl, hu, hlt⟩)
    have hsum3 : (dfaProb n).prob (badT T) ≤
        (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) +
        (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) +
        (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) := by
      have h1 := FinProb.prob_mono (dfaProb n) hsplit_bad
      have h2 := FinProb.prob_or_le (dfaProb n)
        (fun A => IsClosedSet A T ∧ (∀ j ≤ t1', 1 ≤ (backLayer A T j).card ∧ (backLayer A T j).card < K0') ∧
          (backBall A T t1').card < n / 20)
        (fun A => (∃ d ∈ Finset.range (t1' + t1''),
            IsClosedSet A T ∧ K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
            ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ)) ∨
          (∃ d ∈ Finset.range D12,
            IsClosedSet A T ∧ n / 20 < (backRem A T d).card ∧
            ((backRem A T d).card : ℝ) *
              (((backRem A T d).card : ℝ) /
                (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
              (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ)))
      have h3 := FinProb.prob_or_le (dfaProb n)
        (fun A => ∃ d ∈ Finset.range (t1' + t1''),
            IsClosedSet A T ∧ K0' ≤ (backLayer A T d).card ∧ (backBall A T d).card < n / 20 ∧
            ((backLayer A T (d + 1)).card : ℝ) < (3 / 2 : ℝ) * ((backLayer A T d).card : ℝ))
        (fun A => ∃ d ∈ Finset.range D12,
            IsClosedSet A T ∧ n / 20 < (backRem A T d).card ∧
            ((backRem A T d).card : ℝ) *
              (((backRem A T d).card : ℝ) /
                (((backRem A T d).card : ℝ) + ((backLayer A T d).card : ℝ))) ^ 2 +
              (n : ℝ) / 1000 < ((backRem A T (d + 1)).card : ℝ))
      linarith only [h1, h2, h3, hp1a, hp1b, hp2]
    have hPnn := FinProb.prob_nonneg (dfaProb n) (fun A => IsClosedSet A T)
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
    have hquarter : (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) +
        (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) +
        (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) ≤
        (dfaProb n).prob (fun A => IsClosedSet A T) / (4 * (n : ℝ) ^ 3) := by
      rw [show (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) +
          (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) +
          (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) =
          3 * (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) by ring]
      rw [show (dfaProb n).prob (fun A => IsClosedSet A T) / (4 * (n : ℝ) ^ 3) =
          4 * (dfaProb n).prob (fun A => IsClosedSet A T) / (16 * (n : ℝ) ^ 3) by ring]
      gcongr; linarith only [hPnn]
    linarith only [hsum3, hquarter]
  -- Sum of P(IsClosedSet A T) over T ∈ F_small is ≤ 2 / n
  have hsum_closed : ∑ T ∈ F_small, (dfaProb n).prob (fun A => IsClosedSet A T) ≤ 2 / (n : ℝ) := by
    have hdisj12 : Disjoint ((Finset.univ : Finset (Fin n)).powersetCard 1)
        ((Finset.univ : Finset (Fin n)).powersetCard 2) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2; omega
    have hdisj123 : Disjoint (((Finset.univ : Finset (Fin n)).powersetCard 1) ∪
        ((Finset.univ : Finset (Fin n)).powersetCard 2))
        ((Finset.univ : Finset (Fin n)).powersetCard 3) := by
      rw [Finset.disjoint_left]; intro T h12 h3
      have c3 := (Finset.mem_powersetCard.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_powersetCard.mp h1).2; omega
      · have c2 := (Finset.mem_powersetCard.mp h2).2; omega
    dsimp only [F_small]
    rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    have hsumk : ∀ k : ℕ, ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (dfaProb n).prob (fun A => IsClosedSet A T) =
        (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (2 * k) := by
      intro k
      calc _ = ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ((k : ℝ) / (n : ℝ)) ^ (2 * k) :=
            Finset.sum_congr rfl fun T hT => by rw [dfaProb_isClosedSet, (Finset.mem_powersetCard.mp hT).2]
        _ = (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (2 * k) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    rw [hsumk 1, hsumk 2, hsumk 3]
    have hn15 : (15 : ℝ) ≤ (n : ℝ) :=
      le_trans (by norm_num : (15 : ℝ) ≤ (2 : ℝ) ^ 4) (two_pow_le_of_N0 hn (k := 4) (by norm_num))
    have hc1 : (n.choose 1 : ℝ) ≤ (n : ℝ) := by simp
    have hc2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      simpa using choose_le_pow_div_factorial n 2
    have hc3 : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
      have h := choose_le_pow_div_factorial n 3
      have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
      rwa [hfac] at h
    have hn_ge_1000 : (1000 : ℝ) ≤ (n : ℝ) :=
      le_trans (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ 10) (two_pow_le_of_N0 hn (k := 10) (by norm_num))
    have h1 : (n.choose 1 : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) :=
      le_of_eq (by rw [Nat.choose_one_right, div_pow, one_pow]; field_simp)
    have h2 : (n.choose 2 : ℝ) * ((2 : ℝ) / (n : ℝ)) ^ 4 ≤ 8 / (n : ℝ) ^ 2 := by
      calc _ ≤ ((n : ℝ) ^ 2 / 2) * ((2 : ℝ) / (n : ℝ)) ^ 4 := by gcongr
        _ = 8 / (n : ℝ) ^ 2 := by field_simp; ring
    have h3 : (n.choose 3 : ℝ) * ((3 : ℝ) / (n : ℝ)) ^ 6 ≤ 122 / (n : ℝ) ^ 3 := by
      calc _ ≤ ((n : ℝ) ^ 3 / 6) * ((3 : ℝ) / (n : ℝ)) ^ 6 := by gcongr
        _ = (729 / 6 : ℝ) / (n : ℝ) ^ 3 := by field_simp; ring
        _ ≤ 122 / (n : ℝ) ^ 3 := by gcongr; norm_num
    have htail : 8 / (n : ℝ) ^ 2 + 122 / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) := by
      have hn3_pos : 0 < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      rw [← sub_nonneg]
      have hident : 1 / (n : ℝ) - (8 / (n : ℝ) ^ 2 + 122 / (n : ℝ) ^ 3) =
          ((n : ℝ) ^ 2 - 8 * (n : ℝ) - 122) / (n : ℝ) ^ 3 := by field_simp; ring
      rw [hident]
      exact div_nonneg (by nlinarith only [hn_ge_1000]) (le_of_lt hn3_pos)
    push_cast
    have h2n : (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
    linarith only [h1, h2, h3, htail, h2n]
  -- Final assembly
  have hexp_fail := prob_not_largeExpandEvent n hn
  have hexp_half : (n : ℝ) ^ (-(10 : ℤ)) ≤ 1 / (2 * (n : ℝ) ^ 4) := by
    rw [zpow_neg, show (10 : ℤ) = ((10 : ℕ) : ℤ) by rfl, zpow_natCast, ← one_div]
    have h2n : 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 10 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by simpa using two_pow_le_of_N0 hn (k := 1) (by norm_num)
      have hn6 : (2 : ℝ) ≤ (n : ℝ) ^ 6 := by
        calc (2 : ℝ) ≤ (n : ℝ) := hn2
          _ = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith only [hn2]) (by norm_num)
      have h46 : (n : ℝ) ^ 10 = (n : ℝ) ^ 6 * (n : ℝ) ^ 4 := by ring
      rw [h46]; nlinarith only [hn6, pow_pos hn_pos 4]
    exact one_div_le_one_div_of_le (by positivity) h2n
  calc (dfaProb n).prob (fun A => IsSynchronizing A ∧ hasSmallClosedSet 3 A ∧ ¬ smallClosedReachEvent n A)
      ≤ (dfaProb n).prob (fun A => ¬ largeExpandEvent n A ∨ ∃ T ∈ F_small, badT T A) :=
        FinProb.prob_mono _ hsub
    _ ≤ (dfaProb n).prob (fun A => ¬ largeExpandEvent n A) +
          (dfaProb n).prob (fun A => ∃ T ∈ F_small, badT T A) :=
        FinProb.prob_or_le _ _ _
    _ ≤ (n : ℝ) ^ (-(10 : ℤ)) + ∑ T ∈ F_small, (dfaProb n).prob (badT T) := by
        gcongr
        exact FinProb.prob_exists_finset_le _ _ _
    _ ≤ 1 / (2 * (n : ℝ) ^ 4) +
          ∑ T ∈ F_small, (dfaProb n).prob (fun A => IsClosedSet A T) / (4 * (n : ℝ) ^ 3) := by
        gcongr with T hT
        exact hbadT T hT
    _ = 1 / (2 * (n : ℝ) ^ 4) +
          (∑ T ∈ F_small, (dfaProb n).prob (fun A => IsClosedSet A T)) / (4 * (n : ℝ) ^ 3) := by
        rw [Finset.sum_div]
    _ ≤ 1 / (2 * (n : ℝ) ^ 4) + (2 / (n : ℝ)) / (4 * (n : ℝ) ^ 3) := by gcongr
    _ = 1 / ((n : ℝ) ^ 4) := by field_simp; ring

end SzykulaAvgReset
