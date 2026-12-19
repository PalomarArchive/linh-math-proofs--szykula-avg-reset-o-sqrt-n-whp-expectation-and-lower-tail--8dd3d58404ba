module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Phase1Contraction: Inhomogeneous Random-Mapping Contraction & Phase 1 Concentration

Formalizes Section 3:
- **Lemma 3.1:** Self-contained mean bound `E[|f^k(V)|] ≤ 3 √N + 2N / (k + 2)` and
  one-coordinate perturbation bound `||f^k(V)| - |(f')^k(V)|| ≤ R_x(f)` for `f ~ G(V, p)`.
- **Theorem 3.2:** Integer-constant inductive MLSI exponential tail `ψ_k(λ) ≤ 6 λ² A_k`
  and balanced `m = ⌊n^{9/28}⌋` Phase 1 word `w₁ = a^m (b a^m)^{L₁'}` concentration.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Inhomogeneous Random Mappings `G(V, p)` -/

/-- Inhomogeneous random mapping distribution `G(V, p)` on `V → V` with i.i.d. coordinates `p`. -/
noncomputable def inhomMapProb {V : Type*} [Fintype V] [DecidableEq V] (p : FinProb V) : FinProb (V → V) :=
  FinProb.pi (fun _ : V => p)

/-- Iterated image `f^[k](V)` of a map `f : V → V`. -/
def iterImage {V : Type*} [Fintype V] [DecidableEq V] (f : V → V) (k : ℕ) : Finset V :=
  Finset.univ.image (f^[k])

/-- Cyclic vertices `C(f) = {v ∈ V : ∃ m ≥ 1, f^[m](v) = v}` of a map `f : V → V`. -/
noncomputable def cyclicVertices {V : Type*} [Fintype V] (f : V → V) : Finset V :=
  open Classical in
  Finset.univ.filter (fun v => ∃ m : ℕ, 1 ≤ m ∧ (f^[m]) v = v)

/-! ### Lemma 3.1(1): Cyclic and Non-Cyclic Vertex Bounds -/

private lemma expect_card_cyclicVertices_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : FinProb V) :
    (inhomMapProb p).expect (fun f => ((cyclicVertices f).card : ℝ)) =
      ∑ S ∈ Finset.univ.powerset.filter Finset.Nonempty,
        (S.card.factorial : ℝ) * ∏ v ∈ S, p.weight v := by
  classical
  -- Each cyclic vertex x of f has a unique minimal positive period m ∈ [1, |V|]
  -- and a unique injective cycle embedding v : Fin m ↪ V with v 0 = x.
  let isCycle (f : V → V) {m : ℕ} (hm : 1 ≤ m) (v : Fin m ↪ V) : Prop :=
    ∀ i : Fin m, f (v i) = v ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
  have hcard_eq : ∀ f : V → V,
      ((cyclicVertices f).card : ℝ) =
        ∑ m ∈ Finset.Icc 1 (Fintype.card V),
          ∑ v : Fin m ↪ V, if (∃ hm : 1 ≤ m, isCycle f hm v) then (1 : ℝ) else 0 := by
    intro f
    have hinner : ∀ x : V,
        (if x ∈ cyclicVertices f then (1 : ℝ) else 0) =
          ∑ m ∈ Finset.Icc 1 (Fintype.card V),
            ∑ v : Fin m ↪ V,
              if (∃ hm : 1 ≤ m, isCycle f hm v ∧ v ⟨0, hm⟩ = x) then (1 : ℝ) else 0 := by
      intro x
      by_cases hx : x ∈ cyclicVertices f
      · rw [if_pos hx]
        simp only [cyclicVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        let m0 := Nat.find hx
        have hm0_spec : 1 ≤ m0 ∧ (f^[m0]) x = x := Nat.find_spec hx
        have hm0_min : ∀ j < m0, ¬ (1 ≤ j ∧ (f^[j]) x = x) := fun j hj => Nat.find_min hx hj
        have hm0_pos : 0 < m0 := hm0_spec.1
        have hinj : Function.Injective (fun i : Fin m0 => (f^[i.1]) x) := by
          intro i j hij
          by_contra hne
          wlog hlt : i.1 < j.1 generalizing i j
          · exact this hij.symm (Ne.symm hne) (by omega)
          have hperiod : (f^[m0 - (j.1 - i.1)]) x = x := by
            have h1 : (f^[m0 - j.1]) ((f^[j.1]) x) = x := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt j.2)]
              exact hm0_spec.2
            dsimp only at hij
            rw [← hij, ← Function.iterate_add_apply] at h1
            have hidx : m0 - j.1 + i.1 = m0 - (j.1 - i.1) := by omega
            rwa [hidx] at h1
          exact hm0_min (m0 - (j.1 - i.1)) (by omega) ⟨by omega, hperiod⟩
        let v0 : Fin m0 ↪ V := ⟨fun i => (f^[i.1]) x, hinj⟩
        have hm0_le : m0 ≤ Fintype.card V := by
          have := Fintype.card_le_of_injective v0 v0.injective
          simpa using this
        have hv0_cyc : isCycle f hm0_spec.1 v0 := by
          intro i
          dsimp only [v0, Function.Embedding.coeFn_mk]
          by_cases hlast : i.1 + 1 = m0
          · have hmod : (i.1 + 1) % m0 = 0 := by rw [hlast, Nat.mod_self]
            simp only [hmod, Function.iterate_zero, id_eq]
            rw [← Function.iterate_succ_apply' f, show i.1.succ = m0 from hlast]
            exact hm0_spec.2
          · have hlt : i.1 + 1 < m0 := by omega
            have hmod : (i.1 + 1) % m0 = i.1 + 1 := Nat.mod_eq_of_lt hlt
            simp only [hmod]
            rw [← Function.iterate_succ_apply' f]
        have hv0_zero : v0 ⟨0, hm0_spec.1⟩ = x := rfl
        have huniq : ∀ (m : ℕ) (hm : 1 ≤ m) (v : Fin m ↪ V),
            isCycle f hm v → v ⟨0, hm⟩ = x →
            m = m0 ∧ ∀ (i : Fin m), (f^[i.1]) x = v i := by
          intro m hm v hcyc hv0
          have hiter : ∀ (j : ℕ) (hj : j < m), (f^[j]) x = v ⟨j, hj⟩ := by
            intro j
            induction j with
            | zero => intro _; exact hv0.symm
            | succ j ih =>
              intro hj
              rw [Function.iterate_succ_apply', ih (by omega), hcyc ⟨j, by omega⟩]
              have hmod : (j + 1) % m = j + 1 := Nat.mod_eq_of_lt hj
              congr 1; exact Fin.ext hmod
          have hper_m : (f^[m]) x = x := by
            have h1 : m = (m - 1) + 1 := by omega
            rw [h1, Function.iterate_succ_apply', hiter (m - 1) (by omega), hcyc ⟨m - 1, by omega⟩]
            have hmod : (m - 1 + 1) % m = 0 := by rw [← h1, Nat.mod_self]
            simpa [hmod] using hv0
          have hm0_le_m : m0 ≤ m := Nat.find_min' hx ⟨hm, hper_m⟩
          have hm_le_m0 : m ≤ m0 := by
            by_contra hgt
            push Not at hgt
            have heq : v ⟨m0, hgt⟩ = v ⟨0, hm⟩ := by
              rw [← hiter m0 hgt, hm0_spec.2, hv0]
            have := v.injective heq
            have : m0 = 0 := congrArg Fin.val this
            omega
          exact ⟨by omega, fun i => hiter i.1 i.2⟩
        rw [Finset.sum_eq_single m0]
        · rw [Finset.sum_eq_single v0]
          · rw [if_pos ⟨hm0_spec.1, hv0_cyc, hv0_zero⟩]
          · intro v _ hvne
            rw [if_neg]
            rintro ⟨hm, hcyc, hv0⟩
            have hdet := (huniq m0 hm v hcyc hv0).2
            apply hvne
            ext i
            exact (hdet i).symm
          · intro habs; exact False.elim (habs (Finset.mem_univ v0))
        · intro m _ hmne
          apply Finset.sum_eq_zero
          intro v _
          rw [if_neg]
          rintro ⟨hm, hcyc, hv0⟩
          exact hmne (huniq m hm v hcyc hv0).1
        · intro habs
          exact False.elim (habs (Finset.mem_Icc.mpr ⟨hm0_spec.1, hm0_le⟩))
      · rw [if_neg hx]
        symm
        apply Finset.sum_eq_zero
        intro m _
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg]
        rintro ⟨hm, hcyc, hv0⟩
        apply hx
        simp only [cyclicVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨m, hm, ?_⟩
        have hiter : ∀ (j : ℕ) (hj : j < m), (f^[j]) x = v ⟨j, hj⟩ := by
          intro j
          induction j with
          | zero => intro _; exact hv0.symm
          | succ j ih =>
            intro hj
            rw [Function.iterate_succ_apply', ih (by omega), hcyc ⟨j, by omega⟩]
            have hmod : (j + 1) % m = j + 1 := Nat.mod_eq_of_lt hj
            congr 1; exact Fin.ext hmod
        have h1 : m = (m - 1) + 1 := by omega
        rw [h1, Function.iterate_succ_apply', hiter (m - 1) (by omega), hcyc ⟨m - 1, by omega⟩]
        have hmod : (m - 1 + 1) % m = 0 := by rw [← h1, Nat.mod_self]
        simpa [hmod] using hv0
    calc ((cyclicVertices f).card : ℝ)
        = ∑ x : V, if x ∈ cyclicVertices f then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp
      _ = ∑ x : V, ∑ m ∈ Finset.Icc 1 (Fintype.card V),
            ∑ v : Fin m ↪ V, if (∃ hm : 1 ≤ m, isCycle f hm v ∧ v ⟨0, hm⟩ = x) then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl (fun x _ => hinner x)
      _ = ∑ m ∈ Finset.Icc 1 (Fintype.card V), ∑ v : Fin m ↪ V,
            ∑ x : V, if (∃ hm : 1 ≤ m, isCycle f hm v ∧ v ⟨0, hm⟩ = x) then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro m _
            rw [Finset.sum_comm]
      _ = ∑ m ∈ Finset.Icc 1 (Fintype.card V), ∑ v : Fin m ↪ V,
            if (∃ hm : 1 ≤ m, isCycle f hm v) then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro v _
            by_cases h : ∃ hm : 1 ≤ m, isCycle f hm v
            · rcases h with ⟨hm, hcyc⟩
              rw [if_pos ⟨hm, hcyc⟩]
              rw [Finset.sum_eq_single (v ⟨0, hm⟩)]
              · rw [if_pos ⟨hm, hcyc, rfl⟩]
              · intro x _ hxne
                rw [if_neg]; rintro ⟨_, _, hEq⟩; exact hxne hEq.symm
              · intro habs; exact False.elim (habs (Finset.mem_univ _))
            · rw [if_neg h]
              apply Finset.sum_eq_zero; intro x _
              rw [if_neg]; rintro ⟨hm, hcyc, _⟩; exact h ⟨hm, hcyc⟩
  -- Expectation of indicator of a single cycle embedding v : Fin m ↪ V
  have hprob_cyc : ∀ {m : ℕ} (hm : 1 ≤ m) (v : Fin m ↪ V),
      (inhomMapProb p).expect (fun f => if isCycle f hm v then (1 : ℝ) else 0) =
        ∏ u ∈ Finset.univ.image v, p.weight u := by
    intro m hm v
    let S : Finset V := Finset.univ.image v
    let target : V → Option V := fun u =>
      if hu : u ∈ S then
        let i := (Finset.mem_image.mp hu).choose
        some (v ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)
      else none
    have htarget_v : ∀ i : Fin m, target (v i) = some (v ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
      intro i
      have hiS : v i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      dsimp only [target]
      rw [dif_pos hiS]
      have hch := (Finset.mem_image.mp hiS).choose_spec.2
      have heq : (Finset.mem_image.mp hiS).choose = i := v.injective hch
      rw [heq]
    have hfactor : ∀ f : V → V,
        (if isCycle f hm v then (1 : ℝ) else 0) =
          ∏ u : V, match target u with | some w => if f u = w then (1 : ℝ) else 0 | none => 1 := by
      intro f
      by_cases hcyc : isCycle f hm v
      · rw [if_pos hcyc]
        symm
        apply Finset.prod_eq_one
        intro u _
        by_cases hu : u ∈ S
        · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          rw [htarget_v i]; dsimp only; rw [if_pos (hcyc i)]
        · dsimp only [target]; rw [dif_neg hu]
      · rw [if_neg hcyc]
        symm
        dsimp only [isCycle] at hcyc
        push Not at hcyc
        rcases hcyc with ⟨i, hi⟩
        apply Finset.prod_eq_zero (Finset.mem_univ (v i))
        rw [htarget_v i]; dsimp only; rw [if_neg hi]
    simp_rw [hfactor]
    rw [inhomMapProb, FinProb.expect_pi_prod (P := fun _ : V => p)
      (f := fun u y => match target u with | some w => if y = w then (1 : ℝ) else 0 | none => 1)]
    have hcoord : ∀ u : V,
        p.expect (fun y => match target u with | some w => if y = w then (1 : ℝ) else 0 | none => 1) =
          match target u with | some w => p.weight w | none => 1 := by
      intro u
      cases htu : target u with
      | none => exact p.expect_const 1
      | some w =>
        unfold FinProb.expect
        rw [Finset.sum_eq_single w]
        · simp
        · intro y _ hy; simp [hy]
        · intro habs; exact False.elim (habs (Finset.mem_univ w))
    simp_rw [hcoord]
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · rw [Finset.prod_image (fun i _ j _ h => v.injective h)]
      rw [Finset.prod_image (fun i _ j _ h => v.injective h)]
      simp_rw [htarget_v]
      let shift : Fin m ≃ Fin m :=
        { toFun := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
          invFun := fun i => ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩
          left_inv := fun i => by
            ext; dsimp only
            by_cases hlast : i.1 + 1 = m
            · have h1 : (i.1 + 1) % m = 0 := by rw [hlast, Nat.mod_self]
              rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
            · have h1 : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1]; have h2 : i.1 + 1 + m - 1 = i.1 + m := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          right_inv := fun i => by
            ext; dsimp only
            by_cases h0 : i.1 = 0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
              have h1 : m - 1 + 1 = m := by omega
              rw [h1, Nat.mod_self]
            · have h1 : i.1 + m - 1 = (i.1 - 1) + m := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < m)]
              have h2 : i.1 - 1 + 1 = i.1 := by omega
              rw [h2, Nat.mod_eq_of_lt i.2] }
      exact Equiv.prod_comp shift (fun i => p.weight (v i))
    · intro u _ huS
      dsimp only [target]; rw [dif_neg huS]
  -- Assemble the expectation and group embeddings by their image S
  simp_rw [hcard_eq]
  rw [FinProb.expect_sum]
  have hsum_m : ∀ m ∈ Finset.Icc 1 (Fintype.card V),
      (inhomMapProb p).expect (fun f => ∑ v : Fin m ↪ V,
        if (∃ hm : 1 ≤ m, isCycle f hm v) then (1 : ℝ) else 0) =
      ∑ S ∈ Finset.univ.powersetCard m, (m.factorial : ℝ) * ∏ u ∈ S, p.weight u := by
    intro m hmIcc
    have hm : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    rw [FinProb.expect_sum]
    have hpt : ∀ v : Fin m ↪ V,
        (inhomMapProb p).expect (fun f => if (∃ hm : 1 ≤ m, isCycle f hm v) then (1 : ℝ) else 0) =
          ∏ u ∈ Finset.univ.image v, p.weight u := by
      intro v
      have heq : (fun f => if (∃ hm : 1 ≤ m, isCycle f hm v) then (1 : ℝ) else 0) =
          (fun f => if isCycle f hm v then (1 : ℝ) else 0) := by
        ext f; simp [hm]
      rw [heq]
      exact hprob_cyc hm v
    simp_rw [hpt]
    have hfiber : ∀ v : Fin m ↪ V, Finset.univ.image v ∈ Finset.univ.powersetCard m := by
      intro v
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ v.injective, Finset.card_fin]⟩
    rw [← Finset.sum_fiberwise_of_maps_to (fun v _ => hfiber v)]
    apply Finset.sum_congr rfl
    intro S hS
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    have hconst : ∑ v ∈ Finset.univ.filter (fun v : Fin m ↪ V => Finset.univ.image v = S),
        ∏ u ∈ Finset.univ.image v, p.weight u =
        ((Finset.univ.filter (fun v : Fin m ↪ V => Finset.univ.image v = S)).card : ℝ) *
          ∏ u ∈ S, p.weight u := by
      rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    -- Bijection between {v : Fin m ↪ V | image v = S} and (Fin m ≃ S)
    have hbij : (Finset.univ.filter (fun v : Fin m ↪ V => Finset.univ.image v = S)).card =
        m.factorial := by
      have hequiv : {v : Fin m ↪ V // Finset.univ.image v = S} ≃ (Fin m ≃ S) :=
        { toFun := fun ⟨v, hv⟩ =>
            Equiv.ofBijective
              (fun i => ⟨v i, hv ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
              ⟨fun i j h => v.injective (congrArg Subtype.val h),
               fun ⟨u, hu⟩ => by
                 rw [← hv] at hu
                 rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩
                 exact ⟨i, Subtype.ext hi⟩⟩
          invFun := fun e =>
            ⟨⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩, by
              ext u
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨i, rfl⟩; exact (e i).2
              · intro hu; exact ⟨e.symm ⟨u, hu⟩, congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)⟩⟩
          left_inv := fun ⟨v, hv⟩ => by ext i; rfl
          right_inv := fun e => by ext i; rfl }
      have hc1 : (Finset.univ.filter (fun v : Fin m ↪ V => Finset.univ.image v = S)).card =
          Fintype.card {v : Fin m ↪ V // Finset.univ.image v = S} := by
        rw [Fintype.card_subtype]
      have hS_equiv : S ≃ Fin m := Fintype.equivOfCardEq (by simp [hScard])
      rw [hc1, Fintype.card_congr hequiv,
          Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) hS_equiv),
          Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hbij
  rw [Finset.sum_congr rfl hsum_m]
  -- Combine powersetCard m for m ∈ Icc 1 N into powerset.filter Nonempty
  have hpart : Finset.univ.powerset.filter (Finset.Nonempty (α := V)) =
      (Finset.Icc 1 (Fintype.card V)).biUnion (fun m => Finset.univ.powersetCard m) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hne
      exact ⟨S.card, ⟨Finset.card_pos.mpr hne, Finset.card_le_univ S⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, _⟩, hcard⟩
      exact Finset.card_pos.mp (by omega)
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro S hS
    rw [(Finset.mem_powersetCard.mp hS).2]
  · intro m₁ _ m₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (c1.symm.trans c2)

private lemma cyclic_poly_le_uniform {V : Type*} [Fintype V] [DecidableEq V]
    (p : FinProb V) :
    ∑ S ∈ Finset.univ.powerset.filter Finset.Nonempty,
        (S.card.factorial : ℝ) * ∏ v ∈ S, p.weight v ≤
      ∑ m ∈ Finset.Icc 1 (Fintype.card V),
        (m.factorial : ℝ) * ((Fintype.card V).choose m : ℝ) * ((Fintype.card V : ℝ)⁻¹) ^ m := by
  by_cases hN0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hN0
    have hemp : Finset.univ.powerset.filter (Finset.Nonempty (α := V)) = ∅ := by
      ext S; simp [Finset.Nonempty]
    rw [hemp, hN0]; simp
  · have hN_pos : 0 < Fintype.card V := Nat.pos_of_ne_zero hN0
    let F : (V → ℝ) → ℝ := fun w =>
      ∑ S ∈ Finset.univ.powerset.filter Finset.Nonempty,
        (S.card.factorial : ℝ) * ∏ v ∈ S, w v
    have hF_cont : Continuous F := by
      dsimp only [F]
      fun_prop
    have hp_mem : p.weight ∈ stdSimplex ℝ V := ⟨p.nonneg, p.sum_one⟩
    have hne : (stdSimplex ℝ V).Nonempty := ⟨p.weight, hp_mem⟩
    rcases (isCompact_stdSimplex ℝ V).exists_isMaxOn hne hF_cont.continuousOn with ⟨w, hw_mem, hw_max⟩
    have hw_eq : ∀ x y : V, w x = w y := by
      intro x y
      by_contra hxy_val
      have hxy : x ≠ y := fun h => hxy_val (by rw [h])
      let avg := (w x + w y) / 2
      let w' : V → ℝ := fun v => if v = x ∨ v = y then avg else w v
      have hw'_mem : w' ∈ stdSimplex ℝ V := by
        constructor
        · intro v
          dsimp only [w']
          split_ifs
          · have hx0 := hw_mem.1 x; have hy0 := hw_mem.1 y; dsimp only [avg]; linarith
          · exact hw_mem.1 v
        · have h1 := hw_mem.2
          have hx_mem : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
          have hy_mem : y ∈ (Finset.univ : Finset V).erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
          rw [← Finset.add_sum_erase _ w' hx_mem, ← Finset.add_sum_erase _ w' hy_mem]
          rw [← Finset.add_sum_erase _ w hx_mem, ← Finset.add_sum_erase _ w hy_mem] at h1
          have hrest : ∑ v ∈ (Finset.univ.erase x).erase y, w' v =
              ∑ v ∈ (Finset.univ.erase x).erase y, w v := by
            apply Finset.sum_congr rfl
            intro v hv
            have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
            have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            simp [w', hvx, hvy]
          rw [hrest]
          have hwx' : w' x = avg := by simp [w']
          have hwy' : w' y = avg := by simp [w']
          rw [hwx', hwy']; dsimp only [avg]; linarith
      -- Show F w' > F w by splitting S according to S ∩ {x, y}
      have hF_split : ∀ u : V → ℝ,
          F u = (∑ T ∈ ((Finset.univ.erase x).erase y).powerset.filter Finset.Nonempty,
                  (T.card.factorial : ℝ) * ∏ v ∈ T, u v) +
                (∑ T ∈ ((Finset.univ.erase x).erase y).powerset,
                  (((T.card + 1).factorial : ℝ) * (u x + u y) * ∏ v ∈ T, u v +
                   ((T.card + 2).factorial : ℝ) * (u x * u y) * ∏ v ∈ T, u v)) := by
        intro u
        let U : Finset V := (Finset.univ.erase x).erase y
        have hxU : x ∉ U := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hyU : y ∉ U := fun h => (Finset.mem_erase.mp h).1 rfl
        -- Partition powerset.filter Nonempty into 4 disjoint classes based on membership of x, y
        let C0 := U.powerset.filter Finset.Nonempty
        let C1 := U.powerset.image (insert x)
        let C2 := U.powerset.image (insert y)
        let C3 := U.powerset.image (fun T => insert x (insert y T))
        have hpart : Finset.univ.powerset.filter Finset.Nonempty = ((C0 ∪ C1) ∪ C2) ∪ C3 := by
          ext S
          simp only [Finset.mem_union, C0, C1, C2, C3, Finset.mem_filter, Finset.mem_powerset,
            Finset.mem_image, Finset.subset_univ, true_and]
          constructor
          · intro hSne
            let T := (S.erase x).erase y
            have hTU : T ⊆ U := by
              intro v hv
              have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
              have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
              exact Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, Finset.mem_univ v⟩⟩
            by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
            · right; refine ⟨T, hTU, ?_⟩
              ext v; simp only [T, Finset.mem_insert, Finset.mem_erase]
              by_cases h1 : v = x
              · subst h1; simp [hxS]
              · by_cases h2 : v = y
                · subst h2; simp [hyS]
                · simp [h1, h2]
            · left; left; right; refine ⟨T, hTU, ?_⟩
              ext v; simp only [T, Finset.mem_insert, Finset.mem_erase]
              by_cases h1 : v = x
              · subst h1; simp [hxS]
              · by_cases h2 : v = y
                · subst h2; simp [hyS, hxy.symm]
                · simp [h1, h2]
            · left; right; refine ⟨T, hTU, ?_⟩
              ext v; simp only [T, Finset.mem_insert, Finset.mem_erase]
              by_cases h1 : v = x
              · subst h1; simp [hxS, hxy]
              · by_cases h2 : v = y
                · subst h2; simp [hyS]
                · simp [h1, h2]
            · left; left; left
              have hST : S = T := by
                ext v; simp only [T, Finset.mem_erase]
                constructor
                · intro hv; exact ⟨fun h => hyS (h ▸ hv), fun h => hxS (h ▸ hv), hv⟩
                · intro hv; exact hv.2.2
              rw [hST]; exact ⟨hTU, hST ▸ hSne⟩
          · rintro (((⟨_, hne⟩ | ⟨T, _, rfl⟩) | ⟨T, _, rfl⟩) | ⟨T, _, rfl⟩)
            · exact hne
            · exact Finset.insert_nonempty x T
            · exact Finset.insert_nonempty y T
            · exact Finset.insert_nonempty x _
        have hd01 : Disjoint C0 C1 := by
          rw [Finset.disjoint_left]; intro S h0 h1
          rcases Finset.mem_image.mp h1 with ⟨T, _, rfl⟩
          exact hxU ((Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1) (Finset.mem_insert_self x T))
        have hd012 : Disjoint (C0 ∪ C1) C2 := by
          rw [Finset.disjoint_left]; intro S h01 h2
          rcases Finset.mem_image.mp h2 with ⟨T, hTU, rfl⟩
          rcases Finset.mem_union.mp h01 with h0 | h1
          · exact hyU ((Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1) (Finset.mem_insert_self y T))
          · rcases Finset.mem_image.mp h1 with ⟨T', hT'U, hEq⟩
            have hy_mem : y ∈ insert x T' := hEq ▸ Finset.mem_insert_self y T
            rcases Finset.mem_insert.mp hy_mem with rfl | hyT'
            · exact hxy rfl
            · exact hyU (Finset.mem_powerset.mp hT'U hyT')
        have hd0123 : Disjoint ((C0 ∪ C1) ∪ C2) C3 := by
          rw [Finset.disjoint_left]; intro S h012 h3
          rcases Finset.mem_image.mp h3 with ⟨T, _, rfl⟩
          have hx_in : x ∈ insert x (insert y T) := Finset.mem_insert_self x _
          have hy_in : y ∈ insert x (insert y T) := Finset.mem_insert_of_mem (Finset.mem_insert_self y T)
          rcases Finset.mem_union.mp h012 with h01 | h2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · exact hxU ((Finset.mem_powerset.mp (Finset.mem_filter.mp h0).1) hx_in)
            · rcases Finset.mem_image.mp h1 with ⟨T', hT'U, hEq⟩
              have hy' : y ∈ insert x T' := hEq ▸ hy_in
              rcases Finset.mem_insert.mp hy' with rfl | hyT'
              · exact hxy rfl
              · exact hyU (Finset.mem_powerset.mp hT'U hyT')
          · rcases Finset.mem_image.mp h2 with ⟨T', hT'U, hEq⟩
            have hx' : x ∈ insert y T' := hEq ▸ hx_in
            rcases Finset.mem_insert.mp hx' with rfl | hxT'
            · exact hxy rfl
            · exact hxU (Finset.mem_powerset.mp hT'U hxT')
        dsimp only [F]
        rw [hpart, Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
        have hC1 : ∑ S ∈ C1, (S.card.factorial : ℝ) * ∏ v ∈ S, u v =
            ∑ T ∈ U.powerset, ((T.card + 1).factorial : ℝ) * u x * ∏ v ∈ T, u v := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl; intro T hT
            have hxT : x ∉ T := fun h => hxU (Finset.mem_powerset.mp hT h)
            rw [Finset.card_insert_of_notMem hxT, Finset.prod_insert hxT]; ring
          · intro T₁ h1 T₂ h2 hEq
            have hx1 : x ∉ T₁ := fun h => hxU (Finset.mem_powerset.mp h1 h)
            have hx2 : x ∉ T₂ := fun h => hxU (Finset.mem_powerset.mp h2 h)
            have := congrArg (fun s => s.erase x) hEq
            simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
        have hC2 : ∑ S ∈ C2, (S.card.factorial : ℝ) * ∏ v ∈ S, u v =
            ∑ T ∈ U.powerset, ((T.card + 1).factorial : ℝ) * u y * ∏ v ∈ T, u v := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl; intro T hT
            have hyT : y ∉ T := fun h => hyU (Finset.mem_powerset.mp hT h)
            rw [Finset.card_insert_of_notMem hyT, Finset.prod_insert hyT]; ring
          · intro T₁ h1 T₂ h2 hEq
            have hy1 : y ∉ T₁ := fun h => hyU (Finset.mem_powerset.mp h1 h)
            have hy2 : y ∉ T₂ := fun h => hyU (Finset.mem_powerset.mp h2 h)
            have := congrArg (fun s => s.erase y) hEq
            simpa [Finset.erase_insert hy1, Finset.erase_insert hy2] using this
        have hC3 : ∑ S ∈ C3, (S.card.factorial : ℝ) * ∏ v ∈ S, u v =
            ∑ T ∈ U.powerset, ((T.card + 2).factorial : ℝ) * (u x * u y) * ∏ v ∈ T, u v := by
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl; intro T hT
            have hxT : x ∉ T := fun h => hxU (Finset.mem_powerset.mp hT h)
            have hyT : y ∉ T := fun h => hyU (Finset.mem_powerset.mp hT h)
            have hx_iyT : x ∉ insert y T := by simp [hxy, hxT]
            rw [Finset.card_insert_of_notMem hx_iyT, Finset.card_insert_of_notMem hyT,
                Finset.prod_insert hx_iyT, Finset.prod_insert hyT]; ring
          · intro T₁ h1 T₂ h2 hEq
            have hx1 : x ∉ T₁ := fun h => hxU (Finset.mem_powerset.mp h1 h)
            have hy1 : y ∉ T₁ := fun h => hyU (Finset.mem_powerset.mp h1 h)
            have hx2 : x ∉ T₂ := fun h => hxU (Finset.mem_powerset.mp h2 h)
            have hy2 : y ∉ T₂ := fun h => hyU (Finset.mem_powerset.mp h2 h)
            have hx_iy1 : x ∉ insert y T₁ := by simp [hxy, hx1]
            have hx_iy2 : x ∉ insert y T₂ := by simp [hxy, hx2]
            have h' := congrArg (fun s => (s.erase x).erase y) hEq
            simpa [Finset.erase_insert hx_iy1, Finset.erase_insert hx_iy2,
                   Finset.erase_insert hy1, Finset.erase_insert hy2] using h'
        rw [hC1, hC2, hC3]
        have hcomb : (∑ T ∈ U.powerset, ((T.card + 1).factorial : ℝ) * u x * ∏ v ∈ T, u v) +
            (∑ T ∈ U.powerset, ((T.card + 1).factorial : ℝ) * u y * ∏ v ∈ T, u v) +
            (∑ T ∈ U.powerset, ((T.card + 2).factorial : ℝ) * (u x * u y) * ∏ v ∈ T, u v) =
            ∑ T ∈ U.powerset, (((T.card + 1).factorial : ℝ) * (u x + u y) * ∏ v ∈ T, u v +
              ((T.card + 2).factorial : ℝ) * (u x * u y) * ∏ v ∈ T, u v) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro T _; ring
        linarith
      have hprod_eq : ∀ T ∈ ((Finset.univ.erase x).erase y).powerset,
          ∏ v ∈ T, w' v = ∏ v ∈ T, w v := by
        intro T hT
        apply Finset.prod_congr rfl; intro v hv
        have hvU := Finset.mem_powerset.mp hT hv
        have hvy : v ≠ y := (Finset.mem_erase.mp hvU).1
        have hvx : v ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hvU).2).1
        simp [w', hvx, hvy]
      have hdiff_gt : F w < F w' := by
        rw [hF_split w, hF_split w']
        have hsum0 : ∑ T ∈ ((Finset.univ.erase x).erase y).powerset.filter Finset.Nonempty,
            (T.card.factorial : ℝ) * ∏ v ∈ T, w' v =
            ∑ T ∈ ((Finset.univ.erase x).erase y).powerset.filter Finset.Nonempty,
            (T.card.factorial : ℝ) * ∏ v ∈ T, w v := by
          apply Finset.sum_congr rfl; intro T hT
          rw [hprod_eq T (Finset.mem_filter.mp hT).1]
        rw [hsum0]
        apply add_lt_add_of_le_of_lt le_rfl
        have hwx' : w' x = avg := by simp [w']
        have hwy' : w' y = avg := by simp [w']
        have hsum_xy : w' x + w' y = w x + w y := by rw [hwx', hwy']; dsimp only [avg]; ring
        have hprod_lt : w x * w y < w' x * w' y := by
          rw [hwx', hwy']; dsimp only [avg]
          have hsq : 0 < (w x - w y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy_val)
          nlinarith
        apply Finset.sum_lt_sum
        · intro T hT
          rw [hprod_eq T hT, hsum_xy]
          have hprod_nonneg : 0 ≤ ∏ v ∈ T, w v :=
            Finset.prod_nonneg (fun v _ => hw_mem.1 v)
          have hfac_nonneg : (0 : ℝ) ≤ ((T.card + 2).factorial : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_of_lt hprod_lt) hfac_nonneg) hprod_nonneg
          linarith
        · refine ⟨∅, Finset.empty_mem_powerset _, ?_⟩
          rw [hprod_eq ∅ (Finset.empty_mem_powerset _), hsum_xy]
          simp only [Finset.card_empty, Finset.prod_empty, mul_one]
          have h2 : ((0 + 2).factorial : ℝ) = 2 := by norm_num
          rw [h2]; linarith
      exact not_lt_of_ge (hw_max hw'_mem) hdiff_gt
    have hw_val : ∀ v : V, w v = (Fintype.card V : ℝ)⁻¹ := by
      intro v
      have hsum := hw_mem.2
      have hconst : ∑ u : V, w u = (Fintype.card V : ℝ) * w v := by
        rw [Finset.sum_congr rfl (fun u _ => hw_eq u v)]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hconst] at hsum
      have hNne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      exact eq_inv_of_mul_eq_one_right hsum
    calc F p.weight
        ≤ F w := hw_max hp_mem
      _ = ∑ S ∈ Finset.univ.powerset.filter Finset.Nonempty,
            (S.card.factorial : ℝ) * ((Fintype.card V : ℝ)⁻¹) ^ S.card := by
          dsimp only [F]
          apply Finset.sum_congr rfl; intro S _
          simp_rw [hw_val, Finset.prod_const]
      _ = ∑ m ∈ Finset.Icc 1 (Fintype.card V),
            (m.factorial : ℝ) * ((Fintype.card V).choose m : ℝ) * ((Fintype.card V : ℝ)⁻¹) ^ m := by
          have hpart : Finset.univ.powerset.filter (Finset.Nonempty (α := V)) =
              (Finset.Icc 1 (Fintype.card V)).biUnion (fun m => Finset.univ.powersetCard m) := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
              Finset.mem_powersetCard, Finset.subset_univ, true_and]
            constructor
            · intro hne; exact ⟨S.card, ⟨Finset.card_pos.mpr hne, Finset.card_le_univ S⟩, rfl⟩
            · rintro ⟨m, ⟨hm1, _⟩, hcard⟩; exact Finset.card_pos.mp (by omega)
          rw [hpart, Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro m _
            rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])]
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
            ring
          · intro m₁ _ m₂ _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]; intro S h1 h2
            exact hne (((Finset.mem_powersetCard.mp h1).2).symm.trans (Finset.mem_powersetCard.mp h2).2)

private lemma uniform_cyclic_sum_le_three_sqrt (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N,
        (m.factorial : ℝ) * (N.choose m : ℝ) * ((N : ℝ)⁻¹) ^ m ≤
      3 * Real.sqrt (N : ℝ) := by
  by_cases hN9 : N ≤ 9
  · have hterm_le : ∀ m ∈ Finset.Icc 1 N,
        (m.factorial : ℝ) * (N.choose m : ℝ) * ((N : ℝ)⁻¹) ^ m ≤ 1 := by
      intro m hm
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; have := (Finset.mem_Icc.mp hm).2; omega)
      have hdesc : (m.factorial : ℝ) * (N.choose m : ℝ) = (N.descFactorial m : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N m).symm
      rw [hdesc]
      have hle_pow : N.descFactorial m ≤ N ^ m := Nat.descFactorial_le_pow N m
      have hle_powR : (N.descFactorial m : ℝ) ≤ (N : ℝ) ^ m := by exact_mod_cast hle_pow
      calc (N.descFactorial m : ℝ) * ((N : ℝ)⁻¹) ^ m
          ≤ (N : ℝ) ^ m * ((N : ℝ)⁻¹) ^ m := mul_le_mul_of_nonneg_right hle_powR (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hNpos), one_pow]
    calc ∑ m ∈ Finset.Icc 1 N, (m.factorial : ℝ) * (N.choose m : ℝ) * ((N : ℝ)⁻¹) ^ m
        ≤ ∑ _m ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum hterm_le
      _ = (N : ℝ) := by simp [Nat.card_Icc]
      _ ≤ 3 * Real.sqrt (N : ℝ) := by
          have hN_le : (N : ℝ) ≤ 9 := by exact_mod_cast hN9
          have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have hsq : (N : ℝ) ^ 2 ≤ (3 * Real.sqrt (N : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hN0]; nlinarith
          nlinarith [Real.sqrt_nonneg (N : ℝ)]
  · push Not at hN9
    have hN10 : 10 ≤ N := hN9
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm_exp : ∀ m ∈ Finset.Icc 1 N,
        (m.factorial : ℝ) * (N.choose m : ℝ) * ((N : ℝ)⁻¹) ^ m ≤
          Real.exp (-(((m - 1 : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ))) := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
      have hdesc : (m.factorial : ℝ) * (N.choose m : ℝ) = ∏ i ∈ Finset.range m, ((N : ℝ) - (i : ℝ)) := by
        have h1 : m.factorial * N.choose m = ∏ i ∈ Finset.range m, (N - i) := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        have h2 : ((m.factorial * N.choose m : ℕ) : ℝ) = ((∏ i ∈ Finset.range m, (N - i) : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_prod] at h2
        rw [h2]
        apply Finset.prod_congr rfl
        intro i hi
        have hiN : i ≤ N := le_trans (le_of_lt (Finset.mem_range.mp hi)) hmN
        exact Nat.cast_sub hiN
      rw [hdesc]
      have hprod_eq : (∏ i ∈ Finset.range m, ((N : ℝ) - (i : ℝ))) * ((N : ℝ)⁻¹) ^ m =
          ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (N : ℝ)) := by
        rw [show ((N : ℝ)⁻¹) ^ m = ∏ _i ∈ Finset.range m, (N : ℝ)⁻¹ by simp, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        field_simp [ne_of_gt hNpos]
      rw [hprod_eq]
      have hprod_le : ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (N : ℝ)) ≤
          ∏ i ∈ Finset.range m, Real.exp (-((i : ℝ) / (N : ℝ))) := by
        have haux : ∀ k : ℕ, k ≤ N →
            ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ)) ≤
              ∏ i ∈ Finset.range k, Real.exp (-((i : ℝ) / (N : ℝ))) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ihk =>
            intro hkN
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have hprev := ihk (by omega)
            have hfac_nonneg : 0 ≤ 1 - (k : ℝ) / (N : ℝ) := by
              have hkN' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
              have : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hkN'
              linarith
            have hfac_le : 1 - (k : ℝ) / (N : ℝ) ≤ Real.exp (-((k : ℝ) / (N : ℝ))) := by
              have h := Real.add_one_le_exp (-((k : ℝ) / (N : ℝ))); linarith
            have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (N : ℝ)) := by
              apply Finset.prod_nonneg; intro i hi
              have hiN' : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by have := Finset.mem_range.mp hi; omega)
              have : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hiN'
              linarith
            exact mul_le_mul hprev hfac_le hfac_nonneg (Finset.prod_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))
        exact haux m hmN
      calc ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (N : ℝ))
          ≤ ∏ i ∈ Finset.range m, Real.exp (-((i : ℝ) / (N : ℝ))) := hprod_le
        _ = Real.exp (∑ i ∈ Finset.range m, -((i : ℝ) / (N : ℝ))) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (-(((m - 1 : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hsum_i : ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2 := by
              have hnat := Finset.sum_range_id_mul_two m
              have hR : ((∑ i ∈ Finset.range m, i : ℕ) : ℝ) * 2 = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
                exact_mod_cast hnat
              rw [Nat.cast_sum] at hR
              linarith
            have hsum_neg : ∑ i ∈ Finset.range m, -((i : ℝ) / (N : ℝ)) =
                -((m : ℝ) * ((m - 1 : ℕ) : ℝ)) / (2 * (N : ℝ)) := by
              rw [Finset.sum_neg_distrib, ← Finset.sum_div, hsum_i]; ring
            rw [hsum_neg]
            have hm_ge : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
            have hnum : ((m - 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by nlinarith
            have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
            rw [neg_div, neg_div]
            linarith
    -- Reindex k = m - 1 ∈ range N and bound by blocks of size B = ⌈√N⌉
    set B := Nat.ceil (Real.sqrt (N : ℝ))
    have hsqrt_ge3 : 3 ≤ Real.sqrt (N : ℝ) := by
      have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 9 ≤ N)
      have h := Real.sqrt_le_sqrt h9
      have h3 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hB_pos : 1 ≤ B := by
      have : (0 : ℝ) < Real.sqrt (N : ℝ) := by linarith
      exact Nat.ceil_pos.mpr this
    have hB_ge_sqrt : Real.sqrt (N : ℝ) ≤ (B : ℝ) := Nat.le_ceil _
    have hB_le : (B : ℝ) ≤ (4 / 3 : ℝ) * Real.sqrt (N : ℝ) := by
      have hceil : (B : ℝ) < Real.sqrt (N : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      linarith
    have hsum_range : ∑ m ∈ Finset.Icc 1 N, Real.exp (-(((m - 1 : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ))) =
        ∑ k ∈ Finset.range N, Real.exp (-((k : ℝ) ^ 2) / (2 * (N : ℝ))) := by
      apply Finset.sum_nbij (fun m => m - 1)
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; rw [Finset.mem_range]; omega
      · intro m₁ h1 m₂ h2 hEq
        dsimp only at hEq
        rcases Finset.mem_Icc.mp h1 with ⟨h1a, _⟩
        rcases Finset.mem_Icc.mp h2 with ⟨h2a, _⟩
        omega
      · intro k hk
        rw [Finset.mem_coe] at hk
        rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
      · intro _ _; rfl
    have hblock : ∑ k ∈ Finset.range N, Real.exp (-((k : ℝ) ^ 2) / (2 * (N : ℝ))) ≤
        (B : ℝ) * ∑ q ∈ Finset.range N, Real.exp (-((q : ℝ) ^ 2) / 2) := by
      have hsub : Finset.range N ⊆ Finset.range (N * B) := by
        apply Finset.range_mono
        exact Nat.le_mul_of_pos_right N hB_pos
      have hle1 : ∑ k ∈ Finset.range N, Real.exp (-((k : ℝ) ^ 2) / (2 * (N : ℝ))) ≤
          ∑ k ∈ Finset.range (N * B), Real.exp (-((k : ℝ) ^ 2) / (2 * (N : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_of_lt (Real.exp_pos _))
      have hsplit : ∀ M : ℕ, ∑ k ∈ Finset.range (M * B), Real.exp (-((k : ℝ) ^ 2) / (2 * (N : ℝ))) =
          ∑ q ∈ Finset.range M, ∑ r ∈ Finset.range B,
            Real.exp (-(((q * B + r : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ))) := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [Nat.succ_mul, Finset.sum_range_add, ihM, Finset.sum_range_succ]
      refine le_trans hle1 ?_
      rw [hsplit N, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q _
      have hinner : ∑ r ∈ Finset.range B,
          Real.exp (-(((q * B + r : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ))) ≤
          ∑ _r ∈ Finset.range B, Real.exp (-((q : ℝ) ^ 2) / 2) := by
        apply Finset.sum_le_sum
        intro r _
        apply Real.exp_le_exp.mpr
        have hge : (q : ℝ) * Real.sqrt (N : ℝ) ≤ ((q * B + r : ℕ) : ℝ) := by
          push_cast
          have h1 : (q : ℝ) * Real.sqrt (N : ℝ) ≤ (q : ℝ) * (B : ℝ) :=
            mul_le_mul_of_nonneg_left hB_ge_sqrt (Nat.cast_nonneg q)
          linarith [Nat.cast_nonneg (α := ℝ) r]
        have hsq : ((q : ℝ) * Real.sqrt (N : ℝ)) ^ 2 ≤ ((q * B + r : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hge 2
        rw [mul_pow, Real.sq_sqrt (le_of_lt hNpos)] at hsq
        have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
        have hsimp : (q : ℝ) ^ 2 * (N : ℝ) / (2 * (N : ℝ)) = (q : ℝ) ^ 2 / 2 := by
          field_simp [ne_of_gt hNpos]
        rw [neg_div, neg_div]
        linarith
      refine le_trans hinner ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hq_sum : ∑ q ∈ Finset.range N, Real.exp (-((q : ℝ) ^ 2) / 2) ≤ 13 / 6 := by
      have h2le : 2 ≤ N := by omega
      have hterm_q : ∀ q : ℕ, 2 ≤ q → Real.exp (-((q : ℝ) ^ 2) / 2) ≤ ((1 / 2 : ℝ)) ^ q := by
        intro q hq
        have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 / 2 := by
          have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith
        have he1 : Real.exp (-((q : ℝ) ^ 2) / 2) ≤ Real.exp (-(q : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (-(q : ℝ)) = (Real.exp (-1)) ^ q := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have he_inv : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
        calc Real.exp (-((q : ℝ) ^ 2) / 2)
            ≤ (Real.exp (-1)) ^ q := by rwa [← he2]
          _ ≤ (1 / 2 : ℝ) ^ q := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he_inv q
      have hq1 : Real.exp (-((1 : ℝ) ^ 2) / 2) ≤ 2 / 3 := by
        have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
          have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 := by
            rw [← Real.exp_nat_mul]
            have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
            rw [this]
            linarith [Real.exp_one_gt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) h1
        rw [← Real.exp_neg] at hinv
        norm_num at hinv ⊢
        linarith
      have hsplit2 : ∑ q ∈ Finset.range N, Real.exp (-((q : ℝ) ^ 2) / 2) =
          Real.exp (-((0 : ℝ) ^ 2) / 2) + Real.exp (-((1 : ℝ) ^ 2) / 2) +
            ∑ q ∈ Finset.Ico 2 N, Real.exp (-((q : ℝ) ^ 2) / 2) := by
        have h01 : Finset.range N = {0, 1} ∪ Finset.Ico 2 N := by
          ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Ico]; omega
        rw [h01, Finset.sum_union]
        · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]; simp
        · rw [Finset.disjoint_left]; intro q hq1 hq2
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hq1 hq2; omega
      have hgeom : ∑ q ∈ Finset.Ico 2 N, ((1 / 2 : ℝ)) ^ q ≤ 1 / 2 := by
        have hshift : ∑ q ∈ Finset.Ico 2 N, ((1 / 2 : ℝ)) ^ q =
            (1 / 4 : ℝ) * ∑ j ∈ Finset.range (N - 2), ((1 / 2 : ℝ)) ^ j := by
          rw [Finset.mul_sum]
          apply Finset.sum_nbij (fun q => q - 2)
          · intro q hq; rcases Finset.mem_Ico.mp hq with ⟨h1, h2⟩; rw [Finset.mem_range]; omega
          · intro q1 h1 q2 h2 hEq
            dsimp only at hEq
            rcases Finset.mem_Ico.mp h1 with ⟨h1a, _⟩
            rcases Finset.mem_Ico.mp h2 with ⟨h2a, _⟩
            omega
          · intro j hj
            rw [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨j + 2, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by simp⟩
          · intro q hq
            have hq2 := (Finset.mem_Ico.mp hq).1
            have hpow : q = (q - 2) + 2 := by omega
            conv_lhs => rw [hpow]
            rw [pow_add]; ring
        rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (N - 2) := by positivity
        have hsimp : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ (N - 2) - 1) / (1 / 2 - 1)) =
            (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (N - 2)) := by ring
        rw [hsimp]; linarith
      rw [hsplit2]
      have hq0 : Real.exp (-((0 : ℝ) ^ 2) / 2) = 1 := by simp
      have htail : ∑ q ∈ Finset.Ico 2 N, Real.exp (-((q : ℝ) ^ 2) / 2) ≤ 1 / 2 :=
        le_trans (Finset.sum_le_sum (fun q hq => hterm_q q (Finset.mem_Ico.mp hq).1)) hgeom
      linarith
    calc ∑ m ∈ Finset.Icc 1 N, (m.factorial : ℝ) * (N.choose m : ℝ) * ((N : ℝ)⁻¹) ^ m
        ≤ ∑ m ∈ Finset.Icc 1 N, Real.exp (-(((m - 1 : ℕ) : ℝ) ^ 2) / (2 * (N : ℝ))) :=
          Finset.sum_le_sum hterm_exp
      _ = ∑ k ∈ Finset.range N, Real.exp (-((k : ℝ) ^ 2) / (2 * (N : ℝ))) := hsum_range
      _ ≤ (B : ℝ) * ∑ q ∈ Finset.range N, Real.exp (-((q : ℝ) ^ 2) / 2) := hblock
      _ ≤ (B : ℝ) * (13 / 6) := mul_le_mul_of_nonneg_left hq_sum (Nat.cast_nonneg B)
      _ ≤ (4 / 3 * Real.sqrt (N : ℝ)) * (13 / 6) := by linarith
      _ ≤ 3 * Real.sqrt (N : ℝ) := by linarith [Real.sqrt_nonneg (N : ℝ)]

private noncomputable def qSeq : ℕ → ℝ
  | 0 => 0
  | k + 1 => Real.exp (-(1 - qSeq k))

private lemma qSeq_mem_Icc (k : ℕ) : 0 ≤ qSeq k ∧ qSeq k ≤ 1 := by
  induction k with
  | zero => simp [qSeq]
  | succ k ih =>
    dsimp only [qSeq]
    exact ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (by linarith)⟩

private lemma one_sub_qSeq_le (k : ℕ) : 1 - qSeq k ≤ 2 / ((k : ℝ) + 2) := by
  have hexp_bound : ∀ y : ℝ, 0 ≤ y → Real.exp y * (2 - y) ≤ 2 + y := by
    intro y hy
    by_cases hy2 : 2 ≤ y
    · have h1 : Real.exp y * (2 - y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos y)) (by linarith)
      linarith
    · push Not at hy2
      let φ : ℝ → ℝ := fun t => 2 + t - Real.exp t * (2 - t)
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (1 - Real.exp t * (1 - t)) t := by
        intro t
        have h1 : HasDerivAt (fun u : ℝ => 2 + u) 1 t := by
          simpa using (hasDerivAt_const t (2 : ℝ)).fun_add (hasDerivAt_id t)
        have h2 : HasDerivAt (fun u : ℝ => 2 - u) (-1) t := by
          simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)
        have h3 := (Real.hasDerivAt_exp t).mul h2
        convert h1.sub h3 using 1; ring
      have hderiv_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) y, 0 ≤ 1 - Real.exp t * (1 - t) := by
        intro t ht
        by_cases ht1 : 1 ≤ t
        · have : Real.exp t * (1 - t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos t)) (by linarith)
          linarith
        · have hle : 1 - t ≤ Real.exp (-t) := by
            have := Real.add_one_le_exp (-t); linarith
          have hmul : Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
            mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos t))
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          linarith
      have hmono : MonotoneOn φ (Set.Icc 0 y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hφ_deriv t).deriv]
            exact hderiv_nonneg t (interior_subset ht))
      have h0 : φ 0 = 0 := by simp [φ]
      have hle := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
      dsimp only [φ] at hle
      linarith
  induction k with
  | zero => simp [qSeq]
  | succ k ih =>
    set y := 1 - qSeq k
    have hy0 : 0 ≤ y := by linarith [(qSeq_mem_Icc k).2]
    have hstep : 1 - Real.exp (-y) ≤ 2 * y / (2 + y) := by
      have h := hexp_bound y hy0
      have hmul := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos (-y)))
      have hsimp : Real.exp y * (2 - y) * Real.exp (-y) = 2 - y := by
        calc Real.exp y * (2 - y) * Real.exp (-y)
            = (Real.exp y * Real.exp (-y)) * (2 - y) := by ring
          _ = 1 * (2 - y) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ = 2 - y := one_mul _
      rw [hsimp] at hmul
      have hden : 0 < 2 + y := by linarith
      rw [le_div_iff₀ hden]
      nlinarith
    have hmono_rat : 2 * y / (2 + y) ≤ 2 * (2 / ((k : ℝ) + 2)) / (2 + 2 / ((k : ℝ) + 2)) := by
      have hd1 : 0 < 2 + y := by linarith
      have hd2 : 0 < 2 + 2 / ((k : ℝ) + 2) := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith
    have hsimp_rhs : 2 * (2 / ((k : ℝ) + 2)) / (2 + 2 / ((k : ℝ) + 2)) =
        2 / (((k + 1 : ℕ) : ℝ) + 2) := by
      push_cast
      have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    dsimp only [qSeq]
    linarith

private lemma one_sub_ratio_pow_ge_exp {N l : ℕ} (hl : 1 ≤ l) (hlN : l < N)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (-(l : ℝ) * y) ≤ (1 - (l : ℝ) / (N : ℝ) * y) ^ (N - l) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlN_R : (l : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hlN
  have hbase_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - (l : ℝ) / (N : ℝ) * t := by
    intro t ht
    have h1 : (l : ℝ) / (N : ℝ) * t ≤ (l : ℝ) / (N : ℝ) :=
      mul_le_of_le_one_right (by positivity) ht.2
    have h2 : (l : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hlN_R
    linarith
  let h : ℝ → ℝ := fun t => ((N - l : ℕ) : ℝ) * Real.log (1 - (l : ℝ) / (N : ℝ) * t) + (l : ℝ) * t
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h ((l : ℝ) ^ 2 * (1 - t) / ((N : ℝ) - (l : ℝ) * t)) t := by
    intro t ht
    have hbp := hbase_pos t ht
    have hd1 : HasDerivAt (fun u : ℝ => 1 - (l : ℝ) / (N : ℝ) * u) (-((l : ℝ) / (N : ℝ))) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul ((l : ℝ) / (N : ℝ)))
      simpa using h
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - (l : ℝ) / (N : ℝ) * u))
        (-((l : ℝ) / (N : ℝ)) / (1 - (l : ℝ) / (N : ℝ) * t)) t :=
      hd1.log (ne_of_gt hbp)
    have hd3 := (hd2.const_mul ((N - l : ℕ) : ℝ)).add (by simpa using (hasDerivAt_id t).const_mul (l : ℝ))
    convert hd3 using 1
    have hNl : ((N - l : ℕ) : ℝ) = (N : ℝ) - (l : ℝ) := Nat.cast_sub (le_of_lt hlN)
    rw [hNl]
    have hden1 : (N : ℝ) - (l : ℝ) * t ≠ 0 := by
      have : (l : ℝ) * t ≤ (l : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg l) ht.2
      linarith
    have hden2 : 1 - (l : ℝ) / (N : ℝ) * t ≠ 0 := ne_of_gt hbp
    field_simp [ne_of_gt hNpos, hden1, hden2]
    ring
  have hmono : MonotoneOn h (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htIcc := interior_subset ht
        rw [(hh_deriv t htIcc).deriv]
        have hden : 0 < (N : ℝ) - (l : ℝ) * t := by
          have : (l : ℝ) * t ≤ (l : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg l) htIcc.2
          linarith
        have hnum : 0 ≤ (l : ℝ) ^ 2 * (1 - t) := mul_nonneg (sq_nonneg _) (by linarith [htIcc.2])
        exact div_nonneg hnum (le_of_lt hden))
  have hh0 : h 0 = 0 := by simp [h]
  have hhy : 0 ≤ h y := by
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy1⟩ hy0
    linarith
  have hbp := hbase_pos y ⟨hy0, hy1⟩
  have hlog : -(l : ℝ) * y ≤ Real.log ((1 - (l : ℝ) / (N : ℝ) * y) ^ (N - l)) := by
    rw [Real.log_pow]
    dsimp only [h] at hhy
    linarith
  rw [← Real.exp_log (pow_pos hbp _)]
  exact Real.exp_le_exp.mpr hlog

/-- Event that some vertex hits `S` for the first time at step `k`. -/
private def distHits {V : Type*} (f : V → V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ v : V, (∀ i < k, (f^[i]) v ∉ S) ∧ (f^[k]) v ∈ S

/-- Exact conditioning identity for `¬ distHits f S (k + 1)` when `p(S) < 1`. -/
private lemma prob_not_distHits_succ_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : FinProb V) (S : Finset V) (k : ℕ)
    (hpS : ∑ v ∈ S, p.weight v < 1) :
    let pS := ∑ v ∈ S, p.weight v
    let W := {v : V // v ∉ S}
    let pW : FinProb W :=
      { weight := fun w => p.weight w.1 / (1 - pS)
        nonneg := fun w => div_nonneg (p.nonneg w.1) (by linarith)
        sum_one := by
          rw [← Finset.sum_div]
          have hsumW : ∑ w : W, p.weight w.1 = 1 - pS := by
            have h1 : ∑ w : W, p.weight w.1 = ∑ v ∈ Finset.univ \ S, p.weight v := by
              rw [← Finset.sum_subtype (Finset.univ \ S) (fun v => by simp)]
            have hsum := Finset.sum_sdiff (Finset.subset_univ S) (f := p.weight)
            rw [p.sum_one] at hsum
            rw [h1]; linarith
          rw [hsumW, div_self (by linarith)] }
    (inhomMapProb p).prob (fun f => ¬ distHits f S (k + 1)) =
      ∑ T : Finset W, pS ^ T.card * (1 - pS) ^ (Fintype.card W - T.card) *
        (inhomMapProb pW).prob (fun g => ¬ distHits g T k) := by
  classical
  dsimp only
  set pS := ∑ v ∈ S, p.weight v
  let W := {v : V // v ∉ S}
  have h1pS_pos : 0 < 1 - pS := by linarith
  let pW : FinProb W :=
    { weight := fun w => p.weight w.1 / (1 - pS)
      nonneg := fun w => div_nonneg (p.nonneg w.1) (le_of_lt h1pS_pos)
      sum_one := by
        rw [← Finset.sum_div]
        have hsumW : ∑ w : W, p.weight w.1 = 1 - pS := by
          have h1 : ∑ w : W, p.weight w.1 = ∑ v ∈ Finset.univ \ S, p.weight v := by
            rw [← Finset.sum_subtype (Finset.univ \ S) (fun v => by simp)]
          have hsum := Finset.sum_sdiff (Finset.subset_univ S) (f := p.weight)
          rw [p.sum_one] at hsum
          rw [h1]; linarith
        rw [hsumW, div_self (ne_of_gt h1pS_pos)] }
  -- Key deterministic equivalence: for any f : V → V and g : W → W agreeing with f on W \ T
  -- where T = {w : W | f w.1 ∈ S}, distHits f S (k + 1) ↔ distHits g T k.
  have hdet : ∀ (f : V → V) (g : W → W),
      (∀ w : W, f w.1 ∉ S → (g w).1 = f w.1) →
      (distHits f S (k + 1) ↔ distHits g (Finset.univ.filter (fun w : W => f w.1 ∈ S)) k) := by
    intro f g hagree
    let T : Finset W := Finset.univ.filter (fun w : W => f w.1 ∈ S)
    constructor
    · rintro ⟨v, havoid, hhit⟩
      have hmemW : ∀ i ≤ k, (f^[i]) v ∉ S := fun i hi => havoid i (by omega)
      have hiter : ∀ i (hi : i ≤ k), ((g^[i]) ⟨v, hmemW 0 (Nat.zero_le k)⟩).1 = (f^[i]) v := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hprev := ih (by omega)
          have hnotS : f ((g^[i]) ⟨v, hmemW 0 (Nat.zero_le k)⟩).1 ∉ S := by
            rw [hprev, ← Function.iterate_succ_apply' f]
            exact hmemW (i + 1) hi
          rw [hagree _ hnotS, hprev]
      refine ⟨⟨v, hmemW 0 (Nat.zero_le k)⟩, ?_, ?_⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiter i (by omega), ← Function.iterate_succ_apply' f]
        exact havoid (i + 1) (by omega)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiter k le_rfl, ← Function.iterate_succ_apply' f]
        exact hhit
    · rintro ⟨w0, havoid, hhit⟩
      have hiter : ∀ i ≤ k, (f^[i]) w0.1 = ((g^[i]) w0).1 := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
          have hnotT : (g^[i]) w0 ∉ T := havoid i (by omega)
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hnotT
          exact (hagree _ hnotT).symm
      refine ⟨w0.1, ?_, ?_⟩
      · intro i hi
        rw [hiter i (by omega)]
        exact ((g^[i]) w0).2
      · rw [Function.iterate_succ_apply', hiter k le_rfl]
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hhit
        exact hhit
  -- Now prove the exact sum identity by multiplying LHS by 1 = ∑ g_dummy, ...
  -- Specifically, introduce an auxiliary map h : W → W with weight ∏ w ∈ T(f), pW.weight (h w)
  -- and reindex (f, h_on_T) ↔ (T, g : W → W, f_on_T : T → S, f_on_S : S → V).
  -- Even simpler: compute for each fixed T : Finset W the sum over f with hitSet f = T!
  have hbyT : ∀ T : Finset W,
      ∑ f ∈ Finset.univ.filter (fun f : V → V =>
          (Finset.univ.filter (fun w : W => f w.1 ∈ S)) = T ∧ ¬ distHits f S (k + 1)),
        (inhomMapProb p).weight f =
      pS ^ T.card * (1 - pS) ^ (Fintype.card W - T.card) *
        (inhomMapProb pW).prob (fun g => ¬ distHits g T k) := by
    intro T
    -- For each f with hitSet f = T and any g : W → W with g = f on W \ T, ¬ distHits f ↔ ¬ distHits g T k.
    -- Multiply LHS by 1 = ∑ gT : T → W, ∏ w : T, pW.weight (gT w):
    have hsum_gT : ∑ gT : T → W, ∏ w : T, pW.weight (gT w) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one (fun _ _ => pW.sum_one)
    -- Rewrite LHS as a double sum over (f, gT) where hitSet f = T and ¬ distHits g(f, gT) T k
    let mkG (f : V → V) (gT : T → W) (hfT : Finset.univ.filter (fun w : W => f w.1 ∈ S) = T) : W → W :=
      fun w => if hw : w ∈ T then gT ⟨w, hw⟩ else ⟨f w.1, by
        intro hmem
        have : w ∈ Finset.univ.filter (fun w : W => f w.1 ∈ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmem⟩
        rw [hfT] at this; exact hw this⟩
    -- Better: split (V → V) via equivalence (S → V) × (T → S) × ({w : W // w ∉ T} → W)
    -- for those f with hitSet f = T!
    let A := {f : V → V // Finset.univ.filter (fun w : W => f w.1 ∈ S) = T}
    let B := (S → V) × (T → S) × ({w : W // w ∉ T} → W)
    let eAB : A ≃ B :=
      { toFun := fun ⟨f, hfT⟩ =>
          (fun v => f v.1,
           fun w => ⟨f w.1.1, by
             have hw : w.1 ∈ Finset.univ.filter (fun w : W => f w.1 ∈ S) := hfT.symm ▸ w.2
             exact (Finset.mem_filter.mp hw).2⟩,
           fun w => ⟨f w.1.1, by
             intro hmem
             have : w.1 ∈ Finset.univ.filter (fun w : W => f w.1 ∈ S) :=
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
             rw [hfT] at this; exact w.2 this⟩)
        invFun := fun ⟨fS, fT, fO⟩ =>
          ⟨fun v => if hv : v ∈ S then fS ⟨v, hv⟩
                    else if hw : (⟨v, hv⟩ : W) ∈ T then (fT ⟨⟨v, hv⟩, hw⟩).1
                    else (fO ⟨⟨v, hv⟩, hw⟩).1, by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [dif_neg w.2]
            by_cases hw : w ∈ T
            · rw [dif_pos hw]; exact iff_of_true (fT ⟨w, hw⟩).2 hw
            · rw [dif_neg hw]; exact iff_of_false (fO ⟨w, hw⟩).2 hw⟩
        left_inv := fun ⟨f, hfT⟩ => by
          ext v
          by_cases hv : v ∈ S
          · simp [hv]
          · simp only [dif_neg hv]
            by_cases hw : (⟨v, hv⟩ : W) ∈ T <;> simp [hw]
        right_inv := fun ⟨fS, fT, fO⟩ => by
          ext v
          · simp [v.2]
          · simp [v.1.2, v.2]
          · simp [v.1.2, v.2] }
    -- Weight factorization on A via eAB
    have hweight_eAB : ∀ a : A,
        (inhomMapProb p).weight a.1 =
          (∏ v : S, p.weight ((eAB a).1 v)) *
          (∏ w : T, p.weight ((eAB a).2.1 w).1) *
          ((1 - pS) ^ (Fintype.card W - T.card) * ∏ w : {w : W // w ∉ T}, pW.weight ((eAB a).2.2 w)) := by
      intro ⟨f, hfT⟩
      dsimp only [inhomMapProb, FinProb.pi, eAB, Equiv.coe_fn_mk]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : V => v ∈ S)]
      have h1 : ∏ v ∈ Finset.univ.filter (fun v : V => v ∈ S), p.weight (f v) =
          ∏ v : S, p.weight (f v.1) :=
        Finset.prod_subtype (p := fun v : V => v ∈ S) (Finset.univ.filter (fun v : V => v ∈ S))
          (fun v => by simp) (fun v => p.weight (f v))
      have h2 : ∏ v ∈ Finset.univ.filter (fun v : V => v ∉ S), p.weight (f v) =
          ∏ w : W, p.weight (f w.1) :=
        Finset.prod_subtype (p := fun v : V => v ∉ S) (Finset.univ.filter (fun v : V => v ∉ S))
          (fun v => by simp) (fun v => p.weight (f v))
      rw [h1, h2]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : W => w ∈ T)]
      have h3 : ∏ w ∈ Finset.univ.filter (fun w : W => w ∈ T), p.weight (f w.1) =
          ∏ w : T, p.weight (f w.1.1) :=
        Finset.prod_subtype (p := fun w : W => w ∈ T) (Finset.univ.filter (fun w : W => w ∈ T))
          (fun w => by simp) (fun w => p.weight (f w.1))
      have h4 : ∏ w ∈ Finset.univ.filter (fun w : W => w ∉ T), p.weight (f w.1) =
          (1 - pS) ^ (Fintype.card W - T.card) *
            ∏ w : {w : W // w ∉ T}, pW.weight ⟨f w.1.1, by
              intro hmem
              have : w.1 ∈ Finset.univ.filter (fun w : W => f w.1 ∈ S) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
              rw [hfT] at this; exact w.2 this⟩ := by
        rw [Finset.prod_subtype (p := fun w : W => w ∉ T) (Finset.univ.filter (fun w : W => w ∉ T))
          (fun w => by simp) (fun w => p.weight (f w.1))]
        have hcard : Fintype.card {w : W // w ∉ T} = Fintype.card W - T.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
        rw [← hcard, show (1 - pS) ^ Fintype.card {w : W // w ∉ T} = ∏ _w : {w : W // w ∉ T}, (1 - pS) by simp,
            ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro w _
        dsimp only [pW]
        field_simp [ne_of_gt h1pS_pos]
      rw [h3, h4]; ring
    -- Split (W → W) via equivalence (T → W) × ({w : W // w ∉ T} → W)
    let eG : (W → W) ≃ (T → W) × ({w : W // w ∉ T} → W) :=
      { toFun := fun g => (fun w => g w.1, fun w => g w.1)
        invFun := fun ⟨gT, gO⟩ w => if hw : w ∈ T then gT ⟨w, hw⟩ else gO ⟨w, hw⟩
        left_inv := fun g => by ext w; by_cases hw : w ∈ T <;> simp [hw]
        right_inv := fun ⟨gT, gO⟩ => by ext w <;> simp [w.2] }
    have hweight_eG : ∀ g : W → W,
        (inhomMapProb pW).weight g =
          (∏ w : T, pW.weight ((eG g).1 w)) * (∏ w : {w : W // w ∉ T}, pW.weight ((eG g).2 w)) := by
      intro g
      dsimp only [inhomMapProb, FinProb.pi, eG, Equiv.coe_fn_mk]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : W => w ∈ T)]
      congr 1
      · exact Finset.prod_subtype (p := fun w : W => w ∈ T) (Finset.univ.filter (fun w : W => w ∈ T))
          (fun w => by simp) (fun w => pW.weight (g w))
      · exact Finset.prod_subtype (p := fun w : W => w ∉ T) (Finset.univ.filter (fun w : W => w ∉ T))
          (fun w => by simp) (fun w => pW.weight (g w))
    -- distHits g T k depends ONLY on (eG g).2 (i.e. g|_{W \ T})!
    have hdist_indep : ∀ (a : A) (g : W → W), (eAB a).2.2 = (eG g).2 →
        (distHits a.1 S (k + 1) ↔ distHits g T k) := by
      intro ⟨f, hfT⟩ g hEq
      have hagree : ∀ w : W, f w.1 ∉ S → (g w).1 = f w.1 := by
        intro w hw
        have hwT : w ∉ T := by
          rw [← hfT, Finset.mem_filter]; intro h; exact hw h.2
        have h := congrFun hEq ⟨w, hwT⟩
        exact congrArg Subtype.val h.symm
      simpa [hfT] using hdet f g hagree
    -- Rewrite LHS as sum over A, transport via eAB, factor out fS and fT
    have hLHS : ∑ f ∈ Finset.univ.filter (fun f : V → V =>
          (Finset.univ.filter (fun w : W => f w.1 ∈ S)) = T ∧ ¬ distHits f S (k + 1)),
        (inhomMapProb p).weight f =
        ∑ a : A, if ¬ distHits a.1 S (k + 1) then (inhomMapProb p).weight a.1 else 0 := by
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun (a : A) _ => a.1)
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, (Finset.mem_filter.mp ha).2⟩
      · intro a₁ _ a₂ _ hEq; exact Subtype.ext hEq
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hfT, hnd⟩
        exact ⟨⟨f, hfT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, rfl⟩
      · intro _ _; rfl
    rw [hLHS]
    -- Transport LHS from A to B via eAB.symm
    rw [← Equiv.sum_comp eAB.symm]
    -- Now compute LHS over B = (S → V) × (T → S) × ({w : W // w ∉ T} → W)
    have hex_gT : Nonempty (T → W) := by
      by_cases hTne : T.Nonempty
      · exact ⟨fun _ => hTne.choose⟩
      · exact ⟨fun w => False.elim (hTne ⟨w.1, w.2⟩)⟩
    rcases hex_gT with ⟨gT0⟩
    have hsum_fS : ∑ fS : S → V, ∏ v : S, p.weight (fS v) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : S) (v : V) => p.weight v)]
      exact Finset.prod_eq_one (fun _ _ => p.sum_one)
    have hsum_fT : ∑ fT : T → S, ∏ w : T, p.weight (fT w).1 = pS ^ T.card := by
      rw [← Fintype.prod_sum (fun (_ : T) (s : S) => p.weight s.1)]
      have hinner : ∀ _w : T, ∑ s : S, p.weight s.1 = pS := by
        intro _
        exact (Finset.sum_subtype S (fun v => by rfl) (fun v => p.weight v)).symm
      rw [Finset.prod_congr rfl (fun w _ => hinner w)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hRHS_prob' : (inhomMapProb pW).prob (fun g => ¬ distHits g T k) =
        ∑ fO : {w : W // w ∉ T} → W,
          (if ¬ distHits (eG.symm (gT0, fO)) T k then (1 : ℝ) else 0) *
            ∏ w : {w : W // w ∉ T}, pW.weight (fO w) := by
      unfold FinProb.prob
      rw [Finset.sum_filter, ← Equiv.sum_comp eG.symm, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro fO _
      have hsame_g : ∀ gT : T → W,
          (distHits (eG.symm (gT, fO)) T k ↔ distHits (eG.symm (gT0, fO)) T k) := by
        intro gT
        have hstep : ∀ (g₁ g₂ : W → W), (∀ w : W, w ∉ T → g₁ w = g₂ w) →
            (distHits g₁ T k ↔ distHits g₂ T k) := by
          intro g₁ g₂ h12
          have hiter : ∀ (w : W) (j : ℕ), (∀ i < j, (g₁^[i]) w ∉ T) → (g₁^[j]) w = (g₂^[j]) w := by
            intro w j hj
            induction j with
            | zero => rfl
            | succ j ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              have hp := ih (fun i hi => hj i (Nat.lt_succ_of_lt hi))
              rw [← hp]; exact h12 _ (hj j (Nat.lt_succ_self j))
          constructor <;> rintro ⟨w, hav, hhit⟩
          · refine ⟨w, fun i hi => ?_, ?_⟩
            · rw [← hiter w i (fun t ht => hav t (lt_trans ht hi))]; exact hav i hi
            · rw [← hiter w k hav]; exact hhit
          · have h21 : ∀ w : W, w ∉ T → g₂ w = g₁ w := fun w hw => (h12 w hw).symm
            have hiter2 : ∀ (w : W) (j : ℕ), (∀ i < j, (g₂^[i]) w ∉ T) → (g₂^[j]) w = (g₁^[j]) w := by
              intro w j hj
              induction j with
              | zero => rfl
              | succ j ih =>
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                have hp := ih (fun i hi => hj i (Nat.lt_succ_of_lt hi))
                rw [← hp]; exact h21 _ (hj j (Nat.lt_succ_self j))
            refine ⟨w, fun i hi => ?_, ?_⟩
            · rw [← hiter2 w i (fun t ht => hav t (lt_trans ht hi))]; exact hav i hi
            · rw [← hiter2 w k hav]; exact hhit
        apply hstep; intro w hw; simp [eG, hw]
      have hterm : ∀ gT : T → W,
          (if ¬ distHits (eG.symm (gT, fO)) T k then (inhomMapProb pW).weight (eG.symm (gT, fO)) else 0) =
            (∏ w : T, pW.weight (gT w)) *
              ((if ¬ distHits (eG.symm (gT0, fO)) T k then (1 : ℝ) else 0) *
                ∏ w : {w : W // w ∉ T}, pW.weight (fO w)) := by
        intro gT
        rw [hweight_eG, eG.apply_symm_apply]; dsimp only; rw [hsame_g gT]
        split_ifs <;> ring
      trans ∑ gT : T → W,
          (∏ w : T, pW.weight (gT w)) *
            ((if ¬ distHits (eG.symm (gT0, fO)) T k then (1 : ℝ) else 0) *
              ∏ w : {w : W // w ∉ T}, pW.weight (fO w))
      · exact Finset.sum_congr rfl (fun gT _ => by convert hterm gT)
      · rw [← Finset.sum_mul, hsum_gT, one_mul]
    rw [hRHS_prob']
    rw [Fintype.sum_prod_type]
    have hB_term : ∀ (fS : S → V) (fT : T → S) (fO : {w : W // w ∉ T} → W),
        (if ¬ distHits (eAB.symm (fS, fT, fO)).1 S (k + 1)
         then (inhomMapProb p).weight (eAB.symm (fS, fT, fO)).1 else 0) =
        (∏ v : S, p.weight (fS v)) * (∏ w : T, p.weight (fT w).1) *
          ((1 - pS) ^ (Fintype.card W - T.card) *
            ((if ¬ distHits (eG.symm (gT0, fO)) T k then (1 : ℝ) else 0) *
              ∏ w : {w : W // w ∉ T}, pW.weight (fO w))) := by
      intro fS fT fO
      rw [hweight_eAB, eAB.apply_symm_apply]
      have hiff := hdist_indep (eAB.symm (fS, fT, fO)) (eG.symm (gT0, fO))
        (by rw [eAB.apply_symm_apply, eG.apply_symm_apply])
      rw [hiff]
      split_ifs <;> ring
    calc ∑ fS : S → V, ∑ p2 : (T → S) × ({w : W // w ∉ T} → W),
            (if ¬ distHits (eAB.symm (fS, p2)).1 S (k + 1)
             then (inhomMapProb p).weight (eAB.symm (fS, p2)).1 else 0)
        = ∑ fS : S → V, ∑ fT : T → S, ∑ fO : {w : W // w ∉ T} → W,
            (∏ v : S, p.weight (fS v)) * (∏ w : T, p.weight (fT w).1) *
              ((1 - pS) ^ (Fintype.card W - T.card) *
                ((if ¬ distHits (eG.symm (gT0, fO)) T k then (1 : ℝ) else 0) *
                  ∏ w : {w : W // w ∉ T}, pW.weight (fO w))) := by
          apply Finset.sum_congr rfl; intro fS _
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro fT _
          apply Finset.sum_congr rfl; intro fO _
          exact hB_term fS fT fO
      _ = (∑ fS : S → V, ∏ v : S, p.weight (fS v)) *
          ((∑ fT : T → S, ∏ w : T, p.weight (fT w).1) *
            ((1 - pS) ^ (Fintype.card W - T.card) *
              ∑ fO : {w : W // w ∉ T} → W,
                (if ¬ distHits (eG.symm (gT0, fO)) T k then (1 : ℝ) else 0) *
                  ∏ w : {w : W // w ∉ T}, pW.weight (fO w))) := by
          have h1 : ∀ (fS : S → V) (fT : T → S),
              ∑ fO : {w : W // w ∉ T} → W,
                (∏ v : S, p.weight (fS v)) * (∏ w : T, p.weight (fT w).1) *
                  ((1 - pS) ^ (Fintype.card W - T.card) *
                    ((if ¬ distHits (eG.symm (gT0, fO)) T k then (1 : ℝ) else 0) *
                      ∏ w : {w : W // w ∉ T}, pW.weight (fO w))) =
              (∏ v : S, p.weight (fS v)) * (∏ w : T, p.weight (fT w).1) *
                ((1 - pS) ^ (Fintype.card W - T.card) *
                  ∑ fO : {w : W // w ∉ T} → W,
                    (if ¬ distHits (eG.symm (gT0, fO)) T k then (1 : ℝ) else 0) *
                      ∏ w : {w : W // w ∉ T}, pW.weight (fO w)) := by
            intro fS fT
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [← Finset.sum_mul]
          ring
      _ = pS ^ T.card * (1 - pS) ^ (Fintype.card W - T.card) *
            ∑ fO : {w : W // w ∉ T} → W,
              (if ¬ distHits (eG.symm (gT0, fO)) T k then (1 : ℝ) else 0) *
                ∏ w : {w : W // w ∉ T}, pW.weight (fO w) := by
          rw [hsum_fS, hsum_fT]; ring
  -- Sum hbyT over all T : Finset W
  unfold FinProb.prob
  trans ∑ ω ∈ Finset.univ.biUnion (fun T : Finset W =>
      Finset.univ.filter (fun f : V → V =>
        (Finset.univ.filter (fun w : W => f w.1 ∈ S)) = T ∧ ¬ distHits f S (k + 1))),
      (inhomMapProb p).weight ω
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  · rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl (fun T _ => hbyT T)
    · intro T₁ _ T₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro f h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

/-- Inductive lower bound on the average probability that no vertex is at distance `k` from `S`. -/
private lemma avg_prob_not_distHits_ge (k : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (p : FinProb V) (l : ℕ),
      1 ≤ l → l ≤ Fintype.card V →
      (((Fintype.card V).choose l : ℝ)) * (qSeq k) ^ l ≤
        ∑ S ∈ Finset.univ.powersetCard l,
          (inhomMapProb p).prob (fun f => ¬ distHits f S k) := by
  induction k with
  | zero =>
    intro V _ _ p l hl _
    have hq0 : (qSeq 0) ^ l = 0 := by simp [qSeq, zero_pow (by omega : l ≠ 0)]
    rw [hq0, mul_zero]
    exact Finset.sum_nonneg (fun S _ => FinProb.prob_nonneg _ _)
  | succ k ih =>
    intro V _ _ p l hl hlN
    set N := Fintype.card V
    by_cases hl_eq : l = N
    · subst hl_eq
      have hcard : Finset.univ.powersetCard N = {(Finset.univ : Finset V)} := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Finset.eq_univ_of_card S h, fun h => h ▸ Finset.card_univ⟩
      rw [hcard, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul]
      have hprob1 : (inhomMapProb p).prob (fun f => ¬ distHits f Finset.univ (k + 1)) = 1 := by
        have hall : ∀ f : V → V, ¬ distHits f Finset.univ (k + 1) := by
          rintro f ⟨v, hav, _⟩
          exact hav 0 (Nat.zero_lt_succ k) (Finset.mem_univ v)
        unfold FinProb.prob
        trans ∑ ω ∈ Finset.univ, (inhomMapProb p).weight ω
        · apply Finset.sum_congr _ (fun _ _ => rfl)
          ext f; simp [hall f]
        · exact (inhomMapProb p).sum_one
      rw [hprob1]
      exact pow_le_one₀ (qSeq_mem_Icc (k + 1)).1 (qSeq_mem_Icc (k + 1)).2
    · have hlN_lt : l < N := lt_of_le_of_ne hlN hl_eq
      -- Step 1: For every S of size l, prob(¬ distHits f S (k+1)) ≥ (1 - p(S) * (1 - q_k))^(N - l)
      have hS_bound : ∀ S ∈ Finset.univ.powersetCard l,
          (1 - (∑ v ∈ S, p.weight v) * (1 - qSeq k)) ^ (N - l) ≤
            (inhomMapProb p).prob (fun f => ¬ distHits f S (k + 1)) := by
        intro S hS
        have hScard : S.card = l := (Finset.mem_powersetCard.mp hS).2
        set pS := ∑ v ∈ S, p.weight v
        have hpS_le1 : pS ≤ 1 := by
          calc pS ≤ ∑ v ∈ Finset.univ, p.weight v :=
                Finset.sum_le_univ_sum_of_nonneg (fun v => p.nonneg v)
            _ = 1 := p.sum_one
        by_cases hpS1 : pS = 1
        · rw [hpS1, one_mul]
          have hsub_eq : 1 - (1 - qSeq k) = qSeq k := by ring
          rw [hsub_eq]
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : (qSeq 0) ^ (N - l) = 0 := by simp [qSeq, zero_pow (by omega : N - l ≠ 0)]
            rw [h0]; exact FinProb.prob_nonneg _ _
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have hp_zero_out : ∀ v ∉ S, p.weight v = 0 := by
              have hsum_out : ∑ v ∈ Finset.univ \ S, p.weight v = 0 := by
                have h := Finset.sum_sdiff (Finset.subset_univ S) (f := p.weight)
                rw [p.sum_one] at h
                linarith
              intro v hv
              exact (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => p.nonneg u)).mp hsum_out v
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
            have hprob1 : (inhomMapProb p).prob (fun f => ¬ distHits f S (k + 1)) = 1 := by
              unfold FinProb.prob
              classical
              rw [← (inhomMapProb p).sum_one]
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl; intro f _
              by_cases h : ¬ distHits f S (k + 1)
              · rw [if_pos h]
              · rw [if_neg h]
                push Not at h
                rcases h with ⟨v, hav, _⟩
                have hf1 : f v ∉ S := hav 1 (by omega)
                symm
                dsimp only [inhomMapProb, FinProb.pi]
                exact Finset.prod_eq_zero (Finset.mem_univ v) (hp_zero_out (f v) hf1)
            rw [hprob1]
            exact pow_le_one₀ (qSeq_mem_Icc k).1 (qSeq_mem_Icc k).2
        · have hpS_lt1 : pS < 1 := lt_of_le_of_ne hpS_le1 hpS1
          rw [prob_not_distHits_succ_eq p S k hpS_lt1]
          let W := {v : V // v ∉ S}
          have hcardW : Fintype.card W = N - l := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
          have hpS0 : 0 ≤ pS := Finset.sum_nonneg (fun v _ => p.nonneg v)
          -- Group T : Finset W by m = T.card ∈ Finset.range (Fintype.card W + 1)
          have hpartT : (Finset.univ : Finset (Finset W)) =
              (Finset.range (Fintype.card W + 1)).biUnion (fun m => Finset.univ.powersetCard m) := by
            ext T
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
              Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
            exact ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ T), rfl⟩
          rw [hpartT, Finset.sum_biUnion]
          · have hbinom : (1 - pS * (1 - qSeq k)) ^ (N - l) =
                ∑ m ∈ Finset.range (Fintype.card W + 1),
                  pS ^ m * (1 - pS) ^ (Fintype.card W - m) *
                    (((Fintype.card W).choose m : ℝ) * (qSeq k) ^ m) := by
              rw [hcardW]
              have hbase : 1 - pS * (1 - qSeq k) = pS * qSeq k + (1 - pS) := by ring
              rw [hbase, add_pow]
              apply Finset.sum_congr rfl; intro m _
              rw [mul_pow]; ring
            rw [hbinom]
            apply Finset.sum_le_sum
            intro m hm
            have hm_le : m ≤ Fintype.card W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hconst : ∀ (qW : FinProb W), ∑ T ∈ Finset.univ.powersetCard m,
                pS ^ T.card * (1 - pS) ^ (Fintype.card W - T.card) *
                  (inhomMapProb qW).prob (fun g => ¬ distHits g T k) =
                pS ^ m * (1 - pS) ^ (Fintype.card W - m) *
                  ∑ T ∈ Finset.univ.powersetCard m,
                    (inhomMapProb qW).prob (fun g => ¬ distHits g T k) := by
              intro qW
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro T hT
              rw [(Finset.mem_powersetCard.mp hT).2]
            rw [hconst]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            by_cases hm0 : m = 0
            · subst hm0
              simp only [Finset.powersetCard_zero, Finset.sum_singleton, Nat.choose_zero_right,
                Nat.cast_one, pow_zero, mul_one]
              have hall : ∀ g : W → W, ¬ distHits g ∅ k := by
                rintro g ⟨_, _, hhit⟩; exact Finset.notMem_empty _ hhit
              have hprob_one : ∀ (qW : FinProb W),
                  (inhomMapProb qW).prob (fun g => ¬ distHits g ∅ k) = 1 := by
                intro qW
                unfold FinProb.prob
                trans ∑ ω ∈ Finset.univ, (inhomMapProb qW).weight ω
                · apply Finset.sum_congr _ (fun _ _ => rfl)
                  ext g; simp [hall g]
                · exact FinProb.sum_one _
              rw [hprob_one]
            · exact ih _ m (Nat.one_le_iff_ne_zero.mpr hm0) hm_le
          · intro m₁ _ m₂ _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]; intro T h1 h2
            exact hne (((Finset.mem_powersetCard.mp h1).2).symm.trans (Finset.mem_powersetCard.mp h2).2)
      -- Step 2: Average over S ∈ powersetCard l using Jensen on u ↦ (1 - u * y_k)^(N - l)
      set yk := 1 - qSeq k
      have hyk0 : 0 ≤ yk := by linarith [(qSeq_mem_Icc k).2]
      have hyk1 : yk ≤ 1 := by linarith [(qSeq_mem_Icc k).1]
      have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u => (1 - u * yk) ^ (N - l)) := by
        have hpow : ∀ m : ℕ, ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ m) := by
          intro m
          induction m with
          | zero =>
            refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
            simp [smul_eq_mul]; linarith
          | succ m ihm =>
            refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
            simp only [smul_eq_mul]
            have hx0 : 0 ≤ x := hx
            have hy0 : 0 ≤ y := hy
            have hlin_nonneg : 0 ≤ a * x + b * y := by positivity
            have hih := ihm.2 hx hy ha hb hab
            simp only [smul_eq_mul] at hih
            have h1 : (a * x + b * y) ^ (m + 1) ≤ (a * x + b * y) * (a * x ^ m + b * y ^ m) := by
              rw [pow_succ']
              exact mul_le_mul_of_nonneg_left hih hlin_nonneg
            have hcheb : 0 ≤ (x - y) * (x ^ m - y ^ m) := by
              rcases le_total x y with hxy | hyx
              · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (pow_le_pow_left₀ hx0 hxy m))
              · exact mul_nonneg (by linarith) (sub_nonneg.mpr (pow_le_pow_left₀ hy0 hyx m))
            have hident : a * x ^ (m + 1) + b * y ^ (m + 1) - (a * x + b * y) * (a * x ^ m + b * y ^ m) =
                a * b * ((x - y) * (x ^ m - y ^ m)) := by
              have h2 : a * x ^ (m + 1) + b * y ^ (m + 1) =
                  (a + b) * (a * x ^ (m + 1) + b * y ^ (m + 1)) := by rw [hab, one_mul]
              rw [h2, pow_succ', pow_succ']; ring
            have h2 : 0 ≤ a * b * ((x - y) * (x ^ m - y ^ m)) :=
              mul_nonneg (mul_nonneg ha hb) hcheb
            linarith
        refine ⟨convex_Icc 0 1, ?_⟩
        intro u hu v hv a b ha hb hab
        have hu' : 0 ≤ 1 - u * yk := by nlinarith [hu.1, hu.2]
        have hv' : 0 ≤ 1 - v * yk := by nlinarith [hv.1, hv.2]
        have hlin : 1 - (a * u + b * v) * yk = a * (1 - u * yk) + b * (1 - v * yk) := by
          calc 1 - (a * u + b * v) * yk
              = (a + b) - (a * u + b * v) * yk := by rw [hab]
            _ = a * (1 - u * yk) + b * (1 - v * yk) := by ring
        simpa [smul_eq_mul, hlin] using (hpow (N - l)).2 hu' hv' ha hb hab
      have hchoose_pos : (0 : ℝ) < (N.choose l : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hlN)
      have hsum_w : ∑ _S ∈ (Finset.univ : Finset V).powersetCard l, (N.choose l : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
        exact mul_inv_cancel₀ (ne_of_gt hchoose_pos)
      have havg_pS : ∑ S ∈ Finset.univ.powersetCard l,
          (N.choose l : ℝ)⁻¹ * (∑ v ∈ S, p.weight v) = (l : ℝ) / (N : ℝ) := by
        rw [← Finset.mul_sum]
        have hdouble : ∑ S ∈ Finset.univ.powersetCard l, ∑ v ∈ S, p.weight v =
            ((N - 1).choose (l - 1) : ℝ) * ∑ v : V, p.weight v := by
          have h1 : ∑ S ∈ Finset.univ.powersetCard l, ∑ v ∈ S, p.weight v =
              ∑ v : V, ∑ S ∈ (Finset.univ.powersetCard l).filter (fun S => v ∈ S), p.weight v := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro S _
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [h1, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcnt : ((Finset.univ.powersetCard l).filter (fun S => v ∈ S)).card =
              (N - 1).choose (l - 1) := by
            have hbij : (Finset.univ.powersetCard l).filter (fun S => v ∈ S) =
                ((Finset.univ.erase v).powersetCard (l - 1)).image (insert v) := by
              ext S
              simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
                Finset.mem_image]
              constructor
              · rintro ⟨hScard, hvS⟩
                refine ⟨S.erase v, ⟨?_, ?_⟩, Finset.insert_erase hvS⟩
                · intro u hu; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, Finset.mem_univ u⟩
                · rw [Finset.card_erase_of_mem hvS, hScard]
              · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
                have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
                exact ⟨by rw [Finset.card_insert_of_notMem hvT, hTcard]; omega, Finset.mem_insert_self v T⟩
            rw [hbij, Finset.card_image_of_injOn]
            · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
            · intro T₁ h1 T₂ h2 hEq
              have hv1 : v ∉ T₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h1).1 h)).1 rfl
              have hv2 : v ∉ T₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h2).1 h)).1 rfl
              have := congrArg (fun s => s.erase v) hEq
              simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
          exact_mod_cast hcnt
        rw [hdouble, p.sum_one, mul_one]
        have hchoose_id : (N.choose l : ℝ) * (l : ℝ) = (N : ℝ) * ((N - 1).choose (l - 1) : ℝ) := by
          have h1 := Nat.add_one_mul_choose_eq (N - 1) (l - 1)
          have hN1 : N - 1 + 1 = N := by omega
          have hl1 : l - 1 + 1 = l := by omega
          rw [hN1, hl1] at h1
          have h2 : (N.choose l * l : ℕ) = (N * (N - 1).choose (l - 1) : ℕ) := by linarith
          exact_mod_cast h2
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        field_simp [ne_of_gt hchoose_pos, ne_of_gt hNpos]
        linarith
      have hjensen := hconv.map_sum_le (t := Finset.univ.powersetCard l)
        (w := fun _ => (N.choose l : ℝ)⁻¹) (p := fun S => ∑ v ∈ S, p.weight v)
        (fun _ _ => by positivity) hsum_w
        (fun S _ => ⟨Finset.sum_nonneg (fun v _ => p.nonneg v), by
          calc ∑ v ∈ S, p.weight v ≤ ∑ v ∈ Finset.univ, p.weight v :=
                Finset.sum_le_univ_sum_of_nonneg (fun v => p.nonneg v)
            _ = 1 := p.sum_one⟩)
      simp only [smul_eq_mul] at hjensen
      rw [havg_pS] at hjensen
      have hexp_le := one_sub_ratio_pow_ge_exp hl hlN_lt hyk0 hyk1
      have hq_pow : (qSeq (k + 1)) ^ l = Real.exp (-(l : ℝ) * yk) := by
        dsimp only [qSeq, yk]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hq_pow]
      have hsum_ge : Real.exp (-(l : ℝ) * yk) ≤
          (N.choose l : ℝ)⁻¹ * ∑ S ∈ Finset.univ.powersetCard l,
            (inhomMapProb p).prob (fun f => ¬ distHits f S (k + 1)) := by
        calc Real.exp (-(l : ℝ) * yk)
            ≤ (1 - (l : ℝ) / (N : ℝ) * yk) ^ (N - l) := hexp_le
          _ ≤ ∑ S ∈ Finset.univ.powersetCard l,
                (N.choose l : ℝ)⁻¹ * (1 - (∑ v ∈ S, p.weight v) * yk) ^ (N - l) := hjensen
          _ ≤ ∑ S ∈ Finset.univ.powersetCard l,
                (N.choose l : ℝ)⁻¹ * (inhomMapProb p).prob (fun f => ¬ distHits f S (k + 1)) :=
              Finset.sum_le_sum (fun S hS => mul_le_mul_of_nonneg_left (hS_bound S hS) (by positivity))
          _ = (N.choose l : ℝ)⁻¹ * ∑ S ∈ Finset.univ.powersetCard l,
                (inhomMapProb p).prob (fun f => ¬ distHits f S (k + 1)) := (Finset.mul_sum _ _ _).symm
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hchoose_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hchoose_pos), one_mul] at hmul

/-- Lemma 3.1(1): For every finite set `V` of size `N ≥ 1`, probability law `p`, and `k ≥ 0`,
`E[|f^k(V)|] ≤ 3 √N + 2N / (k + 2)`. -/
theorem expect_card_iterImage_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : FinProb V) (k : ℕ) :
    (inhomMapProb p).expect (fun f => ((iterImage f k).card : ℝ)) ≤
      3 * Real.sqrt (Fintype.card V : ℝ) +
        2 * (Fintype.card V : ℝ) / ((k : ℝ) + 2) := by
  classical
  by_cases hN0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hN0
    have hZ0 : ∀ f : V → V, ((iterImage f k).card : ℝ) = 0 := by
      intro f
      have hemp : iterImage f k = ∅ := by ext v; exact False.elim (IsEmpty.false v)
      rw [hemp]; simp
    rw [show (fun f => ((iterImage f k).card : ℝ)) = fun _ => (0 : ℝ) from funext hZ0,
        FinProb.expect_const, hN0]
    simp
  · have hN1 : 1 ≤ Fintype.card V := Nat.one_le_iff_ne_zero.mpr hN0
    -- Split iterImage f k into cyclicVertices f and non-cyclic vertices
    have hsplit : ∀ f : V → V,
        ((iterImage f k).card : ℝ) ≤
          ((cyclicVertices f).card : ℝ) +
            ∑ x : V, if distHits f {x} k then (1 : ℝ) else 0 := by
      intro f
      have hsub : iterImage f k \ cyclicVertices f ⊆ Finset.univ.filter (fun x => distHits f {x} k) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases Finset.mem_image.mp hx.1 with ⟨v, _, hvx⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, v, ?_, by simp [hvx]⟩
        intro i hi hmem
        have hfi : (f^[i]) v = x := Finset.mem_singleton.mp hmem
        apply hx.2
        simp only [cyclicVertices, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨k - i, by omega, ?_⟩
        calc (f^[k - i]) x = (f^[k - i]) ((f^[i]) v) := by rw [hfi]
          _ = (f^[k]) v := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hi)]
          _ = x := hvx
      have hcard_le : (iterImage f k).card ≤
          (cyclicVertices f).card + (Finset.univ.filter (fun x => distHits f {x} k)).card := by
        have h1 : (iterImage f k).card ≤ (cyclicVertices f).card + (iterImage f k \ cyclicVertices f).card := by
          have := Finset.card_le_card (show iterImage f k ⊆ cyclicVertices f ∪ (iterImage f k \ cyclicVertices f) by
            intro x hx; by_cases hc : x ∈ cyclicVertices f
            · exact Finset.mem_union_left _ hc
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hc⟩))
          exact le_trans this (Finset.card_union_le _ _)
        exact le_trans h1 (Nat.add_le_add_left (Finset.card_le_card hsub) _)
      have hsum_eq : ((Finset.univ.filter (fun x => distHits f {x} k)).card : ℝ) =
          ∑ x : V, if distHits f {x} k then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]; simp
      rw [← hsum_eq]
      exact_mod_cast hcard_le
    have hcyc : (inhomMapProb p).expect (fun f => ((cyclicVertices f).card : ℝ)) ≤
        3 * Real.sqrt (Fintype.card V : ℝ) := by
      rw [expect_card_cyclicVertices_eq p]
      exact le_trans (cyclic_poly_le_uniform p) (uniform_cyclic_sum_le_three_sqrt (Fintype.card V))
    have hnoncyc : (inhomMapProb p).expect (fun f => ∑ x : V, if distHits f {x} k then (1 : ℝ) else 0) ≤
        2 * (Fintype.card V : ℝ) / ((k : ℝ) + 2) := by
      rw [FinProb.expect_sum]
      have havg := avg_prob_not_distHits_ge k p 1 le_rfl hN1
      rw [Nat.choose_one_right, pow_one] at havg
      have hpow1 : Finset.univ.powersetCard 1 = Finset.univ.image (fun x : V => ({x} : Finset V)) := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image,
          Finset.mem_univ, Finset.card_eq_one]
        exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩
      rw [hpow1, Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)] at havg
      have hcompl : ∀ x : V,
          (inhomMapProb p).expect (fun f => if distHits f {x} k then (1 : ℝ) else 0) =
            1 - (inhomMapProb p).prob (fun f => ¬ distHits f {x} k) := by
        intro x
        rw [FinProb.prob_not, FinProb.prob_eq_expect_indicator]
        ring
      simp_rw [hcompl]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hle1 : (Fintype.card V : ℝ) - ∑ x : V, (inhomMapProb p).prob (fun f => ¬ distHits f {x} k) ≤
          (Fintype.card V : ℝ) * (1 - qSeq k) := by linarith
      have hle2 := mul_le_mul_of_nonneg_left (one_sub_qSeq_le k) (Nat.cast_nonneg (Fintype.card V))
      calc (Fintype.card V : ℝ) - ∑ x : V, (inhomMapProb p).prob (fun f => ¬ distHits f {x} k)
          ≤ (Fintype.card V : ℝ) * (1 - qSeq k) := hle1
        _ ≤ (Fintype.card V : ℝ) * (2 / ((k : ℝ) + 2)) := hle2
        _ = 2 * (Fintype.card V : ℝ) / ((k : ℝ) + 2) := by ring
    calc (inhomMapProb p).expect (fun f => ((iterImage f k).card : ℝ))
        ≤ (inhomMapProb p).expect (fun f =>
            ((cyclicVertices f).card : ℝ) + ∑ x : V, if distHits f {x} k then (1 : ℝ) else 0) :=
          FinProb.expect_mono _ hsplit
      _ = (inhomMapProb p).expect (fun f => ((cyclicVertices f).card : ℝ)) +
          (inhomMapProb p).expect (fun f => ∑ x : V, if distHits f {x} k then (1 : ℝ) else 0) :=
          FinProb.expect_add _ _ _
      _ ≤ 3 * Real.sqrt (Fintype.card V : ℝ) + 2 * (Fintype.card V : ℝ) / ((k : ℝ) + 2) :=
          add_le_add hcyc hnoncyc

/-- Lemma 3.1(2): Local perturbation bound for `|f^k(V)|` under single-vertex change at `x`. -/
theorem card_iterImage_perturbation {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (hk : 1 ≤ k) (x : V) :
    ∃ R : (V → V) → ℕ,
      (∀ f f' : V → V, (∀ y, y ≠ x → f y = f' y) → R f = R f') ∧
      (∀ f : V → V, 1 ≤ R f ∧ R f ≤ k) ∧
      (∀ f : V → V, ∀ r : ℕ, 1 ≤ r → r ≤ k → r ≤ R f → x ∈ iterImage f (r - 1)) ∧
      (∀ f f' : V → V, (∀ y, y ≠ x → f y = f' y) →
        |((iterImage f k).card : ℝ) - ((iterImage f' k).card : ℝ)| ≤ (R f : ℝ)) := by
  let hitTimes : (V → V) → Finset ℕ := fun f =>
    (Finset.range k).filter (fun j => ∃ v : V, (∀ i < j, (f^[i]) v ≠ x) ∧ (f^[j]) v = x)
  have hiter_eq : ∀ (f f' : V → V), (∀ y, y ≠ x → f y = f' y) →
      ∀ (v : V) (j : ℕ), (∀ i < j, (f^[i]) v ≠ x) → (f^[j]) v = (f'^[j]) v := by
    intro f f' hagree v j havoid
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hj : (f^[j]) v ≠ x := havoid j (Nat.lt_succ_self j)
      have hprev : (f^[j]) v = (f'^[j]) v := ih (fun i hi => havoid i (Nat.lt_succ_of_lt hi))
      rw [← hprev]
      exact hagree _ hj
  have hhit_eq : ∀ (f f' : V → V), (∀ y, y ≠ x → f y = f' y) → hitTimes f = hitTimes f' := by
    intro f f' hagree
    ext j
    simp only [hitTimes, Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨hjk, v, havoid, hhit⟩
    · refine ⟨hjk, v, ?_, ?_⟩
      · intro i hi
        rw [← hiter_eq f f' hagree v i (fun t ht => havoid t (lt_trans ht hi))]
        exact havoid i hi
      · rw [← hiter_eq f f' hagree v j havoid]
        exact hhit
    · have hagree' : ∀ y, y ≠ x → f' y = f y := fun y hy => (hagree y hy).symm
      refine ⟨hjk, v, ?_, ?_⟩
      · intro i hi
        rw [← hiter_eq f' f hagree' v i (fun t ht => havoid t (lt_trans ht hi))]
        exact havoid i hi
      · rw [← hiter_eq f' f hagree' v j havoid]
        exact hhit
  have hzero_mem : ∀ f : V → V, 0 ∈ hitTimes f := by
    intro f
    simp only [hitTimes, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, x, fun i hi => by omega, rfl⟩
  have hdown : ∀ (f : V → V) {j s : ℕ}, j ∈ hitTimes f → s ≤ j → s ∈ hitTimes f := by
    intro f j s hj hsj
    simp only [hitTimes, Finset.mem_filter, Finset.mem_range] at hj ⊢
    rcases hj with ⟨hjk, v, havoid, hhit⟩
    refine ⟨lt_of_le_of_lt hsj hjk, (f^[j - s]) v, ?_, ?_⟩
    · intro i hi
      rw [← Function.iterate_add_apply]
      exact havoid (i + (j - s)) (by omega)
    · rw [← Function.iterate_add_apply, Nat.add_sub_of_le hsj]
      exact hhit
  have hhit_eq_range : ∀ f : V → V, hitTimes f = Finset.range (hitTimes f).card := by
    intro f
    ext s
    rw [Finset.mem_range]
    constructor
    · intro hs
      have hsub : Finset.range (s + 1) ⊆ hitTimes f := by
        intro t ht
        rw [Finset.mem_range] at ht
        exact hdown f hs (by omega)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range] at hle
      omega
    · intro hs
      by_contra hnot
      have hsub : hitTimes f ⊆ Finset.range s := by
        intro t ht
        rw [Finset.mem_range]
        by_contra hge
        exact hnot (hdown f ht (by omega))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range] at hle
      omega
  refine ⟨fun f => (hitTimes f).card, ?_, ?_, ?_, ?_⟩
  · intro f f' hagree
    dsimp only
    rw [hhit_eq f f' hagree]
  · intro f
    dsimp only
    constructor
    · exact Finset.card_pos.mpr ⟨0, hzero_mem f⟩
    · calc (hitTimes f).card ≤ (Finset.range k).card := Finset.card_filter_le _ _
        _ = k := Finset.card_range k
  · intro f r hr1 _ hrR
    dsimp only at hrR
    have hmem : r - 1 ∈ hitTimes f := by
      rw [hhit_eq_range f, Finset.mem_range]
      omega
    simp only [hitTimes, Finset.mem_filter] at hmem
    rcases hmem.2 with ⟨v, _, hhit⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hhit⟩
  · intro f f' hagree
    dsimp only
    let B : Finset V := Finset.univ.filter (fun v => ∃ j < k, (f^[j]) v = x)
    have hB_bound : ∀ g : V → V, (∀ y, y ≠ x → f y = g y) →
        (B.image (g^[k])).card ≤ (hitTimes f).card := by
      intro g hfg
      have hsub : B.image (g^[k]) ⊆ (hitTimes g).image (fun j => (g^[k - j]) x) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨v, hvB, rfl⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
        have hex_f : ∃ j, (f^[j]) v = x := ⟨hvB.choose, hvB.choose_spec.2⟩
        have hex_g : ∃ j, (g^[j]) v = x := by
          classical
          let j0 := Nat.find hex_f
          have hj0_eq : (f^[j0]) v = x := Nat.find_spec hex_f
          have hj0_min : ∀ i < j0, (f^[i]) v ≠ x := fun i hi => Nat.find_min hex_f hi
          exact ⟨j0, (hiter_eq f g hfg v j0 hj0_min).symm.trans hj0_eq⟩
        classical
        let j0 := Nat.find hex_g
        have hj0_eq : (g^[j0]) v = x := Nat.find_spec hex_g
        have hj0_min : ∀ i < j0, (g^[i]) v ≠ x := fun i hi => Nat.find_min hex_g hi
        have hj0_lt : j0 < k := by
          rcases hvB with ⟨j1, hj1k, hj1eq⟩
          let j2 := Nat.find hex_f
          have hj2_le : j2 ≤ j1 := Nat.find_min' hex_f hj1eq
          have hj2_eq : (f^[j2]) v = x := Nat.find_spec hex_f
          have hj2_min : ∀ i < j2, (f^[i]) v ≠ x := fun i hi => Nat.find_min hex_f hi
          have hj2_g : (g^[j2]) v = x := (hiter_eq f g hfg v j2 hj2_min).symm.trans hj2_eq
          have hj0_le : j0 ≤ j2 := Nat.find_min' hex_g hj2_g
          omega
        refine Finset.mem_image.mpr ⟨j0, ?_, ?_⟩
        · simp only [hitTimes, Finset.mem_filter, Finset.mem_range]
          exact ⟨hj0_lt, v, hj0_min, hj0_eq⟩
        · rw [← hj0_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hj0_lt)]
      calc (B.image (g^[k])).card
          ≤ ((hitTimes g).image (fun j => (g^[k - j]) x)).card := Finset.card_le_card hsub
        _ ≤ (hitTimes g).card := Finset.card_image_le
        _ = (hitTimes f).card := by rw [hhit_eq f g hfg]
    have hsplit : ∀ g : V → V, iterImage g k = (Finset.univ \ B).image (g^[k]) ∪ B.image (g^[k]) := by
      intro g
      rw [← Finset.image_union, Finset.sdiff_union_of_subset (Finset.subset_univ B)]
      rfl
    have hcard_bounds : ∀ g : V → V, (∀ y, y ≠ x → f y = g y) →
        ((Finset.univ \ B).image (f^[k])).card ≤ (iterImage g k).card ∧
        (iterImage g k).card ≤ ((Finset.univ \ B).image (f^[k])).card + (hitTimes f).card := by
      intro g hfg
      have hCg : (Finset.univ \ B).image (f^[k]) = (Finset.univ \ B).image (g^[k]) := by
        apply Finset.image_congr
        intro v hv
        rw [Finset.mem_coe, Finset.mem_sdiff] at hv
        have hv' : ∀ j < k, (f^[j]) v ≠ x := by
          intro j hj hEq
          exact hv.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, j, hj, hEq⟩)
        exact hiter_eq f g hfg v k hv'
      rw [hsplit g, ← hCg]
      constructor
      · exact Finset.card_le_card Finset.subset_union_left
      · exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (hB_bound g hfg) _)
    have hf_b := hcard_bounds f (fun _ _ => rfl)
    have hf'_b := hcard_bounds f' hagree
    have hf_bR : (((Finset.univ \ B).image (f^[k])).card : ℝ) ≤ ((iterImage f k).card : ℝ) ∧
        ((iterImage f k).card : ℝ) ≤
          (((Finset.univ \ B).image (f^[k])).card : ℝ) + ((hitTimes f).card : ℝ) := by
      exact ⟨Nat.cast_le.mpr hf_b.1, by exact_mod_cast hf_b.2⟩
    have hf'_bR : (((Finset.univ \ B).image (f^[k])).card : ℝ) ≤ ((iterImage f' k).card : ℝ) ∧
        ((iterImage f' k).card : ℝ) ≤
          (((Finset.univ \ B).image (f^[k])).card : ℝ) + ((hitTimes f).card : ℝ) := by
      exact ⟨Nat.cast_le.mpr hf'_b.1, by exact_mod_cast hf'_b.2⟩
    rw [abs_le]
    constructor <;> linarith

/-! ## Inductive MLSI & Balanced Phase 1 Concentration (Theorem 3.2) -/

/-- Variance proxy `A_k(N) = (k + 1) N + 2 (k + 1)² √N`. -/
noncomputable def mlsiProxy (N k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * (N : ℝ) + 2 * ((k : ℝ) + 1) ^ 2 * Real.sqrt (N : ℝ)

private lemma expect_update_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : FinProb V) (x : V) (F : (V → V) → ℝ) :
    (inhomMapProb p).expect (fun f => p.expect (fun y => F (Function.update f x y))) =
      (inhomMapProb p).expect F := by
  simp only [inhomMapProb, FinProb.expect, FinProb.pi]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let e : (V → V) × V ≃ (V → V) × V :=
    { toFun := fun q => (Function.update q.1 x q.2, q.1 x)
      invFun := fun q => (Function.update q.1 x q.2, q.1 x)
      left_inv := fun ⟨f, y⟩ => by
        ext v
        · by_cases hv : v = x
          · subst hv; simp
          · simp [Function.update, hv]
        · simp
      right_inv := fun ⟨f, y⟩ => by
        ext v
        · by_cases hv : v = x
          · subst hv; simp
          · simp [Function.update, hv]
        · simp }
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk]
  have hterm : ∀ q : (V → V) × V,
      (∏ i, p.weight (Function.update q.1 x q.2 i)) * (p.weight (q.1 x) * F (Function.update (Function.update q.1 x q.2) x (q.1 x))) =
        (∏ i, p.weight (q.1 i)) * F q.1 * p.weight q.2 := by
    intro ⟨f, y⟩
    have hupd : Function.update (Function.update f x y) x (f x) = f := by
      ext v
      by_cases hv : v = x
      · subst hv; simp
      · simp [Function.update, hv]
    rw [hupd]
    have hprod : (∏ i, p.weight (Function.update f x y i)) * p.weight (f x) =
        (∏ i, p.weight (f i)) * p.weight y := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => p.weight (Function.update f x y i)) (Finset.mem_univ x)]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => p.weight (f i)) (Finset.mem_univ x)]
      have herase : ∏ i ∈ Finset.univ.erase x, p.weight (Function.update f x y i) =
          ∏ i ∈ Finset.univ.erase x, p.weight (f i) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hne : i ≠ x := (Finset.mem_erase.mp hi).1
        simp [Function.update, hne]
      rw [herase, Function.update_self]
      ring
    calc (∏ i, p.weight (Function.update f x y i)) * (p.weight (f x) * F f)
        = ((∏ i, p.weight (Function.update f x y i)) * p.weight (f x)) * F f := by ring
      _ = ((∏ i, p.weight (f i)) * p.weight y) * F f := by rw [hprod]
      _ = (∏ i, p.weight (f i)) * F f * p.weight y := by ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, p.sum_one, mul_one]

private lemma nat_sq_le_sum_two_mul {k m : ℕ} (hm : m ≤ k) :
    (m : ℝ) ^ 2 ≤ ∑ r ∈ Finset.Icc 1 k, if r ≤ m then (2 * (r : ℝ)) else 0 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hle : m ≤ k := Nat.le_of_succ_le hm
    have hprev := ih hle
    have hsplit : ∑ r ∈ Finset.Icc 1 k, (if r ≤ m + 1 then (2 * (r : ℝ)) else 0) =
        (∑ r ∈ Finset.Icc 1 k, if r ≤ m then (2 * (r : ℝ)) else 0) + 2 * ((m + 1 : ℕ) : ℝ) := by
      have hmem : m + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun r => if r ≤ m then (2 * (r : ℝ)) else 0) hmem]
      have hsame : ∑ r ∈ (Finset.Icc 1 k).erase (m + 1), (if r ≤ m + 1 then (2 * (r : ℝ)) else 0) =
          ∑ r ∈ (Finset.Icc 1 k).erase (m + 1), (if r ≤ m then (2 * (r : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hne : r ≠ m + 1 := (Finset.mem_erase.mp hr).1
        have hiff : r ≤ m + 1 ↔ r ≤ m := by omega
        simp [hiff]
      rw [hsame]
      have hnot : ¬ (m + 1 ≤ m) := by omega
      simp [hnot]
      ring
    rw [hsplit]
    push_cast at hprev ⊢
    nlinarith

private lemma entropy_const_mul {Ω : Type*} [Fintype Ω] (P : FinProb Ω)
    {c : ℝ} (hc : 0 < c) {g : Ω → ℝ} (hg : ∀ ω, 0 < g ω) :
    P.entropy (fun ω => c * g ω) = c * P.entropy g := by
  have hEg_pos : 0 < P.expect g := by
    have hsum : ∃ ω, 0 < P.weight ω := by
      by_contra hall
      push Not at hall
      have hzero : ∑ ω, P.weight ω = 0 :=
        Finset.sum_eq_zero (fun ω _ => le_antisymm (hall ω) (P.nonneg ω))
      linarith [P.sum_one]
    rcases hsum with ⟨ω₀, hω₀⟩
    calc (0 : ℝ) < P.weight ω₀ * g ω₀ := mul_pos hω₀ (hg ω₀)
      _ ≤ ∑ ω, P.weight ω * g ω :=
          Finset.single_le_sum (fun ω _ => mul_nonneg (P.nonneg ω) (le_of_lt (hg ω))) (Finset.mem_univ ω₀)
  unfold FinProb.entropy
  have h1 : P.expect (fun ω => c * g ω * Real.log (c * g ω)) =
      c * Real.log c * P.expect g + c * P.expect (fun ω => g ω * Real.log (g ω)) := by
    have hpt : ∀ ω, c * g ω * Real.log (c * g ω) =
        (c * Real.log c) * g ω + c * (g ω * Real.log (g ω)) := by
      intro ω
      rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (hg ω))]
      ring
    simp_rw [hpt]
    rw [FinProb.expect_add, FinProb.expect_const_mul, FinProb.expect_const_mul]
  rw [h1, FinProb.expect_const_mul, Real.log_mul (ne_of_gt hc) (ne_of_gt hEg_pos)]
  ring

private lemma expect_exp_pos {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (f : Ω → ℝ) :
    0 < P.expect (fun ω => Real.exp (f ω)) := by
  have hsum : ∃ ω, 0 < P.weight ω := by
    by_contra hall
    push Not at hall
    have hzero : ∑ ω, P.weight ω = 0 :=
      Finset.sum_eq_zero (fun ω _ => le_antisymm (hall ω) (P.nonneg ω))
    linarith [P.sum_one]
  rcases hsum with ⟨ω₀, hω₀⟩
  calc (0 : ℝ) < P.weight ω₀ * Real.exp (f ω₀) := mul_pos hω₀ (Real.exp_pos _)
    _ ≤ ∑ ω, P.weight ω * Real.exp (f ω) :=
        Finset.single_le_sum (fun ω _ => mul_nonneg (P.nonneg ω) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ ω₀)

private lemma mlsi_entropy_le_W {V : Type*} [Fintype V] [DecidableEq V]
    (p : FinProb V) {k : ℕ} (hk1 : 1 ≤ k) {u : ℝ} (hu0 : 0 ≤ u) :
    let P := inhomMapProb p
    let Z : ℕ → (V → V) → ℝ := fun j f => ((iterImage f j).card : ℝ)
    let g : (V → V) → ℝ := fun f => Real.exp (u * Z k f)
    P.entropy g ≤
      u ^ 2 * P.expect (fun f => g f * ∑ r ∈ Finset.Icc 1 k, 2 * (r : ℝ) * Z (r - 1) f) := by
  dsimp only
  set P := inhomMapProb p
  set Z : ℕ → (V → V) → ℝ := fun j f => ((iterImage f j).card : ℝ)
  let g : (V → V) → ℝ := fun f => Real.exp (u * Z k f)
  have hg_pos : ∀ f, 0 < g f := fun f => Real.exp_pos _
  choose R hR_indep hR_range hR_hit hR_pert using
    (fun x : V => card_iterImage_perturbation k hk1 x)
  have h1 := FinProb.entropy_tensorization (fun _ : V => p) hg_pos
  have hcoord : ∀ x : V,
      P.expect (FinProb.coordEntropy (fun _ : V => p) x g) ≤
        u ^ 2 * P.expect (fun f => g f * (R x f : ℝ) ^ 2) := by
    intro x
    have hpt : ∀ f : V → V,
        FinProb.coordEntropy (fun _ : V => p) x g f ≤
          u ^ 2 * p.expect (fun y => g (Function.update f x y) * (R x (Function.update f x y) : ℝ) ^ 2) := by
      intro f
      unfold FinProb.coordEntropy
      have hsym := FinProb.entropy_exp_symm_le p
        (fun y => Z k (Function.update f x y)) hu0
      refine le_trans hsym ?_
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg u)
      have hprod_le :
          (p.prod p).expect (fun q =>
            Real.exp (u * Z k (Function.update f x q.1)) *
              (max (Z k (Function.update f x q.1) - Z k (Function.update f x q.2)) 0) ^ 2) ≤
          (p.prod p).expect (fun q =>
            g (Function.update f x q.1) * (R x (Function.update f x q.1) : ℝ) ^ 2) := by
        apply FinProb.expect_mono
        intro ⟨y₁, y₂⟩
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
        have hagree : ∀ y, y ≠ x → Function.update f x y₁ y = Function.update f x y₂ y := by
          intro y hy; simp [Function.update, hy]
        have hpert := hR_pert x (Function.update f x y₁) (Function.update f x y₂) hagree
        have hmax : max (Z k (Function.update f x y₁) - Z k (Function.update f x y₂)) 0 ≤
            (R x (Function.update f x y₁) : ℝ) := by
          apply max_le _ (Nat.cast_nonneg _)
          exact le_trans (le_abs_self _) hpert
        exact pow_le_pow_left₀ (le_max_right _ _) hmax 2
      refine le_trans hprod_le ?_
      have hproj := FinProb.expect_prod_eq_mul p p
        (fun y => g (Function.update f x y) * (R x (Function.update f x y) : ℝ) ^ 2)
        (fun _ => (1 : ℝ))
      simpa [FinProb.expect_const] using hproj.le
    calc P.expect (FinProb.coordEntropy (fun _ : V => p) x g)
        ≤ P.expect (fun f => u ^ 2 * p.expect (fun y =>
            g (Function.update f x y) * (R x (Function.update f x y) : ℝ) ^ 2)) :=
          FinProb.expect_mono P hpt
      _ = u ^ 2 * P.expect (fun f => p.expect (fun y =>
            g (Function.update f x y) * (R x (Function.update f x y) : ℝ) ^ 2)) :=
          FinProb.expect_const_mul P (u ^ 2) _
      _ = u ^ 2 * P.expect (fun f => g f * (R x f : ℝ) ^ 2) := by
          rw [expect_update_eq p x (fun f => g f * (R x f : ℝ) ^ 2)]
  have hsum_R : ∀ f : V → V,
      ∑ x : V, (R x f : ℝ) ^ 2 ≤ ∑ r ∈ Finset.Icc 1 k, 2 * (r : ℝ) * Z (r - 1) f := by
    intro f
    calc ∑ x : V, (R x f : ℝ) ^ 2
        ≤ ∑ x : V, ∑ r ∈ Finset.Icc 1 k, if r ≤ R x f then (2 * (r : ℝ)) else 0 :=
          Finset.sum_le_sum (fun x _ => nat_sq_le_sum_two_mul (hR_range x f).2)
      _ = ∑ r ∈ Finset.Icc 1 k, ∑ x : V, if r ≤ R x f then (2 * (r : ℝ)) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ r ∈ Finset.Icc 1 k, 2 * (r : ℝ) * Z (r - 1) f := by
          apply Finset.sum_le_sum
          intro r hr
          rcases Finset.mem_Icc.mp hr with ⟨hr1, hrk⟩
          calc ∑ x : V, (if r ≤ R x f then (2 * (r : ℝ)) else 0)
              ≤ ∑ x : V, (if x ∈ iterImage f (r - 1) then (2 * (r : ℝ)) else 0) := by
                apply Finset.sum_le_sum
                intro x _
                split_ifs with h1 h2
                · exact le_rfl
                · exact False.elim (h2 (hR_hit x f r hr1 hrk h1))
                · positivity
                · exact le_rfl
            _ = ∑ x ∈ iterImage f (r - 1), (2 * (r : ℝ)) := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = 2 * (r : ℝ) * Z (r - 1) f := by
                simp [Z, mul_comm]
  calc P.entropy g
      ≤ ∑ x : V, P.expect (FinProb.coordEntropy (fun _ : V => p) x g) := h1
    _ ≤ ∑ x : V, u ^ 2 * P.expect (fun f => g f * (R x f : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun x _ => hcoord x)
    _ = u ^ 2 * ∑ x : V, P.expect (fun f => g f * (R x f : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ = u ^ 2 * P.expect (fun f => ∑ x : V, g f * (R x f : ℝ) ^ 2) := by
        rw [FinProb.expect_sum]
    _ = u ^ 2 * P.expect (fun f => g f * ∑ x : V, (R x f : ℝ) ^ 2) := by
        congr 1; apply Finset.sum_congr rfl; intro f _; dsimp only; rw [← Finset.mul_sum]
    _ ≤ u ^ 2 * P.expect (fun f => g f * ∑ r ∈ Finset.Icc 1 k, 2 * (r : ℝ) * Z (r - 1) f) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg u)
        apply FinProb.expect_mono
        intro f
        exact mul_le_mul_of_nonneg_left (hsum_R f) (le_of_lt (hg_pos f))

private lemma mlsi_algebra_step {N k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {u μ : ℝ} (hu0 : 0 ≤ u) (hu_ub : u ≤ 1 / (16 * ((k : ℝ) + 1) ^ 2))
    (hμ : μ ≤ 3 * Real.sqrt (N : ℝ) + 2 * (N : ℝ) / ((r : ℝ) + 1)) :
    let lam := 8 * u ^ 2 * (k : ℝ) * (r : ℝ)
    lam ≤ 1 / (16 * (r : ℝ) ^ 2) ∧
    lam * μ + 6 * lam ^ 2 * ((r : ℝ) * (N : ℝ) + 2 * (r : ℝ) ^ 2 * Real.sqrt (N : ℝ)) ≤
      18 * u ^ 2 * mlsiProxy N k := by
  dsimp only
  set lam := 8 * u ^ 2 * (k : ℝ) * (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr_le_k : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hrk
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsq : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hu_k1_sq : u * ((k : ℝ) + 1) ^ 2 ≤ 1 / 16 := by
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hu_ub (le_of_lt hpos)
    have hsimp : (1 / (16 * ((k : ℝ) + 1) ^ 2)) * ((k : ℝ) + 1) ^ 2 = 1 / 16 := by
      field_simp [ne_of_gt hpos]
    linarith
  have hlam0 : 0 ≤ lam := by positivity
  have hlam_le_half_u : lam ≤ u / 2 := by
    have hkr : (k : ℝ) * (r : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : lam ≤ 8 * u ^ 2 * ((k : ℝ) + 1) ^ 2 := by
      dsimp only [lam]; nlinarith
    nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (r : ℝ) ^ 2)]
    have hr2 : (r : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : lam * (16 * (r : ℝ) ^ 2) ≤ (u / 2) * (16 * ((k : ℝ) + 1) ^ 2) := by nlinarith
    linarith
  · have hlam_sq : lam ^ 2 ≤ u ^ 2 / 4 := by nlinarith
    have hr_div : (r : ℝ) / ((r : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hterm1 : lam * (2 * (N : ℝ) / ((r : ℝ) + 1)) ≤ 16 * u ^ 2 * (k : ℝ) * (N : ℝ) := by
      have heq : lam * (2 * (N : ℝ) / ((r : ℝ) + 1)) =
          16 * u ^ 2 * (k : ℝ) * (N : ℝ) * ((r : ℝ) / ((r : ℝ) + 1)) := by
        dsimp only [lam]; ring
      rw [heq]
      have hfac : 0 ≤ 16 * u ^ 2 * (k : ℝ) * (N : ℝ) := by positivity
      nlinarith
    have hterm2 : lam * (3 * Real.sqrt (N : ℝ)) ≤ 24 * u ^ 2 * (k : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by
      have hkr : (k : ℝ) * (r : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hkr (by positivity : (0 : ℝ) ≤ 24 * u ^ 2 * Real.sqrt (N : ℝ))
      dsimp only [lam]; linarith
    have hmu_term : lam * μ ≤
        16 * u ^ 2 * (k : ℝ) * (N : ℝ) + 24 * u ^ 2 * (k : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hμ hlam0
      linarith
    have hAr_le : (r : ℝ) * (N : ℝ) + 2 * (r : ℝ) ^ 2 * Real.sqrt (N : ℝ) ≤
        (k : ℝ) * (N : ℝ) + 2 * (k : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by
      have hr2 : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hterm3 : 6 * lam ^ 2 * ((r : ℝ) * (N : ℝ) + 2 * (r : ℝ) ^ 2 * Real.sqrt (N : ℝ)) ≤
        (3 / 2) * u ^ 2 * ((k : ℝ) * (N : ℝ) + 2 * (k : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by
      have hnonneg : 0 ≤ (r : ℝ) * (N : ℝ) + 2 * (r : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by positivity
      nlinarith
    unfold mlsiProxy
    have hk_le_k1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hk2_le : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : (17.5 : ℝ) * (k : ℝ) * (N : ℝ) ≤ 18 * ((k : ℝ) + 1) * (N : ℝ) := by nlinarith
    have h2 : (27 : ℝ) * (k : ℝ) ^ 2 * Real.sqrt (N : ℝ) ≤ 36 * ((k : ℝ) + 1) ^ 2 * Real.sqrt (N : ℝ) := by nlinarith
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hsum : (17.5 * (k : ℝ) * (N : ℝ) + 27 * (k : ℝ) ^ 2 * Real.sqrt (N : ℝ)) ≤
        18 * (((k : ℝ) + 1) * (N : ℝ) + 2 * ((k : ℝ) + 1) ^ 2 * Real.sqrt (N : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hu2
    linarith

private lemma mlsi_mvt_integrate {Ω : Type*} [Fintype Ω] (P : FinProb Ω)
    (Z : Ω → ℝ) {s C : ℝ} (hs : 0 < s)
    (hent : ∀ u : ℝ, 0 < u → u ≤ s →
      P.entropy (fun ω => Real.exp (u * (Z ω - P.expect Z))) ≤
        C * u ^ 2 * P.expect (fun ω => Real.exp (u * (Z ω - P.expect Z)))) :
    Real.log (P.expect (fun ω => Real.exp (s * (Z ω - P.expect Z)))) ≤ C * s ^ 2 := by
  let μ := P.expect Z
  let M : ℝ → ℝ := fun u => P.expect (fun ω => Real.exp (u * (Z ω - μ)))
  let M' : ℝ → ℝ := fun u => P.expect (fun ω => (Z ω - μ) * Real.exp (u * (Z ω - μ)))
  let ψ : ℝ → ℝ := fun u => Real.log (M u)
  let φ : ℝ → ℝ := fun u => if u = 0 then 0 else ψ u / u
  have hM_pos : ∀ u : ℝ, 0 < M u := fun u => expect_exp_pos P _
  have hM_deriv : ∀ u : ℝ, HasDerivAt M (M' u) u := by
    intro u
    dsimp only [M, M', FinProb.expect]
    exact HasDerivAt.fun_sum (u := Finset.univ)
      (fun ω _ => by
        have hd1 : HasDerivAt (fun t : ℝ => t * (Z ω - μ)) (Z ω - μ) u := by
          simpa using (hasDerivAt_id u).mul_const (Z ω - μ)
        have hd2 : HasDerivAt (fun t : ℝ => Real.exp (t * (Z ω - μ)))
            (Real.exp (u * (Z ω - μ)) * (Z ω - μ)) u := hd1.exp
        have hd3 := hd2.const_mul (P.weight ω)
        convert hd3 using 1; ring)
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (M' u / M u) u :=
    fun u => (hM_deriv u).log (ne_of_gt (hM_pos u))
  have hM0 : M 0 = 1 := by
    dsimp only [M]; simp_rw [zero_mul, Real.exp_zero]; exact P.expect_const 1
  have hM'0 : M' 0 = 0 := by
    dsimp only [M', μ]; simp_rw [zero_mul, Real.exp_zero, mul_one]
    rw [FinProb.expect_sub, FinProb.expect_const, sub_self]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hM0]
  have hφ_deriv : ∀ u ∈ Set.Ioo 0 s,
      HasDerivAt φ ((u * M' u - M u * Real.log (M u)) / (u ^ 2 * M u)) u := by
    intro u hu
    have hu_ne : u ≠ 0 := ne_of_gt hu.1
    have hM_ne : M u ≠ 0 := ne_of_gt (hM_pos u)
    have hdiv : HasDerivAt (fun t => ψ t / t) ((M' u / M u * u - ψ u * 1) / u ^ 2) u :=
      (hψ_deriv u).div (hasDerivAt_id u) hu_ne
    have hval : (M' u / M u * u - ψ u * 1) / u ^ 2 =
        (u * M' u - M u * Real.log (M u)) / (u ^ 2 * M u) := by
      dsimp only [ψ]; field_simp [hu_ne, hM_ne]
    rw [hval] at hdiv
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hu_ne] with t ht
    simp [φ, ht]
  have hφ_cont : ContinuousOn φ (Set.Icc 0 s) := by
    intro u _
    by_cases hu0 : u = 0
    · subst hu0
      have hd0 : HasDerivAt ψ 0 0 := by
        have h := hψ_deriv 0; rw [hM'0, zero_div] at h; exact h
      have htend := hd0.tendsto_slope_zero
      have hconv : ContinuousAt φ 0 := by
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        rcases Metric.tendsto_nhdsWithin_nhds.mp htend ε hε with ⟨δ, hδ, hδ_spec⟩
        rw [Filter.eventually_iff_exists_mem]
        refine ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, ?_⟩
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0; simpa using hε
        · have hmem : t ∈ ({0}ᶜ : Set ℝ) := ht0
          have hspec := hδ_spec hmem ht
          simp only [φ, ht0, ↓reduceIte, zero_add, hψ0, sub_zero, smul_eq_mul] at hspec ⊢
          simpa [div_eq_inv_mul] using hspec
      exact hconv.continuousWithinAt
    · have hcont_div : ContinuousAt (fun t => ψ t / t) u :=
        ((hψ_deriv u).continuousAt).div continuousAt_id hu0
      have hcont_φ : ContinuousAt φ u :=
        hcont_div.congr (by
          filter_upwards [eventually_ne_nhds hu0] with t ht
          simp [φ, ht])
      exact hcont_φ.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope φ
      (fun u => (u * M' u - M u * Real.log (M u)) / (u ^ 2 * M u))
      hs hφ_cont hφ_deriv with ⟨c, hc, hslope⟩
  have hnum_eq : c * M' c - M c * Real.log (M c) =
      P.entropy (fun ω => Real.exp (c * (Z ω - μ))) := by
    unfold FinProb.entropy
    congr 1
    dsimp only [M']
    rw [← FinProb.expect_const_mul]
    congr 1; ext ω; rw [Real.log_exp]; ring
  have hent_c := hent c hc.1 (le_of_lt hc.2)
  have hslope_le : (φ s - φ 0) / (s - 0) ≤ C := by
    rw [← hslope, hnum_eq]
    have hden_pos : 0 < c ^ 2 * M c := mul_pos (pow_pos hc.1 2) (hM_pos c)
    rw [div_le_iff₀ hden_pos]
    dsimp only [M, μ] at hent_c ⊢
    linarith
  have hφs : φ s = ψ s / s := by simp [φ, ne_of_gt hs]
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφs, hφ0, sub_zero, sub_zero, div_div] at hslope_le
  have hfinal := (div_le_iff₀ (pow_pos hs 2)).mp (by simpa [sq] using hslope_le)
  exact hfinal

private lemma iterImage_cgf_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : FinProb V) :
    ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ 1 / (16 * ((k : ℝ) + 1) ^ 2) →
      let P := inhomMapProb p
      let Z : (V → V) → ℝ := fun f => ((iterImage f k).card : ℝ)
      let μ := P.expect Z
      Real.log (P.expect (fun f => Real.exp (s * (Z f - μ)))) ≤
        6 * s ^ 2 * mlsiProxy (Fintype.card V) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs0 hs_ub
    dsimp only
    set P := inhomMapProb p
    set N := Fintype.card V
    let Z : ℕ → (V → V) → ℝ := fun j f => ((iterImage f j).card : ℝ)
    let μ : ℕ → ℝ := fun j => P.expect (Z j)
    by_cases hk0 : k = 0
    · subst hk0
      have hZ0 : ∀ f : V → V, Z 0 f = (N : ℝ) := by
        intro f; dsimp only [Z, iterImage, N]; simp
      have hμ0 : μ 0 = (N : ℝ) := by
        change P.expect (Z 0) = (N : ℝ)
        rw [show Z 0 = fun _ => (N : ℝ) from funext hZ0, P.expect_const]
      have harg : P.expect (fun f => Real.exp (s * (Z 0 f - μ 0))) = 1 := by
        simp_rw [hZ0, hμ0, sub_self, mul_zero, Real.exp_zero]
        exact P.expect_const 1
      rw [harg, Real.log_one]
      have hA0 : 0 ≤ mlsiProxy N 0 := by unfold mlsiProxy; positivity
      positivity
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      by_cases hs_zero : s = 0
      · subst hs_zero
        have harg : P.expect (fun f => Real.exp (0 * (Z k f - μ k))) = 1 := by
          simp_rw [zero_mul, Real.exp_zero]; exact P.expect_const 1
        rw [harg, Real.log_one]; simp
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
        have hent_bound : ∀ u : ℝ, 0 < u → u ≤ s →
            P.entropy (fun f => Real.exp (u * (Z k f - μ k))) ≤
              (6 * mlsiProxy N k) * u ^ 2 * P.expect (fun f => Real.exp (u * (Z k f - μ k))) := by
          intro u hu_pos hus
          have hu_ub : u ≤ 1 / (16 * ((k : ℝ) + 1) ^ 2) := le_trans hus hs_ub
          let g : (V → V) → ℝ := fun f => Real.exp (u * Z k f)
          have hg_pos : ∀ f, 0 < g f := fun f => Real.exp_pos _
          let W : (V → V) → ℝ := fun f => ∑ r ∈ Finset.Icc 1 k, 2 * (r : ℝ) * Z (r - 1) f
          have hEnt_le_W : P.entropy g ≤ u ^ 2 * P.expect (fun f => g f * W f) :=
            mlsi_entropy_le_W p hk1 (le_of_lt hu_pos)
          have hkl := FinProb.kl_duality P hg_pos (fun f => 4 * u ^ 2 * W f)
          have hkl' : 4 * (u ^ 2 * P.expect (fun f => g f * W f)) ≤
              P.entropy g + P.expect g * Real.log (P.expect (fun f => Real.exp (4 * u ^ 2 * W f))) := by
            have heq : P.expect (fun f => g f * (4 * u ^ 2 * W f)) =
                4 * (u ^ 2 * P.expect (fun f => g f * W f)) := by
              rw [← FinProb.expect_const_mul, ← FinProb.expect_const_mul]
              congr 1; ext f; ring
            linarith
          have h3ent : 3 * P.entropy g ≤
              P.expect g * Real.log (P.expect (fun f => Real.exp (4 * u ^ 2 * W f))) := by
            linarith
          have hlog_W : Real.log (P.expect (fun f => Real.exp (4 * u ^ 2 * W f))) ≤
              18 * u ^ 2 * mlsiProxy N k := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
            have hexp_pt : ∀ f : V → V,
                Real.exp (4 * u ^ 2 * W f) ≤
                  ∑ r ∈ Finset.Icc 1 k, ((k : ℝ)⁻¹) * Real.exp ((8 * u ^ 2 * (k : ℝ) * (r : ℝ)) * Z (r - 1) f) := by
              intro f
              have harg : 4 * u ^ 2 * W f =
                  ∑ r ∈ Finset.Icc 1 k, ((k : ℝ)⁻¹) * ((8 * u ^ 2 * (k : ℝ) * (r : ℝ)) * Z (r - 1) f) := by
                simp only [W, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro r _
                field_simp [ne_of_gt hk_pos]
                ring
              rw [harg]
              have hcard_Icc : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by simp [Nat.card_Icc]
              have hsum_w : ∑ _r ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc, mul_inv_cancel₀ (ne_of_gt hk_pos)]
              exact convexOn_exp.map_sum_le (fun _ _ => by positivity) hsum_w (fun _ _ => Set.mem_univ _)
            have hE_le : P.expect (fun f => Real.exp (4 * u ^ 2 * W f)) ≤
                Real.exp (18 * u ^ 2 * mlsiProxy N k) := by
              calc P.expect (fun f => Real.exp (4 * u ^ 2 * W f))
                  ≤ P.expect (fun f => ∑ r ∈ Finset.Icc 1 k,
                      ((k : ℝ)⁻¹) * Real.exp ((8 * u ^ 2 * (k : ℝ) * (r : ℝ)) * Z (r - 1) f)) :=
                    FinProb.expect_mono P hexp_pt
                _ = ∑ r ∈ Finset.Icc 1 k,
                      ((k : ℝ)⁻¹) * P.expect (fun f => Real.exp ((8 * u ^ 2 * (k : ℝ) * (r : ℝ)) * Z (r - 1) f)) := by
                    rw [FinProb.expect_sum]
                    apply Finset.sum_congr rfl; intro r _; exact FinProb.expect_const_mul P _ _
                _ ≤ ∑ _r ∈ Finset.Icc 1 k, ((k : ℝ)⁻¹) * Real.exp (18 * u ^ 2 * mlsiProxy N k) := by
                    apply Finset.sum_le_sum
                    intro r hr
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrk⟩
                    set lam := 8 * u ^ 2 * (k : ℝ) * (r : ℝ)
                    have hr_cast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
                      rw [Nat.cast_sub hr1]; push_cast; ring
                    have hr_cast2 : ((r - 1 : ℕ) : ℝ) + 2 = (r : ℝ) + 1 := by
                      rw [Nat.cast_sub hr1]; push_cast; ring
                    have hμ_le : μ (r - 1) ≤ 3 * Real.sqrt (N : ℝ) + 2 * (N : ℝ) / ((r : ℝ) + 1) := by
                      have h := expect_card_iterImage_le p (r - 1)
                      rw [hr_cast2] at h
                      exact h
                    have halg := mlsi_algebra_step (N := N) hr1 hrk (le_of_lt hu_pos) hu_ub hμ_le
                    have hlam_ub : lam ≤ 1 / (16 * (((r - 1 : ℕ) : ℝ) + 1) ^ 2) := by
                      rw [hr_cast]; exact halg.1
                    have hih := ih (r - 1) (by omega) lam (by positivity) hlam_ub
                    have hcgf_eq :
                        P.expect (fun f => Real.exp (lam * Z (r - 1) f)) =
                          Real.exp (lam * μ (r - 1)) * P.expect (fun f => Real.exp (lam * (Z (r - 1) f - μ (r - 1)))) := by
                      rw [← FinProb.expect_const_mul]
                      congr 1; ext f; rw [← Real.exp_add]; ring_nf
                    rw [hcgf_eq]
                    have hE_cent : P.expect (fun f => Real.exp (lam * (Z (r - 1) f - μ (r - 1)))) ≤
                        Real.exp (6 * lam ^ 2 * mlsiProxy N (r - 1)) :=
                      (Real.log_le_iff_le_exp (expect_exp_pos P _)).mp hih
                    calc Real.exp (lam * μ (r - 1)) * P.expect (fun f => Real.exp (lam * (Z (r - 1) f - μ (r - 1))))
                        ≤ Real.exp (lam * μ (r - 1)) * Real.exp (6 * lam ^ 2 * mlsiProxy N (r - 1)) :=
                          mul_le_mul_of_nonneg_left hE_cent (le_of_lt (Real.exp_pos _))
                      _ = Real.exp (lam * μ (r - 1) + 6 * lam ^ 2 * mlsiProxy N (r - 1)) := (Real.exp_add _ _).symm
                      _ ≤ Real.exp (18 * u ^ 2 * mlsiProxy N k) := by
                          apply Real.exp_le_exp.mpr
                          have hAr_eq : mlsiProxy N (r - 1) = (r : ℝ) * (N : ℝ) + 2 * (r : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by
                            unfold mlsiProxy; rw [hr_cast]
                          rw [hAr_eq]
                          exact halg.2
                _ = Real.exp (18 * u ^ 2 * mlsiProxy N k) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    have hcard_Icc : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by simp [Nat.card_Icc]
                    rw [hcard_Icc, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hk_pos), one_mul]
            exact (Real.log_le_iff_le_exp (expect_exp_pos P _)).mpr hE_le
          have hEnt_g : P.entropy g ≤ 6 * u ^ 2 * mlsiProxy N k * P.expect g := by
            have hEg_nonneg : 0 ≤ P.expect g := le_of_lt (expect_exp_pos P _)
            have hmul := mul_le_mul_of_nonneg_left hlog_W hEg_nonneg
            linarith
          have hgc_eq : (fun f => Real.exp (u * (Z k f - μ k))) =
              (fun f => Real.exp (-u * μ k) * g f) := by
            ext f; dsimp only [g]; rw [← Real.exp_add]; ring_nf
          rw [hgc_eq, entropy_const_mul P (Real.exp_pos _) hg_pos, FinProb.expect_const_mul]
          have hc_pos : 0 ≤ Real.exp (-u * μ k) := le_of_lt (Real.exp_pos _)
          nlinarith
        have hres := mlsi_mvt_integrate P (Z k) hs_pos hent_bound
        linarith

/-- Theorem 3.2(1): Universal exponential upper tail for `Z_k = |f^k(V)|` under `f ~ G(V, p)`. -/
theorem iterImage_exp_tail {V : Type*} [Fintype V] [DecidableEq V]
    (p : FinProb V) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    let μ := (inhomMapProb p).expect (fun f => ((iterImage f k).card : ℝ))
    let A := mlsiProxy (Fintype.card V) k
    (inhomMapProb p).prob (fun f => μ + t ≤ ((iterImage f k).card : ℝ)) ≤
      Real.exp (-min (t ^ 2 / (24 * A)) (t / (32 * ((k : ℝ) + 1) ^ 2))) := by
  dsimp only
  set P := inhomMapProb p
  let Z : (V → V) → ℝ := fun f => ((iterImage f k).card : ℝ)
  let μ := P.expect Z
  set A := mlsiProxy (Fintype.card V) k
  by_cases hN0 : Fintype.card V = 0
  · have hZ0 : ∀ f : V → V, Z f = 0 := by
      intro f
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hN0
      have hemp : iterImage f k = ∅ := by
        ext v; exact False.elim (IsEmpty.false v)
      dsimp only [Z]; rw [hemp]; simp
    have hμ0 : μ = 0 := by
      change P.expect Z = 0
      rw [show Z = fun _ => (0 : ℝ) from funext hZ0, P.expect_const]
    have hprob0 : P.prob (fun f => μ + t ≤ Z f) = 0 := by
      have hfalse : ∀ f : V → V, ¬ (μ + t ≤ Z f) := by
        intro f; rw [hZ0 f, hμ0]; linarith
      unfold FinProb.prob
      classical
      have hemp : Finset.univ.filter (fun f => μ + t ≤ Z f) = ∅ := by
        ext f; simp [hfalse f]
      rw [hemp, Finset.sum_empty]
    rw [hprob0]
    exact le_of_lt (Real.exp_pos _)
  · have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hA_pos : 0 < A := by
      unfold A mlsiProxy
      positivity
    set lam := min (t / (12 * A)) (1 / (16 * ((k : ℝ) + 1) ^ 2))
    have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
    have hlam_ub1 : lam ≤ t / (12 * A) := min_le_left _ _
    have hlam_ub2 : lam ≤ 1 / (16 * ((k : ℝ) + 1) ^ 2) := min_le_right _ _
    have hcgf := iterImage_cgf_le p k lam (le_of_lt hlam_pos) hlam_ub2
    have hprob_le : P.prob (fun f => μ + t ≤ Z f) ≤
        P.prob (fun f => Real.exp (lam * t) ≤ Real.exp (lam * (Z f - μ))) := by
      apply FinProb.prob_mono
      intro f hf
      apply Real.exp_le_exp.mpr
      nlinarith
    have hmarkov := FinProb.markov P (fun f => le_of_lt (Real.exp_pos (lam * (Z f - μ)))) (Real.exp_pos (lam * t))
    have hE_le : P.expect (fun f => Real.exp (lam * (Z f - μ))) ≤ Real.exp (6 * lam ^ 2 * A) :=
      (Real.log_le_iff_le_exp (expect_exp_pos P _)).mp hcgf
    calc P.prob (fun f => μ + t ≤ Z f)
        ≤ P.prob (fun f => Real.exp (lam * t) ≤ Real.exp (lam * (Z f - μ))) := hprob_le
      _ ≤ P.expect (fun f => Real.exp (lam * (Z f - μ))) / Real.exp (lam * t) := hmarkov
      _ ≤ Real.exp (6 * lam ^ 2 * A) / Real.exp (lam * t) :=
          div_le_div_of_nonneg_right hE_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (6 * lam ^ 2 * A - lam * t) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-min (t ^ 2 / (24 * A)) (t / (32 * ((k : ℝ) + 1) ^ 2))) := by
          apply Real.exp_le_exp.mpr
          have h1 : 6 * lam * A ≤ t / 2 := by
            have hmul := mul_le_mul_of_nonneg_right hlam_ub1 (by positivity : (0 : ℝ) ≤ 12 * A)
            have hsimp : t / (12 * A) * (12 * A) = t := div_mul_cancel₀ t (by positivity)
            linarith
          have h2 : 6 * lam ^ 2 * A - lam * t ≤ -(lam * t / 2) := by nlinarith
          have h3 : min (t ^ 2 / (24 * A)) (t / (32 * ((k : ℝ) + 1) ^ 2)) ≤ lam * t / 2 := by
            dsimp only [lam]
            rcases le_total (t / (12 * A)) (1 / (16 * ((k : ℝ) + 1) ^ 2)) with hle | hle
            · rw [min_eq_left hle]
              refine le_trans (min_le_left _ _) (le_of_eq ?_)
              field_simp; ring
            · rw [min_eq_right hle]
              refine le_trans (min_le_right _ _) (le_of_eq ?_)
              field_simp; ring
          linarith

/-- Phase 1 outer loop count `L₁' = ⌈C₁ √n / m⌉`. -/
noncomputable def L1Prime (n C1 : ℕ) : ℕ :=
  Nat.ceil ((C1 : ℝ) * Real.sqrt (n : ℝ) / (mPhase1 n : ℝ))

/-- Balanced Phase 1 word `w₁ = a^m (b a^m)^{L₁'}`. -/
noncomputable def phase1Word (n C1 : ℕ) : List Bool :=
  let m := mPhase1 n
  let block : List Bool := true :: List.replicate m false
  List.replicate m false ++ (List.replicate (L1Prime n C1) block).flatten

/-- The `δ_a^m`-image `V'(δ_a) = δ_a^m([n])` on which Phase 1 exclusively queries `δ_b`. -/
noncomputable def phase1VPrime {n : ℕ} (A : BinaryDFA n) : Finset (Fin n) :=
  iterImage (A false) (mPhase1 n)

/-- Length bound for `phase1Word n C1`: `|w₁| ≤ C₁ √n + 2m + L₁' + 1`. -/
lemma length_phase1Word_le (n C1 : ℕ) (hn : 1 ≤ mPhase1 n) :
    ((phase1Word n C1).length : ℝ) ≤
      (C1 : ℝ) * Real.sqrt n + 2 * (mPhase1 n : ℝ) + (L1Prime n C1 : ℝ) + 1 := by
  have hlen : (phase1Word n C1).length = mPhase1 n + L1Prime n C1 * (mPhase1 n + 1) := by
    simp [phase1Word]
  rw [hlen]
  have hm_pos : (0 : ℝ) < (mPhase1 n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : (L1Prime n C1 : ℝ) < (C1 : ℝ) * Real.sqrt n / (mPhase1 n : ℝ) + 1 := by
    unfold L1Prime
    exact Nat.ceil_lt_add_one (by positivity)
  have hmul : (L1Prime n C1 : ℝ) * (mPhase1 n : ℝ) ≤
      (C1 : ℝ) * Real.sqrt n + (mPhase1 n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hceil) (le_of_lt hm_pos)
    have h2 : ((C1 : ℝ) * Real.sqrt n / (mPhase1 n : ℝ) + 1) * (mPhase1 n : ℝ) =
        (C1 : ℝ) * Real.sqrt n + (mPhase1 n : ℝ) := by
      field_simp [ne_of_gt hm_pos]
    linarith
  push_cast
  linarith

private lemma applyWord_replicate_false {n : ℕ} (A : BinaryDFA n) (m : ℕ) (q : Fin n) :
    applyWord A (List.replicate m false) q = ((A false)^[m]) q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, applyWord_cons, ih, Function.iterate_succ_apply]

private lemma imageSet_replicate_false_univ {n : ℕ} (A : BinaryDFA n) (m : ℕ) :
    imageSet A (List.replicate m false) Finset.univ = iterImage (A false) m := by
  ext y
  simp [imageSet, iterImage, applyWord_replicate_false]

/-- Exclusivity of `δ_b`-queries during `phase1Word`: changing `δ_b` outside `V'(δ_a)` does
not change the final Phase 1 active set `δ_{w₁}([n])`. -/
lemma phase1_only_queries_VPrime {n C1 : ℕ} (A A' : BinaryDFA n)
    (ha : A false = A' false)
    (hb : ∀ v ∈ phase1VPrime A, A true v = A' true v) :
    imageSet A (phase1Word n C1) Finset.univ = imageSet A' (phase1Word n C1) Finset.univ := by
  unfold phase1Word
  rw [imageSet_append, imageSet_append, imageSet_replicate_false_univ, imageSet_replicate_false_univ]
  have hV_eq : iterImage (A false) (mPhase1 n) = iterImage (A' false) (mPhase1 n) := by
    rw [ha]
  rw [← hV_eq]
  let block : List Bool := true :: List.replicate (mPhase1 n) false
  have hstep : ∀ S : Finset (Fin n), S ⊆ phase1VPrime A →
      imageSet A block S = imageSet A' block S ∧ imageSet A block S ⊆ phase1VPrime A := by
    intro S hS
    have hcons : ∀ (B : BinaryDFA n),
        imageSet B block S = imageSet B (List.replicate (mPhase1 n) false) (S.image (B true)) := by
      intro B
      ext y
      simp only [imageSet, block, Finset.mem_image, applyWord_cons]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨B true v, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, rfl⟩
    rw [hcons A, hcons A']
    have himg_b : S.image (A true) = S.image (A' true) :=
      Finset.image_congr (fun v hv => hb v (hS hv))
    have himg_a : ∀ T : Finset (Fin n),
        imageSet A (List.replicate (mPhase1 n) false) T =
        imageSet A' (List.replicate (mPhase1 n) false) T := by
      intro T
      ext y
      simp [imageSet, applyWord_replicate_false, ha]
    constructor
    · rw [himg_b, himg_a]
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩
      rw [applyWord_replicate_false]
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
  have hloop : ∀ (j : ℕ) (S : Finset (Fin n)), S ⊆ phase1VPrime A →
      imageSet A ((List.replicate j block).flatten) S =
        imageSet A' ((List.replicate j block).flatten) S := by
    intro j
    induction j with
    | zero =>
      intro S _
      ext y
      simp [imageSet, applyWord]
    | succ j ih =>
      intro S hS
      rw [List.replicate_succ, List.flatten_cons, imageSet_append, imageSet_append]
      rcases hstep S hS with ⟨heq, hsub⟩
      rw [heq]
      exact ih (imageSet A' block S) (heq ▸ hsub)
  exact hloop (L1Prime n C1) (phase1VPrime A) (Finset.Subset.refl _)

private lemma dfaProb_split_prob {n : ℕ} [NeZero n]
    (E₁ : (Fin n → Fin n) → Prop) (E₂ : (Fin n → Fin n) → (Fin n → Fin n) → Prop)
    {p₁ p₂ : ℝ} (hp2 : 0 ≤ p₂)
    (h1 : (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob E₁ ≤ p₁)
    (h2 : ∀ fa : Fin n → Fin n, ¬ E₁ fa →
      (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob (fun fb => E₂ fa fb) ≤ p₂) :
    (dfaProb n).prob (fun A => E₁ (A false) ∨ E₂ (A false) (A true)) ≤ p₁ + p₂ := by
  classical
  let e : BinaryDFA n ≃ (Fin n → Fin n) × (Fin n → Fin n) :=
    { toFun := fun A => (A false, A true)
      invFun := fun p c => if c then p.2 else p.1
      left_inv := fun A => by ext c q; cases c <;> rfl
      right_inv := fun ⟨fa, fb⟩ => by ext <;> rfl }
  have hweight : ∀ A : BinaryDFA n,
      (dfaProb n).weight A =
        (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight (A false) *
          (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight (A true) := by
    intro A
    dsimp only [dfaProb, inhomMapProb, FinProb.uniform, FinProb.pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcard : Fintype.card (BinaryDFA n) = n ^ n * n ^ n := by
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [hcard, Nat.cast_mul, Nat.cast_pow, mul_inv, inv_pow]
  have hprob_eq : (dfaProb n).prob (fun A => E₁ (A false) ∨ E₂ (A false) (A true)) =
      ∑ fa : Fin n → Fin n, (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fa *
        ∑ fb : Fin n → Fin n,
          if E₁ fa ∨ E₂ fa fb then (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb else 0 := by
    unfold FinProb.prob
    rw [Finset.sum_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro fa _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro fb _
    have hw := hweight (e.symm (fa, fb))
    simp only [e, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rw [hw]
    split_ifs <;> ring
  rw [hprob_eq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ E₁]
  have hpart1 : ∑ fa ∈ Finset.univ.filter E₁,
      (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fa *
        (∑ fb : Fin n → Fin n,
          if E₁ fa ∨ E₂ fa fb then (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb else 0) ≤ p₁ := by
    have hle : ∑ fa ∈ Finset.univ.filter E₁,
        (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fa *
          (∑ fb : Fin n → Fin n,
            if E₁ fa ∨ E₂ fa fb then (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb else 0) =
        (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob E₁ := by
      unfold FinProb.prob
      apply Finset.sum_congr (by ext fa; simp)
      intro fa hfa
      have hE1 : E₁ fa := (Finset.mem_filter.mp hfa).2
      simp only [hE1, true_or, ↓reduceIte]
      rw [(inhomMapProb _).sum_one, mul_one]
    rw [hle]; exact h1
  have hpart2 : ∑ fa ∈ Finset.univ.filter (fun fa => ¬ E₁ fa),
      (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fa *
        (∑ fb : Fin n → Fin n,
          if E₁ fa ∨ E₂ fa fb then (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb else 0) ≤ p₂ := by
    calc ∑ fa ∈ Finset.univ.filter (fun fa => ¬ E₁ fa),
          (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fa *
            (∑ fb : Fin n → Fin n,
              if E₁ fa ∨ E₂ fa fb then (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb else 0)
        ≤ ∑ fa ∈ Finset.univ.filter (fun fa => ¬ E₁ fa),
          (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fa * p₂ := by
          apply Finset.sum_le_sum; intro fa hfa
          have hE1 : ¬ E₁ fa := (Finset.mem_filter.mp hfa).2
          have hsum_fb : ∑ fb : Fin n → Fin n,
              (if E₁ fa ∨ E₂ fa fb then (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb else 0) =
              (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob (fun fb => E₂ fa fb) := by
            unfold FinProb.prob
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro fb _; simp [hE1]
          rw [hsum_fb]
          exact mul_le_mul_of_nonneg_left (h2 fa hE1) ((inhomMapProb _).nonneg fa)
      _ = (∑ fa ∈ Finset.univ.filter (fun fa => ¬ E₁ fa),
            (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fa) * p₂ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * p₂ := by
          apply mul_le_mul_of_nonneg_right _ hp2
          calc ∑ fa ∈ Finset.univ.filter (fun fa => ¬ E₁ fa),
                (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fa
              ≤ ∑ fa ∈ Finset.univ, (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fa :=
                Finset.sum_le_univ_sum_of_nonneg (fun fa => (inhomMapProb _).nonneg fa)
            _ = 1 := (inhomMapProb _).sum_one
      _ = p₂ := one_mul p₂
  linarith

private lemma phase1_pushforward_law {n : ℕ} [NeZero n] (fa : Fin n → Fin n) (m L : ℕ) (t : ℝ) :
    let V' := iterImage fa m
    let V'Type := {v : Fin n // v ∈ V'}
    let p' : FinProb V'Type :=
      { weight := fun v => ((Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card : ℝ) / (n : ℝ)
        nonneg := fun _ => by positivity
        sum_one := by
          rw [← Finset.sum_div]
          have hsum : ∑ v : V'Type, ((Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card : ℝ) = (n : ℝ) := by
            have hnat : ∑ v : V'Type, (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card = n := by
              have h1 : ∑ v : V'Type, (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card =
                  ∑ v ∈ V', (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v)).card :=
                (Finset.sum_subtype V' (fun _ => Iff.rfl) (fun v => (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v)).card)).symm
              rw [h1, ← Finset.card_eq_sum_card_fiberwise (f := fa^[m]) (s := Finset.univ) (t := V')
                (fun u _ => Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)]
              simp
            exact_mod_cast hnat
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
          rw [hsum, div_self (ne_of_gt hn_pos)] }
    (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob (fun fb =>
      t < ((imageSet (fun c => if c then fb else fa)
        (List.replicate m false ++ (List.replicate L (true :: List.replicate m false)).flatten)
        Finset.univ).card : ℝ)) =
    (inhomMapProb p').prob (fun g => t < ((iterImage g L).card : ℝ)) := by
  classical
  dsimp only
  set V' := iterImage fa m
  let V'Type := {v : Fin n // v ∈ V'}
  let p' : FinProb V'Type :=
    { weight := fun v => ((Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card : ℝ) / (n : ℝ)
      nonneg := fun _ => by positivity
      sum_one := by
        rw [← Finset.sum_div]
        have hsum : ∑ v : V'Type, ((Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card : ℝ) = (n : ℝ) := by
          have hnat : ∑ v : V'Type, (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card = n := by
            have h1 : ∑ v : V'Type, (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card =
                ∑ v ∈ V', (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v)).card :=
              (Finset.sum_subtype V' (fun _ => Iff.rfl) (fun v => (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v)).card)).symm
            rw [h1, ← Finset.card_eq_sum_card_fiberwise (f := fa^[m]) (s := Finset.univ) (t := V')
              (fun u _ => Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)]
            simp
          exact_mod_cast hnat
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
        rw [hsum, div_self (ne_of_gt hn_pos)] }
  let mkG : (Fin n → Fin n) → (V'Type → V'Type) := fun fb v =>
    ⟨(fa^[m]) (fb v.1), Finset.mem_image.mpr ⟨fb v.1, Finset.mem_univ _, rfl⟩⟩
  -- Deterministic cardinality equality
  have hcard_eq : ∀ fb : Fin n → Fin n,
      (imageSet (fun c => if c then fb else fa)
        (List.replicate m false ++ (List.replicate L (true :: List.replicate m false)).flatten)
        Finset.univ).card = (iterImage (mkG fb) L).card := by
    intro fb
    let A : BinaryDFA n := fun c => if c then fb else fa
    let block : List Bool := true :: List.replicate m false
    have hloop : ∀ j : ℕ,
        imageSet A (List.replicate m false ++ (List.replicate j block).flatten) Finset.univ =
          (iterImage (mkG fb) j).image Subtype.val := by
      intro j
      induction j with
      | zero =>
        simp only [List.replicate_zero, List.flatten_nil, List.append_nil, imageSet_replicate_false_univ]
        ext y
        simp only [A, Bool.false_eq_true, ↓reduceIte, iterImage, Function.iterate_zero, id_eq,
          Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hy
          have hy' : y ∈ V' := Finset.mem_image.mpr (by simpa using hy)
          exact ⟨⟨y, hy'⟩, ⟨⟨y, hy'⟩, rfl⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, _, rfl⟩
          simpa [V', iterImage] using hv
      | succ j ih =>
        have happ : List.replicate m false ++ (List.replicate (j + 1) block).flatten =
            (List.replicate m false ++ (List.replicate j block).flatten) ++ block := by
          rw [List.append_assoc]
          congr 1
          rw [List.replicate_succ', List.flatten_concat]
        rw [happ, imageSet_append, ih]
        ext y
        simp only [imageSet, block, iterImage, Finset.mem_image, Finset.mem_univ, true_and,
          applyWord_cons, applyWord_replicate_false]
        constructor
        · rintro ⟨_, ⟨w, ⟨v, rfl⟩, rfl⟩, rfl⟩
          refine ⟨(mkG fb)^[j + 1] v, ⟨v, rfl⟩, ?_⟩
          rw [Function.iterate_succ_apply']
          rfl
        · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
          refine ⟨((mkG fb)^[j] v).1, ⟨(mkG fb)^[j] v, ⟨v, rfl⟩, rfl⟩, ?_⟩
          rw [Function.iterate_succ_apply']
          rfl
    rw [hloop L, Finset.card_image_of_injective _ Subtype.val_injective]
  -- Fiber weight identity
  have hfiber : ∀ g : V'Type → V'Type,
      ∑ fb ∈ Finset.univ.filter (fun fb : Fin n → Fin n => mkG fb = g),
        (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb =
      (inhomMapProb p').weight g := by
    intro g
    let eFB : (Fin n → Fin n) ≃ (V'Type → Fin n) × ({v : Fin n // v ∉ V'} → Fin n) :=
      { toFun := fun fb => (fun v => fb v.1, fun v => fb v.1)
        invFun := fun ⟨f1, f2⟩ v => if hv : v ∈ V' then f1 ⟨v, hv⟩ else f2 ⟨v, hv⟩
        left_inv := fun fb => by ext v; by_cases hv : v ∈ V' <;> simp [hv]
        right_inv := fun ⟨f1, f2⟩ => by ext v <;> simp [v.2] }
    have hweight_fb : ∀ fb : Fin n → Fin n,
        (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb =
          ((n : ℝ)⁻¹) ^ V'.card * ((n : ℝ)⁻¹) ^ (n - V'.card) := by
      intro fb
      dsimp only [inhomMapProb, FinProb.pi, FinProb.uniform]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_add, Nat.add_sub_of_le (by simpa using Finset.card_le_univ V')]
    rw [Finset.sum_filter, ← Equiv.sum_comp eFB.symm, Fintype.sum_prod_type]
    have hcond : ∀ (f1 : V'Type → Fin n) (f2 : {v : Fin n // v ∉ V'} → Fin n),
        mkG (eFB.symm (f1, f2)) = g ↔ ∀ v : V'Type, (fa^[m]) (f1 v) = (g v).1 := by
      intro f1 f2
      constructor
      · intro h v
        have hv := congrArg Subtype.val (congrFun h v)
        simpa [mkG, eFB, v.2] using hv
      · intro h
        funext v
        apply Subtype.ext
        simpa [mkG, eFB, v.2] using h v
    have hinner : ∀ f1 : V'Type → Fin n,
        ∑ f2 : {v : Fin n // v ∉ V'} → Fin n,
          (if mkG (eFB.symm (f1, f2)) = g then
            (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight (eFB.symm (f1, f2)) else 0) =
        (if ∀ v : V'Type, (fa^[m]) (f1 v) = (g v).1 then ((n : ℝ)⁻¹) ^ V'.card else 0) := by
      intro f1
      simp_rw [hcond f1, hweight_fb]
      by_cases hf1 : ∀ v : V'Type, (fa^[m]) (f1 v) = (g v).1
      · simp only [if_pos hf1]
        have hsum_const : ∑ _f2 : {v : Fin n // v ∉ V'} → Fin n,
            (((n : ℝ)⁻¹) ^ V'.card * ((n : ℝ)⁻¹) ^ (n - V'.card)) =
            ((n : ℝ) ^ (n - V'.card)) * (((n : ℝ)⁻¹) ^ V'.card * ((n : ℝ)⁻¹) ^ (n - V'.card)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, Nat.cast_pow]
        rw [hsum_const]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
        calc ((n : ℝ) ^ (n - V'.card)) * (((n : ℝ)⁻¹) ^ V'.card * ((n : ℝ)⁻¹) ^ (n - V'.card))
            = ((n : ℝ)⁻¹) ^ V'.card * ((n : ℝ) * (n : ℝ)⁻¹) ^ (n - V'.card) := by rw [mul_pow]; ring
          _ = ((n : ℝ)⁻¹) ^ V'.card := by rw [mul_inv_cancel₀ (ne_of_gt hn_pos), one_pow, mul_one]
      · simp [hf1]
    simp_rw [hinner]
    have hfactor : ∀ f1 : V'Type → Fin n,
        (if ∀ v : V'Type, (fa^[m]) (f1 v) = (g v).1 then ((n : ℝ)⁻¹) ^ V'.card else 0) =
          ∏ v : V'Type, if (fa^[m]) (f1 v) = (g v).1 then (n : ℝ)⁻¹ else 0 := by
      intro f1
      by_cases h : ∀ v : V'Type, (fa^[m]) (f1 v) = (g v).1
      · rw [if_pos h]
        have hprod : ∏ v : V'Type, (if (fa^[m]) (f1 v) = (g v).1 then (n : ℝ)⁻¹ else 0) =
            ∏ _v : V'Type, (n : ℝ)⁻¹ :=
          Finset.prod_congr rfl (fun v _ => if_pos (h v))
        rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      · rw [if_neg h]
        push Not at h
        rcases h with ⟨v, hv⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun (v : V'Type) (u : Fin n) => if (fa^[m]) u = (g v).1 then (n : ℝ)⁻¹ else 0)]
    dsimp only [inhomMapProb, FinProb.pi, p']
    apply Finset.prod_congr rfl; intro v _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  -- Sum hfiber over all g with t < (iterImage g L).card
  unfold FinProb.prob
  have hpart : ∀ fb : Fin n → Fin n,
      t < ((imageSet (fun c => if c then fb else fa)
        (List.replicate m false ++ (List.replicate L (true :: List.replicate m false)).flatten)
        Finset.univ).card : ℝ) ↔ t < ((iterImage (mkG fb) L).card : ℝ) := by
    intro fb; rw [hcard_eq fb]
  calc ∑ fb ∈ Finset.univ.filter (fun fb => t < ((imageSet (fun c => if c then fb else fa)
          (List.replicate m false ++ (List.replicate L (true :: List.replicate m false)).flatten)
          Finset.univ).card : ℝ)), (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb
      = ∑ fb ∈ (Finset.univ.filter (fun g : V'Type → V'Type => t < ((iterImage g L).card : ℝ))).biUnion
          (fun g => Finset.univ.filter (fun fb => mkG fb = g)),
          (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb := by
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext fb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hpart fb]
        exact ⟨fun h => ⟨mkG fb, h, rfl⟩, fun ⟨g, hg, hEq⟩ => hEq ▸ hg⟩
    _ = ∑ g ∈ Finset.univ.filter (fun g : V'Type → V'Type => t < ((iterImage g L).card : ℝ)),
          ∑ fb ∈ Finset.univ.filter (fun fb => mkG fb = g),
            (inhomMapProb (FinProb.uniform (Ω := Fin n))).weight fb := by
        rw [Finset.sum_biUnion]
        intro g₁ _ g₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]; intro fb h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ = ∑ g ∈ Finset.univ.filter (fun g : V'Type → V'Type => t < ((iterImage g L).card : ℝ)),
          (inhomMapProb p').weight g := Finset.sum_congr rfl (fun g _ => hfiber g)

private lemma phase1_y_bounds {n : ℕ} (hn : N0 ≤ n) :
    let y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 28)
    237000 ≤ y ∧
    y ^ 28 = (n : ℝ) ∧
    y ^ 14 = Real.sqrt (n : ℝ) ∧
    y ^ 9 = (n : ℝ) ^ ((9 : ℝ) / 28) ∧
    y ^ 19 = (n : ℝ) ^ ((19 : ℝ) / 28) ∧
    Real.exp (-y / 72) ≤ 1 / ((n : ℝ) ^ 5) ∧
    Real.exp (-(y ^ 4) / (108 * (C1Base : ℝ) ^ 3)) ≤ 1 / ((n : ℝ) ^ 5) := by
  dsimp only
  set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 28)
  have hn_ge_pow : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by
    have : 2 ^ 500 ≤ n := hn
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge_pow
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy_ge : 237000 ≤ y := by
    have h1 : ((2 : ℝ) ^ (500 : ℕ)) ^ ((1 : ℝ) / 28) ≤ y :=
      Real.rpow_le_rpow (by positivity) hn_ge_pow (by norm_num)
    have h2 : ((2 : ℝ) ^ (500 : ℕ)) ^ ((1 : ℝ) / 28) = (2 : ℝ) ^ ((17 : ℝ)) * (2 : ℝ) ^ ((6 : ℝ) / 7) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; norm_num
    have h3 : (181 / 100 : ℝ) ≤ (2 : ℝ) ^ ((6 : ℝ) / 7) := by
      have hpow : ((181 / 100 : ℝ)) ^ (7 : ℕ) ≤ ((2 : ℝ) ^ ((6 : ℝ) / 7)) ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((6 : ℝ) / 7)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : (6 : ℝ) / 7 * (7 : ℕ) = (6 : ℕ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        norm_num
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 7 ≠ 0)
      linarith
    have h217 : (2 : ℝ) ^ (17 : ℝ) = 131072 := by
      rw [show (17 : ℝ) = (17 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2, h217] at h1
    nlinarith
  have hy28 : y ^ 28 = (n : ℝ) := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have hy14 : y ^ 14 = Real.sqrt (n : ℝ) := by
    dsimp only [y]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1; norm_num
  have hy9 : y ^ 9 = (n : ℝ) ^ ((9 : ℝ) / 28) := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1; norm_num
  have hy19 : y ^ 19 = (n : ℝ) ^ ((19 : ℝ) / 28) := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1; norm_num
  have hlog_n : Real.log (n : ℝ) = 28 * Real.log y := by
    rw [← hy28, Real.log_pow]; norm_num
  have hinv_n5 : 1 / ((n : ℝ) ^ 5) = Real.exp (-5 * Real.log (n : ℝ)) := by
    rw [one_div, ← Real.exp_log (pow_pos hn_pos 5), ← Real.exp_neg, Real.log_pow]
    congr 1; ring
  have hlog_y_bound : Real.log y ≤ 12.6 + y / 237000 - 1 := by
    have h1 : Real.log y = Real.log 237000 + Real.log (y / 237000) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; field_simp
    have h2 : Real.log (y / 237000) ≤ y / 237000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h3 : Real.log 237000 ≤ 12.6 := by
      have ha : (237000 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) := by norm_num
      have hb := Real.log_le_log (by norm_num) ha
      rw [Real.log_pow] at hb
      have hlog2 := Real.log_two_lt_d9
      push_cast at hb
      linarith
    linarith
  have hexp1 : Real.exp (-y / 72) ≤ 1 / ((n : ℝ) ^ 5) := by
    rw [hinv_n5]
    apply Real.exp_le_exp.mpr
    rw [hlog_n]
    linarith
  have hexp2 : Real.exp (-(y ^ 4) / (108 * (C1Base : ℝ) ^ 3)) ≤ 1 / ((n : ℝ) ^ 5) := by
    rw [hinv_n5]
    apply Real.exp_le_exp.mpr
    have hlog_y4 : Real.log (n : ℝ) ≤ 346.6 + 7 * (y ^ 4 / (237000 : ℝ) ^ 4 - 1) := by
      have h1 : Real.log (n : ℝ) = 7 * Real.log (y ^ 4) := by
        rw [hlog_n, Real.log_pow]; push_cast; ring
      have h2 : Real.log (y ^ 4) = Real.log ((237000 : ℝ) ^ 4) + Real.log (y ^ 4 / (237000 : ℝ) ^ 4) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp
      have h3 : Real.log (y ^ 4 / (237000 : ℝ) ^ 4) ≤ y ^ 4 / (237000 : ℝ) ^ 4 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h4 : 7 * Real.log ((237000 : ℝ) ^ 4) ≤ 346.6 := by
        have hpow : (237000 : ℝ) ^ (7 : ℕ) ≤ (2 : ℝ) ^ (125 : ℕ) := by norm_num
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow, Real.log_pow] at hlog
        have hlog2 := Real.log_two_lt_d9
        rw [Real.log_pow]
        push_cast at hlog ⊢
        linarith
      linarith
    have h5log : 5 * Real.log (n : ℝ) ≤ y ^ 4 / (108 * (C1Base : ℝ) ^ 3) := by
      have hy4_ge : (237000 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy_ge 4
      have hC1 : (C1Base : ℝ) = 248963 := by norm_num [C1Base]
      rw [hC1]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 108 * 248963 ^ 3)]
      linarith
    rw [neg_div]
    linarith
  exact ⟨hy_ge, hy28, hy14, hy9, hy19, hexp1, hexp2⟩

private lemma phase1_event1_tail {n : ℕ} [NeZero n] {y : ℝ}
    (hy_ge : 237000 ≤ y) (hy28 : y ^ 28 = (n : ℝ)) (hy14 : y ^ 14 = Real.sqrt (n : ℝ))
    (hy9 : y ^ 9 = (n : ℝ) ^ ((9 : ℝ) / 28))
    (hexp1 : Real.exp (-y / 72) ≤ 1 / ((n : ℝ) ^ 5)) :
    (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob
      (fun fa => (260 / 100 : ℝ) * (n : ℝ) / (mPhase1 n : ℝ) < ((iterImage fa (mPhase1 n)).card : ℝ)) ≤
      1 / ((n : ℝ) ^ 5) := by
  have hy_pos : 0 < y := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [← hy28]; positivity
  set m := mPhase1 n
  have hm_le : (m : ℝ) ≤ y ^ 9 := by rw [hy9]; exact Nat.floor_le (by positivity)
  have hm_gt : y ^ 9 - 1 < (m : ℝ) := by rw [hy9]; exact Nat.sub_one_lt_floor _
  have hy4_ge : (10 : ℝ) ^ 20 ≤ y ^ 4 := by
    have h1 : (237000 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy_ge 4
    have h2 : (10 : ℝ) ^ 20 ≤ (237000 : ℝ) ^ 4 := by norm_num
    linarith
  have hy5_ge : (10 : ℝ) ^ 25 ≤ y ^ 5 := by
    have h1 : (10 : ℝ) ^ 20 * 237000 ≤ y ^ 4 * y :=
      mul_le_mul hy4_ge hy_ge (by norm_num) (by positivity)
    have h2 : (10 : ℝ) ^ 25 ≤ (10 : ℝ) ^ 20 * 237000 := by norm_num
    have h3 : y ^ 4 * y = y ^ 5 := by ring
    linarith
  have hy9_ge : (10 : ℝ) ^ 45 ≤ y ^ 9 := by
    have h1 : (10 : ℝ) ^ 20 * (10 : ℝ) ^ 25 ≤ y ^ 4 * y ^ 5 :=
      mul_le_mul hy4_ge hy5_ge (by positivity) (by positivity)
    have h2 : (10 : ℝ) ^ 45 = (10 : ℝ) ^ 20 * (10 : ℝ) ^ 25 := by norm_num
    have h3 : y ^ 4 * y ^ 5 = y ^ 9 := by ring
    linarith
  have hm_ge : (999 / 1000 : ℝ) * y ^ 9 ≤ (m : ℝ) := by
    have : (1 : ℝ) ≤ (1 / 1000 : ℝ) * y ^ 9 := by linarith
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [hm_ge, hy9_ge]
  have hm_add1_le : (m : ℝ) + 1 ≤ (1001 / 1000 : ℝ) * (m : ℝ) := by
    have : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (m : ℝ) := by linarith
    linarith
  set μ₁ := (inhomMapProb (FinProb.uniform (Ω := Fin n))).expect (fun f => ((iterImage f m).card : ℝ))
  set t₁ : ℝ := (59 / 100 : ℝ) * (n : ℝ) / (m : ℝ)
  have ht₁_pos : 0 < t₁ := by positivity
  have hμ₁_le : μ₁ ≤ (201 / 100 : ℝ) * (n : ℝ) / (m : ℝ) := by
    have h0 := expect_card_iterImage_le (FinProb.uniform (Ω := Fin n)) m
    rw [Fintype.card_fin] at h0
    have hterm1 : 2 * (n : ℝ) / ((m : ℝ) + 2) ≤ 2 * (n : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hm_pos (by linarith)
    have hterm2 : 3 * Real.sqrt (n : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, ← hy14, ← hy28]
      have h1 : 3 * y ^ 14 * (m : ℝ) ≤ 3 * y ^ 14 * y ^ 9 :=
        mul_le_mul_of_nonneg_left hm_le (by positivity)
      have h2 : 3 * y ^ 23 ≤ (1 / 100 : ℝ) * y ^ 28 := by
        have hc : (300 : ℝ) ≤ y ^ 5 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) * y ^ 23)
        have hl : 300 * ((1 / 100 : ℝ) * y ^ 23) = 3 * y ^ 23 := by ring
        have hr : y ^ 5 * ((1 / 100 : ℝ) * y ^ 23) = (1 / 100 : ℝ) * y ^ 28 := by ring
        linarith
      have h3 : 3 * y ^ 14 * y ^ 9 = 3 * y ^ 23 := by ring
      linarith
    have hcomb : 2 * (n : ℝ) / (m : ℝ) + (1 / 100 : ℝ) * (n : ℝ) / (m : ℝ) = (201 / 100 : ℝ) * (n : ℝ) / (m : ℝ) := by ring
    linarith
  have hmono : (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob
        (fun fa => (260 / 100 : ℝ) * (n : ℝ) / (m : ℝ) < ((iterImage fa m).card : ℝ)) ≤
      (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob (fun f => μ₁ + t₁ ≤ ((iterImage f m).card : ℝ)) := by
    apply FinProb.prob_mono
    intro f hf
    have hcomb : (201 / 100 : ℝ) * (n : ℝ) / (m : ℝ) + (59 / 100 : ℝ) * (n : ℝ) / (m : ℝ) = (260 / 100 : ℝ) * (n : ℝ) / (m : ℝ) := by ring
    have : μ₁ + t₁ ≤ (260 / 100 : ℝ) * (n : ℝ) / (m : ℝ) := by dsimp only [t₁]; linarith
    linarith
  have htail := iterImage_exp_tail (FinProb.uniform (Ω := Fin n)) m ht₁_pos
  rw [Fintype.card_fin] at htail
  have hAm_le : mlsiProxy n m ≤ (102 / 100 : ℝ) * (m : ℝ) * (n : ℝ) := by
    unfold mlsiProxy
    have h1 : ((m : ℝ) + 1) * (n : ℝ) ≤ (1001 / 1000 : ℝ) * (m : ℝ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hm_add1_le (le_of_lt hn_pos); linarith
    have h2 : 2 * ((m : ℝ) + 1) ^ 2 * Real.sqrt (n : ℝ) ≤ (1 / 100 : ℝ) * (m : ℝ) * (n : ℝ) := by
      have hsq : ((m : ℝ) + 1) ^ 2 ≤ 2 * (m : ℝ) * y ^ 9 := by
        have hma : (m : ℝ) + 1 ≤ (1001 / 1000 : ℝ) * (m : ℝ) := hm_add1_le
        have hmb : (m : ℝ) + 1 ≤ (1001 / 1000 : ℝ) * y ^ 9 := by linarith
        have hprod := mul_le_mul hma hmb (by positivity) (by positivity)
        have hcoef : ((1001 / 1000 : ℝ) * (m : ℝ)) * ((1001 / 1000 : ℝ) * y ^ 9) ≤ 2 * (m : ℝ) * y ^ 9 := by
          have hc : (1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) ≤ 2 := by norm_num
          have h := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (m : ℝ) * y ^ 9)
          linarith
        linarith
      have hmul1 : 2 * ((m : ℝ) + 1) ^ 2 * Real.sqrt (n : ℝ) ≤ 4 * (m : ℝ) * y ^ 9 * y ^ 14 := by
        rw [← hy14]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : (0 : ℝ) ≤ y ^ 14)
        linarith
      have hmul2 : 4 * (m : ℝ) * y ^ 9 * y ^ 14 ≤ (1 / 100 : ℝ) * (m : ℝ) * (n : ℝ) := by
        rw [← hy28]
        have hc : (400 : ℝ) ≤ y ^ 5 := by linarith
        have h := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) * (m : ℝ) * y ^ 23)
        have hl : 400 * ((1 / 100 : ℝ) * (m : ℝ) * y ^ 23) = 4 * (m : ℝ) * y ^ 9 * y ^ 14 := by ring
        have hr : y ^ 5 * ((1 / 100 : ℝ) * (m : ℝ) * y ^ 23) = (1 / 100 : ℝ) * (m : ℝ) * y ^ 28 := by ring
        linarith
      linarith
    linarith
  have hAm_pos : 0 < mlsiProxy n m := by unfold mlsiProxy; positivity
  have hn_div_m3 : y ≤ (n : ℝ) / ((m : ℝ) ^ 3) := by
    rw [le_div_iff₀ (pow_pos hm_pos 3), ← hy28]
    have hm3 : (m : ℝ) ^ 3 ≤ (y ^ 9) ^ 3 := pow_le_pow_left₀ (le_of_lt hm_pos) hm_le 3
    have h1 := mul_le_mul_of_nonneg_left hm3 (le_of_lt hy_pos)
    have h2 : y * (y ^ 9) ^ 3 = y ^ 28 := by ring
    linarith
  have hexp_ge : y / 72 ≤ min (t₁ ^ 2 / (24 * mlsiProxy n m)) (t₁ / (32 * ((m : ℝ) + 1) ^ 2)) := by
    apply le_min
    · have hden : 24 * mlsiProxy n m ≤ 24 * ((102 / 100 : ℝ) * (m : ℝ) * (n : ℝ)) := by linarith
      have h1 : t₁ ^ 2 / (24 * ((102 / 100 : ℝ) * (m : ℝ) * (n : ℝ))) ≤ t₁ ^ 2 / (24 * mlsiProxy n m) :=
        div_le_div_of_nonneg_left (sq_nonneg t₁) (by positivity) hden
      have h2 : t₁ ^ 2 / (24 * ((102 / 100 : ℝ) * (m : ℝ) * (n : ℝ))) =
          (3481 / 244800 : ℝ) * ((n : ℝ) / ((m : ℝ) ^ 3)) := by
        dsimp only [t₁]; field_simp [ne_of_gt hm_pos, ne_of_gt hn_pos]; ring
      have h3 : (1 / 72 : ℝ) * y ≤ (3481 / 244800 : ℝ) * ((n : ℝ) / ((m : ℝ) ^ 3)) := by
        have hc : (1 / 72 : ℝ) ≤ (3481 / 244800 : ℝ) := by norm_num
        exact mul_le_mul hc hn_div_m3 (le_of_lt hy_pos) (by norm_num)
      linarith
    · have hsq : ((m : ℝ) + 1) ^ 2 ≤ ((1001 / 1000 : ℝ) * (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_add1_le 2
      have h1 : t₁ / (32 * ((1001 / 1000 : ℝ) * (m : ℝ)) ^ 2) ≤ t₁ / (32 * ((m : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt ht₁_pos) (by positivity) (by linarith)
      have h2 : t₁ / (32 * ((1001 / 1000 : ℝ) * (m : ℝ)) ^ 2) =
          (590000 / 32064032 : ℝ) * ((n : ℝ) / ((m : ℝ) ^ 3)) := by
        dsimp only [t₁]; field_simp [ne_of_gt hm_pos]; ring
      have h3 : (1 / 72 : ℝ) * y ≤ (590000 / 32064032 : ℝ) * ((n : ℝ) / ((m : ℝ) ^ 3)) := by
        have hc : (1 / 72 : ℝ) ≤ (590000 / 32064032 : ℝ) := by norm_num
        exact mul_le_mul hc hn_div_m3 (le_of_lt hy_pos) (by norm_num)
      linarith
  calc (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob
        (fun fa => (260 / 100 : ℝ) * (n : ℝ) / (m : ℝ) < ((iterImage fa m).card : ℝ))
      ≤ (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob (fun f => μ₁ + t₁ ≤ ((iterImage f m).card : ℝ)) := hmono
    _ ≤ Real.exp (-min (t₁ ^ 2 / (24 * mlsiProxy n m)) (t₁ / (32 * ((m : ℝ) + 1) ^ 2))) := htail
    _ ≤ Real.exp (-y / 72) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    _ ≤ 1 / ((n : ℝ) ^ 5) := hexp1

set_option maxHeartbeats 400000 in
private lemma phase1_event2_tail {n : ℕ} [NeZero n] {y : ℝ}
    (hy_ge : 237000 ≤ y) (hy28 : y ^ 28 = (n : ℝ)) (hy14 : y ^ 14 = Real.sqrt (n : ℝ))
    (hy9 : y ^ 9 = (n : ℝ) ^ ((9 : ℝ) / 28))
    (hexp2 : Real.exp (-(y ^ 4) / (108 * (C1Base : ℝ) ^ 3)) ≤ 1 / ((n : ℝ) ^ 5))
    (fa : Fin n → Fin n)
    (hV'_le : ((iterImage fa (mPhase1 n)).card : ℝ) ≤ (260 / 100 : ℝ) * (n : ℝ) / (mPhase1 n : ℝ)) :
    (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob (fun fb =>
      delta0Base * Real.sqrt n <
        ((imageSet (fun c => if c then fb else fa) (phase1Word n C1Base) Finset.univ).card : ℝ)) ≤
      1 / ((n : ℝ) ^ 5) := by
  have hy_pos : 0 < y := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [← hy28]; positivity
  set m := mPhase1 n
  have hm_le : (m : ℝ) ≤ y ^ 9 := by rw [hy9]; exact Nat.floor_le (by positivity)
  have hm_gt : y ^ 9 - 1 < (m : ℝ) := by rw [hy9]; exact Nat.sub_one_lt_floor _
  have hy4_ge : (10 : ℝ) ^ 20 ≤ y ^ 4 := by
    have h1 : (237000 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy_ge 4
    have h2 : (10 : ℝ) ^ 20 ≤ (237000 : ℝ) ^ 4 := by norm_num
    linarith
  have hy5_ge : (10 : ℝ) ^ 25 ≤ y ^ 5 := by
    have h1 : (10 : ℝ) ^ 20 * 237000 ≤ y ^ 4 * y :=
      mul_le_mul hy4_ge hy_ge (by norm_num) (by positivity)
    have h2 : (10 : ℝ) ^ 25 ≤ (10 : ℝ) ^ 20 * 237000 := by norm_num
    have h3 : y ^ 4 * y = y ^ 5 := by ring
    linarith
  have hy9_ge : (10 : ℝ) ^ 45 ≤ y ^ 9 := by
    have h1 : (10 : ℝ) ^ 20 * (10 : ℝ) ^ 25 ≤ y ^ 4 * y ^ 5 :=
      mul_le_mul hy4_ge hy5_ge (by positivity) (by positivity)
    have h2 : (10 : ℝ) ^ 45 = (10 : ℝ) ^ 20 * (10 : ℝ) ^ 25 := by norm_num
    have h3 : y ^ 4 * y ^ 5 = y ^ 9 := by ring
    linarith
  have hm_ge : (999 / 1000 : ℝ) * y ^ 9 ≤ (m : ℝ) := by
    have : (1 : ℝ) ≤ (1 / 1000 : ℝ) * y ^ 9 := by linarith
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [hm_ge, hy9_ge]
  have hC1_eq : (C1Base : ℝ) = 248963 := by norm_num [C1Base]
  have hC1_pos : (0 : ℝ) < (C1Base : ℝ) := by rw [hC1_eq]; norm_num
  have hL1_lt : (L1Prime n C1Base : ℝ) < (C1Base : ℝ) * Real.sqrt n / (m : ℝ) + 1 := by
    unfold L1Prime; exact Nat.ceil_lt_add_one (by positivity)
  have hL1_ge : (C1Base : ℝ) * Real.sqrt n / (m : ℝ) ≤ (L1Prime n C1Base : ℝ) := by
    unfold L1Prime; exact Nat.le_ceil _
  have hpush := phase1_pushforward_law fa m (L1Prime n C1Base) (delta0Base * Real.sqrt n)
  dsimp only [phase1Word]
  change (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob (fun fb =>
    delta0Base * Real.sqrt n <
      ((imageSet (fun c => if c then fb else fa)
        (List.replicate m false ++ (List.replicate (L1Prime n C1Base) (true :: List.replicate m false)).flatten)
        Finset.univ).card : ℝ)) ≤ 1 / ((n : ℝ) ^ 5)
  rw [hpush]
  set V' := iterImage fa m
  let V'Type := {v : Fin n // v ∈ V'}
  let p' : FinProb V'Type :=
    { weight := fun v => ((Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card : ℝ) / (n : ℝ)
      nonneg := fun _ => by positivity
      sum_one := by
        rw [← Finset.sum_div]
        have hsum : ∑ v : V'Type, ((Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card : ℝ) = (n : ℝ) := by
          have hnat : ∑ v : V'Type, (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card = n := by
            have h1 : ∑ v : V'Type, (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v.1)).card =
                ∑ v ∈ V', (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v)).card :=
              (Finset.sum_subtype V' (fun _ => Iff.rfl) (fun v => (Finset.univ.filter (fun u : Fin n => (fa^[m]) u = v)).card)).symm
            rw [h1, ← Finset.card_eq_sum_card_fiberwise (f := fa^[m]) (s := Finset.univ) (t := V')
              (fun u _ => Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)]
            simp
          exact_mod_cast hnat
        rw [hsum, div_self (ne_of_gt hn_pos)] }
  set L := L1Prime n C1Base
  set N' := Fintype.card V'Type
  have hN'_eq : N' = V'.card := Fintype.card_coe V'
  have hN'_le : (N' : ℝ) ≤ (260 / 100 : ℝ) * (n : ℝ) / (m : ℝ) := by rw [hN'_eq]; exact hV'_le
  set μ₂ := (inhomMapProb p').expect (fun g => ((iterImage g L).card : ℝ))
  set t₂ : ℝ := (77 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ)
  have ht₂_pos : 0 < t₂ := by positivity
  have hsqrt_N'_le : 3 * Real.sqrt (N' : ℝ) ≤ (3 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) := by
    have hsq : (3 * Real.sqrt (N' : ℝ)) ^ 2 ≤ ((3 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N'), div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      rw [le_div_iff₀ (pow_pos hC1_pos 2)]
      have h1 : 9 * (N' : ℝ) * (C1Base : ℝ) ^ 2 ≤ 9 * ((260 / 100 : ℝ) * (n : ℝ) / (m : ℝ)) * (C1Base : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN'_le (by norm_num)) (sq_nonneg _)
      have h2 : 9 * ((260 / 100 : ℝ) * (n : ℝ) / (m : ℝ)) * (C1Base : ℝ) ^ 2 ≤ (9 / 10000 : ℝ) * (n : ℝ) := by
        have hsimp : 9 * ((260 / 100 : ℝ) * (n : ℝ) / (m : ℝ)) * (C1Base : ℝ) ^ 2 =
            (234 / 10 : ℝ) * (C1Base : ℝ) ^ 2 * (n : ℝ) / (m : ℝ) := by ring
        rw [hsimp, div_le_iff₀ hm_pos]
        have hc : (234 / 10 : ℝ) * 248963 ^ 2 ≤ (9 / 10000 : ℝ) * ((999 / 1000 : ℝ) * (10 : ℝ) ^ 45) := by norm_num
        have hm_huge : (999 / 1000 : ℝ) * (10 : ℝ) ^ 45 ≤ (m : ℝ) := by linarith
        have h3 : (234 / 10 : ℝ) * 248963 ^ 2 ≤ (9 / 10000 : ℝ) * (m : ℝ) := by linarith
        rw [hC1_eq]
        have hmul := mul_le_mul_of_nonneg_right h3 (le_of_lt hn_pos)
        linarith
      linarith
    have hnonneg : 0 ≤ (3 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg (N' : ℝ)]
  have hμ₂_le : μ₂ ≤ (523 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) := by
    have h0 := expect_card_iterImage_le p' L
    have hterm2 : 2 * (N' : ℝ) / ((L : ℝ) + 2) ≤ (520 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) := by
      have hL_pos : (0 : ℝ) < (C1Base : ℝ) * Real.sqrt n / (m : ℝ) := by positivity
      have h1 : 2 * (N' : ℝ) / ((L : ℝ) + 2) ≤ 2 * ((260 / 100 : ℝ) * (n : ℝ) / (m : ℝ)) / ((C1Base : ℝ) * Real.sqrt n / (m : ℝ)) :=
        div_le_div₀ (by positivity) (by linarith) hL_pos (by linarith)
      have h2 : 2 * ((260 / 100 : ℝ) * (n : ℝ) / (m : ℝ)) / ((C1Base : ℝ) * Real.sqrt n / (m : ℝ)) =
          (520 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
        field_simp [ne_of_gt hm_pos, ne_of_gt hC1_pos, ne_of_gt (Real.sqrt_pos.mpr hn_pos)]
        nlinarith
      linarith
    have hcomb : (3 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) + (520 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) =
        (523 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) := by ring
    linarith
  have hdelta_ge : μ₂ + t₂ ≤ delta0Base * Real.sqrt n := by
    have h6 : (6 : ℝ) / (C1Base : ℝ) ≤ delta0Base := by
      unfold delta0Base; rw [hC1_eq]; norm_num
    have hmul := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg (n : ℝ))
    have hcomb : (523 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) + (77 / 100 : ℝ) * Real.sqrt n / (C1Base : ℝ) =
        (6 : ℝ) / (C1Base : ℝ) * Real.sqrt n := by ring
    dsimp only [t₂]
    linarith
  have hmono : (inhomMapProb p').prob (fun g => delta0Base * Real.sqrt n < ((iterImage g L).card : ℝ)) ≤
      (inhomMapProb p').prob (fun g => μ₂ + t₂ ≤ ((iterImage g L).card : ℝ)) := by
    apply FinProb.prob_mono
    intro g hg; linarith
  have htail := iterImage_exp_tail p' L ht₂_pos
  have hL1_add1_le : (L : ℝ) + 1 ≤ (1002 / 1000 : ℝ) * ((C1Base : ℝ) * Real.sqrt n / (m : ℝ)) := by
    have hbig : (2 : ℝ) ≤ (2 / 1000 : ℝ) * ((C1Base : ℝ) * Real.sqrt n / (m : ℝ)) := by
      have h1 : (C1Base : ℝ) * y ^ 5 ≤ (C1Base : ℝ) * Real.sqrt n / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos, ← hy14]
        have := mul_le_mul_of_nonneg_left hm_le (by positivity : (0 : ℝ) ≤ (C1Base : ℝ) * y ^ 5)
        have heq : (C1Base : ℝ) * y ^ 5 * y ^ 9 = (C1Base : ℝ) * y ^ 14 := by ring
        linarith
      rw [hC1_eq] at h1 ⊢
      linarith
    linarith
  have hAL_le : mlsiProxy N' L ≤ (264 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) := by
    unfold mlsiProxy
    have h1 : ((L : ℝ) + 1) * (N' : ℝ) ≤ (261 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) := by
      have hmul := mul_le_mul hL1_add1_le hN'_le (Nat.cast_nonneg N') (by positivity)
      have hsimp : (1002 / 1000 : ℝ) * ((C1Base : ℝ) * Real.sqrt n / (m : ℝ)) * ((260 / 100 : ℝ) * (n : ℝ) / (m : ℝ)) =
          (26052 / 10000 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) := by ring
      rw [hsimp] at hmul
      have hcoef : (26052 / 10000 : ℝ) ≤ (261 / 100 : ℝ) := by norm_num
      have h2 := mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2))
      have ha1 : (26052 / 10000 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) =
          (26052 / 10000 : ℝ) * ((C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2)) := by ring
      have ha2 : (261 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) =
          (261 / 100 : ℝ) * ((C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2)) := by ring
      linarith
    have h2 : 2 * ((L : ℝ) + 1) ^ 2 * Real.sqrt (N' : ℝ) ≤
        (3 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) := by
      have hsqL : ((L : ℝ) + 1) ^ 2 ≤ 2 * ((C1Base : ℝ) ^ 2 * (n : ℝ) / ((m : ℝ) ^ 2)) := by
        have h := pow_le_pow_left₀ (by positivity) hL1_add1_le 2
        have hsq_rhs : ((1002 / 1000 : ℝ) * ((C1Base : ℝ) * Real.sqrt n / (m : ℝ))) ^ 2 =
            (1002 / 1000 : ℝ) ^ 2 * ((C1Base : ℝ) ^ 2 * (n : ℝ) / ((m : ℝ) ^ 2)) := by
          rw [mul_pow]; congr 1
          rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        rw [hsq_rhs] at h
        have hc : ((1002 / 1000 : ℝ)) ^ 2 ≤ 2 := by norm_num
        have h' := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (C1Base : ℝ) ^ 2 * (n : ℝ) / ((m : ℝ) ^ 2))
        linarith
      have hsqrtN' : Real.sqrt (N' : ℝ) ≤ 2 * y ^ 10 := by
        have hsq : (N' : ℝ) ≤ (2 * y ^ 10) ^ 2 := by
          have h1 : (260 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ≤ 4 * y ^ 19 := by
            rw [div_le_iff₀ hm_pos, ← hy28]
            have h := mul_le_mul_of_nonneg_left hm_ge (by positivity : (0 : ℝ) ≤ 4 * y ^ 19)
            have heq : 4 * y ^ 19 * ((999 / 1000 : ℝ) * y ^ 9) = (3996 / 1000 : ℝ) * y ^ 28 := by ring
            linarith
          have h2 : 4 * y ^ 19 ≤ 4 * y ^ 20 := by
            have h := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ y) (by positivity : (0 : ℝ) ≤ 4 * y ^ 19)
            have heq : 4 * y ^ 19 * y = 4 * y ^ 20 := by ring
            linarith
          have h3 : (2 * y ^ 10) ^ 2 = 4 * y ^ 20 := by ring
          linarith
        have h := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at h
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hsqL (by norm_num : (0 : ℝ) ≤ 2)) hsqrtN'
        (Real.sqrt_nonneg _) (by positivity)
      have hbound : 2 * (2 * ((C1Base : ℝ) ^ 2 * (n : ℝ) / ((m : ℝ) ^ 2))) * (2 * y ^ 10) ≤
          (3 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) := by
        rw [← hy14]
        have h1 : (8 : ℝ) * (C1Base : ℝ) ≤ (3 / 100 : ℝ) * y ^ 4 := by
          rw [hC1_eq]; linarith
        have hfac := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (C1Base : ℝ) * (n : ℝ) * y ^ 10 / ((m : ℝ) ^ 2))
        have hl : 8 * (C1Base : ℝ) * ((C1Base : ℝ) * (n : ℝ) * y ^ 10 / ((m : ℝ) ^ 2)) =
            2 * (2 * ((C1Base : ℝ) ^ 2 * (n : ℝ) / ((m : ℝ) ^ 2))) * (2 * y ^ 10) := by ring
        have hr : (3 / 100 : ℝ) * y ^ 4 * ((C1Base : ℝ) * (n : ℝ) * y ^ 10 / ((m : ℝ) ^ 2)) =
            (3 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * y ^ 14 / ((m : ℝ) ^ 2) := by ring
        linarith
      linarith
    have hcomb : (261 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) +
        (3 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) =
        (264 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2) := by ring
    linarith
  have hAL_pos : 0 < mlsiProxy N' L := by
    have hN'_pos : 0 < N' := by
      rw [hN'_eq]
      exact Finset.card_pos.mpr ⟨(fa^[m]) 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    unfold mlsiProxy; positivity
  have hm2_div_sqrt : (999 / 1000 : ℝ) ^ 2 * y ^ 4 ≤ ((m : ℝ) ^ 2) / Real.sqrt n := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos), ← hy14]
    have hsq : ((999 / 1000 : ℝ) * y ^ 9) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm_ge 2
    have heq : (999 / 1000 : ℝ) ^ 2 * y ^ 4 * y ^ 14 = ((999 / 1000 : ℝ) * y ^ 9) ^ 2 := by ring
    linarith
  have hexp_ge : y ^ 4 / (108 * (C1Base : ℝ) ^ 3) ≤
      min (t₂ ^ 2 / (24 * mlsiProxy N' L)) (t₂ / (32 * ((L : ℝ) + 1) ^ 2)) := by
    apply le_min
    · have hden : 24 * mlsiProxy N' L ≤
          24 * ((264 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2)) := by linarith
      have h1 : t₂ ^ 2 / (24 * ((264 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2))) ≤
          t₂ ^ 2 / (24 * mlsiProxy N' L) :=
        div_le_div_of_nonneg_left (sq_nonneg t₂) (by positivity) hden
      have h2 : t₂ ^ 2 / (24 * ((264 / 100 : ℝ) * (C1Base : ℝ) * (n : ℝ) * Real.sqrt n / ((m : ℝ) ^ 2))) =
          (5929 / 633600 : ℝ) * (((m : ℝ) ^ 2) / Real.sqrt n) / ((C1Base : ℝ) ^ 3) := by
        dsimp only [t₂]
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        field_simp [ne_of_gt hm_pos, ne_of_gt hC1_pos, ne_of_gt hn_pos, ne_of_gt (Real.sqrt_pos.mpr hn_pos)]
        ring
      have h3 : y ^ 4 / (108 * (C1Base : ℝ) ^ 3) ≤
          (5929 / 633600 : ℝ) * (((m : ℝ) ^ 2) / Real.sqrt n) / ((C1Base : ℝ) ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hc : (1 : ℝ) ≤ 108 * (5929 / 633600 : ℝ) * (999 / 1000 : ℝ) ^ 2 := by norm_num
        have hmul1 : y ^ 4 ≤ 108 * (5929 / 633600 : ℝ) * ((m : ℝ) ^ 2 / Real.sqrt n) := by
          have hA := mul_le_mul_of_nonneg_left hm2_div_sqrt (by norm_num : (0 : ℝ) ≤ 108 * (5929 / 633600 : ℝ))
          have hB := mul_le_mul_of_nonneg_right hc (pow_nonneg (le_of_lt hy_pos) 4)
          linarith
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (pow_nonneg (le_of_lt hC1_pos) 3)
        linarith
      linarith
    · have hsqL : ((L : ℝ) + 1) ^ 2 ≤ ((1002 / 1000 : ℝ) * ((C1Base : ℝ) * Real.sqrt n / (m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL1_add1_le 2
      have h1 : t₂ / (32 * ((1002 / 1000 : ℝ) * ((C1Base : ℝ) * Real.sqrt n / (m : ℝ))) ^ 2) ≤
          t₂ / (32 * ((L : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left (le_of_lt ht₂_pos) (by positivity) (by linarith)
      have h2 : t₂ / (32 * ((1002 / 1000 : ℝ) * ((C1Base : ℝ) * Real.sqrt n / (m : ℝ))) ^ 2) =
          (770000 / 32128128 : ℝ) * (((m : ℝ) ^ 2) / Real.sqrt n) / ((C1Base : ℝ) ^ 3) := by
        dsimp only [t₂]
        have hsq_den : ((1002 / 1000 : ℝ) * ((C1Base : ℝ) * Real.sqrt n / (m : ℝ))) ^ 2 =
            (1002 / 1000 : ℝ) ^ 2 * ((C1Base : ℝ) ^ 2 * (n : ℝ) / ((m : ℝ) ^ 2)) := by
          rw [mul_pow]; congr 1
          rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        rw [hsq_den]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
        field_simp [ne_of_gt hm_pos, ne_of_gt hC1_pos, ne_of_gt hn_pos, ne_of_gt (Real.sqrt_pos.mpr hn_pos)]
        rw [Real.sq_sqrt (le_of_lt hn_pos)]; ring
      have h3 : y ^ 4 / (108 * (C1Base : ℝ) ^ 3) ≤
          (770000 / 32128128 : ℝ) * (((m : ℝ) ^ 2) / Real.sqrt n) / ((C1Base : ℝ) ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hc : (1 : ℝ) ≤ 108 * (770000 / 32128128 : ℝ) * (999 / 1000 : ℝ) ^ 2 := by norm_num
        have hmul1 : y ^ 4 ≤ 108 * (770000 / 32128128 : ℝ) * ((m : ℝ) ^ 2 / Real.sqrt n) := by
          have hA := mul_le_mul_of_nonneg_left hm2_div_sqrt (by norm_num : (0 : ℝ) ≤ 108 * (770000 / 32128128 : ℝ))
          have hB := mul_le_mul_of_nonneg_right hc (pow_nonneg (le_of_lt hy_pos) 4)
          linarith
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (pow_nonneg (le_of_lt hC1_pos) 3)
        linarith
      linarith
  calc (inhomMapProb p').prob (fun g => delta0Base * Real.sqrt n < ((iterImage g L).card : ℝ))
      ≤ (inhomMapProb p').prob (fun g => μ₂ + t₂ ≤ ((iterImage g L).card : ℝ)) := hmono
    _ ≤ Real.exp (-min (t₂ ^ 2 / (24 * mlsiProxy N' L)) (t₂ / (32 * ((L : ℝ) + 1) ^ 2))) := htail
    _ ≤ Real.exp (-(y ^ 4) / (108 * (C1Base : ℝ) ^ 3)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    _ ≤ 1 / ((n : ℝ) ^ 5) := hexp2

/-- Theorem 3.2(2) (Base-Ledger Specialization): For `n ≥ N₀ = 2^500`, the Phase 1 event
`|V'| ≤ 3 n^{19/28} ∧ |δ_{w₁}([n])| ≤ δ₀ √n` holds off probability `≤ 2 / n^5`, and
`|phase1Word n C1Base| ≤ C1Base √n + 3 n^{9/28}`. -/
theorem phase1_base_concentration (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    ((phase1Word n C1Base).length : ℝ) ≤
      (C1Base : ℝ) * Real.sqrt n + 3 * (n : ℝ) ^ ((9 : ℝ) / 28) ∧
    (dfaProb n).prob (fun A =>
      ¬ (((phase1VPrime A).card : ℝ) ≤ 3 * (n : ℝ) ^ ((19 : ℝ) / 28) ∧
         ((imageSet A (phase1Word n C1Base) Finset.univ).card : ℝ) ≤
           delta0Base * Real.sqrt n)) ≤
      2 / ((n : ℝ) ^ 5) := by
  set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 28)
  rcases phase1_y_bounds hn with ⟨hy_ge, hy28, hy14, hy9, hy19, hexp1, hexp2⟩
  clear hn
  have hy_pos : 0 < y := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [← hy28]; positivity
  set m := mPhase1 n
  have hm_le : (m : ℝ) ≤ y ^ 9 := by rw [hy9]; exact Nat.floor_le (by positivity)
  have hm_gt : y ^ 9 - 1 < (m : ℝ) := by rw [hy9]; exact Nat.sub_one_lt_floor _
  have hy4_ge : (10 : ℝ) ^ 20 ≤ y ^ 4 := by
    have h1 : (237000 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy_ge 4
    have h2 : (10 : ℝ) ^ 20 ≤ (237000 : ℝ) ^ 4 := by norm_num
    linarith
  have hy5_ge : (10 : ℝ) ^ 25 ≤ y ^ 5 := by
    have h1 : (10 : ℝ) ^ 20 * 237000 ≤ y ^ 4 * y :=
      mul_le_mul hy4_ge hy_ge (by norm_num) (by positivity)
    have h2 : (10 : ℝ) ^ 25 ≤ (10 : ℝ) ^ 20 * 237000 := by norm_num
    have h3 : y ^ 4 * y = y ^ 5 := by ring
    linarith
  have hy9_ge : (10 : ℝ) ^ 45 ≤ y ^ 9 := by
    have h1 : (10 : ℝ) ^ 20 * (10 : ℝ) ^ 25 ≤ y ^ 4 * y ^ 5 :=
      mul_le_mul hy4_ge hy5_ge (by positivity) (by positivity)
    have h2 : (10 : ℝ) ^ 45 = (10 : ℝ) ^ 20 * (10 : ℝ) ^ 25 := by norm_num
    have h3 : y ^ 4 * y ^ 5 = y ^ 9 := by ring
    linarith
  have hm_ge : (999 / 1000 : ℝ) * y ^ 9 ≤ (m : ℝ) := by
    have : (1 : ℝ) ≤ (1 / 1000 : ℝ) * y ^ 9 := by linarith
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [hm_ge, hy9_ge]
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hC1_eq : (C1Base : ℝ) = 248963 := by norm_num [C1Base]
  have hL1_lt : (L1Prime n C1Base : ℝ) < (C1Base : ℝ) * Real.sqrt n / (m : ℝ) + 1 := by
    unfold L1Prime; exact Nat.ceil_lt_add_one (by positivity)
  have hL1_le_y9 : (L1Prime n C1Base : ℝ) + 1 ≤ y ^ 9 := by
    have hdiv : (C1Base : ℝ) * Real.sqrt n / (m : ℝ) ≤ (1000 / 999 : ℝ) * (C1Base : ℝ) * y ^ 5 := by
      rw [← hy14, div_le_iff₀ hm_pos]
      have h1 : (1000 / 999 : ℝ) * (C1Base : ℝ) * y ^ 5 * ((999 / 1000 : ℝ) * y ^ 9) =
          (C1Base : ℝ) * y ^ 14 := by ring
      have h2 := mul_le_mul_of_nonneg_left hm_ge (by positivity : (0 : ℝ) ≤ (1000 / 999 : ℝ) * (C1Base : ℝ) * y ^ 5)
      linarith
    have hmul : (1000 / 999 : ℝ) * (C1Base : ℝ) * y ^ 5 + 2 ≤ y ^ 9 := by
      have h1 : ((1000 / 999 : ℝ) * 248963 + 2) * y ^ 5 ≤ y ^ 4 * y ^ 5 := by
        have hc : (1000 / 999 : ℝ) * 248963 + 2 ≤ (10 : ℝ) ^ 20 := by norm_num
        exact mul_le_mul_of_nonneg_right (le_trans hc hy4_ge) (by positivity)
      have h2 : y ^ 4 * y ^ 5 = y ^ 9 := by ring
      have h3 : (2 : ℝ) ≤ 2 * y ^ 5 := by linarith
      rw [hC1_eq]; linarith
    linarith
  have hlen : ((phase1Word n C1Base).length : ℝ) ≤
      (C1Base : ℝ) * Real.sqrt n + 3 * (n : ℝ) ^ ((9 : ℝ) / 28) := by
    have h1 := length_phase1Word_le n C1Base hm1
    rw [← hy9]; linarith
  refine ⟨hlen, ?_⟩
  let E₁ : (Fin n → Fin n) → Prop := fun fa =>
    (260 / 100 : ℝ) * (n : ℝ) / (m : ℝ) < ((iterImage fa m).card : ℝ)
  let E₂ : (Fin n → Fin n) → (Fin n → Fin n) → Prop := fun fa fb =>
    delta0Base * Real.sqrt n <
      ((imageSet (fun c => if c then fb else fa) (phase1Word n C1Base) Finset.univ).card : ℝ)
  have hsub : (dfaProb n).prob (fun A =>
      ¬ (((phase1VPrime A).card : ℝ) ≤ 3 * (n : ℝ) ^ ((19 : ℝ) / 28) ∧
         ((imageSet A (phase1Word n C1Base) Finset.univ).card : ℝ) ≤
           delta0Base * Real.sqrt n)) ≤
      (dfaProb n).prob (fun A => E₁ (A false) ∨ E₂ (A false) (A true)) := by
    apply FinProb.prob_mono
    intro A hA
    by_contra hnor
    push Not at hnor
    apply hA
    refine ⟨?_, ?_⟩
    · have h1 : ((phase1VPrime A).card : ℝ) ≤ (260 / 100 : ℝ) * (n : ℝ) / (m : ℝ) := not_lt.mp hnor.1
      have h2 : (260 / 100 : ℝ) * (n : ℝ) / (m : ℝ) ≤ 3 * y ^ 19 := by
        rw [div_le_iff₀ hm_pos, ← hy28]
        have := mul_le_mul_of_nonneg_left hm_ge (by positivity : (0 : ℝ) ≤ 3 * y ^ 19)
        have heq : 3 * y ^ 19 * ((999 / 1000 : ℝ) * y ^ 9) = (2997 / 1000 : ℝ) * y ^ 28 := by ring
        linarith
      rw [← hy19]; linarith
    · have hA_eq : (fun c => if c then A true else A false) = A := by
        ext c q; cases c <;> rfl
      have h2 := not_lt.mp hnor.2
      rwa [hA_eq] at h2
  have hprob1 := phase1_event1_tail hy_ge hy28 hy14 hy9 hexp1
  have hprob2 : ∀ fa : Fin n → Fin n, ¬ E₁ fa →
      (inhomMapProb (FinProb.uniform (Ω := Fin n))).prob (fun fb => E₂ fa fb) ≤ 1 / ((n : ℝ) ^ 5) :=
    fun fa hfa => phase1_event2_tail hy_ge hy28 hy14 hy9 hexp2 fa (not_lt.mp hfa)
  have hsplit := dfaProb_split_prob E₁ E₂ (by positivity) hprob1 hprob2
  have hsum_eq : 1 / ((n : ℝ) ^ 5) + 1 / ((n : ℝ) ^ 5) = 2 / ((n : ℝ) ^ 5) := by ring
  linarith

end SzykulaAvgReset
