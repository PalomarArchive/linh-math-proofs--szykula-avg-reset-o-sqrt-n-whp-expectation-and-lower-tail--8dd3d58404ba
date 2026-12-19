module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import Phase1Contraction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# CayleyForest: Generalized Cayley Rooted Forest Formula & Random-Mapping Decomposition

Establishes the exact combinatorial backbone of Section 7 (Proposition 7.3):
- **Generalized Cayley Rooted Functional Forest Formula:** On a finite set `V` of size `m`
  with nonempty root set `R ⊆ V` of size `k`, the number of rooted in-forests on `(V, R)`
  equals `k · m^{m - k - 1}` (for `1 ≤ k < m`, and `1` for `k = m`).
- **Exact Functional-Graph Layer Bijection:** Decomposing a uniformly random mapping
  `f : Fin n → Fin n` by its cyclic layer `L₀ = C(f)`, distance shells `L_t` (`1 ≤ t ≤ s`),
  and remaining `k_s`-rooted labeled forest `F₂` on `n' = n - ∑_{t < s} k_t` vertices gives
  the exact Poisson / Galton–Watson product formula used in Proposition 7.3.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Height Predicate, Rooted In-Forests & Generalized Cayley Formula -/

/-- Height bound `Height(f) ≤ m`: every vertex reaches `cyclicVertices f` within `m` steps. -/
def hasHeightLe {V : Type*} [Fintype V] (f : V → V) (m : ℕ) : Prop :=
  ∀ v : V, (f^[m]) v ∈ cyclicVertices f

/-- Distance-`t` layer `L_t(f)` from the cyclic set `C(f)` (with `L₀(f) = C(f)`). -/
noncomputable def distLayer {V : Type*} [Fintype V] (f : V → V) (t : ℕ) : Finset V :=
  open Classical in
  Finset.univ.filter (fun v =>
    (f^[t]) v ∈ cyclicVertices f ∧ ∀ j < t, (f^[j]) v ∉ cyclicVertices f)

/-- A map `f : V → V` is a rooted in-forest with root set `R` if `f` fixes `R` pointwise
and every vertex eventually reaches `R`. -/
def isRootedInForest {V : Type*} [Fintype V] (R : Finset V) (f : V → V) : Prop :=
  (∀ v ∈ R, f v = v) ∧ (∀ v : V, ∃ m : ℕ, (f^[m]) v ∈ R)

/-- Height bound `Height(F) ≤ h` for a rooted in-forest with root set `R`. -/
def forestHasHeightLe {V : Type*} [Fintype V] (R : Finset V) (f : V → V) (h : ℕ) : Prop :=
  ∀ v : V, (f^[h]) v ∈ R

private lemma applyWord_replicate {n : ℕ} (A : BinaryDFA n) (c : Bool) :
    ∀ (m : ℕ) (q : Fin n), applyWord A (List.replicate m c) q = ((A c)^[m]) q
  | 0, _ => rfl
  | m + 1, q => by
    rw [List.replicate_succ, applyWord_cons, applyWord_replicate A c m (A c q),
      Function.iterate_succ_apply]

/-- On `hasHeightLe (A false) m`, the word `a^m` maps all states into `cyclicVertices (A false)`. -/
lemma imageSet_replicate_false_subset_cyclic {n : ℕ} (A : BinaryDFA n) {m : ℕ}
    (h : hasHeightLe (A false) m) :
    imageSet A (List.replicate m false) Finset.univ ⊆ cyclicVertices (A false) := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨q, -, rfl⟩
  rw [applyWord_replicate]
  exact h q

/-! ### Internal Pitman Double-Counting Machinery for Rooted In-Forests -/

/-- The fixed-point set `Fix(f) = {v : V | f v = v}`. -/
private noncomputable def fixSet {V : Type*} [Fintype V] (f : V → V) : Finset V :=
  open Classical in
  Finset.univ.filter (fun v => f v = v)

private lemma mem_fixSet {V : Type*} [Fintype V] {f : V → V} {v : V} :
    v ∈ fixSet f ↔ f v = v := by
  classical
  simp [fixSet]

/-- The canonical root `f^[|V|](v)` of a vertex `v` in a rooted in-forest `f`. -/
private def rootOf {V : Type*} [Fintype V] (f : V → V) (v : V) : V :=
  (f^[Fintype.card V]) v

private lemma iterate_eq_of_fix {V : Type*} {f : V → V} {v : V} (hv : f v = v) :
    ∀ k : ℕ, (f^[k]) v = v
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hv, iterate_eq_of_fix hv k]

private lemma isRootedInForest_fixSet_eq {V : Type*} [Fintype V] {R : Finset V} {f : V → V}
    (hf : isRootedInForest R f) : fixSet f = R := by
  ext v
  rw [mem_fixSet]
  constructor
  · intro hv
    obtain ⟨m, hm⟩ := hf.2 v
    rwa [iterate_eq_of_fix hv m] at hm
  · exact hf.1 v

private lemma iterate_eq_of_ge_fix {V : Type*} {f : V → V} {v : V} {m k : ℕ}
    (hfix : f ((f^[m]) v) = (f^[m]) v) (hle : m ≤ k) :
    (f^[k]) v = (f^[m]) v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply, iterate_eq_of_fix hfix d]

private lemma iterate_fix_unique {V : Type*} {f : V → V} {v : V} {m₁ m₂ : ℕ}
    (h₁ : f ((f^[m₁]) v) = (f^[m₁]) v) (h₂ : f ((f^[m₂]) v) = (f^[m₂]) v) :
    (f^[m₁]) v = (f^[m₂]) v := by
  rcases le_total m₁ m₂ with h | h
  · exact (iterate_eq_of_ge_fix h₁ h).symm
  · exact iterate_eq_of_ge_fix h₂ h

private lemma iterate_periodic_of_eq {V : Type*} {f : V → V} {v : V} {i d : ℕ}
    (h : (f^[i + d]) v = (f^[i]) v) : ∀ q : ℕ, (f^[i + q * d]) v = (f^[i]) v
  | 0 => by simp
  | q + 1 => by
    calc (f^[i + (q + 1) * d]) v
        = (f^[q * d + (i + d)]) v := by ring_nf
      _ = (f^[q * d]) ((f^[i + d]) v) := Function.iterate_add_apply f (q * d) (i + d) v
      _ = (f^[q * d]) ((f^[i]) v) := by rw [h]
      _ = (f^[i + q * d]) v := by rw [add_comm, ← Function.iterate_add_apply]
      _ = (f^[i]) v := iterate_periodic_of_eq h q

private lemma find_fix_lt_card {V : Type*} [Fintype V] {f : V → V} {v : V}
    (hex : ∃ m : ℕ, (f^[m]) v ∈ fixSet f) :
    open Classical in
    Nat.find hex < Fintype.card V := by
  classical
  let m := Nat.find hex
  have hm : (f^[m]) v ∈ fixSet f := Nat.find_spec hex
  have hm_fix : f ((f^[m]) v) = (f^[m]) v := mem_fixSet.mp hm
  have hlt_aux : ∀ a b : Fin (m + 1), a.1 < b.1 → (f^[a.1]) v ≠ (f^[b.1]) v := by
    intro a b hlt hab
    set d := b.1 - a.1
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have hper : (f^[a.1 + d]) v = (f^[a.1]) v := by
      rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hab.symm
    have ha_eq : (f^[a.1]) v = (f^[m]) v := by
      have hge : m ≤ a.1 + m * d := by nlinarith
      calc (f^[a.1]) v = (f^[a.1 + m * d]) v := (iterate_periodic_of_eq hper m).symm
        _ = (f^[m]) v := iterate_eq_of_ge_fix hm_fix hge
    exact Nat.find_min hex (lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp b.2)) (ha_eq ▸ hm)
  have hinj : Function.Injective (fun i : Fin (m + 1) => (f^[i.1]) v) := by
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact absurd hab (hlt_aux a b hlt)
    · exact Fin.ext heq
    · exact absurd hab.symm (hlt_aux b a hgt)
  have hle : m + 1 ≤ Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  omega

private lemma rootOf_mem_fixSet {V : Type*} [Fintype V] {f : V → V}
    (hf : isRootedInForest (fixSet f) f) (v : V) :
    rootOf f v ∈ fixSet f := by
  classical
  have hex : ∃ m : ℕ, (f^[m]) v ∈ fixSet f := hf.2 v
  have hm_lt : Nat.find hex < Fintype.card V := find_fix_lt_card hex
  have hm_mem : (f^[Nat.find hex]) v ∈ fixSet f := Nat.find_spec hex
  have hm_fix : f ((f^[Nat.find hex]) v) = (f^[Nat.find hex]) v := mem_fixSet.mp hm_mem
  rw [rootOf, iterate_eq_of_ge_fix hm_fix (le_of_lt hm_lt)]
  exact hm_mem

private lemma rootOf_eq_of_mem_fixSet {V : Type*} [Fintype V] {f : V → V}
    {v : V} {m : ℕ} (hm : (f^[m]) v ∈ fixSet f) :
    rootOf f v = (f^[m]) v := by
  classical
  have hex : ∃ k : ℕ, (f^[k]) v ∈ fixSet f := ⟨m, hm⟩
  have hk_lt : Nat.find hex < Fintype.card V := find_fix_lt_card hex
  have hk_mem : (f^[Nat.find hex]) v ∈ fixSet f := Nat.find_spec hex
  have hk_fix : f ((f^[Nat.find hex]) v) = (f^[Nat.find hex]) v := mem_fixSet.mp hk_mem
  have hm_fix : f ((f^[m]) v) = (f^[m]) v := mem_fixSet.mp hm
  rw [rootOf, iterate_eq_of_ge_fix hk_fix (le_of_lt hk_lt)]
  exact iterate_fix_unique hk_fix hm_fix

private lemma rootOf_of_fix {V : Type*} [Fintype V] {f : V → V} {u : V}
    (hu : u ∈ fixSet f) : rootOf f u = u := by
  have h := rootOf_eq_of_mem_fixSet (m := 0) (by simpa using hu)
  simpa using h

/-- Conjugation of a map `f : V → V` along an equivalence `e : V ≃ W`. -/
private def conjMap {V W : Type*} (e : V ≃ W) (f : V → V) : W → W :=
  fun w => e (f (e.symm w))

private lemma conjMap_iterate {V W : Type*} (e : V ≃ W) (f : V → V) :
    ∀ (m : ℕ) (w : W), ((conjMap e f)^[m]) w = e ((f^[m]) (e.symm w))
  | 0, w => by simp
  | m + 1, w => by
    rw [Function.iterate_succ_apply', conjMap_iterate e f m w, conjMap, Equiv.symm_apply_apply,
      Function.iterate_succ_apply']

private lemma isRootedInForest_conjMap {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (R : Finset V) (f : V → V) :
    isRootedInForest (R.map e.toEmbedding) (conjMap e f) ↔ isRootedInForest R f := by
  constructor
  · intro ⟨hfix, hreach⟩
    refine ⟨fun v hv => ?_, fun v => ?_⟩
    · have h := hfix (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
      simp only [conjMap, Equiv.symm_apply_apply] at h
      exact e.injective h
    · obtain ⟨m, hm⟩ := hreach (e v)
      rw [conjMap_iterate, Equiv.symm_apply_apply] at hm
      rcases Finset.mem_map.mp hm with ⟨u, hu, heq⟩
      exact ⟨m, by rw [← e.injective heq]; exact hu⟩
  · intro ⟨hfix, hreach⟩
    refine ⟨fun w hw => ?_, fun w => ?_⟩
    · rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
      simp [conjMap, hfix v hv]
    · obtain ⟨m, hm⟩ := hreach (e.symm w)
      exact ⟨m, by rw [conjMap_iterate]; exact Finset.mem_map.mpr ⟨_, hm, rfl⟩⟩

private lemma forestHasHeightLe_conjMap {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (R : Finset V) (f : V → V) (h : ℕ) :
    forestHasHeightLe (R.map e.toEmbedding) (conjMap e f) h ↔ forestHasHeightLe R f h := by
  constructor
  · intro hh v
    have h1 := hh (e v)
    rw [conjMap_iterate, Equiv.symm_apply_apply] at h1
    rcases Finset.mem_map.mp h1 with ⟨u, hu, heq⟩
    rwa [← e.injective heq]
  · intro hh w
    rw [conjMap_iterate]
    exact Finset.mem_map.mpr ⟨_, hh (e.symm w), rfl⟩

private lemma card_rootedInForest_congr {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (R : Finset V) :
    open Classical in
    (Finset.univ.filter (fun f : V → V => isRootedInForest R f)).card =
      (Finset.univ.filter (fun g : W → W => isRootedInForest (R.map e.toEmbedding) g)).card := by
  classical
  refine Finset.card_nbij' (conjMap e) (conjMap e.symm) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact (isRootedInForest_conjMap e R f).mpr hf
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have hinv : conjMap e (conjMap e.symm g) = g := by
      ext w; simp only [conjMap, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact (isRootedInForest_conjMap e R (conjMap e.symm g)).mp (hinv.symm ▸ hg)
  · intro f _
    ext v; simp only [conjMap, Equiv.symm_symm, Equiv.symm_apply_apply]
  · intro g _
    ext w; simp only [conjMap, Equiv.symm_symm, Equiv.apply_symm_apply]

private lemma card_rootedInForest_height_congr {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (R : Finset V) (h : ℕ) :
    open Classical in
    (Finset.univ.filter (fun f : V → V => isRootedInForest R f ∧ forestHasHeightLe R f h)).card =
      (Finset.univ.filter (fun g : W → W =>
        isRootedInForest (R.map e.toEmbedding) g ∧ forestHasHeightLe (R.map e.toEmbedding) g h)).card := by
  classical
  refine Finset.card_nbij' (conjMap e) (conjMap e.symm) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact ⟨(isRootedInForest_conjMap e R f).mpr hf.1, (forestHasHeightLe_conjMap e R f h).mpr hf.2⟩
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have hinv : conjMap e (conjMap e.symm g) = g := by
      ext w; simp only [conjMap, Equiv.symm_symm, Equiv.apply_symm_apply]
    exact ⟨(isRootedInForest_conjMap e R _).mp (hinv.symm ▸ hg.1),
           (forestHasHeightLe_conjMap e R _ h).mp (hinv.symm ▸ hg.2)⟩
  · intro f _; ext v; simp only [conjMap, Equiv.symm_symm, Equiv.symm_apply_apply]
  · intro g _; ext w; simp only [conjMap, Equiv.symm_symm, Equiv.apply_symm_apply]

private lemma exists_equiv_map_eq {V : Type*} [Fintype V] (R₁ R₂ : Finset V)
    (hcard : R₁.card = R₂.card) :
    ∃ e : V ≃ V, R₁.map e.toEmbedding = R₂ := by
  classical
  have h1 : Fintype.card {v : V // v ∈ R₁} = Fintype.card {v : V // v ∈ R₂} := by
    simp [hcard]
  have h2 : Fintype.card {v : V // v ∉ R₁} = Fintype.card {v : V // v ∉ R₂} := by
    have hc₁ : Fintype.card {v : V // v ∉ R₁} = (R₁ᶜ).card := by
      rw [Fintype.card_subtype]
      congr 1; ext v; simp
    have hc₂ : Fintype.card {v : V // v ∉ R₂} = (R₂ᶜ).card := by
      rw [Fintype.card_subtype]
      congr 1; ext v; simp
    rw [hc₁, hc₂, Finset.card_compl, Finset.card_compl, hcard]
  let e₁ := Fintype.equivOfCardEq h1
  let e₂ := Fintype.equivOfCardEq h2
  let e : V ≃ V := (Equiv.sumCompl (· ∈ R₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ R₂)))
  refine ⟨e, ?_⟩
  ext w
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp [e, Equiv.sumCompl_symm_apply_of_pos hv]
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp [e, Equiv.sumCompl_symm_apply_of_pos hw]

/-- Pitman's ordered forest-edge set `S_j`: pairs `(f, g)` where `f` is a rooted in-forest
with `j` non-fixed vertices and `g : Fin j → V` is a bijection onto `(fixSet f)ᶜ`. -/
private noncomputable def pitmanSeqs (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) :
    Finset ((V → V) × (Fin j → V)) :=
  open Classical in
  Finset.univ.filter (fun p =>
    isRootedInForest (fixSet p.1) p.1 ∧
    Function.Injective p.2 ∧
    Finset.univ.image p.2 = (fixSet p.1)ᶜ)

private lemma iterate_update_eq_of_avoid {V : Type*} [DecidableEq V] {f : V → V} {u w x : V} :
    ∀ (m : ℕ), (∀ i < m, (f^[i]) x ≠ u) → ((Function.update f u w)^[m]) x = (f^[m]) x
  | 0, _ => rfl
  | m + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_update_eq_of_avoid m (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    exact Function.update_of_ne (h m (Nat.lt_succ_self m)) w f

private lemma pitman_step_isForest {V : Type*} [Fintype V] [DecidableEq V]
    {f : V → V} (hf : isRootedInForest (fixSet f) f)
    {u w : V} (hu : u ∈ fixSet f) (hw : rootOf f w ≠ u) :
    let f' := Function.update f u w
    isRootedInForest (fixSet f') f' ∧ fixSet f' = (fixSet f).erase u := by
  classical
  intro f'
  have hwu : w ≠ u := by
    intro h; subst h; exact hw (rootOf_of_fix hu)
  have hfix' : fixSet f' = (fixSet f).erase u := by
    ext v
    rw [mem_fixSet, Finset.mem_erase, mem_fixSet]
    by_cases hvu : v = u
    · subst hvu
      simp [f', hwu]
    · simp [f', hvu]
  have hreach_ne : ∀ x : V, rootOf f x ≠ u → ∃ m : ℕ, ((f')^[m]) x ∈ fixSet f' := by
    intro x hrx
    have hex : ∃ m : ℕ, (f^[m]) x ∈ fixSet f := hf.2 x
    let m := Nat.find hex
    have hm := Nat.find_spec hex
    have hm_eq : (f^[m]) x = rootOf f x := (rootOf_eq_of_mem_fixSet hm).symm
    have havoid : ∀ i < m, (f^[i]) x ≠ u := by
      intro i hi heq
      have : (f^[i]) x ∈ fixSet f := heq ▸ hu
      exact Nat.find_min hex hi this
    refine ⟨m, ?_⟩
    rw [iterate_update_eq_of_avoid m havoid, hfix']
    exact Finset.mem_erase.mpr ⟨hm_eq ▸ hrx, hm⟩
  refine ⟨⟨fun v hv => mem_fixSet.mp hv, fun x => ?_⟩, hfix'⟩
  by_cases hrx : rootOf f x = u
  · have hex : ∃ m : ℕ, (f^[m]) x = u := ⟨Fintype.card V, hrx⟩
    let m := Nat.find hex
    have hm : (f^[m]) x = u := Nat.find_spec hex
    have havoid : ∀ i < m, (f^[i]) x ≠ u := fun i hi => Nat.find_min hex hi
    obtain ⟨k, hk⟩ := hreach_ne w hw
    refine ⟨k + (m + 1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply',
      iterate_update_eq_of_avoid m havoid, hm]
    simpa [f'] using hk
  · exact hreach_ne x hrx

private lemma pitman_unstep_props {V : Type*} [Fintype V] [DecidableEq V]
    {f' : V → V} (hf' : isRootedInForest (fixSet f') f')
    {u : V} (hu : u ∉ fixSet f') :
    let f := Function.update f' u u
    isRootedInForest (fixSet f) f ∧
      fixSet f = insert u (fixSet f') ∧
      u ∈ fixSet f ∧
      rootOf f (f' u) ≠ u := by
  classical
  intro f
  have hfix : fixSet f = insert u (fixSet f') := by
    ext v
    rw [mem_fixSet, Finset.mem_insert, mem_fixSet]
    by_cases hvu : v = u
    · subst hvu; simp [f]
    · simp [f, hvu]
  have hf_forest : isRootedInForest (fixSet f) f := by
    refine ⟨fun v hv => mem_fixSet.mp hv, fun x => ?_⟩
    have hex : ∃ m : ℕ, ((f')^[m]) x ∈ insert u (fixSet f') := by
      obtain ⟨m, hm⟩ := hf'.2 x
      exact ⟨m, Finset.mem_insert_of_mem hm⟩
    let m := Nat.find hex
    have hm : ((f')^[m]) x ∈ insert u (fixSet f') := Nat.find_spec hex
    have havoid : ∀ i < m, ((f')^[i]) x ≠ u := by
      intro i hi heq
      have : ((f')^[i]) x ∈ insert u (fixSet f') := by rw [heq]; exact Finset.mem_insert_self u _
      exact Nat.find_min hex hi this
    refine ⟨m, ?_⟩
    rw [hfix, iterate_update_eq_of_avoid m havoid]
    exact hm
  have hu_mem : u ∈ fixSet f := by rw [hfix]; exact Finset.mem_insert_self u _
  have hroot_ne : rootOf f (f' u) ≠ u := by
    intro hru
    have hex : ∃ m : ℕ, (f^[m]) (f' u) = u := ⟨Fintype.card V, hru⟩
    let m := Nat.find hex
    have hm : (f^[m]) (f' u) = u := Nat.find_spec hex
    have havoid : ∀ i < m, (f^[i]) (f' u) ≠ u := fun i hi => Nat.find_min hex hi
    have hf'_eq : ((f')^[m]) (f' u) = u := by
      have hupd : Function.update f u (f' u) = f' := by
        ext v; by_cases hv : v = u <;> simp [f, hv]
      have hiter := iterate_update_eq_of_avoid (f := f) (u := u) (w := f' u) (x := f' u) m havoid
      rw [hupd, hm] at hiter
      exact hiter
    have hcyc : ((f')^[m + 1]) u = u := by
      rw [Function.iterate_succ_apply]; exact hf'_eq
    obtain ⟨k, hk⟩ := hf'.2 u
    have hk_fix : f' (((f')^[k]) u) = ((f')^[k]) u := mem_fixSet.mp hk
    have hu_eq : u = ((f')^[k]) u := by
      have hper : ∀ q : ℕ, ((f')^[0 + q * (m + 1)]) u = ((f')^[0]) u :=
        iterate_periodic_of_eq (i := 0) (d := m + 1) (by simpa using hcyc)
      have hge : k ≤ k * (m + 1) := by nlinarith
      calc u = ((f')^[0 + k * (m + 1)]) u := (hper k).symm
        _ = ((f')^[k * (m + 1)]) u := by simp
        _ = ((f')^[k]) u := iterate_eq_of_ge_fix hk_fix hge
    exact hu (hu_eq ▸ hk)
  exact ⟨hf_forest, hfix, hu_mem, hroot_ne⟩

private lemma card_pitman_extensions {V : Type*} [Fintype V]
    {f : V → V} (hf : isRootedInForest (fixSet f) f) :
    open Classical in
    (Finset.univ.filter (fun uw : V × V => uw.1 ∈ fixSet f ∧ rootOf f uw.2 ≠ uw.1)).card =
      Fintype.card V * ((fixSet f).card - 1) := by
  classical
  have h1 : (Finset.univ.filter (fun uw : V × V => uw.1 ∈ fixSet f ∧ rootOf f uw.2 ≠ uw.1)).card =
      ∑ u ∈ fixSet f, (Finset.univ.filter (fun w : V => rootOf f w ≠ u)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_nbij' (fun uw => ⟨uw.1, uw.2⟩) (fun p => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro uw huw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at huw
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huw.1, huw.2⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp.1, hp.2⟩
    · intro uw _; rfl
    · intro p _; rfl
  rw [h1]
  have hcomp : ∀ u ∈ fixSet f,
      (Finset.univ.filter (fun w : V => rootOf f w ≠ u)).card +
      (Finset.univ.filter (fun w : V => rootOf f w = u)).card = Fintype.card V := by
    intro u _
    have hdisj : Disjoint
        (Finset.univ.filter (fun w : V => rootOf f w ≠ u))
        (Finset.univ.filter (fun w : V => rootOf f w = u)) := by
      rw [Finset.disjoint_filter]
      intro w _ h1 h2; exact h1 h2
    have hunion : Finset.univ.filter (fun w : V => rootOf f w ≠ u) ∪
        Finset.univ.filter (fun w : V => rootOf f w = u) = Finset.univ := by
      ext w; simp [em']
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hpart : ∑ u ∈ fixSet f, (Finset.univ.filter (fun w : V => rootOf f w = u)).card = Fintype.card V := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := rootOf f) (t := fixSet f)]
    intro w _
    exact rootOf_mem_fixSet hf w
  have hsum : (∑ u ∈ fixSet f, (Finset.univ.filter (fun w : V => rootOf f w ≠ u)).card) +
      Fintype.card V = (fixSet f).card * Fintype.card V := by
    calc (∑ u ∈ fixSet f, (Finset.univ.filter (fun w : V => rootOf f w ≠ u)).card) + Fintype.card V
        = (∑ u ∈ fixSet f, (Finset.univ.filter (fun w : V => rootOf f w ≠ u)).card) +
          (∑ u ∈ fixSet f, (Finset.univ.filter (fun w : V => rootOf f w = u)).card) := by
            rw [hpart]
      _ = ∑ u ∈ fixSet f, ((Finset.univ.filter (fun w : V => rootOf f w ≠ u)).card +
          (Finset.univ.filter (fun w : V => rootOf f w = u)).card) := (Finset.sum_add_distrib).symm
      _ = ∑ _u ∈ fixSet f, Fintype.card V := Finset.sum_congr rfl hcomp
      _ = (fixSet f).card * Fintype.card V := by simp
  rcases Nat.eq_zero_or_pos (fixSet f).card with h0 | hpos
  · have hemp : fixSet f = ∅ := Finset.card_eq_zero.mp h0
    simp [hemp]
  · rw [Nat.mul_sub_left_distrib, mul_one, mul_comm (Fintype.card V)]
    omega

private lemma card_pitmanSeqs_succ {V : Type*} [Fintype V] [DecidableEq V] (j : ℕ) :
    (pitmanSeqs V (j + 1)).card =
      (pitmanSeqs V j).card * (Fintype.card V * (Fintype.card V - j - 1)) := by
  classical
  let extSet : (V → V) × (Fin j → V) → Finset (V × V) := fun p =>
    Finset.univ.filter (fun uw : V × V => uw.1 ∈ fixSet p.1 ∧ rootOf p.1 uw.2 ≠ uw.1)
  have hbij : (pitmanSeqs V (j + 1)).card = ((pitmanSeqs V j).sigma extSet).card := by
    symm
    refine Finset.card_nbij'
      (fun x => (Function.update x.1.1 x.2.1 x.2.2, Fin.cons x.2.1 x.1.2))
      (fun q => ⟨(Function.update q.1 (q.2 0) (q.2 0), Fin.tail q.2), (q.2 0, q.1 (q.2 0))⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨⟨f, g⟩, ⟨u, w⟩⟩ hx
      simp only [Finset.mem_coe, Finset.mem_sigma, pitmanSeqs, extSet, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨⟨hf, hginj, hgimg⟩, ⟨hu, hw⟩⟩
      obtain ⟨hf', hfix'⟩ := pitman_step_isForest hf hu hw
      have hu_not_img : u ∉ Finset.univ.image g := by
        rw [hgimg, Finset.mem_compl]; exact not_not.mpr hu
      refine ⟨hf', ?_, ?_⟩
      · intro a b
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd (hab ▸ Finset.mem_image_of_mem g (Finset.mem_univ b')) hu_not_img
        · simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd (hab.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ a')) hu_not_img
        · simp only [Fin.cons_succ] at hab
          exact congrArg Fin.succ (hginj hab)
      · rw [hfix', Finset.compl_erase]
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, ← hgimg]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun i' => Or.inr ⟨i', rfl⟩) i
        · rintro (rfl | ⟨i', rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨i'.succ, rfl⟩
    · rintro ⟨f', g'⟩ hq
      simp only [Finset.mem_coe, Finset.mem_sigma, pitmanSeqs, extSet, Finset.mem_filter,
        Finset.mem_univ, true_and] at hq ⊢
      rcases hq with ⟨hf', hginj', hgimg'⟩
      have hu : g' 0 ∉ fixSet f' := by
        have hmem : g' 0 ∈ (fixSet f')ᶜ := by
          rw [← hgimg']; exact Finset.mem_image_of_mem g' (Finset.mem_univ 0)
        exact Finset.mem_compl.mp hmem
      obtain ⟨hf, hfix, hu_mem, hroot_ne⟩ := pitman_unstep_props hf' hu
      refine ⟨⟨hf, ?_, ?_⟩, ⟨hu_mem, hroot_ne⟩⟩
      · intro a b hab
        exact Fin.succ_injective _ (hginj' hab)
      · rw [hfix, Finset.compl_insert]
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ← hgimg']
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨fun h => ?_, ⟨i.succ, rfl⟩⟩
          exact Fin.succ_ne_zero i (hginj' h)
        · rintro ⟨hne, ⟨i, rfl⟩⟩
          refine Fin.cases (fun h => absurd rfl h) (fun i' _ => ⟨i', rfl⟩) i hne
    · rintro ⟨⟨f, g⟩, ⟨u, w⟩⟩ hx
      simp only [Finset.mem_coe, Finset.mem_sigma, pitmanSeqs, extSet, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      have hu_fix : f u = u := mem_fixSet.mp hx.2.1
      ext : 1
      · ext : 1
        · ext v; by_cases hv : v = u <;> simp [hv, hu_fix]
        · simp
      · simp
    · rintro ⟨f', g'⟩ _
      ext : 1
      · ext v; by_cases hv : v = g' 0 <;> simp [hv]
      · exact Fin.cons_self_tail g'
  rw [hbij, Finset.card_sigma]
  have hconst : ∀ p ∈ pitmanSeqs V j,
      (extSet p).card = Fintype.card V * (Fintype.card V - j - 1) := by
    intro p hp
    simp only [pitmanSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hcard_compl : ((fixSet p.1)ᶜ).card = j := by
      rw [← hp.2.2, Finset.card_image_of_injective _ hp.2.1, Finset.card_fin]
    have hcard_fix : (fixSet p.1).card = Fintype.card V - j := by
      have h1 := Finset.card_compl (fixSet p.1)
      have h2 := Finset.card_le_univ (fixSet p.1)
      omega
    have hext : (extSet p).card = Fintype.card V * ((fixSet p.1).card - 1) := by
      dsimp only [extSet]
      convert card_pitman_extensions hp.1
    rw [hext, hcard_fix]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

private lemma card_pitmanSeqs_zero {V : Type*} [Fintype V] [DecidableEq V] :
    (pitmanSeqs V 0).card = 1 := by
  classical
  have heq : pitmanSeqs V 0 = {(id, Fin.elim0)} := by
    ext ⟨f, g⟩
    simp only [pitmanSeqs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, hgimg⟩
      have hcompl : (fixSet f)ᶜ = ∅ := by
        rw [← hgimg]; simp
      have hfix : fixSet f = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        by_contra hv
        have : v ∈ (fixSet f)ᶜ := Finset.mem_compl.mpr hv
        rw [hcompl] at this
        exact Finset.notMem_empty v this
      refine ⟨?_, Subsingleton.elim g Fin.elim0⟩
      ext v
      exact mem_fixSet.mp (hfix ▸ Finset.mem_univ v)
    · rintro ⟨rfl, rfl⟩
      have hfix : fixSet (id : V → V) = Finset.univ := by ext; simp [mem_fixSet]
      refine ⟨⟨fun _ _ => rfl, fun v => ⟨0, by simp [hfix]⟩⟩,
        fun a => a.elim0, by simp [hfix]⟩
  rw [heq, Finset.card_singleton]

private lemma card_pitmanSeqs_eq_prod {V : Type*} [Fintype V] [DecidableEq V] (j : ℕ) :
    (pitmanSeqs V j).card = ∏ i ∈ Finset.range j, (Fintype.card V * (Fintype.card V - i - 1)) := by
  induction j with
  | zero => simp [card_pitmanSeqs_zero]
  | succ j ih =>
    rw [card_pitmanSeqs_succ, ih, Finset.prod_range_succ]

private lemma card_pitmanSeqs_eq_factorial_mul {V : Type*} [Fintype V] [DecidableEq V] (j : ℕ) (hj : j ≤ Fintype.card V) :
    open Classical in
    (pitmanSeqs V j).card =
      j.factorial *
        (Finset.univ.filter (fun f : V → V =>
          isRootedInForest (fixSet f) f ∧ (fixSet f).card = Fintype.card V - j)).card := by
  classical
  let forests := Finset.univ.filter (fun f : V → V =>
    isRootedInForest (fixSet f) f ∧ (fixSet f).card = Fintype.card V - j)
  let fiber : (V → V) → Finset (Fin j → V) := fun f =>
    Finset.univ.filter (fun g : Fin j → V => Function.Injective g ∧ Finset.univ.image g = (fixSet f)ᶜ)
  have h1 : (pitmanSeqs V j).card = (forests.sigma fiber).card := by
    refine Finset.card_nbij' (fun p => ⟨p.1, p.2⟩) (fun x => (x.1, x.2)) ?_ ?_ ?_ ?_
    · rintro ⟨f, g⟩ hp
      simp only [Finset.mem_coe, pitmanSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hc : ((fixSet f)ᶜ).card = j := by
        rw [← hp.2.2, Finset.card_image_of_injective _ hp.2.1, Finset.card_fin]
      have hfix : (fixSet f).card = Fintype.card V - j := by
        have h1 := Finset.card_compl (fixSet f)
        have h2 := Finset.card_le_univ (fixSet f)
        omega
      simp only [Finset.mem_coe, Finset.mem_sigma, forests, fiber, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨⟨hp.1, hfix⟩, ⟨hp.2.1, hp.2.2⟩⟩
    · rintro ⟨f, g⟩ hx
      simp only [Finset.mem_coe, Finset.mem_sigma, forests, fiber, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_coe, pitmanSeqs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.1.1, hx.2.1, hx.2.2⟩
    · intro p _; rfl
    · intro x _; rfl
  rw [h1, Finset.card_sigma]
  have hfib : ∀ f ∈ forests, (fiber f).card = j.factorial := by
    intro f hf
    simp only [forests, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hcompl_card : Fintype.card {v : V // v ∈ (fixSet f)ᶜ} = j := by
      rw [Fintype.card_coe, Finset.card_compl, hf.2]
      omega
    have heq : (fiber f).card = Fintype.card (Fin j ≃ {v : V // v ∈ (fixSet f)ᶜ}) := by
      rw [← Finset.card_univ]
      refine Finset.card_nbij'
        (fun g =>
          if h : Function.Injective g ∧ Finset.univ.image g = (fixSet f)ᶜ then
            Equiv.ofBijective
              (fun i : Fin j => (⟨g i, by rw [← h.2]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)⟩ : {v : V // v ∈ (fixSet f)ᶜ}))
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun a b hab => h.1 (congrArg Subtype.val hab), by rw [Fintype.card_fin, hcompl_card]⟩)
          else (Fintype.equivFinOfCardEq hcompl_card).symm)
        (fun e i => (e i).1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e _
        simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun a b hab => e.injective (Subtype.ext hab), ?_⟩
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hv; exact ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
      · intro g hg
        simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        ext i; simp [hg]
      · intro e _
        have h : Function.Injective (fun i => (e i).1) ∧
            Finset.univ.image (fun i => (e i).1) = (fixSet f)ᶜ := by
          refine ⟨fun a b hab => e.injective (Subtype.ext hab), ?_⟩
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hv => ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩⟩
        ext i; simp [h]
    rw [heq]
    let e0 : {v : V // v ∈ (fixSet f)ᶜ} ≃ Fin j := Fintype.equivFinOfCardEq hcompl_card
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin j)) e0), Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma factorial_mul_desc_prod (n k : ℕ) (hk : 1 ≤ k) (hlt : k < n) :
    (k - 1).factorial * (∏ i ∈ Finset.range (n - k), (n - i - 1)) = (n - 1).factorial := by
  induction hd : n - k generalizing n with
  | zero => omega
  | succ d ih =>
    have hn : n = k + d + 1 := by omega
    rcases d with _ | d'
    · subst hn
      have hk1 : k = (k - 1) + 1 := by omega
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.prod_range_one]
      simp only [add_zero, Nat.sub_zero, Nat.add_sub_cancel]
      conv_rhs => rw [hk1, Nat.factorial_succ]
      rw [← hk1, mul_comm]
    · have hlt' : k < n - 1 := by omega
      have hd' : (n - 1) - k = d' + 1 := by omega
      have hstep := ih (n - 1) hlt' hd'
      have hprod : ∏ i ∈ Finset.range (d' + 2), (n - i - 1) =
          (n - 1) * ∏ i ∈ Finset.range (d' + 1), ((n - 1) - i - 1) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.sub_zero, mul_comm]
        congr 1
        refine Finset.prod_congr rfl (fun i _ => by omega)
      rw [hprod, ← mul_assoc, mul_comm ((k - 1).factorial) (n - 1), mul_assoc, hstep]
      have : n - 1 = (n - 1 - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.factorial_succ]
      rw [← this]

/-- Generalized Cayley / Takács rooted functional forest formula:
for a finite type `V` of cardinality `m` and nonempty `R ⊆ V` of cardinality `k < m`,
there are exactly `k · m^{m - k - 1}` maps `f : V → V` that form a rooted in-forest on `(V, R)`. -/
theorem card_rootedInForest {V : Type*} [Fintype V] (R : Finset V)
    (hR : R.Nonempty) (hlt : R.card < Fintype.card V) :
    open Classical in
    (Finset.univ.filter (fun f : V → V => isRootedInForest R f)).card =
      R.card * (Fintype.card V) ^ (Fintype.card V - R.card - 1) := by
  classical
  set n := Fintype.card V
  set k := R.card
  have hk_pos : 1 ≤ k := Finset.Nonempty.card_pos hR
  set j := n - k
  have hj_le : j ≤ n := Nat.sub_le n k
  have hnj : n - j = k := by omega
  let forests := Finset.univ.filter (fun f : V → V =>
    isRootedInForest (fixSet f) f ∧ (fixSet f).card = k)
  let t : Finset V → ℕ := fun S => (Finset.univ.filter (fun f : V → V => isRootedInForest S f)).card
  have hforests_card : forests.card = n.choose k * t R := by
    have hpart : forests.card = ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
        (forests.filter (fun f => fixSet f = S)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fixSet) (t := (Finset.univ : Finset V).powersetCard k)]
      intro f hf
      have hf' : isRootedInForest (fixSet f) f ∧ (fixSet f).card = k := (Finset.mem_filter.mp hf).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf'.2⟩
    rw [hpart]
    have hfib : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        (forests.filter (fun f => fixSet f = S)).card = t R := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hfeq : forests.filter (fun f => fixSet f = S) =
          Finset.univ.filter (fun f : V → V => isRootedInForest S f) := by
        ext f
        simp only [forests, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hf, _⟩, rfl⟩; exact hf
        · intro hf
          have hfx := isRootedInForest_fixSet_eq hf
          exact ⟨⟨hfx.symm ▸ hf, hfx.symm ▸ hScard⟩, hfx⟩
      rw [hfeq]
      obtain ⟨e, he⟩ := exists_equiv_map_eq R S hScard.symm
      rw [← he, ← card_rootedInForest_congr e R]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul]
  have hpitman := card_pitmanSeqs_eq_factorial_mul (V := V) j hj_le
  rw [card_pitmanSeqs_eq_prod, hnj] at hpitman
  change ∏ i ∈ Finset.range j, (n * (n - i - 1)) = j.factorial * forests.card at hpitman
  rw [hforests_card] at hpitman
  have hmul : n.factorial * t R = n.factorial * (k * n ^ (n - k - 1)) := by
    calc n.factorial * t R
        = (n.choose k * k.factorial * j.factorial) * t R := by
            rw [Nat.choose_mul_factorial_mul_factorial (le_of_lt hlt)]
      _ = k.factorial * (j.factorial * (n.choose k * t R)) := by ring
      _ = k.factorial * ∏ i ∈ Finset.range j, (n * (n - i - 1)) := by rw [← hpitman]
      _ = k.factorial * (n ^ j * ∏ i ∈ Finset.range j, (n - i - 1)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = k * ((k - 1).factorial * ∏ i ∈ Finset.range j, (n - i - 1)) * n ^ j := by
            have hkfac : k.factorial = k * (k - 1).factorial := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
              rw [show k - 1 + 1 = k by omega]
            rw [hkfac]; ring
      _ = k * (n - 1).factorial * n ^ j := by
            rw [factorial_mul_desc_prod n k hk_pos hlt]
      _ = k * (n - 1).factorial * (n * n ^ (n - k - 1)) := by
            rw [show j = (n - k - 1) + 1 by omega, pow_succ']
      _ = (n * (n - 1).factorial) * (k * n ^ (n - k - 1)) := by ring
      _ = n.factorial * (k * n ^ (n - k - 1)) := by
            have hnfac : n.factorial = n * (n - 1).factorial := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
              rw [show n - 1 + 1 = n by omega]
            rw [hnfac]
  exact Nat.mul_left_cancel (Nat.factorial_pos n) hmul

/-- Degenerate case `R = univ`: there is a unique rooted in-forest (the identity map). -/
lemma card_rootedInForest_univ {V : Type*} [Fintype V] :
    open Classical in
    (Finset.univ.filter (fun f : V → V => isRootedInForest (Finset.univ : Finset V) f)).card = 1 := by
  classical
  have heq : Finset.univ.filter (fun f : V → V => isRootedInForest (Finset.univ : Finset V) f) = {id} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨hfix, _⟩
      ext v
      exact hfix v (Finset.mem_univ v)
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun v => ⟨0, Finset.mem_univ _⟩⟩
  rw [heq, Finset.card_singleton]

/-! ## Poisson / Galton–Watson Weights & Exact Random-Mapping Bijection -/

/-- Poisson probability weight `ℙ(Pois(λ) = k) = e^{-λ} λ^k / k!`. -/
noncomputable def poisProb (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

/-- Galton–Watson(`Pois(λ)`) trajectory probability `ℙ_{GW(λ), Z₀=k₀}(Z₁ = k₁, …, Z_s = k_s)`. -/
noncomputable def gwTrajProb (lam : ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | k₀, k₁ :: rest => poisProb (lam * (k₀ : ℝ)) k₁ * gwTrajProb lam k₁ rest

/-- Probability `ℙ_{r, m}(Height(F) ≤ h)` that a uniformly random `r`-rooted labeled forest
on `Fin m` (rooted at the canonical first `r` vertices `Fin r`) has height `≤ h`. -/
noncomputable def forestHeightLeProb (r m h : ℕ) : ℝ :=
  open Classical in
  let R : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => v.1 < r)
  let allF := Finset.univ.filter (fun f : Fin m → Fin m => isRootedInForest R f)
  let goodF := allF.filter (fun f => forestHasHeightLe R f h)
  if allF.card = 0 then 0 else (goodF.card : ℝ) / (allF.card : ℝ)

/-! ### Internal Layer-Bijection & Multinomial Partition Machinery -/

/-- Number of colorings `c : V → Fin r` with prescribed fiber sizes `sizes : Fin r → ℕ`
satisfies `count * ∏ i, (sizes i)! = (|V|)!`. -/
private lemma card_orderedPartitions_mul_fact :
    ∀ (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (sizes : Fin r → ℕ),
      (∑ i : Fin r, sizes i = Fintype.card V) →
      (Finset.univ.filter (fun c : V → Fin r =>
        ∀ i : Fin r, (Finset.univ.filter (fun v => c v = i)).card = sizes i)).card *
        (∏ i : Fin r, (sizes i).factorial) = (Fintype.card V).factorial
  | 0, V, _, _, sizes, hsum => by
    have hV0 : Fintype.card V = 0 := by simpa using hsum.symm
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    have hcard : (Finset.univ.filter (fun c : V → Fin 0 =>
        ∀ i : Fin 0, (Finset.univ.filter (fun v => c v = i)).card = sizes i)).card = 1 := by
      have heq : Finset.univ.filter (fun c : V → Fin 0 =>
          ∀ i : Fin 0, (Finset.univ.filter (fun v => c v = i)).card = sizes i) = Finset.univ := by
        ext c; simp
      rw [heq, Finset.card_univ, Fintype.card_fun, hV0, pow_zero]
    rw [hcard, hV0]
    simp
  | r + 1, V, _, _, sizes, hsum => by
    classical
    let goodC := Finset.univ.filter (fun c : V → Fin (r + 1) =>
      ∀ i : Fin (r + 1), (Finset.univ.filter (fun v => c v = i)).card = sizes i)
    let fiber0 : (V → Fin (r + 1)) → Finset V := fun c => Finset.univ.filter (fun v => c v = 0)
    have hle0 : sizes 0 ≤ Fintype.card V := by
      rw [← hsum, Fin.sum_univ_succ]; exact Nat.le_add_right _ _
    have hpart : goodC.card = ∑ S ∈ (Finset.univ : Finset V).powersetCard (sizes 0),
        (goodC.filter (fun c => fiber0 c = S)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fiber0)
        (t := (Finset.univ : Finset V).powersetCard (sizes 0))]
      intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc' 0⟩
    have hsum_tail : ∑ i : Fin r, sizes i.succ = Fintype.card V - sizes 0 := by
      rw [Fin.sum_univ_succ] at hsum; omega
    have hfib : ∀ S ∈ (Finset.univ : Finset V).powersetCard (sizes 0),
        (goodC.filter (fun c => fiber0 c = S)).card * (∏ i : Fin r, (sizes i.succ).factorial) =
          (Fintype.card V - sizes 0).factorial := by
      intro S hS
      have hScard : S.card = sizes 0 := (Finset.mem_powersetCard.mp hS).2
      have hcompl_card : Fintype.card {v : V // v ∉ S} = Fintype.card V - sizes 0 := by
        rw [Fintype.card_subtype]
        have : Finset.univ.filter (fun v : V => v ∉ S) = Sᶜ := by ext; simp
        rw [this, Finset.card_compl, hScard]
      let goodTail := Finset.univ.filter (fun c' : {v : V // v ∉ S} → Fin r =>
        ∀ i : Fin r, (Finset.univ.filter (fun v => c' v = i)).card = sizes i.succ)
      have hbij : (goodC.filter (fun c => fiber0 c = S)).card = goodTail.card := by
        refine Finset.card_bij
          (fun c hc => fun v : {v : V // v ∉ S} =>
            (c v.1).pred (by
              intro h0
              have hc_S : fiber0 c = S := (Finset.mem_filter.mp hc).2
              have hmem : v.1 ∈ fiber0 c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
              rw [hc_S] at hmem; exact v.2 hmem))
          ?_ ?_ ?_
        · intro c hc
          have hc' := Finset.mem_filter.mp hc
          have hc_sizes : ∀ i : Fin (r + 1), (Finset.univ.filter (fun v => c v = i)).card = sizes i :=
            (Finset.mem_filter.mp hc'.1).2
          have hc_S : fiber0 c = S := hc'.2
          simp only [goodTail, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i
          rw [← hc_sizes i.succ]
          refine Finset.card_bij (fun (v : {v : V // v ∉ S}) _ => v.1) ?_ ?_ ?_
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            have := congrArg Fin.succ hv
            simpa [Fin.succ_pred] using this
          · intro a _ b _ hab; exact Subtype.ext hab
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            have hv_notS : v ∉ S := by
              intro hmem; rw [← hc_S] at hmem
              exact Fin.succ_ne_zero i (hv.symm.trans (Finset.mem_filter.mp hmem).2)
            refine ⟨⟨v, hv_notS⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply Fin.succ_injective
            rw [Fin.succ_pred, hv]
        · intro c₁ hc₁ c₂ hc₂ heq
          have hc₁_S : fiber0 c₁ = S := (Finset.mem_filter.mp hc₁).2
          have hc₂_S : fiber0 c₂ = S := (Finset.mem_filter.mp hc₂).2
          ext v
          by_cases hv : v ∈ S
          · have h1 : c₁ v = 0 := (Finset.mem_filter.mp (show v ∈ fiber0 c₁ from hc₁_S.symm ▸ hv)).2
            have h2 : c₂ v = 0 := (Finset.mem_filter.mp (show v ∈ fiber0 c₂ from hc₂_S.symm ▸ hv)).2
            rw [h1, h2]
          · have hval := congrFun heq ⟨v, hv⟩
            have hsucc := congrArg Fin.succ hval
            simp only [Fin.succ_pred] at hsucc
            exact congrArg Fin.val hsucc
        · intro c' hc'
          simp only [goodTail, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
          let c : V → Fin (r + 1) := fun v => if hv : v ∈ S then 0 else (c' ⟨v, hv⟩).succ
          have hfib0 : fiber0 c = S := by
            ext v
            simp only [fiber0, c, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hv : v ∈ S
            · simp [hv]
            · simp [hv, Fin.succ_ne_zero]
          have hc_mem : c ∈ goodC.filter (fun c => fiber0 c = S) := by
            simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun i => ?_, hfib0⟩
            refine Fin.cases ?_ (fun i' => ?_) i
            · change (fiber0 c).card = sizes 0; rw [hfib0, hScard]
            · rw [← hc' i']
              symm
              refine Finset.card_bij (fun (v : {v : V // v ∉ S}) _ => v.1) ?_ ?_ ?_
              · intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                simp [c, v.2, hv]
              · intro a _ b _ hab; exact Subtype.ext hab
              · intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                have hv_notS : v ∉ S := by
                  intro hmem
                  have : c v = 0 := by simp [c, hmem]
                  exact Fin.succ_ne_zero i' (hv.symm.trans this)
                refine ⟨⟨v, hv_notS⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have : (c' ⟨v, hv_notS⟩).succ = i'.succ := by simpa [c, hv_notS] using hv
                exact Fin.succ_injective _ this
          refine ⟨c, hc_mem, ?_⟩
          ext v
          dsimp only [c]
          simp [v.2]
      rw [hbij]
      have ih := card_orderedPartitions_mul_fact r (V := {v : V // v ∉ S}) (fun i => sizes i.succ)
        (by rw [hcompl_card, hsum_tail])
      rw [hcompl_card] at ih
      exact ih
    rw [Fin.prod_univ_succ, ← mul_assoc, mul_comm goodC.card, mul_assoc, hpart, Finset.sum_mul]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul]
    calc (sizes 0).factorial * ((Fintype.card V).choose (sizes 0) * (Fintype.card V - sizes 0).factorial)
        = (Fintype.card V).choose (sizes 0) * (sizes 0).factorial * (Fintype.card V - sizes 0).factorial := by ring
      _ = (Fintype.card V).factorial := Nat.choose_mul_factorial_mul_factorial hle0

private lemma gwTrajProb_ofFn (lam : ℝ) :
    ∀ (s : ℕ) (k : Fin (s + 1) → ℕ),
      gwTrajProb lam (k 0) (List.ofFn (fun i : Fin s => k i.succ)) =
        ∏ i : Fin s, poisProb (lam * (k i.castSucc : ℝ)) (k i.succ)
  | 0, k => by simp [gwTrajProb]
  | s + 1, k => by
    rw [List.ofFn_succ, gwTrajProb, Fin.prod_univ_succ]
    congr 1
    exact gwTrajProb_ofFn lam s (fun i => k i.succ)

private lemma card_rootedInForest_height_eq_canonical {W : Type*} [Fintype W]
    (R : Finset W) (r m' h : ℕ) (hW : Fintype.card W = m') (hR : R.card = r) :
    open Classical in
    (Finset.univ.filter (fun g : W → W => isRootedInForest R g ∧ forestHasHeightLe R g h)).card =
      (Finset.univ.filter (fun g : Fin m' → Fin m' =>
        isRootedInForest (Finset.univ.filter (fun v : Fin m' => v.1 < r)) g ∧
        forestHasHeightLe (Finset.univ.filter (fun v : Fin m' => v.1 < r)) g h)).card := by
  classical
  have hr_le : r ≤ m' := by
    rw [← hR, ← hW]; exact Finset.card_le_univ R
  have h1 : Fintype.card {w : W // w ∈ R} = r := by rw [Fintype.card_coe, hR]
  have h2 : Fintype.card {w : W // w ∉ R} = m' - r := by
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun w : W => w ∉ R) = Rᶜ := by ext; simp
    rw [this, Finset.card_compl, hW, hR]
  let e₁ : {w : W // w ∈ R} ≃ Fin r := Fintype.equivFinOfCardEq h1
  let e₂ : {w : W // w ∉ R} ≃ Fin (m' - r) := Fintype.equivFinOfCardEq h2
  let e : W ≃ Fin m' :=
    (Equiv.sumCompl (· ∈ R)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr_le))))
  have hmap : R.map e.toEmbedding = Finset.univ.filter (fun v : Fin m' => v.1 < r) := by
    ext v
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp [e, Equiv.sumCompl_symm_apply_of_pos hw]
    · intro hv
      let i : Fin r := ⟨v.1, hv⟩
      let w : W := (e₁.symm i).1
      have hw : w ∈ R := (e₁.symm i).2
      refine ⟨w, hw, ?_⟩
      ext
      simp [e, w, Equiv.sumCompl_symm_apply_of_pos hw, i]
  rw [← hmap]
  convert card_rootedInForest_height_congr e R h

private lemma card_rootedInForest_canonical_pos (r m' : ℕ) (hr : 1 ≤ r) (hle : r ≤ m') :
    open Classical in
    let R : Finset (Fin m') := Finset.univ.filter (fun v : Fin m' => v.1 < r)
    (Finset.univ.filter (fun f : Fin m' → Fin m' => isRootedInForest R f)).card =
      if r < m' then r * m' ^ (m' - r - 1) else 1 := by
  classical
  intro R
  have hRcard : R.card = r := by
    have heq : R.card = Fintype.card (Fin r) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun v hv => (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Fin r))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (congrArg (Fin.val (n := r)) hab))
        (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    simpa using heq
  split_ifs with hlt
  · have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    have hlt' : R.card < Fintype.card (Fin m') := by rw [hRcard, Fintype.card_fin]; exact hlt
    have h := card_rootedInForest R hRne hlt'
    rw [hRcard, Fintype.card_fin] at h
    convert h
  · have hRm : r = m' := by omega
    have hRuniv : R = Finset.univ := by
      ext v; simp [R, hRm]
    rw [hRuniv]
    convert card_rootedInForest_univ

private lemma mem_distLayer {V : Type*} [Fintype V] {f : V → V} {t : ℕ} {v : V} :
    v ∈ distLayer f t ↔ (f^[t]) v ∈ cyclicVertices f ∧ ∀ j < t, (f^[j]) v ∉ cyclicVertices f := by
  classical
  simp [distLayer]

private lemma distLayer_zero_eq_cyclic {V : Type*} [Fintype V] (f : V → V) :
    distLayer f 0 = cyclicVertices f := by
  classical
  ext v
  simp [distLayer]

private lemma cyclicVertices_map_mem {V : Type*} [Fintype V] {f : V → V} {v : V}
    (hv : v ∈ cyclicVertices f) : f v ∈ cyclicVertices f := by
  classical
  simp only [cyclicVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  obtain ⟨d, hd, hdv⟩ := hv
  exact ⟨d, hd, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hdv]⟩

private lemma cyclicVertices_iterate_mem {V : Type*} [Fintype V] {f : V → V} {v : V}
    (hv : v ∈ cyclicVertices f) : ∀ k : ℕ, (f^[k]) v ∈ cyclicVertices f
  | 0 => hv
  | k + 1 => by rw [Function.iterate_succ_apply']; exact cyclicVertices_map_mem (cyclicVertices_iterate_mem hv k)

private lemma cyclicVertices_injOn {V : Type*} [Fintype V] {f : V → V} {u v : V}
    (hu : u ∈ cyclicVertices f) (hv : v ∈ cyclicVertices f) (heq : f u = f v) : u = v := by
  classical
  simp only [cyclicVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  obtain ⟨d₁, hd₁, hdu⟩ := hu
  obtain ⟨d₂, hd₂, hdv⟩ := hv
  have hu' : (f^[d₁ * d₂]) u = u := by
    have hper := iterate_periodic_of_eq (f := f) (v := u) (i := 0) (d := d₁) (by simpa using hdu) d₂
    simpa [mul_comm] using hper
  have hv' : (f^[d₁ * d₂]) v = v := by
    have hper := iterate_periodic_of_eq (f := f) (v := v) (i := 0) (d := d₂) (by simpa using hdv) d₁
    simpa using hper
  have hpos : 1 ≤ d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  have hsub : d₁ * d₂ = (d₁ * d₂ - 1) + 1 := by omega
  calc u = (f^[d₁ * d₂]) u := hu'.symm
    _ = (f^[d₁ * d₂ - 1]) (f u) := by conv_lhs => rw [hsub, Function.iterate_succ_apply]
    _ = (f^[d₁ * d₂ - 1]) (f v) := by rw [heq]
    _ = (f^[d₁ * d₂]) v := by conv_rhs => rw [hsub, Function.iterate_succ_apply]
    _ = v := hv'

private lemma distLayer_disjoint {V : Type*} [Fintype V] (f : V → V) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (distLayer f t₁) (distLayer f t₂) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [distLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hv₂.2 t₁ hlt hv₁.1
  · exact hv₁.2 t₂ hgt hv₂.1

private lemma distLayer_succ_map_mem {V : Type*} [Fintype V] {f : V → V} {t : ℕ} {v : V}
    (hv : v ∈ distLayer f (t + 1)) : f v ∈ distLayer f t := by
  classical
  simp only [distLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  refine ⟨by rw [← Function.iterate_succ_apply]; exact hv.1, fun j hj => ?_⟩
  rw [← Function.iterate_succ_apply]
  exact hv.2 (j + 1) (Nat.succ_lt_succ hj)

private lemma perm_exists_pow_apply_eq {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    ∃ d : ℕ, 1 ≤ d ∧ ((π : α → α)^[d]) x = x := by
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => ((π : α → α)^[i.1]) x) hlt
  have haux : ∀ i j : ℕ, i < j → ((π : α → α)^[i]) x = ((π : α → α)^[j]) x →
      ∃ d : ℕ, 1 ≤ d ∧ ((π : α → α)^[d]) x = x := by
    intro i j hlt' hij
    refine ⟨j - i, by omega, ?_⟩
    have hsplit : ((π : α → α)^[i]) (((π : α → α)^[j - i]) x) = ((π : α → α)^[i]) x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt'), hij]
    exact (Function.Injective.iterate π.injective i) hsplit
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact haux a.1 b.1 h hab
  · exact haux b.1 a.1 h hab.symm

/-- Exact functional-graph layer decomposition identity (Section 7, Proposition 7.3):
for `n ≥ 1`, `s ≥ 1`, layer sizes `k : Fin (s + 1) → ℕ` with `k 0 ≥ 1`, `k s ≥ 1`,
`M_le := ∑ t : Fin s, k t.castSucc < n`, `n' := n - M_le ≥ k s`, and `m ≥ s`,
the uniform probability over `f : Fin n → Fin n` that `|L_t(f)| = k t` (`0 ≤ t ≤ s`) and
`Height(f) ≤ m` equals the exact Poisson / `GW(1)` / rooted-forest product. -/
theorem randomMapping_layer_decomposition (n : ℕ) [NeZero n] (s : ℕ) (hs : 1 ≤ s)
    (k : Fin (s + 1) → ℕ)
    (hk0 : 1 ≤ k 0) (hks : 1 ≤ k (Fin.last s))
    (hsum : ∑ t : Fin s, k t.castSucc + k (Fin.last s) ≤ n)
    (m : ℕ) (hm : s ≤ m) :
    let M_le := ∑ t : Fin s, k t.castSucc
    let n' := n - M_le
    let ks_list : List ℕ := List.ofFn (fun i : Fin s => k i.succ)
    (FinProb.uniform (Ω := Fin n → Fin n)).prob
      (fun f => (∀ t : Fin (s + 1), (distLayer f t.1).card = k t) ∧ hasHeightLe f m) =
      ((n.factorial : ℝ) * Real.exp (n : ℝ) / ((n : ℝ) ^ n)) *
        gwTrajProb 1 (k 0) ks_list *
        ((k (Fin.last s) : ℝ) / (n' : ℝ)) *
        poisProb (n' : ℝ) (n' - k (Fin.last s)) *
        forestHeightLeProb (k (Fin.last s)) n' (m - s) := by
  classical
  intro M_le n' ks_list
  have hM_le_lt : M_le < n := by omega
  have hks_le_n' : k (Fin.last s) ≤ n' := by omega
  have hn'_pos : 1 ≤ n' := by omega
  have hsum_full : ∑ t : Fin (s + 1), k t = M_le + k (Fin.last s) := by
    rw [Fin.sum_univ_castSucc]
  -- Define the target sizes for the `(s + 2)`-part ordered partition `(L_0, ..., L_s, V_rem)`.
  let sizes : Fin (s + 2) → ℕ :=
    Fin.snoc k (n' - k (Fin.last s))
  have hsizes_cast : ∀ t : Fin (s + 1), sizes t.castSucc = k t := fun t => by simp [sizes]
  have hsizes_last : sizes (Fin.last (s + 1)) = n' - k (Fin.last s) := by simp [sizes]
  have hsizes_sum : ∑ i : Fin (s + 2), sizes i = Fintype.card (Fin n) := by
    rw [Fin.sum_univ_castSucc, hsizes_last, Fintype.card_fin]
    simp_rw [hsizes_cast]
    rw [hsum_full]
    omega
  -- Define good maps and good colorings.
  let goodMaps : Finset (Fin n → Fin n) := Finset.univ.filter (fun f =>
    (∀ t : Fin (s + 1), (distLayer f t.1).card = k t) ∧ hasHeightLe f m)
  let goodColors : Finset (Fin n → Fin (s + 2)) := Finset.univ.filter (fun c =>
    ∀ i : Fin (s + 2), (Finset.univ.filter (fun v => c v = i)).card = sizes i)
  -- Canonical layer coloring of a map `f : Fin n → Fin n`.
  let layerColor : (Fin n → Fin n) → (Fin n → Fin (s + 2)) := fun f v =>
    if h : ∃ t : Fin (s + 1), v ∈ distLayer f t.1 then (Classical.choose h).castSucc
    else Fin.last (s + 1)
  have hlayerColor_eq_cast : ∀ (f : Fin n → Fin n) (t : Fin (s + 1)) (v : Fin n),
      layerColor f v = t.castSucc ↔ v ∈ distLayer f t.1 := by
    intro f t v
    dsimp only [layerColor]
    split_ifs with h
    · constructor
      · intro heq
        have hteq : Classical.choose h = t := Fin.castSucc_injective _ heq
        rw [← hteq]; exact Classical.choose_spec h
      · intro hv
        congr 1
        by_contra hne
        exact Finset.disjoint_left.mp (distLayer_disjoint f (Fin.val_ne_of_ne hne))
          (Classical.choose_spec h) hv
    · constructor
      · intro heq; exact absurd heq.symm (Fin.castSucc_ne_last t)
      · intro hv; exact absurd ⟨t, hv⟩ h
  have hlayerColor_eq_last : ∀ (f : Fin n → Fin n) (v : Fin n),
      layerColor f v = Fin.last (s + 1) ↔ ∀ t : Fin (s + 1), v ∉ distLayer f t.1 := by
    intro f v
    dsimp only [layerColor]
    split_ifs with h
    · constructor
      · intro heq; exact absurd heq (Fin.castSucc_ne_last _)
      · intro hall; obtain ⟨t, ht⟩ := h; exact absurd ht (hall t)
    · push Not at h; simp [h]
  -- Canonical height-bounded forest count on `(Fin n', {v < k_s})`.
  let canonR : Finset (Fin n') := Finset.univ.filter (fun v : Fin n' => v.1 < k (Fin.last s))
  let canonAllF : Finset (Fin n' → Fin n') :=
    Finset.univ.filter (fun f => isRootedInForest canonR f)
  let canonGoodF : Finset (Fin n' → Fin n') :=
    canonAllF.filter (fun f => forestHasHeightLe canonR f (m - s))
  -- Fiber count over each fixed `c ∈ goodColors`.
  have hfiber_card : ∀ c ∈ goodColors,
      (goodMaps.filter (fun f => layerColor f = c)).card =
        (k 0).factorial * (∏ t : Fin s, (k t.castSucc) ^ (k t.succ)) * canonGoodF.card := by
    intro c hc
    have hc_sizes : ∀ i : Fin (s + 2), (Finset.univ.filter (fun v => c v = i)).card = sizes i :=
      (Finset.mem_filter.mp hc).2
    let L : Fin (s + 1) → Finset (Fin n) := fun t => Finset.univ.filter (fun v => c v = t.castSucc)
    let Vrem : Finset (Fin n) := Finset.univ.filter (fun v => c v = Fin.last (s + 1))
    let Wset : Finset (Fin n) := L (Fin.last s) ∪ Vrem
    let W := {v : Fin n // v ∈ Wset}
    let RW : Finset W := Finset.univ.filter (fun v : W => v.1 ∈ L (Fin.last s))
    have hL_card : ∀ t : Fin (s + 1), (L t).card = k t := fun t => by
      simpa [L, hsizes_cast] using hc_sizes t.castSucc
    have hVrem_card : Vrem.card = n' - k (Fin.last s) := by
      simpa [Vrem, hsizes_last] using hc_sizes (Fin.last (s + 1))
    have hL_disj : ∀ t₁ t₂ : Fin (s + 1), t₁ ≠ t₂ → Disjoint (L t₁) (L t₂) := by
      intro t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 : c v = t₁.castSucc := (Finset.mem_filter.mp hv₁).2
      have h2 : c v = t₂.castSucc := (Finset.mem_filter.mp hv₂).2
      exact hne (Fin.castSucc_injective _ (h1.symm.trans h2))
    have hLV_disj : ∀ t : Fin (s + 1), Disjoint (L t) Vrem := by
      intro t
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 : c v = t.castSucc := (Finset.mem_filter.mp hv₁).2
      have h2 : c v = Fin.last (s + 1) := (Finset.mem_filter.mp hv₂).2
      exact Fin.castSucc_ne_last t (h1.symm.trans h2)
    have hW_card : Fintype.card W = n' := by
      rw [Fintype.card_coe, Finset.card_union_of_disjoint (hLV_disj (Fin.last s)),
        hL_card (Fin.last s), hVrem_card]
      omega
    have hRW_card : RW.card = k (Fin.last s) := by
      rw [← hL_card (Fin.last s)]
      refine Finset.card_bij (fun (v : W) _ => v.1)
        (fun v hv => (Finset.mem_filter.mp hv).2)
        (fun a _ b _ hab => Subtype.ext hab)
        (fun v hv => ⟨⟨v, Finset.mem_union_left _ hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    let forestSet := Finset.univ.filter (fun g : W → W =>
      isRootedInForest RW g ∧ forestHasHeightLe RW g (m - s))
    have hforestSet_card : forestSet.card = canonGoodF.card := by
      have h1 := card_rootedInForest_height_eq_canonical RW (k (Fin.last s)) n' (m - s) hW_card hRW_card
      have h2 : canonGoodF = Finset.univ.filter (fun g : Fin n' → Fin n' =>
          isRootedInForest canonR g ∧ forestHasHeightLe canonR g (m - s)) := by
        ext g; simp [canonGoodF, canonAllF]
      rw [h2]
      convert h1
    have hcover : ∀ v : Fin n, (∃ t : Fin (s + 1), v ∈ L t) ∨ v ∈ Vrem := fun v => by
      by_cases hlast : c v = Fin.last (s + 1)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩)
      · exact Or.inl ⟨(c v).castPred hlast,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.castSucc_castPred (c v) hlast).symm⟩⟩
    -- Structured data type for `c`.
    let Data := Equiv.Perm {v : Fin n // v ∈ L 0} ×
      (∀ t : Fin s, {v : Fin n // v ∈ L t.succ} → {v : Fin n // v ∈ L t.castSucc}) ×
      {g : W → W // g ∈ forestSet}
    have hData_card : Fintype.card Data =
        (k 0).factorial * (∏ t : Fin s, (k t.castSucc) ^ (k t.succ)) * canonGoodF.card := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_coe, hL_card 0,
        Fintype.card_pi, Fintype.card_coe, hforestSet_card, ← mul_assoc]
      congr 2
      refine Finset.prod_congr rfl (fun t _ => ?_)
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hL_card, hL_card]
    -- Helper: extract `f ∈ goodMaps.filter (layerColor · = c)` iff `(∀ t, distLayer f t = L t) ∧ hasHeightLe f m`.
    have hmem_fiber : ∀ f : Fin n → Fin n,
        f ∈ goodMaps.filter (fun f => layerColor f = c) ↔
          (∀ t : Fin (s + 1), distLayer f t.1 = L t) ∧ hasHeightLe f m := by
      intro f
      simp only [goodMaps, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hhm⟩, hcol⟩
        refine ⟨fun t => ?_, hhm⟩
        ext v
        rw [← hlayerColor_eq_cast, hcol]
        simp [L]
      · rintro ⟨hL, hhm⟩
        refine ⟨⟨fun t => by rw [hL t, hL_card t], hhm⟩, ?_⟩
        ext v
        by_cases hv : ∃ t : Fin (s + 1), v ∈ L t
        · obtain ⟨t, ht⟩ := hv
          have h1 : layerColor f v = t.castSucc := (hlayerColor_eq_cast f t v).mpr (hL t ▸ ht)
          have h2 : c v = t.castSucc := (Finset.mem_filter.mp ht).2
          rw [h1, h2]
        · push Not at hv
          have h1 : layerColor f v = Fin.last (s + 1) :=
            (hlayerColor_eq_last f v).mpr (fun t => by rw [hL t]; exact hv t)
          have h2 : c v = Fin.last (s + 1) := by
            rcases hcover v with ⟨t, ht⟩ | hvrem
            · exact absurd ht (hv t)
            · exact (Finset.mem_filter.mp hvrem).2
          rw [h1, h2]
    -- Reconstruction map `reconstruct : Data → (Fin n → Fin n)`.
    let reconstruct : Data → (Fin n → Fin n) := fun ⟨π, p, ⟨g, _⟩⟩ v =>
      if h0 : v ∈ L 0 then (π ⟨v, h0⟩).1
      else if hmid : ∃ t : Fin s, v ∈ L t.succ then
        let t := Classical.choose hmid
        (p t ⟨v, Classical.choose_spec hmid⟩).1
      else if hvrem : v ∈ Vrem then (g ⟨v, Finset.mem_union_right _ hvrem⟩).1
      else v
    have hreconstruct_L0 : ∀ d : Data, ∀ v (hv : v ∈ L 0), reconstruct d v = (d.1 ⟨v, hv⟩).1 := by
      intro ⟨π, p, ⟨g, _⟩⟩ v hv; simp [reconstruct, hv]
    have hreconstruct_succ : ∀ d : Data, ∀ (t : Fin s) v (hv : v ∈ L t.succ),
        reconstruct d v = (d.2.1 t ⟨v, hv⟩).1 := by
      intro ⟨π, p, ⟨g, _⟩⟩ t v hv
      have hnot0 : v ∉ L 0 := fun h0 => Finset.disjoint_left.mp (hL_disj 0 t.succ (Fin.succ_ne_zero t).symm) h0 hv
      have hmid : ∃ t' : Fin s, v ∈ L t'.succ := ⟨t, hv⟩
      have hchoose : Classical.choose hmid = t := by
        by_contra hne
        exact Finset.disjoint_left.mp (hL_disj _ _ (fun h => hne (Fin.succ_injective _ h)))
          (Classical.choose_spec hmid) hv
      dsimp only [reconstruct]
      rw [dite_eq_right_iff.mpr (fun h => absurd h hnot0)]
      simp only [hmid, ↓reduceDIte]
      generalize_proofs hspec
      revert hspec
      rw [hchoose]
      intro _; rfl
    have hreconstruct_Vrem : ∀ d : Data, ∀ v (hv : v ∈ Vrem),
        reconstruct d v = (d.2.2.1 ⟨v, Finset.mem_union_right _ hv⟩).1 := by
      intro ⟨π, p, ⟨g, _⟩⟩ v hv
      have hnot0 : v ∉ L 0 := fun h => Finset.disjoint_left.mp (hLV_disj 0) h hv
      have hnotmid : ¬ ∃ t : Fin s, v ∈ L t.succ := by
        rintro ⟨t, ht⟩; exact Finset.disjoint_left.mp (hLV_disj t.succ) ht hv
      simp [reconstruct, hnot0, hnotmid, hv]
    -- Show `reconstruct d ∈ goodMaps.filter (layerColor · = c)`.
    have hreconstruct_mem : ∀ d : Data, reconstruct d ∈ goodMaps.filter (fun f => layerColor f = c) := by
      intro d
      rcases d with ⟨π, p, ⟨g, hg⟩⟩
      let d0 : Data := (π, p, ⟨g, hg⟩)
      have hg' : isRootedInForest RW g ∧ forestHasHeightLe RW g (m - s) := (Finset.mem_filter.mp hg).2
      set f := reconstruct d0
      have hf_L0 : ∀ v (hv : v ∈ L 0), f v = (π ⟨v, hv⟩).1 := hreconstruct_L0 d0
      have hf_succ : ∀ (t : Fin s) v (hv : v ∈ L t.succ), f v = (p t ⟨v, hv⟩).1 := hreconstruct_succ d0
      have hf_Vrem : ∀ v (hv : v ∈ Vrem), f v = (g ⟨v, Finset.mem_union_right _ hv⟩).1 := hreconstruct_Vrem d0
      -- Iterates on `L 0` stay in `L 0` and match `π`.
      have hiter_L0 : ∀ (j : ℕ) (v : Fin n) (hv : v ∈ L 0),
          (f^[j]) v = (((π : {x // x ∈ L 0} → {x // x ∈ L 0})^[j]) ⟨v, hv⟩).1 := by
        intro j
        induction j with
        | zero => intro v _; rfl
        | succ j ih =>
          intro v hv
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hf_L0 v hv]
          exact ih (π ⟨v, hv⟩).1 (π ⟨v, hv⟩).2
      have hL0_inv : ∀ (j : ℕ) (v : Fin n), v ∈ L 0 → (f^[j]) v ∈ L 0 := by
        intro j v hv; rw [hiter_L0 j v hv]; exact (((π : _ → _)^[j]) ⟨v, hv⟩).2
      -- Iterates on `L t` descend one layer per step.
      have hiter_L : ∀ (j : ℕ) (t : Fin (s + 1)) (v : Fin n),
          v ∈ L t → j ≤ t.1 → (f^[j]) v ∈ L ⟨t.1 - j, by omega⟩ := by
        intro j
        induction j with
        | zero => intro t v hv _; simpa using hv
        | succ j ih =>
          intro t v hv hj
          have ht_pos : 0 < t.1 := by omega
          let t' : Fin s := ⟨t.1 - 1, by omega⟩
          have ht_eq : t = t'.succ := by ext; simp [t']; omega
          have hv' : v ∈ L t'.succ := ht_eq ▸ hv
          rw [Function.iterate_succ_apply, hf_succ t' v hv']
          have hstep := ih t'.castSucc (p t' ⟨v, hv'⟩).1 (p t' ⟨v, hv'⟩).2 (by simp [t']; omega)
          convert hstep using 2
          ext; simp [t']; omega
      -- Iterates on `Vrem` follow `g` until hitting `L (Fin.last s)`.
      have hiter_Vrem : ∀ (v : Fin n) (hv : v ∈ Vrem),
          ∃ r : ℕ, 1 ≤ r ∧ r ≤ m - s ∧
            (∀ j < r, (f^[j]) v ∈ Vrem ∧ (f^[j]) v = ((g^[j]) ⟨v, Finset.mem_union_right _ hv⟩).1) ∧
            (f^[r]) v ∈ L (Fin.last s) ∧
            (∀ j : ℕ, 1 ≤ j → j < r → (f^[j]) v ≠ v) := by
        intro v hv
        let vW : W := ⟨v, Finset.mem_union_right _ hv⟩
        have hex : ∃ j : ℕ, (g^[j]) vW ∈ RW := ⟨m - s, hg'.2 vW⟩
        let r := Nat.find hex
        have hr_spec : (g^[r]) vW ∈ RW := Nat.find_spec hex
        have hr_le : r ≤ m - s := Nat.find_le (hg'.2 vW)
        have hvW_notRW : vW ∉ RW := by
          intro hmem
          have hvL : v ∈ L (Fin.last s) := (Finset.mem_filter.mp hmem).2
          exact Finset.disjoint_left.mp (hLV_disj (Fin.last s)) hvL hv
        have hr_pos : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          rw [hr0] at hr_spec
          exact hvW_notRW hr_spec
        have hagree : ∀ j ≤ r, (f^[j]) v = ((g^[j]) vW).1 := by
          intro j hj
          induction j with
          | zero => rfl
          | succ j ih =>
            have hj_lt : j < r := by omega
            have hnotRW : (g^[j]) vW ∉ RW := Nat.find_min hex hj_lt
            have hmemW : ((g^[j]) vW).1 ∈ Wset := ((g^[j]) vW).2
            have hmemVrem : ((g^[j]) vW).1 ∈ Vrem := by
              rcases Finset.mem_union.mp hmemW with hL_mem | hV_mem
              · exact absurd (show (g^[j]) vW ∈ RW from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_mem⟩) hnotRW
              · exact hV_mem
            rw [Function.iterate_succ_apply', ih (le_of_lt hj_lt), hf_Vrem _ hmemVrem,
              Function.iterate_succ_apply']
        refine ⟨r, hr_pos, hr_le, fun j hj => ?_, ?_, fun j hj1 hj2 heq => ?_⟩
        · have hnotRW : (g^[j]) vW ∉ RW := Nat.find_min hex hj
          have hmemVrem : ((g^[j]) vW).1 ∈ Vrem := by
            rcases Finset.mem_union.mp ((g^[j]) vW).2 with hL_mem | hV_mem
            · exact absurd (show (g^[j]) vW ∈ RW from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_mem⟩) hnotRW
            · exact hV_mem
          rw [hagree j (le_of_lt hj)]
          exact ⟨hmemVrem, rfl⟩
        · rw [hagree r le_rfl]
          exact (Finset.mem_filter.mp hr_spec).2
        · have hgj : (g^[j]) vW = vW := Subtype.ext (by rw [← hagree j (le_of_lt hj2), heq])
          have hper : ∀ q : ℕ, (g^[0 + q * j]) vW = (g^[0]) vW :=
            iterate_periodic_of_eq (i := 0) (d := j) (by simpa using hgj)
          have hr_fix : g ((g^[r]) vW) = (g^[r]) vW := hg'.1.1 _ hr_spec
          have hge : r ≤ r * j := by nlinarith
          have hvW_eq : vW = (g^[r]) vW := by
            calc vW = (g^[0 + r * j]) vW := (hper r).symm
              _ = (g^[r * j]) vW := by simp
              _ = (g^[r]) vW := iterate_eq_of_ge_fix hr_fix hge
          exact hvW_notRW (hvW_eq ▸ hr_spec)
      -- Characterize `cyclicVertices f = L 0`.
      have hcyc : cyclicVertices f = L 0 := by
        ext v
        constructor
        · intro hv_cyc
          by_contra hnot0
          rcases hcover v with ⟨t, ht⟩ | hvrem
          · have ht_ne0 : t ≠ 0 := fun h => hnot0 (h ▸ ht)
            simp only [cyclicVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv_cyc
            obtain ⟨d, hd, hdv⟩ := hv_cyc
            rcases le_or_gt d t.1 with hle | hgt
            · have hmem := hiter_L d t v ht hle
              rw [hdv] at hmem
              have hne : t ≠ ⟨t.1 - d, by omega⟩ := by
                intro heq; have := congrArg Fin.val heq; simp at this; omega
              exact Finset.disjoint_left.mp (hL_disj _ _ hne) ht hmem
            · have hreach0 : (f^[t.1]) v ∈ L 0 := by
                have := hiter_L t.1 t v ht le_rfl
                simpa using this
              have hmem0 : (f^[d]) v ∈ L 0 := by
                have : d = (d - t.1) + t.1 := by omega
                rw [this, Function.iterate_add_apply]
                exact hL0_inv (d - t.1) _ hreach0
              rw [hdv] at hmem0
              exact hnot0 hmem0
          · simp only [cyclicVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv_cyc
            obtain ⟨d, hd, hdv⟩ := hv_cyc
            obtain ⟨r, hr_pos, _, _, hr_L, hno_ret⟩ := hiter_Vrem v hvrem
            rcases lt_or_ge d r with hlt | hge
            · exact hno_ret d hd hlt hdv
            · have hmem_ls : (f^[r]) v ∈ L (Fin.last s) := hr_L
              rcases le_or_gt (d - r) s with hle' | hgt'
              · have hmemL := hiter_L (d - r) (Fin.last s) ((f^[r]) v) hmem_ls hle'
                rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge, hdv] at hmemL
                exact Finset.disjoint_left.mp (hLV_disj _) hmemL hvrem
              · have hreach0 : (f^[s]) ((f^[r]) v) ∈ L 0 := by
                  have := hiter_L s (Fin.last s) ((f^[r]) v) hmem_ls le_rfl
                  simpa using this
                have hmem0 : (f^[d]) v ∈ L 0 := by
                  have : d = (d - r - s) + s + r := by omega
                  rw [this, Function.iterate_add_apply, Function.iterate_add_apply]
                  exact hL0_inv (d - r - s) _ hreach0
                rw [hdv] at hmem0
                exact Finset.disjoint_left.mp (hLV_disj 0) hmem0 hvrem
        · intro hv0
          obtain ⟨d, hd, hdv⟩ := perm_exists_pow_apply_eq π ⟨v, hv0⟩
          simp only [cyclicVertices, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨d, hd, by rw [hiter_L0 d v hv0, hdv]⟩
      -- Prove `(∀ t, distLayer f t.1 = L t) ∧ hasHeightLe f m`.
      rw [hmem_fiber]
      refine ⟨fun t => ?_, fun v => ?_⟩
      · ext v
        simp only [distLayer, Finset.mem_filter, Finset.mem_univ, true_and, hcyc]
        constructor
        · rintro ⟨ht_mem, hmin⟩
          rcases hcover v with ⟨t', ht'⟩ | hvrem
          · have ht_eq : t' = t := by
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · have h0 : (f^[t'.1]) v ∈ L 0 := by
                  have := hiter_L t'.1 t' v ht' le_rfl; simpa using this
                exact hmin t'.1 hlt h0
              · have hmem := hiter_L t.1 t' v ht' (le_of_lt hgt)
                have hne0 : (⟨t'.1 - t.1, by omega⟩ : Fin (s + 1)) ≠ 0 := by
                  intro h; have := congrArg Fin.val h; simp at this; omega
                exact Finset.disjoint_left.mp (hL_disj _ 0 hne0) hmem ht_mem
            exact ht_eq ▸ ht'
          · exfalso
            obtain ⟨r, hr_pos, _, hbefore, hr_L, _⟩ := hiter_Vrem v hvrem
            rcases lt_or_ge t.1 r with hlt | hge
            · exact Finset.disjoint_left.mp (hLV_disj 0) ht_mem (hbefore t.1 hlt).1
            · have hsub_lt : t.1 - r < s := by omega
              have hmem := hiter_L (t.1 - r) (Fin.last s) ((f^[r]) v) hr_L (le_of_lt hsub_lt)
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge] at hmem
              have hne0 : (⟨(Fin.last s).1 - (t.1 - r), by omega⟩ : Fin (s + 1)) ≠ 0 := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              exact Finset.disjoint_left.mp (hL_disj _ 0 hne0) hmem ht_mem
        · intro hv
          refine ⟨by have := hiter_L t.1 t v hv le_rfl; simpa using this, fun j hj => ?_⟩
          have hmem := hiter_L j t v hv (le_of_lt hj)
          have hne0 : (⟨t.1 - j, by omega⟩ : Fin (s + 1)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          exact Finset.disjoint_left.mp (hL_disj _ 0 hne0) hmem
      · rw [hcyc]
        rcases hcover v with ⟨t, ht⟩ | hvrem
        · have ht_le : t.1 ≤ m := le_trans (Nat.lt_succ_iff.mp t.2) hm
          have h0 : (f^[t.1]) v ∈ L 0 := by
            have := hiter_L t.1 t v ht le_rfl; simpa using this
          rw [show m = (m - t.1) + t.1 by omega, Function.iterate_add_apply]
          exact hL0_inv (m - t.1) _ h0
        · obtain ⟨r, _, hr_le, _, hr_L, _⟩ := hiter_Vrem v hvrem
          have h0 : (f^[s]) ((f^[r]) v) ∈ L 0 := by
            have := hiter_L s (Fin.last s) ((f^[r]) v) hr_L le_rfl; simpa using this
          rw [show m = (m - (r + s)) + s + r by omega,
            Function.iterate_add_apply, Function.iterate_add_apply]
          exact hL0_inv (m - (r + s)) _ h0
    -- Forward extraction map `extract : (Fin n → Fin n) → Data` (defined via `dite` on fiber membership).
    let extract_valid : ∀ (f : Fin n → Fin n),
        (∀ t : Fin (s + 1), distLayer f t.1 = L t) → hasHeightLe f m → Data := fun f hL hhm =>
      have hL0 : cyclicVertices f = L 0 := by rw [← distLayer_zero_eq_cyclic]; exact hL 0
      let π_fun : {v : Fin n // v ∈ L 0} → {v : Fin n // v ∈ L 0} := fun v =>
        ⟨f v.1, by
          have hv : v.1 ∈ cyclicVertices f := by rw [hL0]; exact v.2
          have hfv := cyclicVertices_map_mem hv
          rwa [hL0] at hfv⟩
      let π : Equiv.Perm {v : Fin n // v ∈ L 0} :=
        Equiv.ofBijective π_fun ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b hab => Subtype.ext (cyclicVertices_injOn
            (hL0.symm ▸ a.2) (hL0.symm ▸ b.2) (congrArg Subtype.val hab)), rfl⟩)
      let p : ∀ t : Fin s, {v : Fin n // v ∈ L t.succ} → {v : Fin n // v ∈ L t.castSucc} :=
        fun t v => ⟨f v.1, by
          have hv : v.1 ∈ distLayer f (t.1 + 1) := by
            have h := hL t.succ; simp only [Fin.val_succ] at h; exact h.symm ▸ v.2
          have h' := hL t.castSucc; simp only [Fin.val_castSucc] at h'
          exact h' ▸ distLayer_succ_map_mem hv⟩
      let g : W → W := fun v =>
        if hls : v.1 ∈ L (Fin.last s) then v
        else ⟨f v.1, by
          have hvrem : v.1 ∈ Vrem := by
            rcases Finset.mem_union.mp v.2 with h1 | h2
            · exact absurd h1 hls
            · exact h2
          rcases hcover (f v.1) with ⟨t, ht⟩ | hfv
          · by_cases hts : t = Fin.last s
            · exact Finset.mem_union_left _ (hts ▸ ht)
            · exfalso
              have ht_lt : t.1 < s := by
                have := t.2; have := Fin.val_ne_of_ne hts; simp at this; omega
              have hfv_dl : f v.1 ∈ distLayer f t.1 := (hL t).symm ▸ ht
              have hfv_cyc : (f^[t.1 + 1]) v.1 ∈ cyclicVertices f := by
                rw [Function.iterate_succ_apply]; exact (mem_distLayer.mp hfv_dl).1
              have hex : ∃ j : ℕ, (f^[j]) v.1 ∈ cyclicVertices f := ⟨t.1 + 1, hfv_cyc⟩
              let d := Nat.find hex
              have hd_le : d ≤ t.1 + 1 := Nat.find_le hfv_cyc
              have hd_lt : d < s + 1 := by omega
              have hv_dl : v.1 ∈ distLayer f d :=
                mem_distLayer.mpr ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
              have hv_L : v.1 ∈ L ⟨d, hd_lt⟩ := (hL ⟨d, hd_lt⟩) ▸ hv_dl
              exact Finset.disjoint_left.mp (hLV_disj ⟨d, hd_lt⟩) hv_L hvrem
          · exact Finset.mem_union_right _ hfv⟩
      have hg_mem : g ∈ forestSet := by
        simp only [forestSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hg_fix : ∀ v ∈ RW, g v = v := by
          intro v hv
          have hvL : v.1 ∈ L (Fin.last s) := (Finset.mem_filter.mp hv).2
          simp [g, hvL]
        have hg_height : forestHasHeightLe RW g (m - s) := by
          intro v
          by_cases hvL : v.1 ∈ L (Fin.last s)
          · have hvRW : v ∈ RW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvL⟩
            rw [iterate_eq_of_fix (hg_fix v hvRW) (m - s)]
            exact hvRW
          · have hvrem : v.1 ∈ Vrem := by
              rcases Finset.mem_union.mp v.2 with h1 | h2
              · exact absurd h1 hvL
              · exact h2
            have hex : ∃ j : ℕ, (f^[j]) v.1 ∈ cyclicVertices f := ⟨m, hhm v.1⟩
            let d := Nat.find hex
            have hd_le : d ≤ m := Nat.find_le (hhm v.1)
            have hd_gt : s < d := by
              by_contra hle
              have hd_lt : d < s + 1 := by omega
              have hv_dl : v.1 ∈ distLayer f d :=
                mem_distLayer.mpr ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
              have hv_L : v.1 ∈ L ⟨d, hd_lt⟩ := (hL ⟨d, hd_lt⟩) ▸ hv_dl
              exact Finset.disjoint_left.mp (hLV_disj ⟨d, hd_lt⟩) hv_L hvrem
            have hg_step : ∀ w : W, w.1 ∉ L (Fin.last s) → (g w).1 = f w.1 := fun w hw => by
              simp [g, hw]
            have hagree : ∀ j ≤ d - s, ((g^[j]) v).1 = (f^[j]) v.1 := by
              intro j hj
              induction j with
              | zero => rfl
              | succ j ih =>
                have hj_lt : j < d - s := by omega
                have hnotL : ((g^[j]) v).1 ∉ L (Fin.last s) := by
                  rw [ih (le_of_lt hj_lt)]
                  intro hmem
                  have hdl : (f^[j]) v.1 ∈ distLayer f s := by
                    have h := hL (Fin.last s); simp only [Fin.val_last] at h; exact h.symm ▸ hmem
                  have hcyc : (f^[s]) ((f^[j]) v.1) ∈ cyclicVertices f := (mem_distLayer.mp hdl).1
                  rw [← Function.iterate_add_apply] at hcyc
                  exact Nat.find_min hex (by omega) hcyc
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  hg_step _ hnotL, ih (le_of_lt hj_lt)]
            have hhit : (g^[d - s]) v ∈ RW := by
              simp only [RW, Finset.mem_filter, Finset.mem_univ, true_and, hagree (d - s) le_rfl]
              have hdl : (f^[d - s]) v.1 ∈ distLayer f s := by
                rw [mem_distLayer]
                refine ⟨?_, fun j hj => ?_⟩
                · rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hd_gt)]
                  exact Nat.find_spec hex
                · rw [← Function.iterate_add_apply]
                  exact Nat.find_min hex (by omega)
              have h := hL (Fin.last s); simp only [Fin.val_last] at h
              exact h ▸ hdl
            rw [iterate_eq_of_ge_fix (hg_fix _ hhit) (by omega)]
            exact hhit
        exact ⟨⟨hg_fix, fun v => ⟨m - s, hg_height v⟩⟩, hg_height⟩
      (π, p, ⟨g, hg_mem⟩)
    -- Conclude via `Finset.card_bij` between `Finset.univ : Finset Data` and the fiber!
    rw [← hData_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (d : Data) _ => reconstruct d)
      (fun d _ => hreconstruct_mem d) ?_ ?_
    · intro d₁ _ d₂ _ heq
      rcases d₁ with ⟨π₁, p₁, ⟨g₁, hg₁⟩⟩
      rcases d₂ with ⟨π₂, p₂, ⟨g₂, hg₂⟩⟩
      let dd₁ : Data := (π₁, p₁, ⟨g₁, hg₁⟩)
      let dd₂ : Data := (π₂, p₂, ⟨g₂, hg₂⟩)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply Equiv.ext; intro v; apply Subtype.ext
        have h := congrFun heq v.1
        rw [hreconstruct_L0 dd₁ v.1 v.2, hreconstruct_L0 dd₂ v.1 v.2] at h
        exact h
      · funext t v; apply Subtype.ext
        have h := congrFun heq v.1
        rw [hreconstruct_succ dd₁ t v.1 v.2, hreconstruct_succ dd₂ t v.1 v.2] at h
        exact h
      · apply Subtype.ext; funext v; apply Subtype.ext
        by_cases hvL : v.1 ∈ L (Fin.last s)
        · have hvRW : v ∈ RW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvL⟩
          have h1 : g₁ v = v := (Finset.mem_filter.mp hg₁).2.1.1 v hvRW
          have h2 : g₂ v = v := (Finset.mem_filter.mp hg₂).2.1.1 v hvRW
          dsimp only
          rw [h1, h2]
        · have hvrem : v.1 ∈ Vrem := by
            rcases Finset.mem_union.mp v.2 with h1 | h2
            · exact absurd h1 hvL
            · exact h2
          have h := congrFun heq v.1
          rw [hreconstruct_Vrem dd₁ v.1 hvrem, hreconstruct_Vrem dd₂ v.1 hvrem] at h
          exact h
    · intro f hf
      have hf' := (hmem_fiber f).mp hf
      refine ⟨extract_valid f hf'.1 hf'.2, Finset.mem_univ _, ?_⟩
      funext v
      by_cases h0 : v ∈ L 0
      · exact hreconstruct_L0 (extract_valid f hf'.1 hf'.2) v h0
      · by_cases hmid : ∃ t : Fin s, v ∈ L t.succ
        · obtain ⟨t, ht⟩ := hmid
          exact hreconstruct_succ (extract_valid f hf'.1 hf'.2) t v ht
        · have hvrem : v ∈ Vrem := by
            rcases hcover v with ⟨t, ht⟩ | hvrem
            · refine Fin.cases (fun h => absurd h h0) (fun t' h => absurd ⟨t', h⟩ hmid) t ht
            · exact hvrem
          rw [hreconstruct_Vrem (extract_valid f hf'.1 hf'.2) v hvrem]
          have hnotL : v ∉ L (Fin.last s) := fun h => Finset.disjoint_left.mp (hLV_disj (Fin.last s)) h hvrem
          simp [extract_valid, hnotL]
  -- Sum over `c ∈ goodColors` to get the exact cardinality of `goodMaps`.
  have hgoodMaps_card : goodMaps.card =
      goodColors.card * ((k 0).factorial * (∏ t : Fin s, (k t.castSucc) ^ (k t.succ)) * canonGoodF.card) := by
    have hpart : goodMaps.card = ∑ c ∈ goodColors, (goodMaps.filter (fun f => layerColor f = c)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := layerColor) (t := goodColors)]
      intro f hf
      have hf' := (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2
      simp only [Finset.mem_coe, goodColors, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      refine Fin.lastCases ?_ (fun t => ?_) i
      · rw [hsizes_last]
        have hdisj_union : (Finset.univ.biUnion (fun t : Fin (s + 1) => distLayer f t.1)).card =
            ∑ t : Fin (s + 1), k t := by
          rw [Finset.card_biUnion (fun a _ b _ hab => distLayer_disjoint f (Fin.val_ne_of_ne hab))]
          exact Finset.sum_congr rfl (fun t _ => hf'.1 t)
        have heq_compl : Finset.univ.filter (fun v : Fin n => layerColor f v = Fin.last (s + 1)) =
            (Finset.univ.biUnion (fun t : Fin (s + 1) => distLayer f t.1))ᶜ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            Finset.mem_biUnion, hlayerColor_eq_last, not_exists]
        rw [heq_compl, Finset.card_compl, Fintype.card_fin, hdisj_union, hsum_full]
        omega
      · rw [hsizes_cast]
        have heq : Finset.univ.filter (fun v : Fin n => layerColor f v = t.castSucc) = distLayer f t.1 := by
          ext v; simp [hlayerColor_eq_cast]
        rw [heq]; exact hf'.1 t
    rw [hpart, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
  -- Now convert to ℝ and simplify the exact algebraic / exponential identity.
  have hprob_lhs : (FinProb.uniform (Ω := Fin n → Fin n)).prob
      (fun f => (∀ t : Fin (s + 1), (distLayer f t.1).card = k t) ∧ hasHeightLe f m) =
      (goodMaps.card : ℝ) / ((n : ℝ) ^ n) := by
    simp only [FinProb.prob, FinProb.uniform, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_eq_mul_inv]
    congr 2
    dsimp only [goodMaps]
    congr 1
    ext f
    simp
  rw [hprob_lhs, hgoodMaps_card]
  -- Relate `goodColors.card` to `n! / ∏ sizes!`.
  have hcol_nat := card_orderedPartitions_mul_fact (s + 2) sizes hsizes_sum
  rw [Fintype.card_fin] at hcol_nat
  have hprod_sizes : (∏ i : Fin (s + 2), (sizes i).factorial) =
      (k 0).factorial * (∏ t : Fin s, (k t.succ).factorial) * (n' - k (Fin.last s)).factorial := by
    rw [Fin.prod_univ_castSucc, hsizes_last]
    simp_rw [hsizes_cast]
    rw [Fin.prod_univ_succ]
  rw [hprod_sizes] at hcol_nat
  have hcol_real : (goodColors.card : ℝ) =
      (n.factorial : ℝ) /
        (((k 0).factorial : ℝ) * (∏ t : Fin s, ((k t.succ).factorial : ℝ)) *
          ((n' - k (Fin.last s)).factorial : ℝ)) := by
    have hne : (((k 0).factorial : ℝ) * (∏ t : Fin s, ((k t.succ).factorial : ℝ)) *
        ((n' - k (Fin.last s)).factorial : ℝ)) ≠ 0 := by
      positivity
    rw [eq_div_iff hne]
    exact_mod_cast hcol_nat
  -- Relate `gwTrajProb 1 (k 0) ks_list` to product of `poisProb`.
  have hgw : gwTrajProb 1 (k 0) ks_list =
      Real.exp (-(M_le : ℝ)) *
        ((∏ t : Fin s, ((k t.castSucc : ℝ) ^ (k t.succ))) /
          (∏ t : Fin s, ((k t.succ).factorial : ℝ))) := by
    rw [gwTrajProb_ofFn]
    simp only [poisProb, one_mul, mul_div_assoc, Finset.prod_mul_distrib,
      ← Real.exp_sum, Finset.sum_neg_distrib, Finset.prod_div_distrib]
    congr 2
    simp [M_le]
  -- Relate `canonGoodF.card` to `canonAllF.card * forestHeightLeProb`.
  have hall_eq := card_rootedInForest_canonical_pos (k (Fin.last s)) n' hks hks_le_n'
  have hall_pos : 0 < canonAllF.card := by
    change 0 < (Finset.univ.filter (fun f : Fin n' → Fin n' => isRootedInForest canonR f)).card
    rw [hall_eq]
    split_ifs <;> positivity
  have hgood_eq : (canonGoodF.card : ℝ) =
      (canonAllF.card : ℝ) * forestHeightLeProb (k (Fin.last s)) n' (m - s) := by
    have hne : (canonAllF.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hall_pos)
    dsimp only [forestHeightLeProb]
    have hall_ne0 : canonAllF.card ≠ 0 := ne_of_gt hall_pos
    change (canonGoodF.card : ℝ) =
      (canonAllF.card : ℝ) * (if canonAllF.card = 0 then 0 else (canonGoodF.card : ℝ) / (canonAllF.card : ℝ))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hall_ne0), mul_div_cancel₀ _ hne]
  -- Relate `canonAllF.card` to `(k_s / n') * (n')^(n' - k_s)`.
  have hall_real : (canonAllF.card : ℝ) =
      ((k (Fin.last s) : ℝ) / (n' : ℝ)) * (n' : ℝ) ^ (n' - k (Fin.last s)) := by
    have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change ((Finset.univ.filter (fun f : Fin n' → Fin n' => isRootedInForest canonR f)).card : ℝ) = _
    rw [hall_eq]
    split_ifs with hlt
    · push_cast
      have hpow : (n' : ℝ) ^ (n' - k (Fin.last s)) =
          (n' : ℝ) * (n' : ℝ) ^ (n' - k (Fin.last s) - 1) := by
        rw [← pow_succ', show n' - k (Fin.last s) - 1 + 1 = n' - k (Fin.last s) by omega]
      rw [hpow]
      field_simp [hn'_ne]
    · have heq : k (Fin.last s) = n' := by omega
      simp [heq, hn'_ne]
  -- Combine all real identities.
  have hexp_cancel : Real.exp (n : ℝ) * Real.exp (-(M_le : ℝ)) * Real.exp (-(n' : ℝ)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have hsum_real : (n : ℝ) + -(M_le : ℝ) + -(n' : ℝ) = 0 := by
      have hn_eq : M_le + n' = n := by omega
      have : (M_le : ℝ) + (n' : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      linarith
    rw [hsum_real, Real.exp_zero]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [hcol_real, hgood_eq, hall_real, hgw]
  dsimp only [poisProb]
  have hk0_ne : ((k 0).factorial : ℝ) ≠ 0 := by positivity
  have hprod_ne : (∏ t : Fin s, ((k t.succ).factorial : ℝ)) ≠ 0 := by positivity
  have hrem_ne : ((n' - k (Fin.last s)).factorial : ℝ) ≠ 0 := by positivity
  have hnn_ne : ((n : ℝ) ^ n) ≠ 0 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    exact pow_ne_zero n hn_ne
  have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (n.factorial : ℝ) / (((k 0).factorial : ℝ) * (∏ t : Fin s, ((k t.succ).factorial : ℝ)) *
        ((n' - k (Fin.last s)).factorial : ℝ)) *
      (((k 0).factorial : ℝ) * (∏ t : Fin s, (k t.castSucc : ℝ) ^ k t.succ) *
        (((k (Fin.last s) : ℝ) / (n' : ℝ) * (n' : ℝ) ^ (n' - k (Fin.last s))) *
          forestHeightLeProb (k (Fin.last s)) n' (m - s))) / (n : ℝ) ^ n
      = (n.factorial : ℝ) / (n : ℝ) ^ n *
          ((∏ t : Fin s, (k t.castSucc : ℝ) ^ k t.succ) /
            (∏ t : Fin s, ((k t.succ).factorial : ℝ))) *
          ((k (Fin.last s) : ℝ) / (n' : ℝ)) *
          ((n' : ℝ) ^ (n' - k (Fin.last s)) / ((n' - k (Fin.last s)).factorial : ℝ)) *
          forestHeightLeProb (k (Fin.last s)) n' (m - s) *
          (Real.exp (n : ℝ) * Real.exp (-(M_le : ℝ)) * Real.exp (-(n' : ℝ))) := by
        rw [hexp_cancel, mul_one]
        field_simp [hk0_ne, hprod_ne, hrem_ne, hnn_ne, hn'_ne]
    _ = (n.factorial : ℝ) * Real.exp (n : ℝ) / (n : ℝ) ^ n *
          (Real.exp (-(M_le : ℝ)) *
            ((∏ t : Fin s, (k t.castSucc : ℝ) ^ k t.succ) /
              (∏ t : Fin s, ((k t.succ).factorial : ℝ)))) *
          ((k (Fin.last s) : ℝ) / (n' : ℝ)) *
          (Real.exp (-(n' : ℝ)) * (n' : ℝ) ^ (n' - k (Fin.last s)) /
            ((n' - k (Fin.last s)).factorial : ℝ)) *
          forestHeightLeProb (k (Fin.last s)) n' (m - s) := by
        ring

end SzykulaAvgReset
