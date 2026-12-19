module

public import Defs
public import FinProb
public import Parameters
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image

@[expose] public section

/-!
# DFABasics: Deterministic DFA Infrastructure, `rt < n³` Bound & Uniform Law Bridge

Provides word-action algebra (`applyWord`, `imageSet`, `preimageSet`), deterministic
reset-threshold bounds (including greedy pair-BFS `resetThreshold A < n ^ 3` and
closed-set resetting), and exact bridges between `Defs.lean` (`probSyncAndResetLe`,
`condExpResetThreshold`, `condProbResetLe`) and `FinProb.uniform` on `BinaryDFA n`.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Word Action, Images, and Preimages -/

/-- Forward image `δ_w(S)` of a state set `S` under a word `w`. -/
def imageSet {n : ℕ} (A : BinaryDFA n) (w : List Bool) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.image (applyWord A w)

/-- Preimage `δ_w^{-1}(z)` of a state `z` under a word `w`. -/
def preimageSet {n : ℕ} (A : BinaryDFA n) (w : List Bool) (z : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => applyWord A w x = z)

/-- A subset `T ⊆ Fin n` is closed (invariant) under `A` if `δ_a(T) ∪ δ_b(T) ⊆ T`. -/
def IsClosedSet {n : ℕ} (A : BinaryDFA n) (T : Finset (Fin n)) : Prop :=
  ∀ c : Bool, ∀ x ∈ T, A c x ∈ T

@[simp] lemma applyWord_nil {n : ℕ} (A : BinaryDFA n) (q : Fin n) :
    applyWord A [] q = q := rfl

@[simp] lemma applyWord_cons {n : ℕ} (A : BinaryDFA n) (c : Bool) (w : List Bool) (q : Fin n) :
    applyWord A (c :: w) q = applyWord A w (A c q) := rfl

lemma applyWord_append {n : ℕ} (A : BinaryDFA n) (w₁ w₂ : List Bool) (q : Fin n) :
    applyWord A (w₁ ++ w₂) q = applyWord A w₂ (applyWord A w₁ q) := by
  simp [applyWord, List.foldl_append]

lemma imageSet_append {n : ℕ} (A : BinaryDFA n) (w₁ w₂ : List Bool) (S : Finset (Fin n)) :
    imageSet A (w₁ ++ w₂) S = imageSet A w₂ (imageSet A w₁ S) := by
  ext y
  simp [imageSet, applyWord_append]

lemma card_imageSet_le {n : ℕ} (A : BinaryDFA n) (w : List Bool) (S : Finset (Fin n)) :
    (imageSet A w S).card ≤ S.card :=
  Finset.card_image_le

lemma isResetWord_iff_card_image_eq_one {n : ℕ} (hn : 1 ≤ n) (A : BinaryDFA n) (w : List Bool) :
    IsResetWord A w ↔ (imageSet A w Finset.univ).card = 1 := by
  constructor
  · rintro ⟨target, htarget⟩
    have hEq : imageSet A w Finset.univ = {target} := by
      ext y
      simp only [imageSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨q, rfl⟩
        exact htarget q
      · rintro rfl
        exact ⟨⟨0, hn⟩, htarget ⟨0, hn⟩⟩
    rw [hEq, Finset.card_singleton]
  · intro hcard
    obtain ⟨target, htarget⟩ := Finset.card_eq_one.mp hcard
    refine ⟨target, fun q => ?_⟩
    have hmem : applyWord A w q ∈ imageSet A w Finset.univ :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
    rw [htarget, Finset.mem_singleton] at hmem
    exact hmem

lemma isResetWord_of_image_subset_singleton {n : ℕ} (A : BinaryDFA n) (w : List Bool)
    (h : (imageSet A w Finset.univ).card ≤ 1) (hn : 1 ≤ n) :
    IsResetWord A w := by
  have hpos : 1 ≤ (imageSet A w Finset.univ).card := by
    have hne : (imageSet A w Finset.univ).Nonempty :=
      ⟨applyWord A w ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
    exact Finset.one_le_card.mpr hne
  exact (isResetWord_iff_card_image_eq_one hn A w).mpr (le_antisymm h hpos)

lemma resetThreshold_le_of_isResetWord {n : ℕ} {A : BinaryDFA n} {w : List Bool}
    (hw : IsResetWord A w) :
    IsSynchronizing A ∧ resetThreshold A ≤ w.length :=
  ⟨⟨w, hw⟩, Nat.sInf_le ⟨w, rfl, hw⟩⟩

/-! ## Greedy Pair-BFS `rt(A) < n³` & Closed-Set Resetting -/

private lemma applyWord_mem_of_isClosedSet {n : ℕ} {A : BinaryDFA n} {T : Finset (Fin n)}
    (hT : IsClosedSet A T) : ∀ (w : List Bool) {x : Fin n}, x ∈ T → applyWord A w x ∈ T
  | [], _, hx => hx
  | c :: w, _, hx => applyWord_mem_of_isClosedSet hT w (hT c _ hx)

private lemma imageSet_subset_of_isClosedSet {n : ℕ} {A : BinaryDFA n} {T : Finset (Fin n)}
    (hT : IsClosedSet A T) (w : List Bool) {S : Finset (Fin n)} (hS : S ⊆ T) :
    imageSet A w S ⊆ T := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact applyWord_mem_of_isClosedSet hT w (hS hx)

/-- Any pair of states inside a closed set `T` that can be merged by some word can be merged
by a word of length at most `T.card.choose 2` (by cutting loops in the unordered-pair graph). -/
private lemma exists_merge_word_le_choose_two {n : ℕ} {A : BinaryDFA n} {T : Finset (Fin n)}
    (hT : IsClosedSet A T) {x y : Fin n} (hx : x ∈ T) (hy : y ∈ T)
    (hmerge : ∃ w : List Bool, applyWord A w x = applyWord A w y) :
    ∃ w : List Bool, w.length ≤ T.card.choose 2 ∧ applyWord A w x = applyWord A w y := by
  classical
  let P : ℕ → Prop := fun k => ∃ w : List Bool, w.length = k ∧ applyWord A w x = applyWord A w y
  have hP : ∃ k, P k := by
    obtain ⟨w, hw⟩ := hmerge
    exact ⟨w.length, w, rfl, hw⟩
  let m := Nat.find hP
  obtain ⟨w, hwlen, hwmerge⟩ := Nat.find_spec hP
  refine ⟨w, ?_, hwmerge⟩
  have hmin : ∀ w' : List Bool, applyWord A w' x = applyWord A w' y → w.length ≤ w'.length := by
    intro w' hw'
    rw [hwlen]
    exact Nat.find_min' hP ⟨w', rfl, hw'⟩
  -- Map each prefix index `i < w.length` to the 2-element subset `{δ_{w[:i]}(x), δ_{w[:i]}(y)}` of `T`.
  let u : Fin w.length → Fin n := fun i => applyWord A (w.take i.1) x
  let v : Fin w.length → Fin n := fun i => applyWord A (w.take i.1) y
  have huv_ne : ∀ i : Fin w.length, u i ≠ v i := by
    intro i heq
    have hle := hmin (w.take i.1) heq
    have hlt : (w.take i.1).length < w.length := by
      rw [List.length_take, Nat.min_eq_left (le_of_lt i.2)]
      exact i.2
    omega
  let f : Fin w.length → {s : Finset (Fin n) // s ∈ T.powersetCard 2} := fun i =>
    ⟨{u i, v i}, by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (huv_ne i)⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact applyWord_mem_of_isClosedSet hT _ hx
      · exact applyWord_mem_of_isClosedSet hT _ hy⟩
  have hfinj : Function.Injective f := by
    have hne_lt : ∀ i j : Fin w.length, i.1 < j.1 → f i ≠ f j := by
      intro i j hlt hij
      have hset : ({u i, v i} : Finset (Fin n)) = {u j, v j} := congrArg Subtype.val hij
      have hdrop : ∀ s : Fin n,
          applyWord A (w.drop j.1) (applyWord A (w.take j.1) s) = applyWord A w s := by
        intro s
        rw [← applyWord_append, List.take_append_drop]
      have hpair_eq : (u i = u j ∧ v i = v j) ∨ (u i = v j ∧ v i = u j) := by
        have hui : u i ∈ ({u j, v j} : Finset (Fin n)) := by
          rw [← hset]; simp
        have hvi : v i ∈ ({u j, v j} : Finset (Fin n)) := by
          rw [← hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hui hvi
        rcases hui with h1 | h1 <;> rcases hvi with h2 | h2
        · exact absurd (h1.trans h2.symm) (huv_ne i)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) (huv_ne i)
      let w' := w.take i.1 ++ w.drop j.1
      have hw'_merge : applyWord A w' x = applyWord A w' y := by
        simp only [w', applyWord_append]
        rcases hpair_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change applyWord A (w.drop j.1) (u i) = applyWord A (w.drop j.1) (v i)
          rw [h1, h2]
          exact (hdrop x).trans (hwmerge.trans (hdrop y).symm)
        · change applyWord A (w.drop j.1) (u i) = applyWord A (w.drop j.1) (v i)
          rw [h1, h2]
          exact (hdrop y).trans (hwmerge.symm.trans (hdrop x).symm)
      have hw'_len : w'.length < w.length := by
        simp only [w', List.length_append, List.length_take, List.length_drop]
        have hi : i.1 ≤ w.length := le_of_lt i.2
        have hj : j.1 < w.length := j.2
        rw [Nat.min_eq_left hi]
        omega
      exact absurd (hmin w' hw'_merge) (not_le_of_gt hw'_len)
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hne_lt i j hlt hij
    · exact hne_lt j i hlt hij.symm
  have hcard : w.length ≤ (T.powersetCard 2).card := by
    have h := Fintype.card_le_of_injective f hfinj
    simpa only [Fintype.card_fin, Fintype.card_coe] using h
  rwa [Finset.card_powersetCard] at hcard

private lemma imageSet_nil {n : ℕ} (A : BinaryDFA n) (S : Finset (Fin n)) :
    imageSet A [] S = S := by
  ext x
  simp [imageSet]

/-- Generalization of `collapse_of_all_pairs_merge` to any closed set `T` containing `S`. -/
private lemma collapse_of_all_pairs_merge_closed {n : ℕ} (A : BinaryDFA n) (D : ℕ)
    (T : Finset (Fin n)) (hT : IsClosedSet A T)
    (hpair : ∀ x ∈ T, ∀ y ∈ T, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x = applyWord A w y) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → S ⊆ T → S.Nonempty →
      ∃ w : List Bool, w.length ≤ (k - 1) * D ∧ (imageSet A w S).card = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard hST hSne
    by_cases hk : k ≤ 1
    · have hS1 : S.card = 1 := le_antisymm (hcard ▸ hk) (Finset.one_le_card.mpr hSne)
      refine ⟨[], by simp, ?_⟩
      simpa [imageSet_nil] using hS1
    · have h1lt : 1 < S.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
      obtain ⟨w₁, hw₁len, hw₁eq⟩ := hpair x (hST hx) y (hST hy)
      let S' := imageSet A w₁ S
      have hS'ne : S'.Nonempty := hSne.image _
      have hS'T : S' ⊆ T := imageSet_subset_of_isClosedSet hT w₁ hST
      have hS'eq : S' = (S.erase y).image (applyWord A w₁) := by
        ext z
        simp only [S', imageSet, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨q, hq, rfl⟩
          by_cases hqy : q = y
          · exact ⟨x, ⟨hxy, hx⟩, hqy ▸ hw₁eq⟩
          · exact ⟨q, ⟨hqy, hq⟩, rfl⟩
        · rintro ⟨q, ⟨_, hq⟩, rfl⟩
          exact ⟨q, hq, rfl⟩
      have hS'card_le : S'.card ≤ k - 1 := by
        calc S'.card = ((S.erase y).image (applyWord A w₁)).card := by rw [hS'eq]
          _ ≤ (S.erase y).card := Finset.card_image_le
          _ = S.card - 1 := Finset.card_erase_of_mem hy
          _ = k - 1 := by rw [hcard]
      have hS'lt : S'.card < k := by omega
      obtain ⟨w₂, hw₂len, hw₂card⟩ := ih S'.card hS'lt S' rfl hS'T hS'ne
      refine ⟨w₁ ++ w₂, ?_, ?_⟩
      · have hS'pos : 1 ≤ S'.card := Finset.one_le_card.mpr hS'ne
        calc (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
          _ ≤ D + (S'.card - 1) * D := Nat.add_le_add hw₁len hw₂len
          _ = (1 + (S'.card - 1)) * D := by rw [Nat.add_mul, one_mul]
          _ = S'.card * D := by rw [Nat.add_sub_of_le hS'pos]
          _ ≤ (k - 1) * D := Nat.mul_le_mul_right D hS'card_le
      · rw [imageSet_append]
        exact hw₂card

/-- Every synchronizing `n`-state binary DFA (`n ≥ 2`) has reset threshold `< n³`
(specifically `≤ (n - 1) * n.choose 2`). -/
theorem resetThreshold_lt_cube {n : ℕ} (hn : 2 ≤ n) {A : BinaryDFA n}
    (hA : IsSynchronizing A) :
    resetThreshold A < n ^ 3 := by
  have huniv_closed : IsClosedSet A Finset.univ := fun _ _ _ => Finset.mem_univ _
  have hpair : ∀ x ∈ (Finset.univ : Finset (Fin n)), ∀ y ∈ (Finset.univ : Finset (Fin n)),
      ∃ w : List Bool, w.length ≤ (Finset.univ : Finset (Fin n)).card.choose 2 ∧
        applyWord A w x = applyWord A w y := by
    intro x hx y hy
    obtain ⟨w₀, target, htarget⟩ := hA
    exact exists_merge_word_le_choose_two huniv_closed hx hy
      ⟨w₀, (htarget x).trans (htarget y).symm⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨w, hwlen, hwcard⟩ :=
    collapse_of_all_pairs_merge_closed A ((Finset.univ : Finset (Fin n)).card.choose 2)
      Finset.univ huniv_closed hpair (Finset.univ : Finset (Fin n)).card Finset.univ rfl
      (Finset.Subset.refl _) hne
  have hreset : IsResetWord A w := (isResetWord_iff_card_image_eq_one (by omega) A w).mpr hwcard
  have hrt : resetThreshold A ≤ w.length := (resetThreshold_le_of_isResetWord hreset).2
  have hchoose : n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact Nat.div_le_self _ 2 |>.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [hcard_univ] at hwlen
  have hlt : (n - 1) * (n * n) < n ^ 3 := by
    have hpow : n ^ 3 = n * (n * n) := by ring
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  calc resetThreshold A ≤ w.length := hrt
    _ ≤ (n - 1) * n.choose 2 := hwlen
    _ ≤ (n - 1) * (n * n) := Nat.mul_le_mul_left _ hchoose
    _ < n ^ 3 := hlt

/-- If every pair of states merges within length `D`, then any nonempty subset `S`
can be collapsed to a singleton by a word of length `≤ (S.card - 1) * D`. -/
theorem collapse_of_all_pairs_merge {n : ℕ} (A : BinaryDFA n) (D : ℕ)
    (hpair : ∀ x y : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x = applyWord A w y)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ w : List Bool, w.length ≤ (S.card - 1) * D ∧ (imageSet A w S).card = 1 :=
  collapse_of_all_pairs_merge_closed A D Finset.univ (fun _ _ _ => Finset.mem_univ _)
    (fun x _ y _ => hpair x y) S.card S rfl (Finset.subset_univ S) hS

/-- Route every element of `S` into a closed set `T` in at most `(S \ T).card * D` steps. -/
private lemma route_into_closed_set {n : ℕ} (A : BinaryDFA n) (D : ℕ)
    (T : Finset (Fin n)) (hTclosed : IsClosedSet A T)
    (hreach : ∀ x : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x ∈ T) :
    ∀ (k : ℕ) (S : Finset (Fin n)), (S \ T).card = k →
      ∃ w : List Bool, w.length ≤ k * D ∧ imageSet A w S ⊆ T := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard
    by_cases hk : k = 0
    · refine ⟨[], by simp, ?_⟩
      have hemp : S \ T = ∅ := Finset.card_eq_zero.mp (hcard.trans hk)
      have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
      simpa [imageSet_nil] using hsub
    · have hne : (S \ T).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      obtain ⟨w₁, hw₁len, hw₁T⟩ := hreach x
      let S' := imageSet A w₁ S
      have hS'diff_sub : S' \ T ⊆ ((S \ T).erase x).image (applyWord A w₁) := by
        intro z hz
        rw [Finset.mem_sdiff] at hz
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hz.1
        have hyT' := hz.2
        have hyT : y ∉ T := fun h => hyT' (applyWord_mem_of_isClosedSet hTclosed w₁ h)
        have hyx : y ≠ x := fun h => hyT' (h ▸ hw₁T)
        exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_sdiff.mpr ⟨hyS, hyT⟩⟩, rfl⟩
      have hS'card : (S' \ T).card ≤ k - 1 := by
        calc (S' \ T).card ≤ (((S \ T).erase x).image (applyWord A w₁)).card :=
              Finset.card_le_card hS'diff_sub
          _ ≤ ((S \ T).erase x).card := Finset.card_image_le
          _ = (S \ T).card - 1 := Finset.card_erase_of_mem hx
          _ = k - 1 := by rw [hcard]
      have hS'lt : (S' \ T).card < k := by omega
      obtain ⟨w₂, hw₂len, hw₂sub⟩ := ih (S' \ T).card hS'lt S' rfl
      refine ⟨w₁ ++ w₂, ?_, ?_⟩
      · calc (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
          _ ≤ D + (S' \ T).card * D := Nat.add_le_add hw₁len hw₂len
          _ ≤ D + (k - 1) * D := Nat.add_le_add_left (Nat.mul_le_mul_right D hS'card) D
          _ = (1 + (k - 1)) * D := by rw [Nat.add_mul, one_mul]
          _ = k * D := by rw [Nat.add_sub_of_le (by omega)]
      · rw [imageSet_append]
        exact hw₂sub

/-- If `A` is synchronizing and admits a nonempty closed set `T` of size `≤ 3`, and every
state reaches `T` in at most `D` steps, then any nonempty `S` resets in `≤ S.card * D + 6` steps. -/
theorem collapse_of_reach_small_closed {n : ℕ} (A : BinaryDFA n) (D : ℕ)
    (hA : IsSynchronizing A) (T : Finset (Fin n)) (hTne : T.Nonempty)
    (hTcard : T.card ≤ 3) (hTclosed : IsClosedSet A T)
    (hreach : ∀ x : Fin n, ∃ w : List Bool, w.length ≤ D ∧ applyWord A w x ∈ T)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ w : List Bool, w.length ≤ S.card * D + 6 ∧ (imageSet A w S).card = 1 := by
  have _ := hTne
  obtain ⟨w₁, hw₁len, hw₁sub⟩ := route_into_closed_set A D T hTclosed hreach (S \ T).card S rfl
  let S₁ := imageSet A w₁ S
  have hS₁ne : S₁.Nonempty := hS.image _
  have hpairT : ∀ x ∈ T, ∀ y ∈ T,
      ∃ w : List Bool, w.length ≤ T.card.choose 2 ∧ applyWord A w x = applyWord A w y := by
    intro x hx y hy
    obtain ⟨w₀, target, htarget⟩ := hA
    exact exists_merge_word_le_choose_two hTclosed hx hy
      ⟨w₀, (htarget x).trans (htarget y).symm⟩
  obtain ⟨w₂, hw₂len, hw₂card⟩ :=
    collapse_of_all_pairs_merge_closed A (T.card.choose 2) T hTclosed hpairT S₁.card S₁ rfl
      hw₁sub hS₁ne
  have hS₁card : S₁.card ≤ 3 := (Finset.card_le_card hw₁sub).trans hTcard
  have hTchoose : T.card.choose 2 ≤ 3 := by
    have : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have hw₂le6 : w₂.length ≤ 6 := by
    calc w₂.length ≤ (S₁.card - 1) * T.card.choose 2 := hw₂len
      _ ≤ (3 - 1) * 3 := Nat.mul_le_mul (Nat.sub_le_sub_right hS₁card 1) hTchoose
      _ = 6 := rfl
  have hdiff_le : (S \ T).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
  refine ⟨w₁ ++ w₂, ?_, ?_⟩
  · calc (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
      _ ≤ (S \ T).card * D + 6 := Nat.add_le_add hw₁len hw₂le6
      _ ≤ S.card * D + 6 := Nat.add_le_add_right (Nat.mul_le_mul_right D hdiff_le) 6
  · rw [imageSet_append]
    exact hw₂card

/-! ## Uniform DFA Law, Slot Factorization & Bridges to `Defs.lean` -/

/-- Uniform probability distribution on `BinaryDFA n` (for `n ≥ 1`). -/
noncomputable def dfaProb (n : ℕ) [NeZero n] : FinProb (BinaryDFA n) :=
  FinProb.uniform

/-- Equivalence between `BinaryDFA n` and the `2n`-coordinate product `(Bool × Fin n) → Fin n`. -/
def dfaEquivPi (n : ℕ) : BinaryDFA n ≃ ((Bool × Fin n) → Fin n) where
  toFun A p := A p.1 p.2
  invFun f c q := f (c, q)
  left_inv _ := rfl
  right_inv _ := rfl

lemma dfaProb_eq_mapEquiv_pi (n : ℕ) [NeZero n] :
    dfaProb n =
      (FinProb.pi (fun _ : Bool × Fin n => FinProb.uniform (Ω := Fin n))).mapEquiv
        (dfaEquivPi n).symm := by
  have hweight : (dfaProb n).weight =
      ((FinProb.pi (fun _ : Bool × Fin n => FinProb.uniform (Ω := Fin n))).mapEquiv
        (dfaEquivPi n).symm).weight := by
    funext A
    simp only [dfaProb, FinProb.uniform, FinProb.mapEquiv, FinProb.pi]
    rw [Finset.prod_const, Finset.card_univ, inv_pow]
    congr 1
    have hcard : Fintype.card (BinaryDFA n) =
        Fintype.card (Fin n) ^ Fintype.card (Bool × Fin n) := by
      rw [Fintype.card_congr (dfaEquivPi n), Fintype.card_fun]
    rw [hcard, Nat.cast_pow]
  cases hL : dfaProb n
  cases hR : (FinProb.pi (fun _ : Bool × Fin n => FinProb.uniform (Ω := Fin n))).mapEquiv
      (dfaEquivPi n).symm
  rw [hL, hR] at hweight
  simp only at hweight
  subst hweight
  rfl

/-- Joint distribution of `(A, χ)` where `A` is uniform and `χ : Fin n → Bool` is i.i.d. `Bern(θ)`
(`true` = Blue, `false` = Red). -/
noncomputable def dfaColorProb (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    FinProb (BinaryDFA n × (Fin n → Bool)) :=
  (dfaProb n).prod (FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1))

/-- Bridge: `probSyncAndResetLe n t` equals `(dfaProb n).prob (IsSynchronizing ∧ rt ≤ t)`. -/
lemma probSyncAndResetLe_eq_dfaProb (n : ℕ) [NeZero n] (t : ℝ) :
    probSyncAndResetLe n t =
      (dfaProb n).prob (fun A => IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ t) := by
  classical
  simp only [probSyncAndResetLe, dfaProb, FinProb.prob, FinProb.uniform, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv]
  congr 3
  ext A
  simp

/-- Monotonicity of `condProbResetLe` in `t`. -/
lemma condProbResetLe_mono (n : ℕ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    condProbResetLe n t₁ ≤ condProbResetLe n t₂ := by
  classical
  unfold condProbResetLe
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr
    (Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ ht => ht.trans h)))

/-- Unconditional lower bound implies conditional lower bound:
`probSyncAndResetLe n t ≤ condProbResetLe n t` whenever `syncAutomata n` is nonempty. -/
lemma probSyncAndResetLe_le_condProbResetLe (n : ℕ) [NeZero n] (t : ℝ)
    (hne : (syncAutomata n).Nonempty) :
    probSyncAndResetLe n t ≤ condProbResetLe n t := by
  classical
  unfold probSyncAndResetLe condProbResetLe
  have hfilt : Finset.univ.filter (fun A : BinaryDFA n =>
        IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ t) =
      (syncAutomata n).filter (fun A : BinaryDFA n => (resetThreshold A : ℝ) ≤ t) := by
    ext A
    simp [syncAutomata]
  rw [hfilt]
  have hpos : (0 : ℝ) < ((syncAutomata n).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hle : ((syncAutomata n).card : ℝ) ≤ (Fintype.card (BinaryDFA n) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hle

/-- Every `n ≥ 1` admits a synchronizing binary DFA (e.g. constant `δ_a`), so `syncAutomata n`
is nonempty. -/
lemma syncAutomata_nonempty (n : ℕ) [NeZero n] : (syncAutomata n).Nonempty := by
  classical
  let q₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let A₀ : BinaryDFA n := fun _ _ => q₀
  refine ⟨A₀, ?_⟩
  simp only [syncAutomata, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨[false], q₀, fun _ => rfl⟩

/-- Tail-to-expectation bridge for Theorem B: if `P(A ∈ S) ≥ 1/2` and
`P(A ∈ S ∧ rt(A) > M) ≤ δ`, then `condExpResetThreshold n ≤ M + 2 * n³ * δ`. -/
lemma condExpResetThreshold_le_of_tail (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    {M δ : ℝ} (hM : 0 ≤ M)
    (hS : (1 / 2 : ℝ) ≤ (dfaProb n).prob IsSynchronizing)
    (htail : (dfaProb n).prob (fun A => IsSynchronizing A ∧ M < (resetThreshold A : ℝ)) ≤ δ) :
    condExpResetThreshold n ≤ M + 2 * (n : ℝ) ^ 3 * δ := by
  classical
  let S := syncAutomata n
  let N : ℝ := (Fintype.card (BinaryDFA n) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hprobS : (dfaProb n).prob IsSynchronizing = (S.card : ℝ) / N := by
    simp only [dfaProb, FinProb.prob, FinProb.uniform, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, S, syncAutomata, N]
  have hScard_ge : N / 2 ≤ (S.card : ℝ) := by
    rw [hprobS] at hS
    have := (le_div_iff₀ hNpos).mp hS
    linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by linarith
  have hprobTail :
      (dfaProb n).prob (fun A => IsSynchronizing A ∧ M < (resetThreshold A : ℝ)) =
        ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ) / N := by
    simp only [dfaProb, FinProb.prob, FinProb.uniform, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, N]
    congr 3
    ext A
    simp [S, syncAutomata]
  have htailCard : ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ) ≤ δ * N := by
    rw [hprobTail] at htail
    exact (div_le_iff₀ hNpos).mp htail
  have hsum_le : ∑ A ∈ S, (resetThreshold A : ℝ) ≤
      (S.card : ℝ) * M +
        ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ) * (n : ℝ) ^ 3 := by
    calc ∑ A ∈ S, (resetThreshold A : ℝ)
        ≤ ∑ A ∈ S, (M + if M < (resetThreshold A : ℝ) then (n : ℝ) ^ 3 else 0) := by
          apply Finset.sum_le_sum
          intro A hAmem
          have hAsync : IsSynchronizing A := by
            simpa [S, syncAutomata] using hAmem
          by_cases hgt : M < (resetThreshold A : ℝ)
          · simp only [hgt, ↓reduceIte]
            have hlt : (resetThreshold A : ℝ) < (n : ℝ) ^ 3 := by
              exact_mod_cast resetThreshold_lt_cube hn hAsync
            linarith
          · simp only [hgt, ↓reduceIte, add_zero]
            linarith
      _ = (∑ _ ∈ S, M) + ∑ A ∈ S, (if M < (resetThreshold A : ℝ) then (n : ℝ) ^ 3 else 0) := by
          rw [Finset.sum_add_distrib]
      _ = (S.card : ℝ) * M +
            ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ) * (n : ℝ) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
  have hratio : ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ) / (S.card : ℝ) ≤
      2 * δ := by
    rw [div_le_iff₀ hSpos]
    have hδ0 : 0 ≤ δ := by
      have hnn : 0 ≤ (dfaProb n).prob (fun A => IsSynchronizing A ∧ M < (resetThreshold A : ℝ)) :=
        FinProb.prob_nonneg _ _
      linarith
    calc ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ)
        ≤ δ * N := htailCard
      _ = (2 * δ) * (N / 2) := by ring
      _ ≤ (2 * δ) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hScard_ge (by linarith)
  have hcond : condExpResetThreshold n ≤
      M + ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ) / (S.card : ℝ) *
        (n : ℝ) ^ 3 := by
    unfold condExpResetThreshold
    rw [div_le_iff₀ hSpos]
    have hmul : (M + ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ) / (S.card : ℝ) *
        (n : ℝ) ^ 3) * (S.card : ℝ) =
        (S.card : ℝ) * M +
          ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ) * (n : ℝ) ^ 3 := by
      field_simp [ne_of_gt hSpos]
    rw [hmul]
    exact hsum_le
  have hn3_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  calc condExpResetThreshold n
      ≤ M + ((S.filter (fun A => M < (resetThreshold A : ℝ))).card : ℝ) / (S.card : ℝ) *
          (n : ℝ) ^ 3 := hcond
    _ ≤ M + (2 * δ) * (n : ℝ) ^ 3 := by
        linarith [mul_le_mul_of_nonneg_right hratio hn3_nonneg]
    _ = M + 2 * (n : ℝ) ^ 3 * δ := by ring

end SzykulaAvgReset
