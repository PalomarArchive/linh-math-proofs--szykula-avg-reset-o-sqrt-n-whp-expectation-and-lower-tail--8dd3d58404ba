module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# PreimageAndCycles: Preimage Exponential Tail & Unified Canonical Simple-Cycle Lemma

Formalizes Section 2:
- **Lemma 2.1:** Exact preimage moment bound `E[|δ_u^{-1}(z)|^q] ≤ q! (|u| + 1)^{2q}`,
  exponential tail, and simultaneous preimage-cap event `goodPreimageEvent` (`G_pre(D, K)`).
- **Lemma 2.2:** Unified canonical simple-cycle lemma for fixed points `Fix(δ_u)` and
  two-word collisions `S(w₁, w₂)`, deterministic chord bounds via `M*(G*)`, and
  simultaneous high-probability event `goodCycleEvent` (`G_cyc(L̃)`).
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Section 2.1: Preimage Moment & Exponential Tail (Lemma 2.1) -/

/-- Simultaneous preimage-cap event `G_pre(D, K)`: every word `1 ≤ |w| ≤ D` and state `z`
has `|δ_w^{-1}(z)| ≤ K`. -/
def goodPreimageEvent (n D K : ℕ) (A : BinaryDFA n) : Prop :=
  ∀ z : Fin n, ∀ w : List Bool, 1 ≤ w.length → w.length ≤ D →
    (preimageSet A w z).card ≤ K

private def updateSlot {n : ℕ} (A : BinaryDFA n) (c : Bool) (v w : Fin n) : BinaryDFA n :=
  fun c' v' => if c' = c ∧ v' = v then w else A c' v'

private lemma applyWord_take_succ {n : ℕ} (A : BinaryDFA n) (u : List Bool)
    (t : ℕ) (ht : t < u.length) (x : Fin n) :
    applyWord A (u.take (t + 1)) x = A (u[t]) (applyWord A (u.take t) x) := by
  have htake : u.take (t + 1) = u.take t ++ [u[t]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some]
  rw [htake, applyWord_append, applyWord_cons, applyWord_nil]

private lemma applyWord_take_updateSlot {n : ℕ} (A : BinaryDFA n) (u : List Bool)
    (c : Bool) (v w x : Fin n) (t : ℕ) (ht : t ≤ u.length)
    (havoid : ∀ (j : ℕ) (hj : j < t),
      u[j]'(lt_of_lt_of_le hj ht) ≠ c ∨ applyWord A (u.take j) x ≠ v) :
    applyWord (updateSlot A c v w) (u.take t) x = applyWord A (u.take t) x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < u.length := Nat.lt_of_succ_le ht
    have hprev : applyWord (updateSlot A c v w) (u.take t) x = applyWord A (u.take t) x :=
      ih (Nat.le_of_lt ht') (fun j hj => havoid j (Nat.lt_succ_of_lt hj))
    rw [applyWord_take_succ _ u t ht', applyWord_take_succ _ u t ht', hprev]
    unfold updateSlot
    have hne := havoid t (Nat.lt_succ_self t)
    split_ifs with h
    · exfalso; rcases hne with h1 | h2
      · exact h1 h.1
      · exact h2 h.2
    · rfl

private lemma first_hit_of_not_mem {n : ℕ} (A : BinaryDFA n) (u : List Bool)
    (V : Finset (Fin n)) (y : Fin n) (hy : y ∉ V) (hz : applyWord A u y ∈ V) :
    ∃ (t : Fin u.length),
      (∀ j ≤ t.1, applyWord A (u.take j) y ∉ V) ∧
      applyWord A (u.take (t.1 + 1)) y ∈ V := by
  classical
  have hex : ∃ k : ℕ, k ≤ u.length ∧ applyWord A (u.take k) y ∈ V :=
    ⟨u.length, le_rfl, by simpa using hz⟩
  let m := Nat.find hex
  have hm : m ≤ u.length ∧ applyWord A (u.take m) y ∈ V := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0] at hm
    simp at hm
    exact hy hm
  refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
  · intro j hj hmem
    have hlt : j < m := by dsimp at hj; omega
    exact Nat.find_min hex hlt ⟨le_trans (le_of_lt hlt) hm.1, hmem⟩
  · have : m - 1 + 1 = m := by omega
    rw [this]
    exact hm.2

/-- Trajectory profile of `q` starting states along word `u`. -/
private def trajProfile {n q : ℕ} (u : List Bool) (x : Fin q → Fin n) (A : BinaryDFA n) :
    Fin q → Fin (u.length + 1) → Fin n :=
  fun i t => applyWord A (u.take t.1) (x i)

/-- Visited vertex set `V(τ) = {z} ∪ {τ i t}` of a trajectory profile `τ`. -/
private def trajVertices {n q : ℕ} {u : List Bool} (z : Fin n)
    (τ : Fin q → Fin (u.length + 1) → Fin n) : Finset (Fin n) :=
  insert z (Finset.univ.biUnion (fun i : Fin q => Finset.univ.image (fun t : Fin (u.length + 1) => τ i t)))

private lemma card_trajVertices_le {n q : ℕ} {u : List Bool} (z : Fin n)
    (τ : Fin q → Fin (u.length + 1) → Fin n)
    (hend : ∀ i : Fin q, τ i ⟨u.length, Nat.lt_succ_self _⟩ = z) :
    (trajVertices z τ).card ≤ 1 + q * u.length := by
  classical
  have hsub : trajVertices z τ ⊆
      insert z (Finset.univ.biUnion (fun i : Fin q =>
        Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩))) := by
    intro v hv
    simp only [trajVertices, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and] at hv ⊢
    rcases hv with rfl | ⟨i, t, rfl⟩
    · left; rfl
    · by_cases ht : t.1 < u.length
      · right; exact ⟨i, ⟨t.1, ht⟩, rfl⟩
      · have hteq : t = ⟨u.length, Nat.lt_succ_self _⟩ := by
          ext; dsimp; omega
        left; rw [hteq, hend i]
  calc (trajVertices z τ).card
      ≤ (insert z (Finset.univ.biUnion (fun i : Fin q =>
          Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩)))).card :=
        Finset.card_le_card hsub
    _ ≤ 1 + (Finset.univ.biUnion (fun i : Fin q =>
          Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩))).card := by
        have := Finset.card_insert_le z (Finset.univ.biUnion (fun i : Fin q =>
          Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩)))
        omega
    _ ≤ 1 + ∑ i : Fin q, (Finset.univ.image (fun t : Fin u.length => τ i ⟨t.1, Nat.lt_succ_of_lt t.2⟩)).card := by
        gcongr; exact Finset.card_biUnion_le
    _ ≤ 1 + ∑ _i : Fin q, u.length := by
        gcongr with i _
        exact le_trans Finset.card_image_le (by simp)
    _ = 1 + q * u.length := by simp

/-- On any trajectory fiber `F = {A | trajProfile u x A = τ}` with all endpoints at `z`,
the conditional sum of preimage counts is bounded by `(u.length + 1) * |V(τ)| * |F|`. -/
private lemma sum_preimage_on_fiber_le {n q : ℕ} [NeZero n] (u : List Bool) (z : Fin n)
    (x : Fin q → Fin n) (τ : Fin q → Fin (u.length + 1) → Fin n) :
    let F := Finset.univ.filter (fun A : BinaryDFA n => trajProfile u x A = τ)
    let V := trajVertices z τ
    ∑ A ∈ F, (preimageSet A u z).card ≤ (u.length + 1) * V.card * F.card := by
  classical
  intro F V
  have hswap : ∑ A ∈ F, (preimageSet A u z).card =
      ∑ y : Fin n, (F.filter (fun A => applyWord A u y = z)).card := by
    simp only [preimageSet, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hsplit : ∑ y : Fin n, (F.filter (fun A => applyWord A u y = z)).card =
      (∑ y ∈ V, (F.filter (fun A => applyWord A u y = z)).card) +
      (∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff)]
    congr 1
    ext y; simp
  rw [hsplit]
  have hInV : ∑ y ∈ V, (F.filter (fun A => applyWord A u y = z)).card ≤ V.card * F.card := by
    calc ∑ y ∈ V, (F.filter (fun A => applyWord A u y = z)).card
        ≤ ∑ _y ∈ V, F.card := Finset.sum_le_sum (fun y _ => Finset.card_filter_le _ _)
      _ = V.card * F.card := by simp
  have hOutV_each : ∀ y ∈ Finset.univ \ V,
      (F.filter (fun A => applyWord A u y = z)).card * n ≤ u.length * V.card * F.card := by
    intro y hy
    have hyV : y ∉ V := (Finset.mem_sdiff.mp hy).2
    let Et : Fin u.length → Finset (BinaryDFA n) := fun t =>
      F.filter (fun A =>
        (∀ j ≤ t.1, applyWord A (u.take j) y ∉ V) ∧
        applyWord A (u.take (t.1 + 1)) y ∈ V)
    have hcov : F.filter (fun A => applyWord A u y = z) ⊆ Finset.univ.biUnion Et := by
      intro A hA
      simp only [Finset.mem_filter] at hA
      have hzV : applyWord A u y ∈ V := by
        rw [hA.2]; exact Finset.mem_insert_self z _
      obtain ⟨t, ht1, ht2⟩ := first_hit_of_not_mem A u V y hyV hzV
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨hA.1, ht1, ht2⟩⟩
    have hstep : ∀ t : Fin u.length, (Et t).card * n ≤ V.card * F.card := by
      intro t
      let φ : BinaryDFA n × Fin n → BinaryDFA n × Fin n := fun p =>
        let v := applyWord p.1 (u.take t.1) y
        (updateSlot p.1 (u[t.1]) v p.2, p.1 (u[t.1]) v)
      have hmaps : ∀ p ∈ Et t ×ˢ (Finset.univ : Finset (Fin n)), φ p ∈ F ×ˢ V := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hA, _⟩
        simp only [Et, Finset.mem_filter] at hA
        rcases hA with ⟨hAF, hnotV, hhitV⟩
        have hAF' : trajProfile u x p.1 = τ := (Finset.mem_filter.mp hAF).2
        let v := applyWord p.1 (u.take t.1) y
        have hvV : v ∉ V := hnotV t.1 le_rfl
        have hupdF : updateSlot p.1 (u[t.1]) v p.2 ∈ F := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          funext i s
          change applyWord (updateSlot p.1 (u[t.1]) v p.2) (u.take s.1) (x i) = τ i s
          have htr := applyWord_take_updateSlot p.1 u (u[t.1]) v p.2 (x i) s.1 (Nat.le_of_lt_succ s.2)
            (fun j hj => by
              right
              intro heq
              apply hvV
              rw [← heq]
              have hτ : applyWord p.1 (u.take j) (x i) = τ i ⟨j, by omega⟩ := by
                have := congr_fun (congr_fun hAF' i) ⟨j, by omega⟩
                exact this
              rw [hτ]
              exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩⟩))
          rw [htr]
          exact congr_fun (congr_fun hAF' i) s
        have hhitV' : p.1 (u[t.1]) v ∈ V := by
          rwa [← applyWord_take_succ p.1 u t.1 t.2 y]
        exact Finset.mem_product.mpr ⟨hupdF, hhitV'⟩
      have hinj : Set.InjOn φ (Et t ×ˢ (Finset.univ : Finset (Fin n)) : Finset (BinaryDFA n × Fin n)) := by
        intro p₁ hp₁ p₂ hp₂ hφ
        rcases Finset.mem_product.mp hp₁ with ⟨hA₁, _⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hA₂, _⟩
        simp only [Et, Finset.mem_filter] at hA₁ hA₂
        have hB : updateSlot p₁.1 (u[t.1]) (applyWord p₁.1 (u.take t.1) y) p₁.2 =
                  updateSlot p₂.1 (u[t.1]) (applyWord p₂.1 (u.take t.1) y) p₂.2 :=
          congr_arg Prod.fst hφ
        have hval : p₁.1 (u[t.1]) (applyWord p₁.1 (u.take t.1) y) =
                    p₂.1 (u[t.1]) (applyWord p₂.1 (u.take t.1) y) :=
          congr_arg Prod.snd hφ
        have havoid₁ : ∀ (j : ℕ) (hj : j < t.1),
            u[j]'(lt_trans hj t.2) ≠ u[t.1] ∨
            applyWord p₁.1 (u.take j) y ≠ applyWord p₁.1 (u.take t.1) y := by
          intro j hj
          by_contra hcon
          push Not at hcon
          have hhit : applyWord p₁.1 (u.take (j + 1)) y ∈ V := by
            rw [applyWord_take_succ p₁.1 u j (lt_trans hj t.2) y, hcon.1, hcon.2,
                ← applyWord_take_succ p₁.1 u t.1 t.2 y]
            exact hA₁.2.2
          exact hA₁.2.1 (j + 1) (Nat.succ_le_of_lt hj) hhit
        have havoid₂ : ∀ (j : ℕ) (hj : j < t.1),
            u[j]'(lt_trans hj t.2) ≠ u[t.1] ∨
            applyWord p₂.1 (u.take j) y ≠ applyWord p₂.1 (u.take t.1) y := by
          intro j hj
          by_contra hcon
          push Not at hcon
          have hhit : applyWord p₂.1 (u.take (j + 1)) y ∈ V := by
            rw [applyWord_take_succ p₂.1 u j (lt_trans hj t.2) y, hcon.1, hcon.2,
                ← applyWord_take_succ p₂.1 u t.1 t.2 y]
            exact hA₂.2.2
          exact hA₂.2.1 (j + 1) (Nat.succ_le_of_lt hj) hhit
        have hv1 : applyWord (updateSlot p₁.1 (u[t.1]) (applyWord p₁.1 (u.take t.1) y) p₁.2) (u.take t.1) y =
                   applyWord p₁.1 (u.take t.1) y :=
          applyWord_take_updateSlot p₁.1 u (u[t.1]) (applyWord p₁.1 (u.take t.1) y) p₁.2 y t.1
            (le_of_lt t.2) havoid₁
        have hv2 : applyWord (updateSlot p₂.1 (u[t.1]) (applyWord p₂.1 (u.take t.1) y) p₂.2) (u.take t.1) y =
                   applyWord p₂.1 (u.take t.1) y :=
          applyWord_take_updateSlot p₂.1 u (u[t.1]) (applyWord p₂.1 (u.take t.1) y) p₂.2 y t.1
            (le_of_lt t.2) havoid₂
        have hv_eq : applyWord p₁.1 (u.take t.1) y = applyWord p₂.1 (u.take t.1) y := by
          rw [← hv1, hB, hv2]
        have hp2 : p₁.2 = p₂.2 := by
          have := congr_fun (congr_fun hB (u[t.1])) (applyWord p₁.1 (u.take t.1) y)
          simpa [updateSlot, hv_eq] using this
        have hp1 : p₁.1 = p₂.1 := by
          funext c' v'
          by_cases hcv : c' = u[t.1] ∧ v' = applyWord p₁.1 (u.take t.1) y
          · rw [hcv.1, hcv.2, hval, hv_eq]
          · have := congr_fun (congr_fun hB c') v'
            simp only [updateSlot, hv_eq] at this
            rw [hv_eq] at hcv
            simpa [hcv] using this
        exact Prod.ext hp1 hp2
      have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
      linarith
    calc (F.filter (fun A => applyWord A u y = z)).card * n
        ≤ (Finset.univ.biUnion Et).card * n :=
          Nat.mul_le_mul_right n (Finset.card_le_card hcov)
      _ ≤ (∑ t : Fin u.length, (Et t).card) * n :=
          Nat.mul_le_mul_right n Finset.card_biUnion_le
      _ = ∑ t : Fin u.length, (Et t).card * n := Finset.sum_mul _ _ _
      _ ≤ ∑ _t : Fin u.length, V.card * F.card := Finset.sum_le_sum (fun t _ => hstep t)
      _ = u.length * V.card * F.card := by simp [mul_assoc]
  have hOutV : ∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card ≤
      u.length * V.card * F.card := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hmul : (∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card) * n ≤
        (u.length * V.card * F.card) * n := by
      calc (∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card) * n
          = ∑ y ∈ Finset.univ \ V, (F.filter (fun A => applyWord A u y = z)).card * n :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _y ∈ Finset.univ \ V, u.length * V.card * F.card :=
            Finset.sum_le_sum hOutV_each
        _ = (Finset.univ \ V).card * (u.length * V.card * F.card) := by simp
        _ ≤ n * (u.length * V.card * F.card) := by
            gcongr
            calc (Finset.univ \ V).card ≤ (Finset.univ : Finset (Fin n)).card :=
                  Finset.card_le_card Finset.sdiff_subset
              _ = n := by simp
        _ = (u.length * V.card * F.card) * n := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul hn_pos
  have : V.card * F.card + u.length * V.card * F.card = (u.length + 1) * V.card * F.card := by
    ring
  omega

/-- Exact counting form of Lemma 2.1 (Moments). -/
private lemma sum_preimage_pow_le (n : ℕ) [NeZero n] (u : List Bool) (z : Fin n) (q : ℕ) :
    ∑ A : BinaryDFA n, (preimageSet A u z).card ^ q ≤
      q.factorial * (u.length + 1) ^ (2 * q) * Fintype.card (BinaryDFA n) := by
  classical
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hpow : ∀ A : BinaryDFA n, (preimageSet A u z).card ^ (q + 1) =
        ∑ x : Fin q → Fin n,
          if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0 := by
      intro A
      rw [pow_succ']
      have hcard : (preimageSet A u z).card ^ q =
          (Finset.univ.filter (fun x : Fin q → Fin n => ∀ i : Fin q, applyWord A u (x i) = z)).card := by
        have hpi : Finset.univ.filter (fun x : Fin q → Fin n => ∀ i : Fin q, applyWord A u (x i) = z) =
            Fintype.piFinset (fun _ : Fin q => preimageSet A u z) := by
          ext x
          simp [Fintype.mem_piFinset, preimageSet]
        rw [hpi, Fintype.card_piFinset]
        simp
      rw [hcard, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs <;> ring
    have hstep_x : ∀ x : Fin q → Fin n,
        ∑ A : BinaryDFA n, (if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0) ≤
        (q + 1) * (u.length + 1) ^ 2 *
          (Finset.univ.filter (fun A : BinaryDFA n => ∀ i : Fin q, applyWord A u (x i) = z)).card := by
      intro x
      let Sx := Finset.univ.filter (fun A : BinaryDFA n => ∀ i : Fin q, applyWord A u (x i) = z)
      have hlhs : ∑ A : BinaryDFA n, (if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0) =
          ∑ A ∈ Sx, (preimageSet A u z).card := by
        rw [← Finset.sum_filter]
      rw [hlhs]
      let Tgood := Finset.univ.filter (fun τ : Fin q → Fin (u.length + 1) → Fin n =>
        ∀ i : Fin q, τ i ⟨u.length, Nat.lt_succ_self _⟩ = z)
      have hpart : ∑ A ∈ Sx, (preimageSet A u z).card =
          ∑ τ ∈ Tgood, ∑ A ∈ Finset.univ.filter (fun A => trajProfile u x A = τ),
            (preimageSet A u z).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Sx) (t := Tgood) (g := trajProfile u x)
          (f := fun A => (preimageSet A u z).card) (by
            intro A hA
            simp only [Sx, Tgood, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
            intro i
            simpa [trajProfile] using hA i)]
        refine Finset.sum_congr rfl (fun τ hτ => ?_)
        congr 1
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sx, Tgood] at hτ ⊢
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h
          refine ⟨fun i => ?_, h⟩
          have := congr_fun (congr_fun h i) ⟨u.length, Nat.lt_succ_self _⟩
          simpa [trajProfile] using this.trans (hτ i)
      have hpart_card : Sx.card =
          ∑ τ ∈ Tgood, (Finset.univ.filter (fun A : BinaryDFA n => trajProfile u x A = τ)).card := by
        have := Finset.sum_fiberwise_of_maps_to (s := Sx) (t := Tgood) (g := trajProfile u x)
          (f := fun _ => (1 : ℕ)) (by
            intro A hA
            simp only [Sx, Tgood, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
            intro i; simpa [trajProfile] using hA i)
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
        rw [← this]
        refine Finset.sum_congr rfl (fun τ hτ => ?_)
        congr 1
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sx, Tgood] at hτ ⊢
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h
          refine ⟨fun i => ?_, h⟩
          have := congr_fun (congr_fun h i) ⟨u.length, Nat.lt_succ_self _⟩
          simpa [trajProfile] using this.trans (hτ i)
      rw [hpart, hpart_card, Finset.mul_sum]
      refine Finset.sum_le_sum (fun τ hτ => ?_)
      have hend : ∀ i : Fin q, τ i ⟨u.length, Nat.lt_succ_self _⟩ = z :=
        (Finset.mem_filter.mp hτ).2
      have hV : (trajVertices z τ).card ≤ (q + 1) * (u.length + 1) := by
        have h1 := card_trajVertices_le z τ hend
        nlinarith
      calc ∑ A ∈ Finset.univ.filter (fun A => trajProfile u x A = τ), (preimageSet A u z).card
          ≤ (u.length + 1) * (trajVertices z τ).card *
              (Finset.univ.filter (fun A => trajProfile u x A = τ)).card :=
            sum_preimage_on_fiber_le u z x τ
        _ ≤ (u.length + 1) * ((q + 1) * (u.length + 1)) *
              (Finset.univ.filter (fun A => trajProfile u x A = τ)).card := by gcongr
        _ = (q + 1) * (u.length + 1) ^ 2 *
              (Finset.univ.filter (fun A => trajProfile u x A = τ)).card := by ring
    have hsum_q : ∑ x : Fin q → Fin n,
        (Finset.univ.filter (fun A : BinaryDFA n => ∀ i : Fin q, applyWord A u (x i) = z)).card =
        ∑ A : BinaryDFA n, (preimageSet A u z).card ^ q := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [← Finset.card_filter]
      have hpi : Finset.univ.filter (fun x : Fin q → Fin n => ∀ i : Fin q, applyWord A u (x i) = z) =
          Fintype.piFinset (fun _ : Fin q => preimageSet A u z) := by
        ext x; simp [Fintype.mem_piFinset, preimageSet]
      rw [hpi, Fintype.card_piFinset]
      simp
    calc ∑ A : BinaryDFA n, (preimageSet A u z).card ^ (q + 1)
        = ∑ A : BinaryDFA n, ∑ x : Fin q → Fin n,
            if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0 :=
          Finset.sum_congr rfl (fun A _ => hpow A)
      _ = ∑ x : Fin q → Fin n, ∑ A : BinaryDFA n,
            if ∀ i : Fin q, applyWord A u (x i) = z then (preimageSet A u z).card else 0 :=
          Finset.sum_comm
      _ ≤ ∑ x : Fin q → Fin n, (q + 1) * (u.length + 1) ^ 2 *
            (Finset.univ.filter (fun A : BinaryDFA n => ∀ i : Fin q, applyWord A u (x i) = z)).card :=
          Finset.sum_le_sum (fun x _ => hstep_x x)
      _ = (q + 1) * (u.length + 1) ^ 2 *
            ∑ x : Fin q → Fin n,
              (Finset.univ.filter (fun A : BinaryDFA n => ∀ i : Fin q, applyWord A u (x i) = z)).card := by
          rw [← Finset.mul_sum]
      _ = (q + 1) * (u.length + 1) ^ 2 * ∑ A : BinaryDFA n, (preimageSet A u z).card ^ q := by
          rw [hsum_q]
      _ ≤ (q + 1) * (u.length + 1) ^ 2 *
            (q.factorial * (u.length + 1) ^ (2 * q) * Fintype.card (BinaryDFA n)) := by
          gcongr
      _ = (q + 1).factorial * (u.length + 1) ^ (2 * (q + 1)) * Fintype.card (BinaryDFA n) := by
          rw [Nat.factorial_succ, show 2 * (q + 1) = 2 * q + 2 by omega, pow_add]
          ring

/-- Lemma 2.1 (Moments): `E[|δ_u^{-1}(z)|^q] ≤ q! (|u| + 1)^{2q}` for every word `u`,
state `z`, and integer `q ≥ 0`. -/
theorem preimage_moment_bound (n : ℕ) [NeZero n] (u : List Bool) (z : Fin n) (q : ℕ) :
    (dfaProb n).expect (fun A => ((preimageSet A u z).card : ℝ) ^ q) ≤
      (q.factorial : ℝ) * ((u.length + 1 : ℝ) ^ (2 * q)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (BinaryDFA n) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ A : BinaryDFA n, ((preimageSet A u z).card : ℝ) ^ q ≤
      (q.factorial : ℝ) * ((u.length + 1 : ℝ) ^ (2 * q)) * (Fintype.card (BinaryDFA n) : ℝ) := by
    have hnat := sum_preimage_pow_le n u z q
    exact_mod_cast hnat
  show ∑ A : BinaryDFA n, (Fintype.card (BinaryDFA n) : ℝ)⁻¹ * ((preimageSet A u z).card : ℝ) ^ q ≤ _
  rw [← Finset.mul_sum]
  rw [inv_mul_le_iff₀ hcard_pos]
  linarith

/-- Lemma 2.1 (Exponential Tail): `P(|δ_u^{-1}(z)| ≥ T) ≤ 2 exp(-T / (2 (|u| + 1)²))`. -/
theorem preimage_exp_tail (n : ℕ) [NeZero n] (u : List Bool) (z : Fin n) {T : ℝ} (hT : 0 < T) :
    (dfaProb n).prob (fun A => T ≤ ((preimageSet A u z).card : ℝ)) ≤
      2 * Real.exp (-T / (2 * ((u.length + 1 : ℝ) ^ 2))) := by
  set lam : ℝ := 1 / (2 * ((u.length + 1 : ℝ) ^ 2))
  have hlam_pos : 0 < lam := by positivity
  have hmgf : (dfaProb n).expect (fun A => Real.exp (lam * ((preimageSet A u z).card : ℝ))) ≤ 2 := by
    have hexp_eq : ∀ A : BinaryDFA n,
        Real.exp (lam * ((preimageSet A u z).card : ℝ)) =
          ∑' q : ℕ, (lam * ((preimageSet A u z).card : ℝ)) ^ q / (q.factorial : ℝ) := fun A => by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsumm : ∀ A : BinaryDFA n,
        Summable (fun q : ℕ => (dfaProb n).weight A *
          ((lam * ((preimageSet A u z).card : ℝ)) ^ q / (q.factorial : ℝ))) := fun A =>
      (Real.summable_pow_div_factorial _).mul_left _
    have hLHS : (dfaProb n).expect (fun A => Real.exp (lam * ((preimageSet A u z).card : ℝ))) =
        ∑' q : ℕ, (lam ^ q / (q.factorial : ℝ)) *
          (dfaProb n).expect (fun A => ((preimageSet A u z).card : ℝ) ^ q) := by
      unfold FinProb.expect
      simp_rw [hexp_eq, ← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun A _ => hsumm A)]
      congr 1
      ext q
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [mul_pow]
      ring
    rw [hLHS]
    have hbound : ∀ q : ℕ,
        (lam ^ q / (q.factorial : ℝ)) *
          (dfaProb n).expect (fun A => ((preimageSet A u z).card : ℝ) ^ q) ≤ (1 / 2 : ℝ) ^ q := by
      intro q
      have hm := preimage_moment_bound n u z q
      have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
      have hcoef : 0 ≤ lam ^ q / (q.factorial : ℝ) := by positivity
      calc (lam ^ q / (q.factorial : ℝ)) *
              (dfaProb n).expect (fun A => ((preimageSet A u z).card : ℝ) ^ q)
          ≤ (lam ^ q / (q.factorial : ℝ)) *
              ((q.factorial : ℝ) * ((u.length + 1 : ℝ) ^ (2 * q))) :=
            mul_le_mul_of_nonneg_left hm hcoef
        _ = (lam * ((u.length + 1 : ℝ) ^ 2)) ^ q := by
            rw [mul_pow, pow_mul]
            field_simp
        _ = (1 / 2 : ℝ) ^ q := by
            have hne : ((u.length + 1 : ℝ) ^ 2) ≠ 0 := by positivity
            congr 1
            dsimp [lam]
            field_simp
    have hsumm_lhs : Summable (fun q : ℕ =>
        (lam ^ q / (q.factorial : ℝ)) *
          (dfaProb n).expect (fun A => ((preimageSet A u z).card : ℝ) ^ q)) := by
      refine Summable.of_nonneg_of_le (fun q => ?_) hbound (summable_geometric_two)
      have hexp_nn : 0 ≤ (dfaProb n).expect (fun A => ((preimageSet A u z).card : ℝ) ^ q) :=
        Finset.sum_nonneg (fun A _ => mul_nonneg ((dfaProb n).nonneg A) (by positivity))
      exact mul_nonneg (by positivity) hexp_nn
    calc ∑' q : ℕ, (lam ^ q / (q.factorial : ℝ)) *
            (dfaProb n).expect (fun A => ((preimageSet A u z).card : ℝ) ^ q)
        ≤ ∑' q : ℕ, (1 / 2 : ℝ) ^ q := hsumm_lhs.tsum_le_tsum hbound summable_geometric_two
      _ = 2 := tsum_geometric_two
  have hmono : (dfaProb n).prob (fun A => T ≤ ((preimageSet A u z).card : ℝ)) ≤
      (dfaProb n).prob (fun A => Real.exp (lam * T) ≤
        Real.exp (lam * ((preimageSet A u z).card : ℝ))) :=
    FinProb.prob_mono _ (fun A hA => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hA hlam_pos.le))
  have hmarkov := FinProb.markov (dfaProb n)
    (f := fun A => Real.exp (lam * ((preimageSet A u z).card : ℝ)))
    (fun A => (Real.exp_pos _).le) (Real.exp_pos (lam * T))
  calc (dfaProb n).prob (fun A => T ≤ ((preimageSet A u z).card : ℝ))
      ≤ (dfaProb n).expect (fun A => Real.exp (lam * ((preimageSet A u z).card : ℝ))) /
          Real.exp (lam * T) := le_trans hmono hmarkov
    _ ≤ 2 / Real.exp (lam * T) := by gcongr
    _ = 2 * Real.exp (-T / (2 * ((u.length + 1 : ℝ) ^ 2))) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        dsimp [lam]
        ring

/-- Finite set of all nonempty binary words of length `1 ≤ |w| ≤ D`. -/
private def nonemptyWordsLe (D : ℕ) : Finset (List Bool) :=
  (Finset.Icc 1 D).biUnion (fun len => (Finset.univ : Finset (Fin len → Bool)).image List.ofFn)

private lemma mem_nonemptyWordsLe {D : ℕ} {w : List Bool} :
    w ∈ nonemptyWordsLe D ↔ 1 ≤ w.length ∧ w.length ≤ D := by
  simp only [nonemptyWordsLe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨len, ⟨h1, h2⟩, f, rfl⟩
    simp [h1, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨w.length, ⟨h1, h2⟩, fun i => w[i.1], ?_⟩
    exact List.ofFn_getElem

private lemma card_nonemptyWordsLe (D : ℕ) : (nonemptyWordsLe D).card ≤ 2 * 2 ^ D := by
  calc (nonemptyWordsLe D).card
      ≤ ∑ len ∈ Finset.Icc 1 D, ((Finset.univ : Finset (Fin len → Bool)).image List.ofFn).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ len ∈ Finset.Icc 1 D, 2 ^ len := by
        gcongr with len _
        exact le_trans Finset.card_image_le (by simp)
    _ ≤ ∑ len ∈ Finset.range (D + 1), 2 ^ len := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun len hlen => ?_) (fun _ _ _ => Nat.zero_le _)
        simp only [Finset.mem_Icc] at hlen
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hlen.2)
    _ ≤ 2 * 2 ^ D := by
        induction D with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, pow_succ]
          omega

/-- Lemma 2.1 (Union Bound): `P(G_pre(D, K)^c) ≤ 4 n · 2^D · exp(-K / (2 (D + 1)²))`. -/
theorem prob_not_goodPreimageEvent (n D K : ℕ) [NeZero n] (hD : 1 ≤ D) (hK : 1 ≤ K) :
    (dfaProb n).prob (fun A => ¬ goodPreimageEvent n D K A) ≤
      4 * (n : ℝ) * (2 : ℝ) ^ D * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono : (dfaProb n).prob (fun A => ¬ goodPreimageEvent n D K A) ≤
      (dfaProb n).prob (fun A =>
        ∃ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ nonemptyWordsLe D,
          (K : ℝ) ≤ ((preimageSet A p.2 p.1).card : ℝ)) := by
    refine FinProb.prob_mono _ (fun A hA => ?_)
    unfold goodPreimageEvent at hA
    push Not at hA
    rcases hA with ⟨z, w, h1, h2, hgt⟩
    refine ⟨(z, w), Finset.mem_product.mpr ⟨Finset.mem_univ z, mem_nonemptyWordsLe.mpr ⟨h1, h2⟩⟩, ?_⟩
    exact_mod_cast Nat.le_of_lt hgt
  calc (dfaProb n).prob (fun A => ¬ goodPreimageEvent n D K A)
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ nonemptyWordsLe D,
          (dfaProb n).prob (fun A => (K : ℝ) ≤ ((preimageSet A p.2 p.1).card : ℝ)) :=
        le_trans hmono (FinProb.prob_exists_finset_le _ _ _)
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)) ×ˢ nonemptyWordsLe D,
          2 * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hwD : p.2.length ≤ D := (mem_nonemptyWordsLe.mp (Finset.mem_product.mp hp).2).2
        have htail := preimage_exp_tail n p.2 p.1 hK_pos
        refine le_trans htail ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hden : (2 * ((p.2.length + 1 : ℝ) ^ 2)) ≤ 2 * ((D + 1 : ℝ) ^ 2) := by
          gcongr
        have hdiv : (K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)) ≤
            (K : ℝ) / (2 * ((p.2.length + 1 : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left hK_pos.le (by positivity) hden
        linarith [show -(K : ℝ) / (2 * ((p.2.length + 1 : ℝ) ^ 2)) =
                    -((K : ℝ) / (2 * ((p.2.length + 1 : ℝ) ^ 2))) by ring,
                  show -(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)) =
                    -((K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) by ring]
    _ = (((Finset.univ : Finset (Fin n)) ×ˢ nonemptyWordsLe D).card : ℝ) *
          (2 * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)))) := by
        simp
    _ ≤ ((n : ℝ) * (2 * (2 : ℝ) ^ D)) *
          (2 * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)))) := by
        gcongr
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
        gcongr
        exact_mod_cast card_nonemptyWordsLe D
    _ = 4 * (n : ℝ) * (2 : ℝ) ^ D * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) := by ring

/-- Helper: any `(D, K)` with `1 ≤ D` and
`K ≥ 2 (D + 1)² ((D + 2) ln 2 + (a + 1) ln n)` satisfies `P(G_pre(D, K)^c) ≤ n^{-a}`. -/
private lemma prob_not_goodPreimageEvent_le_zpow {n D K a : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hD : 1 ≤ D)
    (hK : 2 * ((D : ℝ) + 1) ^ 2 * (((D : ℝ) + 2) * Real.log 2 + ((a : ℝ) + 1) * Real.log n) ≤ (K : ℝ)) :
    (dfaProb n).prob (fun A => ¬ goodPreimageEvent n D K A) ≤ (n : ℝ) ^ (-(a : ℤ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hK1 : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    have hpos : 0 < 2 * ((D : ℝ) + 1) ^ 2 * (((D : ℝ) + 2) * Real.log 2 + ((a : ℝ) + 1) * Real.log n) := by
      positivity
    linarith
  have hden_pos : 0 < 2 * ((D + 1 : ℝ) ^ 2) := by positivity
  have hexp_arg : -(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2)) ≤
      -(((D : ℝ) + 2) * Real.log 2 + ((a : ℝ) + 1) * Real.log n) := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  calc (dfaProb n).prob (fun A => ¬ goodPreimageEvent n D K A)
      ≤ 4 * (n : ℝ) * (2 : ℝ) ^ D * Real.exp (-(K : ℝ) / (2 * ((D + 1 : ℝ) ^ 2))) :=
        prob_not_goodPreimageEvent n D K hD hK1
    _ ≤ 4 * (n : ℝ) * (2 : ℝ) ^ D *
          Real.exp (-(((D : ℝ) + 2) * Real.log 2 + ((a : ℝ) + 1) * Real.log n)) := by
        gcongr
    _ = (n : ℝ) ^ (-(a : ℤ)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
        have h2 : Real.exp (((D : ℝ) + 2) * Real.log 2) = (2 : ℝ) ^ (D + 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_natCast]
          congr 1; push_cast; ring
        have hn_exp : Real.exp (((a : ℝ) + 1) * Real.log n) = (n : ℝ) ^ (a + 1) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, ← Real.rpow_natCast]
          congr 1; push_cast; ring
        rw [h2, hn_exp, zpow_neg, zpow_natCast, pow_add, pow_succ]
        have h2ne : (2 : ℝ) ^ D ≠ 0 := by positivity
        have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hna : (n : ℝ) ^ a ≠ 0 := by positivity
        field_simp
        ring

/-- Base-ledger specialization at `(L_max, K_pre)`: `P(G_pre(L_max, K_pre)^c) ≤ n^{-10}`. -/
lemma prob_not_G_pre_Lmax (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (dfaProb n).prob (fun A => ¬ goodPreimageEvent n (L_max n) (K_pre n) A) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : 1 ≤ log2Real n := by
    unfold log2Real
    rw [one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hL1 : 1 ≤ L_max n := by
    unfold L_max
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    have hmax : (2 : ℝ) ≤ max 2 (log2Real n) := le_max_left _ _
    have hlogmax : 0 < Real.log (max 2 (log2Real n)) := Real.log_pos (by linarith)
    positivity
  refine prob_not_goodPreimageEvent_le_zpow hn hL1 ?_
  have hceil := Nat.le_ceil
    (2 * ((L_max n : ℝ) + 1) ^ 2 * (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log n))
  unfold K_pre
  push_cast
  linarith

/-- Base-ledger specialization at `(D_pair, K_pair)`: `P(G_pre(D_pair, K_pair)^c) ≤ n^{-12}`. -/
lemma prob_not_G_pre_Dpair (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (dfaProb n).prob (fun A => ¬ goodPreimageEvent n (D_pair n) (K_pair n) A) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : 1 ≤ log2Real n := by
    unfold log2Real
    rw [one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hD1 : 1 ≤ D_pair n := by
    unfold D_pair
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    linarith
  refine prob_not_goodPreimageEvent_le_zpow hn hD1 ?_
  have hceil := Nat.le_ceil
    (2 * ((D_pair n : ℝ) + 1) ^ 2 * (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log n))
  unfold K_pair
  push_cast
  linarith

/-- Base-ledger specialization at `(R₀, K₀)`: `P(G_pre(R₀, K₀)^c) ≤ n^{-12}`. -/
lemma prob_not_G_pre_R0 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (dfaProb n).prob (fun A => ¬ goodPreimageEvent n (R0Param n) (K0Param n) A) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  have hR1 : 1 ≤ R0Param n := by
    unfold R0Param s1Param
    omega
  refine prob_not_goodPreimageEvent_le_zpow hn hR1 ?_
  have hceil := Nat.le_ceil
    (2 * ((R0Param n : ℝ) + 1) ^ 2 * (((R0Param n : ℝ) + 2) * Real.log 2 + 13 * Real.log n))
  unfold K0Param
  push_cast
  linarith

/-! ## Section 2.2: Unified Canonical Simple-Cycle Lemma (Lemma 2.2) -/

/-- Two-word collision set `S(w₁, w₂) = {y ∈ Fin n : δ_{w₁}(y) = δ_{w₂}(y)}`. -/
def collSet {n : ℕ} (A : BinaryDFA n) (w₁ w₂ : List Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun y => applyWord A w₁ y = applyWord A w₂ y)

/-- Fixed-point set `Fix(δ_u) = S(u, ε)`. -/
def fixSet {n : ℕ} (A : BinaryDFA n) (u : List Bool) : Finset (Fin n) :=
  collSet A u []

/-- A state `x` repeats a vertex along the walk of `W` in `A`. -/
def repeatsAlongWord {n : ℕ} (A : BinaryDFA n) (W : List Bool) (x : Fin n) : Prop :=
  ∃ i j : ℕ, i < j ∧ j ≤ W.length ∧
    applyWord A (W.take i) x = applyWord A (W.take j) x

/-- Cyclic endpoint set `C_cyc(W) = {δ_W(x) : x repeats a vertex along W}`. -/
noncomputable def cyclicEndSet {n : ℕ} (A : BinaryDFA n) (W : List Bool) : Finset (Fin n) :=
  open Classical in
  (Finset.univ.filter (repeatsAlongWord A W)).image (applyWord A W)

/-- High-probability canonical-cycle event `G_cyc(L̃)` expressed via its operational
fixed-point and two-word collision bounds with cyclomatic cap `c = ⌈n^{1/4}⌉`. -/
def goodCycleEvent (n Ltilde : ℕ) (A : BinaryDFA n) : Prop :=
  (∀ u : List Bool, 1 ≤ u.length → u.length ≤ Ltilde →
    (fixSet A u).card ≤ u.length * c_cyc n) ∧
  (∀ w₁ w₂ : List Bool, w₁ ≠ w₂ → w₁.length ≤ Ltilde → w₂.length ≤ Ltilde →
    ∀ K : ℕ,
      (∀ w : List Bool, (w = w₁ ∨ w = w₂) → ∀ t < w.length, ∀ v : Fin n,
        (preimageSet A (w.take t) v).card ≤ K) →
      (collSet A w₁ w₂).card ≤ 2 * Ltilde * K * c_cyc n)

/-- Lemma 2.2 (Deterministic cyclic endpoint consequence): on `goodCycleEvent n Ltilde`,
every word `W` of length `≤ Ltilde` has `|C_cyc(W)| ≤ Ltilde³ · c_cyc(n)`. -/
lemma card_cyclicEndSet_le_of_goodCycleEvent {n Ltilde : ℕ} {A : BinaryDFA n}
    (hcyc : goodCycleEvent n Ltilde A) {W : List Bool} (hW : W.length ≤ Ltilde) :
    (cyclicEndSet A W).card ≤ Ltilde ^ 3 * c_cyc n := by
  classical
  let pairs := (Finset.range W.length) ×ˢ (Finset.Icc 1 W.length)
  let piece : ℕ × ℕ → Finset (Fin n) := fun p =>
    (fixSet A ((W.drop p.1).take (p.2 - p.1))).image (applyWord A (W.drop p.2))
  have hsub : cyclicEndSet A W ⊆ (pairs.filter (fun p => p.1 < p.2)).biUnion piece := by
    intro y hy
    simp only [cyclicEndSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨x, ⟨i, j, hij, hjW, hrep⟩, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨(i, j), ?_, ?_⟩
    · simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega, hjW⟩, hij⟩
    · simp only [piece, Finset.mem_image]
      refine ⟨applyWord A (W.take i) x, ?_, ?_⟩
      · rw [fixSet, collSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have htake_j : W.take i ++ (W.drop i).take (j - i) = W.take j := by
          rw [← List.take_add, Nat.add_sub_of_le (le_of_lt hij)]
        rw [applyWord_nil, ← applyWord_append, htake_j, hrep]
      · rw [hrep, ← applyWord_append, List.take_append_drop]
  have heach : ∀ p ∈ pairs.filter (fun p => p.1 < p.2), (piece p).card ≤ W.length * c_cyc n := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hi, hj1, hjW⟩, hij⟩
    let u := (W.drop p.1).take (p.2 - p.1)
    have hulen : u.length = p.2 - p.1 := by
      simp [u, List.length_take, List.length_drop]
      omega
    have h1 : 1 ≤ u.length := by omega
    have h2 : u.length ≤ Ltilde := by omega
    calc (piece p).card
        ≤ (fixSet A u).card := Finset.card_image_le
      _ ≤ u.length * c_cyc n := hcyc.1 u h1 h2
      _ ≤ W.length * c_cyc n := Nat.mul_le_mul_right _ (by omega)
  calc (cyclicEndSet A W).card
      ≤ ((pairs.filter (fun p => p.1 < p.2)).biUnion piece).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs.filter (fun p => p.1 < p.2), (piece p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs.filter (fun p => p.1 < p.2), W.length * c_cyc n :=
        Finset.sum_le_sum heach
    _ = (pairs.filter (fun p => p.1 < p.2)).card * (W.length * c_cyc n) := by simp
    _ ≤ pairs.card * (W.length * c_cyc n) :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = W.length ^ 3 * c_cyc n := by
        simp only [pairs, Finset.card_product, Finset.card_range, Nat.card_Icc]
        have : W.length + 1 - 1 = W.length := by omega
        rw [this]
        ring
    _ ≤ Ltilde ^ 3 * c_cyc n := by gcongr

/-! ### Labeled Multigraphs, Connected Components & Spanning Forests -/

/-- A labeled directed transition edge `(src, label, dst)`. -/
private abbrev LEdge (n : ℕ) := Fin n × Bool × Fin n

/-- Vertex set spanned by a finite set of labeled edges. -/
private def edgeVerts {n : ℕ} (E : Finset (LEdge n)) : Finset (Fin n) :=
  E.image (fun e => e.1) ∪ E.image (fun e => e.2.2)

private lemma mem_edgeVerts_fst {n : ℕ} {E : Finset (LEdge n)} {e : LEdge n} (he : e ∈ E) :
    e.1 ∈ edgeVerts E :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)

private lemma mem_edgeVerts_snd {n : ℕ} {E : Finset (LEdge n)} {e : LEdge n} (he : e ∈ E) :
    e.2.2 ∈ edgeVerts E :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)

private lemma edgeVerts_mono {n : ℕ} {E₁ E₂ : Finset (LEdge n)} (h : E₁ ⊆ E₂) :
    edgeVerts E₁ ⊆ edgeVerts E₂ :=
  Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)

private lemma edgeVerts_union {n : ℕ} (E₁ E₂ : Finset (LEdge n)) :
    edgeVerts (E₁ ∪ E₂) = edgeVerts E₁ ∪ edgeVerts E₂ := by
  simp only [edgeVerts, Finset.image_union]
  exact Finset.union_union_union_comm _ _ _ _

/-- Undirected reachability in a labeled edge set `E`. -/
private def edgeReach {n : ℕ} (E : Finset (LEdge n)) : Fin n → Fin n → Prop :=
  Relation.EqvGen (fun u v => ∃ c : Bool, (u, c, v) ∈ E)

private lemma edgeReach_refl {n : ℕ} (E : Finset (LEdge n)) (v : Fin n) : edgeReach E v v :=
  Relation.EqvGen.refl v

private lemma edgeReach_symm {n : ℕ} {E : Finset (LEdge n)} {u v : Fin n}
    (h : edgeReach E u v) : edgeReach E v u :=
  Relation.EqvGen.symm u v h

private lemma edgeReach_trans {n : ℕ} {E : Finset (LEdge n)} {u v w : Fin n}
    (h1 : edgeReach E u v) (h2 : edgeReach E v w) : edgeReach E u w :=
  Relation.EqvGen.trans u v w h1 h2

private lemma edgeReach_mono {n : ℕ} {E₁ E₂ : Finset (LEdge n)} (h : E₁ ⊆ E₂)
    {u v : Fin n} (hr : edgeReach E₁ u v) : edgeReach E₂ u v := by
  induction hr with
  | rel a b hab => rcases hab with ⟨c, hc⟩; exact Relation.EqvGen.rel a b ⟨c, h hc⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm a b ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2

private lemma edgeReach_of_mem {n : ℕ} {E : Finset (LEdge n)} {e : LEdge n} (he : e ∈ E) :
    edgeReach E e.1 e.2.2 :=
  Relation.EqvGen.rel e.1 e.2.2 ⟨e.2.1, he⟩

private lemma edgeReach_insert_iff {n : ℕ} (E : Finset (LEdge n)) (e : LEdge n) (x y : Fin n) :
    edgeReach (insert e E) x y ↔
      edgeReach E x y ∨
      (edgeReach E x e.1 ∧ edgeReach E e.2.2 y) ∨
      (edgeReach E x e.2.2 ∧ edgeReach E e.1 y) := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with ⟨c, hc⟩
      rcases Finset.mem_insert.mp hc with heq | hmem
      · have ha : a = e.1 := congr_arg Prod.fst heq
        have hb : b = e.2.2 := congr_arg (fun p => p.2.2) heq
        right; left; exact ⟨ha ▸ edgeReach_refl E _, hb ▸ edgeReach_refl E _⟩
      · left; exact Relation.EqvGen.rel a b ⟨c, hmem⟩
    | refl a => left; exact edgeReach_refl E a
    | symm a b _ ih =>
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact edgeReach_symm h1
      · right; right; exact ⟨edgeReach_symm h2, edgeReach_symm h1⟩
      · right; left; exact ⟨edgeReach_symm h2, edgeReach_symm h1⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases ih2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · left; exact edgeReach_trans h1 h2
      · right; left; exact ⟨edgeReach_trans h1 h2a, h2b⟩
      · right; right; exact ⟨edgeReach_trans h1 h2a, h2b⟩
      · right; left; exact ⟨h1a, edgeReach_trans h1b h2⟩
      · right; left; exact ⟨h1a, h2b⟩
      · left; exact edgeReach_trans h1a h2b
      · right; right; exact ⟨h1a, edgeReach_trans h1b h2⟩
      · left; exact edgeReach_trans h1a h2b
      · right; right; exact ⟨h1a, h2b⟩
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact edgeReach_mono (Finset.subset_insert e E) h
    · exact edgeReach_trans (edgeReach_mono (Finset.subset_insert e E) h1)
        (edgeReach_trans (edgeReach_of_mem (Finset.mem_insert_self e E))
          (edgeReach_mono (Finset.subset_insert e E) h2))
    · exact edgeReach_trans (edgeReach_mono (Finset.subset_insert e E) h1)
        (edgeReach_trans (edgeReach_symm (edgeReach_of_mem (Finset.mem_insert_self e E)))
          (edgeReach_mono (Finset.subset_insert e E) h2))

/-- Connected component of `v` inside `V` under `edgeReach E`. -/
private noncomputable def compOf {n : ℕ} (V : Finset (Fin n)) (E : Finset (LEdge n)) (v : Fin n) :
    Finset (Fin n) :=
  open Classical in V.filter (fun w => edgeReach E v w)

/-- Number of connected components of `V` under `edgeReach E`. -/
private noncomputable def ccOn {n : ℕ} (V : Finset (Fin n)) (E : Finset (LEdge n)) : ℕ :=
  (V.image (compOf V E)).card

/-- Number of connected components of `E` on its spanned vertex set `edgeVerts E`. -/
private noncomputable def cc {n : ℕ} (E : Finset (LEdge n)) : ℕ :=
  ccOn (edgeVerts E) E

/-- Cyclomatic number `M*(E) = |E| + cc(E) - |V(E)|`. -/
private noncomputable def cyclomatic {n : ℕ} (E : Finset (LEdge n)) : ℕ :=
  E.card + cc E - (edgeVerts E).card

private lemma edgeReach_empty_iff {n : ℕ} {x y : Fin n} :
    edgeReach (∅ : Finset (LEdge n)) x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | rel _ _ hab => rcases hab with ⟨_, hc⟩; simp at hc
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro rfl; exact edgeReach_refl _ _

private lemma ccOn_empty {n : ℕ} (V : Finset (Fin n)) : ccOn V ∅ = V.card := by
  classical
  unfold ccOn
  rw [Finset.card_image_of_injOn]
  intro a ha b _ hab
  have haV : a ∈ V := Finset.mem_coe.mp ha
  have ha_mem : a ∈ compOf V ∅ a := by
    simp [compOf, haV, edgeReach_refl]
  rw [hab] at ha_mem
  exact (edgeReach_empty_iff.mp (by simpa [compOf] using (Finset.mem_filter.mp ha_mem).2)).symm

private lemma ccOn_congr {n : ℕ} (V : Finset (Fin n)) {E₁ E₂ : Finset (LEdge n)}
    (h : ∀ u v, edgeReach E₁ u v ↔ edgeReach E₂ u v) : ccOn V E₁ = ccOn V E₂ := by
  classical
  unfold ccOn
  congr 1
  ext C
  simp only [Finset.mem_image, compOf]
  constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩ <;> ext w <;> simp [h]

private lemma ccOn_insert_of_reach {n : ℕ} (V : Finset (Fin n)) (E : Finset (LEdge n))
    (e : LEdge n) (h : edgeReach E e.1 e.2.2) :
    ccOn V (insert e E) = ccOn V E := by
  refine ccOn_congr V (fun x y => ?_)
  rw [edgeReach_insert_iff]
  constructor
  · rintro (hxy | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hxy
    · exact edgeReach_trans h1 (edgeReach_trans h h2)
    · exact edgeReach_trans h1 (edgeReach_trans (edgeReach_symm h) h2)
  · exact Or.inl

private lemma ccOn_insert_of_not_reach {n : ℕ} (V : Finset (Fin n)) (E : Finset (LEdge n))
    (e : LEdge n) (hu : e.1 ∈ V) (hv : e.2.2 ∈ V) (h : ¬ edgeReach E e.1 e.2.2) :
    ccOn V (insert e E) + 1 = ccOn V E := by
  classical
  let Cu := compOf V E e.1
  let Cv := compOf V E e.2.2
  have hCu_mem : Cu ∈ V.image (compOf V E) := Finset.mem_image.mpr ⟨e.1, hu, rfl⟩
  have hCv_mem : Cv ∈ V.image (compOf V E) := Finset.mem_image.mpr ⟨e.2.2, hv, rfl⟩
  have hCuCv_ne : Cu ≠ Cv := by
    intro heq
    have : e.2.2 ∈ Cu := by rw [heq]; simp [Cv, compOf, hv, edgeReach_refl]
    exact h (by simpa [Cu, compOf] using (Finset.mem_filter.mp this).2)
  have hcomp_eq : ∀ x ∈ V, compOf V (insert e E) x =
      if edgeReach E x e.1 ∨ edgeReach E x e.2.2 then Cu ∪ Cv else compOf V E x := by
    intro x hx
    ext w
    split_ifs with hxuv
    · simp only [compOf, Cu, Cv, Finset.mem_union, Finset.mem_filter, edgeReach_insert_iff]
      constructor
      · rintro ⟨hw, hr | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · rcases hxuv with hxu | hxv
          · left; exact ⟨hw, edgeReach_trans (edgeReach_symm hxu) hr⟩
          · right; exact ⟨hw, edgeReach_trans (edgeReach_symm hxv) hr⟩
        · right; exact ⟨hw, h2⟩
        · left; exact ⟨hw, h2⟩
      · rintro (⟨hw, h1⟩ | ⟨hw, h2⟩)
        · refine ⟨hw, ?_⟩
          rcases hxuv with hxu | hxv
          · left; exact edgeReach_trans hxu h1
          · right; right; exact ⟨hxv, h1⟩
        · refine ⟨hw, ?_⟩
          rcases hxuv with hxu | hxv
          · right; left; exact ⟨hxu, h2⟩
          · left; exact edgeReach_trans hxv h2
    · push Not at hxuv
      simp only [compOf, Finset.mem_filter, edgeReach_insert_iff]
      constructor
      · rintro ⟨hw, hr | ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact ⟨hw, hr⟩
        · exact absurd h1 hxuv.1
        · exact absurd h1 hxuv.2
      · rintro ⟨hw, hr⟩
        exact ⟨hw, Or.inl hr⟩
  have himg : V.image (compOf V (insert e E)) =
      insert (Cu ∪ Cv) ((V.image (compOf V E)).erase Cu |>.erase Cv) := by
    ext C
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hcomp_eq x hx]
      split_ifs with hxuv
      · left; rfl
      · right
        push Not at hxuv
        refine ⟨?_, ?_, x, hx, rfl⟩
        · intro hC
          have : e.2.2 ∈ compOf V E x := by rw [hC]; simp [Cv, compOf, hv, edgeReach_refl]
          exact hxuv.2 (by simpa [compOf] using (Finset.mem_filter.mp this).2)
        · intro hC
          have : e.1 ∈ compOf V E x := by rw [hC]; simp [Cu, compOf, hu, edgeReach_refl]
          exact hxuv.1 (by simpa [compOf] using (Finset.mem_filter.mp this).2)
    · rintro (rfl | ⟨hCv, hCu, x, hx, rfl⟩)
      · refine ⟨e.1, hu, ?_⟩
        rw [hcomp_eq e.1 hu, if_pos (Or.inl (edgeReach_refl E e.1))]
      · refine ⟨x, hx, ?_⟩
        rw [hcomp_eq x hx, if_neg]
        rintro (hxu | hxv)
        · apply hCu
          ext w; simp only [compOf, Cu, Finset.mem_filter]
          exact ⟨fun ⟨hw, hr⟩ => ⟨hw, edgeReach_trans (edgeReach_symm hxu) hr⟩,
                 fun ⟨hw, hr⟩ => ⟨hw, edgeReach_trans hxu hr⟩⟩
        · apply hCv
          ext w; simp only [compOf, Cv, Finset.mem_filter]
          exact ⟨fun ⟨hw, hr⟩ => ⟨hw, edgeReach_trans (edgeReach_symm hxv) hr⟩,
                 fun ⟨hw, hr⟩ => ⟨hw, edgeReach_trans hxv hr⟩⟩
  have hnotmem : Cu ∪ Cv ∉ ((V.image (compOf V E)).erase Cu).erase Cv := by
    intro hm
    have hm' : Cu ∪ Cv ∈ V.image (compOf V E) :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    rcases Finset.mem_image.mp hm' with ⟨x, hx, hxC⟩
    have hu_in : e.1 ∈ compOf V E x := by
      rw [hxC]; exact Finset.mem_union_left _ (by simp [Cu, compOf, hu, edgeReach_refl])
    have hv_in : e.2.2 ∈ compOf V E x := by
      rw [hxC]; exact Finset.mem_union_right _ (by simp [Cv, compOf, hv, edgeReach_refl])
    have hxu : edgeReach E x e.1 := by simpa [compOf] using (Finset.mem_filter.mp hu_in).2
    have hxv : edgeReach E x e.2.2 := by simpa [compOf] using (Finset.mem_filter.mp hv_in).2
    exact h (edgeReach_trans (edgeReach_symm hxu) hxv)
  unfold ccOn
  rw [himg, Finset.card_insert_of_notMem hnotmem]
  have hCv_in : Cv ∈ (V.image (compOf V E)).erase Cu :=
    Finset.mem_erase.mpr ⟨hCuCv_ne.symm, hCv_mem⟩
  have h1 := Finset.card_erase_add_one hCv_in
  have h2 := Finset.card_erase_add_one hCu_mem
  omega

private lemma card_le_add_ccOn {n : ℕ} (V : Finset (Fin n)) (E : Finset (LEdge n))
    (hsub : edgeVerts E ⊆ V) : V.card ≤ E.card + ccOn V E := by
  classical
  induction E using Finset.induction with
  | empty => simp [ccOn_empty]
  | insert e E he ih =>
    have hsubE : edgeVerts E ⊆ V :=
      Finset.Subset.trans (edgeVerts_mono (Finset.subset_insert e E)) hsub
    have hu : e.1 ∈ V := hsub (mem_edgeVerts_fst (Finset.mem_insert_self e E))
    have hv : e.2.2 ∈ V := hsub (mem_edgeVerts_snd (Finset.mem_insert_self e E))
    have hih := ih hsubE
    rw [Finset.card_insert_of_notMem he]
    by_cases hr : edgeReach E e.1 e.2.2
    · rw [ccOn_insert_of_reach V E e hr]; omega
    · have := ccOn_insert_of_not_reach V E e hu hv hr; omega

private lemma card_edgeVerts_le_add_cc {n : ℕ} (E : Finset (LEdge n)) :
    (edgeVerts E).card ≤ E.card + cc E :=
  card_le_add_ccOn (edgeVerts E) E (Finset.Subset.refl _)

/-- Every labeled edge set `E` admits an acyclic spanning forest `T ⊆ E` with
`|E \ T| = cyclomatic E`. -/
private lemma exists_spanning_forest {n : ℕ} (E : Finset (LEdge n)) :
    ∃ T ⊆ E,
      (∀ u v, edgeReach T u v ↔ edgeReach E u v) ∧
      (E \ T).card = cyclomatic E ∧
      (∀ e ∈ T, ¬ edgeReach (T.erase e) e.1 e.2.2) := by
  classical
  suffices hgen : ∀ (V : Finset (Fin n)) (F : Finset (LEdge n)), edgeVerts F ⊆ V →
      ∃ T ⊆ F,
        (∀ u v, edgeReach T u v ↔ edgeReach F u v) ∧
        T.card + ccOn V T = V.card by
    obtain ⟨T, hTE, hreach, hcard⟩ := hgen (edgeVerts E) E (Finset.Subset.refl _)
    refine ⟨T, hTE, hreach, ?_, ?_⟩
    · have hcc : ccOn (edgeVerts E) T = cc E := ccOn_congr (edgeVerts E) hreach
      have hle := card_edgeVerts_le_add_cc E
      have hcard_sdiff : (E \ T).card = E.card - T.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTE]
      unfold cyclomatic
      omega
    · intro e heT hreach_er
      have hTE_ins : insert e (T.erase e) = T := Finset.insert_erase heT
      have hcc_er : ccOn (edgeVerts E) (T.erase e) = ccOn (edgeVerts E) T := by
        have := ccOn_insert_of_reach (edgeVerts E) (T.erase e) e hreach_er
        rw [hTE_ins] at this
        exact this.symm
      have hsub_er : edgeVerts (T.erase e) ⊆ edgeVerts E :=
        edgeVerts_mono (Finset.Subset.trans (Finset.erase_subset e T) hTE)
      have hbound := card_le_add_ccOn (edgeVerts E) (T.erase e) hsub_er
      have her_card := Finset.card_erase_add_one heT
      omega
  intro V F
  induction F using Finset.induction with
  | empty =>
    intro _
    exact ⟨∅, Finset.Subset.refl _, fun _ _ => Iff.rfl, by simp [ccOn_empty]⟩
  | insert e F he ih =>
    intro hsub
    have hsubF : edgeVerts F ⊆ V :=
      Finset.Subset.trans (edgeVerts_mono (Finset.subset_insert e F)) hsub
    obtain ⟨T, hTF, hreach, hcard⟩ := ih hsubF
    by_cases hr : edgeReach T e.1 e.2.2
    · refine ⟨T, Finset.Subset.trans hTF (Finset.subset_insert e F), ?_, hcard⟩
      intro u v
      rw [edgeReach_insert_iff]
      constructor
      · intro huv; left; exact (hreach u v).mp huv
      · rintro (huv | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact (hreach u v).mpr huv
        · exact edgeReach_trans ((hreach _ _).mpr h1) (edgeReach_trans hr ((hreach _ _).mpr h2))
        · exact edgeReach_trans ((hreach _ _).mpr h1)
            (edgeReach_trans (edgeReach_symm hr) ((hreach _ _).mpr h2))
    · have heT : e ∉ T := fun hm => he (hTF hm)
      have hu : e.1 ∈ V := hsub (mem_edgeVerts_fst (Finset.mem_insert_self e F))
      have hv : e.2.2 ∈ V := hsub (mem_edgeVerts_snd (Finset.mem_insert_self e F))
      refine ⟨insert e T, Finset.insert_subset_insert e hTF, ?_, ?_⟩
      · intro u v
        rw [edgeReach_insert_iff, edgeReach_insert_iff]
        simp only [hreach]
      · rw [Finset.card_insert_of_notMem heT]
        have := ccOn_insert_of_not_reach V T e hu hv hr
        omega

/-! ### Canonical Simple Cycles & Deterministic Chord Bounds (Lemma 2.2(1)) -/

/-- Longest common prefix length of two binary words. -/
private def lcpLen : List Bool → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then 1 + lcpLen as bs else 0

private lemma lcpLen_le_left (w₁ w₂ : List Bool) : lcpLen w₁ w₂ ≤ w₁.length := by
  induction w₁ generalizing w₂ with
  | nil => simp [lcpLen]
  | cons a as ih =>
    cases w₂ with
    | nil => simp [lcpLen]
    | cons b bs =>
      unfold lcpLen
      split_ifs
      · have := ih bs; simp; omega
      · simp

private lemma lcpLen_le_right (w₁ w₂ : List Bool) : lcpLen w₁ w₂ ≤ w₂.length := by
  induction w₁ generalizing w₂ with
  | nil => simp [lcpLen]
  | cons a as ih =>
    cases w₂ with
    | nil => simp [lcpLen]
    | cons b bs =>
      unfold lcpLen
      split_ifs
      · have := ih bs; simp; omega
      · simp

private lemma take_lcpLen_eq (w₁ w₂ : List Bool) :
    w₁.take (lcpLen w₁ w₂) = w₂.take (lcpLen w₁ w₂) := by
  induction w₁ generalizing w₂ with
  | nil => simp [lcpLen]
  | cons a as ih =>
    cases w₂ with
    | nil => simp [lcpLen]
    | cons b bs =>
      unfold lcpLen
      split_ifs with h
      · subst h
        simp [Nat.add_comm 1, ih bs]
      · simp

private lemma getElem_lcpLen_ne {w₁ w₂ : List Bool}
    (h1 : lcpLen w₁ w₂ < w₁.length) (h2 : lcpLen w₁ w₂ < w₂.length) :
    w₁[lcpLen w₁ w₂]'h1 ≠ w₂[lcpLen w₁ w₂]'h2 := by
  induction w₁ generalizing w₂ with
  | nil => simp at h1
  | cons a as ih =>
    cases w₂ with
    | nil => simp at h2
    | cons b bs =>
      unfold lcpLen at h1 h2 ⊢
      split_ifs with h
      · simp only [List.length_cons, h, ↓reduceIte] at h1 h2
        have h1' : lcpLen as bs < as.length := by omega
        have h2' : lcpLen as bs < bs.length := by omega
        have := ih h1' h2'
        simpa [Nat.add_comm 1] using this
      · simpa using h

/-- Unified template for a canonical simple cycle (Type 1a, Type 1b, or Type 2). -/
private structure CycleShape where
  len : ℕ
  len_pos : 0 < len
  dir : Fin len → Bool
  label : Fin len → Bool
  key_distinct : ∀ i j : Fin len, i ≠ j →
    (if dir i then i.1 else (i.1 + 1) % len) = (if dir j then j.1 else (j.1 + 1) % len) →
    label i ≠ label j

/-- The `i`-th directed labeled edge of a cycle `(s, z)`. -/
private def cycleEdge {n : ℕ} (s : CycleShape) (z : Fin s.len → Fin n) (i : Fin s.len) :
    LEdge n :=
  let next : Fin s.len := ⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩
  if s.dir i then (z i, s.label i, z next) else (z next, s.label i, z i)

/-- The finite edge set of a cycle `(s, z)`. -/
private def cycleEdges {n : ℕ} (s : CycleShape) (z : Fin s.len → Fin n) : Finset (LEdge n) :=
  Finset.univ.image (cycleEdge s z)

private lemma cycleEdge_keys_distinct {n : ℕ} (s : CycleShape) {z : Fin s.len → Fin n}
    (hz : Function.Injective z) {i j : Fin s.len} (hij : i ≠ j) :
    ((cycleEdge s z i).2.1, (cycleEdge s z i).1) ≠ ((cycleEdge s z j).2.1, (cycleEdge s z j).1) := by
  intro heq
  have hlbl : (cycleEdge s z i).2.1 = (cycleEdge s z j).2.1 := (Prod.mk.inj heq).1
  have hsrc : (cycleEdge s z i).1 = (cycleEdge s z j).1 := (Prod.mk.inj heq).2
  have hlbl' : s.label i = s.label j := by
    unfold cycleEdge at hlbl
    cases hi : s.dir i <;> cases hj : s.dir j <;> simp [hi, hj] at hlbl <;> exact hlbl
  have hidx : (if s.dir i then i.1 else (i.1 + 1) % s.len) =
              (if s.dir j then j.1 else (j.1 + 1) % s.len) := by
    unfold cycleEdge at hsrc
    cases hi : s.dir i <;> cases hj : s.dir j <;> simp [hi, hj] at hsrc ⊢
    · exact congr_arg Fin.val (hz hsrc)
    · exact congr_arg Fin.val (hz hsrc)
    · exact congr_arg Fin.val (hz hsrc)
    · exact congr_arg Fin.val (hz hsrc)
  exact s.key_distinct i j hij hidx hlbl'

private lemma cycleEdge_injective {n : ℕ} (s : CycleShape) {z : Fin s.len → Fin n}
    (hz : Function.Injective z) : Function.Injective (cycleEdge s z) := by
  intro i j hij
  by_contra hne
  apply cycleEdge_keys_distinct s hz hne
  rw [hij]

private lemma card_cycleEdges {n : ℕ} (s : CycleShape) {z : Fin s.len → Fin n}
    (hz : Function.Injective z) : (cycleEdges s z).card = s.len := by
  unfold cycleEdges
  rw [Finset.card_image_of_injective _ (cycleEdge_injective s hz)]
  simp

private lemma edgeVerts_cycleEdges {n : ℕ} (s : CycleShape) (z : Fin s.len → Fin n) :
    edgeVerts (cycleEdges s z) = Finset.univ.image z := by
  ext v
  simp only [edgeVerts, cycleEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · unfold cycleEdge; split_ifs <;> exact ⟨_, rfl⟩
    · unfold cycleEdge; split_ifs <;> exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    unfold cycleEdge
    cases hi : s.dir i
    · right; exact ⟨cycleEdge s z i, ⟨i, rfl⟩, by simp [cycleEdge, hi]⟩
    · left; exact ⟨cycleEdge s z i, ⟨i, rfl⟩, by simp [cycleEdge, hi]⟩

private lemma cycleEdge_reach_step {n : ℕ} (s : CycleShape) (z : Fin s.len → Fin n)
    (E : Finset (LEdge n)) (i : Fin s.len) (hmem : cycleEdge s z i ∈ E) :
    edgeReach E (z i) (z ⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩) := by
  have hr := edgeReach_of_mem hmem
  unfold cycleEdge at hr
  cases hi : s.dir i
  · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hr
    exact edgeReach_symm hr
  · simpa [hi] using hr

private lemma cycleEdges_not_subset_acyclic {n : ℕ} (s : CycleShape) {z : Fin s.len → Fin n}
    (hz : Function.Injective z) {T : Finset (LEdge n)}
    (hacyc : ∀ e ∈ T, ¬ edgeReach (T.erase e) e.1 e.2.2) :
    ¬ cycleEdges s z ⊆ T := by
  intro hsub
  let i0 : Fin s.len := ⟨0, s.len_pos⟩
  let e0 := cycleEdge s z i0
  have he0T : e0 ∈ T := hsub (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩)
  have hpath : ∀ k : ℕ, k < s.len →
      edgeReach (T.erase e0) (z ⟨1 % s.len, Nat.mod_lt _ s.len_pos⟩)
        (z ⟨(1 + k) % s.len, Nat.mod_lt _ s.len_pos⟩) := by
    intro k
    induction k with
    | zero => intro _; exact edgeReach_refl _ _
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let j : Fin s.len := ⟨(1 + k) % s.len, Nat.mod_lt _ s.len_pos⟩
      have hjne : j ≠ i0 := by
        intro heq
        have hval : (1 + k) % s.len = 0 := congr_arg Fin.val heq
        rw [Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hej_mem : cycleEdge s z j ∈ T.erase e0 := by
        rw [Finset.mem_erase]
        refine ⟨fun h => hjne (cycleEdge_injective s hz h),
                hsub (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩
      have hstep := cycleEdge_reach_step s z (T.erase e0) j hej_mem
      have hmod : (j.1 + 1) % s.len = (1 + (k + 1)) % s.len := by
        dsimp [j]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hstep' : edgeReach (T.erase e0) (z j)
          (z ⟨(1 + (k + 1)) % s.len, Nat.mod_lt _ s.len_pos⟩) := by
        convert hstep using 2
        ext; exact hmod.symm
      exact edgeReach_trans hprev hstep'
  have hlen_pos : 0 < s.len := s.len_pos
  have hreach_z : edgeReach (T.erase e0) (z i0) (z ⟨(i0.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩) := by
    have hp := hpath (s.len - 1) (by omega)
    have hwrap : (1 + (s.len - 1)) % s.len = 0 := by
      rw [show 1 + (s.len - 1) = s.len by omega, Nat.mod_self]
    have hp' : edgeReach (T.erase e0) (z ⟨1 % s.len, Nat.mod_lt _ s.len_pos⟩) (z i0) := by
      convert hp using 2
      ext; exact hwrap.symm
    exact edgeReach_symm hp'
  have hreach_e0 : edgeReach (T.erase e0) e0.1 e0.2.2 := by
    change edgeReach (T.erase e0) (cycleEdge s z i0).1 (cycleEdge s z i0).2.2
    unfold cycleEdge
    cases s.dir i0
    · simpa using edgeReach_symm hreach_z
    · simpa using hreach_z
  exact hacyc e0 he0T hreach_e0

/-- Discrete code indexing all canonical cycle templates for a word pair `(w₁, w₂)`. -/
private inductive CycleCode
  | type1a (r t : ℕ)
  | type1b (r t : ℕ)
  | type2 (t₁ t₂ : ℕ)
  deriving DecidableEq

/-- Valid cycle codes for distinct words `(w₁, w₂)`. -/
private def validCodes (w₁ w₂ : List Bool) : Finset CycleCode :=
  let p := lcpLen w₁ w₂
  let c1a := ((Finset.range w₁.length ×ˢ Finset.Icc 1 w₁.length).filter (fun q => q.1 < q.2)).image
    (fun q => CycleCode.type1a q.1 q.2)
  let c1b := ((Finset.range w₂.length ×ˢ Finset.Icc 1 w₂.length).filter (fun q => q.1 < q.2)).image
    (fun q => CycleCode.type1b q.1 q.2)
  let c2 := if p < w₁.length ∧ p < w₂.length then
      ((Finset.Ioc p w₁.length) ×ˢ (Finset.Ioc p w₂.length)).image
        (fun q => CycleCode.type2 q.1 q.2)
    else ∅
  c1a ∪ c1b ∪ c2

private lemma card_lt_pairs (L : ℕ) :
    2 * ((Finset.range L ×ˢ Finset.Icc 1 L).filter (fun q => q.1 < q.2)).card = L * (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : (Finset.range (L + 1) ×ˢ Finset.Icc 1 (L + 1)).filter (fun q => q.1 < q.2) =
        ((Finset.range L ×ˢ Finset.Icc 1 L).filter (fun q => q.1 < q.2)) ∪
        ((Finset.range (L + 1)).image (fun r => (r, L + 1))) := by
      ext ⟨r, t⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hr, ht1, ht2⟩, hrt⟩
        by_cases ht : t = L + 1
        · right; exact ⟨r, hr, rfl, ht.symm⟩
        · left; exact ⟨⟨by omega, ht1, by omega⟩, hrt⟩
      · rintro (⟨⟨hr, ht1, ht2⟩, hrt⟩ | ⟨r', hr', rfl, rfl⟩)
        · exact ⟨⟨by omega, ht1, by omega⟩, hrt⟩
        · exact ⟨⟨hr', by omega, le_rfl⟩, hr'⟩
    have hdisj : Disjoint
        ((Finset.range L ×ˢ Finset.Icc 1 L).filter (fun q => q.1 < q.2))
        ((Finset.range (L + 1)).image (fun r => (r, L + 1))) := by
      rw [Finset.disjoint_left]
      intro ⟨r, t⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1
      simp only [Finset.mem_image, Prod.mk.injEq] at h2
      rcases h2 with ⟨_, _, _, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have himg : ((Finset.range (L + 1)).image (fun r => (r, L + 1))).card = L + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
    rw [himg]
    linarith

private lemma card_validCodes_le {w₁ w₂ : List Bool} {L : ℕ} (hL : 1 ≤ L)
    (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L) :
    (validCodes w₁ w₂).card ≤ 3 * L ^ 2 := by
  set p := lcpLen w₁ w₂
  have h1a : 2 * (((Finset.range w₁.length ×ˢ Finset.Icc 1 w₁.length).filter (fun q => q.1 < q.2)).image
      (fun q => CycleCode.type1a q.1 q.2)).card ≤ L * (L + 1) := by
    calc 2 * (((Finset.range w₁.length ×ˢ Finset.Icc 1 w₁.length).filter (fun q => q.1 < q.2)).image
            (fun q => CycleCode.type1a q.1 q.2)).card
        ≤ 2 * ((Finset.range w₁.length ×ˢ Finset.Icc 1 w₁.length).filter (fun q => q.1 < q.2)).card :=
          Nat.mul_le_mul_left 2 Finset.card_image_le
      _ = w₁.length * (w₁.length + 1) := card_lt_pairs w₁.length
      _ ≤ L * (L + 1) := by gcongr
  have h1b : 2 * (((Finset.range w₂.length ×ˢ Finset.Icc 1 w₂.length).filter (fun q => q.1 < q.2)).image
      (fun q => CycleCode.type1b q.1 q.2)).card ≤ L * (L + 1) := by
    calc 2 * (((Finset.range w₂.length ×ˢ Finset.Icc 1 w₂.length).filter (fun q => q.1 < q.2)).image
            (fun q => CycleCode.type1b q.1 q.2)).card
        ≤ 2 * ((Finset.range w₂.length ×ˢ Finset.Icc 1 w₂.length).filter (fun q => q.1 < q.2)).card :=
          Nat.mul_le_mul_left 2 Finset.card_image_le
      _ = w₂.length * (w₂.length + 1) := card_lt_pairs w₂.length
      _ ≤ L * (L + 1) := by gcongr
  have hc2 : (if p < w₁.length ∧ p < w₂.length then
      ((Finset.Ioc p w₁.length) ×ˢ (Finset.Ioc p w₂.length)).image
        (fun q => CycleCode.type2 q.1 q.2)
    else ∅).card ≤ L ^ 2 := by
    split_ifs
    · calc (((Finset.Ioc p w₁.length) ×ˢ (Finset.Ioc p w₂.length)).image
              (fun q => CycleCode.type2 q.1 q.2)).card
          ≤ ((Finset.Ioc p w₁.length) ×ˢ (Finset.Ioc p w₂.length)).card := Finset.card_image_le
        _ = (w₁.length - p) * (w₂.length - p) := by
            rw [Finset.card_product, Nat.card_Ioc, Nat.card_Ioc]
        _ ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
        _ = L ^ 2 := by ring
    · simp
  have hunion : (validCodes w₁ w₂).card ≤
      (((Finset.range w₁.length ×ˢ Finset.Icc 1 w₁.length).filter (fun q => q.1 < q.2)).image
        (fun q => CycleCode.type1a q.1 q.2)).card +
      (((Finset.range w₂.length ×ˢ Finset.Icc 1 w₂.length).filter (fun q => q.1 < q.2)).image
        (fun q => CycleCode.type1b q.1 q.2)).card +
      (if p < w₁.length ∧ p < w₂.length then
        ((Finset.Ioc p w₁.length) ×ˢ (Finset.Ioc p w₂.length)).image
          (fun q => CycleCode.type2 q.1 q.2)
      else ∅).card := by
    unfold validCodes
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (Finset.card_union_le _ _) le_rfl)
  nlinarith

/-- Convert a valid `CycleCode` for `(w₁, w₂)` into a `CycleShape`. -/
private def codeToShape (w₁ w₂ : List Bool) (code : CycleCode) (hmem : code ∈ validCodes w₁ w₂) :
    CycleShape :=
  match code, hmem with
  | CycleCode.type1a r t, hmem =>
    have hrt : r < t ∧ t ≤ w₁.length := by
      simp only [validCodes, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmem
      rcases hmem with (⟨⟨r', t'⟩, ⟨⟨_, _, ht2⟩, hlt⟩, heq⟩ | ⟨⟨_, _⟩, _, heq⟩) | h2
      · cases heq; exact ⟨hlt, ht2⟩
      · cases heq
      · split_ifs at h2 with hp
        · simp only [Finset.mem_image] at h2
          rcases h2 with ⟨⟨_, _⟩, _, heq⟩; cases heq
        · simp at h2
    { len := t - r
      len_pos := by omega
      dir := fun _ => true
      label := fun i => w₁[r + i.1]'(by omega)
      key_distinct := fun i j hij hidx => by
        simp only [↓reduceIte] at hidx
        exact absurd (Fin.ext hidx) hij }
  | CycleCode.type1b r t, hmem =>
    have hrt : r < t ∧ t ≤ w₂.length := by
      simp only [validCodes, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmem
      rcases hmem with (⟨⟨_, _⟩, _, heq⟩ | ⟨⟨r', t'⟩, ⟨⟨_, _, ht2⟩, hlt⟩, heq⟩) | h2
      · cases heq
      · cases heq; exact ⟨hlt, ht2⟩
      · split_ifs at h2 with hp
        · simp only [Finset.mem_image] at h2
          rcases h2 with ⟨⟨_, _⟩, _, heq⟩; cases heq
        · simp at h2
    { len := t - r
      len_pos := by omega
      dir := fun _ => true
      label := fun i => w₂[r + i.1]'(by omega)
      key_distinct := fun i j hij hidx => by
        simp only [↓reduceIte] at hidx
        exact absurd (Fin.ext hidx) hij }
  | CycleCode.type2 t₁ t₂, hmem =>
    have hcond : lcpLen w₁ w₂ < t₁ ∧ t₁ ≤ w₁.length ∧ lcpLen w₁ w₂ < t₂ ∧ t₂ ≤ w₂.length := by
      simp only [validCodes, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmem
      rcases hmem with (⟨⟨_, _⟩, _, heq⟩ | ⟨⟨_, _⟩, _, heq⟩) | h2
      · cases heq
      · cases heq
      · split_ifs at h2 with hp
        · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc] at h2
          rcases h2 with ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, heq⟩
          cases heq; exact ⟨ha1, ha2, hb1, hb2⟩
        · simp at h2
    let p := lcpLen w₁ w₂
    let ℓ₁ := t₁ - p
    let ℓ₂ := t₂ - p
    { len := ℓ₁ + ℓ₂
      len_pos := by omega
      dir := fun i => decide (i.1 < ℓ₁)
      label := fun i =>
        if h : i.1 < ℓ₁ then w₁[p + i.1]'(by omega)
        else w₂[p + (ℓ₁ + ℓ₂ - 1 - i.1)]'(by omega)
      key_distinct := fun i j hij hidx => by
        by_cases hi : i.1 < ℓ₁ <;> by_cases hj : j.1 < ℓ₁
        · simp only [hi, hj, decide_true, ↓reduceIte] at hidx
          exact absurd (Fin.ext hidx) hij
        · simp only [hi, hj, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hidx ⊢
          have hj_wrap : j.1 + 1 = ℓ₁ + ℓ₂ := by
            by_contra hne
            have hlt : j.1 + 1 < ℓ₁ + ℓ₂ := by omega
            rw [Nat.mod_eq_of_lt hlt] at hidx
            omega
          have hi0 : i.1 = 0 := by
            rw [hj_wrap, Nat.mod_self] at hidx; exact hidx
          have hsub0 : ℓ₁ + ℓ₂ - 1 - j.1 = 0 := by omega
          simp only [hi0, hsub0, add_zero]
          exact getElem_lcpLen_ne (by omega) (by omega)
        · simp only [hi, hj, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hidx ⊢
          have hi_wrap : i.1 + 1 = ℓ₁ + ℓ₂ := by
            by_contra hne
            have hlt : i.1 + 1 < ℓ₁ + ℓ₂ := by omega
            rw [Nat.mod_eq_of_lt hlt] at hidx
            omega
          have hj0 : j.1 = 0 := by
            rw [hi_wrap, Nat.mod_self] at hidx; exact hidx.symm
          have hsub0 : ℓ₁ + ℓ₂ - 1 - i.1 = 0 := by omega
          simp only [hj0, hsub0, add_zero]
          exact (getElem_lcpLen_ne (by omega) (by omega)).symm
        · simp only [hi, hj, decide_false, Bool.false_eq_true, ↓reduceIte] at hidx
          have : i.1 = j.1 := by
            by_cases hiw : i.1 + 1 = ℓ₁ + ℓ₂ <;> by_cases hjw : j.1 + 1 = ℓ₁ + ℓ₂
            · omega
            · rw [hiw, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx; omega
            · rw [hjw, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
          exact absurd (Fin.ext this) hij }

private lemma codeToShape_len_le {w₁ w₂ : List Bool} {L : ℕ}
    (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L)
    (code : CycleCode) (hmem : code ∈ validCodes w₁ w₂) :
    (codeToShape w₁ w₂ code hmem).len ≤ 2 * L := by
  cases code with
  | type1a r t =>
    dsimp [codeToShape]
    simp only [validCodes, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmem
    rcases hmem with (⟨⟨r', t'⟩, ⟨⟨_, _, ht2⟩, _⟩, heq⟩ | ⟨⟨_, _⟩, _, heq⟩) | h2
    · cases heq; omega
    · cases heq
    · split_ifs at h2
      · simp only [Finset.mem_image] at h2; rcases h2 with ⟨_, _, heq⟩; cases heq
      · simp at h2
  | type1b r t =>
    dsimp [codeToShape]
    simp only [validCodes, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmem
    rcases hmem with (⟨⟨_, _⟩, _, heq⟩ | ⟨⟨r', t'⟩, ⟨⟨_, _, ht2⟩, _⟩, heq⟩) | h2
    · cases heq
    · cases heq; omega
    · split_ifs at h2
      · simp only [Finset.mem_image] at h2; rcases h2 with ⟨_, _, heq⟩; cases heq
      · simp at h2
  | type2 t₁ t₂ =>
    dsimp [codeToShape]
    simp only [validCodes, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmem
    rcases hmem with (⟨⟨_, _⟩, _, heq⟩ | ⟨⟨_, _⟩, _, heq⟩) | h2
    · cases heq
    · cases heq
    · split_ifs at h2
      · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc] at h2
        rcases h2 with ⟨⟨a, b⟩, ⟨⟨_, ha2⟩, ⟨_, hb2⟩⟩, heq⟩
        cases heq; omega
      · simp at h2

/-- A DFA `A` realizes an edge set `E` if every `(u, c, v) ∈ E` satisfies `A c u = v`. -/
private abbrev Realizes {n : ℕ} (A : BinaryDFA n) (E : Finset (LEdge n)) : Prop :=
  ∀ e ∈ E, A e.2.1 e.1 = e.2.2

/-- Every colliding state `y ∈ S(w₁, w₂)` (with `w₁ ≠ w₂`) produces a canonical simple cycle
`(code, z)` realized by `A` whose edges are all traversed along `w₁` or `w₂` from `y`. -/
private lemma exists_canonical_cycle {n : ℕ} (A : BinaryDFA n) {w₁ w₂ : List Bool}
    (hne : w₁ ≠ w₂) {y : Fin n} (hy : y ∈ collSet A w₁ w₂) :
    ∃ (code : CycleCode) (hmem : code ∈ validCodes w₁ w₂)
      (z : Fin (codeToShape w₁ w₂ code hmem).len → Fin n),
      Function.Injective z ∧
      Realizes A (cycleEdges (codeToShape w₁ w₂ code hmem) z) ∧
      (∀ e ∈ cycleEdges (codeToShape w₁ w₂ code hmem) z,
        (∃ t < w₁.length, applyWord A (w₁.take t) y = e.1) ∨
        (∃ t < w₂.length, applyWord A (w₂.take t) y = e.1)) ∧
      (w₂ = [] → ∀ e ∈ cycleEdges (codeToShape w₁ w₂ code hmem) z,
        ∃ t < w₁.length, applyWord A (w₁.take t) y = e.1) := by
  classical
  have hy_eq : applyWord A w₁ y = applyWord A w₂ y := by
    simpa [collSet] using (Finset.mem_filter.mp hy).2
  let x : ℕ → Fin n := fun i => applyWord A (w₁.take i) y
  let yw : ℕ → Fin n := fun i => applyWord A (w₂.take i) y
  by_cases hx_rep : ∃ t ≤ w₁.length, ∃ r < t, x r = x t
  · -- Type 1a: first repetition on walk 1
    let t := Nat.find hx_rep
    have ht : t ≤ w₁.length ∧ ∃ r < t, x r = x t := Nat.find_spec hx_rep
    obtain ⟨r, hrt, hxeq⟩ := ht.2
    have hcode : CycleCode.type1a r t ∈ validCodes w₁ w₂ := by
      simp only [validCodes, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      left; left
      exact ⟨(r, t), ⟨⟨by omega, by omega, ht.1⟩, hrt⟩, rfl⟩
    let s := codeToShape w₁ w₂ (CycleCode.type1a r t) hcode
    have hslen : (codeToShape w₁ w₂ (CycleCode.type1a r t) hcode).len = t - r := rfl
    let z : Fin s.len → Fin n := fun i => x (r + i.1)
    have hz_inj : Function.Injective z := by
      intro i j hij
      by_contra hne_ij
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this hij.symm (Ne.symm hne_ij) (by omega)
      have htj : r + j.1 < t := by have := j.2; dsimp [s] at this; omega
      exact Nat.find_min hx_rep htj ⟨by omega, r + i.1, by omega, hij⟩
    refine ⟨CycleCode.type1a r t, hcode, z, hz_inj, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      have hi_lt : i.1 < t - r := by have := i.2; omega
      dsimp [cycleEdge, s, codeToShape, z, x]
      have hstep := applyWord_take_succ A w₁ (r + i.1) (by omega) y
      by_cases hlast : i.1 + 1 = t - r
      · rw [hlast, Nat.mod_self, add_zero]
        have heq_t : r + i.1 + 1 = t := by omega
        rw [← hstep, heq_t]
        exact hxeq.symm
      · rw [Nat.mod_eq_of_lt (by omega), ← hstep, Nat.add_assoc]
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      have hi_lt : i.1 < t - r := by have := i.2; omega
      left
      refine ⟨r + i.1, by omega, rfl⟩
    · intro _ e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      have hi_lt : i.1 < t - r := by have := i.2; omega
      refine ⟨r + i.1, by omega, rfl⟩
  · by_cases hy_rep : ∃ t ≤ w₂.length, ∃ r < t, yw r = yw t
    · -- Type 1b: first repetition on walk 2 (note: impossible if w₂ = [])
      let t := Nat.find hy_rep
      have ht : t ≤ w₂.length ∧ ∃ r < t, yw r = yw t := Nat.find_spec hy_rep
      obtain ⟨r, hrt, hyeq⟩ := ht.2
      have hcode : CycleCode.type1b r t ∈ validCodes w₁ w₂ := by
        simp only [validCodes, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        left; right
        exact ⟨(r, t), ⟨⟨by omega, by omega, ht.1⟩, hrt⟩, rfl⟩
      let s := codeToShape w₁ w₂ (CycleCode.type1b r t) hcode
      have hslen : (codeToShape w₁ w₂ (CycleCode.type1b r t) hcode).len = t - r := rfl
      let z : Fin s.len → Fin n := fun i => yw (r + i.1)
      have hz_inj : Function.Injective z := by
        intro i j hij
        by_contra hne_ij
        wlog hlt : i.1 < j.1 generalizing i j
        · exact this hij.symm (Ne.symm hne_ij) (by omega)
        have htj : r + j.1 < t := by have := j.2; dsimp [s] at this; omega
        exact Nat.find_min hy_rep htj ⟨by omega, r + i.1, by omega, hij⟩
      refine ⟨CycleCode.type1b r t, hcode, z, hz_inj, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        have hi_lt : i.1 < t - r := by have := i.2; omega
        dsimp [cycleEdge, s, codeToShape, z, yw]
        have hstep := applyWord_take_succ A w₂ (r + i.1) (by omega) y
        by_cases hlast : i.1 + 1 = t - r
        · rw [hlast, Nat.mod_self, add_zero]
          have heq_t : r + i.1 + 1 = t := by omega
          rw [← hstep, heq_t]
          exact hyeq.symm
        · rw [Nat.mod_eq_of_lt (by omega), ← hstep, Nat.add_assoc]
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        have hi_lt : i.1 < t - r := by have := i.2; omega
        right
        refine ⟨r + i.1, by omega, rfl⟩
      · intro hw2_nil
        subst hw2_nil; simp at ht; omega
    · -- Type 2: both walks are simple paths
      push Not at hx_rep hy_rep
      set p := lcpLen w₁ w₂ with hp_def
      have hp1 : p < w₁.length := by
        by_contra hge
        have hp_eq : lcpLen w₁ w₂ = w₁.length := le_antisymm (lcpLen_le_left w₁ w₂) (by omega)
        have hlen_lt : w₁.length < w₂.length := by
          by_contra hle
          have hlen_eq : w₁.length = w₂.length := le_antisymm (by have := lcpLen_le_right w₁ w₂; omega) (by omega)
          have htake := take_lcpLen_eq w₁ w₂
          rw [hp_eq, List.take_length, hlen_eq, List.take_length] at htake
          exact hne htake
        have hxw : x w₁.length = yw w₁.length := by
          dsimp [x, yw]
          have htake := take_lcpLen_eq w₁ w₂
          rw [hp_eq] at htake
          rw [htake]
        have hcol : yw w₁.length = yw w₂.length := by
          rw [← hxw]; simp [x, yw, hy_eq]
        exact hy_rep w₂.length le_rfl w₁.length hlen_lt hcol
      have hp2 : p < w₂.length := by
        by_contra hge
        have hp_eq : lcpLen w₁ w₂ = w₂.length := le_antisymm (lcpLen_le_right w₁ w₂) (by omega)
        have hlen_lt : w₂.length < w₁.length := by
          by_contra hle
          have hlen_eq : w₁.length = w₂.length := le_antisymm (by omega) (by have := lcpLen_le_left w₁ w₂; omega)
          have htake := take_lcpLen_eq w₁ w₂
          rw [hp_eq, ← hlen_eq, List.take_length, hlen_eq, List.take_length] at htake
          exact hne htake
        have hxw : x w₂.length = yw w₂.length := by
          dsimp [x, yw]
          have htake := take_lcpLen_eq w₁ w₂
          rw [hp_eq] at htake
          rw [htake]
        have hcol : x w₂.length = x w₁.length := by
          rw [hxw]; simp [x, yw, hy_eq]
        exact hx_rep w₁.length le_rfl w₂.length hlen_lt hcol
      have hex_hit : ∃ t₁, p < t₁ ∧ t₁ ≤ w₁.length ∧ ∃ t₂, p < t₂ ∧ t₂ ≤ w₂.length ∧ x t₁ = yw t₂ :=
        ⟨w₁.length, hp1, le_rfl, w₂.length, hp2, le_rfl, by simp [x, yw, hy_eq]⟩
      let t₁ := Nat.find hex_hit
      have ht₁ := Nat.find_spec hex_hit
      obtain ⟨t₂, ht2_gt, ht2_le, hxy_meet⟩ := ht₁.2.2
      have hcode : CycleCode.type2 t₁ t₂ ∈ validCodes w₁ w₂ := by
        unfold validCodes
        refine Finset.mem_union_right _ ?_
        rw [if_pos ⟨hp1, hp2⟩]
        exact Finset.mem_image.mpr ⟨(t₁, t₂),
          Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨ht₁.1, ht₁.2.1⟩,
            Finset.mem_Ioc.mpr ⟨ht2_gt, ht2_le⟩⟩, rfl⟩
      let s := codeToShape w₁ w₂ (CycleCode.type2 t₁ t₂) hcode
      let ℓ₁ := t₁ - p
      let ℓ₂ := t₂ - p
      have hslen : (codeToShape w₁ w₂ (CycleCode.type2 t₁ t₂) hcode).len = ℓ₁ + ℓ₂ := rfl
      have hslen_s : s.len = ℓ₁ + ℓ₂ := rfl
      let z : Fin s.len → Fin n := fun i =>
        if i.1 < ℓ₁ then x (p + i.1) else yw (p + (ℓ₁ + ℓ₂ - i.1))
      have hxp_eq : x p = yw p := by
        dsimp [x, yw]; rw [hp_def, take_lcpLen_eq]
      have hz_inj : Function.Injective z := by
        intro i j hij
        have hi_bound : i.1 < ℓ₁ + ℓ₂ := by have := i.2; dsimp [s] at this; omega
        have hj_bound : j.1 < ℓ₁ + ℓ₂ := by have := j.2; dsimp [s] at this; omega
        dsimp [z] at hij
        by_cases hi : i.1 < ℓ₁ <;> by_cases hj : j.1 < ℓ₁
        · simp only [hi, hj, ↓reduceIte] at hij
          by_contra hne_ij
          rcases lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h)) with hlt | hlt
          · exact hx_rep (p + j.1) (by omega) (p + i.1) (by omega) hij
          · exact hx_rep (p + i.1) (by omega) (p + j.1) (by omega) hij.symm
        · simp only [hi, hj, ↓reduceIte] at hij
          by_cases hi0 : i.1 = 0
          · rw [hi0, add_zero, hxp_eq] at hij
            exact absurd hij (hy_rep (p + (ℓ₁ + ℓ₂ - j.1)) (by omega) p (by omega))
          · have hlt_t1 : p + i.1 < t₁ := by omega
            exact absurd ⟨by omega, by omega, p + (ℓ₁ + ℓ₂ - j.1), by omega, by omega, hij⟩
              (Nat.find_min hex_hit hlt_t1)
        · simp only [hi, hj, ↓reduceIte] at hij
          by_cases hj0 : j.1 = 0
          · rw [hj0, add_zero, hxp_eq] at hij
            exact absurd hij.symm (hy_rep (p + (ℓ₁ + ℓ₂ - i.1)) (by omega) p (by omega))
          · have hlt_t1 : p + j.1 < t₁ := by omega
            exact absurd ⟨by omega, by omega, p + (ℓ₁ + ℓ₂ - i.1), by omega, by omega, hij.symm⟩
              (Nat.find_min hex_hit hlt_t1)
        · simp only [hi, hj, ↓reduceIte] at hij
          by_contra hne_ij
          rcases lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h)) with hlt | hlt
          · exact hy_rep (p + (ℓ₁ + ℓ₂ - i.1)) (by omega) (p + (ℓ₁ + ℓ₂ - j.1)) (by omega) hij.symm
          · exact hy_rep (p + (ℓ₁ + ℓ₂ - j.1)) (by omega) (p + (ℓ₁ + ℓ₂ - i.1)) (by omega) hij
      refine ⟨CycleCode.type2 t₁ t₂, hcode, z, hz_inj, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        have hi_bound : i.1 < ℓ₁ + ℓ₂ := by have := i.2; omega
        change A (cycleEdge s z i).2.1 (cycleEdge s z i).1 = (cycleEdge s z i).2.2
        unfold cycleEdge
        by_cases hi : i.1 < ℓ₁
        · have hdir : s.dir i = true := by simp [s, codeToShape, hi, ℓ₁, p]
          have hlbl : s.label i = w₁[p + i.1]'(by omega) := by simp [s, codeToShape, hi, ℓ₁, p]
          simp only [hdir, ↓reduceIte, hlbl]
          have hzi : z i = x (p + i.1) := by simp [z, hi]
          rw [hzi]
          have hstep := applyWord_take_succ A w₁ (p + i.1) (by omega) y
          by_cases hlast : i.1 + 1 = ℓ₁
          · have hmod : (i.1 + 1) % s.len = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hzn : z ⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩ = yw t₂ := by
              simp only [z, hmod]
              rw [if_neg (by omega)]
              congr 1; omega
            rw [hzn, ← hstep]
            have h1 : p + i.1 + 1 = t₁ := by omega
            rw [h1]; exact hxy_meet
          · have hmod : (i.1 + 1) % s.len = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hzn : z ⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩ = x (p + i.1 + 1) := by
              simp only [z, hmod]
              rw [if_pos (by omega), Nat.add_assoc]
            rw [hzn, ← hstep]
        · have hdir : s.dir i = false := by simp [s, codeToShape, hi, ℓ₁, p]
          have hlbl : s.label i = w₂[p + (ℓ₁ + ℓ₂ - 1 - i.1)]'(by omega) := by
            simp [s, codeToShape, hi, ℓ₁, ℓ₂, p]
          simp only [hdir, Bool.false_eq_true, ↓reduceIte, hlbl]
          have hzi : z i = yw (p + (ℓ₁ + ℓ₂ - i.1)) := by simp [z, hi]
          rw [hzi]
          have hstep := applyWord_take_succ A w₂ (p + (ℓ₁ + ℓ₂ - 1 - i.1)) (by omega) y
          by_cases hwrap : i.1 + 1 = ℓ₁ + ℓ₂
          · have hmod : (i.1 + 1) % s.len = 0 := by
              have : i.1 + 1 = s.len := by omega
              rw [this, Nat.mod_self]
            have hzn : z ⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩ = yw p := by
              simp only [z, hmod]
              rw [if_pos (by omega), add_zero, hxp_eq]
            rw [hzn]
            have hidx : p + (ℓ₁ + ℓ₂ - 1 - i.1) = p := by omega
            have hidx1 : p + (ℓ₁ + ℓ₂ - i.1) = p + (ℓ₁ + ℓ₂ - 1 - i.1) + 1 := by omega
            dsimp [yw]
            rw [hidx1, hstep]
            congr 2
            rw [hidx]
          · have hmod : (i.1 + 1) % s.len = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hzn : z ⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩ =
                yw (p + (ℓ₁ + ℓ₂ - 1 - i.1)) := by
              simp only [z, hmod]
              rw [if_neg (by omega)]
              congr 1; omega
            rw [hzn]
            have hidx1 : p + (ℓ₁ + ℓ₂ - i.1) = p + (ℓ₁ + ℓ₂ - 1 - i.1) + 1 := by omega
            rw [hidx1]
            exact hstep.symm
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        have hi_bound : i.1 < ℓ₁ + ℓ₂ := by have := i.2; omega
        change (∃ t < w₁.length, applyWord A (w₁.take t) y = (cycleEdge s z i).1) ∨
               (∃ t < w₂.length, applyWord A (w₂.take t) y = (cycleEdge s z i).1)
        unfold cycleEdge
        by_cases hi : i.1 < ℓ₁
        · have hdir : s.dir i = true := by simp [s, codeToShape, hi, ℓ₁, p]
          simp only [hdir, ↓reduceIte]
          left; refine ⟨p + i.1, by omega, ?_⟩
          simp [z, hi, x]
        · have hdir : s.dir i = false := by simp [s, codeToShape, hi, ℓ₁, p]
          simp only [hdir, Bool.false_eq_true, ↓reduceIte]
          right
          by_cases hwrap : i.1 + 1 = ℓ₁ + ℓ₂
          · have hmod : (i.1 + 1) % s.len = 0 := by
              have : i.1 + 1 = s.len := by omega
              rw [this, Nat.mod_self]
            refine ⟨p, hp2, ?_⟩
            simp only [z, hmod]
            rw [if_pos (by omega), add_zero, hxp_eq]
          · have hmod : (i.1 + 1) % s.len = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            refine ⟨p + (ℓ₁ + ℓ₂ - (i.1 + 1)), by omega, ?_⟩
            simp only [z, hmod]
            rw [if_neg (by omega)]
      · intro hw2_nil; subst hw2_nil; simp at hp2

/-- Total canonical-cycle multigraph `G*(A, w₁, w₂) = ⋃ O` over all canonical cycles
realized by `A` for `(w₁, w₂)`. -/
private noncomputable def canonGraph {n : ℕ} (A : BinaryDFA n) (w₁ w₂ : List Bool) :
    Finset (LEdge n) :=
  open Classical in
  (validCodes w₁ w₂).biUnion (fun code =>
    if hmem : code ∈ validCodes w₁ w₂ then
      (Finset.univ.filter (fun z : Fin (codeToShape w₁ w₂ code hmem).len → Fin n =>
        Function.Injective z ∧ Realizes A (cycleEdges (codeToShape w₁ w₂ code hmem) z))).biUnion
        (fun z => cycleEdges (codeToShape w₁ w₂ code hmem) z)
    else ∅)

/-- Lemma 2.2(1a) (Deterministic Fixed-Point Chord Bound):
`|Fix(δ_u)| ≤ |u| · M*(G*(A, u, ε))`. -/
private lemma card_fixSet_le_cyclomatic {n : ℕ} (A : BinaryDFA n) {u : List Bool}
    (hu : 1 ≤ u.length) :
    (fixSet A u).card ≤ u.length * cyclomatic (canonGraph A u []) := by
  classical
  have hne : u ≠ [] := by intro h; subst h; simp at hu
  obtain ⟨T, hTG, _, hchord, hacyc⟩ := exists_spanning_forest (canonGraph A u [])
  have hmap : ∀ y ∈ fixSet A u, ∃ p ∈ (canonGraph A u [] \ T) ×ˢ Finset.range u.length,
      applyWord A (u.drop p.2) p.1.1 = y := by
    intro y hy
    obtain ⟨code, hmem, z, hz_inj, hreal, _, hnil⟩ := exists_canonical_cycle A hne hy
    have hsubG : cycleEdges (codeToShape u [] code hmem) z ⊆ canonGraph A u [] := by
      intro e he
      unfold canonGraph
      refine Finset.mem_biUnion.mpr ⟨code, hmem, ?_⟩
      rw [dif_pos hmem]
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_inj, hreal⟩, he⟩
    have hnotT := cycleEdges_not_subset_acyclic (codeToShape u [] code hmem) hz_inj hacyc
    rw [Finset.not_subset] at hnotT
    obtain ⟨e, heO, henotT⟩ := hnotT
    obtain ⟨t, ht_lt, ht_eq⟩ := hnil rfl e heO
    refine ⟨(e, t), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hsubG heO, henotT⟩,
      Finset.mem_range.mpr ht_lt⟩, ?_⟩
    rw [← ht_eq, ← applyWord_append, List.take_append_drop]
    have hfix : applyWord A u y = y := by
      simpa [fixSet, collSet] using (Finset.mem_filter.mp hy).2
    exact hfix
  have hsub : fixSet A u ⊆
      ((canonGraph A u [] \ T) ×ˢ Finset.range u.length).image
        (fun p => applyWord A (u.drop p.2) p.1.1) := by
    intro y hy
    obtain ⟨p, hp, hpeq⟩ := hmap y hy
    exact Finset.mem_image.mpr ⟨p, hp, hpeq⟩
  calc (fixSet A u).card
      ≤ (((canonGraph A u [] \ T) ×ˢ Finset.range u.length).image
          (fun p => applyWord A (u.drop p.2) p.1.1)).card := Finset.card_le_card hsub
    _ ≤ ((canonGraph A u [] \ T) ×ˢ Finset.range u.length).card := Finset.card_image_le
    _ = (canonGraph A u [] \ T).card * u.length := by rw [Finset.card_product, Finset.card_range]
    _ = u.length * cyclomatic (canonGraph A u []) := by rw [hchord, mul_comm]

/-- Lemma 2.2(1b) (Deterministic Two-Word Collision Chord Bound):
`|S(w₁, w₂)| ≤ 2 L K · M*(G*(A, w₁, w₂))`. -/
private lemma card_collSet_le_cyclomatic {n L K : ℕ} (A : BinaryDFA n) {w₁ w₂ : List Bool}
    (hne : w₁ ≠ w₂) (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L)
    (hK : ∀ w : List Bool, (w = w₁ ∨ w = w₂) → ∀ t < w.length, ∀ v : Fin n,
      (preimageSet A (w.take t) v).card ≤ K) :
    (collSet A w₁ w₂).card ≤ 2 * L * K * cyclomatic (canonGraph A w₁ w₂) := by
  classical
  obtain ⟨T, hTG, _, hchord, hacyc⟩ := exists_spanning_forest (canonGraph A w₁ w₂)
  let idx := (canonGraph A w₁ w₂ \ T) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range L)
  let bucket : LEdge n × Bool × ℕ → Finset (Fin n) := fun p =>
    let w := if p.2.1 then w₁ else w₂
    if p.2.2 < w.length then preimageSet A (w.take p.2.2) p.1.1 else ∅
  have hsub : collSet A w₁ w₂ ⊆ idx.biUnion bucket := by
    intro y hy
    obtain ⟨code, hmem, z, hz_inj, hreal, htrav, _⟩ := exists_canonical_cycle A hne hy
    have hsubG : cycleEdges (codeToShape w₁ w₂ code hmem) z ⊆ canonGraph A w₁ w₂ := by
      intro e he
      unfold canonGraph
      refine Finset.mem_biUnion.mpr ⟨code, hmem, ?_⟩
      rw [dif_pos hmem]
      exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_inj, hreal⟩, he⟩
    have hnotT := cycleEdges_not_subset_acyclic (codeToShape w₁ w₂ code hmem) hz_inj hacyc
    rw [Finset.not_subset] at hnotT
    obtain ⟨e, heO, henotT⟩ := hnotT
    rcases htrav e heO with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
    · refine Finset.mem_biUnion.mpr ⟨(e, true, t), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hsubG heO, henotT⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (lt_of_lt_of_le ht hw1)⟩⟩
      · simp [bucket, ht, preimageSet, heq]
    · refine Finset.mem_biUnion.mpr ⟨(e, false, t), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hsubG heO, henotT⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (lt_of_lt_of_le ht hw2)⟩⟩
      · simp [bucket, ht, preimageSet, heq]
  have heach : ∀ p ∈ idx, (bucket p).card ≤ K := by
    intro ⟨e, b, t⟩ _
    dsimp [bucket]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with ht
      · exact hK w₂ (Or.inr rfl) t ht e.1
      · simp
    · simp only [↓reduceIte]
      split_ifs with ht
      · exact hK w₁ (Or.inl rfl) t ht e.1
      · simp
  calc (collSet A w₁ w₂).card
      ≤ (idx.biUnion bucket).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ idx, (bucket p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ idx, K := Finset.sum_le_sum heach
    _ = idx.card * K := by simp
    _ = 2 * L * K * cyclomatic (canonGraph A w₁ w₂) := by
        simp only [idx, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_range, hchord]
        ring

/-! ### Cycle Addition: Cyclomatic Increment & Arc Decomposition (Lemma 2.2(2)) -/

private lemma edgeReach_cycleEdges {n : ℕ} (s : CycleShape) (z : Fin s.len → Fin n)
    (i j : Fin s.len) : edgeReach (cycleEdges s z) (z i) (z j) := by
  have hwalk : ∀ k : ℕ, edgeReach (cycleEdges s z) (z i)
      (z ⟨(i.1 + k) % s.len, Nat.mod_lt _ s.len_pos⟩) := by
    intro k
    induction k with
    | zero =>
      have : (⟨(i.1 + 0) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) = i := by
        ext; simp [Nat.mod_eq_of_lt i.2]
      rw [this]; exact edgeReach_refl _ _
    | succ k ih =>
      let cur : Fin s.len := ⟨(i.1 + k) % s.len, Nat.mod_lt _ s.len_pos⟩
      have hstep := cycleEdge_reach_step s z (cycleEdges s z) cur
        (Finset.mem_image.mpr ⟨cur, Finset.mem_univ _, rfl⟩)
      have hmod : (cur.1 + 1) % s.len = (i.1 + (k + 1)) % s.len := by
        dsimp [cur]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hstep' : edgeReach (cycleEdges s z) (z cur)
          (z ⟨(i.1 + (k + 1)) % s.len, Nat.mod_lt _ s.len_pos⟩) := by
        convert hstep using 2; ext; exact hmod.symm
      exact edgeReach_trans ih hstep'
  let k := (j.1 + s.len - i.1) % s.len
  have hk : (i.1 + k) % s.len = j.1 := by
    dsimp [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i.1 + (j.1 + s.len - i.1) = j.1 + s.len := by have := i.2; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hfin : (⟨(i.1 + k) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) = j := Fin.ext hk
  rw [← hfin]
  exact hwalk k

private lemma edgeReach_mem_edgeVerts {n : ℕ} {E : Finset (LEdge n)} {u v : Fin n}
    (hu : u ∈ edgeVerts E) (hr : edgeReach E u v) : v ∈ edgeVerts E := by
  have hiff : ∀ x y, edgeReach E x y → (x ∈ edgeVerts E ↔ y ∈ edgeVerts E) := by
    intro x y hxy
    induction hxy with
    | rel a b hab => rcases hab with ⟨c, hc⟩; exact ⟨fun _ => mem_edgeVerts_snd hc, fun _ => mem_edgeVerts_fst hc⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hiff u v hr).mp hu

private lemma edgeReach_union_disjoint {n : ℕ} {E₁ E₂ : Finset (LEdge n)}
    (hdisj : Disjoint (edgeVerts E₁) (edgeVerts E₂)) {u v : Fin n}
    (hu : u ∈ edgeVerts E₁) (hr : edgeReach (E₁ ∪ E₂) u v) :
    edgeReach E₁ u v ∧ v ∈ edgeVerts E₁ := by
  induction hr with
  | rel a b hab =>
    rcases hab with ⟨c, hc⟩
    rcases Finset.mem_union.mp hc with h1 | h2
    · exact ⟨Relation.EqvGen.rel a b ⟨c, h1⟩, mem_edgeVerts_snd h1⟩
    · exact absurd (mem_edgeVerts_fst h2) (Finset.disjoint_left.mp hdisj hu)
  | refl a => exact ⟨edgeReach_refl E₁ a, hu⟩
  | symm a b hab ih =>
    -- Prove symmetrically: edgeReach (E₁ ∪ E₂) preserves membership in edgeVerts E₁
    have hpres : ∀ x y, edgeReach (E₁ ∪ E₂) x y →
        (x ∈ edgeVerts E₁ ↔ y ∈ edgeVerts E₁) ∧
        (x ∈ edgeVerts E₁ → edgeReach E₁ x y) := by
      intro x y hxy
      induction hxy with
      | rel p q hpq =>
        rcases hpq with ⟨c, hc⟩
        rcases Finset.mem_union.mp hc with h1 | h2
        · exact ⟨⟨fun _ => mem_edgeVerts_snd h1, fun _ => mem_edgeVerts_fst h1⟩,
                 fun _ => Relation.EqvGen.rel p q ⟨c, h1⟩⟩
        · exact ⟨⟨fun hp => absurd (mem_edgeVerts_fst h2) (Finset.disjoint_left.mp hdisj hp),
                  fun hq => absurd (mem_edgeVerts_snd h2) (Finset.disjoint_left.mp hdisj hq)⟩,
                 fun hp => absurd (mem_edgeVerts_fst h2) (Finset.disjoint_left.mp hdisj hp)⟩
      | refl p => exact ⟨Iff.rfl, fun _ => edgeReach_refl E₁ p⟩
      | symm p q _ ih' =>
        exact ⟨ih'.1.symm, fun hq => edgeReach_symm (ih'.2 (ih'.1.mpr hq))⟩
      | trans p q r _ _ ih1 ih2 =>
        exact ⟨ih1.1.trans ih2.1, fun hp => edgeReach_trans (ih1.2 hp) (ih2.2 (ih1.1.mp hp))⟩
    have h := hpres a b hab
    exact ⟨edgeReach_symm (h.2 (h.1.mpr hu)), h.1.mpr hu⟩
  | trans a b c _ _ ih1 ih2 =>
    have ⟨r1, hb⟩ := ih1 hu
    have ⟨r2, hc⟩ := ih2 hb
    exact ⟨edgeReach_trans r1 r2, hc⟩

/-- Adding a vertex-disjoint simple cycle increases `cyclomatic` by exactly `1`. -/
private lemma cyclomatic_union_cycle_disjoint {n : ℕ} (H : Finset (LEdge n))
    (s : CycleShape) {z : Fin s.len → Fin n} (hz : Function.Injective z)
    (hdisj : Disjoint (edgeVerts (cycleEdges s z)) (edgeVerts H)) :
    cyclomatic (H ∪ cycleEdges s z) = cyclomatic H + 1 := by
  classical
  set O := cycleEdges s z
  have hdisjE : Disjoint H O := by
    rw [Finset.disjoint_left]
    intro e heH heO
    exact Finset.disjoint_left.mp hdisj (mem_edgeVerts_fst heO) (mem_edgeVerts_fst heH)
  have hcardE : (H ∪ O).card = H.card + s.len := by
    rw [Finset.card_union_of_disjoint hdisjE, card_cycleEdges s hz]
  have hcardV : (edgeVerts (H ∪ O)).card = (edgeVerts H).card + s.len := by
    rw [edgeVerts_union, Finset.card_union_of_disjoint hdisj.symm,
        edgeVerts_cycleEdges, Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
  have hcc : cc (H ∪ O) = cc H + 1 := by
    unfold cc ccOn
    have hcompH : ∀ u ∈ edgeVerts H, compOf (edgeVerts (H ∪ O)) (H ∪ O) u = compOf (edgeVerts H) H u := by
      intro u hu
      ext w
      simp only [compOf, Finset.mem_filter]
      constructor
      · rintro ⟨_, hr⟩
        have ⟨hrH, hwH⟩ := edgeReach_union_disjoint hdisj.symm hu hr
        exact ⟨hwH, hrH⟩
      · rintro ⟨hwH, hrH⟩
        exact ⟨edgeVerts_mono Finset.subset_union_left hwH,
               edgeReach_mono Finset.subset_union_left hrH⟩
    have hcompO : ∀ v ∈ edgeVerts O, compOf (edgeVerts (H ∪ O)) (H ∪ O) v = edgeVerts O := by
      intro v hv
      ext w
      simp only [compOf, Finset.mem_filter]
      constructor
      · rintro ⟨_, hr⟩
        have hr' : edgeReach (O ∪ H) v w := by rwa [Finset.union_comm]
        exact (edgeReach_union_disjoint hdisj hv hr').2
      · intro hw
        refine ⟨edgeVerts_mono Finset.subset_union_right hw, ?_⟩
        rw [edgeVerts_cycleEdges] at hv hw
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
        exact edgeReach_mono Finset.subset_union_right (edgeReach_cycleEdges s z i j)
    have himg : (edgeVerts (H ∪ O)).image (compOf (edgeVerts (H ∪ O)) (H ∪ O)) =
        insert (edgeVerts O) ((edgeVerts H).image (compOf (edgeVerts H) H)) := by
      ext C
      simp only [Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [edgeVerts_union] at hx
        rcases Finset.mem_union.mp hx with hu | hv
        · right; exact ⟨x, hu, (hcompH x hu).symm⟩
        · left; exact hcompO x hv
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · have hv : z ⟨0, s.len_pos⟩ ∈ edgeVerts O := by
            rw [edgeVerts_cycleEdges]; exact Finset.mem_image.mpr ⟨⟨0, s.len_pos⟩, Finset.mem_univ _, rfl⟩
          exact ⟨z ⟨0, s.len_pos⟩, edgeVerts_mono Finset.subset_union_right hv, hcompO _ hv⟩
        · exact ⟨u, edgeVerts_mono Finset.subset_union_left hu, hcompH u hu⟩
    have hnotmem : edgeVerts O ∉ (edgeVerts H).image (compOf (edgeVerts H) H) := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨u, hu, huO⟩
      have hu_in : u ∈ edgeVerts O := by
        rw [← huO]; simp [compOf, hu, edgeReach_refl]
      exact Finset.disjoint_left.mp hdisj hu_in hu
    rw [himg, Finset.card_insert_of_notMem hnotmem]
  have hleH := card_edgeVerts_le_add_cc H
  unfold cyclomatic
  omega

/-- Arc start indices of a touching cycle `(s, z)` against `H`:
positions `i : Fin s.len` with `z i ∈ edgeVerts H` and `cycleEdge s z i ∉ H`. -/
private noncomputable def arcStarts {n : ℕ} (H : Finset (LEdge n)) (s : CycleShape)
    (z : Fin s.len → Fin n) : Finset (Fin s.len) :=
  open Classical in
  Finset.univ.filter (fun i : Fin s.len => z i ∈ edgeVerts H ∧ cycleEdge s z i ∉ H)

/-- Length `j ∈ {1, ..., s.len}` of the arc starting at `i` until the next hit of `edgeVerts H`. -/
private noncomputable def arcLen {n : ℕ} (H : Finset (LEdge n)) (s : CycleShape)
    (z : Fin s.len → Fin n) (i : Fin s.len) : ℕ :=
  open Classical in
  if h : ∃ j : ℕ, 1 ≤ j ∧ j ≤ s.len ∧
      z ⟨(i.1 + j) % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H
  then Nat.find h
  else 1

private lemma arcLen_spec {n : ℕ} (H : Finset (LEdge n)) (s : CycleShape)
    (z : Fin s.len → Fin n) {i : Fin s.len} (hi : z i ∈ edgeVerts H) :
    1 ≤ arcLen H s z i ∧ arcLen H s z i ≤ s.len ∧
    z ⟨(i.1 + arcLen H s z i) % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H ∧
    ∀ r : ℕ, 1 ≤ r → r < arcLen H s z i →
      z ⟨(i.1 + r) % s.len, Nat.mod_lt _ s.len_pos⟩ ∉ edgeVerts H := by
  classical
  have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ s.len ∧
      z ⟨(i.1 + j) % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H := by
    refine ⟨s.len, s.len_pos, le_rfl, ?_⟩
    have hfin : (⟨(i.1 + s.len) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) = i := by
      ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    rwa [hfin]
  have hdef : arcLen H s z i = Nat.find hex := by unfold arcLen; rw [dif_pos hex]
  rw [hdef]
  have hsp := Nat.find_spec hex
  refine ⟨hsp.1, hsp.2.1, hsp.2.2, fun r hr1 hrlt hmem => ?_⟩
  exact Nat.find_min hex hrlt ⟨hr1, le_trans (le_of_lt hrlt) hsp.2.1, hmem⟩

/-- Edge set of the single arc starting at `i` of length `arcLen H s z i`. -/
private noncomputable def arcEdges {n : ℕ} (H : Finset (LEdge n)) (s : CycleShape)
    (z : Fin s.len → Fin n) (i : Fin s.len) : Finset (LEdge n) :=
  (Finset.range (arcLen H s z i)).image (fun r =>
    cycleEdge s z ⟨(i.1 + r) % s.len, Nat.mod_lt _ s.len_pos⟩)

/-- Internal vertices of the arc starting at `i`. -/
private noncomputable def arcInternVerts {n : ℕ} (H : Finset (LEdge n)) (s : CycleShape)
    (z : Fin s.len → Fin n) (i : Fin s.len) : Finset (Fin n) :=
  (Finset.Ioo 0 (arcLen H s z i)).image (fun r =>
    z ⟨(i.1 + r) % s.len, Nat.mod_lt _ s.len_pos⟩)

/-- Touching cycle decomposition: when `O = cycleEdges s z` touches `H` and `O ⊄ H`,
`O \ H` partitions into `m = (arcStarts H s z).card ≥ 1` internally disjoint arcs,
with `cyclomatic H + 1 ≤ cyclomatic (H ∪ O) ≤ cyclomatic H + m`. -/
private lemma touching_cycle_decomp {n : ℕ} (H : Finset (LEdge n))
    (s : CycleShape) {z : Fin s.len → Fin n} (hz : Function.Injective z)
    (hnot : ¬ cycleEdges s z ⊆ H)
    (htouch : ¬ Disjoint (edgeVerts (cycleEdges s z)) (edgeVerts H)) :
    let A := arcStarts H s z
    1 ≤ A.card ∧
    cycleEdges s z \ H = A.biUnion (arcEdges H s z) ∧
    (cycleEdges s z \ H).card = ∑ i ∈ A, arcLen H s z i ∧
    cyclomatic H + 1 ≤ cyclomatic (H ∪ cycleEdges s z) ∧
    cyclomatic (H ∪ cycleEdges s z) ≤ cyclomatic H + A.card := by
  classical
  set O := cycleEdges s z
  set A := arcStarts H s z
  -- Find a vertex in V(O) ∩ V(H)
  have hex_hit : ∃ i₀ : Fin s.len, z i₀ ∈ edgeVerts H := by
    rw [Finset.not_disjoint_iff] at htouch
    rcases htouch with ⟨v, hvO, hvH⟩
    rw [edgeVerts_cycleEdges] at hvO
    rcases Finset.mem_image.mp hvO with ⟨i₀, _, rfl⟩
    exact ⟨i₀, hvH⟩
  obtain ⟨i₀, hi₀⟩ := hex_hit
  -- For any a : Fin s.len with cycleEdge s z a ∉ H, walking backward finds its unique arcStart
  have hback : ∀ a : Fin s.len, cycleEdge s z a ∉ H →
      ∃ i ∈ A, ∃ r < arcLen H s z i, (i.1 + r) % s.len = a.1 := by
    intro a ha
    have hex_d : ∃ d : ℕ, d < s.len ∧
        z ⟨(a.1 + s.len - d) % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H := by
      let d := (a.1 + s.len - i₀.1) % s.len
      refine ⟨d, Nat.mod_lt _ s.len_pos, ?_⟩
      have heq : (a.1 + s.len - d) % s.len = i₀.1 := by
        have hlt_a : a.1 < s.len := a.2
        have hlt_i : i₀.1 < s.len := i₀.2
        by_cases hle : i₀.1 ≤ a.1
        · have hd : d = a.1 - i₀.1 := by
            dsimp [d]
            have : a.1 + s.len - i₀.1 = (a.1 - i₀.1) + s.len := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd]
          have : a.1 + s.len - (a.1 - i₀.1) = i₀.1 + s.len := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_i]
        · have hd : d = a.1 + s.len - i₀.1 := by
            dsimp [d]; exact Nat.mod_eq_of_lt (by omega)
          rw [hd]
          have : a.1 + s.len - (a.1 + s.len - i₀.1) = i₀.1 := by omega
          rw [this, Nat.mod_eq_of_lt hlt_i]
      have hfin : (⟨(a.1 + s.len - d) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) = i₀ :=
        Fin.ext heq
      rwa [hfin]
    let d := Nat.find hex_d
    have hd := Nat.find_spec hex_d
    let i : Fin s.len := ⟨(a.1 + s.len - d) % s.len, Nat.mod_lt _ s.len_pos⟩
    have hid : (i.1 + d) % s.len = a.1 := by
      dsimp [i]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a.1 + s.len - d + d = a.1 + s.len := by have := hd.1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
    have hi_notH : cycleEdge s z i ∉ H := by
      by_cases hd0 : d = 0
      · have hia : i = a := by
          ext; dsimp [i]; rw [hd0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
        rwa [hia]
      · intro hmem
        have hnext_mem : z ⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H := by
          unfold cycleEdge at hmem
          cases hdir : s.dir i
          · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hmem
            exact mem_edgeVerts_fst hmem
          · simp only [hdir, ↓reduceIte] at hmem
            exact mem_edgeVerts_snd hmem
        have hmod1 : (i.1 + 1) % s.len = (a.1 + s.len - (d - 1)) % s.len := by
          dsimp [i]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; have := hd.1; omega
        have hmem' : z ⟨(a.1 + s.len - (d - 1)) % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H := by
          convert hnext_mem using 2; ext; exact hmod1.symm
        exact Nat.find_min hex_d (by omega : d - 1 < d) ⟨by omega, hmem'⟩
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.2, hi_notH⟩
    have hi_memH : z i ∈ edgeVerts H := hd.2
    have hd_lt : d < arcLen H s z i := by
      have hsp := arcLen_spec H s z hi_memH
      by_contra hge
      have hle : arcLen H s z i ≤ d := by omega
      let d' := d - arcLen H s z i
      have hd'_lt : d' < d := by omega
      have hsub_eq : a.1 + s.len - (d - arcLen H s z i) = a.1 + s.len - d + arcLen H s z i := by
        have := hd.1; omega
      have hmod' : (a.1 + s.len - d') % s.len = (i.1 + arcLen H s z i) % s.len := by
        dsimp [d']
        rw [hsub_eq]
        dsimp [i]
        symm
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hmem' : z ⟨(a.1 + s.len - d') % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H := by
        convert hsp.2.2.1 using 2; ext; exact hmod'
      exact Nat.find_min hex_d hd'_lt ⟨by omega, hmem'⟩
    exact ⟨i, hiA, d, hd_lt, hid⟩
  -- Part 1: 1 ≤ A.card
  have hA_pos : 1 ≤ A.card := by
    rw [Finset.not_subset] at hnot
    obtain ⟨e, heO, henotH⟩ := hnot
    rcases Finset.mem_image.mp heO with ⟨a, _, rfl⟩
    obtain ⟨i, hiA, _⟩ := hback a henotH
    exact Finset.one_le_card.mpr ⟨i, hiA⟩
  -- Part 2: O \ H = A.biUnion (arcEdges H s z)
  have hOH_eq : O \ H = A.biUnion (arcEdges H s z) := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_sdiff.mp he with ⟨heO, henotH⟩
      rcases Finset.mem_image.mp heO with ⟨a, _, rfl⟩
      obtain ⟨i, hiA, r, hr, hmod⟩ := hback a henotH
      refine Finset.mem_biUnion.mpr ⟨i, hiA, Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, ?_⟩⟩
      congr 1; ext; exact hmod
    · intro he
      rcases Finset.mem_biUnion.mp he with ⟨i, hiA, he_arc⟩
      rcases Finset.mem_image.mp he_arc with ⟨r, hr, rfl⟩
      have hr_lt : r < arcLen H s z i := Finset.mem_range.mp hr
      have hiH : z i ∈ edgeVerts H := (Finset.mem_filter.mp hiA).2.1
      have hi_notH : cycleEdge s z i ∉ H := (Finset.mem_filter.mp hiA).2.2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
      by_cases hr0 : r = 0
      · have hfin : (⟨(i.1 + r) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) = i := by
          ext; simp [hr0, Nat.mod_eq_of_lt i.2]
        rwa [hfin]
      · intro hmem
        have hsp := arcLen_spec H s z hiH
        have hnotV := hsp.2.2.2 r (by omega) hr_lt
        apply hnotV
        unfold cycleEdge at hmem
        cases hdir : s.dir ⟨(i.1 + r) % s.len, Nat.mod_lt _ s.len_pos⟩
        · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hmem
          exact mem_edgeVerts_snd hmem
        · simp only [hdir, ↓reduceIte] at hmem
          exact mem_edgeVerts_fst hmem
  -- Pairwise disjointness of arcEdges over A
  have harc_disj : Set.PairwiseDisjoint (A : Set (Fin s.len)) (arcEdges H s z) := by
    intro i₁ hi₁ i₂ hi₂ hne
    show Disjoint (arcEdges H s z i₁) (arcEdges H s z i₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨r₂, hr₂, heq⟩
    have hr₁_lt : r₁ < arcLen H s z i₁ := Finset.mem_range.mp hr₁
    have hr₂_lt : r₂ < arcLen H s z i₂ := Finset.mem_range.mp hr₂
    have hidx : (i₁.1 + r₁) % s.len = (i₂.1 + r₂) % s.len :=
      congr_arg Fin.val (cycleEdge_injective s hz heq).symm
    have hsp₁ := arcLen_spec H s z (Finset.mem_filter.mp hi₁).2.1
    have hsp₂ := arcLen_spec H s z (Finset.mem_filter.mp hi₂).2.1
    have hcancel : ∀ x y r : ℕ, r < s.len → (x + r) % s.len = (y + r) % s.len → x % s.len = y % s.len := by
      intro x y r hr hxy
      have h2 : (x + r + (s.len - r)) % s.len = (y + r + (s.len - r)) % s.len := by
        rw [Nat.add_mod, hxy, ← Nat.add_mod]
      have h3 : ∀ z : ℕ, (z + r + (s.len - r)) % s.len = z % s.len := fun z => by
        rw [show z + r + (s.len - r) = z + s.len by omega, Nat.add_mod_right]
      rwa [h3, h3] at h2
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have hmod : (i₂.1 + (r₂ - r₁)) % s.len = i₁.1 := by
        have h1 : (i₁.1 + r₁) % s.len = (i₂.1 + (r₂ - r₁) + r₁) % s.len := by
          rw [hidx]; congr 1; omega
        have h2 := hcancel i₁.1 (i₂.1 + (r₂ - r₁)) r₁ (lt_of_lt_of_le hr₁_lt hsp₁.2.1) h1
        rw [Nat.mod_eq_of_lt i₁.2] at h2
        exact h2.symm
      have hmem : z ⟨(i₂.1 + (r₂ - r₁)) % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H := by
        have hfin : (⟨(i₂.1 + (r₂ - r₁)) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) = i₁ :=
          Fin.ext hmod
        rw [hfin]; exact (Finset.mem_filter.mp hi₁).2.1
      exact hsp₂.2.2.2 (r₂ - r₁) (by omega) (by omega) hmem
    · have hmod : i₁.1 = i₂.1 := by
        have h2 := hcancel i₁.1 i₂.1 r₁ (lt_of_lt_of_le hr₁_lt hsp₁.2.1) hidx
        rwa [Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at h2
      exact hne (Fin.ext hmod)
    · have hmod : (i₁.1 + (r₁ - r₂)) % s.len = i₂.1 := by
        have h1 : (i₂.1 + r₂) % s.len = (i₁.1 + (r₁ - r₂) + r₂) % s.len := by
          rw [← hidx]; congr 1; omega
        have h2 := hcancel i₂.1 (i₁.1 + (r₁ - r₂)) r₂ (lt_of_lt_of_le hr₂_lt hsp₂.2.1) h1
        rw [Nat.mod_eq_of_lt i₂.2] at h2
        exact h2.symm
      have hmem : z ⟨(i₁.1 + (r₁ - r₂)) % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H := by
        have hfin : (⟨(i₁.1 + (r₁ - r₂)) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) = i₂ :=
          Fin.ext hmod
        rw [hfin]; exact (Finset.mem_filter.mp hi₂).2.1
      exact hsp₁.2.2.2 (r₁ - r₂) (by omega) (by omega) hmem
  -- Card of each arcEdges i is arcLen H s z i
  have harc_card : ∀ i ∈ A, (arcEdges H s z i).card = arcLen H s z i := by
    intro i hi
    have hsp := arcLen_spec H s z (Finset.mem_filter.mp hi).2.1
    unfold arcEdges
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq
    have hr₁_lt : r₁ < arcLen H s z i := Finset.mem_range.mp (Finset.mem_coe.mp hr₁)
    have hr₂_lt : r₂ < arcLen H s z i := Finset.mem_range.mp (Finset.mem_coe.mp hr₂)
    have hidx : (i.1 + r₁) % s.len = (i.1 + r₂) % s.len :=
      congr_arg Fin.val (cycleEdge_injective s hz heq)
    have hlt1 : r₁ < s.len := lt_of_lt_of_le hr₁_lt hsp.2.1
    have hlt2 : r₂ < s.len := lt_of_lt_of_le hr₂_lt hsp.2.1
    have hi2 := i.2
    by_cases h1 : i.1 + r₁ < s.len <;> by_cases h2 : i.1 + r₂ < s.len
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hidx; omega
    · rw [Nat.mod_eq_of_lt h1, show (i.1 + r₂) % s.len = i.1 + r₂ - s.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hidx
      omega
    · rw [Nat.mod_eq_of_lt h2, show (i.1 + r₁) % s.len = i.1 + r₁ - s.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hidx
      omega
    · rw [show (i.1 + r₁) % s.len = i.1 + r₁ - s.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
          show (i.1 + r₂) % s.len = i.1 + r₂ - s.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hidx
      omega
  -- Part 3: (O \ H).card = ∑ i ∈ A, arcLen H s z i
  have hOH_card : (O \ H).card = ∑ i ∈ A, arcLen H s z i := by
    rw [hOH_eq, Finset.card_biUnion harc_disj]
    exact Finset.sum_congr rfl harc_card
  -- Now relate |V(O) \ V(H)| = |O \ H| - |A|
  have hV_eq : edgeVerts O \ edgeVerts H = A.biUnion (arcInternVerts H s z) := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvO, hvnotH⟩
      rw [edgeVerts_cycleEdges] at hvO
      rcases Finset.mem_image.mp hvO with ⟨a, _, rfl⟩
      have ha_notH : cycleEdge s z a ∉ H := by
        intro hmem
        apply hvnotH
        unfold cycleEdge at hmem
        cases hdir : s.dir a
        · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hmem; exact mem_edgeVerts_snd hmem
        · simp only [hdir, ↓reduceIte] at hmem; exact mem_edgeVerts_fst hmem
      obtain ⟨i, hiA, r, hr, hmod⟩ := hback a ha_notH
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        have hia : i = a := by ext; rw [← hmod, hr0, add_zero, Nat.mod_eq_of_lt i.2]
        rw [← hia] at hvnotH
        exact hvnotH (Finset.mem_filter.mp hiA).2.1
      refine Finset.mem_biUnion.mpr ⟨i, hiA,
        Finset.mem_image.mpr ⟨r, Finset.mem_Ioo.mpr ⟨hr_pos, hr⟩, ?_⟩⟩
      congr 1; ext; exact hmod
    · intro hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, hiA, hv_arc⟩
      rcases Finset.mem_image.mp hv_arc with ⟨r, hr, rfl⟩
      rcases Finset.mem_Ioo.mp hr with ⟨hr0, hr_lt⟩
      have hsp := arcLen_spec H s z (Finset.mem_filter.mp hiA).2.1
      refine Finset.mem_sdiff.mpr ⟨?_, hsp.2.2.2 r hr0 hr_lt⟩
      rw [edgeVerts_cycleEdges]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hV_disj : Set.PairwiseDisjoint (A : Set (Fin s.len)) (arcInternVerts H s z) := by
    intro i₁ hi₁ i₂ hi₂ hne
    show Disjoint (arcInternVerts H s z i₁) (arcInternVerts H s z i₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨r₂, hr₂, heq⟩
    have hfin : (⟨(i₁.1 + r₁) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) =
                ⟨(i₂.1 + r₂) % s.len, Nat.mod_lt _ s.len_pos⟩ := hz heq.symm
    have hdisj_e : Disjoint (arcEdges H s z i₁) (arcEdges H s z i₂) := harc_disj hi₁ hi₂ hne
    rw [Finset.disjoint_left] at hdisj_e
    have hr₁_lt : r₁ < arcLen H s z i₁ := (Finset.mem_Ioo.mp hr₁).2
    have hr₂_lt : r₂ < arcLen H s z i₂ := (Finset.mem_Ioo.mp hr₂).2
    apply hdisj_e (Finset.mem_image.mpr ⟨r₁, Finset.mem_range.mpr hr₁_lt, rfl⟩)
    refine Finset.mem_image.mpr ⟨r₂, Finset.mem_range.mpr hr₂_lt, ?_⟩
    rw [hfin]
  have hV_card_each : ∀ i ∈ A, (arcInternVerts H s z i).card = arcLen H s z i - 1 := by
    intro i hi
    have hsp := arcLen_spec H s z (Finset.mem_filter.mp hi).2.1
    unfold arcInternVerts
    rw [Finset.card_image_of_injOn, Nat.card_Ioo]
    · simp
    intro r₁ hr₁ r₂ hr₂ heq
    have hfin : (⟨(i.1 + r₁) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) =
                ⟨(i.1 + r₂) % s.len, Nat.mod_lt _ s.len_pos⟩ := hz heq
    have hidx : (i.1 + r₁) % s.len = (i.1 + r₂) % s.len := congr_arg Fin.val hfin
    have hr₁_lt : r₁ < s.len := lt_of_lt_of_le (Finset.mem_Ioo.mp (Finset.mem_coe.mp hr₁)).2 hsp.2.1
    have hr₂_lt : r₂ < s.len := lt_of_lt_of_le (Finset.mem_Ioo.mp (Finset.mem_coe.mp hr₂)).2 hsp.2.1
    have hi2 := i.2
    by_cases h1 : i.1 + r₁ < s.len <;> by_cases h2 : i.1 + r₂ < s.len
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hidx; omega
    · rw [Nat.mod_eq_of_lt h1, show (i.1 + r₂) % s.len = i.1 + r₂ - s.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hidx
      omega
    · rw [Nat.mod_eq_of_lt h2, show (i.1 + r₁) % s.len = i.1 + r₁ - s.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hidx
      omega
    · rw [show (i.1 + r₁) % s.len = i.1 + r₁ - s.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
          show (i.1 + r₂) % s.len = i.1 + r₂ - s.len by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hidx
      omega
  have hV_diff_card : (edgeVerts O \ edgeVerts H).card + A.card = (O \ H).card := by
    rw [hV_eq, Finset.card_biUnion hV_disj, hOH_card]
    rw [Finset.sum_congr rfl hV_card_each]
    have hsum : ∑ i ∈ A, (arcLen H s z i - 1) + ∑ _i ∈ A, 1 = ∑ i ∈ A, arcLen H s z i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hsp := arcLen_spec H s z (Finset.mem_filter.mp hi).2.1
      omega
    simpa using hsum
  -- Now bound cc(H ∪ O): let hitComps be the components of H intersecting V(O)
  let hitComps := (edgeVerts H ∩ edgeVerts O).image (compOf (edgeVerts H) H)
  have hhit_pos : 1 ≤ hitComps.card := by
    refine Finset.one_le_card.mpr ⟨compOf (edgeVerts H) H (z i₀),
      Finset.mem_image.mpr ⟨z i₀, Finset.mem_inter.mpr ⟨hi₀, by
        rw [edgeVerts_cycleEdges]; exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩, rfl⟩⟩
  -- Every vertex in O is connected in H ∪ O to z i₀
  have hreach_O_to_i0 : ∀ v ∈ edgeVerts O, edgeReach (H ∪ O) v (z i₀) := by
    intro v hv
    rw [edgeVerts_cycleEdges] at hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact edgeReach_mono Finset.subset_union_right (edgeReach_cycleEdges s z j i₀)
  -- Characterize edgeReach (H ∪ O) x y: either edgeReach H x y, or both reach z i₀ in H ∪ O
  have hreach_union : ∀ x y : Fin n, edgeReach (H ∪ O) x y ↔
      edgeReach H x y ∨
      ((x ∈ edgeVerts O ∨ ∃ w ∈ edgeVerts O, edgeReach H x w) ∧
       (y ∈ edgeVerts O ∨ ∃ w ∈ edgeVerts O, edgeReach H y w)) := by
    intro x y
    constructor
    · intro h
      induction h with
      | rel a b hab =>
        rcases hab with ⟨c, hc⟩
        rcases Finset.mem_union.mp hc with h1 | h2
        · left; exact Relation.EqvGen.rel a b ⟨c, h1⟩
        · right; exact ⟨Or.inl (mem_edgeVerts_fst h2), Or.inl (mem_edgeVerts_snd h2)⟩
      | refl a => left; exact edgeReach_refl H a
      | symm a b _ ih =>
        rcases ih with h1 | ⟨h1, h2⟩
        · left; exact edgeReach_symm h1
        · right; exact ⟨h2, h1⟩
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with h1 | ⟨ha, hb⟩ <;> rcases ih2 with h2 | ⟨hb', hc⟩
        · left; exact edgeReach_trans h1 h2
        · right
          refine ⟨?_, hc⟩
          rcases hb' with hbO | ⟨w, hwO, hbw⟩
          · right; exact ⟨b, hbO, h1⟩
          · right; exact ⟨w, hwO, edgeReach_trans h1 hbw⟩
        · right
          refine ⟨ha, ?_⟩
          rcases hb with hbO | ⟨w, hwO, hbw⟩
          · right; exact ⟨b, hbO, edgeReach_symm h2⟩
          · right; exact ⟨w, hwO, edgeReach_trans (edgeReach_symm h2) hbw⟩
        · right; exact ⟨ha, hc⟩
    · rintro (h | ⟨hx, hy⟩)
      · exact edgeReach_mono Finset.subset_union_left h
      · have hxi : edgeReach (H ∪ O) x (z i₀) := by
          rcases hx with hxO | ⟨w, hwO, hxw⟩
          · exact hreach_O_to_i0 x hxO
          · exact edgeReach_trans (edgeReach_mono Finset.subset_union_left hxw) (hreach_O_to_i0 w hwO)
        have hyi : edgeReach (H ∪ O) y (z i₀) := by
          rcases hy with hyO | ⟨w, hwO, hyw⟩
          · exact hreach_O_to_i0 y hyO
          · exact edgeReach_trans (edgeReach_mono Finset.subset_union_left hyw) (hreach_O_to_i0 w hwO)
        exact edgeReach_trans hxi (edgeReach_symm hyi)
  -- Wait: fix the trans case in hreach_union cleanly! Let's prove cc(H ∪ O) + hitComps.card - 1 = cc H
  have hcc_rel : cc (H ∪ O) + (hitComps.card - 1) = cc H := by
    let merged := compOf (edgeVerts (H ∪ O)) (H ∪ O) (z i₀)
    have hhit_sub : hitComps ⊆ (edgeVerts H).image (compOf (edgeVerts H) H) := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨w, hw, rfl⟩
      exact Finset.mem_image.mpr ⟨w, (Finset.mem_inter.mp hw).1, rfl⟩
    have himg : (edgeVerts (H ∪ O)).image (compOf (edgeVerts (H ∪ O)) (H ∪ O)) =
        insert merged (((edgeVerts H).image (compOf (edgeVerts H) H)) \ hitComps) := by
      ext C
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxm : edgeReach (H ∪ O) x (z i₀)
        · left
          ext y; simp only [merged, compOf, Finset.mem_filter]
          exact ⟨fun ⟨hy, hr⟩ => ⟨hy, edgeReach_trans (edgeReach_symm hxm) hr⟩,
                 fun ⟨hy, hr⟩ => ⟨hy, edgeReach_trans hxm hr⟩⟩
        · right
          have hxH : x ∈ edgeVerts H := by
            rw [edgeVerts_union] at hx
            rcases Finset.mem_union.mp hx with hxH | hxO
            · exact hxH
            · exact absurd (hreach_O_to_i0 x hxO) hxm
          have hceq : compOf (edgeVerts (H ∪ O)) (H ∪ O) x = compOf (edgeVerts H) H x := by
            ext y; simp only [compOf, Finset.mem_filter]
            constructor
            · rintro ⟨hy, hr⟩
              rw [hreach_union] at hr
              rcases hr with hrH | ⟨hx', _⟩
              · rw [edgeVerts_union] at hy
                rcases Finset.mem_union.mp hy with hyH | hyO
                · exact ⟨hyH, hrH⟩
                · exact absurd (edgeReach_trans (edgeReach_mono Finset.subset_union_left hrH)
                    (hreach_O_to_i0 y hyO)) hxm
              · exfalso; apply hxm
                rcases hx' with hxO | ⟨w, hwO, hxw⟩
                · exact hreach_O_to_i0 x hxO
                · exact edgeReach_trans (edgeReach_mono Finset.subset_union_left hxw) (hreach_O_to_i0 w hwO)
            · rintro ⟨hyH, hrH⟩
              exact ⟨edgeVerts_mono Finset.subset_union_left hyH,
                     edgeReach_mono Finset.subset_union_left hrH⟩
          rw [hceq]
          refine ⟨⟨x, hxH, rfl⟩, ?_⟩
          intro hm
          rcases Finset.mem_image.mp hm with ⟨w, hw, hweq⟩
          have hw_in : w ∈ compOf (edgeVerts H) H x := by
            rw [← hweq]; simp [compOf, (Finset.mem_inter.mp hw).1, edgeReach_refl]
          have hxw : edgeReach H x w := by simpa [compOf] using (Finset.mem_filter.mp hw_in).2
          exact hxm (edgeReach_trans (edgeReach_mono Finset.subset_union_left hxw)
            (hreach_O_to_i0 w (Finset.mem_inter.mp hw).2))
      · rintro (rfl | ⟨⟨x, hxH, rfl⟩, hnot_hit⟩)
        · exact ⟨z i₀, edgeVerts_mono Finset.subset_union_left hi₀, rfl⟩
        · have hxm : ¬ edgeReach (H ∪ O) x (z i₀) := by
            intro hr
            rw [hreach_union] at hr
            rcases hr with hrH | ⟨hx', _⟩
            · apply hnot_hit
              refine Finset.mem_image.mpr ⟨z i₀, Finset.mem_inter.mpr ⟨hi₀, by
                rw [edgeVerts_cycleEdges]; exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩, ?_⟩
              ext y; simp only [compOf, Finset.mem_filter]
              exact ⟨fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans hrH h⟩,
                     fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans (edgeReach_symm hrH) h⟩⟩
            · rcases hx' with hxO | ⟨w, hwO, hxw⟩
              · exact hnot_hit (Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hxH, hxO⟩, rfl⟩)
              · apply hnot_hit
                have hwH : w ∈ edgeVerts H := edgeReach_mem_edgeVerts hxH hxw
                refine Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr ⟨hwH, hwO⟩, ?_⟩
                ext y; simp only [compOf, Finset.mem_filter]
                exact ⟨fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans hxw h⟩,
                       fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans (edgeReach_symm hxw) h⟩⟩
          refine ⟨x, edgeVerts_mono Finset.subset_union_left hxH, ?_⟩
          ext y; simp only [compOf, Finset.mem_filter]
          constructor
          · rintro ⟨hy, hr⟩
            rw [hreach_union] at hr
            rcases hr with hrH | ⟨hx', _⟩
            · rw [edgeVerts_union] at hy
              rcases Finset.mem_union.mp hy with hyH | hyO
              · exact ⟨hyH, hrH⟩
              · exact absurd (edgeReach_trans (edgeReach_mono Finset.subset_union_left hrH)
                  (hreach_O_to_i0 y hyO)) hxm
            · exfalso; apply hxm
              rcases hx' with hxO | ⟨w, hwO, hxw⟩
              · exact hreach_O_to_i0 x hxO
              · exact edgeReach_trans (edgeReach_mono Finset.subset_union_left hxw) (hreach_O_to_i0 w hwO)
          · rintro ⟨hyH, hrH⟩
            exact ⟨edgeVerts_mono Finset.subset_union_left hyH,
                   edgeReach_mono Finset.subset_union_left hrH⟩
    have hmerged_notmem : merged ∉ ((edgeVerts H).image (compOf (edgeVerts H) H)) \ hitComps := by
      intro hm
      rcases Finset.mem_sdiff.mp hm with ⟨hm1, hm2⟩
      rcases Finset.mem_image.mp hm1 with ⟨x, hxH, hxeq⟩
      have hi_in : z i₀ ∈ compOf (edgeVerts H) H x := by
        rw [hxeq]; simp [merged, compOf, edgeVerts_mono Finset.subset_union_left hi₀, edgeReach_refl]
      have hxi : edgeReach H x (z i₀) := by simpa [compOf] using (Finset.mem_filter.mp hi_in).2
      apply hm2
      refine Finset.mem_image.mpr ⟨z i₀, Finset.mem_inter.mpr ⟨hi₀, by
        rw [edgeVerts_cycleEdges]; exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      rw [← hxeq]
      ext y; simp only [compOf, Finset.mem_filter]
      exact ⟨fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans hxi h⟩,
             fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans (edgeReach_symm hxi) h⟩⟩
    unfold cc ccOn
    rw [himg, Finset.card_insert_of_notMem hmerged_notmem,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hhit_sub]
    have hle : hitComps.card ≤ ((edgeVerts H).image (compOf (edgeVerts H) H)).card :=
      Finset.card_le_card hhit_sub
    omega
  -- Now prove hitComps.card ≤ A.card
  have hhit_le_A : hitComps.card ≤ A.card := by
    by_cases hk1 : hitComps.card ≤ 1
    · omega
    · -- For each C ∈ hitComps, find i ∈ A with z i ∈ C (since there is another component C' ≠ C)
      have hex_exit : ∀ C ∈ hitComps, ∃ i ∈ A, compOf (edgeVerts H) H (z i) = C := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
        rcases Finset.mem_inter.mp hv with ⟨hvH, hvO⟩
        rw [edgeVerts_cycleEdges] at hvO
        rcases Finset.mem_image.mp hvO with ⟨a, _, rfl⟩
        -- Since hitComps.card ≥ 2, there is some b : Fin s.len with z b ∉ compOf (edgeVerts H) H (z a)
        have hex_out : ∃ b : Fin s.len, z b ∉ compOf (edgeVerts H) H (z a) := by
          have hne_other : ∃ C' ∈ hitComps, C' ≠ compOf (edgeVerts H) H (z a) := by
            by_contra hall
            push Not at hall
            have hsub1 : hitComps ⊆ {compOf (edgeVerts H) H (z a)} := fun C' hC' =>
              Finset.mem_singleton.mpr (hall C' hC')
            have := Finset.card_le_card hsub1
            simp at this; omega
          obtain ⟨C', hC', hC'ne⟩ := hne_other
          rcases Finset.mem_image.mp hC' with ⟨w, hw, rfl⟩
          rcases Finset.mem_inter.mp hw with ⟨hwH, hwO⟩
          rw [edgeVerts_cycleEdges] at hwO
          rcases Finset.mem_image.mp hwO with ⟨b, _, rfl⟩
          refine ⟨b, fun hmem => hC'ne ?_⟩
          have hr : edgeReach H (z a) (z b) := by simpa [compOf] using (Finset.mem_filter.mp hmem).2
          ext y; simp only [compOf, Finset.mem_filter]
          exact ⟨fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans hr h⟩,
                 fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans (edgeReach_symm hr) h⟩⟩
        obtain ⟨b, hb⟩ := hex_out
        have hex_k : ∃ k : ℕ, k ≤ s.len ∧
            z ⟨(a.1 + k) % s.len, Nat.mod_lt _ s.len_pos⟩ ∉ compOf (edgeVerts H) H (z a) := by
          let k := (b.1 + s.len - a.1) % s.len
          refine ⟨k, le_of_lt (Nat.mod_lt _ s.len_pos), ?_⟩
          have hk : (a.1 + k) % s.len = b.1 := by
            dsimp [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : a.1 + (b.1 + s.len - a.1) = b.1 + s.len := by have := a.2; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
          have hfin : (⟨(a.1 + k) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) = b := Fin.ext hk
          rwa [hfin]
        let k := Nat.find hex_k
        have hk := Nat.find_spec hex_k
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : Nat.find hex_k = 0 := by omega
          rw [hk0] at hk
          have hfin : (⟨(a.1 + 0) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) = a := by
            ext; simp [Nat.mod_eq_of_lt a.2]
          rw [hfin] at hk
          exact hk.2 (by simp [compOf, hvH, edgeReach_refl])
        let i : Fin s.len := ⟨(a.1 + (k - 1)) % s.len, Nat.mod_lt _ s.len_pos⟩
        have hi_in : z i ∈ compOf (edgeVerts H) H (z a) := by
          by_contra hnot_in
          exact Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, hnot_in⟩
        have hiH : z i ∈ edgeVerts H := (Finset.mem_filter.mp hi_in).1
        have hia : edgeReach H (z a) (z i) := by simpa [compOf] using (Finset.mem_filter.mp hi_in).2
        have hnext_not : z ⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩ ∉ compOf (edgeVerts H) H (z a) := by
          have hmod : (i.1 + 1) % s.len = (a.1 + k) % s.len := by
            dsimp [i]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          have hfin : (⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩ : Fin s.len) =
                      ⟨(a.1 + k) % s.len, Nat.mod_lt _ s.len_pos⟩ := Fin.ext hmod
          rw [hfin]; exact hk.2
        have hi_notH : cycleEdge s z i ∉ H := by
          intro hmem
          apply hnext_not
          have hstep := cycleEdge_reach_step s z H i hmem
          have hnext_V : z ⟨(i.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩ ∈ edgeVerts H := by
            unfold cycleEdge at hmem
            cases hdir : s.dir i
            · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hmem; exact mem_edgeVerts_fst hmem
            · simp only [hdir, ↓reduceIte] at hmem; exact mem_edgeVerts_snd hmem
          exact Finset.mem_filter.mpr ⟨hnext_V, edgeReach_trans hia hstep⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiH, hi_notH⟩, ?_⟩
        ext y; simp only [compOf, Finset.mem_filter]
        exact ⟨fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans hia h⟩,
               fun ⟨hy, h⟩ => ⟨hy, edgeReach_trans (edgeReach_symm hia) h⟩⟩
      have hsub : hitComps ⊆ A.image (fun i => compOf (edgeVerts H) H (z i)) := by
        intro C hC
        obtain ⟨i, hiA, rfl⟩ := hex_exit C hC
        exact Finset.mem_image.mpr ⟨i, hiA, rfl⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  -- Combine all counts!
  have hE_union : (H ∪ O).card = H.card + (O \ H).card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
  have hV_union : (edgeVerts (H ∪ O)).card = (edgeVerts H).card + (edgeVerts O \ edgeVerts H).card := by
    rw [edgeVerts_union, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_self_eq_union]
  have hleH := card_edgeVerts_le_add_cc H
  have hleHO := card_edgeVerts_le_add_cc (H ∪ O)
  refine ⟨hA_pos, hOH_eq, hOH_card, ?_, ?_⟩ <;> (unfold cyclomatic; omega)

/-! ### Probability of Key-Distinct Realizations & Greedy Cycle Extraction -/

/-- An edge set is key-distinct if no two distinct edges share the same `(source, label)` key. -/
private def KeyDistinct {n : ℕ} (E : Finset (LEdge n)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → e₁.2.1 = e₂.2.1 → e₁ = e₂

private lemma keyDistinct_of_realizes {n : ℕ} {A : BinaryDFA n} {E : Finset (LEdge n)}
    (h : Realizes A E) : KeyDistinct E := by
  intro e₁ h1 e₂ h2 hsrc hlbl
  rcases e₁ with ⟨u₁, c₁, v₁⟩
  rcases e₂ with ⟨u₂, c₂, v₂⟩
  dsimp at hsrc hlbl
  subst hsrc; subst hlbl
  have hv1 := h _ h1
  have hv2 := h _ h2
  dsimp at hv1 hv2
  rw [← hv1, hv2]

private lemma card_realizes_of_keyDistinct {n : ℕ} [NeZero n] (E : Finset (LEdge n))
    (hK : KeyDistinct E) :
    (Finset.univ.filter (fun A : BinaryDFA n => Realizes A E)).card * n ^ E.card =
      Fintype.card (BinaryDFA n) := by
  classical
  induction E using Finset.induction with
  | empty => simp [Realizes]
  | insert e E he ih =>
    have hKE : KeyDistinct E := fun e₁ h1 e₂ h2 =>
      hK e₁ (Finset.mem_insert_of_mem h1) e₂ (Finset.mem_insert_of_mem h2)
    have hstep : (Finset.univ.filter (fun A : BinaryDFA n => Realizes A (insert e E))).card * n =
        (Finset.univ.filter (fun A : BinaryDFA n => Realizes A E)).card := by
      let S_ins := Finset.univ.filter (fun A : BinaryDFA n => Realizes A (insert e E))
      let S_E := Finset.univ.filter (fun A : BinaryDFA n => Realizes A E)
      let φ : BinaryDFA n × Fin n → BinaryDFA n := fun p => updateSlot p.1 e.2.1 e.1 p.2
      have hkey_not : ∀ e' ∈ E, e'.2.1 ≠ e.2.1 ∨ e'.1 ≠ e.1 := by
        intro e' he'
        by_contra hcon; push Not at hcon
        have heq := hK e' (Finset.mem_insert_of_mem he') e (Finset.mem_insert_self e E) hcon.2 hcon.1
        exact he (heq ▸ he')
      have hmaps : ∀ p ∈ S_ins ×ˢ (Finset.univ : Finset (Fin n)), φ p ∈ S_E := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hA, _⟩
        have hreal : Realizes p.1 (insert e E) := (Finset.mem_filter.mp hA).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' he' => ?_⟩
        dsimp [φ, updateSlot]
        split_ifs with h
        · exfalso; rcases hkey_not e' he' with h1 | h2
          · exact h1 h.1
          · exact h2 h.2
        · exact hreal e' (Finset.mem_insert_of_mem he')
      have hinj : Set.InjOn φ (S_ins ×ˢ (Finset.univ : Finset (Fin n)) : Finset (BinaryDFA n × Fin n)) := by
        intro p₁ hp₁ p₂ hp₂ hφ
        have hA₁ : Realizes p₁.1 (insert e E) := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
        have hA₂ : Realizes p₂.1 (insert e E) := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
        have hp2 : p₁.2 = p₂.2 := by
          have := congr_fun (congr_fun hφ e.2.1) e.1
          simpa [φ, updateSlot] using this
        have hp1 : p₁.1 = p₂.1 := by
          funext c v
          by_cases hcv : c = e.2.1 ∧ v = e.1
          · rw [hcv.1, hcv.2, hA₁ e (Finset.mem_insert_self e E), hA₂ e (Finset.mem_insert_self e E)]
          · have := congr_fun (congr_fun hφ c) v
            simpa [φ, updateSlot, hcv] using this
        exact Prod.ext hp1 hp2
      have hsurj : S_E ⊆ (S_ins ×ˢ (Finset.univ : Finset (Fin n))).image φ := by
        intro B hB
        have hrealB : Realizes B E := (Finset.mem_filter.mp hB).2
        let A := updateSlot B e.2.1 e.1 e.2.2
        have hA_ins : A ∈ S_ins := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' he' => ?_⟩
          rcases Finset.mem_insert.mp he' with rfl | he'E
          · simp [A, updateSlot]
          · dsimp [A, updateSlot]
            split_ifs with h
            · exfalso; rcases hkey_not e' he'E with h1 | h2
              · exact h1 h.1
              · exact h2 h.2
            · exact hrealB e' he'E
        refine Finset.mem_image.mpr ⟨(A, B e.2.1 e.1),
          Finset.mem_product.mpr ⟨hA_ins, Finset.mem_univ _⟩, ?_⟩
        funext c v
        dsimp [φ, A, updateSlot]
        split_ifs with h
        · rw [h.1, h.2]
        · rfl
      have hcard_eq : ((S_ins ×ˢ (Finset.univ : Finset (Fin n))).image φ).card = S_E.card := by
        apply le_antisymm
        · exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        · exact Finset.card_le_card hsurj
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard_eq
      exact hcard_eq
    rw [Finset.card_insert_of_notMem he, pow_succ', ← mul_assoc, hstep]
    exact ih hKE

private lemma prob_realizes_of_keyDistinct {n : ℕ} [NeZero n] (E : Finset (LEdge n))
    (hK : KeyDistinct E) :
    (dfaProb n).prob (fun A => Realizes A E) = ((n : ℝ)⁻¹) ^ E.card := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card (BinaryDFA n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnat : ((Finset.univ.filter (fun A : BinaryDFA n => Realizes A E)).card : ℝ) *
      (n : ℝ) ^ E.card = (Fintype.card (BinaryDFA n) : ℝ) := by
    exact_mod_cast card_realizes_of_keyDistinct E hK
  have hprob : (dfaProb n).prob (fun A => Realizes A E) =
      ((Finset.univ.filter (fun A : BinaryDFA n => Realizes A E)).card : ℝ) *
        (Fintype.card (BinaryDFA n) : ℝ)⁻¹ := by
    unfold FinProb.prob dfaProb FinProb.uniform
    simp only [Finset.sum_const, nsmul_eq_mul]
    congr 3
    ext A; simp
  rw [hprob, inv_pow]
  have hne1 : (Fintype.card (BinaryDFA n) : ℝ) ≠ 0 := hcard_pos.ne'
  have hne2 : (n : ℝ) ^ E.card ≠ 0 := by positivity
  have hne3 : ((Finset.univ.filter (fun A : BinaryDFA n => Realizes A E)).card : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hnat; exact hne1 hnat.symm
  rw [← hnat]
  field_simp

private lemma prob_realizes_le {n : ℕ} [NeZero n] (E : Finset (LEdge n)) :
    (dfaProb n).prob (fun A => Realizes A E) ≤ ((n : ℝ)⁻¹) ^ E.card := by
  by_cases hK : KeyDistinct E
  · exact (prob_realizes_of_keyDistinct E hK).le
  · have hle : (dfaProb n).prob (fun A => Realizes A E) ≤ (dfaProb n).prob (fun _ => False) :=
      FinProb.prob_mono _ (fun A hreal => hK (keyDistinct_of_realizes hreal))
    have hfalse : (dfaProb n).prob (fun _ => False) = 0 := by simp [FinProb.prob]
    linarith [show (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ E.card by positivity]

/-- A realized canonical cycle object for fixed `(w₁, w₂)`. -/
private structure CanonCycle (n : ℕ) (w₁ w₂ : List Bool) where
  code : CycleCode
  code_mem : code ∈ validCodes w₁ w₂
  verts_fn : Fin (codeToShape w₁ w₂ code code_mem).len → Fin n
  verts_inj : Function.Injective verts_fn

private abbrev CanonCycle.shape {n : ℕ} {w₁ w₂ : List Bool} (C : CanonCycle n w₁ w₂) : CycleShape :=
  codeToShape w₁ w₂ C.code C.code_mem

private abbrev CanonCycle.edges {n : ℕ} {w₁ w₂ : List Bool} (C : CanonCycle n w₁ w₂) :
    Finset (LEdge n) :=
  cycleEdges C.shape C.verts_fn

private def CanonCycle.verts {n : ℕ} {w₁ w₂ : List Bool} (C : CanonCycle n w₁ w₂) :
    Finset (Fin n) :=
  edgeVerts C.edges

private lemma CanonCycle.verts_nonempty {n : ℕ} {w₁ w₂ : List Bool} (C : CanonCycle n w₁ w₂) :
    C.verts.Nonempty := by
  refine ⟨C.verts_fn ⟨0, C.shape.len_pos⟩, ?_⟩
  unfold CanonCycle.verts CanonCycle.edges
  rw [edgeVerts_cycleEdges]
  exact Finset.mem_image.mpr ⟨⟨0, C.shape.len_pos⟩, Finset.mem_univ _, rfl⟩

private def CanonCycle.minVert {n : ℕ} {w₁ w₂ : List Bool} (C : CanonCycle n w₁ w₂) : Fin n :=
  C.verts.min' C.verts_nonempty

private lemma CanonCycle.card_verts {n : ℕ} {w₁ w₂ : List Bool} (C : CanonCycle n w₁ w₂) :
    C.verts.card = C.shape.len := by
  unfold CanonCycle.verts CanonCycle.edges
  rw [edgeVerts_cycleEdges, Finset.card_image_of_injective _ C.verts_inj,
      Finset.card_univ, Fintype.card_fin]

private lemma CanonCycle.card_edges {n : ℕ} {w₁ w₂ : List Bool} (C : CanonCycle n w₁ w₂) :
    C.edges.card = C.shape.len :=
  card_cycleEdges C.shape C.verts_inj

private def unionCycleEdges {n : ℕ} {w₁ w₂ : List Bool} (cs : List (CanonCycle n w₁ w₂)) :
    Finset (LEdge n) :=
  cs.foldl (fun H C => H ∪ C.edges) ∅

private lemma unionCycleEdges_append {n : ℕ} {w₁ w₂ : List Bool}
    (cs₁ cs₂ : List (CanonCycle n w₁ w₂)) :
    unionCycleEdges (cs₁ ++ cs₂) = unionCycleEdges cs₁ ∪ unionCycleEdges cs₂ := by
  unfold unionCycleEdges
  have hgen : ∀ (H : Finset (LEdge n)) (l : List (CanonCycle n w₁ w₂)),
      l.foldl (fun acc C => acc ∪ C.edges) H = H ∪ l.foldl (fun acc C => acc ∪ C.edges) ∅ := by
    intro H l
    induction l generalizing H with
    | nil => simp
    | cons C l ih =>
      simp only [List.foldl_cons, Finset.empty_union]
      rw [ih (H ∪ C.edges), ih C.edges, Finset.union_assoc]
  rw [List.foldl_append, hgen]

private lemma mem_unionCycleEdges_iff {n : ℕ} {w₁ w₂ : List Bool}
    (cs : List (CanonCycle n w₁ w₂)) (e : LEdge n) :
    e ∈ unionCycleEdges cs ↔ ∃ C ∈ cs, e ∈ C.edges := by
  induction cs with
  | nil => simp [unionCycleEdges]
  | cons C cs ih =>
    have : unionCycleEdges (C :: cs) = C.edges ∪ unionCycleEdges cs := by
      have := unionCycleEdges_append [C] cs
      simpa [unionCycleEdges] using this
    rw [this, Finset.mem_union, ih]
    simp

private lemma edgeVerts_unionCycleEdges_card_le {n L : ℕ} {w₁ w₂ : List Bool}
    (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L) (cs : List (CanonCycle n w₁ w₂)) :
    (edgeVerts (unionCycleEdges cs)).card ≤ 2 * L * cs.length := by
  induction cs with
  | nil => simp [unionCycleEdges, edgeVerts]
  | cons C cs ih =>
    have hcons : unionCycleEdges (C :: cs) = C.edges ∪ unionCycleEdges cs := by
      have := unionCycleEdges_append [C] cs
      simpa [unionCycleEdges] using this
    rw [hcons, edgeVerts_union]
    have hC : C.verts.card ≤ 2 * L := by
      rw [C.card_verts]
      exact codeToShape_len_le hw1 hw2 C.code C.code_mem
    have hle := Finset.card_union_le (edgeVerts C.edges) (edgeVerts (unionCycleEdges cs))
    simp only [List.length_cons]
    have hcv : C.verts.card = (edgeVerts C.edges).card := rfl
    nlinarith

/-- Explicit edge set of a single arc specified by `(i, j_m1, u, v, intern)` on `s : CycleShape`. -/
private def arcEdgesFromSpec {n : ℕ} (s : CycleShape) (i : Fin s.len) (j_m1 : Fin s.len)
    (u v : Fin n) (intern : Fin j_m1.1 → Fin n) : Finset (LEdge n) :=
  let j := j_m1.1 + 1
  let vertAt : ℕ → Fin n := fun r =>
    if r = 0 then u
    else if r = j then v
    else if h : r - 1 < j_m1.1 then intern ⟨r - 1, h⟩
    else u
  (Finset.range j).image (fun r =>
    let idx : Fin s.len := ⟨(i.1 + r) % s.len, Nat.mod_lt _ s.len_pos⟩
    if s.dir idx then (vertAt r, s.label idx, vertAt (r + 1))
    else (vertAt (r + 1), s.label idx, vertAt r))

private lemma arcEdgesFromSpec_eq_arcEdges {n : ℕ} (H : Finset (LEdge n)) (s : CycleShape)
    (z : Fin s.len → Fin n) {i : Fin s.len} (hi : z i ∈ edgeVerts H) :
    let hsp := arcLen_spec H s z hi
    let j_m1 : Fin s.len := ⟨arcLen H s z i - 1, by omega⟩
    let u := z i
    let v := z ⟨(i.1 + arcLen H s z i) % s.len, Nat.mod_lt _ s.len_pos⟩
    let intern : Fin j_m1.1 → Fin n := fun r =>
      z ⟨(i.1 + r.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩
    arcEdgesFromSpec s i j_m1 u v intern = arcEdges H s z i := by
  intro hsp j_m1 u v intern
  unfold arcEdgesFromSpec arcEdges
  have hj : j_m1.1 + 1 = arcLen H s z i := by dsimp [j_m1]; omega
  rw [hj]
  refine Finset.image_congr (fun r hr => ?_)
  have hr_lt : r < arcLen H s z i := Finset.mem_range.mp hr
  have hv_eq : ∀ t : ℕ, t ≤ arcLen H s z i →
      (if t = 0 then u
       else if t = arcLen H s z i then v
       else if h : t - 1 < j_m1.1 then intern ⟨t - 1, h⟩
       else u) = z ⟨(i.1 + t) % s.len, Nat.mod_lt _ s.len_pos⟩ := by
    intro t ht
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte, u, add_zero]
      congr 1; ext; exact (Nat.mod_eq_of_lt i.2).symm
    · simp only [ht0, ↓reduceIte]
      by_cases htj : t = arcLen H s z i
      · simp only [htj, ↓reduceIte, v]
      · simp only [htj, ↓reduceIte]
        have hlt : t - 1 < j_m1.1 := by dsimp [j_m1]; omega
        rw [dif_pos hlt]
        dsimp [intern]
        have ht_eq : i.1 + (t - 1) + 1 = i.1 + t := by omega
        congr 1; ext; dsimp; rw [ht_eq]
  have h1 := hv_eq r (le_of_lt hr_lt)
  have h2 := hv_eq (r + 1) hr_lt
  have hmod : ((i.1 + r) % s.len + 1) % s.len = (i.1 + (r + 1)) % s.len := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hzn : z ⟨((i.1 + r) % s.len + 1) % s.len, Nat.mod_lt _ s.len_pos⟩ =
      z ⟨(i.1 + (r + 1)) % s.len, Nat.mod_lt _ s.len_pos⟩ := by
    congr 1; ext; exact hmod
  unfold cycleEdge
  cases hdir : s.dir ⟨(i.1 + r) % s.len, Nat.mod_lt _ s.len_pos⟩
  · simp only [hdir, Bool.false_eq_true, ↓reduceIte, h1, h2, hzn]
  · simp only [hdir, ↓reduceIte, h1, h2, hzn]

/-- Predicate: `A` realizes a sequence of touching steps with arc counts `ms : List ℕ`
starting from `H`, adding at most `2 * L` vertices per step. -/
private def HasTouchingChain {n : ℕ} (w₁ w₂ : List Bool) (L : ℕ)
    (A : BinaryDFA n) (H : Finset (LEdge n)) : List ℕ → Prop
  | [] => Realizes A H
  | m :: ms =>
    ∃ (code : CycleCode) (hmem : code ∈ validCodes w₁ w₂),
      let s := codeToShape w₁ w₂ code hmem
      ∃ (spec : Fin m → Fin s.len × Fin s.len × { v : Fin n // v ∈ edgeVerts H } ×
            { v : Fin n // v ∈ edgeVerts H })
        (intern : ∀ r : Fin m, Fin (spec r).2.1.1 → Fin n),
        let E_new := Finset.univ.biUnion (fun r : Fin m =>
          arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r))
        Disjoint E_new H ∧
        E_new.card = (∑ r : Fin m, (spec r).2.1.1) + m ∧
        (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
        HasTouchingChain w₁ w₂ L A (H ∪ E_new) ms

/-- Probability bound for a touching chain `ms` on top of a fixed `H`. -/
private lemma prob_hasTouchingChain_le {n L c : ℕ} [NeZero n] {w₁ w₂ : List Bool}
    (hL : 1 ≤ L) (hc : 1 ≤ c) (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L)
    (ms : List ℕ) (hms_pos : ∀ m ∈ ms, 1 ≤ m) :
    ∀ (H : Finset (LEdge n)), (edgeVerts H).card + 2 * L * ms.length ≤ 2 * c * L →
      (dfaProb n).prob (fun A => HasTouchingChain w₁ w₂ L A H ms) ≤
        ((n : ℝ)⁻¹) ^ H.card *
          ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) := by
  induction ms with
  | nil =>
    intro H _
    simpa [HasTouchingChain] using prob_realizes_le H
  | cons m ms ih =>
    intro H hVbound
    have hm1 : 1 ≤ m := hms_pos m (by simp)
    have hms1 : ∀ m' ∈ ms, 1 ≤ m' := fun m' hm' => hms_pos m' (by simp [hm'])
    have hVH_le : (edgeVerts H).card ≤ 2 * c * L := by
      simp only [List.length_cons] at hVbound; omega
    -- Union bound over code ∈ validCodes w₁ w₂
    let EvCode : CycleCode → BinaryDFA n → Prop := fun code A =>
      ∃ hmem : code ∈ validCodes w₁ w₂,
        let s := codeToShape w₁ w₂ code hmem
        ∃ (spec : Fin m → Fin s.len × Fin s.len × { v : Fin n // v ∈ edgeVerts H } ×
              { v : Fin n // v ∈ edgeVerts H })
          (intern : ∀ r : Fin m, Fin (spec r).2.1.1 → Fin n),
          let E_new := Finset.univ.biUnion (fun r : Fin m =>
            arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r))
          Disjoint E_new H ∧
          E_new.card = (∑ r : Fin m, (spec r).2.1.1) + m ∧
          (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
          HasTouchingChain w₁ w₂ L A (H ∪ E_new) ms
    have hmono1 : (dfaProb n).prob (fun A => HasTouchingChain w₁ w₂ L A H (m :: ms)) ≤
        ∑ code ∈ validCodes w₁ w₂, (dfaProb n).prob (EvCode code) := by
      refine le_trans (FinProb.prob_mono _ (fun A hA => ?_)) (FinProb.prob_exists_finset_le _ _ _)
      rcases hA with ⟨code, hmem, rest⟩
      exact ⟨code, hmem, hmem, rest⟩
    have hcode_bound : ∀ code ∈ validCodes w₁ w₂,
        (dfaProb n).prob (EvCode code) ≤
          ((n : ℝ)⁻¹) ^ H.card *
            ((16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4 / (n : ℝ)) ^ m) *
            ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) := by
      intro code hmem
      set s := codeToShape w₁ w₂ code hmem
      have hslen : s.len ≤ 2 * L := codeToShape_len_le hw1 hw2 code hmem
      let SpecTy := Fin m → Fin s.len × Fin s.len × { v : Fin n // v ∈ edgeVerts H } ×
        { v : Fin n // v ∈ edgeVerts H }
      have hspec_sum : (dfaProb n).prob (EvCode code) ≤
          ∑ spec : SpecTy, ∑ intern : (∀ r : Fin m, Fin (spec r).2.1.1 → Fin n),
            (dfaProb n).prob (fun A =>
              let E_new := Finset.univ.biUnion (fun r : Fin m =>
                arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r))
              Disjoint E_new H ∧
              E_new.card = (∑ r : Fin m, (spec r).2.1.1) + m ∧
              (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
              HasTouchingChain w₁ w₂ L A (H ∪ E_new) ms) := by
        let E_spec : SpecTy → BinaryDFA n → Prop := fun spec A =>
          ∃ intern : (∀ r : Fin m, Fin (spec r).2.1.1 → Fin n),
            let E_new := Finset.univ.biUnion (fun r : Fin m =>
              arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r))
            Disjoint E_new H ∧
            E_new.card = (∑ r : Fin m, (spec r).2.1.1) + m ∧
            (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
            HasTouchingChain w₁ w₂ L A (H ∪ E_new) ms
        refine le_trans (FinProb.prob_mono _ (E₂ := fun A => ∃ spec ∈ (Finset.univ : Finset SpecTy), E_spec spec A)
          (fun A hA => ?_)) (le_trans (FinProb.prob_exists_finset_le _ (Finset.univ : Finset SpecTy) E_spec) ?_)
        · rcases hA with ⟨_, spec, intern, rest⟩
          exact ⟨spec, Finset.mem_univ _, intern, rest⟩
        · refine Finset.sum_le_sum (fun spec _ => ?_)
          let E_int : (∀ r : Fin m, Fin (spec r).2.1.1 → Fin n) → BinaryDFA n → Prop := fun intern A =>
            let E_new := Finset.univ.biUnion (fun r : Fin m =>
              arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r))
            Disjoint E_new H ∧
            E_new.card = (∑ r : Fin m, (spec r).2.1.1) + m ∧
            (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
            HasTouchingChain w₁ w₂ L A (H ∪ E_new) ms
          refine le_trans (FinProb.prob_mono _ (E₂ := fun A => ∃ intern ∈ Finset.univ, E_int intern A)
            (fun A hA => ?_)) (FinProb.prob_exists_finset_le _ Finset.univ E_int)
          rcases hA with ⟨intern, rest⟩
          exact ⟨intern, Finset.mem_univ _, rest⟩
      have heach_spec : ∀ spec : SpecTy,
          ∑ intern : (∀ r : Fin m, Fin (spec r).2.1.1 → Fin n),
            (dfaProb n).prob (fun A =>
              let E_new := Finset.univ.biUnion (fun r : Fin m =>
                arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r))
              Disjoint E_new H ∧
              E_new.card = (∑ r : Fin m, (spec r).2.1.1) + m ∧
              (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
              HasTouchingChain w₁ w₂ L A (H ∪ E_new) ms) ≤
          ((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ m *
            ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) := by
        intro spec
        set vplus := ∑ r : Fin m, (spec r).2.1.1
        have hintern_each : ∀ intern : (∀ r : Fin m, Fin (spec r).2.1.1 → Fin n),
            (dfaProb n).prob (fun A =>
              let E_new := Finset.univ.biUnion (fun r : Fin m =>
                arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r))
              Disjoint E_new H ∧
              E_new.card = vplus + m ∧
              (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
              HasTouchingChain w₁ w₂ L A (H ∪ E_new) ms) ≤
            ((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ vplus * ((n : ℝ)⁻¹) ^ m *
              ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) := by
          intro intern
          set E_new := Finset.univ.biUnion (fun r : Fin m =>
            arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r))
          by_cases hcond : Disjoint E_new H ∧ E_new.card = vplus + m ∧
              (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L
          · have hVnext : (edgeVerts (H ∪ E_new)).card + 2 * L * ms.length ≤ 2 * c * L := by
              simp only [List.length_cons] at hVbound
              have hmul_eq : 2 * L * (ms.length + 1) = 2 * L * ms.length + 2 * L := by ring
              omega
            have hcard_union : (H ∪ E_new).card = H.card + vplus + m := by
              rw [Finset.card_union_of_disjoint hcond.1.symm, hcond.2.1]; omega
            have hih := ih hms1 (H ∪ E_new) hVnext
            rw [hcard_union, pow_add, pow_add] at hih
            refine le_trans (FinProb.prob_mono _ (fun A hA => hA.2.2.2)) hih
          · have hzero : (dfaProb n).prob (fun A =>
                Disjoint E_new H ∧ E_new.card = vplus + m ∧
                (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
                HasTouchingChain w₁ w₂ L A (H ∪ E_new) ms) ≤ 0 := by
              have hle_false : (dfaProb n).prob (fun A =>
                  Disjoint E_new H ∧ E_new.card = vplus + m ∧
                  (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
                  HasTouchingChain w₁ w₂ L A (H ∪ E_new) ms) ≤
                  (dfaProb n).prob (fun _ => False) :=
                FinProb.prob_mono _ (fun A hA => hcond ⟨hA.1, hA.2.1, hA.2.2.1⟩)
              have hfalse : (dfaProb n).prob (fun _ => False) = 0 := by
                simp [FinProb.prob]
              linarith
            exact le_trans hzero (by positivity)
        calc ∑ intern : (∀ r : Fin m, Fin (spec r).2.1.1 → Fin n), _
            ≤ ∑ _intern : (∀ r : Fin m, Fin (spec r).2.1.1 → Fin n),
                ((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ vplus * ((n : ℝ)⁻¹) ^ m *
                  ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) :=
              Finset.sum_le_sum (fun intern _ => hintern_each intern)
          _ = (Fintype.card (∀ r : Fin m, Fin (spec r).2.1.1 → Fin n) : ℝ) *
                (((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ vplus * ((n : ℝ)⁻¹) ^ m *
                  ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum)) := by simp
          _ = ((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ m *
                ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) := by
              have hcard_intern : Fintype.card (∀ r : Fin m, Fin (spec r).2.1.1 → Fin n) =
                  n ^ vplus := by
                rw [Fintype.card_pi]
                simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum, vplus]
              rw [hcard_intern, Nat.cast_pow]
              have hn_ne : (n : ℝ) ^ vplus ≠ 0 := by
                have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
                positivity
              have hcancel : (n : ℝ) ^ vplus * ((n : ℝ)⁻¹) ^ vplus = 1 := by
                rw [inv_pow, mul_inv_cancel₀ hn_ne]
              calc (n : ℝ) ^ vplus *
                    (((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ vplus * ((n : ℝ)⁻¹) ^ m *
                      ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum))
                  = ((n : ℝ) ^ vplus * ((n : ℝ)⁻¹) ^ vplus) *
                    (((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ m *
                      ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum)) := by ring
                _ = ((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ m *
                      ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) := by
                    rw [hcancel, one_mul]
      have hcard_spec : (Fintype.card SpecTy : ℝ) ≤ (16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4) ^ m := by
        have hnat : Fintype.card SpecTy ≤ (16 * c ^ 2 * L ^ 4) ^ m := by
          dsimp [SpecTy]
          rw [Fintype.card_fun, Fintype.card_fin]
          refine Nat.pow_le_pow_left ?_ m
          simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
          have h1 : s.len * s.len ≤ (2 * L) * (2 * L) := Nat.mul_le_mul hslen hslen
          have h2 : (edgeVerts H).card * (edgeVerts H).card ≤ (2 * c * L) * (2 * c * L) :=
            Nat.mul_le_mul hVH_le hVH_le
          calc s.len * (s.len * ((edgeVerts H).card * (edgeVerts H).card))
              = (s.len * s.len) * ((edgeVerts H).card * (edgeVerts H).card) := by ring
            _ ≤ ((2 * L) * (2 * L)) * ((2 * c * L) * (2 * c * L)) := Nat.mul_le_mul h1 h2
            _ = 16 * c ^ 2 * L ^ 4 := by ring
        exact_mod_cast hnat
      calc (dfaProb n).prob (EvCode code)
          ≤ ∑ _spec : SpecTy, ((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ m *
              ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) :=
            le_trans hspec_sum (Finset.sum_le_sum (fun spec _ => heach_spec spec))
        _ = (Fintype.card SpecTy : ℝ) * (((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ m *
              ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum)) := by simp
        _ ≤ (16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4) ^ m * (((n : ℝ)⁻¹) ^ H.card * ((n : ℝ)⁻¹) ^ m *
              ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum)) := by gcongr
        _ = ((n : ℝ)⁻¹) ^ H.card * ((16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4 / (n : ℝ)) ^ m) *
              ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) := by
            rw [div_pow, inv_pow]; ring
    have h3L2 : ((validCodes w₁ w₂).card : ℝ) ≤ (3 * (L : ℝ) ^ 2) ^ m := by
      have h1 : ((validCodes w₁ w₂).card : ℝ) ≤ 3 * (L : ℝ) ^ 2 := by
        exact_mod_cast card_validCodes_le hL hw1 hw2
      have hge1 : (1 : ℝ) ≤ 3 * (L : ℝ) ^ 2 := by
        have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        nlinarith
      calc ((validCodes w₁ w₂).card : ℝ)
          ≤ 3 * (L : ℝ) ^ 2 := h1
        _ = (3 * (L : ℝ) ^ 2) ^ 1 := (pow_one _).symm
        _ ≤ (3 * (L : ℝ) ^ 2) ^ m := pow_le_pow_right₀ hge1 hm1
    calc (dfaProb n).prob (fun A => HasTouchingChain w₁ w₂ L A H (m :: ms))
        ≤ ∑ _code ∈ validCodes w₁ w₂,
            ((n : ℝ)⁻¹) ^ H.card * ((16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4 / (n : ℝ)) ^ m) *
              ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) :=
          le_trans hmono1 (Finset.sum_le_sum hcode_bound)
      _ = ((validCodes w₁ w₂).card : ℝ) *
            (((n : ℝ)⁻¹) ^ H.card * ((16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4 / (n : ℝ)) ^ m) *
              ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum)) := by simp
      _ ≤ (3 * (L : ℝ) ^ 2) ^ m *
            (((n : ℝ)⁻¹) ^ H.card * ((16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4 / (n : ℝ)) ^ m) *
              ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum)) := by gcongr
      _ = ((n : ℝ)⁻¹) ^ H.card *
            ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ (m :: ms).sum) := by
          rw [List.sum_cons, pow_add]
          have hmul : (3 * (L : ℝ) ^ 2) ^ m * (16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4 / (n : ℝ)) ^ m =
              (48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ m := by
            rw [← mul_pow]; congr 1; ring
          calc (3 * (L : ℝ) ^ 2) ^ m *
                (((n : ℝ)⁻¹) ^ H.card * (16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4 / (n : ℝ)) ^ m *
                  (48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum)
              = ((n : ℝ)⁻¹) ^ H.card *
                  (((3 * (L : ℝ) ^ 2) ^ m * (16 * (c : ℝ) ^ 2 * (L : ℝ) ^ 4 / (n : ℝ)) ^ m) *
                    (48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) := by ring
            _ = ((n : ℝ)⁻¹) ^ H.card *
                  ((48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ m *
                    (48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ ms.sum) := by rw [hmul]

/-! ### Disjoint-Cycle Symmetry, Compositions, Greedy Extraction & Lemma 2.2(2) -/

private noncomputable instance instFintypeCanonCycle (n : ℕ) (w₁ w₂ : List Bool) :
    Fintype (CanonCycle n w₁ w₂) := by
  classical
  let e : CanonCycle n w₁ w₂ ≃
      (c : { code // code ∈ validCodes w₁ w₂ }) ×
        { z : Fin (codeToShape w₁ w₂ c.1 c.2).len → Fin n // Function.Injective z } :=
    { toFun := fun C => ⟨⟨C.code, C.code_mem⟩, ⟨C.verts_fn, C.verts_inj⟩⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Sorted pairwise vertex-disjoint `s₁`-tuples of canonical cycles. -/
private noncomputable def sortedDisjTuples (n : ℕ) (w₁ w₂ : List Bool) (s₁ : ℕ) :
    Finset (Fin s₁ → CanonCycle n w₁ w₂) :=
  open Classical in
  Finset.univ.filter (fun f =>
    (∀ i j : Fin s₁, i ≠ j → Disjoint (f i).verts (f j).verts) ∧
    (∀ i j : Fin s₁, i < j → (f i).minVert < (f j).minVert))

private lemma card_unionCycleEdges_ofFn_disj {n s₁ : ℕ} {w₁ w₂ : List Bool}
    (f : Fin s₁ → CanonCycle n w₁ w₂)
    (hdisj : ∀ i j : Fin s₁, i ≠ j → Disjoint (f i).verts (f j).verts) :
    (unionCycleEdges (List.ofFn f)).card = ∑ i : Fin s₁, (f i).edges.card := by
  classical
  have heq : unionCycleEdges (List.ofFn f) = Finset.univ.biUnion (fun i : Fin s₁ => (f i).edges) := by
    ext e
    rw [mem_unionCycleEdges_iff, Finset.mem_biUnion]
    simp only [List.mem_ofFn, Set.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨C, ⟨i, rfl⟩, he⟩; exact ⟨i, he⟩
    · rintro ⟨i, he⟩; exact ⟨f i, ⟨i, rfl⟩, he⟩
  rw [heq, Finset.card_biUnion]
  intro i _ j _ hij
  show Disjoint (f i).edges (f j).edges
  rw [Finset.disjoint_left]
  intro e hei hej
  exact Finset.disjoint_left.mp (hdisj i j hij) (mem_edgeVerts_fst hei) (mem_edgeVerts_fst hej)

private lemma sum_single_canonCycle_le {n L : ℕ} [NeZero n] {w₁ w₂ : List Bool}
    (hL : 1 ≤ L) (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L) :
    ∑ C : CanonCycle n w₁ w₂, ((n : ℝ)⁻¹) ^ C.edges.card ≤ 3 * (L : ℝ) ^ 2 := by
  classical
  let e : CanonCycle n w₁ w₂ ≃
      (c : { code // code ∈ validCodes w₁ w₂ }) ×
        { z : Fin (codeToShape w₁ w₂ c.1 c.2).len → Fin n // Function.Injective z } :=
    { toFun := fun C => ⟨⟨C.code, C.code_mem⟩, ⟨C.verts_fn, C.verts_inj⟩⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hsum_eq : ∑ C : CanonCycle n w₁ w₂, ((n : ℝ)⁻¹) ^ C.edges.card =
      ∑ c : { code // code ∈ validCodes w₁ w₂ },
        ∑ z : { z : Fin (codeToShape w₁ w₂ c.1 c.2).len → Fin n // Function.Injective z },
          ((n : ℝ)⁻¹) ^ (codeToShape w₁ w₂ c.1 c.2).len := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun z _ => ?_))
    dsimp [e]
    rw [CanonCycle.card_edges]
  rw [hsum_eq]
  have heach : ∀ c : { code // code ∈ validCodes w₁ w₂ },
      ∑ _z : { z : Fin (codeToShape w₁ w₂ c.1 c.2).len → Fin n // Function.Injective z },
        ((n : ℝ)⁻¹) ^ (codeToShape w₁ w₂ c.1 c.2).len ≤ 1 := by
    intro c
    set k := (codeToShape w₁ w₂ c.1 c.2).len
    have hcard_le : Fintype.card { z : Fin k → Fin n // Function.Injective z } ≤ n ^ k := by
      calc Fintype.card { z : Fin k → Fin n // Function.Injective z }
          ≤ Fintype.card (Fin k → Fin n) := Fintype.card_subtype_le _
        _ = n ^ k := by simp
    have hn_ne : (n : ℝ) ^ k ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
      positivity
    calc ∑ _z : { z : Fin k → Fin n // Function.Injective z }, ((n : ℝ)⁻¹) ^ k
        = (Fintype.card { z : Fin k → Fin n // Function.Injective z } : ℝ) * ((n : ℝ)⁻¹) ^ k := by simp
      _ ≤ (n : ℝ) ^ k * ((n : ℝ)⁻¹) ^ k := by
          gcongr; exact_mod_cast hcard_le
      _ = 1 := by rw [inv_pow, mul_inv_cancel₀ hn_ne]
  calc ∑ c : { code // code ∈ validCodes w₁ w₂ },
          ∑ _z : { z : Fin (codeToShape w₁ w₂ c.1 c.2).len → Fin n // Function.Injective z },
            ((n : ℝ)⁻¹) ^ (codeToShape w₁ w₂ c.1 c.2).len
      ≤ ∑ _c : { code // code ∈ validCodes w₁ w₂ }, (1 : ℝ) := Finset.sum_le_sum (fun c _ => heach c)
    _ = ((validCodes w₁ w₂).card : ℝ) := by simp
    _ ≤ 3 * (L : ℝ) ^ 2 := by exact_mod_cast card_validCodes_le hL hw1 hw2

/-- Disjoint-cycle `1 / s₁!` symmetry bound:
`∑ f ∈ sortedDisjTuples s₁, n^{-|⋃ f|} ≤ (3 L²)^{s₁} / s₁!`. -/
private lemma sum_sortedDisjTuples_le {n L : ℕ} [NeZero n] {w₁ w₂ : List Bool}
    (hL : 1 ≤ L) (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L) (s₁ : ℕ) :
    ∑ f ∈ sortedDisjTuples n w₁ w₂ s₁,
        ((n : ℝ)⁻¹) ^ (unionCycleEdges (List.ofFn f)).card ≤
      (3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ) := by
  classical
  have hfac_pos : (0 : ℝ) < (s₁.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s₁)
  rw [le_div_iff₀ hfac_pos]
  let S := sortedDisjTuples n w₁ w₂ s₁
  let φ : (Fin s₁ → CanonCycle n w₁ w₂) × Equiv.Perm (Fin s₁) → (Fin s₁ → CanonCycle n w₁ w₂) :=
    fun p => p.1 ∘ p.2
  have hinj : Set.InjOn φ (S ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin s₁))) :
      Finset ((Fin s₁ → CanonCycle n w₁ w₂) × Equiv.Perm (Fin s₁))) := by
    intro ⟨f₁, σ₁⟩ h1 ⟨f₂, σ₂⟩ h2 heq
    have hf₁ : f₁ ∈ S := (Finset.mem_product.mp h1).1
    have hf₂ : f₂ ∈ S := (Finset.mem_product.mp h2).1
    have hinc₁ : StrictMono (fun i => (f₁ i).minVert) := (Finset.mem_filter.mp hf₁).2.2
    have hinc₂ : StrictMono (fun i => (f₂ i).minVert) := (Finset.mem_filter.mp hf₂).2.2
    have hcomp : ∀ i, f₁ (σ₁ i) = f₂ (σ₂ i) := fun i => congr_fun heq i
    let τ := σ₂ * σ₁⁻¹
    have hf_rel : ∀ i, f₁ i = f₂ (τ i) := fun i => by
      have := hcomp (σ₁⁻¹ i)
      simpa [τ] using this
    have hτ_mono : StrictMono τ := by
      intro i j hij
      have hlt : (f₂ (τ i)).minVert < (f₂ (τ j)).minVert := by
        rw [← hf_rel i, ← hf_rel j]; exact hinc₁ hij
      exact hinc₂.lt_iff_lt.mp hlt
    have hτ_id : τ = 1 := by
      ext i
      have hge : ∀ k : ℕ, ∀ x : Fin s₁, k = x.1 → x.1 ≤ (τ x).1 := by
        intro k
        induction k with
        | zero => intro x hx; omega
        | succ k ih =>
          intro x hx
          let prev : Fin s₁ := ⟨k, by omega⟩
          have hlt : prev < x := by show k < x.1; omega
          have h1 : k ≤ (τ prev).1 := ih prev rfl
          have h2 : (τ prev).1 < (τ x).1 := hτ_mono hlt
          omega
      have hle_sum : ∑ x : Fin s₁, (τ x).1 = ∑ x : Fin s₁, x.1 :=
        Equiv.sum_comp τ (fun x : Fin s₁ => x.1)
      have hge_all : ∀ x ∈ (Finset.univ : Finset (Fin s₁)), x.1 ≤ (τ x).1 :=
        fun x _ => hge x.1 x rfl
      have heq_all := Finset.sum_eq_sum_iff_of_le hge_all |>.mp hle_sum.symm
      exact (heq_all i (Finset.mem_univ i)).symm
    have hσ : σ₁ = σ₂ := by
      have : σ₂ * σ₁⁻¹ = 1 := hτ_id
      exact (mul_inv_eq_one.mp this).symm
    have hf : f₁ = f₂ := by
      funext i; rw [hf_rel i, hτ_id]; rfl
    exact Prod.ext hf hσ
  have hprod_eq : ∀ f ∈ S,
      ((n : ℝ)⁻¹) ^ (unionCycleEdges (List.ofFn f)).card =
        ∏ i : Fin s₁, ((n : ℝ)⁻¹) ^ (f i).edges.card := by
    intro f hf
    rw [card_unionCycleEdges_ofFn_disj f (Finset.mem_filter.mp hf).2.1, Finset.prod_pow_eq_pow_sum]
  calc (∑ f ∈ S, ((n : ℝ)⁻¹) ^ (unionCycleEdges (List.ofFn f)).card) * (s₁.factorial : ℝ)
      = ∑ f ∈ S, ∑ _σ : Equiv.Perm (Fin s₁), ∏ i : Fin s₁, ((n : ℝ)⁻¹) ^ (f i).edges.card := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun f hf => ?_)
        rw [hprod_eq f hf, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_comm]
    _ = ∑ p ∈ S ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin s₁))),
          ∏ i : Fin s₁, ((n : ℝ)⁻¹) ^ (φ p i).edges.card := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun σ _ => ?_))
        exact (Equiv.prod_comp σ (fun i => ((n : ℝ)⁻¹) ^ (f i).edges.card)).symm
    _ = ∑ g ∈ (S ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin s₁)))).image φ,
          ∏ i : Fin s₁, ((n : ℝ)⁻¹) ^ (g i).edges.card := by
        rw [Finset.sum_image (fun p₁ h1 p₂ h2 heq => hinj h1 h2 heq)]
    _ ≤ ∑ g : Fin s₁ → CanonCycle n w₁ w₂,
          ∏ i : Fin s₁, ((n : ℝ)⁻¹) ^ (g i).edges.card := by
        refine Finset.sum_le_univ_sum_of_nonneg (fun g => Finset.prod_nonneg (fun _ _ => by positivity))
    _ = (∑ C : CanonCycle n w₁ w₂, ((n : ℝ)⁻¹) ^ C.edges.card) ^ s₁ := by
        rw [← Fintype.prod_sum (fun (_ : Fin s₁) (C : CanonCycle n w₁ w₂) =>
          ((n : ℝ)⁻¹) ^ C.edges.card)]
        simp
    _ ≤ (3 * (L : ℝ) ^ 2) ^ s₁ := by
        have hnn : 0 ≤ ∑ C : CanonCycle n w₁ w₂, ((n : ℝ)⁻¹) ^ C.edges.card :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        exact pow_le_pow_left₀ hnn (sum_single_canonCycle_le hL hw1 hw2) s₁

/-- Finite set of all compositions of `M` into positive integers. -/
private def compositions : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | M + 1 =>
    (Finset.Icc 1 (M + 1)).attach.biUnion (fun ⟨m, hm⟩ =>
      have : M + 1 - m < M + 1 := by
        have := (Finset.mem_Icc.mp hm).1; omega
      (compositions (M + 1 - m)).image (fun ms => m :: ms))

private lemma mem_compositions_iff : ∀ (M : ℕ) (ms : List ℕ),
    ms ∈ compositions M ↔ (∀ m ∈ ms, 1 ≤ m) ∧ ms.sum = M := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    cases M with
    | zero =>
      intro ms
      simp only [compositions, Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hpos, hsum⟩
        cases ms with
        | nil => rfl
        | cons m ms =>
          have := hpos m (by simp)
          simp at hsum; omega
    | succ M =>
      intro ms
      simp only [compositions, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
        Subtype.exists, Finset.mem_Icc]
      constructor
      · rintro ⟨m, ⟨hm1, hm2⟩, ms', hms', rfl⟩
        have hrec := (ih (M + 1 - m) (by omega) ms').mp hms'
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hm1
          · exact hrec.1 x hx'
        · simp [hrec.2]; omega
      · rintro ⟨hpos, hsum⟩
        cases ms with
        | nil => simp at hsum
        | cons m ms' =>
          have hm1 : 1 ≤ m := hpos m (by simp)
          simp only [List.sum_cons] at hsum
          have hm2 : m ≤ M + 1 := by omega
          refine ⟨m, ⟨hm1, hm2⟩, ms', ?_, rfl⟩
          exact (ih (M + 1 - m) (by omega) ms').mpr
            ⟨fun x hx => hpos x (List.mem_cons_of_mem m hx), by omega⟩

private lemma card_compositions_le (M : ℕ) : (compositions M).card ≤ 2 ^ M := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    cases M with
    | zero => simp [compositions]
    | succ M =>
      unfold compositions
      calc ((Finset.Icc 1 (M + 1)).attach.biUnion (fun ⟨m, _⟩ =>
              (compositions (M + 1 - m)).image (fun ms => m :: ms))).card
          ≤ ∑ x ∈ (Finset.Icc 1 (M + 1)).attach,
              ((compositions (M + 1 - x.1)).image (fun ms => x.1 :: ms)).card := Finset.card_biUnion_le
        _ ≤ ∑ x ∈ (Finset.Icc 1 (M + 1)).attach, 2 ^ (M + 1 - x.1) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            have hm1 : 1 ≤ x.1 := (Finset.mem_Icc.mp x.2).1
            exact le_trans Finset.card_image_le (ih (M + 1 - x.1) (by omega))
        _ = ∑ m ∈ Finset.Icc 1 (M + 1), 2 ^ (M + 1 - m) :=
            Finset.sum_attach (Finset.Icc 1 (M + 1)) (fun m => 2 ^ (M + 1 - m))
        _ = ∑ k ∈ Finset.range (M + 1), 2 ^ k := by
            refine Finset.sum_bij (fun m _ => M + 1 - m) ?_ ?_ ?_ ?_
            · intro m hm; simp only [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
            · intro m₁ h1 m₂ h2 heq
              simp only [Finset.mem_Icc] at h1 h2; omega
            · intro k hk
              simp only [Finset.mem_range] at hk
              exact ⟨M + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
        _ ≤ 2 ^ (M + 1) := by
            clear ih
            induction M with
            | zero => simp
            | succ k ihk =>
              rw [Finset.sum_range_succ, pow_succ]
              omega

/-- Touching chain predicate tracking the final edge set `H_end`. -/
private def HasTouchingChainTo {n : ℕ} (w₁ w₂ : List Bool) (L : ℕ)
    (A : BinaryDFA n) (H H_end : Finset (LEdge n)) : List ℕ → Prop
  | [] => H = H_end ∧ Realizes A H
  | m :: ms =>
    ∃ (code : CycleCode) (hmem : code ∈ validCodes w₁ w₂),
      let s := codeToShape w₁ w₂ code hmem
      ∃ (spec : Fin m → Fin s.len × Fin s.len × { v : Fin n // v ∈ edgeVerts H } ×
            { v : Fin n // v ∈ edgeVerts H })
        (intern : ∀ r : Fin m, Fin (spec r).2.1.1 → Fin n),
        let E_new := Finset.univ.biUnion (fun r : Fin m =>
          arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r))
        Disjoint E_new H ∧
        E_new.card = (∑ r : Fin m, (spec r).2.1.1) + m ∧
        (edgeVerts (H ∪ E_new)).card ≤ (edgeVerts H).card + 2 * L ∧
        HasTouchingChainTo w₁ w₂ L A (H ∪ E_new) H_end ms

private lemma hasTouchingChain_of_to {n : ℕ} {w₁ w₂ : List Bool} {L : ℕ} {A : BinaryDFA n}
    {H H_end : Finset (LEdge n)} {ms : List ℕ}
    (h : HasTouchingChainTo w₁ w₂ L A H H_end ms) : HasTouchingChain w₁ w₂ L A H ms := by
  induction ms generalizing H with
  | nil => exact h.2
  | cons m ms ih =>
    rcases h with ⟨code, hmem, spec, intern, h1, h2, h3, hrest⟩
    exact ⟨code, hmem, spec, intern, h1, h2, h3, ih hrest⟩

private lemma hasTouchingChainTo_append {n : ℕ} {w₁ w₂ : List Bool} {L : ℕ} {A : BinaryDFA n}
    {H H_mid H_end : Finset (LEdge n)} {ms₁ ms₂ : List ℕ}
    (h1 : HasTouchingChainTo w₁ w₂ L A H H_mid ms₁)
    (h2 : HasTouchingChainTo w₁ w₂ L A H_mid H_end ms₂) :
    HasTouchingChainTo w₁ w₂ L A H H_end (ms₁ ++ ms₂) := by
  induction ms₁ generalizing H with
  | nil =>
    rcases h1 with ⟨rfl, _⟩
    exact h2
  | cons m ms₁ ih =>
    rcases h1 with ⟨code, hmem, spec, intern, hd, hc, hv, hrest⟩
    exact ⟨code, hmem, spec, intern, hd, hc, hv, ih hrest⟩

/-- A single touching cycle `C` added on top of `H` (with an extra vertex-disjoint piece `extra`)
witnesses a 1-step `HasTouchingChainTo` with `m = (arcStarts H C.shape C.verts_fn).card`. -/
private lemma hasTouchingChainTo_single {n L : ℕ} {w₁ w₂ : List Bool}
    (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L) {A : BinaryDFA n}
    {H extra : Finset (LEdge n)} (C : CanonCycle n w₁ w₂)
    (hrealH : Realizes A H) (hrealE : Realizes A extra) (hrealC : Realizes A C.edges)
    (hnot : ¬ C.edges ⊆ H)
    (htouch : ¬ Disjoint C.verts (edgeVerts H))
    (hdisjExtra : Disjoint (edgeVerts extra) (edgeVerts H ∪ C.verts)) :
    let m := (arcStarts H C.shape C.verts_fn).card
    HasTouchingChainTo w₁ w₂ L A (extra ∪ H) (extra ∪ (H ∪ C.edges)) [m] := by
  classical
  intro m
  set s := C.shape
  set z := C.verts_fn
  set AS := arcStarts H s z
  have hdec := touching_cycle_decomp H s C.verts_inj hnot htouch
  -- Enumerate AS via Fin m
  let enum : Fin m ≃ { i : Fin s.len // i ∈ AS } := (Fintype.equivFinOfCardEq (Fintype.card_coe AS)).symm
  let spec : Fin m → Fin s.len × Fin s.len × { v : Fin n // v ∈ edgeVerts (extra ∪ H) } ×
      { v : Fin n // v ∈ edgeVerts (extra ∪ H) } := fun r =>
    let i := (enum r).1
    let hiH : z i ∈ edgeVerts H := (Finset.mem_filter.mp (enum r).2).2.1
    let hsp := arcLen_spec H s z hiH
    let j_m1 : Fin s.len := ⟨arcLen H s z i - 1, by omega⟩
    let u : { v : Fin n // v ∈ edgeVerts (extra ∪ H) } :=
      ⟨z i, edgeVerts_mono Finset.subset_union_right hiH⟩
    let v : { v : Fin n // v ∈ edgeVerts (extra ∪ H) } :=
      ⟨z ⟨(i.1 + arcLen H s z i) % s.len, Nat.mod_lt _ s.len_pos⟩,
       edgeVerts_mono Finset.subset_union_right hsp.2.2.1⟩
    (i, j_m1, u, v)
  let intern : ∀ r : Fin m, Fin (spec r).2.1.1 → Fin n := fun r t =>
    z ⟨((enum r).1.1 + t.1 + 1) % s.len, Nat.mod_lt _ s.len_pos⟩
  have hEnew_eq : Finset.univ.biUnion (fun r : Fin m =>
      arcEdgesFromSpec s (spec r).1 (spec r).2.1 (spec r).2.2.1.1 (spec r).2.2.2.1 (intern r)) =
      C.edges \ H := by
    rw [hdec.2.1]
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr⟩
      have heq := arcEdgesFromSpec_eq_arcEdges H s z (Finset.mem_filter.mp (enum r).2).2.1
      rw [heq] at hr
      exact ⟨(enum r).1, (enum r).2, hr⟩
    · rintro ⟨i, hiAS, hi_e⟩
      let r := enum.symm ⟨i, hiAS⟩
      refine ⟨r, ?_⟩
      have heq := arcEdgesFromSpec_eq_arcEdges H s z (Finset.mem_filter.mp (enum r).2).2.1
      change e ∈ arcEdgesFromSpec s (enum r).1 _ _ _ _
      rw [heq]
      have hsym : enum r = ⟨i, hiAS⟩ := enum.apply_symm_apply _
      rw [hsym]
      exact hi_e
  refine ⟨C.code, C.code_mem, spec, intern, ?_, ?_, ?_, ?_⟩
  · rw [hEnew_eq, Finset.disjoint_union_right]
    refine ⟨?_, sdiff_disjoint⟩
    rw [Finset.disjoint_left]
    intro e he_sdiff he_ex
    have heC : e ∈ C.edges := (Finset.mem_sdiff.mp he_sdiff).1
    exact Finset.disjoint_left.mp hdisjExtra (mem_edgeVerts_fst he_ex)
      (Finset.mem_union_right _ (mem_edgeVerts_fst heC))
  · rw [hEnew_eq, hdec.2.2.1]
    have hsum_eq : ∑ i ∈ AS, arcLen H s z i = ∑ r : Fin m, (arcLen H s z (enum r).1 - 1 + 1) := by
      have h1 : ∑ i ∈ AS, arcLen H s z i = ∑ x : { i : Fin s.len // i ∈ AS }, arcLen H s z x.1 :=
        (Finset.sum_coe_sort AS (arcLen H s z)).symm
      rw [h1, ← Equiv.sum_comp enum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hsp := arcLen_spec H s z (Finset.mem_filter.mp (enum r).2).2.1
      omega
    rw [hsum_eq, Finset.sum_add_distrib]
    simp [spec]
  · rw [hEnew_eq]
    have hunion : (extra ∪ H) ∪ (C.edges \ H) = (extra ∪ H) ∪ C.edges := by
      ext e; simp
    rw [hunion, edgeVerts_union]
    have hC : (edgeVerts C.edges).card ≤ 2 * L := by
      have : (edgeVerts C.edges).card = C.verts.card := rfl
      rw [this, C.card_verts]
      exact codeToShape_len_le hw1 hw2 C.code C.code_mem
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hC _)
  · refine ⟨?_, ?_⟩
    · rw [hEnew_eq]
      ext e; simp
    · intro e he
      rw [hEnew_eq] at he
      rcases Finset.mem_union.mp he with he1 | he2
      · rcases Finset.mem_union.mp he1 with hex | heH
        · exact hrealE e hex
        · exact hrealH e heH
      · exact hrealC e (Finset.mem_sdiff.mp he2).1

/-- Greedy extraction and reordering of disjoint & touching canonical cycles whenever
`cyclomatic (canonGraph A w₁ w₂) ≥ c`. -/
private lemma exists_witness_of_cyclomatic_ge {n L c : ℕ} {w₁ w₂ : List Bool}
    (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L) (hc : 1 ≤ c) (A : BinaryDFA n)
    (hcyc : c ≤ cyclomatic (canonGraph A w₁ w₂)) :
    ∃ s₁ ≤ c, ∃ f ∈ sortedDisjTuples n w₁ w₂ s₁, ∃ ms : List ℕ,
      (∀ m ∈ ms, 1 ≤ m) ∧
      s₁ + ms.length ≤ c ∧
      c - s₁ ≤ ms.sum ∧
      ms.sum ≤ 2 * c * L ∧
      HasTouchingChain w₁ w₂ L A (unionCycleEdges (List.ofFn f)) ms := by
  classical
  -- Step 1: Greedy sequence of realized cycles until cyclomatic ≥ c
  have hgreedy : ∀ (k : ℕ) (raw : List (CanonCycle n w₁ w₂)),
      (canonGraph A w₁ w₂ \ unionCycleEdges raw).card = k →
      (∀ C ∈ raw, Realizes A C.edges ∧ C.edges ⊆ canonGraph A w₁ w₂) →
      (∀ j : ℕ, (hj : j < raw.length) →
        ¬ (raw[j]'hj).edges ⊆ unionCycleEdges (raw.take j)) →
      (raw.length ≤ cyclomatic (unionCycleEdges raw)) →
      (cyclomatic (unionCycleEdges raw) < c ∨ raw.length ≤ c) →
      ∃ raw' : List (CanonCycle n w₁ w₂),
        raw'.length ≤ c ∧
        c ≤ cyclomatic (unionCycleEdges raw') ∧
        (∀ C ∈ raw', Realizes A C.edges) ∧
        (∀ j : ℕ, (hj : j < raw'.length) →
          ¬ (raw'[j]'hj).edges ⊆ unionCycleEdges (raw'.take j)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro raw hk hreal hstrict hlen_le hguard
      by_cases hdone : c ≤ cyclomatic (unionCycleEdges raw)
      · have hlen_c : raw.length ≤ c := by
          rcases hguard with hlt | hle
          · omega
          · exact hle
        exact ⟨raw, hlen_c, hdone, fun C hC => (hreal C hC).1, hstrict⟩
      · have hlt_c : cyclomatic (unionCycleEdges raw) < c := by omega
        have hsubG : unionCycleEdges raw ⊆ canonGraph A w₁ w₂ := by
          intro e he
          rw [mem_unionCycleEdges_iff] at he
          rcases he with ⟨C, hC, heC⟩
          exact (hreal C hC).2 heC
        have hne_G : (canonGraph A w₁ w₂ \ unionCycleEdges raw).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          have heq : unionCycleEdges raw = canonGraph A w₁ w₂ := Finset.Subset.antisymm hsubG hemp
          rw [heq] at hlt_c; omega
        obtain ⟨e, he_sdiff⟩ := hne_G
        rcases Finset.mem_sdiff.mp he_sdiff with ⟨heG, henotR⟩
        -- Extract a realized CanonCycle containing e
        unfold canonGraph at heG
        rcases Finset.mem_biUnion.mp heG with ⟨code, hcode, he1⟩
        rw [dif_pos hcode] at he1
        rcases Finset.mem_biUnion.mp he1 with ⟨z, hz_filt, heC⟩
        have hz_spec := (Finset.mem_filter.mp hz_filt).2
        let C : CanonCycle n w₁ w₂ := ⟨code, hcode, z, hz_spec.1⟩
        have hC_real : Realizes A C.edges := hz_spec.2
        have hC_subG : C.edges ⊆ canonGraph A w₁ w₂ := by
          intro e' he'
          unfold canonGraph
          refine Finset.mem_biUnion.mpr ⟨code, hcode, ?_⟩
          rw [dif_pos hcode]
          exact Finset.mem_biUnion.mpr ⟨z, hz_filt, he'⟩
        have hC_notR : ¬ C.edges ⊆ unionCycleEdges raw := fun h => henotR (h heC)
        have hC_cyc : cyclomatic (unionCycleEdges raw) + 1 ≤
            cyclomatic (unionCycleEdges (raw ++ [C])) := by
          rw [unionCycleEdges_append]
          have hsing : unionCycleEdges [C] = C.edges := by simp [unionCycleEdges]
          rw [hsing]
          by_cases hdisj : Disjoint C.verts (edgeVerts (unionCycleEdges raw))
          · rw [cyclomatic_union_cycle_disjoint _ C.shape C.verts_inj hdisj]
          · exact (touching_cycle_decomp _ C.shape C.verts_inj hC_notR hdisj).2.2.2.1
        have hk' : (canonGraph A w₁ w₂ \ unionCycleEdges (raw ++ [C])).card < k := by
          rw [← hk]
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxnot⟩
            refine Finset.mem_sdiff.mpr ⟨hxG, fun hxR => hxnot ?_⟩
            rw [unionCycleEdges_append]
            exact Finset.mem_union_left _ hxR
          · intro hsub
            have he_in := hsub (Finset.mem_sdiff.mpr ⟨heG, henotR⟩)
            have he_u : e ∈ unionCycleEdges (raw ++ [C]) := by
              rw [unionCycleEdges_append]
              exact Finset.mem_union_right _ (by simpa [unionCycleEdges] using heC)
            exact (Finset.mem_sdiff.mp he_in).2 he_u
        refine ih _ hk' (raw ++ [C]) rfl ?_ ?_ ?_ (Or.inr (by simp; omega))
        · intro D hD
          rcases List.mem_append.mp hD with h1 | h2
          · exact hreal D h1
          · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hC_real, hC_subG⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < raw.length
          · rw [List.getElem_append_left hlt, List.take_append_of_le_length (le_of_lt hlt)]
            exact hstrict j hlt
          · have hjeq : j = raw.length := by omega
            subst hjeq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
              List.take_left]
            exact hC_notR
        · simp only [List.length_append, List.length_singleton]; omega
  obtain ⟨raw, hraw_len, hraw_cyc, hraw_real, hraw_strict⟩ :=
    hgreedy (canonGraph A w₁ w₂).card [] (by simp [unionCycleEdges]) (by simp)
      (by intro j hj; simp at hj) (by simp [unionCycleEdges, cyclomatic, cc, ccOn, edgeVerts])
      (Or.inr (by simp))
  -- Step 2: Partition raw into disjoint cycles ds and touching chain ms (with extra invariance!)
  have hpart : ∀ (l : List (CanonCycle n w₁ w₂)),
      (∀ C ∈ l, Realizes A C.edges) →
      (∀ j : ℕ, (hj : j < l.length) → ¬ (l[j]'hj).edges ⊆ unionCycleEdges (l.take j)) →
      ∃ (ds : List (CanonCycle n w₁ w₂)) (ms : List ℕ),
        ds.length + ms.length = l.length ∧
        (∀ m ∈ ms, 1 ≤ m) ∧
        ms.sum ≤ 2 * L * ms.length ∧
        cyclomatic (unionCycleEdges l) ≤ ds.length + ms.sum ∧
        (∀ C ∈ ds, C ∈ l) ∧
        ds.Pairwise (fun C₁ C₂ => Disjoint C₁.verts C₂.verts) ∧
        (∀ extra : Finset (LEdge n), Realizes A extra →
          Disjoint (edgeVerts extra) (edgeVerts (unionCycleEdges l)) →
          HasTouchingChainTo w₁ w₂ L A (extra ∪ unionCycleEdges ds) (extra ∪ unionCycleEdges l) ms) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨[], [], by simp, by simp, by simp, by simp [unionCycleEdges, cyclomatic, cc, ccOn, edgeVerts],
        by simp, List.Pairwise.nil, fun extra hex _ => ⟨rfl, by simpa [unionCycleEdges] using hex⟩⟩
    | append_singleton l C ih =>
      intro hreal hstrict
      have hreal_l : ∀ D ∈ l, Realizes A D.edges := fun D hD => hreal D (List.mem_append_left _ hD)
      have hC_real : Realizes A C.edges := hreal C (List.mem_append_right _ (by simp))
      have hstrict_l : ∀ j : ℕ, (hj : j < l.length) → ¬ (l[j]'hj).edges ⊆ unionCycleEdges (l.take j) := by
        intro j hj
        have h := hstrict j (by simp; omega)
        rwa [List.getElem_append_left hj, List.take_append_of_le_length (le_of_lt hj)] at h
      have hC_not : ¬ C.edges ⊆ unionCycleEdges l := by
        have h := hstrict l.length (by simp)
        simpa [List.getElem_append_right le_rfl, List.take_left] using h
      obtain ⟨ds, ms, hlen, hms_pos, hms_sum, hcyc_le, hds_sub, hds_pw, hchain⟩ :=
        ih hreal_l hstrict_l
      have hunion_lC : unionCycleEdges (l ++ [C]) = unionCycleEdges l ∪ C.edges := by
        rw [unionCycleEdges_append]; simp [unionCycleEdges]
      by_cases hdisj : Disjoint C.verts (edgeVerts (unionCycleEdges l))
      · refine ⟨C :: ds, ms, ?_, hms_pos, hms_sum, ?_, ?_, ?_, ?_⟩
        · simp; omega
        · rw [hunion_lC, cyclomatic_union_cycle_disjoint _ C.shape C.verts_inj hdisj]
          simp; omega
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hD'
          · exact List.mem_append_right _ (by simp)
          · exact List.mem_append_left _ (hds_sub D hD')
        · refine List.Pairwise.cons (fun D hD => ?_) hds_pw
          have hD_sub : D.verts ⊆ edgeVerts (unionCycleEdges l) :=
            edgeVerts_mono (fun e he => (mem_unionCycleEdges_iff l e).mpr ⟨D, hds_sub D hD, he⟩)
          exact Disjoint.mono_right hD_sub hdisj
        · intro extra hex hdisjEx
          have hdisjEx' : Disjoint (edgeVerts (extra ∪ C.edges)) (edgeVerts (unionCycleEdges l)) := by
            rw [edgeVerts_union, Finset.disjoint_union_left]
            exact ⟨Disjoint.mono_right (by rw [hunion_lC, edgeVerts_union]; exact Finset.subset_union_left) hdisjEx,
                   hdisj⟩
          have hex' : Realizes A (extra ∪ C.edges) := fun e he => by
            rcases Finset.mem_union.mp he with h1 | h2
            · exact hex e h1
            · exact hC_real e h2
          have hch := hchain (extra ∪ C.edges) hex' hdisjEx'
          have hleft : extra ∪ unionCycleEdges (C :: ds) = (extra ∪ C.edges) ∪ unionCycleEdges ds := by
            have : unionCycleEdges (C :: ds) = C.edges ∪ unionCycleEdges ds := by
              have := unionCycleEdges_append [C] ds; simpa [unionCycleEdges] using this
            rw [this, Finset.union_assoc]
          have hright : extra ∪ unionCycleEdges (l ++ [C]) = (extra ∪ C.edges) ∪ unionCycleEdges l := by
            rw [hunion_lC]; ext e; simp; tauto
          rw [hleft, hright]
          exact hch
      · set m := (arcStarts (unionCycleEdges l) C.shape C.verts_fn).card
        have hdec := touching_cycle_decomp (unionCycleEdges l) C.shape C.verts_inj hC_not hdisj
        have hm_le : m ≤ 2 * L := by
          calc m ≤ (Finset.univ : Finset (Fin C.shape.len)).card := Finset.card_filter_le _ _
            _ = C.shape.len := by simp
            _ ≤ 2 * L := codeToShape_len_le hw1 hw2 C.code C.code_mem
        refine ⟨ds, ms ++ [m], ?_, ?_, ?_, ?_, ?_, hds_pw, ?_⟩
        · simp; omega
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hms_pos x h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hdec.1
        · simp only [List.sum_append, List.sum_singleton, List.length_append, List.length_singleton]
          have : 2 * L * (ms.length + 1) = 2 * L * ms.length + 2 * L := by ring
          omega
        · rw [hunion_lC, List.sum_append, List.sum_singleton]
          have hstep : cyclomatic (unionCycleEdges l ∪ C.edges) ≤ cyclomatic (unionCycleEdges l) + m :=
            hdec.2.2.2.2
          omega
        · intro D hD; exact List.mem_append_left _ (hds_sub D hD)
        · intro extra hex hdisjEx
          have hreal_l_union : Realizes A (unionCycleEdges l) := fun e he => by
            rcases (mem_unionCycleEdges_iff l e).mp he with ⟨D, hDl, heD⟩
            exact hreal_l D hDl e heD
          have hdisjEx_l : Disjoint (edgeVerts extra) (edgeVerts (unionCycleEdges l)) :=
            Disjoint.mono_right (by rw [hunion_lC, edgeVerts_union]; exact Finset.subset_union_left) hdisjEx
          have hch1 := hchain extra hex hdisjEx_l
          have hch2 := hasTouchingChainTo_single hw1 hw2 C hreal_l_union hex hC_real hC_not hdisj
            (by rwa [hunion_lC, edgeVerts_union] at hdisjEx)
          rw [hunion_lC]
          exact hasTouchingChainTo_append hch1 hch2
  obtain ⟨ds, ms, hlen, hms_pos, hms_sum, hcyc_le, _, hds_pw, hchain⟩ :=
    hpart raw hraw_real hraw_strict
  -- Step 3: Sort ds by minVert into f ∈ sortedDisjTuples ds.length
  set s₁ := ds.length
  have hpw_fin : ∀ i j : Fin s₁, i ≠ j → Disjoint (ds[i.1]'i.2).verts (ds[j.1]'j.2).verts := by
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hds_pw i.1 j.1 i.2 j.2 hlt
    · exact (List.pairwise_iff_getElem.mp hds_pw j.1 i.1 j.2 i.2 hlt).symm
  have hmin_inj : Function.Injective (fun i : Fin s₁ => (ds[i.1]'i.2).minVert) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hdisj := hpw_fin i j hne
    have hmi : (ds[i.1]'i.2).minVert ∈ (ds[i.1]'i.2).verts := Finset.min'_mem _ _
    have hmj : (ds[j.1]'j.2).minVert ∈ (ds[j.1]'j.2).verts := Finset.min'_mem _ _
    rw [hij] at hmi
    exact Finset.disjoint_left.mp hdisj hmi hmj
  let minVals : Finset (Fin n) := (Finset.univ : Finset (Fin s₁)).image (fun i => (ds[i.1]'i.2).minVert)
  have hcard_min : minVals.card = s₁ := by
    dsimp [minVals]
    rw [Finset.card_image_of_injective _ hmin_inj, Finset.card_univ, Fintype.card_fin]
  let iso : Fin s₁ ≃o minVals := minVals.orderIsoOfFin hcard_min
  let idx : Fin s₁ → Fin s₁ := fun k =>
    Classical.choose (Finset.mem_image.mp (iso k).2)
  have hidx_spec : ∀ k : Fin s₁, (ds[(idx k).1]'(idx k).2).minVert = (iso k).1 := fun k =>
    (Classical.choose_spec (Finset.mem_image.mp (iso k).2)).2
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ heq
    have h1 : (iso k₁).1 = (iso k₂).1 := by rw [← hidx_spec k₁, ← hidx_spec k₂, heq]
    exact iso.injective (Subtype.ext h1)
  have hidx_surj : Function.Surjective idx := Finite.injective_iff_surjective.mp hidx_inj
  let f : Fin s₁ → CanonCycle n w₁ w₂ := fun k => ds[(idx k).1]'(idx k).2
  have hf_mem : f ∈ sortedDisjTuples n w₁ w₂ s₁ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro k₁ k₂ hne
      exact hpw_fin (idx k₁) (idx k₂) (fun h => hne (hidx_inj h))
    · intro k₁ k₂ hlt
      show (ds[(idx k₁).1]'(idx k₁).2).minVert < (ds[(idx k₂).1]'(idx k₂).2).minVert
      rw [hidx_spec k₁, hidx_spec k₂]
      exact iso.strictMono hlt
  have hunion_f : unionCycleEdges (List.ofFn f) = unionCycleEdges ds := by
    ext e
    rw [mem_unionCycleEdges_iff, mem_unionCycleEdges_iff]
    constructor
    · rintro ⟨C, hC, heC⟩
      rw [List.mem_ofFn] at hC
      rcases hC with ⟨k, rfl⟩
      exact ⟨f k, List.getElem_mem (idx k).2, heC⟩
    · rintro ⟨C, hC, heC⟩
      rcases List.mem_iff_getElem.mp hC with ⟨j, hj, rfl⟩
      obtain ⟨k, hk⟩ := hidx_surj ⟨j, hj⟩
      refine ⟨f k, List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      dsimp [f]; rw [hk]; exact heC
  have hch_empty := hchain ∅ (by intro e he; simp at he) (by simp [edgeVerts])
  rw [Finset.empty_union, ← hunion_f] at hch_empty
  refine ⟨s₁, by omega, f, hf_mem, ms, hms_pos, by omega, by omega, ?_, hasTouchingChain_of_to hch_empty⟩
  calc ms.sum ≤ 2 * L * ms.length := hms_sum
    _ ≤ 2 * L * c := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * c * L := by ring

/-- Lemma 2.2(2) (Per-Pair Cyclomatic Tail Bound):
for fixed `w₁ ≠ w₂` of length `≤ L` (`1 ≤ L`, `1 ≤ c`) with `96 c² L⁶ / n ≤ 1/2`,
`P(M*(G*(w₁, w₂)) ≥ c) ≤ 2 ∑_{s₁=0}^c ((3 L²)^{s₁} / s₁!) (96 c² L⁶ / n)^{c - s₁}`. -/
private lemma prob_cyclomatic_ge_c {n L c : ℕ} [NeZero n] {w₁ w₂ : List Bool}
    (hL : 1 ≤ L) (hc : 1 ≤ c) (hw1 : w₁.length ≤ L) (hw2 : w₂.length ≤ L)
    (hr : 96 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ) ≤ 1 / 2) :
    (dfaProb n).prob (fun A => c ≤ cyclomatic (canonGraph A w₁ w₂)) ≤
      2 * ∑ s₁ ∈ Finset.range (c + 1),
        ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) *
          (96 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)) ^ (c - s₁) := by
  classical
  set r : ℝ := 96 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)
  set rhalf : ℝ := 48 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)
  have hr_eq : r = 2 * rhalf := by dsimp [r, rhalf]; ring
  have hr_nn : 0 ≤ r := by positivity
  -- Union bound over s₁ ∈ range (c + 1)
  let EvS1 : ℕ → BinaryDFA n → Prop := fun s₁ A =>
    ∃ M ∈ Finset.Icc (c - s₁) (2 * c * L),
      ∃ ms ∈ (compositions M).filter (fun ms => s₁ + ms.length ≤ c),
        ∃ f ∈ sortedDisjTuples n w₁ w₂ s₁,
          HasTouchingChain w₁ w₂ L A (unionCycleEdges (List.ofFn f)) ms
  have hmono_s1 : (dfaProb n).prob (fun A => c ≤ cyclomatic (canonGraph A w₁ w₂)) ≤
      ∑ s₁ ∈ Finset.range (c + 1), (dfaProb n).prob (EvS1 s₁) := by
    refine le_trans (FinProb.prob_mono _ (E₂ := fun A => ∃ s₁ ∈ Finset.range (c + 1), EvS1 s₁ A)
      (fun A hA => ?_)) (FinProb.prob_exists_finset_le _ _ _)
    obtain ⟨s₁, hs₁_le, f, hf, ms, hms_pos, hlen_c, hsum_ge, hsum_le, hch⟩ :=
      exists_witness_of_cyclomatic_ge hw1 hw2 hc A hA
    refine ⟨s₁, Finset.mem_range.mpr (by omega), ms.sum, Finset.mem_Icc.mpr ⟨hsum_ge, hsum_le⟩,
      ms, Finset.mem_filter.mpr ⟨(mem_compositions_iff ms.sum ms).mpr ⟨hms_pos, rfl⟩, hlen_c⟩,
      f, hf, hch⟩
  have heach_s1 : ∀ s₁ ∈ Finset.range (c + 1),
      (dfaProb n).prob (EvS1 s₁) ≤
        2 * (((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁)) := by
    intro s₁ hs₁
    have hs₁_le : s₁ ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    have hM_sum : (dfaProb n).prob (EvS1 s₁) ≤
        ∑ M ∈ Finset.Icc (c - s₁) (2 * c * L),
          ∑ ms ∈ (compositions M).filter (fun ms => s₁ + ms.length ≤ c),
            ∑ f ∈ sortedDisjTuples n w₁ w₂ s₁,
              (dfaProb n).prob (fun A =>
                HasTouchingChain w₁ w₂ L A (unionCycleEdges (List.ofFn f)) ms) := by
      refine le_trans (FinProb.prob_exists_finset_le _ _ _) (Finset.sum_le_sum (fun M _ => ?_))
      refine le_trans (FinProb.prob_exists_finset_le _ _ _) (Finset.sum_le_sum (fun ms _ => ?_))
      exact FinProb.prob_exists_finset_le _ _ _
    have hM_bound : ∀ M ∈ Finset.Icc (c - s₁) (2 * c * L),
        ∑ ms ∈ (compositions M).filter (fun ms => s₁ + ms.length ≤ c),
          ∑ f ∈ sortedDisjTuples n w₁ w₂ s₁,
            (dfaProb n).prob (fun A =>
              HasTouchingChain w₁ w₂ L A (unionCycleEdges (List.ofFn f)) ms) ≤
        ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ M := by
      intro M _
      have hms_each : ∀ ms ∈ (compositions M).filter (fun ms => s₁ + ms.length ≤ c),
          ∑ f ∈ sortedDisjTuples n w₁ w₂ s₁,
            (dfaProb n).prob (fun A =>
              HasTouchingChain w₁ w₂ L A (unionCycleEdges (List.ofFn f)) ms) ≤
          ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * rhalf ^ M := by
        intro ms hms
        rcases Finset.mem_filter.mp hms with ⟨hms_comp, hlen_c⟩
        rcases (mem_compositions_iff M ms).mp hms_comp with ⟨hms_pos, hms_sum⟩
        have hf_each : ∀ f ∈ sortedDisjTuples n w₁ w₂ s₁,
            (dfaProb n).prob (fun A =>
              HasTouchingChain w₁ w₂ L A (unionCycleEdges (List.ofFn f)) ms) ≤
            ((n : ℝ)⁻¹) ^ (unionCycleEdges (List.ofFn f)).card * rhalf ^ M := by
          intro f _
          have hVbound : (edgeVerts (unionCycleEdges (List.ofFn f))).card + 2 * L * ms.length ≤ 2 * c * L := by
            have h1 := edgeVerts_unionCycleEdges_card_le hw1 hw2 (List.ofFn f)
            rw [List.length_ofFn] at h1
            have h2 : 2 * L * s₁ + 2 * L * ms.length = 2 * L * (s₁ + ms.length) := by ring
            have h3 : 2 * L * (s₁ + ms.length) ≤ 2 * L * c := Nat.mul_le_mul_left _ hlen_c
            have h4 : 2 * L * c = 2 * c * L := by ring
            omega
          have hb := prob_hasTouchingChain_le hL hc hw1 hw2 ms hms_pos
            (unionCycleEdges (List.ofFn f)) hVbound
          rwa [hms_sum] at hb
        calc ∑ f ∈ sortedDisjTuples n w₁ w₂ s₁, _
            ≤ ∑ f ∈ sortedDisjTuples n w₁ w₂ s₁,
                ((n : ℝ)⁻¹) ^ (unionCycleEdges (List.ofFn f)).card * rhalf ^ M :=
              Finset.sum_le_sum hf_each
          _ = (∑ f ∈ sortedDisjTuples n w₁ w₂ s₁,
                ((n : ℝ)⁻¹) ^ (unionCycleEdges (List.ofFn f)).card) * rhalf ^ M := by
              rw [Finset.sum_mul]
          _ ≤ ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * rhalf ^ M := by
              gcongr; exact sum_sortedDisjTuples_le hL hw1 hw2 s₁
      calc ∑ ms ∈ (compositions M).filter (fun ms => s₁ + ms.length ≤ c), _
          ≤ ∑ _ms ∈ (compositions M).filter (fun ms => s₁ + ms.length ≤ c),
              ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * rhalf ^ M :=
            Finset.sum_le_sum hms_each
        _ = (((compositions M).filter (fun ms => s₁ + ms.length ≤ c)).card : ℝ) *
              (((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * rhalf ^ M) := by simp
        _ ≤ (2 : ℝ) ^ M * (((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * rhalf ^ M) := by
            gcongr
            have hcard : ((compositions M).filter (fun ms => s₁ + ms.length ≤ c)).card ≤ 2 ^ M :=
              le_trans (Finset.card_filter_le _ _) (card_compositions_le M)
            exact_mod_cast hcard
        _ = ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ M := by
            rw [hr_eq, mul_pow]; ring
    -- Geometric series bound: ∑_{M = c - s₁}^{2 c L} r^M ≤ 2 * r^(c - s₁)
    have hgeom : ∑ M ∈ Finset.Icc (c - s₁) (2 * c * L), r ^ M ≤ 2 * r ^ (c - s₁) := by
      have hgeom_std : ∀ K : ℕ, ∑ k ∈ Finset.range K, r ^ k ≤ 2 := by
        intro K
        calc ∑ k ∈ Finset.range K, r ^ k
            ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k :=
              Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ hr_nn hr k)
          _ ≤ 2 := by
              clear * -
              induction K with
              | zero => norm_num
              | succ K ih =>
                -- exact formula: ∑_{k < K} (1/2)^k = 2 - 2 * (1/2)^K ≤ 2
                have hform : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
                  intro m
                  induction m with
                  | zero => norm_num
                  | succ m ihm =>
                    rw [Finset.sum_range_succ, ihm, pow_succ]
                    ring
                rw [hform]
                have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (K + 1) := by positivity
                linarith
      by_cases hle : c - s₁ ≤ 2 * c * L
      · have hsum_shift : ∑ M ∈ Finset.Icc (c - s₁) (2 * c * L), r ^ M =
            r ^ (c - s₁) * ∑ k ∈ Finset.range (2 * c * L - (c - s₁) + 1), r ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun M _ => M - (c - s₁)) ?_ ?_ ?_ ?_
          · intro M hM; rcases Finset.mem_Icc.mp hM with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
          · intro M₁ h1 M₂ h2 heq
            rcases Finset.mem_Icc.mp h1 with ⟨h1a, _⟩
            rcases Finset.mem_Icc.mp h2 with ⟨h2a, _⟩
            omega
          · intro k hk
            have hk' := Finset.mem_range.mp hk
            exact ⟨(c - s₁) + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro M hM
            rcases Finset.mem_Icc.mp hM with ⟨h1, _⟩
            rw [← pow_add, Nat.add_sub_of_le h1]
        rw [hsum_shift]
        have := hgeom_std (2 * c * L - (c - s₁) + 1)
        calc r ^ (c - s₁) * ∑ k ∈ Finset.range (2 * c * L - (c - s₁) + 1), r ^ k
            ≤ r ^ (c - s₁) * 2 := mul_le_mul_of_nonneg_left this (pow_nonneg hr_nn _)
          _ = 2 * r ^ (c - s₁) := mul_comm _ _
      · have hemp : Finset.Icc (c - s₁) (2 * c * L) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        positivity
    calc (dfaProb n).prob (EvS1 s₁)
        ≤ ∑ M ∈ Finset.Icc (c - s₁) (2 * c * L),
            ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ M :=
          le_trans hM_sum (Finset.sum_le_sum hM_bound)
      _ = ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) *
            ∑ M ∈ Finset.Icc (c - s₁) (2 * c * L), r ^ M := by rw [← Finset.mul_sum]
      _ ≤ ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * (2 * r ^ (c - s₁)) := by gcongr
      _ = 2 * (((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁)) := by ring
  calc (dfaProb n).prob (fun A => c ≤ cyclomatic (canonGraph A w₁ w₂))
      ≤ ∑ s₁ ∈ Finset.range (c + 1),
          2 * (((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁)) :=
        le_trans hmono_s1 (Finset.sum_le_sum heach_s1)
    _ = 2 * ∑ s₁ ∈ Finset.range (c + 1),
          ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁) := by
        rw [← Finset.mul_sum]

/-! ### Numerical Ledger Bounds for `n ≥ N₀ = 2^500` & Proof of `prob_not_G_cyc_Lmax` -/

private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma pow_div_factorial_le_exp_nat (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
  exact le_trans hle hsum

/-- Finite set of all binary words of length `≤ L`. -/
private def wordsLe (L : ℕ) : Finset (List Bool) :=
  (Finset.range (L + 1)).biUnion (fun len => (Finset.univ : Finset (Fin len → Bool)).image List.ofFn)

private lemma mem_wordsLe {L : ℕ} {w : List Bool} : w ∈ wordsLe L ↔ w.length ≤ L := by
  simp only [wordsLe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨len, hlen, f, rfl⟩; simp; omega
  · intro hw
    refine ⟨w.length, Nat.lt_succ_of_le hw, fun i => w[i.1], List.ofFn_getElem⟩

private lemma card_wordsLe (L : ℕ) : (wordsLe L).card ≤ 2 ^ (L + 1) := by
  calc (wordsLe L).card
      ≤ ∑ len ∈ Finset.range (L + 1), ((Finset.univ : Finset (Fin len → Bool)).image List.ofFn).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ len ∈ Finset.range (L + 1), 2 ^ len := by
        gcongr with len _
        exact le_trans Finset.card_image_le (by simp)
    _ ≤ 2 ^ (L + 1) := by
        induction L with
        | zero => simp
        | succ L ih =>
          rw [Finset.sum_range_succ, pow_succ]
          omega

private lemma rpow_lb_of_N0 {n : ℕ} (hn : N0 ≤ n) (k : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (hk : (k : ℝ) ≤ 500 * α) : (2 : ℝ) ^ k ≤ (n : ℝ) ^ α := by
  have hn_ge_2_500 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by
    have : N0 ≤ n := hn
    unfold N0 at this
    exact_mod_cast this
  have h1 : (2 : ℝ) ^ k = ((2 : ℝ) ^ (k : ℝ)) := (Real.rpow_natCast 2 k).symm
  have h2 : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (500 * α) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
  have h3 : (2 : ℝ) ^ (500 * α) = ((2 : ℝ) ^ (500 : ℕ)) ^ α := by
    rw [← Real.rpow_natCast 2 500, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4 : ((2 : ℝ) ^ (500 : ℕ)) ^ α ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hn_ge_2_500 hα
  exact le_trans (le_trans (le_trans h1.le h2) h3.le) h4

/-- Lemma 2.2(2) (Simultaneous High-Probability Bound): for `n ≥ N₀ = 2^500`,
`P(G_cyc(L_max)^c) ≤ n^{-10}`. -/
theorem prob_not_G_cyc_Lmax (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    (dfaProb n).prob (fun A => ¬ goodCycleEvent n (L_max n) A) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  set L := L_max n
  set c := c_cyc n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hrpow_lb : ∀ (k : ℕ) (α : ℝ), 0 ≤ α → (k : ℝ) ≤ 500 * α → (2 : ℝ) ^ k ≤ (n : ℝ) ^ α :=
    rpow_lb_of_N0 hn
  have hn_ge_2 : (2 : ℝ) ≤ (n : ℝ) := by
    have := hrpow_lb 1 1 (by norm_num) (by norm_num)
    simpa using this
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge_2]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith only [this]
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_gt]
  have hlogn_ge : 346 ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hlog2n_ge : 500 ≤ log2Real n := log2Real_ge_500 hn
  -- Bounds on L and c
  have hL1 : 1 ≤ L := by
    unfold L L_max
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    have hmax : (2 : ℝ) ≤ max 2 (log2Real n) := le_max_left _ _
    have hlogm : 0 < Real.log (max 2 (log2Real n)) := Real.log_pos (by linarith only [hmax])
    positivity
  have hc1 : 1 ≤ c := by
    unfold c c_cyc
    refine Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ?_).ne'
    exact Real.rpow_pos_of_pos hn_pos _
  have hc_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (c : ℝ) := Nat.le_ceil _
  have hc_le : (c : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (c : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hn_ge_1 (by norm_num)
    linarith only [h1, h2]
  have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256) := by
    have hlogn_ub : Real.log (n : ℝ) ≤ 64 * (n : ℝ) ^ ((1 : ℝ) / 64) := by
      have := log_le_rpow_div hn_pos (show (0 : ℝ) < 1 / 64 by norm_num)
      linarith only [this]
    have hlog2n_ub : log2Real n ≤ 128 * (n : ℝ) ^ ((1 : ℝ) / 64) := by
      unfold log2Real
      rw [div_le_iff₀ hlog2_pos]
      have hnn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 64) := by positivity
      nlinarith only [hlogn_ub, hlog2_gt, hnn]
    have hmax_eq : max (2 : ℝ) (log2Real n) = log2Real n := max_eq_right (by linarith only [hlog2n_ge])
    have hlog2n_pos : 0 < log2Real n := by linarith only [hlog2n_ge]
    have hll_ub : Real.log (max 2 (log2Real n)) / Real.log 2 ≤ 32 * (n : ℝ) ^ ((1 : ℝ) / 256) := by
      rw [hmax_eq]
      have h1 : Real.log (log2Real n) ≤ 4 * (log2Real n) ^ ((1 : ℝ) / 4) := by
        have := log_le_rpow_div hlog2n_pos (show (0 : ℝ) < 1 / 4 by norm_num)
        linarith only [this]
      have h2 : (log2Real n) ^ ((1 : ℝ) / 4) ≤ (128 * (n : ℝ) ^ ((1 : ℝ) / 64)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hlog2n_pos.le hlog2n_ub (by norm_num)
      have h3 : (128 * (n : ℝ) ^ ((1 : ℝ) / 64)) ^ ((1 : ℝ) / 4) =
          (128 : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 256) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le]
        norm_num
      have h128 : (128 : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 := by
        have h4 : (256 : ℝ) ^ ((1 : ℝ) / 4) = 4 := by
          rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        calc (128 : ℝ) ^ ((1 : ℝ) / 4)
            ≤ (256 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 4 := h4
      have hnn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 256) := by positivity
      have hlog_le : Real.log (log2Real n) ≤ 16 * (n : ℝ) ^ ((1 : ℝ) / 256) := by
        nlinarith only [h1, h2, h3, h128, hnn]
      rw [div_le_iff₀ hlog2_pos]
      nlinarith only [hlog_le, hlog2_gt, hnn]
    have hprod : 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) ≤
        (2 : ℝ) ^ (20 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256) := by
      have h5 : (n : ℝ) ^ ((1 : ℝ) / 64) * (n : ℝ) ^ ((1 : ℝ) / 256) = (n : ℝ) ^ ((5 : ℝ) / 256) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hcoef : (175 : ℝ) * 128 * 32 ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
      have hnn1 : 0 ≤ log2Real n := by linarith only [hlog2n_ge]
      have hnn2 : 0 ≤ Real.log (max 2 (log2Real n)) / Real.log 2 := by
        rw [hmax_eq]
        exact div_nonneg (Real.log_nonneg (by linarith only [hlog2n_ge])) hlog2_pos.le
      calc 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2)
          ≤ 175 * (128 * (n : ℝ) ^ ((1 : ℝ) / 64)) * (32 * (n : ℝ) ^ ((1 : ℝ) / 256)) := by
            gcongr
        _ = (175 * 128 * 32) * ((n : ℝ) ^ ((1 : ℝ) / 64) * (n : ℝ) ^ ((1 : ℝ) / 256)) := by ring
        _ = (175 * 128 * 32) * (n : ℝ) ^ ((5 : ℝ) / 256) := by rw [h5]
        _ ≤ (2 : ℝ) ^ (20 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256) := by gcongr
    have hceil : (L : ℝ) < 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) + 1 :=
      Nat.ceil_lt_add_one (by
        rw [hmax_eq]
        have : 0 ≤ Real.log (log2Real n) := Real.log_nonneg (by linarith only [hlog2n_ge])
        positivity)
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 256) := Real.one_le_rpow hn_ge_1 (by norm_num)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
      nlinarith only [h1, h2]
    have h21 : (2 : ℝ) ^ (20 : ℕ) + (2 : ℝ) ^ (20 : ℕ) = (2 : ℝ) ^ (21 : ℕ) := by norm_num
    linarith only [hprod, hceil, hone, h21]
  -- Step 1: r = 96 c² L⁶ / n ≤ n^{-1/16} ≤ 1/2
  set r : ℝ := 96 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 / (n : ℝ)
  have hr_le_rpow : r ≤ (n : ℝ) ^ (-(1 : ℝ) / 16) := by
    have hc2 : (c : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (c : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by gcongr
        _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by ring
        _ = 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
    have hL6 : (L : ℝ) ^ 6 ≤ (2 : ℝ) ^ (126 : ℕ) * (n : ℝ) ^ ((30 : ℝ) / 256) := by
      calc (L : ℝ) ^ 6 ≤ ((2 : ℝ) ^ (21 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256)) ^ 6 := by gcongr
        _ = ((2 : ℝ) ^ (21 : ℕ)) ^ 6 * ((n : ℝ) ^ ((5 : ℝ) / 256)) ^ (6 : ℕ) := by ring
        _ = (2 : ℝ) ^ (126 : ℕ) * (n : ℝ) ^ ((30 : ℝ) / 256) := by
            rw [← pow_mul, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
    have h2_135 : (2 : ℝ) ^ (135 : ℕ) ≤ (n : ℝ) ^ ((82 : ℝ) / 256) :=
      hrpow_lb 135 (82 / 256) (by norm_num) (by norm_num)
    have h96 : (96 : ℝ) * 4 * (2 : ℝ) ^ (126 : ℕ) ≤ (2 : ℝ) ^ (135 : ℕ) := by
      have h1 : (96 : ℝ) * 4 ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
      calc (96 : ℝ) * 4 * (2 : ℝ) ^ (126 : ℕ) ≤ (2 : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (126 : ℕ) := by gcongr
        _ = (2 : ℝ) ^ (135 : ℕ) := by rw [← pow_add]
    have hnum : 96 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 ≤ (n : ℝ) ^ ((15 : ℝ) / 16) := by
      calc 96 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6
          ≤ 96 * (4 * (n : ℝ) ^ ((1 : ℝ) / 2)) * ((2 : ℝ) ^ (126 : ℕ) * (n : ℝ) ^ ((30 : ℝ) / 256)) := by
            gcongr
        _ = (96 * 4 * (2 : ℝ) ^ (126 : ℕ)) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((30 : ℝ) / 256)) := by ring
        _ ≤ (2 : ℝ) ^ (135 : ℕ) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((30 : ℝ) / 256)) := by gcongr
        _ ≤ (n : ℝ) ^ ((82 : ℝ) / 256) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((30 : ℝ) / 256)) := by gcongr
        _ = (n : ℝ) ^ ((15 : ℝ) / 16) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [div_le_iff₀ hn_pos]
    calc 96 * (c : ℝ) ^ 2 * (L : ℝ) ^ 6 ≤ (n : ℝ) ^ ((15 : ℝ) / 16) := hnum
      _ = (n : ℝ) ^ (-(1 : ℝ) / 16) * (n : ℝ) := by
          rw [show (n : ℝ) ^ (-(1 : ℝ) / 16) * (n : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 16) * (n : ℝ) ^ (1 : ℝ) by
                rw [Real.rpow_one],
              ← Real.rpow_add hn_pos]
          congr 1; norm_num
  have hr_half : r ≤ 1 / 2 := by
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := by
      have := hrpow_lb 1 (1 / 16) (by norm_num) (by norm_num); simpa using this
    have hinv : (n : ℝ) ^ (-(1 : ℝ) / 16) ≤ 1 / 2 := by
      rw [show -(1 : ℝ) / 16 = -((1 : ℝ) / 16) by ring, Real.rpow_neg hn_pos.le]
      simpa [one_div] using inv_anti₀ (by norm_num) h2_le
    exact le_trans hr_le_rpow hinv
  -- Step 2: Reduction from ¬ goodCycleEvent to ∃ w₁ ≠ w₂ ∈ wordsLe L, c ≤ cyclomatic (canonGraph A w₁ w₂)
  let badPairs := (wordsLe L ×ˢ wordsLe L).filter (fun p => p.1 ≠ p.2)
  have hsub_ev : (dfaProb n).prob (fun A => ¬ goodCycleEvent n L A) ≤
      ∑ p ∈ badPairs, (dfaProb n).prob (fun A => c ≤ cyclomatic (canonGraph A p.1 p.2)) := by
    refine le_trans (FinProb.prob_mono _
      (E₂ := fun A => ∃ p ∈ badPairs, c ≤ cyclomatic (canonGraph A p.1 p.2)) (fun A hA => ?_))
      (FinProb.prob_exists_finset_le _ _ _)
    by_contra hnone
    push Not at hnone
    apply hA
    refine ⟨fun u hu1 huL => ?_, fun w₁ w₂ hne hw1 hw2 K hK => ?_⟩
    · have hpair : (u, ([] : List Bool)) ∈ badPairs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_wordsLe.mpr huL, mem_wordsLe.mpr (by simp)⟩, ?_⟩
        intro h; dsimp at h; rw [h] at hu1; simp at hu1
      have hlt := hnone (u, []) hpair
      exact le_trans (card_fixSet_le_cyclomatic A hu1) (Nat.mul_le_mul_left _ (le_of_lt hlt))
    · have hpair : (w₁, w₂) ∈ badPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_wordsLe.mpr hw1, mem_wordsLe.mpr hw2⟩, hne⟩
      have hlt := hnone (w₁, w₂) hpair
      exact le_trans (card_collSet_le_cyclomatic A hne hw1 hw2 hK)
        (Nat.mul_le_mul_left _ (le_of_lt hlt))
  -- Step 3: Bound the per-pair sum by splitting at s₁ ≤ c / 2 vs s₁ > c / 2
  have h3L2_ub : 3 * (L : ℝ) ^ 2 ≤ (1 / 16 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hL2 : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ (42 : ℕ) * (n : ℝ) ^ ((10 : ℝ) / 256) := by
      calc (L : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (21 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256)) ^ 2 := by gcongr
        _ = (2 : ℝ) ^ (42 : ℕ) * ((n : ℝ) ^ ((5 : ℝ) / 256)) ^ (2 : ℕ) := by ring
        _ = (2 : ℝ) ^ (42 : ℕ) * (n : ℝ) ^ ((10 : ℝ) / 256) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
    have h2_48 : (2 : ℝ) ^ (48 : ℕ) ≤ (n : ℝ) ^ ((54 : ℝ) / 256) :=
      hrpow_lb 48 (54 / 256) (by norm_num) (by norm_num)
    have h48 : (48 : ℝ) * (2 : ℝ) ^ (42 : ℕ) ≤ (2 : ℝ) ^ (48 : ℕ) := by
      have : (48 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num
      calc (48 : ℝ) * (2 : ℝ) ^ (42 : ℕ) ≤ (2 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (42 : ℕ) := by gcongr
        _ = (2 : ℝ) ^ (48 : ℕ) := by rw [← pow_add]
    have hprod : 48 * (L : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      calc 48 * (L : ℝ) ^ 2 ≤ 48 * ((2 : ℝ) ^ (42 : ℕ) * (n : ℝ) ^ ((10 : ℝ) / 256)) := by gcongr
        _ = (48 * (2 : ℝ) ^ (42 : ℕ)) * (n : ℝ) ^ ((10 : ℝ) / 256) := by ring
        _ ≤ (2 : ℝ) ^ (48 : ℕ) * (n : ℝ) ^ ((10 : ℝ) / 256) := by gcongr
        _ ≤ (n : ℝ) ^ ((54 : ℝ) / 256) * (n : ℝ) ^ ((10 : ℝ) / 256) := by gcongr
        _ = (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    linarith only [hprod]
  have hsum_bound : ∑ s₁ ∈ Finset.range (c + 1),
      ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁) ≤
      Real.exp (-((c : ℝ) / 4)) := by
    have hsplit : ∑ s₁ ∈ Finset.range (c + 1),
        ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁) =
        (∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => s₁ ≤ c / 2),
          ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁)) +
        (∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => ¬ s₁ ≤ c / 2),
          ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    -- Part 1: s₁ ≤ c / 2
    have hpart1 : ∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => s₁ ≤ c / 2),
        ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁) ≤
        Real.exp (-((c : ℝ) / 2)) := by
      have hterm : ∀ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => s₁ ≤ c / 2),
          ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁) ≤
          ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * (n : ℝ) ^ (-(c : ℝ) / 32) := by
        intro s₁ hs₁
        have hle : s₁ ≤ c / 2 := (Finset.mem_filter.mp hs₁).2
        have hcs : (c : ℝ) / 2 ≤ ((c - s₁ : ℕ) : ℝ) := by
          have : c ≤ 2 * (c - s₁) := by omega
          have hreal : (c : ℝ) ≤ 2 * ((c - s₁ : ℕ) : ℝ) := by exact_mod_cast this
          linarith only [hreal]
        have hr_pow : r ^ (c - s₁) ≤ (n : ℝ) ^ (-(c : ℝ) / 32) := by
          calc r ^ (c - s₁) ≤ ((n : ℝ) ^ (-(1 : ℝ) / 16)) ^ (c - s₁) :=
                pow_le_pow_left₀ (by positivity) hr_le_rpow _
            _ = (n : ℝ) ^ (-(1 : ℝ) / 16 * ((c - s₁ : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            _ ≤ (n : ℝ) ^ (-(c : ℝ) / 32) := by
                refine Real.rpow_le_rpow_of_exponent_le hn_ge_1 ?_
                linarith only [hcs]
        gcongr
      have hexp_sum : ∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => s₁ ≤ c / 2),
          (3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ) ≤ Real.exp (3 * (L : ℝ) ^ 2) := by
        calc ∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => s₁ ≤ c / 2),
              (3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)
            ≤ ∑ s₁ ∈ Finset.range (c + 1), (3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ ≤ Real.exp (3 * (L : ℝ) ^ 2) := Real.sum_le_exp_of_nonneg (by positivity) (c + 1)
      have harg : 3 * (L : ℝ) ^ 2 - (c : ℝ) / 32 * Real.log (n : ℝ) ≤ -((c : ℝ) / 2) := by
        have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
        nlinarith only [h3L2_ub, hc_ge, hlogn_ge, hc_nn]
      calc ∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => s₁ ≤ c / 2), _
          ≤ ∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => s₁ ≤ c / 2),
              ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * (n : ℝ) ^ (-(c : ℝ) / 32) :=
            Finset.sum_le_sum hterm
        _ = (∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => s₁ ≤ c / 2),
              (3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * (n : ℝ) ^ (-(c : ℝ) / 32) := by
            rw [← Finset.sum_mul]
        _ ≤ Real.exp (3 * (L : ℝ) ^ 2) * (n : ℝ) ^ (-(c : ℝ) / 32) := by gcongr
        _ = Real.exp (3 * (L : ℝ) ^ 2 - (c : ℝ) / 32 * Real.log (n : ℝ)) := by
            rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
            congr 1; ring
        _ ≤ Real.exp (-((c : ℝ) / 2)) := Real.exp_le_exp.mpr harg
    -- Part 2: s₁ > c / 2
    have hpart2 : ∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => ¬ s₁ ≤ c / 2),
        ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁) ≤
        ((c : ℝ) + 1) * Real.exp (-((c : ℝ) / 2)) := by
      have hterm2 : ∀ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => ¬ s₁ ≤ c / 2),
          ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁) ≤
          Real.exp (-((c : ℝ) / 2)) := by
        intro s₁ hs₁
        have hgt : c / 2 < s₁ := Nat.lt_of_not_ge (Finset.mem_filter.mp hs₁).2
        have hs₁_ge : (c : ℝ) / 2 ≤ (s₁ : ℝ) := by
          have : c ≤ 2 * s₁ := by omega
          have hreal : (c : ℝ) ≤ 2 * (s₁ : ℝ) := by exact_mod_cast this
          linarith only [hreal]
        have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := by
          have : 0 < s₁ := by omega
          exact Nat.cast_pos.mpr this
        have hratio : 3 * (L : ℝ) ^ 2 * Real.exp 1 / (s₁ : ℝ) ≤ Real.exp (-1) := by
          have he2 : Real.exp 1 * Real.exp 1 ≤ 8 := by
            have he := Real.exp_one_lt_d9
            have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
            nlinarith only [he, he0]
          have hnum : 3 * (L : ℝ) ^ 2 * Real.exp 1 * Real.exp 1 ≤ (s₁ : ℝ) := by
            calc 3 * (L : ℝ) ^ 2 * Real.exp 1 * Real.exp 1
                = 3 * (L : ℝ) ^ 2 * (Real.exp 1 * Real.exp 1) := by ring
              _ ≤ ((1 / 16 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)) * 8 := by gcongr
              _ = (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
              _ ≤ (c : ℝ) / 2 := by linarith only [hc_ge]
              _ ≤ (s₁ : ℝ) := hs₁_ge
          rw [div_le_iff₀ hs₁_pos, Real.exp_neg]
          rw [← mul_le_mul_iff_left₀ (Real.exp_pos 1)]
          have hcancel : (Real.exp 1)⁻¹ * (s₁ : ℝ) * Real.exp 1 = (s₁ : ℝ) := by
            rw [mul_comm (Real.exp 1)⁻¹, mul_assoc, inv_mul_cancel₀ (Real.exp_pos 1).ne', mul_one]
          rw [hcancel]
          exact hnum
        have hfac : ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) ≤
            (3 * (L : ℝ) ^ 2 * Real.exp 1 / (s₁ : ℝ)) ^ s₁ := by
          have h1 := pow_div_factorial_le_exp_nat s₁
          have hs_pow_pos : (0 : ℝ) < (s₁ : ℝ) ^ s₁ := by positivity
          have hexp_eq : Real.exp (s₁ : ℝ) = (Real.exp 1) ^ s₁ := by
            rw [← Real.exp_nat_mul, mul_one]
          rw [hexp_eq] at h1
          have hinv : ((s₁.factorial : ℝ))⁻¹ ≤ (Real.exp 1) ^ s₁ / (s₁ : ℝ) ^ s₁ := by
            rw [le_div_iff₀ hs_pow_pos, inv_mul_eq_div]
            exact h1
          calc (3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)
              = (3 * (L : ℝ) ^ 2) ^ s₁ * ((s₁.factorial : ℝ))⁻¹ := div_eq_mul_inv _ _
            _ ≤ (3 * (L : ℝ) ^ 2) ^ s₁ * ((Real.exp 1) ^ s₁ / (s₁ : ℝ) ^ s₁) := by gcongr
            _ = (3 * (L : ℝ) ^ 2 * Real.exp 1 / (s₁ : ℝ)) ^ s₁ := by
                rw [div_pow, mul_pow]; ring
        have hr1 : r ^ (c - s₁) ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [hr_half])
        calc ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * r ^ (c - s₁)
            ≤ ((3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ)) * 1 := by gcongr
          _ = (3 * (L : ℝ) ^ 2) ^ s₁ / (s₁.factorial : ℝ) := mul_one _
          _ ≤ (3 * (L : ℝ) ^ 2 * Real.exp 1 / (s₁ : ℝ)) ^ s₁ := hfac
          _ ≤ (Real.exp (-1)) ^ s₁ := pow_le_pow_left₀ (by positivity) hratio s₁
          _ = Real.exp (-(s₁ : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-((c : ℝ) / 2)) := Real.exp_le_exp.mpr (by linarith only [hs₁_ge])
      calc ∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => ¬ s₁ ≤ c / 2), _
          ≤ ∑ _s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => ¬ s₁ ≤ c / 2),
              Real.exp (-((c : ℝ) / 2)) := Finset.sum_le_sum hterm2
        _ = (((Finset.range (c + 1)).filter (fun s₁ => ¬ s₁ ≤ c / 2)).card : ℝ) *
              Real.exp (-((c : ℝ) / 2)) := by simp
        _ ≤ ((c : ℝ) + 1) * Real.exp (-((c : ℝ) / 2)) := by
            gcongr
            have : ((Finset.range (c + 1)).filter (fun s₁ => ¬ s₁ ≤ c / 2)).card ≤ c + 1 :=
              le_trans (Finset.card_filter_le _ _) (by simp)
            exact_mod_cast this
    -- Combine Part 1 + Part 2: (c + 2) * exp(-c/2) ≤ exp(-c/4)
    have hc_big : (64 : ℝ) ≤ (c : ℝ) := by
      have h1 : (2 : ℝ) ^ (6 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        hrpow_lb 6 (1 / 4) (by norm_num) (by norm_num)
      have h2 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      linarith only [h1, h2, hc_ge]
    have hc2_le_exp : (c : ℝ) + 2 ≤ Real.exp ((c : ℝ) / 4) := by
      have h2 : ((c : ℝ) / 8 + 1) ^ 2 ≤ Real.exp ((c : ℝ) / 4) := by
        have ha : (c : ℝ) / 8 + 1 ≤ Real.exp ((c : ℝ) / 8) := by
          linarith only [Real.add_one_le_exp ((c : ℝ) / 8)]
        have ha_nn : 0 ≤ (c : ℝ) / 8 + 1 := by linarith only [hc_big]
        calc ((c : ℝ) / 8 + 1) ^ 2 ≤ (Real.exp ((c : ℝ) / 8)) ^ 2 := by gcongr
          _ = Real.exp ((c : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith only [h2, hc_big]
    calc (∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => s₁ ≤ c / 2), _) +
          (∑ s₁ ∈ (Finset.range (c + 1)).filter (fun s₁ => ¬ s₁ ≤ c / 2), _)
        ≤ Real.exp (-((c : ℝ) / 2)) + ((c : ℝ) + 1) * Real.exp (-((c : ℝ) / 2)) :=
          add_le_add hpart1 hpart2
      _ = ((c : ℝ) + 2) * Real.exp (-((c : ℝ) / 2)) := by ring
      _ ≤ Real.exp ((c : ℝ) / 4) * Real.exp (-((c : ℝ) / 2)) := by gcongr
      _ = Real.exp (-((c : ℝ) / 4)) := by rw [← Real.exp_add]; congr 1; ring
  -- Step 4: Multiply by |badPairs| ≤ 4^{L + 1} and 2, and show ≤ n^{-10}
  have hcard_pairs : (badPairs.card : ℝ) ≤ (4 : ℝ) ^ (L + 1) := by
    have hnat : badPairs.card ≤ 4 ^ (L + 1) := by
      calc badPairs.card ≤ (wordsLe L ×ˢ wordsLe L).card := Finset.card_filter_le _ _
        _ = (wordsLe L).card * (wordsLe L).card := Finset.card_product _ _
        _ ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul (card_wordsLe L) (card_wordsLe L)
        _ = 4 ^ (L + 1) := by rw [← mul_pow]; norm_num
    exact_mod_cast hnat
  have hfinal_exp : 2 * (4 : ℝ) ^ (L + 1) * Real.exp (-((c : ℝ) / 4)) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
    have h2_le : (2 : ℝ) * (4 : ℝ) ^ (L + 1) = Real.exp (Real.log 2 + ((L : ℝ) + 1) * Real.log 4) := by
      rw [Real.exp_add, Real.exp_log (by norm_num),
          show ((L : ℝ) + 1) * Real.log 4 = ((L + 1 : ℕ) : ℝ) * Real.log 4 by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    have hn10 : (n : ℝ) ^ (-(10 : ℤ)) = Real.exp (-10 * Real.log (n : ℝ)) := by
      rw [zpow_neg, show (n : ℝ) ^ (10 : ℤ) = (n : ℝ) ^ (10 : ℕ) from rfl,
          show (-10 : ℝ) * Real.log (n : ℝ) = -((10 : ℕ) * Real.log (n : ℝ)) by norm_num,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
    rw [h2_le, hn10, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlog4 : Real.log 4 ≤ 2 := by
      have h1 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h2 := Real.log_two_lt_d9
      linarith only [h1, h2]
    have hlog2_lt1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith only [this]
    -- Show L + 1 ≤ c / 32 and 10 log n ≤ c / 32
    have hL_vs_c : (L : ℝ) + 1 ≤ (c : ℝ) / 32 := by
      have h1 : (2 : ℝ) ^ (27 : ℕ) ≤ (n : ℝ) ^ ((59 : ℝ) / 256) :=
        hrpow_lb 27 (59 / 256) (by norm_num) (by norm_num)
      have hL1_le : (L : ℝ) + 1 ≤ (2 : ℝ) ^ (22 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256) := by
        have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256) := by
          have ha : (1 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 256) := Real.one_le_rpow hn_ge_1 (by norm_num)
          have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by norm_num
          nlinarith only [ha, hb]
        have h22 : (2 : ℝ) ^ (21 : ℕ) + (2 : ℝ) ^ (21 : ℕ) = (2 : ℝ) ^ (22 : ℕ) := by norm_num
        linarith only [hL_le, h1', h22]
      calc (L : ℝ) + 1 ≤ (2 : ℝ) ^ (22 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256) := hL1_le
        _ = ((2 : ℝ) ^ (27 : ℕ) * (n : ℝ) ^ ((5 : ℝ) / 256)) / 32 := by
            have : (2 : ℝ) ^ (27 : ℕ) = 32 * (2 : ℝ) ^ (22 : ℕ) := by norm_num
            rw [this]; ring
        _ ≤ ((n : ℝ) ^ ((59 : ℝ) / 256) * (n : ℝ) ^ ((5 : ℝ) / 256)) / 32 := by gcongr
        _ = (n : ℝ) ^ ((1 : ℝ) / 4) / 32 := by rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ (c : ℝ) / 32 := by gcongr
    have hlogn_vs_c : 10 * Real.log (n : ℝ) ≤ (c : ℝ) / 32 := by
      have h1 : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
        have := log_le_rpow_div hn_pos (show (0 : ℝ) < 1 / 8 by norm_num)
        linarith only [this]
      have h2 : (2560 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
        have h2_12 : (2 : ℝ) ^ (12 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
          hrpow_lb 12 (1 / 8) (by norm_num) (by norm_num)
        have h2560 : (2560 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
        linarith only [h2_12, h2560]
      calc 10 * Real.log (n : ℝ) ≤ 80 * (n : ℝ) ^ ((1 : ℝ) / 8) := by linarith only [h1]
        _ = (2560 * (n : ℝ) ^ ((1 : ℝ) / 8)) / 32 := by ring
        _ ≤ ((n : ℝ) ^ ((1 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8)) / 32 := by gcongr
        _ = (n : ℝ) ^ ((1 : ℝ) / 4) / 32 := by rw [← Real.rpow_add hn_pos]; congr 2; norm_num
        _ ≤ (c : ℝ) / 32 := by gcongr
    have hc_ge_16 : (16 : ℝ) ≤ (c : ℝ) := by
      have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        hrpow_lb 4 (1 / 4) (by norm_num) (by norm_num)
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      linarith only [h1, h16, hc_ge]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
    nlinarith only [hlog4, hlog2_lt1, hL_vs_c, hlogn_vs_c, hc_ge_16, hL_nn]
  calc (dfaProb n).prob (fun A => ¬ goodCycleEvent n L A)
      ≤ ∑ p ∈ badPairs, (dfaProb n).prob (fun A => c ≤ cyclomatic (canonGraph A p.1 p.2)) := hsub_ev
    _ ≤ ∑ _p ∈ badPairs, 2 * Real.exp (-((c : ℝ) / 4)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp_prod := (Finset.mem_filter.mp hp).1
        have hw1 : p.1.length ≤ L := mem_wordsLe.mp (Finset.mem_product.mp hp_prod).1
        have hw2 : p.2.length ≤ L := mem_wordsLe.mp (Finset.mem_product.mp hp_prod).2
        exact le_trans (prob_cyclomatic_ge_c hL1 hc1 hw1 hw2 hr_half)
          (mul_le_mul_of_nonneg_left hsum_bound (by norm_num))
    _ = (badPairs.card : ℝ) * (2 * Real.exp (-((c : ℝ) / 4))) := by simp
    _ ≤ (4 : ℝ) ^ (L + 1) * (2 * Real.exp (-((c : ℝ) / 4))) := by gcongr
    _ = 2 * (4 : ℝ) ^ (L + 1) * Real.exp (-((c : ℝ) / 4)) := by ring
    _ ≤ (n : ℝ) ^ (-(10 : ℤ)) := hfinal_exp

end SzykulaAvgReset
