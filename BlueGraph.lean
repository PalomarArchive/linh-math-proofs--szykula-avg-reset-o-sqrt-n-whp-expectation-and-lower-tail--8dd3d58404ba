module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import PreimageAndCycles

@[expose] public section

/-!
# BlueGraph: Unified Preimage-Capped McDiarmid & Blue-Merge Subgraphs

Formalizes Section 4:
- **Lemma 4.1:** Exact expectation bounds for `S_d`, double-witness count `R_d`, and degree
  second moment `Q_d ≤ ∑ D_x²` under `G_blue = (δ_a, χ, δ_b|_B)`.
- **Lemma 4.2:** Master prefix-cap trajectory perturbation `|S_old(w)|, |S_new(w)| ≤ 2 t² K`
  and deterministic bounded differences for `F_d^K, E_u'^K, Q_d^K, Z_{t,2}^K`.
- **Theorem 4.3:** Parameterized concentration of `G_blue(D)` (with degree-pruned `H''_d`
  and canonical min-lex partition `E_tilde''_u`) and direct 2-color dense blue pair-sync
  `S_{d₁}^ord` at `p₀ = n^{-0.15}`.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Blue-Safe Trajectories & Blue-Merge Subgraphs -/

/-- A state `x` is `w`-blue-safe under `(A, χ)` if every `b`-step along its `w`-trajectory
leaves from a Blue vertex (`χ v = true`). -/
def isBlueSafe {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) : List Bool → Fin n → Prop
  | [], _ => True
  | c :: ws, x => (c = true → χ x = true) ∧ isBlueSafe A χ ws (A c x)

/-- Blue-safe preimage `δ_{w, blue}^{-1}(z)`. -/
noncomputable def bluePreimageSet {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (w : List Bool) (z : Fin n) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun v => isBlueSafe A χ w v ∧ applyWord A w v = z)

/-- Simple blue-safe merge indicator `I_{x, y, u}`: `x ≠ y`, both `x` and `y` are `u`-blue-safe,
`δ_u(x) = δ_u(y)`, and the `2|u| + 1` vertices `x₀..x_{d-1}, y₀..y_{d-1}, x_d` are pairwise
distinct. -/
def isSimpleBlueMerge {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (x y : Fin n) (u : List Bool) : Prop :=
  x ≠ y ∧
  isBlueSafe A χ u x ∧ isBlueSafe A χ u y ∧
  applyWord A u x = applyWord A u y ∧
  (∀ i j : ℕ, i < u.length → j < u.length → i ≠ j →
    applyWord A (u.take i) x ≠ applyWord A (u.take j) x) ∧
  (∀ i j : ℕ, i < u.length → j < u.length → i ≠ j →
    applyWord A (u.take i) y ≠ applyWord A (u.take j) y) ∧
  (∀ i j : ℕ, i < u.length → j < u.length →
    applyWord A (u.take i) x ≠ applyWord A (u.take j) y) ∧
  (∀ i : ℕ, i < u.length → applyWord A (u.take i) x ≠ applyWord A u x) ∧
  (∀ i : ℕ, i < u.length → applyWord A (u.take i) y ≠ applyWord A u x)

/-- Tilted word probability `ℙ_α(u) = (1 - α)^{#_a(u)} α^{#_b(u)}` for a word `u : List Bool`. -/
noncomputable def wordProbAlpha (α : ℝ) (u : List Bool) : ℝ :=
  (1 - α) ^ (u.count false) * α ^ (u.count true)

/-- Ordered edge set of `H'_d` for a fixed word `u` of length `d` (counted as unordered pairs
via `x < y`). -/
noncomputable def blueMergePairsForWord {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (u : List Bool) : Finset (Fin n × Fin n) :=
  open Classical in
  Finset.univ.filter (fun p => p.1 < p.2 ∧ isSimpleBlueMerge A χ p.1 p.2 u)

/-- Unordered edges of `H'_d` (represented as pairs `(x, y)` with `x < y`). -/
noncomputable def blueGraphEdges {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ) :
    Finset (Fin n × Fin n) :=
  open Classical in
  Finset.univ.filter (fun p =>
    p.1 < p.2 ∧ ∃ u : Fin d → Bool, isSimpleBlueMerge A χ p.1 p.2 (List.ofFn u))

/-- Degree of vertex `v` in `H'_d`. -/
noncomputable def blueGraphDeg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ)
    (v : Fin n) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun y =>
    (v < y ∧ (v, y) ∈ blueGraphEdges A χ d) ∨
    (y < v ∧ (y, v) ∈ blueGraphEdges A χ d))).card

/-- Sum of squared degrees `Q_d = ∑_x deg_{H'_d}(x)²`. -/
noncomputable def blueGraphQ {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ) : ℝ :=
  ∑ x : Fin n, ((blueGraphDeg A χ d x : ℝ) ^ 2)

/-- Degree-pruned subgraph `H''_d` deleting vertices of degree `> 500 β_*^d`. -/
noncomputable def prunedBlueEdges {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ) :
    Finset (Fin n × Fin n) :=
  open Classical in
  (blueGraphEdges A χ d).filter (fun p =>
    (blueGraphDeg A χ d p.1 : ℝ) ≤ 500 * betaStar ^ d ∧
    (blueGraphDeg A χ d p.2 : ℝ) ≤ 500 * betaStar ^ d)

/-- Degree of vertex `v` in the pruned subgraph `H''_d`. -/
noncomputable def prunedBlueDeg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ)
    (v : Fin n) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun y =>
    (v < y ∧ (v, y) ∈ prunedBlueEdges A χ d) ∨
    (y < v ∧ (y, v) ∈ prunedBlueEdges A χ d))).card

/-- Lexicographic order on fixed-length words `Fin d → Bool` (induced by `List Bool`). -/
def wordLexLe {d : ℕ} (u v : Fin d → Bool) : Prop :=
  List.ofFn u ≤ List.ofFn v

/-- Canonical min-lex partition cell `Ẽ''_u` of `E(H''_d)` assigned to word `u : Fin d → Bool`. -/
noncomputable def minLexCell {n d : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (u : Fin d → Bool) : Finset (Fin n × Fin n) :=
  open Classical in
  (prunedBlueEdges A χ d).filter (fun p =>
    isSimpleBlueMerge A χ p.1 p.2 (List.ofFn u) ∧
    ∀ w : Fin d → Bool, isSimpleBlueMerge A χ p.1 p.2 (List.ofFn w) → wordLexLe u w)

/-- Prefix-capped blue-safe survival indicator `J^K_{x, w, blue}`. -/
def isPrefixCappedBlueSafe {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K : ℕ)
    (w : List Bool) (x : Fin n) : Prop :=
  isBlueSafe A χ w x ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ w.length →
    (bluePreimageSet A χ (w.take j) (applyWord A (w.take j) x)).card ≤ K

/-- `G_blue(D)` event (Theorem 4.3(1)) at `θ = 3/4, β_* = 25/16, α = 9/25`. -/
def goodBlueEvent (n D : ℕ) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ D →
    ((9 / 20 : ℝ) * (n : ℝ) * betaStar ^ d ≤ ((blueGraphEdges A χ d).card : ℝ)) ∧
    (blueGraphQ A χ d ≤ 8 * (n : ℝ) * betaStar ^ (2 * d)) ∧
    (∀ u : Fin d → Bool,
      ((blueMergePairsForWord A χ (List.ofFn u)).card : ℝ) ≤
        (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u))

private lemma isBlueSafe_append {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (w₁ w₂ : List Bool) (x : Fin n) :
    isBlueSafe A χ (w₁ ++ w₂) x ↔
      isBlueSafe A χ w₁ x ∧ isBlueSafe A χ w₂ (applyWord A w₁ x) := by
  induction w₁ generalizing x with
  | nil => simp [isBlueSafe]
  | cons c ws ih =>
    simp only [List.cons_append, isBlueSafe, applyWord_cons, ih, and_assoc]

private lemma isBlueSafe_take {n : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    {w : List Bool} {x : Fin n} (h : isBlueSafe A χ w x) (j : ℕ) :
    isBlueSafe A χ (w.take j) x := by
  have h1 : isBlueSafe A χ (w.take j ++ w.drop j) x := by simpa [List.take_append_drop] using h
  exact ((isBlueSafe_append A χ (w.take j) (w.drop j) x).mp h1).1

private lemma applyWord_take_succ {n : ℕ} (A : BinaryDFA n) (w : List Bool) (x : Fin n)
    {r : ℕ} (hr : r < w.length) :
    applyWord A (w.take (r + 1)) x = A w[r] (applyWord A (w.take r) x) := by
  rw [List.take_succ_eq_append_getElem hr, applyWord_append]
  rfl

private lemma isBlueSafe_take_succ_iff {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (w : List Bool) (x : Fin n) {r : ℕ} (hr : r < w.length) :
    isBlueSafe A χ (w.take (r + 1)) x ↔
      isBlueSafe A χ (w.take r) x ∧ (w[r] = true → χ (applyWord A (w.take r) x) = true) := by
  rw [List.take_succ_eq_append_getElem hr, isBlueSafe_append]
  simp [isBlueSafe]

private lemma avoid_slot_eq {n : ℕ} (A A' : BinaryDFA n) (χ χ' : Fin n → Bool)
    (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u)
    (w : List Bool) (x : Fin n)
    (havoid : ∀ (r : ℕ) (hr : r < w.length), w[r] = c → applyWord A (w.take r) x ≠ v) :
    (∀ j ≤ w.length, applyWord A (w.take j) x = applyWord A' (w.take j) x) ∧
    (isBlueSafe A χ w x → isBlueSafe A' χ' w x) := by
  have hwalk : ∀ j ≤ w.length, applyWord A (w.take j) x = applyWord A' (w.take j) x := by
    intro j hj
    induction j with
    | zero => simp
    | succ r ih =>
      have hr : r < w.length := by omega
      rw [applyWord_take_succ A w x hr, applyWord_take_succ A' w x hr, ← ih (by omega)]
      apply hA
      intro heq
      have hc : w[r] = c := congrArg Prod.fst heq
      have hv : applyWord A (w.take r) x = v := congrArg Prod.snd heq
      exact havoid r hr hc hv
  refine ⟨hwalk, ?_⟩
  intro hsafe
  suffices h : ∀ j ≤ w.length, isBlueSafe A' χ' (w.take j) x by
    simpa [List.take_length] using h w.length le_rfl
  intro j hj
  induction j with
  | zero => simp [isBlueSafe]
  | succ r ih =>
    have hr : r < w.length := by omega
    rw [isBlueSafe_take_succ_iff A' χ' w x hr]
    refine ⟨ih (by omega), ?_⟩
    intro htrue
    have hsafe_r := (isBlueSafe_take_succ_iff A χ w x hr).mp (isBlueSafe_take hsafe (r + 1))
    have hχ_eq : χ (applyWord A (w.take r) x) = χ' (applyWord A (w.take r) x) := by
      apply hχ
      cases hc : c with
      | false => left; rfl
      | true =>
        right
        exact havoid r hr (by rw [htrue, hc])
    rw [← hwalk r (by omega), ← hχ_eq]
    exact hsafe_r.2 htrue

private lemma master_trajectory_perturbation_one_side {n : ℕ} (A A' : BinaryDFA n)
    (χ χ' : Fin n → Bool) (K : ℕ) (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u)
    (w : List Bool) (hw : 1 ≤ w.length) :
    open Classical in
    (Finset.univ.filter (fun x =>
        isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x))).card ≤
      2 * w.length ^ 2 * K := by
  classical
  set S := Finset.univ.filter (fun x =>
      isPrefixCappedBlueSafe A χ K w x ∧
        (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
          ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x))
  -- If S is empty, the bound is trivial.
  by_cases hS : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _
  -- From any element of S, deduce 1 ≤ K.
  have hK : 1 ≤ K := by
    obtain ⟨x₀, hx₀⟩ := hS
    have hcap := (Finset.mem_filter.mp hx₀).2.1
    have hmem : x₀ ∈ bluePreimageSet A χ (w.take 1) (applyWord A (w.take 1) x₀) := by
      simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact isBlueSafe_take hcap.1 1
    have hpos : 1 ≤ (bluePreimageSet A χ (w.take 1) (applyWord A (w.take 1) x₀)).card :=
      Finset.one_le_card.mpr ⟨x₀, hmem⟩
    exact le_trans hpos (hcap.2 1 le_rfl hw)
  -- Case 1 sets: for r : Fin w.length, starts x ∈ S with applyWord A (w.take r) x = v.
  let C1 : Fin w.length → Finset (Fin n) := fun r =>
    S.filter (fun x => applyWord A (w.take r.1) x = v)
  -- Case 2 sets: for (j, r) : Fin w.length × Fin w.length, starts x ∈ S reaching
  -- z_{j+1, r} = applyWord A' ((w.take (j+1)).drop r) v at step j+1.
  let C2 : Fin w.length × Fin w.length → Finset (Fin n) := fun p =>
    S.filter (fun x =>
      applyWord A (w.take (p.1.1 + 1)) x =
        applyWord A' ((w.take (p.1.1 + 1)).drop p.2.1) v)
  -- Every x ∈ S belongs to some C1 r or some C2 (j, r).
  have hsub : S ⊆ (Finset.univ.biUnion C1) ∪ (Finset.univ.biUnion C2) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hcap := hx'.1
    by_cases hvis : ∃ (r : ℕ) (hr : r < w.length), w[r] = c ∧ applyWord A (w.take r) x = v
    · obtain ⟨r, hr, _, hrv⟩ := hvis
      apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hrv⟩⟩
    · push Not at hvis
      have havoid := avoid_slot_eq A A' χ χ' v c hA hχ w x hvis
      have hnotcap' : ¬ isPrefixCappedBlueSafe A' χ' K w x := by
        rcases hx'.2 with h1 | ⟨j, hj, hne⟩
        · exact h1
        · exact absurd (havoid.1 j hj) hne
      have hsafe' : isBlueSafe A' χ' w x := havoid.2 hcap.1
      have hexj : ∃ j, 1 ≤ j ∧ j ≤ w.length ∧
          K < (bluePreimageSet A' χ' (w.take j) (applyWord A' (w.take j) x)).card := by
        by_contra hall
        push Not at hall
        exact hnotcap' ⟨hsafe', hall⟩
      obtain ⟨j, hj1, hjw, hcard'⟩ := hexj
      have hzj : applyWord A (w.take j) x = applyWord A' (w.take j) x := havoid.1 j hjw
      have hcard : (bluePreimageSet A χ (w.take j) (applyWord A (w.take j) x)).card ≤ K :=
        hcap.2 j hj1 hjw
      have hnot_sub : ¬ (bluePreimageSet A' χ' (w.take j) (applyWord A' (w.take j) x) ⊆
          bluePreimageSet A χ (w.take j) (applyWord A (w.take j) x)) := by
        intro hss
        have hle := Finset.card_le_card hss
        omega
      obtain ⟨y, hy', hy⟩ := Finset.not_subset.mp hnot_sub
      simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy' hy
      -- y must visit (v, c) along w.take j in A'.
      have hA' : ∀ c' u, (c', u) ≠ (c, v) → A' c' u = A c' u := fun c' u hne => (hA c' u hne).symm
      have hχ' : ∀ u, (c = false ∨ u ≠ v) → χ' u = χ u := fun u h => (hχ u h).symm
      have hyvis : ∃ (r : ℕ) (hr : r < (w.take j).length),
          (w.take j)[r] = c ∧ applyWord A' ((w.take j).take r) y = v := by
        by_contra hno
        push Not at hno
        have hyav := avoid_slot_eq A' A χ' χ v c hA' hχ' (w.take j) y hno
        have hyeq : applyWord A (w.take j) y = applyWord A (w.take j) x := by
          have := hyav.1 (w.take j).length le_rfl
          rw [List.take_length] at this
          rw [← this, hy'.2, ← hzj]
        exact hy ⟨hyav.2 hy'.1, hyeq⟩
      obtain ⟨r, hr, _, hry⟩ := hyvis
      have hlen_take : (w.take j).length = j := List.length_take_of_le hjw
      have hrj : r < j := by omega
      have hrt : r < w.length := by omega
      have htarget : applyWord A (w.take j) x = applyWord A' ((w.take j).drop r) v := by
        rw [hzj, ← hy'.2]
        have hsplit : w.take j = (w.take j).take r ++ (w.take j).drop r :=
          (List.take_append_drop r (w.take j)).symm
        conv_lhs => rw [hsplit]
        rw [applyWord_append, hry]
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨(⟨j - 1, by omega⟩, ⟨r, hrt⟩), Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hj_eq : j - 1 + 1 = j := by omega
      simpa [hj_eq] using htarget
  -- Bound each C1 r by K.
  have hC1 : ∀ r : Fin w.length, (C1 r).card ≤ K := by
    intro r
    by_cases hr0 : r.1 = 0
    · have hsub1 : C1 r ⊆ {v} := by
        intro x hx
        have hrv := (Finset.mem_filter.mp hx).2
        simp [hr0] at hrv
        exact Finset.mem_singleton.mpr hrv
      exact le_trans (Finset.card_le_card hsub1) (by simpa using hK)
    · by_cases hne : (C1 r).Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨x₀, hx₀⟩ := hne
      have hx₀S := (Finset.mem_filter.mp hx₀).1
      have hx₀v := (Finset.mem_filter.mp hx₀).2
      have hcap₀ := (Finset.mem_filter.mp hx₀S).2.1
      have hsub1 : C1 r ⊆ bluePreimageSet A χ (w.take r.1) v := by
        intro x hx
        have hxS := (Finset.mem_filter.mp hx).1
        have hxv := (Finset.mem_filter.mp hx).2
        have hcap := (Finset.mem_filter.mp hxS).2.1
        simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨isBlueSafe_take hcap.1 r.1, hxv⟩
      have hcapv : (bluePreimageSet A χ (w.take r.1) v).card ≤ K := by
        rw [← hx₀v]
        exact hcap₀.2 r.1 (by omega) (by omega)
      exact le_trans (Finset.card_le_card hsub1) hcapv
  -- Bound each C2 p by K.
  have hC2 : ∀ p : Fin w.length × Fin w.length, (C2 p).card ≤ K := by
    intro p
    by_cases hne : (C2 p).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀S := (Finset.mem_filter.mp hx₀).1
    have hx₀z := (Finset.mem_filter.mp hx₀).2
    have hcap₀ := (Finset.mem_filter.mp hx₀S).2.1
    set z := applyWord A' ((w.take (p.1.1 + 1)).drop p.2.1) v
    have hsub2 : C2 p ⊆ bluePreimageSet A χ (w.take (p.1.1 + 1)) z := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxz := (Finset.mem_filter.mp hx).2
      have hcap := (Finset.mem_filter.mp hxS).2.1
      simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨isBlueSafe_take hcap.1 (p.1.1 + 1), hxz⟩
    have hcapz : (bluePreimageSet A χ (w.take (p.1.1 + 1)) z).card ≤ K := by
      rw [← hx₀z]
      exact hcap₀.2 (p.1.1 + 1) (by omega) (by omega)
    exact le_trans (Finset.card_le_card hsub2) hcapz
  calc S.card
      ≤ ((Finset.univ.biUnion C1) ∪ (Finset.univ.biUnion C2)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion C1).card + (Finset.univ.biUnion C2).card := Finset.card_union_le _ _
    _ ≤ (∑ r : Fin w.length, (C1 r).card) + (∑ p : Fin w.length × Fin w.length, (C2 p).card) :=
        add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ (∑ _r : Fin w.length, K) + (∑ _p : Fin w.length × Fin w.length, K) :=
        add_le_add (Finset.sum_le_sum (fun r _ => hC1 r)) (Finset.sum_le_sum (fun p _ => hC2 p))
    _ = w.length * K + w.length * w.length * K := by simp [mul_assoc]
    _ ≤ 2 * w.length ^ 2 * K := by
        have hlen : w.length ≤ w.length * w.length := Nat.le_mul_self w.length
        nlinarith

/-- Single-slot perturbation bound (Lemma 4.2(1)): changing one slot `(v, c)` (including `χ v`
when `c = true`) affects at most `2 t² K` prefix-capped blue-safe starts for a fixed word `w`
of length `t`. -/
theorem master_trajectory_perturbation {n : ℕ} (A A' : BinaryDFA n) (χ χ' : Fin n → Bool)
    (K : ℕ) (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u)
    (w : List Bool) (hw : 1 ≤ w.length) :
    open Classical in
    ((Finset.univ.filter (fun x =>
        (isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)) ∨
        (isPrefixCappedBlueSafe A' χ' K w x ∧
          (¬ isPrefixCappedBlueSafe A χ K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)))).card : ℝ) ≤
      4 * (w.length : ℝ) ^ 2 * (K : ℝ) := by
  classical
  have h1 := master_trajectory_perturbation_one_side A A' χ χ' K v c hA hχ w hw
  have hA' : ∀ c' u, (c', u) ≠ (c, v) → A' c' u = A c' u := fun c' u hne => (hA c' u hne).symm
  have hχ' : ∀ u, (c = false ∨ u ≠ v) → χ' u = χ u := fun u h => (hχ u h).symm
  have h2 := master_trajectory_perturbation_one_side A' A χ' χ K v c hA' hχ' w hw
  have hsub :
      Finset.univ.filter (fun x =>
        (isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)) ∨
        (isPrefixCappedBlueSafe A' χ' K w x ∧
          (¬ isPrefixCappedBlueSafe A χ K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x))) ⊆
      Finset.univ.filter (fun x =>
        isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)) ∪
      Finset.univ.filter (fun x =>
        isPrefixCappedBlueSafe A' χ' K w x ∧
          (¬ isPrefixCappedBlueSafe A χ K w x ∨
            ∃ j ≤ w.length, applyWord A' (w.take j) x ≠ applyWord A (w.take j) x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    rcases hx with hL | hR
    · exact Or.inl hL
    · right
      refine ⟨hR.1, hR.2.imp id (fun ⟨j, hj, hne⟩ => ⟨j, hj, hne.symm⟩)⟩
  have hnat :
      (Finset.univ.filter (fun x =>
        (isPrefixCappedBlueSafe A χ K w x ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)) ∨
        (isPrefixCappedBlueSafe A' χ' K w x ∧
          (¬ isPrefixCappedBlueSafe A χ K w x ∨
            ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x)))).card ≤
      4 * w.length ^ 2 * K := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ 2 * w.length ^ 2 * K + 2 * w.length ^ 2 * K := add_le_add h1 h2
      _ = 4 * w.length ^ 2 * K := by ring
  exact_mod_cast hnat

/-- Deterministic properties of `H''_d` and its min-lex partition on `goodBlueEvent n D`. -/
theorem prunedBlue_props_of_goodBlueEvent {n D : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    (hblue : goodBlueEvent n D A χ) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ D) :
    ((43 / 100 : ℝ) * (n : ℝ) * betaStar ^ d ≤ ((prunedBlueEdges A χ d).card : ℝ)) ∧
    (∀ v : Fin n, (prunedBlueDeg A χ d v : ℝ) ≤ 500 * betaStar ^ d) ∧
    (∑ v : Fin n, ((prunedBlueDeg A χ d v : ℝ) ^ 2) ≤ 8 * (n : ℝ) * betaStar ^ (2 * d)) ∧
    (∀ p ∈ prunedBlueEdges A χ d, ∃! u : Fin d → Bool, p ∈ minLexCell A χ u) ∧
    (∀ u : Fin d → Bool,
      ((minLexCell A χ u).card : ℝ) ≤
        (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u)) := by
  classical
  obtain ⟨hE, hQ, hU⟩ := hblue d hd1 hd2
  have hbeta_pos : (0 : ℝ) < betaStar ^ d := by unfold betaStar; positivity
  have hdeg_le : ∀ v : Fin n, prunedBlueDeg A χ d v ≤ blueGraphDeg A χ d v := by
    intro v
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with ⟨hlt, hp⟩ | ⟨hlt, hp⟩
    · exact Or.inl ⟨hlt, (Finset.mem_filter.mp hp).1⟩
    · exact Or.inr ⟨hlt, (Finset.mem_filter.mp hp).1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) |E(H''_d)| ≥ 0.43 n β_*^d
    set highV : Finset (Fin n) :=
      Finset.univ.filter (fun v => 500 * betaStar ^ d < (blueGraphDeg A χ d v : ℝ))
    let incEdges : Fin n → Finset (Fin n × Fin n) := fun v =>
      (blueGraphEdges A χ d).filter (fun p => p.1 = v ∨ p.2 = v)
    have hdiff_sub : blueGraphEdges A χ d \ prunedBlueEdges A χ d ⊆ highV.biUnion incEdges := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      have hnot : ¬ ((blueGraphDeg A χ d p.1 : ℝ) ≤ 500 * betaStar ^ d ∧
          (blueGraphDeg A χ d p.2 : ℝ) ≤ 500 * betaStar ^ d) := by
        intro hboth
        exact hp.2 (Finset.mem_filter.mpr ⟨hp.1, hboth⟩)
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h1⟩,
          Finset.mem_filter.mpr ⟨hp.1, Or.inl rfl⟩⟩
      · refine Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h2⟩,
          Finset.mem_filter.mpr ⟨hp.1, Or.inr rfl⟩⟩
    have hinc_card : ∀ v : Fin n, (incEdges v).card ≤ blueGraphDeg A χ d v := by
      intro v
      let f : Fin n × Fin n → Fin n := fun p => if p.1 = v then p.2 else p.1
      have hinj : Set.InjOn f (incEdges v : Set (Fin n × Fin n)) := by
        intro p₁ hp₁ p₂ hp₂ hf
        have hp₁' := Finset.mem_filter.mp hp₁
        have hp₂' := Finset.mem_filter.mp hp₂
        have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁'.1).2.1
        have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂'.1).2.1
        dsimp [f] at hf
        rcases hp₁'.2 with h1a | h1b <;> rcases hp₂'.2 with h2a | h2b
        · rw [if_pos h1a, if_pos h2a] at hf; exact Prod.ext (h1a.trans h2a.symm) hf
        · rw [if_pos h1a, if_neg (by omega)] at hf; omega
        · rw [if_neg (by omega), if_pos h2a] at hf; omega
        · rw [if_neg (by omega), if_neg (by omega)] at hf
          exact Prod.ext hf (h1b.trans h2b.symm)
      have himg : (incEdges v).image f ⊆ Finset.univ.filter (fun y =>
          (v < y ∧ (v, y) ∈ blueGraphEdges A χ d) ∨
          (y < v ∧ (y, v) ∈ blueGraphEdges A χ d)) := by
        intro y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
        have hp' := Finset.mem_filter.mp hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp'.1).2.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        rcases hp'.2 with h1 | h2
        · rw [if_pos h1]; left; subst h1; exact ⟨hlt, hp'.1⟩
        · rw [if_neg (by omega)]; right; subst h2; exact ⟨hlt, hp'.1⟩
      calc (incEdges v).card = ((incEdges v).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ blueGraphDeg A χ d v := Finset.card_le_card himg
    have hremoved :
        ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) * (500 * betaStar ^ d) ≤
          blueGraphQ A χ d := by
      have h1 : (blueGraphEdges A χ d \ prunedBlueEdges A χ d).card ≤
          ∑ v ∈ highV, blueGraphDeg A χ d v :=
        calc _ ≤ (highV.biUnion incEdges).card := Finset.card_le_card hdiff_sub
          _ ≤ ∑ v ∈ highV, (incEdges v).card := Finset.card_biUnion_le
          _ ≤ ∑ v ∈ highV, blueGraphDeg A χ d v := Finset.sum_le_sum (fun v _ => hinc_card v)
      have h1' : ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) ≤
          ∑ v ∈ highV, (blueGraphDeg A χ d v : ℝ) := by exact_mod_cast h1
      calc ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) * (500 * betaStar ^ d)
          ≤ (∑ v ∈ highV, (blueGraphDeg A χ d v : ℝ)) * (500 * betaStar ^ d) :=
            mul_le_mul_of_nonneg_right h1' (by positivity)
        _ = ∑ v ∈ highV, (blueGraphDeg A χ d v : ℝ) * (500 * betaStar ^ d) := Finset.sum_mul _ _ _
        _ ≤ ∑ v ∈ highV, ((blueGraphDeg A χ d v : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro v hv
            have hgt : 500 * betaStar ^ d < (blueGraphDeg A χ d v : ℝ) :=
              (Finset.mem_filter.mp hv).2
            nlinarith
        _ ≤ ∑ v : Fin n, ((blueGraphDeg A χ d v : ℝ) ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg (fun v => sq_nonneg _)
    have hrem_bound :
        ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) ≤
          (4 / 250 : ℝ) * (n : ℝ) * betaStar ^ d := by
      have h2 : ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) * (500 * betaStar ^ d) ≤
          8 * (n : ℝ) * (betaStar ^ d) ^ 2 := by
        have hpow : betaStar ^ (2 * d) = (betaStar ^ d) ^ 2 := by rw [mul_comm, pow_mul]
        have hQ' : blueGraphQ A χ d ≤ 8 * (n : ℝ) * (betaStar ^ d) ^ 2 := by rwa [← hpow]
        linarith [hremoved, hQ']
      have h3 : ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) * (500 * betaStar ^ d) ≤
          ((4 / 250 : ℝ) * (n : ℝ) * betaStar ^ d) * (500 * betaStar ^ d) := by
        linarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hcard_eq : (prunedBlueEdges A χ d).card +
        (blueGraphEdges A χ d \ prunedBlueEdges A χ d).card = (blueGraphEdges A χ d).card := by
      have hsub_pruned : prunedBlueEdges A χ d ⊆ blueGraphEdges A χ d := Finset.filter_subset _ _
      have hdisj : Disjoint (prunedBlueEdges A χ d) (blueGraphEdges A χ d \ prunedBlueEdges A χ d) :=
        Finset.disjoint_sdiff
      rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hsub_pruned]
    have hcard_eq' : ((prunedBlueEdges A χ d).card : ℝ) +
        ((blueGraphEdges A χ d \ prunedBlueEdges A χ d).card : ℝ) =
        ((blueGraphEdges A χ d).card : ℝ) := by exact_mod_cast hcard_eq
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) * betaStar ^ d := by positivity
    linarith
  · -- (2) max deg ≤ 500 β_*^d
    intro v
    by_cases hv : (blueGraphDeg A χ d v : ℝ) ≤ 500 * betaStar ^ d
    · exact le_trans (by exact_mod_cast hdeg_le v) hv
    · have hzero : prunedBlueDeg A χ d v = 0 := by
        rw [prunedBlueDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hmem
        rcases hmem with ⟨_, hp⟩ | ⟨_, hp⟩
        · exact hv (Finset.mem_filter.mp hp).2.1
        · exact hv (Finset.mem_filter.mp hp).2.2
      rw [hzero, Nat.cast_zero]
      positivity
  · -- (3) ∑ deg(H''_d)² ≤ 8 n β_*^{2d}
    calc ∑ v : Fin n, ((prunedBlueDeg A χ d v : ℝ) ^ 2)
        ≤ ∑ v : Fin n, ((blueGraphDeg A χ d v : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro v _
          have hle : (prunedBlueDeg A χ d v : ℝ) ≤ (blueGraphDeg A χ d v : ℝ) := by
            exact_mod_cast hdeg_le v
          nlinarith
      _ ≤ 8 * (n : ℝ) * betaStar ^ (2 * d) := hQ
  · -- (4) unique min-lex cell
    intro p hp
    have hp_edge : p ∈ blueGraphEdges A χ d := (Finset.mem_filter.mp hp).1
    obtain ⟨_, u₀, hu₀⟩ := (Finset.mem_filter.mp hp_edge).2
    let W : Finset (Fin d → Bool) :=
      Finset.univ.filter (fun w => isSimpleBlueMerge A χ p.1 p.2 (List.ofFn w))
    have hWne : W.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩⟩
    let L : Finset (List Bool) := W.image List.ofFn
    have hLne : L.Nonempty := hWne.image _
    obtain ⟨u, huW, hu_eq⟩ := Finset.mem_image.mp (Finset.min'_mem L hLne)
    refine ⟨u, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp huW).2, ?_⟩
      intro w hw
      have hwL : List.ofFn w ∈ L :=
        Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
      rw [wordLexLe, hu_eq]
      exact Finset.min'_le L _ hwL
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      have h1 : List.ofFn u ≤ List.ofFn w := by
        rw [hu_eq]
        exact Finset.min'_le L _
          (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1⟩, rfl⟩)
      have h2 : List.ofFn w ≤ List.ofFn u := hw'.2 u (Finset.mem_filter.mp huW).2
      exact List.ofFn_injective (le_antisymm h2 h1)
  · -- (5) |minLexCell u| ≤ (11/20) n β_*^d P_α(u)
    intro u
    have hsub : minLexCell A χ u ⊆ blueMergePairsForWord A χ (List.ofFn u) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_edge := (Finset.mem_filter.mp hp'.1).1
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp_edge).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp'.2.1⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hU u)

/-! ## Slot Factorization, McDiarmid Wrappers & Constraint Probability -/

private def SlotVal (n : ℕ) : Bool × Fin n → Type
  | (false, _) => Fin n
  | (true, _) => Fin n × Bool

private instance instFintypeSlotVal (n : ℕ) (i : Bool × Fin n) : Fintype (SlotVal n i) := by
  cases i with
  | mk c v => cases c <;> dsimp [SlotVal] <;> infer_instance

private def dfaColorEquivSlots (n : ℕ) :
    (BinaryDFA n × (Fin n → Bool)) ≃ (∀ i : Bool × Fin n, SlotVal n i) where
  toFun p i := match i with
    | (false, v) => p.1 false v
    | (true, v) => (p.1 true v, p.2 v)
  invFun s :=
    (fun c v => match c with
      | false => s (false, v)
      | true => (s (true, v)).1,
     fun v => (s (true, v)).2)
  left_inv p := by
    rcases p with ⟨A, χ⟩
    ext c v
    · cases c <;> rfl
    · rfl
  right_inv s := by
    funext ⟨c, v⟩
    cases c <;> rfl

private noncomputable def slotDist (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∀ i : Bool × Fin n, FinProb (SlotVal n i)
  | (false, _) => FinProb.uniform (Ω := Fin n)
  | (true, _) => (FinProb.uniform (Ω := Fin n)).prod (FinProb.bernoulli θ h0 h1)

private lemma dfaColorProb_weight (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (p : BinaryDFA n × (Fin n → Bool)) :
    (dfaColorProb n θ h0 h1).weight p =
      (FinProb.pi (slotDist n θ h0 h1)).weight (dfaColorEquivSlots n p) := by
  rcases p with ⟨A, χ⟩
  simp only [dfaColorProb, FinProb.prod, dfaProb, FinProb.uniform, FinProb.pi]
  have hcard : (Fintype.card (BinaryDFA n) : ℝ) = ((n : ℝ) ^ n) * ((n : ℝ) ^ n) := by
    change (Fintype.card (Bool → Fin n → Fin n) : ℝ) = _
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hcard, mul_inv]
  have hprod :
      (∏ i : Bool × Fin n, (slotDist n θ h0 h1 i).weight (dfaColorEquivSlots n (A, χ) i)) =
      (∏ _v : Fin n, (n : ℝ)⁻¹) *
        (∏ v : Fin n, (n : ℝ)⁻¹ * (FinProb.bernoulli θ h0 h1).weight (χ v)) := by
    rw [Fintype.prod_prod_type, Fintype.prod_bool]
    dsimp only [slotDist, dfaColorEquivSlots, FinProb.uniform, FinProb.prod]
    simp only [Fintype.card_fin]
    exact mul_comm _ _
  rw [hprod, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  ring

private lemma dfaColorProb_prob_eq_slots (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (E : BinaryDFA n × (Fin n → Bool) → Prop) :
    (dfaColorProb n θ h0 h1).prob E =
      (FinProb.pi (slotDist n θ h0 h1)).prob (fun s => E ((dfaColorEquivSlots n).symm s)) := by
  classical
  simp only [FinProb.prob, Finset.sum_filter]
  rw [← Equiv.sum_comp (dfaColorEquivSlots n)]
  congr 1
  ext p
  simp [dfaColorProb_weight]

private lemma dfaColorProb_expect_eq_slots (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (f : BinaryDFA n × (Fin n → Bool) → ℝ) :
    (dfaColorProb n θ h0 h1).expect f =
      (FinProb.pi (slotDist n θ h0 h1)).expect (fun s => f ((dfaColorEquivSlots n).symm s)) := by
  simp only [FinProb.expect]
  rw [← Equiv.sum_comp (dfaColorEquivSlots n)]
  congr 1
  ext p
  simp [dfaColorProb_weight]

private lemma slots_update_agree {n : ℕ} (s : ∀ i : Bool × Fin n, SlotVal n i)
    (i : Bool × Fin n) (y : SlotVal n i) :
    let p := (dfaColorEquivSlots n).symm s
    let p' := (dfaColorEquivSlots n).symm (Function.update s i y)
    (∀ c' u, (c', u) ≠ i → p.1 c' u = p'.1 c' u) ∧
    (∀ u, (i.1 = false ∨ u ≠ i.2) → p.2 u = p'.2 u) := by
  intro p p'
  constructor
  · intro c' u hne
    have hupd : Function.update s i y (c', u) = s (c', u) := Function.update_of_ne hne y s
    cases c'
    · simp only [p, p', dfaColorEquivSlots]
      exact hupd.symm
    · simp only [p, p', dfaColorEquivSlots]
      exact congrArg Prod.fst hupd.symm
  · intro u hu
    have hne : (true, u) ≠ i := by
      intro heq
      rcases i with ⟨ic, iv⟩
      have h1 : true = ic := congrArg Prod.fst heq
      have h2 : u = iv := congrArg Prod.snd heq
      rcases hu with hfalse | hune
      · exact absurd (h1.trans hfalse) (by decide)
      · exact hune h2
    have hupd : Function.update s i y (true, u) = s (true, u) := Function.update_of_ne hne y s
    simp [p, p', dfaColorEquivSlots, hupd]

private lemma dfaColorProb_mcdiarmid_upper (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (f : BinaryDFA n × (Fin n → Bool) → ℝ) {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hdiff : ∀ (A A' : BinaryDFA n) (χ χ' : Fin n → Bool) (v : Fin n) (c : Bool),
      (∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u) →
      (∀ u, (c = false ∨ u ≠ v) → χ u = χ' u) →
      |f (A, χ) - f (A', χ')| ≤ B) :
    (dfaColorProb n θ h0 h1).prob (fun p => t ≤ f p - (dfaColorProb n θ h0 h1).expect f) ≤
      Real.exp (-t ^ 2 / ((n : ℝ) * B ^ 2)) := by
  rw [dfaColorProb_prob_eq_slots, dfaColorProb_expect_eq_slots]
  have hden : 0 < ∑ _i : Bool × Fin n, B ^ 2 := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  have hmc := FinProb.mcdiarmid_upper (slotDist n θ h0 h1)
    (fun s => f ((dfaColorEquivSlots n).symm s)) (fun _ => B) (fun _ => le_of_lt hB)
    (fun s i y => by
      have hag := slots_update_agree s i y
      exact hdiff _ _ _ _ i.2 i.1 hag.1 hag.2)
    ht hden
  have hsum : (∑ _i : Bool × Fin n, B ^ 2) = 2 * (n : ℝ) * B ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [hsum] at hmc
  have hexp : -2 * t ^ 2 / (2 * (n : ℝ) * B ^ 2) = -t ^ 2 / ((n : ℝ) * B ^ 2) := by
    ring
  rwa [hexp] at hmc

private lemma dfaColorProb_mcdiarmid_lower (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (f : BinaryDFA n × (Fin n → Bool) → ℝ) {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (hdiff : ∀ (A A' : BinaryDFA n) (χ χ' : Fin n → Bool) (v : Fin n) (c : Bool),
      (∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u) →
      (∀ u, (c = false ∨ u ≠ v) → χ u = χ' u) →
      |f (A, χ) - f (A', χ')| ≤ B) :
    (dfaColorProb n θ h0 h1).prob (fun p => t ≤ (dfaColorProb n θ h0 h1).expect f - f p) ≤
      Real.exp (-t ^ 2 / ((n : ℝ) * B ^ 2)) := by
  rw [dfaColorProb_prob_eq_slots, dfaColorProb_expect_eq_slots]
  have hden : 0 < ∑ _i : Bool × Fin n, B ^ 2 := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  have hmc := FinProb.mcdiarmid_lower (slotDist n θ h0 h1)
    (fun s => f ((dfaColorEquivSlots n).symm s)) (fun _ => B) (fun _ => le_of_lt hB)
    (fun s i y => by
      have hag := slots_update_agree s i y
      exact hdiff _ _ _ _ i.2 i.1 hag.1 hag.2)
    ht hden
  have hsum : (∑ _i : Bool × Fin n, B ^ 2) = 2 * (n : ℝ) * B ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [hsum] at hmc
  have hexp : -2 * t ^ 2 / (2 * (n : ℝ) * B ^ 2) = -t ^ 2 / ((n : ℝ) * B ^ 2) := by
    ring
  rwa [hexp] at hmc

/-- Exact probability under `dfaColorProb` of prescribing `S` transitions and `B` blue vertices. -/
private lemma dfaColorProb_prob_constraints (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (S : Finset (Bool × Fin n)) (target : Bool × Fin n → Fin n) (B : Finset (Fin n)) :
    (dfaColorProb n θ h0 h1).prob
      (fun p => (∀ q ∈ S, p.1 q.1 q.2 = target q) ∧ (∀ v ∈ B, p.2 v = true)) =
      ((n : ℝ)⁻¹) ^ S.card * θ ^ B.card := by
  classical
  rw [FinProb.prob_eq_expect_indicator, dfaColorProb]
  trans ((dfaProb n).expect (fun A => if ∀ q ∈ S, A q.1 q.2 = target q then (1 : ℝ) else 0) *
      (FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1)).expect
        (fun χ => if ∀ v ∈ B, χ v = true then (1 : ℝ) else 0))
  · rw [← FinProb.expect_prod_eq_mul]
    simp only [FinProb.expect]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    by_cases h1p : ∀ q ∈ S, p.1 q.1 q.2 = target q <;>
    by_cases h2p : ∀ v ∈ B, p.2 v = true <;>
    split_ifs <;> simp_all
  -- Evaluate the DFA factor via `dfaProb_eq_mapEquiv_pi` and `expect_pi_prod`
  have hA :
      (dfaProb n).expect (fun A => if ∀ q ∈ S, A q.1 q.2 = target q then (1 : ℝ) else 0) =
        ((n : ℝ)⁻¹) ^ S.card := by
    rw [dfaProb_eq_mapEquiv_pi]
    simp only [FinProb.expect, FinProb.mapEquiv]
    rw [← Equiv.sum_comp (dfaEquivPi n).symm]
    change (FinProb.pi (fun _ : Bool × Fin n => FinProb.uniform (Ω := Fin n))).expect
      (fun f => if ∀ q ∈ S, f q = target q then (1 : ℝ) else 0) = _
    have hprod_ind :
        (fun f : (Bool × Fin n) → Fin n => if ∀ q ∈ S, f q = target q then (1 : ℝ) else 0) =
        (fun f : (Bool × Fin n) → Fin n =>
          ∏ q : Bool × Fin n, if q ∈ S then (if f q = target q then (1 : ℝ) else 0) else 1) := by
      ext f
      by_cases hf : ∀ q ∈ S, f q = target q
      · rw [if_pos hf]
        symm
        apply Finset.prod_eq_one
        intro q _
        by_cases hq : q ∈ S
        · simp [hq, hf q hq]
        · simp [hq]
      · rw [if_neg hf]
        push Not at hf
        obtain ⟨q₀, hq₀S, hq₀ne⟩ := hf
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀S, hq₀ne])
    rw [hprod_ind, FinProb.expect_pi_prod
      (f := fun q y => if q ∈ S then if y = target q then (1 : ℝ) else 0 else 1)]
    have hterm : ∀ q : Bool × Fin n,
        (FinProb.uniform (Ω := Fin n)).expect
          (fun y => if q ∈ S then (if y = target q then (1 : ℝ) else 0) else 1) =
        if q ∈ S then (n : ℝ)⁻¹ else 1 := by
      intro q
      by_cases hq : q ∈ S
      · simp [hq, FinProb.expect, FinProb.uniform]
      · simp [hq, FinProb.expect_const]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : (Finset.univ.filter (fun q : Bool × Fin n => q ∈ S)) = S := by
      ext q; simp
    rw [hfilt]
  -- Evaluate the color factor via `expect_pi_prod`
  have hχ :
      (FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1)).expect
        (fun χ => if ∀ v ∈ B, χ v = true then (1 : ℝ) else 0) = θ ^ B.card := by
    have hprod_ind :
        (fun χ : Fin n → Bool => if ∀ v ∈ B, χ v = true then (1 : ℝ) else 0) =
        (fun χ : Fin n → Bool =>
          ∏ v : Fin n, if v ∈ B then (if χ v = true then (1 : ℝ) else 0) else 1) := by
      ext χ
      by_cases hχ' : ∀ v ∈ B, χ v = true
      · rw [if_pos hχ']
        symm
        apply Finset.prod_eq_one
        intro v _
        by_cases hv : v ∈ B
        · simp [hv, hχ' v hv]
        · simp [hv]
      · rw [if_neg hχ']
        push Not at hχ'
        obtain ⟨v₀, hv₀B, hv₀ne⟩ := hχ'
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀B, hv₀ne])
    rw [hprod_ind, FinProb.expect_pi_prod
      (f := fun v b => if v ∈ B then if b = true then (1 : ℝ) else 0 else 1)]
    have hterm : ∀ v : Fin n,
        (FinProb.bernoulli θ h0 h1).expect
          (fun b => if v ∈ B then (if b = true then (1 : ℝ) else 0) else 1) =
        if v ∈ B then θ else 1 := by
      intro v
      by_cases hv : v ∈ B
      · simp [hv, FinProb.expect, FinProb.bernoulli]
      · simp [hv, FinProb.expect_const]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hfilt : (Finset.univ.filter (fun v : Fin n => v ∈ B)) = B := by
      ext v; simp
    rw [hfilt]
  rw [hA, hχ]

/-- Probability of prescribing `S` transitions, `B` blue vertices, plus one fresh edge `k* ∉ S`
hitting a target `dest` that does not depend on `A k*.1 k*.2`. -/
private lemma dfaColorProb_prob_constraints_indep (n : ℕ) [NeZero n] (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (S : Finset (Bool × Fin n)) (target : Bool × Fin n → Fin n) (B : Finset (Fin n))
    (kstar : Bool × Fin n) (hk : kstar ∉ S)
    (dest : BinaryDFA n × (Fin n → Bool) → Fin n)
    (hdest : ∀ (A A' : BinaryDFA n) (χ : Fin n → Bool),
      (∀ q, q ≠ kstar → A q.1 q.2 = A' q.1 q.2) → dest (A, χ) = dest (A', χ)) :
    (dfaColorProb n θ h0 h1).prob
      (fun p => (∀ q ∈ S, p.1 q.1 q.2 = target q) ∧ (∀ v ∈ B, p.2 v = true) ∧
        p.1 kstar.1 kstar.2 = dest p) ≤
      (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
  classical
  -- Rewrite as expectation and average over the single uniform coordinate `A kstar.1 kstar.2`.
  let updA : BinaryDFA n → Fin n → BinaryDFA n := fun A y c v =>
    if (c, v) = kstar then y else A c v
  have hupd_eq : ∀ (A : BinaryDFA n) (y : Fin n) (q : Bool × Fin n),
      q ≠ kstar → updA A y q.1 q.2 = A q.1 q.2 := by
    intro A y q hne
    simp [updA, hne]
  have hupd_at : ∀ (A : BinaryDFA n) (y : Fin n), updA A y kstar.1 kstar.2 = y := by
    intro A y; simp [updA]
  have hweight_upd : ∀ (A : BinaryDFA n) (χ : Fin n → Bool) (y : Fin n),
      (dfaColorProb n θ h0 h1).weight (updA A y, χ) = (dfaColorProb n θ h0 h1).weight (A, χ) := by
    intro A χ y
    simp [dfaColorProb, FinProb.prod, dfaProb, FinProb.uniform]
  -- Define indicator `g p`
  let g : BinaryDFA n × (Fin n → Bool) → ℝ := fun p =>
    if (∀ q ∈ S, p.1 q.1 q.2 = target q) ∧ (∀ v ∈ B, p.2 v = true) ∧
      p.1 kstar.1 kstar.2 = dest p then 1 else 0
  let h : BinaryDFA n × (Fin n → Bool) → ℝ := fun p =>
    if (∀ q ∈ S, p.1 q.1 q.2 = target q) ∧ (∀ v ∈ B, p.2 v = true) then 1 else 0
  have havg : ∀ (A : BinaryDFA n) (χ : Fin n → Bool),
      (∑ y : Fin n, g (updA A y, χ)) = h (A, χ) := by
    intro A χ
    have hS_upd : ∀ y : Fin n,
        (∀ q ∈ S, updA A y q.1 q.2 = target q) ↔ (∀ q ∈ S, A q.1 q.2 = target q) := by
      intro y
      constructor <;> intro hq q hqS
      · rw [← hupd_eq A y q (fun heq => hk (heq ▸ hqS))]; exact hq q hqS
      · rw [hupd_eq A y q (fun heq => hk (heq ▸ hqS))]; exact hq q hqS
    have hdest_upd : ∀ y : Fin n, dest (updA A y, χ) = dest (A, χ) := fun y =>
      hdest (updA A y) A χ (fun q hne => hupd_eq A y q hne)
    by_cases hbase : (∀ q ∈ S, A q.1 q.2 = target q) ∧ (∀ v ∈ B, χ v = true)
    · have hterm : ∀ y : Fin n, g (updA A y, χ) = if y = dest (A, χ) then 1 else 0 := by
        intro y
        dsimp only [g]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (by rw [← hupd_at A y, ← hdest_upd y]; exact h1.2.2)
        · exfalso; exact h1 ⟨(hS_upd y).mpr hbase.1, hbase.2, by rw [hupd_at A y, hdest_upd y]; exact h2⟩
        · rfl
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (dest (A, χ))]
      dsimp only [h]
      rw [ite_eq_left_iff.mpr (fun hc => absurd (Finset.mem_univ (dest (A, χ))) hc),
        ite_eq_left_iff.mpr (fun hc => absurd hbase hc)]
    · have hzero : ∀ y : Fin n, g (updA A y, χ) = 0 := by
        intro y
        dsimp only [g]
        exact ite_eq_right_iff.mpr (fun hc => absurd ⟨(hS_upd y).mp hc.1, hc.2.1⟩ hbase)
      simp_rw [hzero]
      rw [Finset.sum_const_zero]
      dsimp only [h]
      exact (ite_eq_right_iff.mpr (fun hc => absurd hc hbase)).symm
  -- For each `y : Fin n`, shift `A kstar` by `+ y` (a bijection on `BinaryDFA n`).
  let shiftA : Fin n → BinaryDFA n ≃ BinaryDFA n := fun y =>
    { toFun := fun A => updA A (A kstar.1 kstar.2 + y)
      invFun := fun A => updA A (A kstar.1 kstar.2 - y)
      left_inv := fun A => by
        funext c v
        by_cases hcv : (c, v) = kstar
        · rcases hcv with rfl; simp [updA]
        · simp [updA, hcv]
      right_inv := fun A => by
        funext c v
        by_cases hcv : (c, v) = kstar
        · rcases hcv with rfl; simp [updA]
        · simp [updA, hcv] }
  have hshift_expect : ∀ y : Fin n,
      (dfaColorProb n θ h0 h1).expect g =
        (dfaColorProb n θ h0 h1).expect (fun p => g (shiftA y p.1, p.2)) := by
    intro y
    simp only [FinProb.expect]
    rw [← Equiv.sum_comp (Equiv.prodCongr (shiftA y) (Equiv.refl _))]
    apply Finset.sum_congr rfl
    intro ⟨A, χ⟩ _
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, shiftA,
      Equiv.coe_fn_mk, hweight_upd]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsum_y :
      (n : ℝ) * (dfaColorProb n θ h0 h1).expect g =
        (dfaColorProb n θ h0 h1).expect h := by
    calc (n : ℝ) * (dfaColorProb n θ h0 h1).expect g
        = ∑ _y : Fin n, (dfaColorProb n θ h0 h1).expect g := by simp
      _ = ∑ y : Fin n, (dfaColorProb n θ h0 h1).expect (fun p => g (shiftA y p.1, p.2)) := by
          congr 1; ext y; exact hshift_expect y
      _ = (dfaColorProb n θ h0 h1).expect (fun p => ∑ y : Fin n, g (shiftA y p.1, p.2)) :=
          (FinProb.expect_sum _ _ _).symm
      _ = (dfaColorProb n θ h0 h1).expect h := by
          congr 1; ext ⟨A, χ⟩
          have hbij : (∑ y : Fin n, g (shiftA y A, χ)) = ∑ y : Fin n, g (updA A y, χ) := by
            let e : Fin n ≃ Fin n := Equiv.addLeft (A kstar.1 kstar.2)
            rw [← Equiv.sum_comp e (fun y => g (updA A y, χ))]
            rfl
          rw [hbij, havg A χ]
  have hprob_h : (dfaColorProb n θ h0 h1).expect h = ((n : ℝ)⁻¹) ^ S.card * θ ^ B.card := by
    rw [← dfaColorProb_prob_constraints n θ h0 h1 S target B, FinProb.prob_eq_expect_indicator]
    congr 1; ext p; dsimp only [h]; split_ifs <;> rfl
  have hg_eq : (dfaColorProb n θ h0 h1).expect g =
      (n : ℝ)⁻¹ * (dfaColorProb n θ h0 h1).expect h := by
    rw [← hsum_y, inv_mul_cancel_left₀ (ne_of_gt hn_pos)]
  have hEq : (dfaColorProb n θ h0 h1).prob
      (fun p => (∀ q ∈ S, p.1 q.1 q.2 = target q) ∧ (∀ v ∈ B, p.2 v = true) ∧
        p.1 kstar.1 kstar.2 = dest p) =
      (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
    rw [FinProb.prob_eq_expect_indicator, ← hprob_h, ← hg_eq]
    congr 1; ext p; dsimp only [g]; split_ifs <;> rfl
  exact le_of_eq hEq

/-! ## Prefix-Capped Subgraph Functionals & Lemma 4.2(2) Bounded Differences -/

private def isCappedSimpleBlueMerge {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K : ℕ)
    (x y : Fin n) (u : List Bool) : Prop :=
  isSimpleBlueMerge A χ x y u ∧
  isPrefixCappedBlueSafe A χ K u x ∧
  isPrefixCappedBlueSafe A χ K u y

private noncomputable def cappedMergePairsForWord {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (K : ℕ) (u : List Bool) : Finset (Fin n × Fin n) :=
  open Classical in
  Finset.univ.filter (fun p => p.1 < p.2 ∧ isCappedSimpleBlueMerge A χ K p.1 p.2 u)

private noncomputable def cappedBlueEdges {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (K d : ℕ) : Finset (Fin n × Fin n) :=
  open Classical in
  Finset.univ.filter (fun p =>
    p.1 < p.2 ∧ ∃ u : Fin d → Bool, isCappedSimpleBlueMerge A χ K p.1 p.2 (List.ofFn u))

private noncomputable def cappedDeg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (K d : ℕ) (x : Fin n) : ℕ :=
  open Classical in
  ∑ y ∈ Finset.univ.filter (fun y => y ≠ x),
    (Finset.univ.filter (fun u : Fin d → Bool =>
      isCappedSimpleBlueMerge A χ K x y (List.ofFn u))).card

private noncomputable def uncappedDeg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (d : ℕ) (x : Fin n) : ℕ :=
  open Classical in
  ∑ y ∈ Finset.univ.filter (fun y => y ≠ x),
    (Finset.univ.filter (fun u : Fin d → Bool =>
      isSimpleBlueMerge A χ x y (List.ofFn u))).card

private noncomputable def cappedQ {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (K d : ℕ) : ℝ :=
  ∑ x : Fin n, ((cappedDeg A χ K d x : ℝ) ^ 2)

private noncomputable def uncappedQ {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (d : ℕ) : ℝ :=
  ∑ x : Fin n, ((uncappedDeg A χ d x : ℝ) ^ 2)

private lemma isSimpleBlueMerge_symm {n : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    {x y : Fin n} {u : List Bool} (h : isSimpleBlueMerge A χ x y u) :
    isSimpleBlueMerge A χ y x u := by
  obtain ⟨hne, hsx, hsy, heq, h1, h2, h3, h4, h5⟩ := h
  refine ⟨hne.symm, hsy, hsx, heq.symm, h2, h1, ?_, ?_, ?_⟩
  · intro i j hi hj; exact (h3 j i hj hi).symm
  · intro i hi; rw [← heq]; exact h5 i hi
  · intro i hi; rw [← heq]; exact h4 i hi

private lemma isCappedSimpleBlueMerge_symm {n : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool} {K : ℕ}
    {x y : Fin n} {u : List Bool} (h : isCappedSimpleBlueMerge A χ K x y u) :
    isCappedSimpleBlueMerge A χ K y x u :=
  ⟨isSimpleBlueMerge_symm h.1, h.2.2, h.2.1⟩

private lemma isCappedSimpleBlueMerge_of_goodPre {n D K : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    (hpre : goodPreimageEvent n D K A) {x y : Fin n} {u : List Bool}
    (huD : u.length ≤ D) (h : isSimpleBlueMerge A χ x y u) :
    isCappedSimpleBlueMerge A χ K x y u := by
  refine ⟨h, ⟨h.2.1, ?_⟩, ⟨h.2.2.1, ?_⟩⟩
  · intro j hj1 hju
    have hsub : bluePreimageSet A χ (u.take j) (applyWord A (u.take j) x) ⊆
        preimageSet A (u.take j) (applyWord A (u.take j) x) := by
      intro z hz
      simp only [bluePreimageSet, preimageSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.2
    have hlen : (u.take j).length = j := List.length_take_of_le hju
    exact le_trans (Finset.card_le_card hsub) (hpre _ (u.take j) (by omega) (by omega))
  · intro j hj1 hju
    have hsub : bluePreimageSet A χ (u.take j) (applyWord A (u.take j) y) ⊆
        preimageSet A (u.take j) (applyWord A (u.take j) y) := by
      intro z hz
      simp only [bluePreimageSet, preimageSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.2
    have hlen : (u.take j).length = j := List.length_take_of_le hju
    exact le_trans (Finset.card_le_card hsub) (hpre _ (u.take j) (by omega) (by omega))

private lemma capped_eq_on_goodPre {n D K d : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    (hpre : goodPreimageEvent n D K A) (hd : d ≤ D) :
    cappedBlueEdges A χ K d = blueGraphEdges A χ d ∧
    (∀ u : Fin d → Bool, cappedMergePairsForWord A χ K (List.ofFn u) =
      blueMergePairsForWord A χ (List.ofFn u)) ∧
    blueGraphQ A χ d ≤ cappedQ A χ K d := by
  classical
  have hiff : ∀ (x y : Fin n) (u : Fin d → Bool),
      isCappedSimpleBlueMerge A χ K x y (List.ofFn u) ↔
      isSimpleBlueMerge A χ x y (List.ofFn u) := by
    intro x y u
    refine ⟨fun h => h.1, fun h => isCappedSimpleBlueMerge_of_goodPre hpre (by simp [hd]) h⟩
  refine ⟨?_, ?_, ?_⟩
  · ext p; simp [cappedBlueEdges, blueGraphEdges, hiff]
  · intro u; ext p; simp [cappedMergePairsForWord, blueMergePairsForWord, hiff]
  · apply Finset.sum_le_sum
    intro x _
    have hdeg : blueGraphDeg A χ d x ≤ cappedDeg A χ K d x := by
      have hsub_ne : Finset.univ.filter (fun y =>
            (x < y ∧ (x, y) ∈ blueGraphEdges A χ d) ∨
            (y < x ∧ (y, x) ∈ blueGraphEdges A χ d)) ⊆
          Finset.univ.filter (fun y => y ≠ x) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rcases hy with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega
      calc blueGraphDeg A χ d x
          = ∑ _y ∈ Finset.univ.filter (fun y =>
              (x < y ∧ (x, y) ∈ blueGraphEdges A χ d) ∨
              (y < x ∧ (y, x) ∈ blueGraphEdges A χ d)), (1 : ℕ) := by simp [blueGraphDeg]
        _ ≤ ∑ y ∈ Finset.univ.filter (fun y =>
              (x < y ∧ (x, y) ∈ blueGraphEdges A χ d) ∨
              (y < x ∧ (y, x) ∈ blueGraphEdges A χ d)),
              (Finset.univ.filter (fun u : Fin d → Bool =>
                isCappedSimpleBlueMerge A χ K x y (List.ofFn u))).card := by
            apply Finset.sum_le_sum
            intro y hy
            have hy' := (Finset.mem_filter.mp hy).2
            have hex : ∃ u : Fin d → Bool, isSimpleBlueMerge A χ x y (List.ofFn u) := by
              rcases hy' with ⟨_, he⟩ | ⟨_, he⟩
              · exact (Finset.mem_filter.mp he).2.2
              · obtain ⟨u, hu⟩ := (Finset.mem_filter.mp he).2.2
                exact ⟨u, isSimpleBlueMerge_symm hu⟩
            obtain ⟨u, hu⟩ := hex
            exact Finset.one_le_card.mpr
              ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff x y u).mpr hu⟩⟩
        _ ≤ cappedDeg A χ K d x := Finset.sum_le_sum_of_subset hsub_ne
    have hdeg' : (blueGraphDeg A χ d x : ℝ) ≤ (cappedDeg A χ K d x : ℝ) := by exact_mod_cast hdeg
    nlinarith

private lemma cappedQ_le_uncappedQ {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (K d : ℕ) :
    cappedQ A χ K d ≤ uncappedQ A χ d := by
  classical
  apply Finset.sum_le_sum
  intro x _
  have hdeg : cappedDeg A χ K d x ≤ uncappedDeg A χ d x := by
    apply Finset.sum_le_sum
    intro y _
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.1
  have hdeg' : (cappedDeg A χ K d x : ℝ) ≤ (uncappedDeg A χ d x : ℝ) := by exact_mod_cast hdeg
  nlinarith

private lemma cappedMergePairsForWord_sdiff_card {n : ℕ} (A A' : BinaryDFA n)
    (χ χ' : Fin n → Bool) (K : ℕ) (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u)
    (w : List Bool) (hw : 1 ≤ w.length) :
    open Classical in
    (cappedMergePairsForWord A χ K w \ cappedMergePairsForWord A' χ' K w).card ≤
      2 * w.length ^ 2 * K ^ 2 := by
  classical
  set S_old := Finset.univ.filter (fun x =>
      isPrefixCappedBlueSafe A χ K w x ∧
        (¬ isPrefixCappedBlueSafe A' χ' K w x ∨
          ∃ j ≤ w.length, applyWord A (w.take j) x ≠ applyWord A' (w.take j) x))
  have hSold : S_old.card ≤ 2 * w.length ^ 2 * K :=
    master_trajectory_perturbation_one_side A A' χ χ' K v c hA hχ w hw
  -- Every pair `(x, y)` in the sdiff has `x ∈ S_old` or `y ∈ S_old`.
  have hmem_S : ∀ p ∈ cappedMergePairsForWord A χ K w \ cappedMergePairsForWord A' χ' K w,
      p.1 ∈ S_old ∨ p.2 ∈ S_old := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hp1 := (Finset.mem_filter.mp hp.1).2
    have hnot : ¬ isCappedSimpleBlueMerge A' χ' K p.1 p.2 w := by
      intro hc
      exact hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1.1, hc⟩)
    by_contra hneither
    push Not at hneither
    have hok1 : isPrefixCappedBlueSafe A' χ' K w p.1 ∧
        ∀ j ≤ w.length, applyWord A (w.take j) p.1 = applyWord A' (w.take j) p.1 := by
      have h1 : ¬ (isPrefixCappedBlueSafe A χ K w p.1 ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w p.1 ∨
            ∃ j ≤ w.length, applyWord A (w.take j) p.1 ≠ applyWord A' (w.take j) p.1)) := by
        simpa [S_old] using hneither.1
      have h1' : ¬ (¬ isPrefixCappedBlueSafe A' χ' K w p.1 ∨
          ∃ j ≤ w.length, applyWord A (w.take j) p.1 ≠ applyWord A' (w.take j) p.1) :=
        fun h => h1 ⟨hp1.2.2.1, h⟩
      push Not at h1'
      exact h1'
    have hok2 : isPrefixCappedBlueSafe A' χ' K w p.2 ∧
        ∀ j ≤ w.length, applyWord A (w.take j) p.2 = applyWord A' (w.take j) p.2 := by
      have h2 : ¬ (isPrefixCappedBlueSafe A χ K w p.2 ∧
          (¬ isPrefixCappedBlueSafe A' χ' K w p.2 ∨
            ∃ j ≤ w.length, applyWord A (w.take j) p.2 ≠ applyWord A' (w.take j) p.2)) := by
        simpa [S_old] using hneither.2
      have h2' : ¬ (¬ isPrefixCappedBlueSafe A' χ' K w p.2 ∨
          ∃ j ≤ w.length, applyWord A (w.take j) p.2 ≠ applyWord A' (w.take j) p.2) :=
        fun h => h2 ⟨hp1.2.2.2, h⟩
      push Not at h2'
      exact h2'
    apply hnot
    obtain ⟨hne, _, _, heq, ha1, ha2, ha3, ha4, ha5⟩ := hp1.2.1
    have hfull1 : applyWord A w p.1 = applyWord A' w p.1 := by
      simpa [List.take_length] using hok1.2 w.length le_rfl
    have hfull2 : applyWord A w p.2 = applyWord A' w p.2 := by
      simpa [List.take_length] using hok2.2 w.length le_rfl
    refine ⟨⟨hne, hok1.1.1, hok2.1.1, by rw [← hfull1, ← hfull2, heq], ?_, ?_, ?_, ?_, ?_⟩,
      hok1.1, hok2.1⟩
    · intro i j hi hj hij
      rw [← hok1.2 i (le_of_lt hi), ← hok1.2 j (le_of_lt hj)]; exact ha1 i j hi hj hij
    · intro i j hi hj hij
      rw [← hok2.2 i (le_of_lt hi), ← hok2.2 j (le_of_lt hj)]; exact ha2 i j hi hj hij
    · intro i j hi hj
      rw [← hok1.2 i (le_of_lt hi), ← hok2.2 j (le_of_lt hj)]; exact ha3 i j hi hj
    · intro i hi
      rw [← hok1.2 i (le_of_lt hi), ← hfull1]; exact ha4 i hi
    · intro i hi
      rw [← hok2.2 i (le_of_lt hi), ← hfull1]; exact ha5 i hi
  -- Cover `sdiff` by `S_old.biUnion (fun a => (bluePreimageSet A χ w (applyWord A w a)).image ...)`
  let bucket : Fin n → Finset (Fin n × Fin n) := fun a =>
    (bluePreimageSet A χ w (applyWord A w a)).image (fun b => if a < b then (a, b) else (b, a))
  have hsub : cappedMergePairsForWord A χ K w \ cappedMergePairsForWord A' χ' K w ⊆
      S_old.biUnion bucket := by
    intro p hp
    have hp1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hlt : p.1 < p.2 := hp1.1
    rcases hmem_S p hp with h1 | h2
    · refine Finset.mem_biUnion.mpr ⟨p.1, h1, Finset.mem_image.mpr ⟨p.2, ?_, ?_⟩⟩
      · simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp1.2.1.2.2.1, hp1.2.1.2.2.2.1.symm⟩
      · simp [hlt]
    · refine Finset.mem_biUnion.mpr ⟨p.2, h2, Finset.mem_image.mpr ⟨p.1, ?_, ?_⟩⟩
      · simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp1.2.1.2.1, hp1.2.1.2.2.2.1⟩
      · have hnot : ¬ (p.2 < p.1) := by omega
        simp [hnot]
  have hbuck : ∀ a ∈ S_old, (bucket a).card ≤ K := by
    intro a ha
    have hcap := (Finset.mem_filter.mp ha).2.1
    have hle := hcap.2 w.length hw le_rfl
    rw [List.take_length] at hle
    exact le_trans Finset.card_image_le hle
  calc (cappedMergePairsForWord A χ K w \ cappedMergePairsForWord A' χ' K w).card
      ≤ (S_old.biUnion bucket).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ S_old, (bucket a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ S_old, K := Finset.sum_le_sum hbuck
    _ = S_old.card * K := by simp
    _ ≤ (2 * w.length ^ 2 * K) * K := Nat.mul_le_mul_right K hSold
    _ = 2 * w.length ^ 2 * K ^ 2 := by ring

private lemma cappedMergePairsForWord_diff {n d : ℕ} (hd : 1 ≤ d) (A A' : BinaryDFA n)
    (χ χ' : Fin n → Bool) (K : ℕ) (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u)
    (u : Fin d → Bool) :
    |((cappedMergePairsForWord A χ K (List.ofFn u)).card : ℝ) -
      ((cappedMergePairsForWord A' χ' K (List.ofFn u)).card : ℝ)| ≤
      2 * (d : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
  classical
  have h1 : (cappedMergePairsForWord A χ K (List.ofFn u) \
      cappedMergePairsForWord A' χ' K (List.ofFn u)).card ≤ 2 * d ^ 2 * K ^ 2 := by
    simpa [List.length_ofFn] using
      cappedMergePairsForWord_sdiff_card A A' χ χ' K v c hA hχ (List.ofFn u) (by simp [hd])
  have h2 : (cappedMergePairsForWord A' χ' K (List.ofFn u) \
      cappedMergePairsForWord A χ K (List.ofFn u)).card ≤ 2 * d ^ 2 * K ^ 2 := by
    simpa [List.length_ofFn] using
      cappedMergePairsForWord_sdiff_card A' A χ' χ K v c
        (fun c' q hne => (hA c' q hne).symm) (fun q hq => (hχ q hq).symm)
        (List.ofFn u) (by simp [hd])
  have hle1 : (cappedMergePairsForWord A χ K (List.ofFn u)).card ≤
      (cappedMergePairsForWord A' χ' K (List.ofFn u)).card + 2 * d ^ 2 * K ^ 2 := by
    have hs : cappedMergePairsForWord A χ K (List.ofFn u) ⊆
        cappedMergePairsForWord A' χ' K (List.ofFn u) ∪
          (cappedMergePairsForWord A χ K (List.ofFn u) \
            cappedMergePairsForWord A' χ' K (List.ofFn u)) := by
      intro p hp
      by_cases hp' : p ∈ cappedMergePairsForWord A' χ' K (List.ofFn u)
      · exact Finset.mem_union_left _ hp'
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hp'⟩)
    exact le_trans (Finset.card_le_card hs)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left h1 _))
  have hle2 : (cappedMergePairsForWord A' χ' K (List.ofFn u)).card ≤
      (cappedMergePairsForWord A χ K (List.ofFn u)).card + 2 * d ^ 2 * K ^ 2 := by
    have hs : cappedMergePairsForWord A' χ' K (List.ofFn u) ⊆
        cappedMergePairsForWord A χ K (List.ofFn u) ∪
          (cappedMergePairsForWord A' χ' K (List.ofFn u) \
            cappedMergePairsForWord A χ K (List.ofFn u)) := by
      intro p hp
      by_cases hp' : p ∈ cappedMergePairsForWord A χ K (List.ofFn u)
      · exact Finset.mem_union_left _ hp'
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hp'⟩)
    exact le_trans (Finset.card_le_card hs)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left h2 _))
  have hle1' : ((cappedMergePairsForWord A χ K (List.ofFn u)).card : ℝ) ≤
      ((cappedMergePairsForWord A' χ' K (List.ofFn u)).card : ℝ) + 2 * (d : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
    exact_mod_cast hle1
  have hle2' : ((cappedMergePairsForWord A' χ' K (List.ofFn u)).card : ℝ) ≤
      ((cappedMergePairsForWord A χ K (List.ofFn u)).card : ℝ) + 2 * (d : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
    exact_mod_cast hle2
  rw [abs_le]
  constructor <;> linarith

private lemma cappedBlueEdges_diff {n d : ℕ} (hd : 1 ≤ d) (A A' : BinaryDFA n)
    (χ χ' : Fin n → Bool) (K : ℕ) (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u) :
    |((cappedBlueEdges A χ K d).card : ℝ) - ((cappedBlueEdges A' χ' K d).card : ℝ)| ≤
      2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (K : ℝ) ^ 2 := by
  classical
  have hsdiff : ∀ (B B' : BinaryDFA n) (ψ ψ' : Fin n → Bool),
      (∀ c' u, (c', u) ≠ (c, v) → B c' u = B' c' u) →
      (∀ u, (c = false ∨ u ≠ v) → ψ u = ψ' u) →
      (cappedBlueEdges B ψ K d \ cappedBlueEdges B' ψ' K d).card ≤
        2 * d ^ 2 * 2 ^ d * K ^ 2 := by
    intro B B' ψ ψ' hB hψ
    have hsub : cappedBlueEdges B ψ K d \ cappedBlueEdges B' ψ' K d ⊆
        Finset.univ.biUnion (fun u : Fin d → Bool =>
          cappedMergePairsForWord B ψ K (List.ofFn u) \
            cappedMergePairsForWord B' ψ' K (List.ofFn u)) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      obtain ⟨hlt, u, hu⟩ := (Finset.mem_filter.mp hp.1).2
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hu⟩
      · intro hp'
        exact hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, u, (Finset.mem_filter.mp hp').2.2⟩)
    calc (cappedBlueEdges B ψ K d \ cappedBlueEdges B' ψ' K d).card
        ≤ ∑ u : Fin d → Bool,
            (cappedMergePairsForWord B ψ K (List.ofFn u) \
              cappedMergePairsForWord B' ψ' K (List.ofFn u)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin d → Bool, (2 * d ^ 2 * K ^ 2) := by
          apply Finset.sum_le_sum
          intro u _
          simpa [List.length_ofFn] using
            cappedMergePairsForWord_sdiff_card B B' ψ ψ' K v c hB hψ (List.ofFn u) (by simp [hd])
      _ = 2 * d ^ 2 * 2 ^ d * K ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, smul_eq_mul]
          ring
  have h1 := hsdiff A A' χ χ' hA hχ
  have h2 := hsdiff A' A χ' χ (fun c' q hne => (hA c' q hne).symm) (fun q hq => (hχ q hq).symm)
  have hle1 : (cappedBlueEdges A χ K d).card ≤
      (cappedBlueEdges A' χ' K d).card + 2 * d ^ 2 * 2 ^ d * K ^ 2 := by
    have hs : cappedBlueEdges A χ K d ⊆
        cappedBlueEdges A' χ' K d ∪ (cappedBlueEdges A χ K d \ cappedBlueEdges A' χ' K d) := by
      intro p hp
      by_cases hp' : p ∈ cappedBlueEdges A' χ' K d
      · exact Finset.mem_union_left _ hp'
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hp'⟩)
    exact le_trans (Finset.card_le_card hs)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left h1 _))
  have hle2 : (cappedBlueEdges A' χ' K d).card ≤
      (cappedBlueEdges A χ K d).card + 2 * d ^ 2 * 2 ^ d * K ^ 2 := by
    have hs : cappedBlueEdges A' χ' K d ⊆
        cappedBlueEdges A χ K d ∪ (cappedBlueEdges A' χ' K d \ cappedBlueEdges A χ K d) := by
      intro p hp
      by_cases hp' : p ∈ cappedBlueEdges A χ K d
      · exact Finset.mem_union_left _ hp'
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hp'⟩)
    exact le_trans (Finset.card_le_card hs)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left h2 _))
  have hle1' : ((cappedBlueEdges A χ K d).card : ℝ) ≤
      ((cappedBlueEdges A' χ' K d).card : ℝ) + 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (K : ℝ) ^ 2 := by
    exact_mod_cast hle1
  have hle2' : ((cappedBlueEdges A' χ' K d).card : ℝ) ≤
      ((cappedBlueEdges A χ K d).card : ℝ) + 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (K : ℝ) ^ 2 := by
    exact_mod_cast hle2
  rw [abs_le]
  constructor <;> linarith

private lemma cappedDeg_le {n d : ℕ} (hd : 1 ≤ d) (A : BinaryDFA n) (χ : Fin n → Bool)
    (K : ℕ) (x : Fin n) :
    cappedDeg A χ K d x ≤ 2 ^ d * K := by
  classical
  have hswap : cappedDeg A χ K d x =
      ∑ u : Fin d → Bool,
        (Finset.univ.filter (fun y => y ≠ x ∧ isCappedSimpleBlueMerge A χ K x y (List.ofFn u))).card := by
    simp only [cappedDeg, Finset.card_filter]
    rw [Finset.sum_comm]
    congr 1; ext u
    rw [Finset.sum_filter]
    congr 1; ext y
    split_ifs <;> simp_all
  rw [hswap]
  calc ∑ u : Fin d → Bool,
          (Finset.univ.filter (fun y => y ≠ x ∧ isCappedSimpleBlueMerge A χ K x y (List.ofFn u))).card
      ≤ ∑ _u : Fin d → Bool, K := by
        apply Finset.sum_le_sum
        intro u _
        by_cases hne : (Finset.univ.filter (fun y =>
            y ≠ x ∧ isCappedSimpleBlueMerge A χ K x y (List.ofFn u))).Nonempty
        swap
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
        obtain ⟨y₀, hy₀⟩ := hne
        have hcapx := (Finset.mem_filter.mp hy₀).2.2.2.1
        have hsub : Finset.univ.filter (fun y =>
            y ≠ x ∧ isCappedSimpleBlueMerge A χ K x y (List.ofFn u)) ⊆
            bluePreimageSet A χ (List.ofFn u) (applyWord A (List.ofFn u) x) := by
          intro y hy
          have hy' := (Finset.mem_filter.mp hy).2.2.1
          simp only [bluePreimageSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hy'.2.2.1, hy'.2.2.2.1.symm⟩
        have hle := hcapx.2 d hd (by simp)
        have htake : (List.ofFn u).take d = List.ofFn u := List.take_of_length_le (by simp)
        rw [htake] at hle
        exact le_trans (Finset.card_le_card hsub) hle
    _ = 2 ^ d * K := by
        simp [Fintype.card_bool, Fintype.card_fin]

private lemma cappedQ_diff {n d : ℕ} (hd : 1 ≤ d) (A A' : BinaryDFA n)
    (χ χ' : Fin n → Bool) (K : ℕ) (v : Fin n) (c : Bool)
    (hA : ∀ c' u, (c', u) ≠ (c, v) → A c' u = A' c' u)
    (hχ : ∀ u, (c = false ∨ u ≠ v) → χ u = χ' u) :
    |cappedQ A χ K d - cappedQ A' χ' K d| ≤
      8 * (d : ℝ) ^ 2 * (4 : ℝ) ^ d * (K : ℝ) ^ 3 := by
  classical
  have hone : ∀ (B B' : BinaryDFA n) (ψ ψ' : Fin n → Bool),
      (∀ c' u, (c', u) ≠ (c, v) → B c' u = B' c' u) →
      (∀ u, (c = false ∨ u ≠ v) → ψ u = ψ' u) →
      cappedQ B ψ K d - cappedQ B' ψ' K d ≤ 8 * (d : ℝ) ^ 2 * (4 : ℝ) ^ d * (K : ℝ) ^ 3 := by
    intro B B' ψ ψ' hB hψ
    -- Bound `∑ x, (cappedDeg B ψ K d x - cappedDeg B' ψ' K d x)_+ ≤ 4 d^2 2^d K^2`
    have hsum_pos :
        ∑ x : Fin n, (cappedDeg B ψ K d x - cappedDeg B' ψ' K d x) ≤
          4 * d ^ 2 * 2 ^ d * K ^ 2 := by
      -- Each lost `(x, y, u)` with `x ≠ y` corresponds to either `(x, y)` or `(y, x)` in sdiff.
      have hterm : ∀ x : Fin n,
          cappedDeg B ψ K d x - cappedDeg B' ψ' K d x ≤
            ∑ u : Fin d → Bool,
              (Finset.univ.filter (fun y =>
                (x < y ∧ (x, y) ∈ cappedMergePairsForWord B ψ K (List.ofFn u) \
                  cappedMergePairsForWord B' ψ' K (List.ofFn u)) ∨
                (y < x ∧ (y, x) ∈ cappedMergePairsForWord B ψ K (List.ofFn u) \
                  cappedMergePairsForWord B' ψ' K (List.ofFn u)))).card := by
        intro x
        rw [Nat.sub_le_iff_le_add]
        -- Compare `cappedDeg B ψ` with `cappedDeg B' ψ' + lost`
        have hdeg_split : ∀ (C : BinaryDFA n) (φ : Fin n → Bool),
            cappedDeg C φ K d x =
              ∑ u : Fin d → Bool,
                (Finset.univ.filter (fun y =>
                  y ≠ x ∧ isCappedSimpleBlueMerge C φ K x y (List.ofFn u))).card := by
          intro C φ
          simp only [cappedDeg, Finset.card_filter]
          rw [Finset.sum_comm]
          congr 1; ext u
          rw [Finset.sum_filter]
          congr 1; ext y; split_ifs <;> simp_all
        rw [hdeg_split B ψ, hdeg_split B' ψ', ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro u _
        have hsub :
            Finset.univ.filter (fun y => y ≠ x ∧ isCappedSimpleBlueMerge B ψ K x y (List.ofFn u)) ⊆
            Finset.univ.filter (fun y => y ≠ x ∧ isCappedSimpleBlueMerge B' ψ' K x y (List.ofFn u)) ∪
            Finset.univ.filter (fun y =>
              (x < y ∧ (x, y) ∈ cappedMergePairsForWord B ψ K (List.ofFn u) \
                cappedMergePairsForWord B' ψ' K (List.ofFn u)) ∨
              (y < x ∧ (y, x) ∈ cappedMergePairsForWord B ψ K (List.ofFn u) \
                cappedMergePairsForWord B' ψ' K (List.ofFn u))) := by
          intro y hy
          have hy' := (Finset.mem_filter.mp hy).2
          by_cases h' : isCappedSimpleBlueMerge B' ψ' K x y (List.ofFn u)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.1, h'⟩)
          · apply Finset.mem_union_right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases lt_or_gt_of_ne hy'.1 with hlt | hgt
            · right
              refine ⟨hlt, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, isCappedSimpleBlueMerge_symm hy'.2⟩
              · intro hc
                exact h' (isCappedSimpleBlueMerge_symm (Finset.mem_filter.mp hc).2.2)
            · left
              refine ⟨hgt, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hy'.2⟩
              · intro hc
                exact h' (Finset.mem_filter.mp hc).2.2
        exact le_trans (Finset.card_le_card hsub)
          (le_trans (Finset.card_union_le _ _) (by omega))
      calc ∑ x : Fin n, (cappedDeg B ψ K d x - cappedDeg B' ψ' K d x)
          ≤ ∑ x : Fin n, ∑ u : Fin d → Bool,
              (Finset.univ.filter (fun y =>
                (x < y ∧ (x, y) ∈ cappedMergePairsForWord B ψ K (List.ofFn u) \
                  cappedMergePairsForWord B' ψ' K (List.ofFn u)) ∨
                (y < x ∧ (y, x) ∈ cappedMergePairsForWord B ψ K (List.ofFn u) \
                  cappedMergePairsForWord B' ψ' K (List.ofFn u)))).card :=
            Finset.sum_le_sum (fun x _ => hterm x)
        _ = ∑ u : Fin d → Bool, ∑ x : Fin n,
              (Finset.univ.filter (fun y =>
                (x < y ∧ (x, y) ∈ cappedMergePairsForWord B ψ K (List.ofFn u) \
                  cappedMergePairsForWord B' ψ' K (List.ofFn u)) ∨
                (y < x ∧ (y, x) ∈ cappedMergePairsForWord B ψ K (List.ofFn u) \
                  cappedMergePairsForWord B' ψ' K (List.ofFn u)))).card := Finset.sum_comm
        _ ≤ ∑ u : Fin d → Bool,
              (2 * (cappedMergePairsForWord B ψ K (List.ofFn u) \
                cappedMergePairsForWord B' ψ' K (List.ofFn u)).card) := by
            apply Finset.sum_le_sum
            intro u _
            set E := cappedMergePairsForWord B ψ K (List.ofFn u) \
              cappedMergePairsForWord B' ψ' K (List.ofFn u)
            -- Sum over x of incident pairs in E is ≤ 2 * |E|
            have hinc : ∀ x : Fin n,
                (Finset.univ.filter (fun y => (x < y ∧ (x, y) ∈ E) ∨ (y < x ∧ (y, x) ∈ E))).card ≤
                  (E.filter (fun p => p.1 = x)).card + (E.filter (fun p => p.2 = x)).card := by
              intro x
              have hsub : Finset.univ.filter (fun y => (x < y ∧ (x, y) ∈ E) ∨ (y < x ∧ (y, x) ∈ E)) ⊆
                  (E.filter (fun p => p.1 = x)).image Prod.snd ∪
                  (E.filter (fun p => p.2 = x)).image Prod.fst := by
                intro y hy
                rcases (Finset.mem_filter.mp hy).2 with ⟨_, hmem⟩ | ⟨_, hmem⟩
                · exact Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
                · exact Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
              exact le_trans (Finset.card_le_card hsub)
                (le_trans (Finset.card_union_le _ _)
                  (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
            calc ∑ x : Fin n,
                    (Finset.univ.filter (fun y => (x < y ∧ (x, y) ∈ E) ∨ (y < x ∧ (y, x) ∈ E))).card
                ≤ ∑ x : Fin n, ((E.filter (fun p => p.1 = x)).card + (E.filter (fun p => p.2 = x)).card) :=
                  Finset.sum_le_sum (fun x _ => hinc x)
              _ = (∑ x : Fin n, (E.filter (fun p => p.1 = x)).card) +
                    (∑ x : Fin n, (E.filter (fun p => p.2 = x)).card) := Finset.sum_add_distrib
              _ = E.card + E.card := by
                  have h1 : ∑ x : Fin n, (E.filter (fun p => p.1 = x)).card = E.card := by
                    simp only [Finset.card_filter]
                    rw [Finset.sum_comm]
                    simp
                  have h2 : ∑ x : Fin n, (E.filter (fun p => p.2 = x)).card = E.card := by
                    simp only [Finset.card_filter]
                    rw [Finset.sum_comm]
                    simp
                  rw [h1, h2]
              _ = 2 * E.card := by ring
        _ ≤ ∑ _u : Fin d → Bool, (2 * (2 * d ^ 2 * K ^ 2)) := by
            apply Finset.sum_le_sum
            intro u _
            apply Nat.mul_le_mul_left
            simpa [List.length_ofFn] using
              cappedMergePairsForWord_sdiff_card B B' ψ ψ' K v c hB hψ (List.ofFn u) (by simp [hd])
        _ = 4 * d ^ 2 * 2 ^ d * K ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, smul_eq_mul]
            ring
    -- Now bound `cappedQ B ψ - cappedQ B' ψ' ≤ (2 * 2^d * K) * ∑ (D - D')_+`
    have hsum_pos' :
        ∑ x : Fin n, ((cappedDeg B ψ K d x - cappedDeg B' ψ' K d x : ℕ) : ℝ) ≤
          4 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (K : ℝ) ^ 2 := by
      exact_mod_cast hsum_pos
    calc cappedQ B ψ K d - cappedQ B' ψ' K d
        = ∑ x : Fin n, (((cappedDeg B ψ K d x : ℝ) ^ 2) - ((cappedDeg B' ψ' K d x : ℝ) ^ 2)) := by
          simp only [cappedQ, Finset.sum_sub_distrib]
      _ ≤ ∑ x : Fin n, (2 * (2 : ℝ) ^ d * (K : ℝ)) *
            ((cappedDeg B ψ K d x - cappedDeg B' ψ' K d x : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          have h1 : (cappedDeg B ψ K d x : ℝ) ≤ (2 : ℝ) ^ d * (K : ℝ) := by
            exact_mod_cast cappedDeg_le hd B ψ K x
          have h2 : (cappedDeg B' ψ' K d x : ℝ) ≤ (2 : ℝ) ^ d * (K : ℝ) := by
            exact_mod_cast cappedDeg_le hd B' ψ' K x
          by_cases hle : cappedDeg B' ψ' K d x ≤ cappedDeg B ψ K d x
          · rw [Nat.cast_sub hle]
            have hle' : (cappedDeg B' ψ' K d x : ℝ) ≤ (cappedDeg B ψ K d x : ℝ) := by
              exact_mod_cast hle
            nlinarith
          · have hlt : cappedDeg B ψ K d x < cappedDeg B' ψ' K d x := Nat.lt_of_not_le hle
            have hsub0 : cappedDeg B ψ K d x - cappedDeg B' ψ' K d x = 0 :=
              Nat.sub_eq_zero_of_le (le_of_lt hlt)
            rw [hsub0, Nat.cast_zero, mul_zero]
            have hlt' : (cappedDeg B ψ K d x : ℝ) < (cappedDeg B' ψ' K d x : ℝ) := by
              exact_mod_cast hlt
            nlinarith
      _ = (2 * (2 : ℝ) ^ d * (K : ℝ)) *
            ∑ x : Fin n, ((cappedDeg B ψ K d x - cappedDeg B' ψ' K d x : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (2 * (2 : ℝ) ^ d * (K : ℝ)) * (4 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_pos' (by positivity)
      _ = 8 * (d : ℝ) ^ 2 * (4 : ℝ) ^ d * (K : ℝ) ^ 3 := by
          have h4 : ((2 : ℝ) ^ d) * ((2 : ℝ) ^ d) = (4 : ℝ) ^ d := by
            rw [← mul_pow]; norm_num
          calc (2 * (2 : ℝ) ^ d * (K : ℝ)) * (4 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (K : ℝ) ^ 2)
              = 8 * (d : ℝ) ^ 2 * (((2 : ℝ) ^ d) * ((2 : ℝ) ^ d)) * (K : ℝ) ^ 3 := by ring
            _ = 8 * (d : ℝ) ^ 2 * (4 : ℝ) ^ d * (K : ℝ) ^ 3 := by rw [h4]
  rw [abs_le]
  refine ⟨?_, hone A A' χ χ' hA hχ⟩
  have hrev := hone A' A χ' χ (fun c' q hne => (hA c' q hne).symm) (fun q hq => (hχ q hq).symm)
  linarith

/-! ## Lemma 4.1(1)–(2): Exact First Moment & Double-Witness Bound -/

/-- Run `applyWord A w x`, replacing any query to transition `kstar` with `x`. -/
private def safeApplyWord {n : ℕ} (A : BinaryDFA n) (kstar : Bool × Fin n) :
    List Bool → Fin n → Fin n
  | [], x => x
  | c :: ws, x =>
    let next := if (c, x) = kstar then x else A c x
    safeApplyWord A kstar ws next

private lemma safeApplyWord_indep {n : ℕ} (A A' : BinaryDFA n) (kstar : Bool × Fin n)
    (hA : ∀ q, q ≠ kstar → A q.1 q.2 = A' q.1 q.2) (w : List Bool) (x : Fin n) :
    safeApplyWord A kstar w x = safeApplyWord A' kstar w x := by
  induction w generalizing x with
  | nil => rfl
  | cons c ws ih =>
    simp only [safeApplyWord]
    by_cases h : (c, x) = kstar
    · rw [ite_eq_left_iff.mpr (fun hc => absurd h hc),
        ite_eq_left_iff.mpr (fun hc => absurd h hc)]
      exact ih x
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h),
        ite_eq_right_iff.mpr (fun hc => absurd hc h), hA (c, x) h]
      exact ih (A' c x)

private lemma safeApplyWord_eq_applyWord {n : ℕ} (A : BinaryDFA n) (kstar : Bool × Fin n)
    (w : List Bool) (x : Fin n)
    (havoid : ∀ (r : ℕ) (hr : r < w.length), (w[r], applyWord A (w.take r) x) ≠ kstar) :
    safeApplyWord A kstar w x = applyWord A w x := by
  induction w generalizing x with
  | nil => rfl
  | cons c ws ih =>
    have h0 : (c, x) ≠ kstar := by
      simpa using havoid 0 (Nat.zero_lt_succ _)
    simp only [safeApplyWord, applyWord_cons, ite_eq_right_iff.mpr (fun hc => absurd hc h0)]
    apply ih (A c x)
    intro r hr
    have hsucc := havoid (r + 1) (Nat.succ_lt_succ hr)
    simpa [applyWord_cons] using hsucc

/-- Elementary product lower bound: `1 - ∑ a_i ≤ ∏ (1 - a_i)` for `a_i ∈ [0, 1]`. -/
private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x t)
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hprod_nonneg : 0 ≤ ∏ i ∈ t, (1 - a i) :=
      Finset.prod_nonneg (fun i hi => by linarith [h1 i (Finset.mem_insert_of_mem hi)])
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, a i :=
      Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma count_ofFn_eq_card_filter {d : ℕ} (u : Fin d → Bool) (b : Bool) :
    (List.ofFn u).count b = (Finset.univ.filter (fun i : Fin d => u i = b)).card := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => u i.succ)]
    have hsplit : (Finset.univ.filter (fun i : Fin (m + 1) => u i = b)).card =
        (if u 0 = b then 1 else 0) +
        (Finset.univ.filter (fun i : Fin m => u i.succ = b)).card := by
      simp only [Finset.card_filter, Fin.sum_univ_succ]
    rw [hsplit]
    by_cases h0 : u 0 = b <;> simp [h0, add_comm]

/-- Sum of `θ^{2 #_b(u)}` over all `u : Fin d → Bool` equals `(1 + θ²)^d`. -/
private lemma sum_theta_sq_count_true (θ : ℝ) (d : ℕ) :
    ∑ u : Fin d → Bool, θ ^ (2 * (List.ofFn u).count true) = (1 + θ ^ 2) ^ d := by
  have hterm : ∀ u : Fin d → Bool,
      θ ^ (2 * (List.ofFn u).count true) = ∏ i : Fin d, (if u i then θ ^ 2 else 1) := by
    intro u
    rw [count_ofFn_eq_card_filter u true]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul, mul_comm]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (b : Bool) => if b then θ ^ 2 else (1 : ℝ))]
  simp [add_comm]

/-- Tilted word identity at `θ = 3/4, β_* = 25/16, α = 9/25`:
`β_*^d * P_α(u) = (3/4)^{2 #_b(u)}`. -/
private lemma betaStar_mul_wordProbAlpha {d : ℕ} (u : Fin d → Bool) :
    betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) =
      thetaBlue ^ (2 * (List.ofFn u).count true) := by
  have hlen : (List.ofFn u).count false + (List.ofFn u).count true = d := by
    rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin d => u i = false))
        (Finset.univ.filter (fun i : Fin d => u i = true)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion :
        (Finset.univ.filter (fun i : Fin d => u i = false)) ∪
        (Finset.univ.filter (fun i : Fin d => u i = true)) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases u i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  unfold betaStar wordProbAlpha alphaTilt thetaBlue
  have hpow : (25 / 16 : ℝ) ^ d =
      (25 / 16 : ℝ) ^ (List.ofFn u).count false * (25 / 16 : ℝ) ^ (List.ofFn u).count true := by
    rw [← pow_add, hlen]
  rw [hpow]
  have h1 : (25 / 16 : ℝ) ^ ((List.ofFn u).count false) *
      (1 - 9 / 25 : ℝ) ^ ((List.ofFn u).count false) = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : (25 / 16 : ℝ) ^ ((List.ofFn u).count true) *
      (9 / 25 : ℝ) ^ ((List.ofFn u).count true) =
      (3 / 4 : ℝ) ^ (2 * (List.ofFn u).count true) := by
    rw [← mul_pow, pow_mul]; norm_num
  calc (25 / 16 : ℝ) ^ (List.ofFn u).count false * (25 / 16 : ℝ) ^ (List.ofFn u).count true *
        ((1 - 9 / 25 : ℝ) ^ (List.ofFn u).count false * (9 / 25 : ℝ) ^ (List.ofFn u).count true)
      = ((25 / 16 : ℝ) ^ (List.ofFn u).count false * (1 - 9 / 25 : ℝ) ^ (List.ofFn u).count false) *
        ((25 / 16 : ℝ) ^ (List.ofFn u).count true * (9 / 25 : ℝ) ^ (List.ofFn u).count true) := by ring
    _ = 1 * (3 / 4 : ℝ) ^ (2 * (List.ofFn u).count true) := by rw [h1, h2]
    _ = (3 / 4 : ℝ) ^ (2 * (List.ofFn u).count true) := one_mul _

/-- Witness tuple for `isSimpleBlueMerge A χ x y (List.ofFn u)` with `d ≥ 1`. -/
private def validWitnesses {n : ℕ} (d : ℕ) (x y : Fin n) :
    Finset (Fin (2 * d + 1) → Fin n) :=
  open Classical in
  Finset.univ.filter (fun τ =>
    Function.Injective τ ∧
    τ ⟨0, by omega⟩ = x ∧
    τ ⟨d, by omega⟩ = y)

private def witX {n d : ℕ} (τ : Fin (2 * d + 1) → Fin n) (i : ℕ) (hi : i ≤ d) : Fin n :=
  if h : i < d then τ ⟨i, by omega⟩ else τ ⟨2 * d, by omega⟩

private def witY {n d : ℕ} (τ : Fin (2 * d + 1) → Fin n) (i : ℕ) (hi : i ≤ d) : Fin n :=
  if h : i < d then τ ⟨d + i, by omega⟩ else τ ⟨2 * d, by omega⟩

private def witKeys {n d : ℕ} (u : Fin d → Bool) (τ : Fin (2 * d + 1) → Fin n) :
    Finset (Bool × Fin n) :=
  (Finset.univ.image (fun i : Fin d => (u i, τ ⟨i.1, by omega⟩))) ∪
  (Finset.univ.image (fun i : Fin d => (u i, τ ⟨d + i.1, by omega⟩)))

private noncomputable def witTarget {n d : ℕ} (u : Fin d → Bool) (τ : Fin (2 * d + 1) → Fin n)
    (q : Bool × Fin n) : Fin n :=
  open Classical in
  if h1 : ∃ i : Fin d, τ ⟨i.1, by omega⟩ = q.2 then
    witX τ (h1.choose.1 + 1) (by omega)
  else if h2 : ∃ i : Fin d, τ ⟨d + i.1, by omega⟩ = q.2 then
    witY τ (h2.choose.1 + 1) (by omega)
  else q.2

private def witBlue {n d : ℕ} (u : Fin d → Bool) (τ : Fin (2 * d + 1) → Fin n) :
    Finset (Fin n) :=
  ((Finset.univ.filter (fun i : Fin d => u i = true)).image (fun i : Fin d => τ ⟨i.1, by omega⟩)) ∪
  ((Finset.univ.filter (fun i : Fin d => u i = true)).image (fun i : Fin d => τ ⟨d + i.1, by omega⟩))

private def matchesWitness {n d : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (u : Fin d → Bool) (τ : Fin (2 * d + 1) → Fin n) : Prop :=
  (∀ q ∈ witKeys u τ, A q.1 q.2 = witTarget u τ q) ∧
  (∀ v ∈ witBlue u τ, χ v = true)

private lemma card_witKeys {n d : ℕ} (u : Fin d → Bool) {τ : Fin (2 * d + 1) → Fin n}
    (hinj : Function.Injective τ) :
    (witKeys u τ).card = 2 * d := by
  unfold witKeys
  have hdisj : Disjoint
      (Finset.univ.image (fun i : Fin d => (u i, τ ⟨i.1, by omega⟩)))
      (Finset.univ.image (fun i : Fin d => (u i, τ ⟨d + i.1, by omega⟩))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hq2
    have hv : τ ⟨d + j.1, by omega⟩ = τ ⟨i.1, by omega⟩ := congrArg Prod.snd heq
    have hidx := hinj hv
    have : d + j.1 = i.1 := congrArg Fin.val hidx
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 : (Finset.univ.image (fun i : Fin d => (u i, τ ⟨i.1, by omega⟩))).card = d := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j heq
      exact Fin.ext (Fin.mk.inj (hinj (congrArg Prod.snd heq)))
  have h2 : (Finset.univ.image (fun i : Fin d => (u i, τ ⟨d + i.1, by omega⟩))).card = d := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j heq
      have hidx := hinj (congrArg Prod.snd heq)
      have : d + i.1 = d + j.1 := congrArg Fin.val hidx
      exact Fin.ext (by omega)
  omega

private lemma card_witBlue {n d : ℕ} (u : Fin d → Bool) {τ : Fin (2 * d + 1) → Fin n}
    (hinj : Function.Injective τ) :
    (witBlue u τ).card = 2 * (List.ofFn u).count true := by
  unfold witBlue
  have hdisj : Disjoint
      ((Finset.univ.filter (fun i : Fin d => u i = true)).image (fun i : Fin d => τ ⟨i.1, by omega⟩))
      ((Finset.univ.filter (fun i : Fin d => u i = true)).image (fun i : Fin d => τ ⟨d + i.1, by omega⟩)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hv2
    have hidx := hinj heq
    have : d + j.1 = i.1 := congrArg Fin.val hidx
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 : ((Finset.univ.filter (fun i : Fin d => u i = true)).image
      (fun i : Fin d => τ ⟨i.1, by omega⟩)).card =
      (Finset.univ.filter (fun i : Fin d => u i = true)).card := by
    apply Finset.card_image_of_injective
    intro i j heq
    exact Fin.ext (Fin.mk.inj (hinj heq))
  have h2 : ((Finset.univ.filter (fun i : Fin d => u i = true)).image
      (fun i : Fin d => τ ⟨d + i.1, by omega⟩)).card =
      (Finset.univ.filter (fun i : Fin d => u i = true)).card := by
    apply Finset.card_image_of_injective
    intro i j heq
    have : d + i.1 = d + j.1 := congrArg Fin.val (hinj heq)
    exact Fin.ext (by omega)
  rw [h1, h2, count_ofFn_eq_card_filter]
  omega

private lemma prob_matchesWitness (n d : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (u : Fin d → Bool) {τ : Fin (2 * d + 1) → Fin n} (hinj : Function.Injective τ) :
    (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) =
      ((n : ℝ)⁻¹) ^ (2 * d) * θ ^ (2 * (List.ofFn u).count true) := by
  unfold matchesWitness
  rw [dfaColorProb_prob_constraints, card_witKeys u hinj, card_witBlue u hinj]

private lemma witTarget_X {n d : ℕ} (u : Fin d → Bool) {τ : Fin (2 * d + 1) → Fin n}
    (hinj : Function.Injective τ) (i : Fin d) :
    witTarget u τ (u i, τ ⟨i.1, by omega⟩) = witX τ (i.1 + 1) (by omega) := by
  classical
  unfold witTarget
  have hex : ∃ j : Fin d, τ ⟨j.1, by omega⟩ = τ ⟨i.1, by omega⟩ := ⟨i, rfl⟩
  rw [dif_pos hex]
  have hch : hex.choose = i := Fin.ext (Fin.mk.inj (hinj hex.choose_spec))
  simp only [hch]

private lemma witTarget_Y {n d : ℕ} (u : Fin d → Bool) {τ : Fin (2 * d + 1) → Fin n}
    (hinj : Function.Injective τ) (i : Fin d) :
    witTarget u τ (u i, τ ⟨d + i.1, by omega⟩) = witY τ (i.1 + 1) (by omega) := by
  classical
  unfold witTarget
  have hno : ¬ ∃ j : Fin d, τ ⟨j.1, by omega⟩ = τ ⟨d + i.1, by omega⟩ := by
    rintro ⟨j, hj⟩
    have : j.1 = d + i.1 := congrArg Fin.val (hinj hj)
    omega
  have hex : ∃ j : Fin d, τ ⟨d + j.1, by omega⟩ = τ ⟨d + i.1, by omega⟩ := ⟨i, rfl⟩
  rw [dif_neg hno, dif_pos hex]
  have hch : hex.choose = i := by
    have : d + hex.choose.1 = d + i.1 := congrArg Fin.val (hinj hex.choose_spec)
    exact Fin.ext (by omega)
  simp only [hch]

private lemma matchesWitness_applyWord {n d : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    {u : Fin d → Bool} {τ : Fin (2 * d + 1) → Fin n}
    (hinj : Function.Injective τ) (hm : matchesWitness A χ u τ) :
    (∀ (j : ℕ) (hj : j ≤ d),
      applyWord A ((List.ofFn u).take j) (τ ⟨0, by omega⟩) = witX τ j hj) ∧
    (∀ (j : ℕ) (hj : j ≤ d),
      applyWord A ((List.ofFn u).take j) (τ ⟨d, by omega⟩) = witY τ j hj) := by
  constructor
  · intro j hj
    induction j with
    | zero =>
      by_cases hd0 : 0 < d
      · simp [witX, hd0]
      · have hd : d = 0 := by omega
        subst hd; simp [witX]
    | succ r ih =>
      have hr : r < d := by omega
      have hrlen : r < (List.ofFn u).length := by simp [hr]
      rw [applyWord_take_succ A (List.ofFn u) _ hrlen, ih (by omega)]
      simp only [witX, hr, dite_true, List.getElem_ofFn]
      have hmem : (u ⟨r, hr⟩, τ ⟨r, by omega⟩) ∈ witKeys u τ :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)
      rw [hm.1 _ hmem, witTarget_X u hinj ⟨r, hr⟩]
      rfl
  · intro j hj
    induction j with
    | zero =>
      by_cases hd0 : 0 < d
      · simp [witY, hd0]
      · have hd : d = 0 := by omega
        subst hd; simp [witY]
    | succ r ih =>
      have hr : r < d := by omega
      have hrlen : r < (List.ofFn u).length := by simp [hr]
      rw [applyWord_take_succ A (List.ofFn u) _ hrlen, ih (by omega)]
      simp only [witY, hr, dite_true, List.getElem_ofFn]
      have hmem : (u ⟨r, hr⟩, τ ⟨d + r, by omega⟩) ∈ witKeys u τ :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)
      rw [hm.1 _ hmem, witTarget_Y u hinj ⟨r, hr⟩]
      rfl

private lemma isSimpleBlueMerge_iff_exists_witness {n d : ℕ} (hd : 1 ≤ d)
    (A : BinaryDFA n) (χ : Fin n → Bool) (x y : Fin n) (u : Fin d → Bool) :
    isSimpleBlueMerge A χ x y (List.ofFn u) ↔
      ∃ τ ∈ validWitnesses d x y, matchesWitness A χ u τ := by
  classical
  constructor
  · intro h
    obtain ⟨hne, hsx, hsy, heq, ha1, ha2, ha3, ha4, ha5⟩ := h
    let τ : Fin (2 * d + 1) → Fin n := fun k =>
      if h1 : k.1 < d then applyWord A ((List.ofFn u).take k.1) x
      else if h2 : k.1 < 2 * d then applyWord A ((List.ofFn u).take (k.1 - d)) y
      else applyWord A (List.ofFn u) x
    have hτ0 : τ ⟨0, by omega⟩ = x := by simp [τ, show 0 < d by omega]
    have hτd : τ ⟨d, by omega⟩ = y := by simp [τ, show d < 2 * d by omega]
    have hinj : Function.Injective τ := by
      intro i j hij
      apply Fin.ext
      by_contra hne_ij
      by_cases hi1 : i.1 < d <;> by_cases hj1 : j.1 < d
      · simp only [τ, hi1, hj1, dite_true] at hij
        exact ha1 i.1 j.1 (by simp [hi1]) (by simp [hj1]) hne_ij hij
      · by_cases hj2 : j.1 < 2 * d
        · simp only [τ, hi1, hj1, hj2, dite_true, dite_false] at hij
          exact ha3 i.1 (j.1 - d) (by simp [hi1]) (by simp; omega) hij
        · simp only [τ, hi1, hj1, hj2, dite_true, dite_false] at hij
          exact ha4 i.1 (by simp [hi1]) hij
      · by_cases hi2 : i.1 < 2 * d
        · simp only [τ, hi1, hi2, hj1, dite_true, dite_false] at hij
          exact ha3 j.1 (i.1 - d) (by simp [hj1]) (by simp; omega) hij.symm
        · simp only [τ, hi1, hi2, hj1, dite_true, dite_false] at hij
          exact ha4 j.1 (by simp [hj1]) hij.symm
      · by_cases hi2 : i.1 < 2 * d <;> by_cases hj2 : j.1 < 2 * d
        · simp only [τ, hi1, hi2, hj1, hj2, dite_true, dite_false] at hij
          exact ha2 (i.1 - d) (j.1 - d) (by simp; omega) (by simp; omega) (by omega) hij
        · simp only [τ, hi1, hi2, hj1, hj2, dite_true, dite_false] at hij
          exact ha5 (i.1 - d) (by simp; omega) hij
        · simp only [τ, hi1, hi2, hj1, hj2, dite_true, dite_false] at hij
          exact ha5 (j.1 - d) (by simp; omega) hij.symm
        · omega
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hτ0, hτd⟩, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_union.mp hq with hq1 | hq2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq1
        rw [witTarget_X u hinj i]
        have hi1 : i.1 < d := i.2
        have hstep := applyWord_take_succ A (List.ofFn u) x (r := i.1) (by simp [hi1])
        simp only [List.getElem_ofFn] at hstep
        by_cases hsucc : i.1 + 1 < d
        · simp only [τ, witX, hi1, hsucc, dite_true]
          exact hstep.symm
        · have hsucc_eq : i.1 + 1 = d := by omega
          simp only [τ, witX, hi1, hsucc, dite_true, dite_false, lt_irrefl]
          have hnot2 : ¬ (2 * d < 2 * d) := lt_irrefl _
          have hnot1 : ¬ (2 * d < d) := by omega
          simp only [hnot1, hnot2, dite_false]
          rw [← hstep, hsucc_eq, List.take_of_length_le (by simp)]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq2
        rw [witTarget_Y u hinj i]
        have hi1 : i.1 < d := i.2
        have hstep := applyWord_take_succ A (List.ofFn u) y (r := i.1) (by simp [hi1])
        simp only [List.getElem_ofFn] at hstep
        have hnot1 : ¬ (d + i.1 < d) := by omega
        have hlt2 : d + i.1 < 2 * d := by omega
        have hsub_eq : d + i.1 - d = i.1 := by omega
        by_cases hsucc : i.1 + 1 < d
        · have hnot1' : ¬ (d + (i.1 + 1) < d) := by omega
          have hlt2' : d + (i.1 + 1) < 2 * d := by omega
          have hsub_eq' : d + (i.1 + 1) - d = i.1 + 1 := by omega
          simp only [τ, witY, hsucc, hnot1, hlt2, hnot1', hlt2', hsub_eq, hsub_eq',
            dite_true, dite_false]
          exact hstep.symm
        · have hsucc_eq : i.1 + 1 = d := by omega
          have hnot2' : ¬ (2 * d < 2 * d) := lt_irrefl _
          have hnot1' : ¬ (2 * d < d) := by omega
          simp only [τ, witY, hsucc, hnot1, hlt2, hnot1', hnot2', hsub_eq, dite_true, dite_false]
          rw [← hstep, hsucc_eq, List.take_of_length_le (by simp), heq]
    · intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv1
        have hui : u i = true := (Finset.mem_filter.mp hi).2
        have hsafe := (isBlueSafe_take_succ_iff A χ (List.ofFn u) x (r := i.1) (by simp [i.2])).mp
          (isBlueSafe_take hsx (i.1 + 1))
        simp only [τ, i.2, dite_true]
        exact hsafe.2 (by simpa [List.getElem_ofFn] using hui)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv2
        have hui : u i = true := (Finset.mem_filter.mp hi).2
        have hsafe := (isBlueSafe_take_succ_iff A χ (List.ofFn u) y (r := i.1) (by simp [i.2])).mp
          (isBlueSafe_take hsy (i.1 + 1))
        have hnot1 : ¬ (d + i.1 < d) := by omega
        have hlt2 : d + i.1 < 2 * d := by omega
        have hsub_eq : d + i.1 - d = i.1 := by omega
        simp only [τ, hnot1, hlt2, hsub_eq, dite_true, dite_false]
        exact hsafe.2 (by simpa [List.getElem_ofFn] using hui)
  · rintro ⟨τ, hτ, hm⟩
    obtain ⟨hinj, hτ0, hτd⟩ := (Finset.mem_filter.mp hτ).2
    have haw := matchesWitness_applyWord hinj hm
    have hawX : ∀ (j : ℕ) (hj : j ≤ d), applyWord A ((List.ofFn u).take j) x = witX τ j hj := by
      intro j hj; rw [← hτ0]; exact haw.1 j hj
    have hawY : ∀ (j : ℕ) (hj : j ≤ d), applyWord A ((List.ofFn u).take j) y = witY τ j hj := by
      intro j hj; rw [← hτd]; exact haw.2 j hj
    have hfullX : applyWord A (List.ofFn u) x = τ ⟨2 * d, by omega⟩ := by
      have := hawX d le_rfl
      rw [List.take_of_length_le (by simp)] at this
      simpa [witX] using this
    have hfullY : applyWord A (List.ofFn u) y = τ ⟨2 * d, by omega⟩ := by
      have := hawY d le_rfl
      rw [List.take_of_length_le (by simp)] at this
      simpa [witY] using this
    have hsafeX : isBlueSafe A χ (List.ofFn u) x := by
      suffices h : ∀ j ≤ d, isBlueSafe A χ ((List.ofFn u).take j) x by
        simpa [List.take_of_length_le (by simp : (List.ofFn u).length ≤ d)] using h d le_rfl
      intro j hj
      induction j with
      | zero => simp [isBlueSafe]
      | succ r ih =>
        have hr : r < d := by omega
        rw [isBlueSafe_take_succ_iff A χ (List.ofFn u) x (by simp [hr])]
        refine ⟨ih (by omega), fun htrue => ?_⟩
        rw [hawX r (by omega)]
        simp only [witX, hr, dite_true]
        apply hm.2
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨r, hr⟩, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [List.getElem_ofFn] using htrue⟩
    have hsafeY : isBlueSafe A χ (List.ofFn u) y := by
      suffices h : ∀ j ≤ d, isBlueSafe A χ ((List.ofFn u).take j) y by
        simpa [List.take_of_length_le (by simp : (List.ofFn u).length ≤ d)] using h d le_rfl
      intro j hj
      induction j with
      | zero => simp [isBlueSafe]
      | succ r ih =>
        have hr : r < d := by omega
        rw [isBlueSafe_take_succ_iff A χ (List.ofFn u) y (by simp [hr])]
        refine ⟨ih (by omega), fun htrue => ?_⟩
        rw [hawY r (by omega)]
        simp only [witY, hr, dite_true]
        apply hm.2
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, hr⟩, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [List.getElem_ofFn] using htrue⟩
    refine ⟨?_, hsafeX, hsafeY, hfullX.trans hfullY.symm, ?_, ?_, ?_, ?_, ?_⟩
    · intro hxy
      have : (0 : ℕ) = d := congrArg Fin.val (hinj (hτ0.trans (hxy.trans hτd.symm)))
      omega
    · intro i j hi hj hij heq
      simp only [List.length_ofFn] at hi hj
      rw [hawX i (le_of_lt hi), hawX j (le_of_lt hj)] at heq
      simp only [witX, hi, hj, dite_true] at heq
      exact hij (congrArg Fin.val (hinj heq))
    · intro i j hi hj hij heq
      simp only [List.length_ofFn] at hi hj
      rw [hawY i (le_of_lt hi), hawY j (le_of_lt hj)] at heq
      simp only [witY, hi, hj, dite_true] at heq
      have : d + i = d + j := congrArg Fin.val (hinj heq)
      omega
    · intro i j hi hj heq
      simp only [List.length_ofFn] at hi hj
      rw [hawX i (le_of_lt hi), hawY j (le_of_lt hj)] at heq
      simp only [witX, witY, hi, hj, dite_true] at heq
      have : i = d + j := congrArg Fin.val (hinj heq)
      omega
    · intro i hi heq
      simp only [List.length_ofFn] at hi
      rw [hawX i (le_of_lt hi), hfullX] at heq
      simp only [witX, hi, dite_true] at heq
      have : i = 2 * d := congrArg Fin.val (hinj heq)
      omega
    · intro i hi heq
      simp only [List.length_ofFn] at hi
      rw [hawY i (le_of_lt hi), hfullX] at heq
      simp only [witY, hi, dite_true] at heq
      have : d + i = 2 * d := congrArg Fin.val (hinj heq)
      omega

private lemma matchesWitness_unique {n d : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    {x y : Fin n} {u : Fin d → Bool} {τ₁ τ₂ : Fin (2 * d + 1) → Fin n}
    (h1 : τ₁ ∈ validWitnesses d x y) (h2 : τ₂ ∈ validWitnesses d x y)
    (hm1 : matchesWitness A χ u τ₁) (hm2 : matchesWitness A χ u τ₂) :
    τ₁ = τ₂ := by
  obtain ⟨hinj1, h01, hd1⟩ := (Finset.mem_filter.mp h1).2
  obtain ⟨hinj2, h02, hd2⟩ := (Finset.mem_filter.mp h2).2
  have haw1 := matchesWitness_applyWord hinj1 hm1
  have haw2 := matchesWitness_applyWord hinj2 hm2
  funext k
  by_cases hk1 : k.1 < d
  · have e1 := haw1.1 k.1 (le_of_lt hk1)
    have e2 := haw2.1 k.1 (le_of_lt hk1)
    rw [h01] at e1; rw [h02] at e2
    simp only [witX, hk1, dite_true] at e1 e2
    exact e1.symm.trans e2
  · by_cases hk2 : k.1 < 2 * d
    · have e1 := haw1.2 (k.1 - d) (by omega)
      have e2 := haw2.2 (k.1 - d) (by omega)
      rw [hd1] at e1; rw [hd2] at e2
      have hlt : k.1 - d < d := by omega
      have hadd : d + (k.1 - d) = k.1 := by omega
      simp only [witY, hlt, dite_true, hadd] at e1 e2
      exact e1.symm.trans e2
    · have hk_eq : k.1 = 2 * d := by omega
      have e1 := haw1.1 d le_rfl
      have e2 := haw2.1 d le_rfl
      rw [h01] at e1; rw [h02] at e2
      simp only [witX, lt_irrefl, dite_false] at e1 e2
      have hfin : k = ⟨2 * d, by omega⟩ := Fin.ext hk_eq
      rw [hfin]
      exact e1.symm.trans e2

/-- Exact cardinality of `validWitnesses d x y` for `x ≠ y` and `1 ≤ d`: `(n - 2).descFactorial (2 * d - 1)`. -/
private lemma card_validWitnesses {n d : ℕ} (hd : 1 ≤ d) {x y : Fin n} (hxy : x ≠ y) :
    (validWitnesses d x y).card = (n - 2).descFactorial (2 * d - 1) := by
  classical
  -- Bijection between `validWitnesses d x y` and `Fin (2 * d - 1) ↪ {v : Fin n // v ≠ x ∧ v ≠ y}`.
  let idx : Fin (2 * d - 1) → Fin (2 * d + 1) := fun j =>
    if h : j.1 < d - 1 then ⟨j.1 + 1, by omega⟩ else ⟨j.1 + 2, by omega⟩
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    apply Fin.ext
    dsimp only [idx] at hab
    split_ifs at hab with ha hb hb <;>
    · have h := Fin.mk.inj hab; omega
  have hidx_ne0 : ∀ j : Fin (2 * d - 1), idx j ≠ ⟨0, by omega⟩ := by
    intro j heq; dsimp only [idx] at heq; split_ifs at heq <;>
    · have h := Fin.mk.inj heq; omega
  have hidx_ned : ∀ j : Fin (2 * d - 1), idx j ≠ ⟨d, by omega⟩ := by
    intro j heq; dsimp only [idx] at heq; split_ifs at heq with h <;>
    · have h' := Fin.mk.inj heq; omega
  let e : {τ // τ ∈ validWitnesses d x y} ≃ (Fin (2 * d - 1) ↪ {v : Fin n // v ≠ x ∧ v ≠ y}) :=
    { toFun := fun ⟨τ, hτ⟩ =>
        have hτ' := (Finset.mem_filter.mp hτ).2
        ⟨fun j => ⟨τ (idx j),
          fun heq => hidx_ne0 j (hτ'.1 (heq.trans hτ'.2.1.symm)),
          fun heq => hidx_ned j (hτ'.1 (heq.trans hτ'.2.2.symm))⟩,
         fun a b hab => hidx_inj (hτ'.1 (congrArg Subtype.val hab))⟩
      invFun := fun f =>
        ⟨fun k =>
          if hk0 : k.1 = 0 then x
          else if hkd : k.1 = d then y
          else if hkl : k.1 < d then (f ⟨k.1 - 1, by omega⟩).1
          else (f ⟨k.1 - 2, by omega⟩).1,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           refine ⟨?_, by simp, by simp [show d ≠ 0 by omega]⟩
           intro a b hab
           apply Fin.ext
           dsimp only at hab
           by_cases ha0 : a.1 = 0
           · rw [dif_pos ha0] at hab
             by_cases hb0 : b.1 = 0
             · omega
             · rw [dif_neg hb0] at hab
               by_cases hbd : b.1 = d
               · rw [dif_pos hbd] at hab; exact absurd hab hxy
               · rw [dif_neg hbd] at hab
                 by_cases hbl : b.1 < d
                 · rw [dif_pos hbl] at hab; exact absurd hab.symm (f _).2.1
                 · rw [dif_neg hbl] at hab; exact absurd hab.symm (f _).2.1
           · rw [dif_neg ha0] at hab
             by_cases had : a.1 = d
             · rw [dif_pos had] at hab
               by_cases hb0 : b.1 = 0
               · rw [dif_pos hb0] at hab; exact absurd hab.symm hxy
               · rw [dif_neg hb0] at hab
                 by_cases hbd : b.1 = d
                 · omega
                 · rw [dif_neg hbd] at hab
                   by_cases hbl : b.1 < d
                   · rw [dif_pos hbl] at hab; exact absurd hab.symm (f _).2.2
                   · rw [dif_neg hbl] at hab; exact absurd hab.symm (f _).2.2
             · rw [dif_neg had] at hab
               by_cases hb0 : b.1 = 0
               · rw [dif_pos hb0] at hab
                 by_cases hal : a.1 < d
                 · rw [dif_pos hal] at hab; exact absurd hab (f _).2.1
                 · rw [dif_neg hal] at hab; exact absurd hab (f _).2.1
               · rw [dif_neg hb0] at hab
                 by_cases hbd : b.1 = d
                 · rw [dif_pos hbd] at hab
                   by_cases hal : a.1 < d
                   · rw [dif_pos hal] at hab; exact absurd hab (f _).2.2
                   · rw [dif_neg hal] at hab; exact absurd hab (f _).2.2
                 · rw [dif_neg hbd] at hab
                   by_cases hal : a.1 < d <;> by_cases hbl : b.1 < d
                   · rw [dif_pos hal, dif_pos hbl] at hab
                     have := Fin.mk.inj (f.injective (Subtype.ext hab)); omega
                   · rw [dif_pos hal, dif_neg hbl] at hab
                     have := Fin.mk.inj (f.injective (Subtype.ext hab)); omega
                   · rw [dif_neg hal, dif_pos hbl] at hab
                     have := Fin.mk.inj (f.injective (Subtype.ext hab)); omega
                   · rw [dif_neg hal, dif_neg hbl] at hab
                     have := Fin.mk.inj (f.injective (Subtype.ext hab)); omega⟩⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        apply Subtype.ext
        have hτ' := (Finset.mem_filter.mp hτ).2
        funext k
        by_cases hk0 : k.1 = 0
        · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
          dsimp only
          rw [dif_pos hk0, hk]
          exact hτ'.2.1.symm
        · by_cases hkd : k.1 = d
          · have hk : k = ⟨d, by omega⟩ := Fin.ext hkd
            dsimp only
            rw [dif_neg hk0, dif_pos hkd, hk]
            exact hτ'.2.2.symm
          · by_cases hkl : k.1 < d
            · have hlt : k.1 - 1 < d - 1 := by omega
              have hfin : (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * d + 1)) = k :=
                Fin.ext (show k.1 - 1 + 1 = k.1 by omega)
              dsimp only
              rw [dif_neg hk0, dif_neg hkd, dif_pos hkl]
              change τ (idx ⟨k.1 - 1, by omega⟩) = τ k
              simp only [idx, hlt, dite_true, hfin]
            · have hnot : ¬ (k.1 - 2 < d - 1) := by omega
              have hfin : (⟨k.1 - 2 + 2, by omega⟩ : Fin (2 * d + 1)) = k :=
                Fin.ext (show k.1 - 2 + 2 = k.1 by omega)
              dsimp only
              rw [dif_neg hk0, dif_neg hkd, dif_neg hkl]
              change τ (idx ⟨k.1 - 2, by omega⟩) = τ k
              simp only [idx, hnot, dite_false, hfin]
      right_inv := fun f => by
        ext j
        by_cases hj : j.1 < d - 1
        · have h1 : j.1 + 1 ≠ 0 := by omega
          have h2 : j.1 + 1 ≠ d := by omega
          have h3 : j.1 + 1 < d := by omega
          simp [idx, hj, h1, h2, h3]
        · have h1 : j.1 + 2 ≠ 0 := by omega
          have h2 : j.1 + 2 ≠ d := by omega
          have h3 : ¬ (j.1 + 2 < d) := by omega
          simp [idx, hj, h1, h2, h3] }
  have hcard_sub : Fintype.card {v : Fin n // v ≠ x ∧ v ≠ y} = n - 2 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun v : Fin n => v ≠ x ∧ v ≠ y) =
        Finset.univ \ ({x, y} : Finset (Fin n)) := by
      ext v; simp [not_or]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hxy]
  calc (validWitnesses d x y).card
      = Fintype.card {τ // τ ∈ validWitnesses d x y} := (Fintype.card_coe _).symm
    _ = Fintype.card (Fin (2 * d - 1) ↪ {v : Fin n // v ≠ x ∧ v ≠ y}) := Fintype.card_congr e
    _ = (Fintype.card {v : Fin n // v ≠ x ∧ v ≠ y}).descFactorial (Fintype.card (Fin (2 * d - 1))) :=
        Fintype.card_embedding_eq
    _ = (n - 2).descFactorial (2 * d - 1) := by rw [hcard_sub, Fintype.card_fin]

/-- Exact probability of `isSimpleBlueMerge A χ x y (List.ofFn u)` for `x ≠ y`, `d ≥ 1`. -/
private lemma prob_isSimpleBlueMerge_eq (n d : ℕ) [NeZero n] (hd : 1 ≤ d)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {x y : Fin n} (hxy : x ≠ y) (u : Fin d → Bool) :
    (dfaColorProb n θ h0 h1).prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) =
      (((n - 2).descFactorial (2 * d - 1) : ℝ) * ((n : ℝ)⁻¹) ^ (2 * d)) *
        θ ^ (2 * (List.ofFn u).count true) := by
  classical
  have hdisj_sum :
      (dfaColorProb n θ h0 h1).prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) =
        ∑ τ ∈ validWitnesses d x y,
          (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) := by
    simp only [FinProb.prob, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hp hc)]
      obtain ⟨τ₀, hτ₀, hm₀⟩ := (isSimpleBlueMerge_iff_exists_witness hd p.1 p.2 x y u).mp hp
      rw [Finset.sum_eq_single τ₀]
      · exact (ite_eq_left_iff.mpr (fun hc => absurd hm₀ hc)).symm
      · intro τ hτ hne
        exact ite_eq_right_iff.mpr (fun hm => absurd (matchesWitness_unique hτ hτ₀ hm hm₀) hne)
      · intro hnot; exact absurd hτ₀ hnot
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hp)]
      symm
      apply Finset.sum_eq_zero
      intro τ hτ
      exact ite_eq_right_iff.mpr (fun hm =>
        absurd ((isSimpleBlueMerge_iff_exists_witness hd p.1 p.2 x y u).mpr ⟨τ, hτ, hm⟩) hp)
  rw [hdisj_sum]
  have hterm : ∀ τ ∈ validWitnesses d x y,
      (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) =
        ((n : ℝ)⁻¹) ^ (2 * d) * θ ^ (2 * (List.ofFn u).count true) := by
    intro τ hτ
    exact prob_matchesWitness n d θ h0 h1 u (Finset.mem_filter.mp hτ).2.1
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_validWitnesses hd hxy]
  ring

private lemma descFactorial_le_pow (m k : ℕ) : (m.descFactorial k : ℝ) ≤ (m : ℝ) ^ k := by
  have h : m.descFactorial k ≤ m ^ k := Nat.descFactorial_le_pow m k
  exact_mod_cast h

private lemma descFactorial_div_pow_ge (n d : ℕ) (hd : 1 ≤ d) (hnd : 2 * d + 1 ≤ n) :
    1 - (2 * (d : ℝ) + 1) * (d : ℝ) / (n : ℝ) ≤
      ((n - 2).descFactorial (2 * d - 1) : ℝ) / (n : ℝ) ^ (2 * d - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hprod : ((n - 2).descFactorial (2 * d - 1) : ℝ) / (n : ℝ) ^ (2 * d - 1) =
      ∏ j ∈ Finset.range (2 * d - 1), (1 - ((j + 2 : ℕ) : ℝ) / (n : ℝ)) := by
    have hpow : (n : ℝ) ^ (2 * d - 1) = ∏ _j ∈ Finset.range (2 * d - 1), (n : ℝ) := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hpow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hjlt : j < 2 * d - 1 := Finset.mem_range.mp hj
    have hle : j + 2 ≤ n := by omega
    have hsub : ((n - 2 - j : ℕ) : ℝ) = (n : ℝ) - ((j + 2 : ℕ) : ℝ) := by
      have : n - 2 - j = n - (j + 2) := by omega
      rw [this, Nat.cast_sub hle]
    rw [hsub, sub_div, div_self (ne_of_gt hn_pos)]
  rw [hprod]
  have h0 : ∀ j ∈ Finset.range (2 * d - 1), (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) / (n : ℝ) :=
    fun j _ => by positivity
  have h1 : ∀ j ∈ Finset.range (2 * d - 1), ((j + 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    intro j hj
    have hjlt : j < 2 * d - 1 := Finset.mem_range.mp hj
    rw [div_le_one hn_pos]
    exact_mod_cast (show j + 2 ≤ n by omega)
  have hlow := one_sub_sum_le_prod_one_sub (Finset.range (2 * d - 1))
    (fun j => ((j + 2 : ℕ) : ℝ) / (n : ℝ)) h0 h1
  have hsum_exact : ∑ j ∈ Finset.range (2 * d - 1), (j + 2) ≤ (2 * d + 1) * d := by
    have h2 : 2 * ∑ j ∈ Finset.range (2 * d - 1), (j + 2) ≤ 2 * ((2 * d + 1) * d) := by
      have hgauss : ∑ j ∈ Finset.range (2 * d - 1), (j + 2) =
          (∑ j ∈ Finset.range (2 * d - 1), j) + ∑ _j ∈ Finset.range (2 * d - 1), 2 :=
        Finset.sum_add_distrib
      rw [hgauss, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have htri := Finset.sum_range_id_mul_two (2 * d - 1)
      have hmul : 2 * (∑ j ∈ Finset.range (2 * d - 1), j) = (2 * d - 1) * (2 * d - 2) := by
        have hsub : 2 * d - 1 - 1 = 2 * d - 2 := by omega
        rw [hsub] at htri
        linarith
      zify [show 1 ≤ 2 * d by omega, show 2 ≤ 2 * d by omega] at hmul ⊢
      nlinarith
    omega
  have hsum_real : ∑ j ∈ Finset.range (2 * d - 1), ((j + 2 : ℕ) : ℝ) / (n : ℝ) ≤
      (2 * (d : ℝ) + 1) * (d : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
    exact_mod_cast hsum_exact
  linarith

/-! ## Composable Two-Branch Reveal Helpers & Lemma 4.1(2) -/

private lemma applyWord_drop_take_succ {n d : ℕ} (A : BinaryDFA n) (v : Fin d → Bool)
    (ℓ₀ k : ℕ) (hk : ℓ₀ + k < d) (start : Fin n) :
    applyWord A (((List.ofFn v).drop ℓ₀).take (k + 1)) start =
      A (v ⟨ℓ₀ + k, hk⟩) (applyWord A (((List.ofFn v).drop ℓ₀).take k) start) := by
  have hlen : k < ((List.ofFn v).drop ℓ₀).length := by
    rw [List.length_drop, List.length_ofFn]; omega
  rw [applyWord_take_succ A ((List.ofFn v).drop ℓ₀) start hlen]
  simp only [List.getElem_drop, List.getElem_ofFn]

private lemma applyWord_drop_eq_take {n d : ℕ} (A : BinaryDFA n) (v : Fin d → Bool)
    (ℓ₀ : ℕ) (hℓ : ℓ₀ ≤ d) (start : Fin n) :
    applyWord A ((List.ofFn v).drop ℓ₀) start =
      applyWord A (((List.ofFn v).drop ℓ₀).take (d - ℓ₀)) start := by
  have hlen : ((List.ofFn v).drop ℓ₀).length ≤ d - ℓ₀ := by simp
  rw [List.take_of_length_le hlen]

/-- Helper: build the `m` fresh transition constraints for a simple walk of length `m`
starting from `start` at offset `ℓ₀` with intermediate vertices `seq : Fin m → Fin n`
(all outside `A_set` and pairwise distinct). -/
private def branchKeys {n d : ℕ} (v : Fin d → Bool) (ℓ₀ m : ℕ) (hm : ℓ₀ + m ≤ d)
    (start : Fin n) (seq : Fin m → Fin n) : Finset (Bool × Fin n) :=
  Finset.univ.image (fun j : Fin m =>
    (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩))

private noncomputable def branchTarget {n d : ℕ} (v : Fin d → Bool) (ℓ₀ m : ℕ) (hm : ℓ₀ + m ≤ d)
    (start : Fin n) (seq : Fin m → Fin n) (baseTarget : Bool × Fin n → Fin n)
    (q : Bool × Fin n) : Fin n :=
  open Classical in
  if h : ∃ j : Fin m,
      (v ⟨ℓ₀ + j.1, by omega⟩, if h0 : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩) = q then
    seq h.choose
  else baseTarget q

private lemma prob_avoid_branch (n d : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (S : Finset (Bool × Fin n)) (target : Bool × Fin n → Fin n) (B : Finset (Fin n))
    (A_set : Finset (Fin n)) (hSA : ∀ q ∈ S, q.2 ∈ A_set)
    (v : Fin d → Bool) (ℓ₀ : ℕ) (hℓ : ℓ₀ < d) (start : Fin n)
    (hstart : (v ⟨ℓ₀, hℓ⟩, start) ∉ S)
    (dest : Bool × Fin n → BinaryDFA n × (Fin n → Bool) → Fin n)
    (hdest_indep : ∀ kstar (A A' : BinaryDFA n) (χ : Fin n → Bool),
      (∀ q, q ≠ kstar → A q.1 q.2 = A' q.1 q.2) → dest kstar (A, χ) = dest kstar (A', χ)) :
    (dfaColorProb n θ h0 h1).prob (fun p =>
      (∀ q ∈ S, p.1 q.1 q.2 = target q) ∧
      (∀ b ∈ B, p.2 b = true) ∧
      (∀ i, ℓ₀ < i → i < d →
        applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start ∉ A_set) ∧
      (∀ i j, ℓ₀ ≤ i → i < d → ℓ₀ ≤ j → j < d → i ≠ j →
        applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start ≠
        applyWord p.1 (((List.ofFn v).drop ℓ₀).take (j - ℓ₀)) start) ∧
      applyWord p.1 ((List.ofFn v).drop ℓ₀) start =
        dest (v ⟨d - 1, by omega⟩,
          applyWord p.1 (((List.ofFn v).drop ℓ₀).take (d - 1 - ℓ₀)) start) p) ≤
      (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
  classical
  set m := d - 1 - ℓ₀
  have hm : ℓ₀ + m ≤ d := by omega
  let goodSeq : Finset (Fin m → Fin n) :=
    Finset.univ.filter (fun seq =>
      Function.Injective seq ∧ (∀ j : Fin m, seq j ∉ A_set) ∧ (∀ j : Fin m, seq j ≠ start))
  let seqEv : (Fin m → Fin n) → BinaryDFA n × (Fin n → Bool) → Prop := fun seq p =>
    let S' := S ∪ branchKeys v ℓ₀ m hm start seq
    let target' := branchTarget v ℓ₀ m hm start seq target
    let lastV := if h : m = 0 then start else seq ⟨m - 1, by omega⟩
    let kstar := (v ⟨d - 1, by omega⟩, lastV)
    (∀ q ∈ S', p.1 q.1 q.2 = target' q) ∧ (∀ b ∈ B, p.2 b = true) ∧
      p.1 kstar.1 kstar.2 = dest kstar p
  -- Step 1: the event implies `∃ seq ∈ goodSeq, seqEv seq p`.
  have hcover : ∀ p,
      ((∀ q ∈ S, p.1 q.1 q.2 = target q) ∧
       (∀ b ∈ B, p.2 b = true) ∧
       (∀ i, ℓ₀ < i → i < d →
         applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start ∉ A_set) ∧
       (∀ i j, ℓ₀ ≤ i → i < d → ℓ₀ ≤ j → j < d → i ≠ j →
         applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start ≠
         applyWord p.1 (((List.ofFn v).drop ℓ₀).take (j - ℓ₀)) start) ∧
       applyWord p.1 ((List.ofFn v).drop ℓ₀) start =
         dest (v ⟨d - 1, by omega⟩,
           applyWord p.1 (((List.ofFn v).drop ℓ₀).take (d - 1 - ℓ₀)) start) p) →
      ∃ seq ∈ goodSeq, seqEv seq p := by
    intro p ⟨hS, hB, havoid, hsimp, hmerge⟩
    let seq : Fin m → Fin n := fun j =>
      applyWord p.1 (((List.ofFn v).drop ℓ₀).take (j.1 + 1)) start
    have hseq_inj : Function.Injective seq := by
      intro a b hab
      apply Fin.ext
      by_contra hne
      have := hsimp (ℓ₀ + a.1 + 1) (ℓ₀ + b.1 + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have ha : ℓ₀ + a.1 + 1 - ℓ₀ = a.1 + 1 := by omega
      have hb : ℓ₀ + b.1 + 1 - ℓ₀ = b.1 + 1 := by omega
      rw [ha, hb] at this
      exact this hab
    have hseq_av : ∀ j : Fin m, seq j ∉ A_set := by
      intro j
      have := havoid (ℓ₀ + j.1 + 1) (by omega) (by omega)
      have hj : ℓ₀ + j.1 + 1 - ℓ₀ = j.1 + 1 := by omega
      rwa [hj] at this
    have hseq_ne : ∀ j : Fin m, seq j ≠ start := by
      intro j
      have := hsimp (ℓ₀ + j.1 + 1) ℓ₀ (by omega) (by omega) le_rfl hℓ (by omega)
      have hj : ℓ₀ + j.1 + 1 - ℓ₀ = j.1 + 1 := by omega
      have h0 : ℓ₀ - ℓ₀ = 0 := by omega
      rw [hj, h0] at this
      simpa using this
    refine ⟨seq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq_inj, hseq_av, hseq_ne⟩, ?_, hB, ?_⟩
    · -- All keys in `S ∪ branchKeys` match `branchTarget`
      intro q hq
      -- First check `branchKeys` is disjoint from `S` and injective on `j`
      have hkey_inj : ∀ j₁ j₂ : Fin m,
          (v ⟨ℓ₀ + j₁.1, by omega⟩, if h : j₁.1 = 0 then start else seq ⟨j₁.1 - 1, by omega⟩) =
          (v ⟨ℓ₀ + j₂.1, by omega⟩, if h : j₂.1 = 0 then start else seq ⟨j₂.1 - 1, by omega⟩) →
          j₁ = j₂ := by
        intro j₁ j₂ heq
        have hv := congrArg Prod.snd heq
        by_cases h10 : j₁.1 = 0 <;> by_cases h20 : j₂.1 = 0
        · exact Fin.ext (by omega)
        · simp only [h10, h20, dite_true, dite_false] at hv
          exact absurd hv.symm (hseq_ne _)
        · simp only [h10, h20, dite_true, dite_false] at hv
          exact absurd hv (hseq_ne _)
        · simp only [h10, h20, dite_false] at hv
          have := Fin.mk.inj (hseq_inj hv)
          exact Fin.ext (by omega)
      have hdisj : ∀ j : Fin m,
          (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩) ∉ S := by
        intro j hmem
        by_cases hj0 : j.1 = 0
        · simp only [hj0, dite_true] at hmem
          have hfin : (⟨ℓ₀ + 0, by omega⟩ : Fin d) = ⟨ℓ₀, hℓ⟩ := Fin.ext (Nat.add_zero ℓ₀)
          rw [hfin] at hmem
          exact hstart hmem
        · simp only [hj0, dite_false] at hmem
          exact hseq_av _ (hSA _ hmem)
      rcases Finset.mem_union.mp hq with hqS | hqB
      · unfold branchTarget
        have hno : ¬ ∃ j : Fin m,
            (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩) = q := by
          rintro ⟨j, rfl⟩; exact hdisj j hqS
        rw [dif_neg hno]
        exact hS q hqS
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqB
        unfold branchTarget
        have hex : ∃ j' : Fin m,
            (v ⟨ℓ₀ + j'.1, by omega⟩, if h : j'.1 = 0 then start else seq ⟨j'.1 - 1, by omega⟩) =
            (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩) := ⟨j, rfl⟩
        rw [dif_pos hex, hkey_inj hex.choose j hex.choose_spec]
        have hstep := applyWord_drop_take_succ p.1 v ℓ₀ j.1 (by omega) start
        by_cases hj0 : j.1 = 0
        · simp only [hj0, dite_true, seq] at hstep ⊢
          simpa using hstep.symm
        · simp only [hj0, dite_false, seq]
          have hsub : j.1 - 1 + 1 = j.1 := by omega
          rw [hsub]
          exact hstep.symm
    · -- Final edge `kstar` matches `dest kstar p`
      have hlast : (if h : m = 0 then start else seq ⟨m - 1, by omega⟩) =
          applyWord p.1 (((List.ofFn v).drop ℓ₀).take (d - 1 - ℓ₀)) start := by
        by_cases hm0 : m = 0
        · simp [hm0, m]
        · simp only [hm0, dite_false, seq]
          have hsub : m - 1 + 1 = d - 1 - ℓ₀ := by omega
          rw [hsub]
      rw [hlast, ← hmerge, applyWord_drop_eq_take p.1 v ℓ₀ (le_of_lt hℓ) start]
      have hsucc : d - ℓ₀ = (d - 1 - ℓ₀) + 1 := by omega
      rw [hsucc]
      have hstep := applyWord_drop_take_succ p.1 v ℓ₀ (d - 1 - ℓ₀) (by omega) start
      have hfin : (⟨ℓ₀ + (d - 1 - ℓ₀), by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
        Fin.ext (show ℓ₀ + (d - 1 - ℓ₀) = d - 1 by omega)
      rw [hfin] at hstep
      exact hstep.symm
  -- Step 2: bound each `seq ∈ goodSeq` via `dfaColorProb_prob_constraints_indep`
  have hbound : ∀ seq ∈ goodSeq,
      (dfaColorProb n θ h0 h1).prob (seqEv seq) ≤
        (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ (S.card + m) * θ ^ B.card) := by
    intro seq hseq
    obtain ⟨hseq_inj, hseq_av, hseq_ne⟩ := (Finset.mem_filter.mp hseq).2
    have hkey_inj : Function.Injective (fun j : Fin m =>
        (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩)) := by
      intro j₁ j₂ heq
      have hv := congrArg Prod.snd heq
      by_cases h10 : j₁.1 = 0 <;> by_cases h20 : j₂.1 = 0
      · exact Fin.ext (by omega)
      · simp only [h10, h20, dite_true, dite_false] at hv; exact absurd hv.symm (hseq_ne _)
      · simp only [h10, h20, dite_true, dite_false] at hv; exact absurd hv (hseq_ne _)
      · simp only [h10, h20, dite_false] at hv
        have := Fin.mk.inj (hseq_inj hv)
        exact Fin.ext (by omega)
    have hdisj : Disjoint S (branchKeys v ℓ₀ m hm start seq) := by
      rw [Finset.disjoint_right]
      intro q hqB hqS
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqB
      by_cases hj0 : j.1 = 0
      · simp only [hj0, dite_true] at hqS
        have hfin : (⟨ℓ₀ + 0, by omega⟩ : Fin d) = ⟨ℓ₀, hℓ⟩ := Fin.ext (Nat.add_zero ℓ₀)
        rw [hfin] at hqS; exact hstart hqS
      · simp only [hj0, dite_false] at hqS
        exact hseq_av _ (hSA _ hqS)
    have hcard_S' : (S ∪ branchKeys v ℓ₀ m hm start seq).card = S.card + m := by
      rw [Finset.card_union_of_disjoint hdisj, branchKeys,
        Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_fin]
    let lastV := if h : m = 0 then start else seq ⟨m - 1, by omega⟩
    let kstar := (v ⟨d - 1, by omega⟩, lastV)
    have hk_not : kstar ∉ S ∪ branchKeys v ℓ₀ m hm start seq := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hqS | hqB
      · by_cases hm0 : m = 0
        · simp only [kstar, lastV, hm0, dite_true] at hqS
          have hfin : (⟨d - 1, by omega⟩ : Fin d) = ⟨ℓ₀, hℓ⟩ := Fin.ext (show d - 1 = ℓ₀ by omega)
          rw [hfin] at hqS; exact hstart hqS
        · simp only [kstar, lastV, hm0, dite_false] at hqS
          exact hseq_av _ (hSA _ hqS)
      · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hqB
        have hv := congrArg Prod.snd heq
        by_cases hm0 : m = 0
        · have hjlt := j.2; omega
        · by_cases hj0 : j.1 = 0
          · simp only [kstar, lastV, hm0, hj0, dite_true, dite_false] at hv
            exact hseq_ne ⟨m - 1, by omega⟩ hv.symm
          · simp only [kstar, lastV, hm0, hj0, dite_false] at hv
            have := Fin.mk.inj (hseq_inj hv)
            have hjlt := j.2; omega
    have hind := dfaColorProb_prob_constraints_indep n θ h0 h1
      (S ∪ branchKeys v ℓ₀ m hm start seq) (branchTarget v ℓ₀ m hm start seq target) B
      kstar hk_not (dest kstar) (hdest_indep kstar)
    rw [hcard_S'] at hind
    exact hind
  -- Step 3: union bound over `goodSeq` (`card ≤ n^m`).
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  calc (dfaColorProb n θ h0 h1).prob _
      ≤ (dfaColorProb n θ h0 h1).prob (fun p => ∃ seq ∈ goodSeq, seqEv seq p) :=
        FinProb.prob_mono _ hcover
    _ ≤ ∑ seq ∈ goodSeq, (dfaColorProb n θ h0 h1).prob (seqEv seq) :=
        FinProb.prob_exists_finset_le _ _ _
    _ ≤ ∑ _seq ∈ goodSeq, ((n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ (S.card + m) * θ ^ B.card)) :=
        Finset.sum_le_sum hbound
    _ = (goodSeq.card : ℝ) * ((n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ (S.card + m) * θ ^ B.card)) := by simp
    _ ≤ ((n : ℝ) ^ m) * ((n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ (S.card + m) * θ ^ B.card)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hle : goodSeq.card ≤ n ^ m := by
          calc goodSeq.card ≤ Fintype.card (Fin m → Fin n) := Finset.card_le_univ _
            _ = n ^ m := by simp [Fintype.card_fun, Fintype.card_fin]
        exact_mod_cast hle
    _ = (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
        rw [pow_add]
        have hcancel : (n : ℝ) ^ m * ((n : ℝ)⁻¹) ^ m = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hn_pos), one_pow]
        calc (n : ℝ) ^ m * ((n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * ((n : ℝ)⁻¹) ^ m * θ ^ B.card))
            = ((n : ℝ) ^ m * ((n : ℝ)⁻¹) ^ m) * ((n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card)) := by ring
          _ = (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by rw [hcancel, one_mul]

private lemma prob_hit_branch_continuation (n d : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (S : Finset (Bool × Fin n)) (target : Bool × Fin n → Fin n) (B : Finset (Fin n))
    (A_set : Finset (Fin n)) (hSA : ∀ q ∈ S, q.2 ∈ A_set)
    (v : Fin d → Bool) (ℓ₀ : ℕ) (hℓ : ℓ₀ < d) (start : Fin n)
    (hstart : (v ⟨ℓ₀, hℓ⟩, start) ∉ S)
    (Extra : BinaryDFA n × (Fin n → Bool) → Prop)
    (M : ℝ) (hM : 0 ≤ M)
    (hcont : ∀ (S' : Finset (Bool × Fin n)) (target' : Bool × Fin n → Fin n)
      (A_set' : Finset (Fin n)),
      S ⊆ S' → A_set ⊆ A_set' → (∀ q ∈ S', q.2 ∈ A_set') →
      (∀ q ∈ S, target' q = target q) →
      (∀ q ∈ S' \ S, q.2 = start ∨ q.2 ∈ A_set' \ A_set) →
      (A_set'.card ≤ A_set.card + d) →
      (∀ a ∈ A_set' \ A_set, ∃ i, ℓ₀ ≤ i ∧ i < d ∧
        ∀ p : BinaryDFA n × (Fin n → Bool), (∀ q ∈ S', p.1 q.1 q.2 = target' q) →
          applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start = a) →
      (dfaColorProb n θ h0 h1).prob (fun p =>
        (∀ q ∈ S', p.1 q.1 q.2 = target' q) ∧ (∀ b ∈ B, p.2 b = true) ∧ Extra p) ≤
        M * (((n : ℝ)⁻¹) ^ S'.card * θ ^ B.card)) :
    (dfaColorProb n θ h0 h1).prob (fun p =>
      (∀ q ∈ S, p.1 q.1 q.2 = target q) ∧
      (∀ b ∈ B, p.2 b = true) ∧
      (∃ i, ℓ₀ < i ∧ i < d ∧
        applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start ∈ A_set) ∧
      (∀ i j, ℓ₀ ≤ i → i < d → ℓ₀ ≤ j → j < d → i ≠ j →
        applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start ≠
        applyWord p.1 (((List.ofFn v).drop ℓ₀).take (j - ℓ₀)) start) ∧
      Extra p) ≤
      (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
        M * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
  classical
  set R := d - 1 - ℓ₀
  -- Union bound over `k : Fin R` (meaning first hit is at step `r = ℓ₀ + k.1 + 1 < d`).
  let hitAtK : Fin R → BinaryDFA n × (Fin n → Bool) → Prop := fun k p =>
    (∀ q ∈ S, p.1 q.1 q.2 = target q) ∧
    (∀ b ∈ B, p.2 b = true) ∧
    (applyWord p.1 (((List.ofFn v).drop ℓ₀).take (k.1 + 1)) start ∈ A_set) ∧
    (∀ j : ℕ, j < k.1 →
      applyWord p.1 (((List.ofFn v).drop ℓ₀).take (j + 1)) start ∉ A_set) ∧
    (∀ i j, ℓ₀ ≤ i → i < d → ℓ₀ ≤ j → j < d → i ≠ j →
      applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start ≠
      applyWord p.1 (((List.ofFn v).drop ℓ₀).take (j - ℓ₀)) start) ∧
    Extra p
  have hcoverK : ∀ p,
      ((∀ q ∈ S, p.1 q.1 q.2 = target q) ∧
       (∀ b ∈ B, p.2 b = true) ∧
       (∃ i, ℓ₀ < i ∧ i < d ∧
         applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start ∈ A_set) ∧
       (∀ i j, ℓ₀ ≤ i → i < d → ℓ₀ ≤ j → j < d → i ≠ j →
         applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) start ≠
         applyWord p.1 (((List.ofFn v).drop ℓ₀).take (j - ℓ₀)) start) ∧
       Extra p) →
      ∃ k ∈ (Finset.univ : Finset (Fin R)), hitAtK k p := by
    intro p ⟨hS, hB, ⟨i₀, hi₀1, hi₀2, hi₀A⟩, hsimp, hExtra⟩
    have hex : ∃ m : ℕ, m < R ∧
        applyWord p.1 (((List.ofFn v).drop ℓ₀).take (m + 1)) start ∈ A_set :=
      ⟨i₀ - ℓ₀ - 1, by omega, by
        have : i₀ - ℓ₀ - 1 + 1 = i₀ - ℓ₀ := by omega
        rwa [this]⟩
    let k0 := Nat.find hex
    have hk0_spec := Nat.find_spec hex
    refine ⟨⟨k0, hk0_spec.1⟩, Finset.mem_univ _, hS, hB, hk0_spec.2, ?_, hsimp, hExtra⟩
    intro j hj hmem
    exact Nat.find_min hex hj ⟨lt_trans hj hk0_spec.1, hmem⟩
  -- For each `k : Fin R`, bound `prob (hitAtK k) ≤ (A_set.card / n) * M * (n⁻¹^|S| * θ^|B|)`.
  have hboundK : ∀ k : Fin R,
      (dfaColorProb n θ h0 h1).prob (hitAtK k) ≤
        ((A_set.card : ℝ) * (n : ℝ)⁻¹) * M * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
    intro k
    have hk_le : ℓ₀ + (k.1 + 1) ≤ d := by omega
    let goodPair : Finset (Fin (k.1 + 1) → Fin n) :=
      Finset.univ.filter (fun seq =>
        seq ⟨k.1, by omega⟩ ∈ A_set ∧
        (∀ j : Fin (k.1 + 1), j.1 < k.1 → seq j ∉ A_set) ∧
        (∀ j : Fin (k.1 + 1), j.1 < k.1 → seq j ≠ start) ∧
        (∀ j₁ j₂ : Fin (k.1 + 1), j₁.1 < k.1 → j₂.1 < k.1 → seq j₁ = seq j₂ → j₁ = j₂))
    let pairEv : (Fin (k.1 + 1) → Fin n) → BinaryDFA n × (Fin n → Bool) → Prop := fun seq p =>
      (∀ q ∈ S ∪ branchKeys v ℓ₀ (k.1 + 1) hk_le start seq,
        p.1 q.1 q.2 = branchTarget v ℓ₀ (k.1 + 1) hk_le start seq target q) ∧
      (∀ b ∈ B, p.2 b = true) ∧ Extra p
    have hcov_seq : ∀ p, hitAtK k p → ∃ seq ∈ goodPair, pairEv seq p := by
      intro p ⟨hS, hB, hhit, hnohit, hsimp, hExtra⟩
      let seq : Fin (k.1 + 1) → Fin n := fun j =>
        applyWord p.1 (((List.ofFn v).drop ℓ₀).take (j.1 + 1)) start
      have hmem_good : seq ∈ goodPair := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit, ?_, ?_, ?_⟩
        · intro j hj; exact hnohit j.1 hj
        · intro j hj
          have := hsimp (ℓ₀ + j.1 + 1) ℓ₀ (by omega) (by omega) le_rfl hℓ (by omega)
          have h1' : ℓ₀ + j.1 + 1 - ℓ₀ = j.1 + 1 := by omega
          have h0' : ℓ₀ - ℓ₀ = 0 := by omega
          rw [h1', h0'] at this
          simpa using this
        · intro j₁ j₂ _ _ heq
          apply Fin.ext
          by_contra hne
          have := hsimp (ℓ₀ + j₁.1 + 1) (ℓ₀ + j₂.1 + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          have ha : ℓ₀ + j₁.1 + 1 - ℓ₀ = j₁.1 + 1 := by omega
          have hb : ℓ₀ + j₂.1 + 1 - ℓ₀ = j₂.1 + 1 := by omega
          rw [ha, hb] at this
          exact this heq
      obtain ⟨_, hseq_av, hseq_ne, hseq_inj⟩ := (Finset.mem_filter.mp hmem_good).2
      have hkey_inj : Function.Injective (fun j : Fin (k.1 + 1) =>
          (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩)) := by
        intro j₁ j₂ heq
        have hv := congrArg Prod.snd heq
        have hj1lt := j₁.2; have hj2lt := j₂.2
        by_cases h10 : j₁.1 = 0 <;> by_cases h20 : j₂.1 = 0
        · exact Fin.ext (by omega)
        · simp only [h10, h20, dite_true, dite_false] at hv
          exact absurd hv.symm (hseq_ne ⟨j₂.1 - 1, by omega⟩ (show j₂.1 - 1 < k.1 by omega))
        · simp only [h10, h20, dite_true, dite_false] at hv
          exact absurd hv (hseq_ne ⟨j₁.1 - 1, by omega⟩ (show j₁.1 - 1 < k.1 by omega))
        · simp only [h10, h20, dite_false] at hv
          have := Fin.mk.inj (hseq_inj ⟨j₁.1 - 1, by omega⟩ ⟨j₂.1 - 1, by omega⟩
            (show j₁.1 - 1 < k.1 by omega) (show j₂.1 - 1 < k.1 by omega) hv)
          exact Fin.ext (by omega)
      have hdisj : ∀ j : Fin (k.1 + 1),
          (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩) ∉ S := by
        intro j hmem
        have hjlt := j.2
        by_cases hj0 : j.1 = 0
        · simp only [hj0, dite_true] at hmem
          have hfin : (⟨ℓ₀ + 0, by omega⟩ : Fin d) = ⟨ℓ₀, hℓ⟩ := Fin.ext (Nat.add_zero ℓ₀)
          rw [hfin] at hmem; exact hstart hmem
        · simp only [hj0, dite_false] at hmem
          exact hseq_av ⟨j.1 - 1, by omega⟩ (show j.1 - 1 < k.1 by omega) (hSA _ hmem)
      refine ⟨seq, hmem_good, ?_, hB, hExtra⟩
      intro q hq
      rcases Finset.mem_union.mp hq with hqS | hqB
      · unfold branchTarget
        have hno : ¬ ∃ j : Fin (k.1 + 1),
            (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩) = q := by
          rintro ⟨j, rfl⟩; exact hdisj j hqS
        rw [dif_neg hno]
        exact hS q hqS
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqB
        unfold branchTarget
        have hex : ∃ j' : Fin (k.1 + 1),
            (v ⟨ℓ₀ + j'.1, by omega⟩, if h : j'.1 = 0 then start else seq ⟨j'.1 - 1, by omega⟩) =
            (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩) := ⟨j, rfl⟩
        rw [dif_pos hex, hkey_inj hex.choose_spec]
        have hstep := applyWord_drop_take_succ p.1 v ℓ₀ j.1 (by omega) start
        by_cases hj0 : j.1 = 0
        · simp only [hj0, dite_true, seq] at hstep ⊢
          simpa using hstep.symm
        · simp only [hj0, dite_false, seq]
          have hsub : j.1 - 1 + 1 = j.1 := by omega
          rw [hsub]; exact hstep.symm
    have hbound_seq : ∀ seq ∈ goodPair,
        (dfaColorProb n θ h0 h1).prob (pairEv seq) ≤
          M * (((n : ℝ)⁻¹) ^ (S.card + (k.1 + 1)) * θ ^ B.card) := by
      intro seq hseq
      obtain ⟨_, hseq_av, hseq_ne, hseq_inj⟩ := (Finset.mem_filter.mp hseq).2
      have hkey_inj : Function.Injective (fun j : Fin (k.1 + 1) =>
          (v ⟨ℓ₀ + j.1, by omega⟩, if h : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩)) := by
        intro j₁ j₂ heq
        have hv := congrArg Prod.snd heq
        have hj1lt := j₁.2; have hj2lt := j₂.2
        by_cases h10 : j₁.1 = 0 <;> by_cases h20 : j₂.1 = 0
        · exact Fin.ext (by omega)
        · simp only [h10, h20, dite_true, dite_false] at hv
          exact absurd hv.symm (hseq_ne ⟨j₂.1 - 1, by omega⟩ (show j₂.1 - 1 < k.1 by omega))
        · simp only [h10, h20, dite_true, dite_false] at hv
          exact absurd hv (hseq_ne ⟨j₁.1 - 1, by omega⟩ (show j₁.1 - 1 < k.1 by omega))
        · simp only [h10, h20, dite_false] at hv
          have := Fin.mk.inj (hseq_inj ⟨j₁.1 - 1, by omega⟩ ⟨j₂.1 - 1, by omega⟩
            (show j₁.1 - 1 < k.1 by omega) (show j₂.1 - 1 < k.1 by omega) hv)
          exact Fin.ext (by omega)
      have hdisj : Disjoint S (branchKeys v ℓ₀ (k.1 + 1) hk_le start seq) := by
        rw [Finset.disjoint_right]
        intro q hqB hqS
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqB
        have hjlt := j.2
        by_cases hj0 : j.1 = 0
        · simp only [hj0, dite_true] at hqS
          have hfin : (⟨ℓ₀ + 0, by omega⟩ : Fin d) = ⟨ℓ₀, hℓ⟩ := Fin.ext (Nat.add_zero ℓ₀)
          rw [hfin] at hqS; exact hstart hqS
        · simp only [hj0, dite_false] at hqS
          exact hseq_av ⟨j.1 - 1, by omega⟩ (show j.1 - 1 < k.1 by omega) (hSA _ hqS)
      have hcard_S' : (S ∪ branchKeys v ℓ₀ (k.1 + 1) hk_le start seq).card = S.card + (k.1 + 1) := by
        rw [Finset.card_union_of_disjoint hdisj, branchKeys,
          Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_fin]
      let A_set' : Finset (Fin n) :=
        A_set ∪ (insert start ((Finset.univ.filter (fun j : Fin (k.1 + 1) => j.1 < k.1)).image seq))
      -- Wait: if `start ∉ A_set`, is `start ∈ A_set' \ A_set`? We only need `i ≥ ℓ₀`, wait `hcont` says `ℓ₀ < i`!
      -- If `start ∉ A_set`, `start` would be in `A_set' \ A_set` at `i = ℓ₀`, not `ℓ₀ < i`.
      -- Let's check: does `prob_hit_branch_continuation` ever get called with `start ∉ A_set`?
      -- YES! In Lemma 4.1(3) Case u ≠ v, `start = z ∉ A_set`!
      -- And in `Extra`, `x̃` avoids `z = z_0` TOO (because `isSimpleBlueMerge` forbids `x̃_j = z_0`)!
      -- So changing `ℓ₀ < i` to `ℓ₀ ≤ i` in `hcont` makes `start ∈ A_set'` work for ALL cases!
      let S' := S ∪ branchKeys v ℓ₀ (k.1 + 1) hk_le start seq
      let target' := branchTarget v ℓ₀ (k.1 + 1) hk_le start seq target
      have hwalk_eq : ∀ (p : BinaryDFA n × (Fin n → Bool)),
          (∀ q ∈ S', p.1 q.1 q.2 = target' q) →
          ∀ (j : ℕ) (hj : j ≤ k.1 + 1),
            applyWord p.1 (((List.ofFn v).drop ℓ₀).take j) start =
              if h0' : j = 0 then start else seq ⟨j - 1, by omega⟩ := by
        intro p hp j hj
        induction j with
        | zero => simp
        | succ r ih =>
          have hr : r < k.1 + 1 := by omega
          rw [applyWord_drop_take_succ p.1 v ℓ₀ r (by omega) start, ih (by omega)]
          have hmem : (v ⟨ℓ₀ + r, by omega⟩, if h0' : r = 0 then start else seq ⟨r - 1, by omega⟩) ∈ S' :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)
          have hpr := hp _ hmem
          rw [hpr]
          unfold target' branchTarget
          have hex : ∃ j' : Fin (k.1 + 1),
              (v ⟨ℓ₀ + j'.1, by omega⟩, if h0' : j'.1 = 0 then start else seq ⟨j'.1 - 1, by omega⟩) =
              (v ⟨ℓ₀ + r, by omega⟩, if h0' : r = 0 then start else seq ⟨r - 1, by omega⟩) := ⟨⟨r, hr⟩, rfl⟩
          have hch : hex.choose = ⟨r, hr⟩ := hkey_inj (by simpa using hex.choose_spec)
          rw [dif_pos hex, hch]
          simp
      have hSA' : ∀ q ∈ S', q.2 ∈ A_set' := by
        intro q hq
        rcases Finset.mem_union.mp hq with hqS | hqB
        · exact Finset.mem_union_left _ (hSA q hqS)
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqB
          apply Finset.mem_union_right
          by_cases hj0 : j.1 = 0
          · simp only [hj0, dite_true]; exact Finset.mem_insert_self _ _
          · simp only [hj0, dite_false]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨⟨j.1 - 1, by have := j.2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j.1 - 1 < k.1 by have := j.2; omega⟩, rfl⟩)
      have htarg' : ∀ q ∈ S, target' q = target q := by
        intro q hqS
        unfold target' branchTarget
        have hno : ¬ ∃ j : Fin (k.1 + 1),
            (v ⟨ℓ₀ + j.1, by omega⟩, if h0' : j.1 = 0 then start else seq ⟨j.1 - 1, by omega⟩) = q := by
          rintro ⟨j, rfl⟩
          exact Finset.disjoint_right.mp hdisj
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hqS
        rw [dif_neg hno]
      have hnewS : ∀ q ∈ S' \ S, q.2 = start ∨ q.2 ∈ A_set' \ A_set := by
        intro q hq
        rw [Finset.mem_sdiff] at hq
        rcases Finset.mem_union.mp hq.1 with h1' | h2'
        · exact absurd h1' hq.2
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2'
          by_cases hj0 : j.1 = 0
          · simp only [hj0, dite_true]; exact Or.inl trivial
          · simp only [hj0, dite_false]
            right
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
              (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨⟨j.1 - 1, by have := j.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j.1 - 1 < k.1 by have := j.2; omega⟩,
                  rfl⟩)),
              hseq_av ⟨j.1 - 1, by have := j.2; omega⟩ (show j.1 - 1 < k.1 by have := j.2; omega)⟩
      have hcardA' : A_set'.card ≤ A_set.card + d := by
        have h1 : (insert start ((Finset.univ.filter (fun j : Fin (k.1 + 1) => j.1 < k.1)).image seq)).card ≤
            1 + ((Finset.univ.filter (fun j : Fin (k.1 + 1) => j.1 < k.1)).image seq).card :=
          le_trans (Finset.card_insert_le _ _) (by omega)
        have h2 : ((Finset.univ.filter (fun j : Fin (k.1 + 1) => j.1 < k.1)).image seq).card ≤ k.1 + 1 := by
          calc _ ≤ (Finset.univ.filter (fun j : Fin (k.1 + 1) => j.1 < k.1)).card := Finset.card_image_le
            _ ≤ (Finset.univ : Finset (Fin (k.1 + 1))).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = k.1 + 1 := by simp
        have hklt := k.2
        calc A_set'.card ≤ A_set.card +
              (insert start ((Finset.univ.filter (fun j : Fin (k.1 + 1) => j.1 < k.1)).image seq)).card :=
            Finset.card_union_le _ _
          _ ≤ A_set.card + d := by omega
      have hc := hcont S' target' A_set' Finset.subset_union_left Finset.subset_union_left hSA' htarg'
        hnewS hcardA'
        (fun a ha => by
          rw [Finset.mem_sdiff] at ha
          have ha2 : a = start ∨ a ∈ (Finset.univ.filter (fun j : Fin (k.1 + 1) => j.1 < k.1)).image seq := by
            rcases Finset.mem_union.mp ha.1 with h1' | h2'
            · exact absurd h1' ha.2
            · exact Finset.mem_insert.mp h2'
          rcases ha2 with rfl | himg
          · exact ⟨ℓ₀, le_rfl, hℓ, fun p _ => by simp⟩
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himg
            have hjk : j.1 < k.1 := (Finset.mem_filter.mp hj).2
            refine ⟨ℓ₀ + j.1 + 1, by omega, by omega, fun p hp => ?_⟩
            have hsub : ℓ₀ + j.1 + 1 - ℓ₀ = j.1 + 1 := by omega
            rw [hsub, hwalk_eq p hp (j.1 + 1) (by omega)]
            simp)
      rwa [hcard_S'] at hc
    -- Cardinality of `goodPair`: `seq k ∈ A_set` (`|A_set|` choices) and `seq 0..k-1 ∈ Fin n` (`n^k` choices).
    have hcard_good : goodPair.card ≤ A_set.card * n ^ k.1 := by
      let f : (Fin (k.1 + 1) → Fin n) → Fin n × (Fin k.1 → Fin n) :=
        fun seq => (seq ⟨k.1, by omega⟩, fun j => seq ⟨j.1, by omega⟩)
      have hfinj : Function.Injective f := by
        intro s₁ s₂ hf
        funext j
        by_cases hjk : j.1 < k.1
        · have h2 := congrFun (congrArg Prod.snd hf) ⟨j.1, hjk⟩
          exact h2
        · have hjeq : j = ⟨k.1, by omega⟩ := Fin.ext (show j.1 = k.1 by have := j.2; omega)
          rw [hjeq]
          exact congrArg Prod.fst hf
      have himg : goodPair.image f ⊆ A_set ×ˢ (Finset.univ : Finset (Fin k.1 → Fin n)) := by
        intro x hx
        obtain ⟨seq, hseq, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hseq).2.1, Finset.mem_univ _⟩
      calc goodPair.card = (goodPair.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ (A_set ×ˢ (Finset.univ : Finset (Fin k.1 → Fin n))).card := Finset.card_le_card himg
        _ = A_set.card * n ^ k.1 := by simp [Fintype.card_fin]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    calc (dfaColorProb n θ h0 h1).prob (hitAtK k)
        ≤ (dfaColorProb n θ h0 h1).prob (fun p => ∃ seq ∈ goodPair, pairEv seq p) :=
          FinProb.prob_mono _ hcov_seq
      _ ≤ ∑ seq ∈ goodPair, (dfaColorProb n θ h0 h1).prob (pairEv seq) :=
          FinProb.prob_exists_finset_le _ _ _
      _ ≤ ∑ _seq ∈ goodPair, (M * (((n : ℝ)⁻¹) ^ (S.card + (k.1 + 1)) * θ ^ B.card)) :=
          Finset.sum_le_sum hbound_seq
      _ = (goodPair.card : ℝ) * (M * (((n : ℝ)⁻¹) ^ (S.card + (k.1 + 1)) * θ ^ B.card)) := by simp
      _ ≤ ((A_set.card : ℝ) * (n : ℝ) ^ k.1) *
            (M * (((n : ℝ)⁻¹) ^ (S.card + (k.1 + 1)) * θ ^ B.card)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard_good
      _ = ((A_set.card : ℝ) * (n : ℝ)⁻¹) * M * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
          rw [pow_add, pow_add, pow_one]
          have hcancel : (n : ℝ) ^ k.1 * ((n : ℝ)⁻¹) ^ k.1 = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hn_pos), one_pow]
          calc ((A_set.card : ℝ) * (n : ℝ) ^ k.1) *
                (M * (((n : ℝ)⁻¹) ^ S.card * (((n : ℝ)⁻¹) ^ k.1 * (n : ℝ)⁻¹) * θ ^ B.card))
              = ((n : ℝ) ^ k.1 * ((n : ℝ)⁻¹) ^ k.1) *
                (((A_set.card : ℝ) * (n : ℝ)⁻¹) * M * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card)) := by ring
            _ = ((A_set.card : ℝ) * (n : ℝ)⁻¹) * M * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
                rw [hcancel, one_mul]
  calc (dfaColorProb n θ h0 h1).prob _
      ≤ (dfaColorProb n θ h0 h1).prob (fun p => ∃ k ∈ (Finset.univ : Finset (Fin R)), hitAtK k p) :=
        FinProb.prob_mono _ hcoverK
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin R)), (dfaColorProb n θ h0 h1).prob (hitAtK k) :=
        FinProb.prob_exists_finset_le _ _ _
    _ ≤ ∑ _k : Fin R, (((A_set.card : ℝ) * (n : ℝ)⁻¹) * M * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card)) :=
        Finset.sum_le_sum (fun k _ => hboundK k)
    _ = (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
          M * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
        simp [R]; ring

private lemma applyWord_take_of_agree {n d : ℕ} (A : BinaryDFA n) (u v : Fin d → Bool)
    (ℓ₀ : ℕ) (hℓ : ℓ₀ ≤ d) (hagree : ∀ i : ℕ, (hi : i < ℓ₀) → u ⟨i, by omega⟩ = v ⟨i, by omega⟩)
    (x : Fin n) :
    applyWord A ((List.ofFn v).take ℓ₀) x = applyWord A ((List.ofFn u).take ℓ₀) x := by
  have hlist : (List.ofFn v).take ℓ₀ = (List.ofFn u).take ℓ₀ := by
    apply List.ext_getElem
    · simp [List.length_take, List.length_ofFn]
    · intro i hi1 hi2
      simp only [List.length_take, List.length_ofFn] at hi1
      have hilt : i < ℓ₀ := by omega
      simp only [List.getElem_take, List.getElem_ofFn]
      exact (hagree i hilt).symm
  rw [hlist]

private lemma applyWord_drop_take_eq_take {n d : ℕ} (A : BinaryDFA n) (v : Fin d → Bool)
    (ℓ₀ i : ℕ) (hℓi : ℓ₀ ≤ i) (hid : i ≤ d) (x : Fin n) :
    applyWord A (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) (applyWord A ((List.ofFn v).take ℓ₀) x) =
      applyWord A ((List.ofFn v).take i) x := by
  rw [← applyWord_append]
  have hlist : (List.ofFn v).take ℓ₀ ++ ((List.ofFn v).drop ℓ₀).take (i - ℓ₀) =
      (List.ofFn v).take i := by
    apply List.ext_getElem
    · simp [List.length_append, List.length_take, List.length_drop, List.length_ofFn]; omega
    · intro j hj1 hj2
      simp only [List.length_take, List.length_ofFn] at hj2
      by_cases hj : j < ℓ₀
      · have hlen1 : j < ((List.ofFn v).take ℓ₀).length := by simp [List.length_take]; omega
        rw [List.getElem_append_left hlen1]
        simp
      · have hlen1 : ((List.ofFn v).take ℓ₀).length = ℓ₀ := by simp [List.length_take]; omega
        rw [List.getElem_append_right (by omega)]
        simp only [hlen1, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        congr 1; apply Fin.ext; dsimp; omega
  rw [hlist]

/-- Lemma 4.1(2) (Double-witness bound for all `θ ∈ [0, 1]`):
for `x ≠ y` and `u ≠ v`, `P(I_{x,y,u} ∧ I_{x,y,v}) ≤ P(I_{x,y,u}) * (1/n + 8 d⁴ / n²)`. -/
private lemma prob_double_witness (n d : ℕ) [NeZero n] (hd : 1 ≤ d)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    {x y : Fin n} (hxy : x ≠ y) {u v : Fin d → Bool} (huv : u ≠ v) :
    (dfaColorProb n θ h0 h1).prob (fun p =>
      isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
      isSimpleBlueMerge p.1 p.2 x y (List.ofFn v)) ≤
      (dfaColorProb n θ h0 h1).prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
        ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) := by
  classical
  -- Find the first index `ℓ₀ < d` where `u ℓ₀ ≠ v ℓ₀`.
  have hex_diff : ∃ i : ℕ, ∃ hi : i < d, u ⟨i, hi⟩ ≠ v ⟨i, hi⟩ := by
    by_contra hall
    push Not at hall
    apply huv
    funext i
    exact hall i.1 i.2
  let ℓ₀ := Nat.find hex_diff
  have hℓ_spec := Nat.find_spec hex_diff
  have hℓ : ℓ₀ < d := hℓ_spec.1
  have huv_ℓ : u ⟨ℓ₀, hℓ⟩ ≠ v ⟨ℓ₀, hℓ⟩ := hℓ_spec.2
  have hagree : ∀ i : ℕ, (hi : i < ℓ₀) → u ⟨i, by omega⟩ = v ⟨i, by omega⟩ := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex_diff hi ⟨by omega, hne⟩
  -- Bound each witness `τ ∈ validWitnesses d x y` separately.
  have hper_wit : ∀ τ ∈ validWitnesses d x y,
      (dfaColorProb n θ h0 h1).prob (fun p =>
        matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x y (List.ofFn v)) ≤
      (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) *
        ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) := by
    intro τ hτ
    obtain ⟨hinj, hτ0, hτd⟩ := (Finset.mem_filter.mp hτ).2
    set A_set : Finset (Fin n) := Finset.univ.image τ
    have hAcard : A_set.card = 2 * d + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    set S := witKeys u τ
    set target := witTarget u τ
    set B := witBlue u τ
    have hSA : ∀ q ∈ S, q.2 ∈ A_set := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq1 | hq2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq1
        exact Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq2
        exact Finset.mem_image.mpr ⟨⟨d + i.1, by omega⟩, Finset.mem_univ _, rfl⟩
    set startX := τ ⟨ℓ₀, by omega⟩
    set startY := τ ⟨d + ℓ₀, by omega⟩
    have hstartX : (v ⟨ℓ₀, hℓ⟩, startX) ∉ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1' | h2'
      · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h1'
        have hidx : i.1 = ℓ₀ := Fin.mk.inj (hinj (congrArg Prod.snd heq))
        have hfin : i = ⟨ℓ₀, hℓ⟩ := Fin.ext hidx
        rw [hfin] at heq
        exact huv_ℓ (congrArg Prod.fst heq)
      · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h2'
        have hidx : d + i.1 = ℓ₀ := Fin.mk.inj (hinj (congrArg Prod.snd heq))
        omega
    have hstartY : (v ⟨ℓ₀, hℓ⟩, startY) ∉ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1' | h2'
      · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h1'
        have hidx : i.1 = d + ℓ₀ := Fin.mk.inj (hinj (congrArg Prod.snd heq))
        omega
      · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h2'
        have hidx : d + i.1 = d + ℓ₀ := Fin.mk.inj (hinj (congrArg Prod.snd heq))
        have hfin : i = ⟨ℓ₀, hℓ⟩ := Fin.ext (show i.1 = ℓ₀ by omega)
        rw [hfin] at heq
        exact huv_ℓ (congrArg Prod.fst heq)
    -- Helper: on `matchesWitness p.1 p.2 u τ`, `applyWord v.take ℓ₀ x = startX` and `y = startY`.
    have hpref : ∀ p : BinaryDFA n × (Fin n → Bool), matchesWitness p.1 p.2 u τ →
        applyWord p.1 ((List.ofFn v).take ℓ₀) x = startX ∧
        applyWord p.1 ((List.ofFn v).take ℓ₀) y = startY := by
      intro p hm
      have haw := matchesWitness_applyWord hinj hm
      constructor
      · rw [applyWord_take_of_agree p.1 u v ℓ₀ (le_of_lt hℓ) hagree x, ← hτ0, haw.1 ℓ₀ (le_of_lt hℓ)]
        simp [witX, hℓ, startX]
      · rw [applyWord_take_of_agree p.1 u v ℓ₀ (le_of_lt hℓ) hagree y, ← hτd, haw.2 ℓ₀ (le_of_lt hℓ)]
        simp [witY, hℓ, startY]
    -- Split into Case 1 (`¬ hitX`), Case 2 (`hitX ∧ ¬ hitY`), Case 3 (`hitX ∧ hitY`).
    let hitX : BinaryDFA n × (Fin n → Bool) → Prop := fun p =>
      ∃ i, ℓ₀ < i ∧ i < d ∧ applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) startX ∈ A_set
    let hitY : BinaryDFA n × (Fin n → Bool) → Prop := fun p =>
      ∃ i, ℓ₀ < i ∧ i < d ∧ applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) startY ∈ A_set
    let evBase : BinaryDFA n × (Fin n → Bool) → Prop := fun p =>
      matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x y (List.ofFn v)
    have hsplit : (dfaColorProb n θ h0 h1).prob evBase ≤
        (dfaColorProb n θ h0 h1).prob (fun p => evBase p ∧ ¬ hitX p) +
        ((dfaColorProb n θ h0 h1).prob (fun p => evBase p ∧ hitX p ∧ ¬ hitY p) +
         (dfaColorProb n θ h0 h1).prob (fun p => evBase p ∧ hitX p ∧ hitY p)) := by
      have hm1 : (dfaColorProb n θ h0 h1).prob evBase ≤
          (dfaColorProb n θ h0 h1).prob (fun p => (evBase p ∧ ¬ hitX p) ∨ (evBase p ∧ hitX p)) :=
        FinProb.prob_mono _ (fun p hp => by
          by_cases hx : hitX p
          · exact Or.inr ⟨hp, hx⟩
          · exact Or.inl ⟨hp, hx⟩)
      have hm2 : (dfaColorProb n θ h0 h1).prob (fun p => evBase p ∧ hitX p) ≤
          (dfaColorProb n θ h0 h1).prob
            (fun p => (evBase p ∧ hitX p ∧ ¬ hitY p) ∨ (evBase p ∧ hitX p ∧ hitY p)) :=
        FinProb.prob_mono _ (fun p ⟨hp, hx⟩ => by
          by_cases hy : hitY p
          · exact Or.inr ⟨hp, hx, hy⟩
          · exact Or.inl ⟨hp, hx, hy⟩)
      have hu1 := FinProb.prob_or_le (dfaColorProb n θ h0 h1)
        (fun p => evBase p ∧ ¬ hitX p) (fun p => evBase p ∧ hitX p)
      have hu2 := FinProb.prob_or_le (dfaColorProb n θ h0 h1)
        (fun p => evBase p ∧ hitX p ∧ ¬ hitY p) (fun p => evBase p ∧ hitX p ∧ hitY p)
      linarith
    have hpu : (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) =
        ((n : ℝ)⁻¹) ^ S.card * θ ^ B.card := by
      rw [prob_matchesWitness n d θ h0 h1 u hinj, card_witKeys u hinj, card_witBlue u hinj]
    -- Case 1: `¬ hitX`
    have hC1 : (dfaColorProb n θ h0 h1).prob (fun p => evBase p ∧ ¬ hitX p) ≤
        (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      refine le_trans (FinProb.prob_mono _ ?_)
        (prob_avoid_branch n d θ h0 h1 S target B A_set hSA v ℓ₀ hℓ startX hstartX
          (fun kstar p => safeApplyWord p.1 kstar (List.ofFn v) y)
          (fun kstar A A' χ hA => safeApplyWord_indep A A' kstar hA (List.ofFn v) y))
      intro p ⟨⟨hm, hv⟩, hnh⟩
      have hpr := hpref p hm
      refine ⟨hm.1, hm.2, ?_, ?_, ?_⟩
      · intro i hi1 hi2 hmem; exact hnh ⟨i, hi1, hi2, hmem⟩
      · intro i j hi1 hi2 hj1 hj2 hij
        rw [← hpr.1, applyWord_drop_take_eq_take p.1 v ℓ₀ i hi1 (le_of_lt hi2) x,
          applyWord_drop_take_eq_take p.1 v ℓ₀ j hj1 (le_of_lt hj2) x]
        exact hv.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hij
      · have hmerge_x : applyWord p.1 ((List.ofFn v).drop ℓ₀) startX = applyWord p.1 (List.ofFn v) x := by
          rw [← hpr.1, ← applyWord_append, List.take_append_drop]
        have hlast_x : applyWord p.1 (((List.ofFn v).drop ℓ₀).take (d - 1 - ℓ₀)) startX =
            applyWord p.1 ((List.ofFn v).take (d - 1)) x := by
          rw [← hpr.1]
          exact applyWord_drop_take_eq_take p.1 v ℓ₀ (d - 1) (by omega) (by omega) x
        rw [hmerge_x, hlast_x, hv.2.2.2.1]
        symm
        apply safeApplyWord_eq_applyWord
        intro r hr heq
        have hveq : applyWord p.1 ((List.ofFn v).take r) y =
            applyWord p.1 ((List.ofFn v).take (d - 1)) x := congrArg Prod.snd heq
        exact hv.2.2.2.2.2.2.1 (d - 1) r (by simp; omega) hr hveq.symm
    -- Case 2: `hitX ∧ ¬ hitY`
    have hC2 : (dfaColorProb n θ h0 h1).prob (fun p => evBase p ∧ hitX p ∧ ¬ hitY p) ≤
        (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ *
          (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      refine le_trans (FinProb.prob_mono _ ?_)
        (prob_hit_branch_continuation n d θ h0 h1 S target B A_set hSA v ℓ₀ hℓ startX hstartX
          (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) ∧
            applyWord p.1 ((List.ofFn v).take ℓ₀) x = startX ∧
            applyWord p.1 ((List.ofFn v).take ℓ₀) y = startY ∧ ¬ hitY p)
          ((n : ℝ)⁻¹) (by positivity) ?_)
      · intro p ⟨⟨hm, hv⟩, hhx, hnhy⟩
        have hpr := hpref p hm
        refine ⟨hm.1, hm.2, hhx, ?_, hv, hpr.1, hpr.2, hnhy⟩
        intro i j hi1 hi2 hj1 hj2 hij
        rw [← hpr.1, applyWord_drop_take_eq_take p.1 v ℓ₀ i hi1 (le_of_lt hi2) x,
          applyWord_drop_take_eq_take p.1 v ℓ₀ j hj1 (le_of_lt hj2) x]
        exact hv.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hij
      · intro S' target' A_set' hSS' hAA' hSA' htarg' hnewS _hcardA' hdiffA
        have hstartY' : (v ⟨ℓ₀, hℓ⟩, startY) ∉ S' := by
          intro hmem
          by_cases hmS : (v ⟨ℓ₀, hℓ⟩, startY) ∈ S
          · exact hstartY hmS
          · rcases hnewS _ (Finset.mem_sdiff.mpr ⟨hmem, hmS⟩) with h1' | h2'
            · have : d + ℓ₀ = ℓ₀ := Fin.mk.inj (hinj h1')
              omega
            · exact (Finset.mem_sdiff.mp h2').2
                (Finset.mem_image.mpr ⟨⟨d + ℓ₀, by omega⟩, Finset.mem_univ _, rfl⟩)
        refine le_trans (FinProb.prob_mono _ ?_)
          (prob_avoid_branch n d θ h0 h1 S' target' B A_set' hSA' v ℓ₀ hℓ startY hstartY'
            (fun kstar p => safeApplyWord p.1 kstar (List.ofFn v) x)
            (fun kstar A A' χ hA => safeApplyWord_indep A A' kstar hA (List.ofFn v) x))
        intro p ⟨hS', hB', hv, hpx, hpy, hnhy⟩
        refine ⟨hS', hB', ?_, ?_, ?_⟩
        · intro i hi1 hi2 hmemA'
          by_cases hmemA : applyWord p.1 (((List.ofFn v).drop ℓ₀).take (i - ℓ₀)) startY ∈ A_set
          · exact hnhy ⟨i, hi1, hi2, hmemA⟩
          · obtain ⟨j, hj1, hj2, hjeq⟩ := hdiffA _ (Finset.mem_sdiff.mpr ⟨hmemA', hmemA⟩)
            have hxj := hjeq p hS'
            rw [← hpx, applyWord_drop_take_eq_take p.1 v ℓ₀ j hj1 (le_of_lt hj2) x] at hxj
            rw [← hpy, applyWord_drop_take_eq_take p.1 v ℓ₀ i (le_of_lt hi1) (le_of_lt hi2) y] at hxj
            exact hv.2.2.2.2.2.2.1 j i (by simp [hj2]) (by simp [hi2]) hxj
        · intro i j hi1 hi2 hj1 hj2 hij
          rw [← hpy, applyWord_drop_take_eq_take p.1 v ℓ₀ i hi1 (le_of_lt hi2) y,
            applyWord_drop_take_eq_take p.1 v ℓ₀ j hj1 (le_of_lt hj2) y]
          exact hv.2.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hij
        · have hmerge_y : applyWord p.1 ((List.ofFn v).drop ℓ₀) startY = applyWord p.1 (List.ofFn v) y := by
            rw [← hpy, ← applyWord_append, List.take_append_drop]
          have hlast_y : applyWord p.1 (((List.ofFn v).drop ℓ₀).take (d - 1 - ℓ₀)) startY =
              applyWord p.1 ((List.ofFn v).take (d - 1)) y := by
            rw [← hpy]
            exact applyWord_drop_take_eq_take p.1 v ℓ₀ (d - 1) (by omega) (by omega) y
          rw [hmerge_y, hlast_y, ← hv.2.2.2.1]
          symm
          apply safeApplyWord_eq_applyWord
          intro r hr heq
          have hveq : applyWord p.1 ((List.ofFn v).take r) x =
              applyWord p.1 ((List.ofFn v).take (d - 1)) y := congrArg Prod.snd heq
          exact hv.2.2.2.2.2.2.1 r (d - 1) hr (by simp; omega) hveq
    -- Case 3: `hitX ∧ hitY`
    have hC3 : (dfaColorProb n θ h0 h1).prob (fun p => evBase p ∧ hitX p ∧ hitY p) ≤
        (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
        (((d - 1 - ℓ₀ : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ) * (n : ℝ)⁻¹) *
          (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      refine le_trans (FinProb.prob_mono _ ?_)
        (prob_hit_branch_continuation n d θ h0 h1 S target B A_set hSA v ℓ₀ hℓ startX hstartX
          (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) ∧
            applyWord p.1 ((List.ofFn v).take ℓ₀) y = startY ∧ hitY p)
          (((d - 1 - ℓ₀ : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ) * (n : ℝ)⁻¹) (by positivity) ?_)
      · intro p ⟨⟨hm, hv⟩, hhx, hhy⟩
        have hpr := hpref p hm
        refine ⟨hm.1, hm.2, hhx, ?_, hv, hpr.2, hhy⟩
        intro i j hi1 hi2 hj1 hj2 hij
        rw [← hpr.1, applyWord_drop_take_eq_take p.1 v ℓ₀ i hi1 (le_of_lt hi2) x,
          applyWord_drop_take_eq_take p.1 v ℓ₀ j hj1 (le_of_lt hj2) x]
        exact hv.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hij
      · intro S' target' A_set' hSS' hAA' hSA' htarg' hnewS hcardA' _hdiffA
        have hstartY' : (v ⟨ℓ₀, hℓ⟩, startY) ∉ S' := by
          intro hmem
          by_cases hmS : (v ⟨ℓ₀, hℓ⟩, startY) ∈ S
          · exact hstartY hmS
          · rcases hnewS _ (Finset.mem_sdiff.mpr ⟨hmem, hmS⟩) with h1' | h2'
            · have : d + ℓ₀ = ℓ₀ := Fin.mk.inj (hinj h1'); omega
            · exact (Finset.mem_sdiff.mp h2').2
                (Finset.mem_image.mpr ⟨⟨d + ℓ₀, by omega⟩, Finset.mem_univ _, rfl⟩)
        have hstep := prob_hit_branch_continuation n d θ h0 h1 S' target' B A_set' hSA'
          v ℓ₀ hℓ startY hstartY' (fun _ => True) 1 zero_le_one
          (fun S'' target'' _ _ _ _ _ _ _ _ => by
            rw [one_mul, ← dfaColorProb_prob_constraints n θ h0 h1 S'' target'' B]
            exact FinProb.prob_mono _ (fun p hp => ⟨hp.1, hp.2.1⟩))
        have hmono : (dfaColorProb n θ h0 h1).prob (fun p =>
            (∀ q ∈ S', p.1 q.1 q.2 = target' q) ∧ (∀ b ∈ B, p.2 b = true) ∧
            isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) ∧
            applyWord p.1 ((List.ofFn v).take ℓ₀) y = startY ∧ hitY p) ≤
          (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set'.card : ℝ) * (n : ℝ)⁻¹) * 1 *
            (((n : ℝ)⁻¹) ^ S'.card * θ ^ B.card) := by
          refine le_trans (FinProb.prob_mono _ ?_) hstep
          intro p ⟨hS', hB', hv, hpy, ⟨i, hi1, hi2, hiA⟩⟩
          refine ⟨hS', hB', ⟨i, hi1, hi2, hAA' hiA⟩, ?_, trivial⟩
          intro a b ha1 ha2 hb1 hb2 hab
          rw [← hpy, applyWord_drop_take_eq_take p.1 v ℓ₀ a ha1 (le_of_lt ha2) y,
            applyWord_drop_take_eq_take p.1 v ℓ₀ b hb1 (le_of_lt hb2) y]
          exact hv.2.2.2.2.2.1 a b (by simp [ha2]) (by simp [hb2]) hab
        refine le_trans hmono ?_
        rw [mul_one]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hA'le : (A_set'.card : ℝ) ≤ ((A_set.card + d : ℕ) : ℝ) := by exact_mod_cast hcardA'
        gcongr
    -- Combine Cases 1, 2, 3!
    have hcoeff :
        (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ +
        (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
          (((d - 1 - ℓ₀ : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ) * (n : ℝ)⁻¹) ≤
        8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hR : ((d - 1 - ℓ₀ : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
        have : d - 1 - ℓ₀ ≤ d - 1 := Nat.sub_le _ _
        have h1' : ((d - 1 - ℓ₀ : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub hd, Nat.cast_one] at h1'
        exact h1'
      have hR0 : (0 : ℝ) ≤ ((d - 1 - ℓ₀ : ℕ) : ℝ) := by positivity
      have hA_eq : (A_set.card : ℝ) = 2 * (d : ℝ) + 1 := by exact_mod_cast hAcard
      have hAd_eq : ((A_set.card + d : ℕ) : ℝ) = 3 * (d : ℝ) + 1 := by
        rw [Nat.cast_add, hA_eq]; ring
      rw [hA_eq, hAd_eq]
      have hprod1 : ((d - 1 - ℓ₀ : ℕ) : ℝ) * (2 * (d : ℝ) + 1) ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
      have hprod2 : ((d - 1 - ℓ₀ : ℕ) : ℝ) * (3 * (d : ℝ) + 1) ≤ 3 * (d : ℝ) ^ 2 := by nlinarith
      have hprod12 : (((d - 1 - ℓ₀ : ℕ) : ℝ) * (2 * (d : ℝ) + 1)) *
          (((d - 1 - ℓ₀ : ℕ) : ℝ) * (3 * (d : ℝ) + 1)) ≤ 6 * (d : ℝ) ^ 4 := by
        calc (((d - 1 - ℓ₀ : ℕ) : ℝ) * (2 * (d : ℝ) + 1)) *
              (((d - 1 - ℓ₀ : ℕ) : ℝ) * (3 * (d : ℝ) + 1))
            ≤ (2 * (d : ℝ) ^ 2) * (3 * (d : ℝ) ^ 2) :=
              mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
          _ = 6 * (d : ℝ) ^ 4 := by ring
      have hsq : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ 2 := sq_nonneg _
      have hd4 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by
        have h1d2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        calc (d : ℝ) ^ 2 = (d : ℝ) ^ 2 * 1 := by ring
          _ ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1d2 (by positivity)
          _ = (d : ℝ) ^ 4 := by ring
      calc (((d - 1 - ℓ₀ : ℕ) : ℝ) * (2 * (d : ℝ) + 1) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ +
            (((d - 1 - ℓ₀ : ℕ) : ℝ) * (2 * (d : ℝ) + 1) * (n : ℝ)⁻¹) *
              (((d - 1 - ℓ₀ : ℕ) : ℝ) * (3 * (d : ℝ) + 1) * (n : ℝ)⁻¹)
          = ((((d - 1 - ℓ₀ : ℕ) : ℝ) * (2 * (d : ℝ) + 1)) +
              (((d - 1 - ℓ₀ : ℕ) : ℝ) * (2 * (d : ℝ) + 1)) *
                (((d - 1 - ℓ₀ : ℕ) : ℝ) * (3 * (d : ℝ) + 1))) * ((n : ℝ)⁻¹) ^ 2 := by ring
        _ ≤ (8 * (d : ℝ) ^ 4) * ((n : ℝ)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) hsq
        _ = 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2 := rfl
    rw [hpu]
    have hpu_nonneg : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ S.card * θ ^ B.card := by positivity
    calc (dfaColorProb n θ h0 h1).prob evBase
        ≤ (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) +
          ((((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ *
              (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) +
           (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
              (((d - 1 - ℓ₀ : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ) * (n : ℝ)⁻¹) *
              (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card)) := by linarith [hsplit, hC1, hC2, hC3]
      _ = ((n : ℝ)⁻¹ + ((((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ +
            (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
              (((d - 1 - ℓ₀ : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ) * (n : ℝ)⁻¹))) *
            (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by ring
      _ ≤ ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) *
            (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) :=
          mul_le_mul_of_nonneg_right (by linarith) hpu_nonneg
      _ = (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) *
            ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) := mul_comm _ _
  -- Sum over all `τ ∈ validWitnesses d x y`!
  have hsum_u :
      (dfaColorProb n θ h0 h1).prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) =
        ∑ τ ∈ validWitnesses d x y,
          (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) := by
    rw [prob_isSimpleBlueMerge_eq n d hd θ h0 h1 hxy u]
    have hterm : ∀ τ ∈ validWitnesses d x y,
        (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) =
          ((n : ℝ)⁻¹) ^ (2 * d) * θ ^ (2 * (List.ofFn u).count true) :=
      fun τ hτ => prob_matchesWitness n d θ h0 h1 u (Finset.mem_filter.mp hτ).2.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_validWitnesses hd hxy]
    ring
  calc (dfaColorProb n θ h0 h1).prob (fun p =>
          isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
          isSimpleBlueMerge p.1 p.2 x y (List.ofFn v))
      ≤ (dfaColorProb n θ h0 h1).prob (fun p =>
          ∃ τ ∈ validWitnesses d x y,
            matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x y (List.ofFn v)) := by
        apply FinProb.prob_mono
        intro p ⟨hu, hv⟩
        obtain ⟨τ, hτ, hm⟩ := (isSimpleBlueMerge_iff_exists_witness hd p.1 p.2 x y u).mp hu
        exact ⟨τ, hτ, hm, hv⟩
    _ ≤ ∑ τ ∈ validWitnesses d x y,
          (dfaColorProb n θ h0 h1).prob (fun p =>
            matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x y (List.ofFn v)) :=
        FinProb.prob_exists_finset_le _ _ _
    _ ≤ ∑ τ ∈ validWitnesses d x y,
          (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) *
            ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) :=
        Finset.sum_le_sum hper_wit
    _ = (∑ τ ∈ validWitnesses d x y,
          (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ)) *
          ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = (dfaColorProb n θ h0 h1).prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
          ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) := by rw [hsum_u]

/-! ## Shared Asymptotic & Marginal Probability Helpers for Theorem 4.3 -/

private lemma log_two_ge_three_fifths : (3 / 5 : ℝ) ≤ Real.log 2 := by
  have hpow : (10 / 9 : ℝ) ^ (6 : ℕ) ≤ 2 := by norm_num
  have hlog : Real.log ((10 / 9 : ℝ) ^ (6 : ℕ)) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hinv : Real.log (9 / 10 : ℝ) ≤ -(1 / 10 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 10 by norm_num)
    linarith
  have hneg : Real.log (10 / 9 : ℝ) = -Real.log (9 / 10 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  push_cast at hlog
  linarith

private lemma log_two_le_three_fourths : Real.log 2 ≤ (3 / 4 : ℝ) := by
  have hpow : (2 : ℝ) ≤ (9 / 8 : ℝ) ^ (6 : ℕ) := by norm_num
  have hlog : Real.log 2 ≤ Real.log ((9 / 8 : ℝ) ^ (6 : ℕ)) :=
    Real.log_le_log (by norm_num) hpow
  rw [Real.log_pow] at hlog
  have hstep : Real.log (9 / 8 : ℝ) ≤ (1 / 8 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    linarith
  push_cast at hlog
  linarith

private lemma nat_ge_N0_ge_two {n : ℕ} (hn : N0 ≤ n) : 2 ≤ n := by
  have h1 : 2 ≤ 2 ^ 500 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 500)
  exact le_trans h1 hn

private lemma nat_ge_N0_pos_real {n : ℕ} (hn : N0 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  have h2 := nat_ge_N0_ge_two hn
  exact_mod_cast (show 0 < n by omega)

private lemma rpow_eq_two_rpow_log2Real {n : ℕ} (hn : N0 ≤ n) (α : ℝ) :
    (n : ℝ) ^ α = (2 : ℝ) ^ (α * log2Real n) := by
  have hn_pos := nat_ge_N0_pos_real hn
  rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  unfold log2Real
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp [ne_of_gt hlog2_pos]

private lemma pow_linear_le_rpow_of_ge_N0 {n : ℕ} (hn : N0 ≤ n) {α : ℝ} (hα : 0 < α)
    (k m : ℕ) (hk : 1 ≤ k) (hm : (m : ℝ) * (k : ℝ) ≤ 500 * α) :
    ((2 : ℝ) ^ m * (1 + (3 / 5 : ℝ) * α * (log2Real n - 500) / (k : ℝ))) ^ k ≤
      (n : ℝ) ^ α := by
  have hn_pos := nat_ge_N0_pos_real hn
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hlog2_ge := log_two_ge_three_fifths
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog_n : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
    unfold log2Real
    exact (div_mul_cancel₀ _ (ne_of_gt hlog2_pos)).symm
  rw [Real.rpow_def_of_pos hn_pos, hlog_n]
  have hsplit : Real.log (n : ℝ) * α =
      (500 * α) * Real.log 2 + α * (log2Real n - 500) * Real.log 2 := by
    rw [hlog_n]; ring
  rw [show log2Real n * Real.log 2 * α =
      (500 * α) * Real.log 2 + α * (log2Real n - 500) * Real.log 2 by ring, Real.exp_add]
  have hpart1 : ((2 : ℝ) ^ m) ^ k ≤ Real.exp ((500 * α) * Real.log 2) := by
    have hpow_eq : ((2 : ℝ) ^ m) ^ k = Real.exp (((m * k : ℕ) : ℝ) * Real.log 2) := by
      rw [← pow_mul, ← Real.log_pow, Real.exp_log (by positivity)]
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hmk : ((m * k : ℕ) : ℝ) ≤ 500 * α := by push_cast; exact hm
    exact mul_le_mul_of_nonneg_right hmk (le_of_lt hlog2_pos)
  have hpart2 : (1 + (3 / 5 : ℝ) * α * (log2Real n - 500) / (k : ℝ)) ^ k ≤
      Real.exp (α * (log2Real n - 500) * Real.log 2) := by
    have hstep : 1 + (3 / 5 : ℝ) * α * (log2Real n - 500) / (k : ℝ) ≤
        Real.exp (α * (log2Real n - 500) * Real.log 2 / (k : ℝ)) := by
      have hnonneg : 0 ≤ α * (log2Real n - 500) := mul_nonneg (le_of_lt hα) (by linarith)
      have h1 : (3 / 5 : ℝ) * α * (log2Real n - 500) / (k : ℝ) ≤
          α * (log2Real n - 500) * Real.log 2 / (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hk_pos)
        calc (3 / 5 : ℝ) * α * (log2Real n - 500)
            = α * (log2Real n - 500) * (3 / 5 : ℝ) := by ring
          _ ≤ α * (log2Real n - 500) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2_ge hnonneg
      linarith [Real.add_one_le_exp (α * (log2Real n - 500) * Real.log 2 / (k : ℝ))]
    have hbase_nonneg : 0 ≤ 1 + (3 / 5 : ℝ) * α * (log2Real n - 500) / (k : ℝ) := by
      have : 0 ≤ (3 / 5 : ℝ) * α * (log2Real n - 500) / (k : ℝ) := by
        apply div_nonneg _ (le_of_lt hk_pos)
        exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hα)) (by linarith)
      linarith
    calc (1 + (3 / 5 : ℝ) * α * (log2Real n - 500) / (k : ℝ)) ^ k
        ≤ (Real.exp (α * (log2Real n - 500) * Real.log 2 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ hbase_nonneg hstep k
      _ = Real.exp ((k : ℝ) * (α * (log2Real n - 500) * Real.log 2 / (k : ℝ))) :=
          (Real.exp_nat_mul _ k).symm
      _ = Real.exp (α * (log2Real n - 500) * Real.log 2) := by
          congr 1; field_simp [ne_of_gt hk_pos]
  rw [mul_pow]
  exact mul_le_mul hpart1 hpart2 (by positivity) (by positivity)

private lemma K_pair_le_of_ge_N0 {n : ℕ} (hn : N0 ≤ n) :
    (K_pair n : ℝ) ≤ 2700 * (log2Real n) ^ 3 := by
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hL_pos : 0 < log2Real n := by linarith
  have hlog2_le := log_two_le_three_fourths
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
    unfold log2Real
    exact (div_mul_cancel₀ _ (ne_of_gt hlog2_pos)).symm
  have hDpair : (D_pair n : ℝ) ≤ 9 * log2Real n + 1 := by
    unfold D_pair
    exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hD1 : (D_pair n : ℝ) + 1 ≤ (9004 / 1000 : ℝ) * log2Real n := by linarith
  have hD2 : (D_pair n : ℝ) + 2 ≤ (9006 / 1000 : ℝ) * log2Real n := by linarith
  have hinner : ((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ) ≤
      (1651 / 100 : ℝ) * log2Real n := by
    rw [hlog_n]
    have hsum : ((D_pair n : ℝ) + 2) + 13 * log2Real n ≤ (22006 / 1000 : ℝ) * log2Real n := by
      linarith
    calc ((D_pair n : ℝ) + 2) * Real.log 2 + 13 * (log2Real n * Real.log 2)
        = (((D_pair n : ℝ) + 2) + 13 * log2Real n) * Real.log 2 := by ring
      _ ≤ ((22006 / 1000 : ℝ) * log2Real n) * (3 / 4 : ℝ) :=
          mul_le_mul hsum hlog2_le (le_of_lt hlog2_pos) (by positivity)
      _ ≤ (1651 / 100 : ℝ) * log2Real n := by linarith
  have harg : 2 * ((D_pair n : ℝ) + 1) ^ 2 *
      (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) ≤
      2680 * (log2Real n) ^ 3 := by
    have hsq : ((D_pair n : ℝ) + 1) ^ 2 ≤ ((9004 / 1000 : ℝ) * log2Real n) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hD1 2
    calc 2 * ((D_pair n : ℝ) + 1) ^ 2 *
          (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ))
        ≤ 2 * (((9004 / 1000 : ℝ) * log2Real n) ^ 2) * ((1651 / 100 : ℝ) * log2Real n) := by
          gcongr
      _ = (2 * (9004 / 1000 : ℝ) ^ 2 * (1651 / 100 : ℝ)) * (log2Real n) ^ 3 := by ring
      _ ≤ 2680 * (log2Real n) ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          norm_num
  have hK_lt : (K_pair n : ℝ) <
      2 * ((D_pair n : ℝ) + 1) ^ 2 *
        (((D_pair n : ℝ) + 2) * Real.log 2 + 13 * Real.log (n : ℝ)) + 1 := by
    unfold K_pair
    exact Nat.ceil_lt_add_one (by positivity)
  have h1_le : (1 : ℝ) ≤ 20 * (log2Real n) ^ 3 := by
    have : (1 : ℝ) ≤ log2Real n := by linarith
    have : (1 : ℝ) ≤ (log2Real n) ^ 3 := one_le_pow₀ this
    linarith
  linarith

private lemma dfaColorProb_prob_fst (n : ℕ) [NeZero n] (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (E : BinaryDFA n → Prop) :
    (dfaColorProb n θ h0 h1).prob (fun p => E p.1) = (dfaProb n).prob E := by
  classical
  rw [FinProb.prob_eq_expect_indicator, FinProb.prob_eq_expect_indicator]
  unfold dfaColorProb
  have hmul : (fun p : BinaryDFA n × (Fin n → Bool) => if E p.1 then (1 : ℝ) else 0) =
      (fun p => (if E p.1 then (1 : ℝ) else 0) * (1 : ℝ)) := by
    ext p; ring
  rw [hmul, FinProb.expect_prod_eq_mul (dfaProb n) _ (fun A => if E A then (1 : ℝ) else 0)
    (fun _ => (1 : ℝ)), FinProb.expect_const, mul_one]

private lemma prob_not_G_pre_of_le_Dpair (n D : ℕ) [NeZero n] (hn : N0 ≤ n)
    (hD : D ≤ D_pair n) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (dfaColorProb n θ h0 h1).prob (fun p => ¬ goodPreimageEvent n D (K_pair n) p.1) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  rw [dfaColorProb_prob_fst n θ h0 h1 (fun A => ¬ goodPreimageEvent n D (K_pair n) A)]
  refine le_trans (FinProb.prob_mono _ ?_) (prob_not_G_pre_Dpair n (nat_ge_N0_ge_two hn))
  intro A hnot hgood
  apply hnot
  intro z w hw1 hwD
  exact hgood z w hw1 (le_trans hwD hD)

/-! ## Lemma 4.1(3): Degree Second Moment Bound `E[uncappedQ]` -/

private lemma ofFn_take_eq {d k : ℕ} (hk : k ≤ d) (u : Fin d → Bool) :
    List.ofFn (fun j : Fin k => u ⟨j.1, by omega⟩) = (List.ofFn u).take k := by
  apply List.ext_getElem
  · simp [hk]
  · intro i h1 h2
    simp [List.getElem_take]

private lemma prob_same_word_distinct_z (n d : ℕ) [NeZero n] (hd : 1 ≤ d)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    {x y : Fin n} (hxy : x ≠ y) (u : Fin d → Bool)
    {τ : Fin (2 * d + 1) → Fin n} (hτ : τ ∈ validWitnesses d x y) :
    ∑ z ∈ Finset.univ.filter (fun z => z ≠ x ∧ z ≠ y),
      (dfaColorProb n θ h0 h1).prob (fun p =>
        matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) ≤
      (d : ℝ) ^ 2 * (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) := by
  classical
  set P := dfaColorProb n θ h0 h1
  have hτ' := (Finset.mem_filter.mp hτ).2
  have hinj : Function.Injective τ := hτ'.1
  have hτ0 : τ ⟨0, by omega⟩ = x := hτ'.2.1
  have hτd : τ ⟨d, by omega⟩ = y := hτ'.2.2
  set S := witKeys u τ
  set target := witTarget u τ
  set B := witBlue u τ
  set A_set : Finset (Fin n) := Finset.univ.image τ
  have hSA : ∀ q ∈ S, q.2 ∈ A_set := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1' | h2'
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1'
      rw [← hj]; exact Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2'
      rw [← hj]; exact Finset.mem_image.mpr ⟨⟨d + j.1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hpm : P.prob (fun p => matchesWitness p.1 p.2 u τ) =
      ((n : ℝ)⁻¹) ^ S.card * θ ^ B.card := by
    rw [prob_matchesWitness n d θ h0 h1 u hinj, card_witKeys u hinj, card_witBlue u hinj]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  -- Split `z ∈ univ.filter (z ≠ x ∧ z ≠ y)` into `z ∈ A_set` vs `z ∉ A_set`:
  let Zall := Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y)
  let Z_in := Zall.filter (fun z => z ∈ A_set)
  let Z_out := Zall.filter (fun z => z ∉ A_set)
  have hZ_split : ∑ z ∈ Zall,
      P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) =
      (∑ z ∈ Z_in, P.prob (fun p =>
        matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u))) +
      (∑ z ∈ Z_out, P.prob (fun p =>
        matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Zall (fun z => z ∈ A_set)]
  -- Part A: `z ∈ Z_in`. Only `z ∈ {y_1, ..., y_{d-1}}` can have nonzero probability!
  let Y_tail : Finset (Fin n) :=
    Finset.univ.image (fun r : Fin (d - 1) => τ ⟨d + 1 + r.1, by omega⟩)
  have hZ_in_bound :
      ∑ z ∈ Z_in, P.prob (fun p =>
        matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) ≤
      ((d - 1 : ℕ) : ℝ) * P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
    have hzero : ∀ z ∈ Z_in, z ∉ Y_tail →
        P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) = 0 := by
      intro z hz hnotY
      have hzA : z ∈ A_set := (Finset.mem_filter.mp hz).2
      have hz_ne := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hzA
      suffices hemp : ∀ p : BinaryDFA n × (Fin n → Bool),
          ¬ (matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) by
        rw [FinProb.prob_eq_expect_indicator]
        simp only [FinProb.expect]
        exact Finset.sum_eq_zero (fun p _ => by simp [hemp p])
      intro p ⟨hmat, hmerge⟩
      have happ := matchesWitness_applyWord hinj hmat
      by_cases hm_lt : m.1 < d
      · have hx : applyWord p.1 ((List.ofFn u).take m.1) x = τ m := by
          have h1' := happ.1 m.1 (le_of_lt hm_lt)
          rw [hτ0] at h1'
          simpa [witX, hm_lt] using h1'
        have hdisj := hmerge.2.2.2.2.2.2.1 m.1 0 (by simp [hm_lt]) (by simp; omega)
        simp only [List.take_zero, applyWord_nil] at hdisj
        exact hdisj (hx.trans hm)
      · by_cases hm_eqd : m.1 = d
        · have : z = y := by rw [← hm, ← hτd]; congr 1; exact Fin.ext hm_eqd
          exact hz_ne.2 this
        · by_cases hm_end : m.1 = 2 * d
          · have hxend : applyWord p.1 (List.ofFn u) x = τ ⟨2 * d, by omega⟩ := by
              have h1' := happ.1 d le_rfl
              rw [hτ0, List.take_of_length_le (by simp)] at h1'
              simpa [witX] using h1'
            have hdisj := hmerge.2.2.2.2.2.2.2.2 0 (by simp; omega)
            simp only [List.take_zero, applyWord_nil] at hdisj
            exact hdisj (by rw [← hm, hxend]; congr 1; exact Fin.ext hm_end)
          · apply hnotY
            refine Finset.mem_image.mpr ⟨⟨m.1 - (d + 1), by omega⟩, Finset.mem_univ _, ?_⟩
            rw [← hm]; congr 1; apply Fin.ext; dsimp; omega
    calc ∑ z ∈ Z_in, P.prob (fun p =>
            matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u))
        = ∑ z ∈ Z_in.filter (fun z => z ∈ Y_tail), P.prob (fun p =>
            matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Z_in (fun z => z ∈ Y_tail)]
          have h0' : ∑ z ∈ Z_in.filter (fun z => z ∉ Y_tail), P.prob (fun p =>
              matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) = 0 :=
            Finset.sum_eq_zero (fun z hz => hzero z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
          linarith
      _ ≤ ∑ _z ∈ Z_in.filter (fun z => z ∈ Y_tail), P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
          apply Finset.sum_le_sum
          intro z _
          exact FinProb.prob_mono _ (fun p hp => hp.1)
      _ = ((Z_in.filter (fun z => z ∈ Y_tail)).card : ℝ) *
            P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d - 1 : ℕ) : ℝ) * P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
          apply mul_le_mul_of_nonneg_right _ (FinProb.prob_nonneg _ _)
          have hcard : (Z_in.filter (fun z => z ∈ Y_tail)).card ≤ d - 1 := by
            calc (Z_in.filter (fun z => z ∈ Y_tail)).card
                ≤ Y_tail.card := Finset.card_le_card (fun z hz => (Finset.mem_filter.mp hz).2)
              _ ≤ (Finset.univ : Finset (Fin (d - 1))).card := Finset.card_image_le
              _ = d - 1 := by simp [Fintype.card_fin]
          exact_mod_cast hcard
  -- Part B: `z ∈ Z_out`. For each `z ∉ A_set`, prob `≤ (1 + (d-1)*d) * n⁻¹ * P(matchesWitness u τ)`.
  have hZ_out_pt : ∀ z ∈ Z_out,
      P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) ≤
        (1 + ((d - 1 : ℕ) : ℝ) * (d : ℝ)) * (n : ℝ)⁻¹ *
          P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
    intro z hz
    have hz_notA : z ∉ A_set := (Finset.mem_filter.mp hz).2
    have hstartZ : (u ⟨0, by omega⟩, z) ∉ S := fun hmem => hz_notA (hSA _ hmem)
    let hitZ : BinaryDFA n × (Fin n → Bool) → Prop := fun p =>
      ∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn u).take i) z ∈ A_set
    have hsplit : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) ≤
        P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u) ∧ ¬ hitZ p) +
        P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u) ∧ hitZ p) := by
      refine le_trans (FinProb.prob_mono _ ?_) (FinProb.prob_or_le _ _ _)
      intro p hp
      by_cases hh : hitZ p
      · exact Or.inr ⟨hp.1, hp.2, hh⟩
      · exact Or.inl ⟨hp.1, hp.2, hh⟩
    -- Subcase B1: `¬ hitZ`
    have hB1 : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u) ∧ ¬ hitZ p) ≤
        (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      refine le_trans (FinProb.prob_mono _ ?_)
        (prob_avoid_branch n d θ h0 h1 S target B A_set hSA u 0 (by omega) z hstartZ
          (fun _ _ => τ ⟨2 * d, by omega⟩) (fun _ _ _ _ _ => rfl))
      intro p ⟨hmat, hmerge, hnhit⟩
      have happ := matchesWitness_applyWord hinj hmat
      have hxend : applyWord p.1 (List.ofFn u) x = τ ⟨2 * d, by omega⟩ := by
        have h1' := happ.1 d le_rfl
        rw [hτ0, List.take_of_length_le (by simp)] at h1'
        simpa [witX] using h1'
      refine ⟨hmat.1, hmat.2, ?_, ?_, ?_⟩
      · intro i hi1 hi2
        simp only [List.drop_zero, Nat.sub_zero]
        intro hmem; exact hnhit ⟨i, hi1, hi2, hmem⟩
      · intro i j _ hi2 _ hj2 hij
        simp only [List.drop_zero, Nat.sub_zero]
        exact hmerge.2.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hij
      · simp only [List.drop_zero]
        rw [← hmerge.2.2.2.1, hxend]
    -- Subcase B2: `hitZ` — union bound over first hit step `k' = k.1 + 1 ∈ {1..d-1}` and target `τ(d + r)`
    have hB2 : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u) ∧ hitZ p) ≤
        (((d - 1 : ℕ) : ℝ) * (d : ℝ)) * (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      let evKR : Fin (d - 1) × Fin d → BinaryDFA n × (Fin n → Bool) → Prop := fun kr p =>
        matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u) ∧
        (∀ j, 0 < j → j < kr.1.1 + 1 → applyWord p.1 ((List.ofFn u).take j) z ∉ A_set) ∧
        applyWord p.1 ((List.ofFn u).take (kr.1.1 + 1)) z = τ ⟨d + kr.2.1, by omega⟩
      have hsub_ev : ∀ p,
          (matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u) ∧ hitZ p) →
          ∃ kr ∈ (Finset.univ : Finset (Fin (d - 1) × Fin d)), evKR kr p := by
        intro p ⟨hmat, hmerge, hhit⟩
        have hex : ∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn u).take i) z ∈ A_set := hhit
        let k0 := Nat.find hex
        have hk0_spec := Nat.find_spec hex
        have hk0_min : ∀ j, j < k0 → ¬ (0 < j ∧ j < d ∧ applyWord p.1 ((List.ofFn u).take j) z ∈ A_set) :=
          fun j hj => Nat.find_min hex hj
        have happ := matchesWitness_applyWord hinj hmat
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hk0_spec.2.2
        have hm_ge_d : d ≤ m.1 := by
          by_contra hlt
          push Not at hlt
          have hx : applyWord p.1 ((List.ofFn u).take m.1) x = τ m := by
            have h1' := happ.1 m.1 (le_of_lt hlt)
            rw [hτ0] at h1'
            simpa [witX, hlt] using h1'
          have hdisj := hmerge.2.2.2.2.2.2.1 m.1 k0 (by simp [hlt]) (by simp; exact hk0_spec.2.1)
          exact hdisj (hx.trans hm)
        have hm_lt_2d : m.1 < 2 * d := by
          by_contra hge
          push Not at hge
          have hmeq : m.1 = 2 * d := by omega
          have hxend : applyWord p.1 (List.ofFn u) x = τ ⟨2 * d, by omega⟩ := by
            have h1' := happ.1 d le_rfl
            rw [hτ0, List.take_of_length_le (by simp)] at h1'
            simpa [witX] using h1'
          have hdisj := hmerge.2.2.2.2.2.2.2.2 k0 (by simp; exact hk0_spec.2.1)
          exact hdisj (by rw [← hm, hxend]; congr 1; exact Fin.ext hmeq)
        refine ⟨(⟨k0 - 1, by omega⟩, ⟨m.1 - d, by omega⟩), Finset.mem_univ _, hmat, hmerge, ?_, ?_⟩
        · intro j hj1 hj2 hmem
          dsimp only at hj2
          have hk0_pos := hk0_spec.1
          have hk0_lt := hk0_spec.2.1
          exact hk0_min j (by omega) ⟨hj1, by omega, hmem⟩
        · dsimp only
          rw [show k0 - 1 + 1 = k0 by omega, ← hm]
          congr 1; apply Fin.ext; dsimp; omega
      have hper_kr : ∀ kr : Fin (d - 1) × Fin d,
          P.prob (evKR kr) ≤ (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
        intro kr
        let k' := kr.1.1 + 1
        have hk'_le : k' ≤ d := by omega
        let uk : Fin k' → Bool := fun j => u ⟨j.1, by omega⟩
        have hstartZk : (uk ⟨0, by omega⟩, z) ∉ S := hstartZ
        refine le_trans (FinProb.prob_mono _ ?_)
          (prob_avoid_branch n k' θ h0 h1 S target B A_set hSA uk 0 (by omega) z hstartZk
            (fun _ _ => τ ⟨d + kr.2.1, by omega⟩) (fun _ _ _ _ _ => rfl))
        intro p ⟨hmat, hmerge, havoid, hhit_eq⟩
        have huk_eq : List.ofFn uk = (List.ofFn u).take k' := ofFn_take_eq hk'_le u
        refine ⟨hmat.1, hmat.2, ?_, ?_, ?_⟩
        · intro i hi1 hi2
          simp only [List.drop_zero, Nat.sub_zero, huk_eq, List.take_take,
            Nat.min_eq_left (le_of_lt hi2)]
          exact havoid i hi1 hi2
        · intro i j _ hi2 _ hj2 hij
          simp only [List.drop_zero, Nat.sub_zero, huk_eq, List.take_take,
            Nat.min_eq_left (le_of_lt hi2), Nat.min_eq_left (le_of_lt hj2)]
          exact hmerge.2.2.2.2.2.1 i j (by simp; omega) (by simp; omega) hij
        · simp only [List.drop_zero, huk_eq]
          exact hhit_eq
      calc P.prob (fun p =>
              matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u) ∧ hitZ p)
          ≤ P.prob (fun p => ∃ kr ∈ (Finset.univ : Finset (Fin (d - 1) × Fin d)), evKR kr p) :=
            FinProb.prob_mono _ hsub_ev
        _ ≤ ∑ kr ∈ (Finset.univ : Finset (Fin (d - 1) × Fin d)), P.prob (evKR kr) :=
            FinProb.prob_exists_finset_le _ _ _
        _ ≤ ∑ _kr ∈ (Finset.univ : Finset (Fin (d - 1) × Fin d)),
              (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) :=
            Finset.sum_le_sum (fun kr _ => hper_kr kr)
        _ = (((Finset.univ : Finset (Fin (d - 1) × Fin d)).card : ℝ)) *
              ((n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((d - 1 : ℕ) : ℝ) * (d : ℝ)) * (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
            simp [Fintype.card_prod, Fintype.card_fin]; ring
    rw [hpm]
    linarith
  have hZ_out_bound :
      ∑ z ∈ Z_out, P.prob (fun p =>
        matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) ≤
      (1 + ((d - 1 : ℕ) : ℝ) * (d : ℝ)) * P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
    calc ∑ z ∈ Z_out, P.prob (fun p =>
            matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u))
        ≤ ∑ _z ∈ Z_out, (1 + ((d - 1 : ℕ) : ℝ) * (d : ℝ)) * (n : ℝ)⁻¹ *
            P.prob (fun p => matchesWitness p.1 p.2 u τ) :=
          Finset.sum_le_sum hZ_out_pt
      _ = (Z_out.card : ℝ) * ((1 + ((d - 1 : ℕ) : ℝ) * (d : ℝ)) * (n : ℝ)⁻¹ *
            P.prob (fun p => matchesWitness p.1 p.2 u τ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((1 + ((d - 1 : ℕ) : ℝ) * (d : ℝ)) * (n : ℝ)⁻¹ *
            P.prob (fun p => matchesWitness p.1 p.2 u τ)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (FinProb.prob_nonneg _ _))
          have hcard : Z_out.card ≤ n := by
            calc Z_out.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := by simp [Fintype.card_fin]
          exact_mod_cast hcard
      _ = (1 + ((d - 1 : ℕ) : ℝ) * (d : ℝ)) * P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
          field_simp [ne_of_gt hn_pos]
  rw [hZ_split]
  have hsum_d : ((d - 1 : ℕ) : ℝ) + (1 + ((d - 1 : ℕ) : ℝ) * (d : ℝ)) = (d : ℝ) ^ 2 := by
    rw [Nat.cast_sub hd, Nat.cast_one]; ring
  calc (∑ z ∈ Z_in, _) + (∑ z ∈ Z_out, _)
      ≤ ((d - 1 : ℕ) : ℝ) * P.prob (fun p => matchesWitness p.1 p.2 u τ) +
        (1 + ((d - 1 : ℕ) : ℝ) * (d : ℝ)) * P.prob (fun p => matchesWitness p.1 p.2 u τ) :=
        add_le_add hZ_in_bound hZ_out_bound
    _ = (((d - 1 : ℕ) : ℝ) + (1 + ((d - 1 : ℕ) : ℝ) * (d : ℝ))) *
          P.prob (fun p => matchesWitness p.1 p.2 u τ) := by ring
    _ = (d : ℝ) ^ 2 * P.prob (fun p => matchesWitness p.1 p.2 u τ) := by rw [hsum_d]

private lemma prob_diff_word_distinct_z_avoid (n d : ℕ) [NeZero n] (hd : 1 ≤ d)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    {x y : Fin n} (u v : Fin d → Bool) (ℓ₀ : ℕ) (hℓ : ℓ₀ < d)
    (hagree : ∀ i (hi : i < ℓ₀), u ⟨i, by omega⟩ = v ⟨i, by omega⟩)
    (hdiff : u ⟨ℓ₀, hℓ⟩ ≠ v ⟨ℓ₀, hℓ⟩)
    {τ : Fin (2 * d + 1) → Fin n} (hτ : τ ∈ validWitnesses d x y)
    {z : Fin n} (hzA : z ∉ Finset.univ.image τ) :
    (dfaColorProb n θ h0 h1).prob (fun p =>
      matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
      (∀ i, 0 < i → i < d → applyWord p.1 ((List.ofFn v).take i) z ∉ Finset.univ.image τ) ∧
      (∀ i, ℓ₀ < i → i < d → applyWord p.1 ((List.ofFn v).take i) x ∉ Finset.univ.image τ)) ≤
      (n : ℝ)⁻¹ * (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) *
        θ ^ ((Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
             2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card) := by
  classical
  set P := dfaColorProb n θ h0 h1
  have hτ' := (Finset.mem_filter.mp hτ).2
  have hinj : Function.Injective τ := hτ'.1
  have hτ0 : τ ⟨0, by omega⟩ = x := hτ'.2.1
  set S := witKeys u τ
  set target := witTarget u τ
  set B := witBlue u τ
  set A_set : Finset (Fin n) := Finset.univ.image τ
  have hSA : ∀ q ∈ S, q.2 ∈ A_set := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1' | h2'
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1'
      rw [← hj]; exact Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2'
      rw [← hj]; exact Finset.mem_image.mpr ⟨⟨d + j.1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hBA : ∀ b ∈ B, b ∈ A_set := by
    intro b hb
    rcases Finset.mem_union.mp hb with h1' | h2'
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1'
      rw [← hj]; exact Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2'
      rw [← hj]; exact Finset.mem_image.mpr ⟨⟨d + j.1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hstartX : (v ⟨ℓ₀, hℓ⟩, τ ⟨ℓ₀, by omega⟩) ∉ S := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1' | h2'
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1'
      have hjv : j.1 = ℓ₀ := by
        have := hinj (congrArg Prod.snd hj)
        exact congrArg Fin.val this
      have hj_eq : j = ⟨ℓ₀, hℓ⟩ := Fin.ext hjv
      have hfst : u j = v ⟨ℓ₀, hℓ⟩ := congrArg Prod.fst hj
      rw [hj_eq] at hfst
      exact hdiff hfst
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2'
      have := congrArg Fin.val (hinj (congrArg Prod.snd hj))
      dsimp at this; omega
  have hpm : P.prob (fun p => matchesWitness p.1 p.2 u τ) =
      ((n : ℝ)⁻¹) ^ S.card * θ ^ B.card := by
    rw [prob_matchesWitness n d θ h0 h1 u hinj, card_witKeys u hinj, card_witBlue u hinj]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  set m1 := d - 1
  set m2 := d - 1 - ℓ₀
  let vertZ : (Fin m1 → Fin n) → Fin n → (i : ℕ) → i ≤ d → Fin n := fun sZ w i _ =>
    if h0' : i = 0 then z else if h : i < d then sZ ⟨i - 1, by omega⟩ else w
  let vertX : (Fin m2 → Fin n) → Fin n → (i : ℕ) → ℓ₀ ≤ i → i ≤ d → Fin n := fun sX w i _ _ =>
    if h0' : i = ℓ₀ then τ ⟨ℓ₀, by omega⟩ else if h : i < d then sX ⟨i - (ℓ₀ + 1), by omega⟩ else w
  let goodTrip : Finset ((Fin m1 → Fin n) × (Fin m2 → Fin n) × Fin n) :=
    Finset.univ.filter (fun t =>
      Function.Injective t.1 ∧ (∀ j, t.1 j ∉ A_set) ∧ (∀ j, t.1 j ≠ z) ∧
      Function.Injective t.2.1 ∧ (∀ j, t.2.1 j ∉ A_set) ∧ (∀ j, t.2.1 j ≠ z) ∧
      (∀ i j, t.1 i ≠ t.2.1 j))
  let tripEv : ((Fin m1 → Fin n) × (Fin m2 → Fin n) × Fin n) →
      BinaryDFA n × (Fin n → Bool) → Prop := fun t p =>
    matchesWitness p.1 p.2 u τ ∧
    (∀ i : Fin d, p.1 (v i) (vertZ t.1 t.2.2 i.1 (le_of_lt i.2)) =
      vertZ t.1 t.2.2 (i.1 + 1) (by omega)) ∧
    (∀ j : Fin (d - ℓ₀), p.1 (v ⟨ℓ₀ + j.1, by omega⟩)
      (vertX t.2.1 t.2.2 (ℓ₀ + j.1) (by omega) (by omega)) =
      vertX t.2.1 t.2.2 (ℓ₀ + j.1 + 1) (by omega) (by omega)) ∧
    (∀ i : Fin d, v i = true → p.2 (vertZ t.1 t.2.2 i.1 (le_of_lt i.2)) = true) ∧
    (∀ j : Fin (d - ℓ₀), v ⟨ℓ₀ + j.1, by omega⟩ = true →
      p.2 (vertX t.2.1 t.2.2 (ℓ₀ + j.1) (by omega) (by omega)) = true)
  -- Every `p` in the LHS event matches some `t ∈ goodTrip`:
  have hcover : ∀ p : BinaryDFA n × (Fin n → Bool),
      (matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
       (∀ i, 0 < i → i < d → applyWord p.1 ((List.ofFn v).take i) z ∉ A_set) ∧
       (∀ i, ℓ₀ < i → i < d → applyWord p.1 ((List.ofFn v).take i) x ∉ A_set)) →
      ∃ t ∈ goodTrip, tripEv t p := by
    intro p ⟨hmat, hmerge, havZ, havX⟩
    let sZ : Fin m1 → Fin n := fun j => applyWord p.1 ((List.ofFn v).take (j.1 + 1)) z
    let sX : Fin m2 → Fin n := fun j => applyWord p.1 ((List.ofFn v).take (ℓ₀ + 1 + j.1)) x
    let w : Fin n := applyWord p.1 (List.ofFn v) z
    have hpx_l0 : applyWord p.1 ((List.ofFn v).take ℓ₀) x = τ ⟨ℓ₀, by omega⟩ := by
      have h1' := applyWord_take_of_agree p.1 u v ℓ₀ (le_of_lt hℓ) hagree x
      have h2' := (matchesWitness_applyWord hinj hmat).1 ℓ₀ (le_of_lt hℓ)
      rw [hτ0] at h2'
      rw [h1', h2']
      simp [witX, hℓ]
    have hgood : (sZ, sX, w) ∈ goodTrip := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        by_contra hne
        exact hmerge.2.2.2.2.2.1 (a.1 + 1) (b.1 + 1) (by simp; omega) (by simp; omega)
          (by intro he; apply hne; exact Fin.ext (by omega)) hab
      · intro j; exact havZ (j.1 + 1) (by omega) (by omega)
      · intro j heq
        have hdisj := hmerge.2.2.2.2.2.1 (j.1 + 1) 0 (by simp; omega) (by simp; omega) (by omega)
        simp only [List.take_zero, applyWord_nil] at hdisj
        exact hdisj heq
      · intro a b hab
        by_contra hne
        exact hmerge.2.2.2.2.1 (ℓ₀ + 1 + a.1) (ℓ₀ + 1 + b.1) (by simp; omega) (by simp; omega)
          (by intro he; apply hne; exact Fin.ext (by omega)) hab
      · intro j; exact havX (ℓ₀ + 1 + j.1) (by omega) (by omega)
      · intro j heq
        have hdisj := hmerge.2.2.2.2.2.2.1 (ℓ₀ + 1 + j.1) 0 (by simp; omega) (by simp; omega)
        simp only [List.take_zero, applyWord_nil] at hdisj
        exact hdisj heq
      · intro i j heq
        exact (hmerge.2.2.2.2.2.2.1 (ℓ₀ + 1 + j.1) (i.1 + 1) (by simp; omega) (by simp; omega)) heq.symm
    have hvertZ_eq : ∀ (i : ℕ) (hi : i ≤ d),
        vertZ sZ w i hi = applyWord p.1 ((List.ofFn v).take i) z := by
      intro i hi
      by_cases h0' : i = 0
      · subst h0'; simp [vertZ]
      · by_cases hlt : i < d
        · simp [vertZ, h0', hlt, sZ, show i - 1 + 1 = i by omega]
        · have heq : i = d := by omega
          subst heq
          simp only [vertZ, h0', ↓reduceDIte, lt_irrefl]
          rw [List.take_of_length_le (by simp)]
    have hvertX_eq : ∀ (i : ℕ) (hi1 : ℓ₀ ≤ i) (hi2 : i ≤ d),
        vertX sX w i hi1 hi2 = applyWord p.1 ((List.ofFn v).take i) x := by
      intro i hi1 hi2
      by_cases h0' : i = ℓ₀
      · subst h0'; simp [vertX, hpx_l0]
      · by_cases hlt : i < d
        · simp [vertX, h0', hlt, sX, show ℓ₀ + 1 + (i - (ℓ₀ + 1)) = i by omega]
        · have heq : i = d := by omega
          subst heq
          simp only [vertX, h0', ↓reduceDIte, lt_irrefl]
          rw [List.take_of_length_le (by simp)]
          exact hmerge.2.2.2.1.symm
    refine ⟨(sZ, sX, w), hgood, hmat, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hvertZ_eq i.1 (le_of_lt i.2), hvertZ_eq (i.1 + 1) (by omega),
        applyWord_take_succ p.1 (List.ofFn v) z (by simp [i.2])]
      simp [List.getElem_ofFn]
    · intro j
      rw [hvertX_eq (ℓ₀ + j.1) (by omega) (by omega),
        hvertX_eq (ℓ₀ + j.1 + 1) (by omega) (by omega),
        applyWord_take_succ p.1 (List.ofFn v) x (by simp; omega)]
      simp [List.getElem_ofFn]
    · intro i hvi
      rw [hvertZ_eq i.1 (le_of_lt i.2)]
      have hsafe := (isBlueSafe_take_succ_iff p.1 p.2 (List.ofFn v) z (by simp [i.2])).mp
        (isBlueSafe_take hmerge.2.2.1 (i.1 + 1))
      exact hsafe.2 (by simpa [List.getElem_ofFn] using hvi)
    · intro j hvj
      rw [hvertX_eq (ℓ₀ + j.1) (by omega) (by omega)]
      have hsafe := (isBlueSafe_take_succ_iff p.1 p.2 (List.ofFn v) x (by simp; omega)).mp
        (isBlueSafe_take hmerge.2.1 (ℓ₀ + j.1 + 1))
      exact hsafe.2 (by simpa [List.getElem_ofFn] using hvj)
  -- Bound `P.prob (tripEv t)` for each `t ∈ goodTrip` via `dfaColorProb_prob_constraints`:
  have hper_trip : ∀ t ∈ goodTrip,
      P.prob (tripEv t) ≤
        ((n : ℝ)⁻¹) ^ (S.card + (2 * d - ℓ₀)) *
          θ ^ (B.card +
            ((Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
             2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card)) := by
    intro t ht
    obtain ⟨hsZ_inj, hsZ_A, hsZ_z, hsX_inj, hsX_A, hsX_z, hsZX⟩ := (Finset.mem_filter.mp ht).2
    let keysZ : Finset (Bool × Fin n) :=
      Finset.univ.image (fun i : Fin d => (v i, vertZ t.1 t.2.2 i.1 (le_of_lt i.2)))
    let keysX : Finset (Bool × Fin n) :=
      Finset.univ.image (fun j : Fin (d - ℓ₀) =>
        (v ⟨ℓ₀ + j.1, by omega⟩, vertX t.2.1 t.2.2 (ℓ₀ + j.1) (by omega) (by omega)))
    let blueZ : Finset (Fin n) :=
      (Finset.univ.filter (fun i : Fin d => v i = true)).image
        (fun i : Fin d => vertZ t.1 t.2.2 i.1 (le_of_lt i.2))
    let blueX : Finset (Fin n) :=
      (Finset.univ.filter (fun j : Fin (d - ℓ₀) => v ⟨ℓ₀ + j.1, by omega⟩ = true)).image
        (fun j : Fin (d - ℓ₀) => vertX t.2.1 t.2.2 (ℓ₀ + j.1) (by omega) (by omega))
    -- Injectivity of `vertZ` on `Fin d` and `vertX` on `Fin (d - ℓ₀)`:
    have hvertZ_inj : Function.Injective (fun i : Fin d => vertZ t.1 t.2.2 i.1 (le_of_lt i.2)) := by
      intro a b hab
      dsimp only [vertZ] at hab
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exact Fin.ext (by omega)
      · simp only [ha0, ↓reduceIte, hb0, b.2, ↓reduceDIte] at hab
        exact absurd hab.symm (hsZ_z _)
      · simp only [ha0, ↓reduceIte, hb0, a.2, ↓reduceDIte] at hab
        exact absurd hab (hsZ_z _)
      · simp only [ha0, ↓reduceIte, hb0, a.2, b.2, ↓reduceDIte] at hab
        have := congrArg Fin.val (hsZ_inj hab)
        dsimp at this; exact Fin.ext (by omega)
    have hvertZ_notA : ∀ i : Fin d, vertZ t.1 t.2.2 i.1 (le_of_lt i.2) ∉ A_set := by
      intro i
      dsimp only [vertZ]
      by_cases hi0 : i.1 = 0
      · simp [hi0, hzA]
      · simp [hi0, i.2, hsZ_A]
    have hvertX_inj : Function.Injective (fun j : Fin (d - ℓ₀) =>
        vertX t.2.1 t.2.2 (ℓ₀ + j.1) (by omega) (by omega)) := by
      intro a b hab
      dsimp only [vertX] at hab
      by_cases ha0 : ℓ₀ + a.1 = ℓ₀ <;> by_cases hb0 : ℓ₀ + b.1 = ℓ₀
      · exact Fin.ext (by omega)
      · simp only [ha0, ↓reduceDIte, hb0, show ℓ₀ + b.1 < d by omega] at hab
        have hmemA : τ ⟨ℓ₀, by omega⟩ ∈ A_set :=
          Finset.mem_image.mpr ⟨(⟨ℓ₀, by omega⟩ : Fin (2 * d + 1)), Finset.mem_univ _, rfl⟩
        exact absurd (hab ▸ hmemA) (hsX_A _)
      · simp only [ha0, ↓reduceDIte, hb0, show ℓ₀ + a.1 < d by omega] at hab
        have hmemA : τ ⟨ℓ₀, by omega⟩ ∈ A_set :=
          Finset.mem_image.mpr ⟨(⟨ℓ₀, by omega⟩ : Fin (2 * d + 1)), Finset.mem_univ _, rfl⟩
        exact absurd (hab.symm ▸ hmemA) (hsX_A _)
      · simp only [ha0, ↓reduceDIte, hb0, show ℓ₀ + a.1 < d by omega, show ℓ₀ + b.1 < d by omega] at hab
        have := congrArg Fin.val (hsX_inj hab)
        dsimp at this; exact Fin.ext (by omega)
    have hvertZX_ne : ∀ (i : Fin d) (j : Fin (d - ℓ₀)),
        vertZ t.1 t.2.2 i.1 (le_of_lt i.2) ≠
          vertX t.2.1 t.2.2 (ℓ₀ + j.1) (by omega) (by omega) := by
      intro i j heq
      dsimp only [vertX] at heq
      by_cases hj0 : ℓ₀ + j.1 = ℓ₀
      · simp only [hj0, ↓reduceDIte] at heq
        have hmemA : τ ⟨ℓ₀, by omega⟩ ∈ A_set :=
          Finset.mem_image.mpr ⟨(⟨ℓ₀, by omega⟩ : Fin (2 * d + 1)), Finset.mem_univ _, rfl⟩
        exact hvertZ_notA i (heq ▸ hmemA)
      · simp only [hj0, ↓reduceDIte, show ℓ₀ + j.1 < d by omega] at heq
        dsimp only [vertZ] at heq
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceDIte] at heq
          exact hsX_z _ heq.symm
        · simp only [hi0, ↓reduceDIte, i.2] at heq
          exact hsZX _ _ heq
    -- Cardinalities & disjointness for `S ∪ keysZ ∪ keysX`:
    have hdisj_SZ : Disjoint S keysZ := by
      rw [Finset.disjoint_left]
      intro q hqS hqZ
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hqZ
      rw [← hi] at hqS
      exact hvertZ_notA i (hSA _ hqS)
    have hdisj_SX : Disjoint S keysX := by
      rw [Finset.disjoint_left]
      intro q hqS hqX
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hqX
      rw [← hj] at hqS
      by_cases hj0 : ℓ₀ + j.1 = ℓ₀
      · simp only [vertX, hj0, ↓reduceDIte] at hqS
        exact hstartX (by convert hqS using 2)
      · simp only [vertX, hj0, ↓reduceDIte, show ℓ₀ + j.1 < d by omega] at hqS
        exact hsX_A _ (hSA _ hqS)
    have hdisj_ZX : Disjoint keysZ keysX := by
      rw [Finset.disjoint_left]
      intro q hqZ hqX
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hqZ
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hqX
      exact hvertZX_ne i j (congrArg Prod.snd (hi.trans hj.symm))
    have hcard_Snew : (S ∪ keysZ ∪ keysX).card = S.card + (2 * d - ℓ₀) := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_SX, hdisj_ZX⟩),
        Finset.card_union_of_disjoint hdisj_SZ]
      have hcardZ : keysZ.card = d := by
        rw [Finset.card_image_of_injective _ (fun a b h => hvertZ_inj (congrArg Prod.snd h)),
          Finset.card_univ, Fintype.card_fin]
      have hcardX : keysX.card = d - ℓ₀ := by
        rw [Finset.card_image_of_injective _ (fun a b h => hvertX_inj (congrArg Prod.snd h)),
          Finset.card_univ, Fintype.card_fin]
      rw [hcardZ, hcardX]; omega
    -- Cardinalities & disjointness for `B ∪ blueZ ∪ blueX`:
    have hdisj_BZ : Disjoint B blueZ := by
      rw [Finset.disjoint_left]
      intro b hbB hbZ
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbZ
      rw [← hi] at hbB
      exact hvertZ_notA i (hBA _ hbB)
    have hdisj_BX : Disjoint B blueX := by
      rw [Finset.disjoint_left]
      intro b hbB hbX
      obtain ⟨j, hjf, hj⟩ := Finset.mem_image.mp hbX
      have hvj : v ⟨ℓ₀ + j.1, by omega⟩ = true := (Finset.mem_filter.mp hjf).2
      rw [← hj] at hbB
      by_cases hj0 : ℓ₀ + j.1 = ℓ₀
      · simp only [vertX, hj0, ↓reduceDIte] at hbB
        have hv0 : v ⟨ℓ₀, hℓ⟩ = true := by
          have : (⟨ℓ₀ + j.1, by omega⟩ : Fin d) = ⟨ℓ₀, hℓ⟩ := Fin.ext hj0
          rw [← this]; exact hvj
        have hu0 : u ⟨ℓ₀, hℓ⟩ = false := by
          cases hu : u ⟨ℓ₀, hℓ⟩ with
          | false => rfl
          | true => exact absurd (hu.trans hv0.symm) hdiff
        rcases Finset.mem_union.mp hbB with h1' | h2'
        · obtain ⟨i, hif, hi⟩ := Finset.mem_image.mp h1'
          have hi_val : i.1 = ℓ₀ := congrArg Fin.val (hinj hi)
          have hi_eq : i = ⟨ℓ₀, hℓ⟩ := Fin.ext hi_val
          have hui : u i = true := (Finset.mem_filter.mp hif).2
          rw [hi_eq, hu0] at hui; exact Bool.noConfusion hui
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2'
          have := congrArg Fin.val (hinj hi)
          dsimp at this; omega
      · simp only [vertX, hj0, ↓reduceDIte, show ℓ₀ + j.1 < d by omega] at hbB
        exact hsX_A _ (hBA _ hbB)
    have hdisj_BZX : Disjoint blueZ blueX := by
      rw [Finset.disjoint_left]
      intro b hbZ hbX
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbZ
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hbX
      exact hvertZX_ne i j (hi.trans hj.symm)
    have hcard_Bnew : (B ∪ blueZ ∪ blueX).card =
        B.card + ((Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
          2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card) := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_BX, hdisj_BZX⟩),
        Finset.card_union_of_disjoint hdisj_BZ]
      have hcardBZ : blueZ.card = (Finset.univ.filter (fun i : Fin d => v i = true)).card :=
        Finset.card_image_of_injective _ hvertZ_inj
      have hcardBX : blueX.card =
          (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card := by
        rw [Finset.card_image_of_injective _ hvertX_inj]
        refine Finset.card_bij (fun j _ => ⟨ℓ₀ + j.1, by omega⟩) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right ℓ₀ j.1,
            (Finset.mem_filter.mp hj).2⟩
        · intro a _ b _ hab
          have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
        · intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          have hi_le : ℓ₀ ≤ i.1 := hi'.1
          have hi_lt : i.1 < d := i.2
          refine ⟨⟨i.1 - ℓ₀, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have : (⟨ℓ₀ + (i.1 - ℓ₀), by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
            rw [this]; exact hi'.2
          · exact Fin.ext (by dsimp; omega)
      have hsplit_v : (Finset.univ.filter (fun i : Fin d => v i = true)).card =
          (Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
          (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true))
            (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)) := by
          rw [Finset.disjoint_filter]; intro j _ h1' h2'; omega
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        constructor
        · intro hv; by_cases hj : j.1 < ℓ₀
          · exact Or.inl ⟨hj, hv⟩
          · exact Or.inr ⟨by omega, hv⟩
        · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
      rw [hcardBZ, hcardBX, hsplit_v]; omega
    -- Construct combined target function on `S ∪ keysZ ∪ keysX`:
    let combTarget : Bool × Fin n → Fin n := fun q =>
      if hqS : q ∈ S then target q
      else if hqZ : ∃ i : Fin d, (v i, vertZ t.1 t.2.2 i.1 (le_of_lt i.2)) = q then
        vertZ t.1 t.2.2 (hqZ.choose.1 + 1) (by omega)
      else if hqX : ∃ j : Fin (d - ℓ₀),
          (v ⟨ℓ₀ + j.1, by omega⟩, vertX t.2.1 t.2.2 (ℓ₀ + j.1) (by omega) (by omega)) = q then
        vertX t.2.1 t.2.2 (ℓ₀ + hqX.choose.1 + 1) (by omega) (by omega)
      else q.2
    have hmono_t : P.prob (tripEv t) ≤
        P.prob (fun p => (∀ q ∈ S ∪ keysZ ∪ keysX, p.1 q.1 q.2 = combTarget q) ∧
          (∀ b ∈ B ∪ blueZ ∪ blueX, p.2 b = true)) := by
      apply FinProb.prob_mono
      intro p ⟨hmat, hZ, hX, hBZ, hBX⟩
      constructor
      · intro q hq
        rcases Finset.mem_union.mp hq with hqSZ | hqX
        · rcases Finset.mem_union.mp hqSZ with hqS | hqZ
          · simp only [combTarget, hqS, ↓reduceDIte]
            exact hmat.1 q hqS
          · have hnotS : q ∉ S := Finset.disjoint_right.mp hdisj_SZ hqZ
            have hexZ : ∃ i : Fin d, (v i, vertZ t.1 t.2.2 i.1 (le_of_lt i.2)) = q := by
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hqZ; exact ⟨i, hi⟩
            simp only [combTarget, hnotS, ↓reduceDIte, hexZ]
            have hch := hexZ.choose_spec
            have h1' : q.1 = v hexZ.choose := (congrArg Prod.fst hch).symm
            have h2' : q.2 = vertZ t.1 t.2.2 hexZ.choose.1 (le_of_lt hexZ.choose.2) :=
              (congrArg Prod.snd hch).symm
            rw [h1', h2']
            exact hZ hexZ.choose
        · have hnotS : q ∉ S := Finset.disjoint_right.mp hdisj_SX hqX
          have hnotZ : ¬ ∃ i : Fin d, (v i, vertZ t.1 t.2.2 i.1 (le_of_lt i.2)) = q := by
            rintro ⟨i, hi⟩
            exact Finset.disjoint_right.mp hdisj_ZX hqX (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
          have hexX : ∃ j : Fin (d - ℓ₀),
              (v ⟨ℓ₀ + j.1, by omega⟩, vertX t.2.1 t.2.2 (ℓ₀ + j.1) (by omega) (by omega)) = q := by
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hqX; exact ⟨j, hj⟩
          simp only [combTarget, hnotS, ↓reduceDIte, hnotZ, hexX]
          have hch := hexX.choose_spec
          have h1' : q.1 = v ⟨ℓ₀ + hexX.choose.1, by omega⟩ := (congrArg Prod.fst hch).symm
          have h2' : q.2 = vertX t.2.1 t.2.2 (ℓ₀ + hexX.choose.1) (by omega) (by omega) :=
            (congrArg Prod.snd hch).symm
          rw [h1', h2']
          exact hX hexX.choose
      · intro b hb
        rcases Finset.mem_union.mp hb with hbBZ | hbX
        · rcases Finset.mem_union.mp hbBZ with hbB | hbZ
          · exact hmat.2 b hbB
          · obtain ⟨i, hif, hi⟩ := Finset.mem_image.mp hbZ
            rw [← hi]; exact hBZ i (Finset.mem_filter.mp hif).2
        · obtain ⟨j, hjf, hj⟩ := Finset.mem_image.mp hbX
          rw [← hj]; exact hBX j (Finset.mem_filter.mp hjf).2
    refine le_trans hmono_t ?_
    rw [dfaColorProb_prob_constraints n θ h0 h1, hcard_Snew, hcard_Bnew]
  -- Sum over `t ∈ goodTrip` (`goodTrip.card ≤ n^(m1 + m2 + 1) = n^(2*d - 1 - ℓ₀)`):
  have hcard_trip : (goodTrip.card : ℝ) ≤ (n : ℝ) ^ (2 * d - 1 - ℓ₀) := by
    have hnat : goodTrip.card ≤ n ^ (2 * d - 1 - ℓ₀) := by
      calc goodTrip.card
          ≤ (Finset.univ : Finset ((Fin m1 → Fin n) × (Fin m2 → Fin n) × Fin n)).card :=
            Finset.card_le_univ _
        _ = n ^ m1 * (n ^ m2 * n) := by simp [Fintype.card_prod, Fintype.card_fin]
        _ = n ^ (m1 + m2 + 1) := by rw [← pow_succ, ← pow_add]; ring
        _ = n ^ (2 * d - 1 - ℓ₀) := by congr 1; omega
    exact_mod_cast hnat
  calc P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
          (∀ i, 0 < i → i < d → applyWord p.1 ((List.ofFn v).take i) z ∉ A_set) ∧
          (∀ i, ℓ₀ < i → i < d → applyWord p.1 ((List.ofFn v).take i) x ∉ A_set))
      ≤ P.prob (fun p => ∃ t ∈ goodTrip, tripEv t p) := FinProb.prob_mono _ hcover
    _ ≤ ∑ t ∈ goodTrip, P.prob (tripEv t) := FinProb.prob_exists_finset_le _ _ _
    _ ≤ ∑ _t ∈ goodTrip,
          ((n : ℝ)⁻¹) ^ (S.card + (2 * d - ℓ₀)) *
            θ ^ (B.card +
              ((Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
               2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card)) :=
        Finset.sum_le_sum hper_trip
    _ = (goodTrip.card : ℝ) *
          (((n : ℝ)⁻¹) ^ (S.card + (2 * d - ℓ₀)) *
            θ ^ (B.card +
              ((Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
               2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (2 * d - 1 - ℓ₀) *
          (((n : ℝ)⁻¹) ^ (S.card + (2 * d - ℓ₀)) *
            θ ^ (B.card +
              ((Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
               2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card))) :=
        mul_le_mul_of_nonneg_right hcard_trip (by positivity)
    _ = (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) *
          θ ^ ((Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
               2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card) := by
        have hpow_n : (n : ℝ) ^ (2 * d - 1 - ℓ₀) * ((n : ℝ)⁻¹) ^ (2 * d - ℓ₀) = (n : ℝ)⁻¹ := by
          have hexp : 2 * d - ℓ₀ = (2 * d - 1 - ℓ₀) + 1 := by omega
          rw [hexp, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hn_pos),
            one_pow, one_mul]
        set eB := (Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
          2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card
        rw [pow_add, pow_add]
        calc (n : ℝ) ^ (2 * d - 1 - ℓ₀) *
              (((n : ℝ)⁻¹) ^ S.card * ((n : ℝ)⁻¹) ^ (2 * d - ℓ₀) * (θ ^ B.card * θ ^ eB))
            = ((n : ℝ) ^ (2 * d - 1 - ℓ₀) * ((n : ℝ)⁻¹) ^ (2 * d - ℓ₀)) *
                (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) * θ ^ eB := by ring
          _ = (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) * θ ^ eB := by rw [hpow_n]
    _ = (n : ℝ)⁻¹ * P.prob (fun p => matchesWitness p.1 p.2 u τ) *
          θ ^ ((Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
               2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card) := by
        rw [hpm]

private lemma prob_diff_word_distinct_z_hit (n d : ℕ) [NeZero n] (hd : 1 ≤ d)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    {x y : Fin n} (u v : Fin d → Bool) (ℓ₀ : ℕ) (hℓ : ℓ₀ < d)
    (hagree : ∀ i (hi : i < ℓ₀), u ⟨i, by omega⟩ = v ⟨i, by omega⟩)
    (hdiff : u ⟨ℓ₀, hℓ⟩ ≠ v ⟨ℓ₀, hℓ⟩)
    {τ : Fin (2 * d + 1) → Fin n} (hτ : τ ∈ validWitnesses d x y) :
    ∑ z ∈ Finset.univ.filter (fun z => z ≠ x ∧ z ≠ y),
      (dfaColorProb n θ h0 h1).prob (fun p =>
        matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
        (z ∈ Finset.univ.image τ ∨
          (∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ Finset.univ.image τ) ∨
          (∃ i, ℓ₀ < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) x ∈ Finset.univ.image τ))) ≤
      30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ *
        (dfaColorProb n θ h0 h1).prob (fun p => matchesWitness p.1 p.2 u τ) := by
  classical
  set P := dfaColorProb n θ h0 h1
  have hτ' := (Finset.mem_filter.mp hτ).2
  have hinj : Function.Injective τ := hτ'.1
  have hτ0 : τ ⟨0, by omega⟩ = x := hτ'.2.1
  set S := witKeys u τ
  set target := witTarget u τ
  set B := witBlue u τ
  set A_set : Finset (Fin n) := Finset.univ.image τ
  have hSA : ∀ q ∈ S, q.2 ∈ A_set := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1' | h2'
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1'
      rw [← hj]; exact Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2'
      rw [← hj]; exact Finset.mem_image.mpr ⟨⟨d + j.1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hAcard : A_set.card = 2 * d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  set startX := τ ⟨ℓ₀, by omega⟩
  have hstartX : (v ⟨ℓ₀, hℓ⟩, startX) ∉ S := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1' | h2'
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1'
      have hjv : j.1 = ℓ₀ := congrArg Fin.val (hinj (congrArg Prod.snd hj))
      have hj_eq : j = ⟨ℓ₀, hℓ⟩ := Fin.ext hjv
      have hfst : u j = v ⟨ℓ₀, hℓ⟩ := congrArg Prod.fst hj
      rw [hj_eq] at hfst; exact hdiff hfst
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2'
      have := congrArg Fin.val (hinj (congrArg Prod.snd hj))
      dsimp at this; omega
  have hprefX : ∀ p : BinaryDFA n × (Fin n → Bool),
      matchesWitness p.1 p.2 u τ → applyWord p.1 ((List.ofFn v).take ℓ₀) x = startX := by
    intro p hmat
    have h1' := applyWord_take_of_agree p.1 u v ℓ₀ (le_of_lt hℓ) hagree x
    have h2' := (matchesWitness_applyWord hinj hmat).1 ℓ₀ (le_of_lt hℓ)
    rw [hτ0] at h2'
    rw [h1', h2']; simp [witX, hℓ, startX]
  have hpm : P.prob (fun p => matchesWitness p.1 p.2 u τ) =
      ((n : ℝ)⁻¹) ^ S.card * θ ^ B.card := by
    rw [prob_matchesWitness n d θ h0 h1 u hinj, card_witKeys u hinj, card_witBlue u hinj]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let hitX : BinaryDFA n × (Fin n → Bool) → Prop := fun p =>
    ∃ i, ℓ₀ < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) x ∈ A_set
  let Zall := Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y)
  let Z_in := Zall.filter (fun z => z ∈ A_set)
  let Z_out := Zall.filter (fun z => z ∉ A_set)
  -- Part A: `z ∈ Z_in` (at most `2*d + 1` vertices):
  have hZ_in_pt : ∀ z ∈ Z_in,
      P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
        (z ∈ A_set ∨ (∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ A_set) ∨ hitX p)) ≤
      ((n : ℝ)⁻¹ + ((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
        (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
    intro z _
    have hsplit : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
          (z ∈ A_set ∨ (∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ A_set) ∨ hitX p)) ≤
        P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ ¬ hitX p) +
        P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ hitX p) := by
      refine le_trans (FinProb.prob_mono _ ?_) (FinProb.prob_or_le _ _ _)
      intro p ⟨hm, hv, _⟩
      by_cases hh : hitX p
      · exact Or.inr ⟨hm, hv, hh⟩
      · exact Or.inl ⟨hm, hv, hh⟩
    have hA1 : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ ¬ hitX p) ≤
        (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      refine le_trans (FinProb.prob_mono _ ?_)
        (prob_avoid_branch n d θ h0 h1 S target B A_set hSA v ℓ₀ hℓ startX hstartX
          (fun kstar p => safeApplyWord p.1 kstar (List.ofFn v) z)
          (fun kstar A A' _ hA => safeApplyWord_indep A A' kstar hA (List.ofFn v) z))
      intro p ⟨hm, hv, hnhx⟩
      have hpr := hprefX p hm
      refine ⟨hm.1, hm.2, ?_, ?_, ?_⟩
      · intro i hi1 hi2 hmem
        rw [← hpr, applyWord_drop_take_eq_take p.1 v ℓ₀ i (le_of_lt hi1) (le_of_lt hi2) x] at hmem
        exact hnhx ⟨i, hi1, hi2, hmem⟩
      · intro i j hi1 hi2 hj1 hj2 hij
        rw [← hpr, applyWord_drop_take_eq_take p.1 v ℓ₀ i hi1 (le_of_lt hi2) x,
          applyWord_drop_take_eq_take p.1 v ℓ₀ j hj1 (le_of_lt hj2) x]
        exact hv.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hij
      · rw [← hpr, applyWord_drop_eq_take p.1 v ℓ₀ (le_of_lt hℓ),
          applyWord_drop_take_eq_take p.1 v ℓ₀ d (le_of_lt hℓ) le_rfl x,
          List.take_of_length_le (by simp),
          applyWord_drop_take_eq_take p.1 v ℓ₀ (d - 1) (by omega) (by omega) x, hv.2.2.2.1]
        symm
        apply safeApplyWord_eq_applyWord
        intro r hr heq
        have hveq : applyWord p.1 ((List.ofFn v).take r) z =
            applyWord p.1 ((List.ofFn v).take (d - 1)) x := congrArg Prod.snd heq
        exact (hv.2.2.2.2.2.2.1 (d - 1) r (by simp; omega) hr) hveq.symm
    have hA2 : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ hitX p) ≤
        (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
          (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      have hstep := prob_hit_branch_continuation n d θ h0 h1 S target B A_set hSA
        v ℓ₀ hℓ startX hstartX (fun _ => True) 1 zero_le_one
        (fun S' target' _ _ _ _ _ _ _ _ => by
          rw [one_mul, ← dfaColorProb_prob_constraints n θ h0 h1 S' target' B]
          exact FinProb.prob_mono _ (fun p hp => ⟨hp.1, hp.2.1⟩))
      rw [mul_one] at hstep
      refine le_trans (FinProb.prob_mono _ ?_) hstep
      intro p ⟨hm, hv, ⟨i, hi1, hi2, hiA⟩⟩
      have hpr := hprefX p hm
      refine ⟨hm.1, hm.2, ⟨i, hi1, hi2, ?_⟩, ?_, trivial⟩
      · rw [← hpr, applyWord_drop_take_eq_take p.1 v ℓ₀ i (le_of_lt hi1) (le_of_lt hi2) x]
        exact hiA
      · intro a b ha1 ha2 hb1 hb2 hab
        rw [← hpr, applyWord_drop_take_eq_take p.1 v ℓ₀ a ha1 (le_of_lt ha2) x,
          applyWord_drop_take_eq_take p.1 v ℓ₀ b hb1 (le_of_lt hb2) x]
        exact hv.2.2.2.2.1 a b (by simp [ha2]) (by simp [hb2]) hab
    linarith
  -- Part B: `z ∈ Z_out` (at most `n` vertices):
  have hZ_out_pt : ∀ z ∈ Z_out,
      P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
        (z ∈ A_set ∨ (∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ A_set) ∨ hitX p)) ≤
      (2 * (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ +
        (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
          (((d - 1 : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ) * (n : ℝ)⁻¹)) *
        (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
    intro z hz
    have hz_notA : z ∉ A_set := (Finset.mem_filter.mp hz).2
    have hstartZ : (v ⟨0, by omega⟩, z) ∉ S := fun hmem => hz_notA (hSA _ hmem)
    let hitZ : BinaryDFA n × (Fin n → Bool) → Prop := fun p =>
      ∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ A_set
    have hsplit : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
          (z ∈ A_set ∨ hitZ p ∨ hitX p)) ≤
        P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ hitZ p ∧ ¬ hitX p) +
        (P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ ¬ hitZ p ∧ hitX p) +
         P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ hitZ p ∧ hitX p)) := by
      refine le_trans (FinProb.prob_mono _ ?_) (le_trans (FinProb.prob_or_le _ _ _)
        (add_le_add le_rfl (FinProb.prob_or_le _ _ _)))
      intro p ⟨hm, hv, hor⟩
      have hor' : hitZ p ∨ hitX p := by rcases hor with hA | hZ | hX; exact absurd hA hz_notA; exact Or.inl hZ; exact Or.inr hX
      by_cases hZ : hitZ p
      · by_cases hX : hitX p
        · exact Or.inr (Or.inr ⟨hm, hv, hZ, hX⟩)
        · exact Or.inl ⟨hm, hv, hZ, hX⟩
      · rcases hor' with hZ' | hX
        · exact absurd hZ' hZ
        · exact Or.inr (Or.inl ⟨hm, hv, hZ, hX⟩)
    -- B1: `hitZ ∧ ¬ hitX`
    have hB1 : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ hitZ p ∧ ¬ hitX p) ≤
        (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ *
          (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      have hstep := prob_hit_branch_continuation n d θ h0 h1 S target B A_set hSA
        v 0 (by omega) z hstartZ
        (fun p => isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
          applyWord p.1 ((List.ofFn v).take ℓ₀) x = startX ∧ ¬ hitX p)
        (n : ℝ)⁻¹ (by positivity)
        (fun S' target' A_set' hSS' hAA' hSA' _ hnewS _ hdiffA => by
          have hstartX' : (v ⟨ℓ₀, hℓ⟩, startX) ∉ S' := by
            intro hmem
            by_cases hmS : (v ⟨ℓ₀, hℓ⟩, startX) ∈ S
            · exact hstartX hmS
            · rcases hnewS _ (Finset.mem_sdiff.mpr ⟨hmem, hmS⟩) with h1' | h2'
              · exact hz_notA (h1' ▸ Finset.mem_image.mpr ⟨(⟨ℓ₀, by omega⟩ : Fin (2 * d + 1)), Finset.mem_univ _, rfl⟩)
              · exact (Finset.mem_sdiff.mp h2').2
                  (Finset.mem_image.mpr ⟨(⟨ℓ₀, by omega⟩ : Fin (2 * d + 1)), Finset.mem_univ _, rfl⟩)
          refine le_trans (FinProb.prob_mono _ ?_)
            (prob_avoid_branch n d θ h0 h1 S' target' B A_set' hSA' v ℓ₀ hℓ startX hstartX'
              (fun kstar p => safeApplyWord p.1 kstar (List.ofFn v) z)
              (fun kstar A A' _ hA => safeApplyWord_indep A A' kstar hA (List.ofFn v) z))
          intro p ⟨hS', hB', hv, hpx, hnhx⟩
          refine ⟨hS', hB', ?_, ?_, ?_⟩
          · intro i hi1 hi2 hmem
            rw [← hpx, applyWord_drop_take_eq_take p.1 v ℓ₀ i (le_of_lt hi1) (le_of_lt hi2) x] at hmem
            by_cases hA : applyWord p.1 ((List.ofFn v).take i) x ∈ A_set
            · exact hnhx ⟨i, hi1, hi2, hA⟩
            · obtain ⟨j, _, hj2, hj_eq⟩ := hdiffA _ (Finset.mem_sdiff.mpr ⟨hmem, hA⟩)
              have hj_val := hj_eq p hS'
              simp only [List.drop_zero, Nat.sub_zero] at hj_val
              exact hv.2.2.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hj_val.symm
          · intro i j hi1 hi2 hj1 hj2 hij
            rw [← hpx, applyWord_drop_take_eq_take p.1 v ℓ₀ i hi1 (le_of_lt hi2) x,
              applyWord_drop_take_eq_take p.1 v ℓ₀ j hj1 (le_of_lt hj2) x]
            exact hv.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hij
          · rw [← hpx, applyWord_drop_eq_take p.1 v ℓ₀ (le_of_lt hℓ),
              applyWord_drop_take_eq_take p.1 v ℓ₀ d (le_of_lt hℓ) le_rfl x,
              List.take_of_length_le (by simp),
              applyWord_drop_take_eq_take p.1 v ℓ₀ (d - 1) (by omega) (by omega) x, hv.2.2.2.1]
            symm
            apply safeApplyWord_eq_applyWord
            intro r hr heq
            exact (hv.2.2.2.2.2.2.1 (d - 1) r (by simp; omega) hr) (congrArg Prod.snd heq).symm)
      simp only [Nat.sub_zero] at hstep
      refine le_trans (FinProb.prob_mono _ ?_) hstep
      intro p ⟨hm, hv, hhz, hnhx⟩
      refine ⟨hm.1, hm.2, ?_, ?_, hv, hprefX p hm, hnhx⟩
      · obtain ⟨i, hi1, hi2, hiA⟩ := hhz
        exact ⟨i, hi1, hi2, by simpa only [List.drop_zero, Nat.sub_zero] using hiA⟩
      · intro i j _ hi2 _ hj2 hij
        simp only [List.drop_zero, Nat.sub_zero]
        exact hv.2.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hij
    -- B2: `¬ hitZ ∧ hitX`
    have hB2 : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ ¬ hitZ p ∧ hitX p) ≤
        (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ *
          (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      have hstep := prob_hit_branch_continuation n d θ h0 h1 S target B A_set hSA
        v ℓ₀ hℓ startX hstartX
        (fun p => isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
          applyWord p.1 ((List.ofFn v).take ℓ₀) x = startX ∧ ¬ hitZ p)
        (n : ℝ)⁻¹ (by positivity)
        (fun S' target' A_set' hSS' hAA' hSA' _ hnewS _ hdiffA => by
          by_cases hstartZ' : (v ⟨0, by omega⟩, z) ∈ S'
          · -- Impossible on `isSimpleBlueMerge x z v`, so probability is 0!
            have hemp : ∀ p : BinaryDFA n × (Fin n → Bool),
                ¬ ((∀ q ∈ S', p.1 q.1 q.2 = target' q) ∧ (∀ b ∈ B, p.2 b = true) ∧
                  isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
                  applyWord p.1 ((List.ofFn v).take ℓ₀) x = startX ∧ ¬ hitZ p) := by
              intro p ⟨hS', _, hv, hpx, _⟩
              have hnotS : (v ⟨0, by omega⟩, z) ∉ S := hstartZ
              rcases hnewS _ (Finset.mem_sdiff.mpr ⟨hstartZ', hnotS⟩) with h1' | h2'
              · dsimp only at h1'
                rw [h1'] at hz_notA
                exact hz_notA (Finset.mem_image.mpr ⟨(⟨ℓ₀, by omega⟩ : Fin (2 * d + 1)), Finset.mem_univ _, rfl⟩)
              · obtain ⟨j, hj1, hj2, hj_eq⟩ := hdiffA _ h2'
                have hj_val := hj_eq p hS'
                rw [← hpx, applyWord_drop_take_eq_take p.1 v ℓ₀ j hj1 (le_of_lt hj2) x] at hj_val
                have hdisj := hv.2.2.2.2.2.2.1 j 0 (by simp [hj2]) (by simp; omega)
                simp only [List.take_zero, applyWord_nil] at hdisj
                exact hdisj hj_val
            have h0' : P.prob (fun p =>
                (∀ q ∈ S', p.1 q.1 q.2 = target' q) ∧ (∀ b ∈ B, p.2 b = true) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
                applyWord p.1 ((List.ofFn v).take ℓ₀) x = startX ∧ ¬ hitZ p) = 0 := by
              rw [FinProb.prob_eq_expect_indicator]
              simp only [FinProb.expect]
              exact Finset.sum_eq_zero (fun p _ => by
                split_ifs with h
                · exact absurd h (hemp p)
                · ring)
            rw [h0']; positivity
          · refine le_trans (FinProb.prob_mono _ ?_)
              (prob_avoid_branch n d θ h0 h1 S' target' B A_set' hSA' v 0 (by omega) z hstartZ'
                (fun kstar p => safeApplyWord p.1 kstar (List.ofFn v) x)
                (fun kstar A A' _ hA => safeApplyWord_indep A A' kstar hA (List.ofFn v) x))
            intro p ⟨hS', hB', hv, hpx, hnhz⟩
            refine ⟨hS', hB', ?_, ?_, ?_⟩
            · intro i hi1 hi2 hmem
              simp only [List.drop_zero, Nat.sub_zero] at hmem
              by_cases hA : applyWord p.1 ((List.ofFn v).take i) z ∈ A_set
              · exact hnhz ⟨i, hi1, hi2, hA⟩
              · obtain ⟨j, hj1, hj2, hj_eq⟩ := hdiffA _ (Finset.mem_sdiff.mpr ⟨hmem, hA⟩)
                have hj_val := hj_eq p hS'
                rw [← hpx, applyWord_drop_take_eq_take p.1 v ℓ₀ j hj1 (le_of_lt hj2) x] at hj_val
                exact hv.2.2.2.2.2.2.1 j i (by simp [hj2]) (by simp [hi2]) hj_val
            · intro i j _ hi2 _ hj2 hij
              simp only [List.drop_zero, Nat.sub_zero]
              exact hv.2.2.2.2.2.1 i j (by simp [hi2]) (by simp [hj2]) hij
            · simp only [List.drop_zero, Nat.sub_zero]
              rw [← hv.2.2.2.1]
              symm
              apply safeApplyWord_eq_applyWord
              intro r hr heq
              exact hv.2.2.2.2.2.2.1 r (d - 1) hr (by simp; omega) (congrArg Prod.snd heq))
      have hmono_b2 : P.prob (fun p =>
            matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ ¬ hitZ p ∧ hitX p) ≤
          (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ *
            (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
        refine le_trans (FinProb.prob_mono _ ?_) hstep
        intro p ⟨hm, hv, hnhz, ⟨i, hi1, hi2, hiA⟩⟩
        have hpr := hprefX p hm
        refine ⟨hm.1, hm.2, ⟨i, hi1, hi2, ?_⟩, ?_, hv, hpr, hnhz⟩
        · rw [← hpr, applyWord_drop_take_eq_take p.1 v ℓ₀ i (le_of_lt hi1) (le_of_lt hi2) x]
          exact hiA
        · intro a b ha1 ha2 hb1 hb2 hab
          rw [← hpr, applyWord_drop_take_eq_take p.1 v ℓ₀ a ha1 (le_of_lt ha2) x,
            applyWord_drop_take_eq_take p.1 v ℓ₀ b hb1 (le_of_lt hb2) x]
          exact hv.2.2.2.2.1 a b (by simp [ha2]) (by simp [hb2]) hab
      refine le_trans hmono_b2 ?_
      have hle_d : ((d - 1 - ℓ₀ : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      gcongr
    -- B3: `hitZ ∧ hitX`
    have hB3 : P.prob (fun p =>
          matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧ hitZ p ∧ hitX p) ≤
        (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
        (((d - 1 : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ) * (n : ℝ)⁻¹) *
          (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
      have hstep := prob_hit_branch_continuation n d θ h0 h1 S target B A_set hSA
        v 0 (by omega) z hstartZ
        (fun p => isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
          applyWord p.1 ((List.ofFn v).take ℓ₀) x = startX ∧ hitX p)
        (((d - 1 : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ) * (n : ℝ)⁻¹) (by positivity)
        (fun S' target' A_set' hSS' hAA' hSA' _ hnewS hcardA' _ => by
          have hstartX' : (v ⟨ℓ₀, hℓ⟩, startX) ∉ S' := by
            intro hmem
            by_cases hmS : (v ⟨ℓ₀, hℓ⟩, startX) ∈ S
            · exact hstartX hmS
            · rcases hnewS _ (Finset.mem_sdiff.mpr ⟨hmem, hmS⟩) with h1' | h2'
              · exact hz_notA (h1' ▸ Finset.mem_image.mpr ⟨(⟨ℓ₀, by omega⟩ : Fin (2 * d + 1)), Finset.mem_univ _, rfl⟩)
              · exact (Finset.mem_sdiff.mp h2').2
                  (Finset.mem_image.mpr ⟨(⟨ℓ₀, by omega⟩ : Fin (2 * d + 1)), Finset.mem_univ _, rfl⟩)
          have hcont := prob_hit_branch_continuation n d θ h0 h1 S' target' B A_set' hSA'
            v ℓ₀ hℓ startX hstartX' (fun _ => True) 1 zero_le_one
            (fun S'' target'' _ _ _ _ _ _ _ _ => by
              rw [one_mul, ← dfaColorProb_prob_constraints n θ h0 h1 S'' target'' B]
              exact FinProb.prob_mono _ (fun p hp => ⟨hp.1, hp.2.1⟩))
          rw [mul_one] at hcont
          have hmono_c : P.prob (fun p =>
                (∀ q ∈ S', p.1 q.1 q.2 = target' q) ∧ (∀ b ∈ B, p.2 b = true) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
                applyWord p.1 ((List.ofFn v).take ℓ₀) x = startX ∧ hitX p) ≤
              (((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set'.card : ℝ) * (n : ℝ)⁻¹) *
                (((n : ℝ)⁻¹) ^ S'.card * θ ^ B.card) := by
            refine le_trans (FinProb.prob_mono _ ?_) hcont
            intro p ⟨hS', hB', hv, hpx, ⟨i, hi1, hi2, hiA⟩⟩
            refine ⟨hS', hB', ⟨i, hi1, hi2, ?_⟩, ?_, trivial⟩
            · rw [← hpx, applyWord_drop_take_eq_take p.1 v ℓ₀ i (le_of_lt hi1) (le_of_lt hi2) x]
              exact hAA' hiA
            · intro a b ha1 ha2 hb1 hb2 hab
              rw [← hpx, applyWord_drop_take_eq_take p.1 v ℓ₀ a ha1 (le_of_lt ha2) x,
                applyWord_drop_take_eq_take p.1 v ℓ₀ b hb1 (le_of_lt hb2) x]
              exact hv.2.2.2.2.1 a b (by simp [ha2]) (by simp [hb2]) hab
          refine le_trans hmono_c ?_
          have hle_d : ((d - 1 - ℓ₀ : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
          have hle_A : (A_set'.card : ℝ) ≤ ((A_set.card + d : ℕ) : ℝ) := by exact_mod_cast hcardA'
          gcongr)
      simp only [Nat.sub_zero] at hstep
      refine le_trans (FinProb.prob_mono _ ?_) hstep
      intro p ⟨hm, hv, ⟨i, hi1, hi2, hiA⟩, hhx⟩
      refine ⟨hm.1, hm.2, ⟨i, hi1, hi2, ?_⟩, ?_, hv, hprefX p hm, hhx⟩
      · simpa only [List.drop_zero, Nat.sub_zero] using hiA
      · intro a b _ ha2 _ hb2 hab
        simp only [List.drop_zero, Nat.sub_zero]
        exact hv.2.2.2.2.2.1 a b (by simp [ha2]) (by simp [hb2]) hab
    linarith
  -- Sum Part A (at most `2*d + 1` terms) + Part B (at most `n` terms):
  let fz : Fin n → ℝ := fun z =>
    P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
      (z ∈ A_set ∨ (∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ A_set) ∨ hitX p))
  have hZ_split : ∑ z ∈ Zall, fz z = (∑ z ∈ Z_in, fz z) + (∑ z ∈ Z_out, fz z) := by
    rw [← Finset.sum_filter_add_sum_filter_not Zall (fun z => z ∈ A_set)]
  have hsumA : ∑ z ∈ Z_in,
      P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
        (z ∈ A_set ∨ (∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ A_set) ∨ hitX p)) ≤
      (A_set.card : ℝ) * ((n : ℝ)⁻¹ + ((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
        (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
    calc ∑ z ∈ Z_in, _
        ≤ ∑ _z ∈ Z_in, ((n : ℝ)⁻¹ + ((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
            (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := Finset.sum_le_sum hZ_in_pt
      _ = (Z_in.card : ℝ) * (((n : ℝ)⁻¹ + ((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
            (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A_set.card : ℝ) * (((n : ℝ)⁻¹ + ((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
            (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : Z_in.card ≤ A_set.card := Finset.card_le_card (fun z hz => (Finset.mem_filter.mp hz).2)
          exact_mod_cast this
      _ = _ := by ring
  have hsumB : ∑ z ∈ Z_out,
      P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
        (z ∈ A_set ∨ (∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ A_set) ∨ hitX p)) ≤
      (2 * (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ)) +
        (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ)) * (((d - 1 : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ))) *
        (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
    calc ∑ z ∈ Z_out, _
        ≤ ∑ _z ∈ Z_out,
            (2 * (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ +
              (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
                (((d - 1 : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ) * (n : ℝ)⁻¹)) *
              (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := Finset.sum_le_sum hZ_out_pt
      _ = (Z_out.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : Z_out.card ≤ n := by
            calc Z_out.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := by simp [Fintype.card_fin]
          exact_mod_cast this
      _ = _ := by field_simp [ne_of_gt hn_pos]
  -- Combine polynomial coefficients: `≤ 30 * d^4`:
  have hcoeff :
      (A_set.card : ℝ) * (1 + ((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ)) +
      (2 * (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ)) +
        (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ)) * (((d - 1 : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ))) ≤
      30 * (d : ℝ) ^ 4 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hA_eq : (A_set.card : ℝ) = 2 * (d : ℝ) + 1 := by exact_mod_cast hAcard
    have hAd_eq : ((A_set.card + d : ℕ) : ℝ) = 3 * (d : ℝ) + 1 := by
      rw [Nat.cast_add, hA_eq]; ring
    have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have hd1l_le : ((d - 1 - ℓ₀ : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
    have hd2_le : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
      calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
    have hd3_le : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
    have hd4_le : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
    rw [hA_eq, hAd_eq]
    have h1' : (2 * (d : ℝ) + 1) ≤ 3 * (d : ℝ) := by linarith
    have h2' : (3 * (d : ℝ) + 1) ≤ 4 * (d : ℝ) := by linarith
    have hp1 : (2 * (d : ℝ) + 1) * (1 + ((d - 1 - ℓ₀ : ℕ) : ℝ) * (2 * (d : ℝ) + 1)) ≤
        3 * (d : ℝ) + 9 * (d : ℝ) ^ 3 := by
      have h0' : 0 ≤ ((d - 1 - ℓ₀ : ℕ) : ℝ) := by positivity
      have hm1 : ((d - 1 - ℓ₀ : ℕ) : ℝ) * (2 * (d : ℝ) + 1) ≤ 3 * (d : ℝ) ^ 2 := by
        nlinarith only [hd1, hd1l_le, h1', h0']
      nlinarith only [hd1, h1', hm1]
    have hp2 : 2 * (((d - 1 : ℕ) : ℝ) * (2 * (d : ℝ) + 1)) ≤ 6 * (d : ℝ) ^ 2 := by
      have h0' : 0 ≤ ((d - 1 : ℕ) : ℝ) := by positivity
      nlinarith only [hd1, hd1_le, h1', h0']
    have hp3 : (((d - 1 : ℕ) : ℝ) * (2 * (d : ℝ) + 1)) *
        (((d - 1 : ℕ) : ℝ) * (3 * (d : ℝ) + 1)) ≤ 12 * (d : ℝ) ^ 4 := by
      have h0' : 0 ≤ ((d - 1 : ℕ) : ℝ) := by positivity
      have ha : ((d - 1 : ℕ) : ℝ) * (2 * (d : ℝ) + 1) ≤ 3 * (d : ℝ) ^ 2 := by
        nlinarith only [hd1, hd1_le, h1', h0']
      have hb : ((d - 1 : ℕ) : ℝ) * (3 * (d : ℝ) + 1) ≤ 4 * (d : ℝ) ^ 2 := by
        nlinarith only [hd1, hd1_le, h2', h0']
      calc (((d - 1 : ℕ) : ℝ) * (2 * (d : ℝ) + 1)) * (((d - 1 : ℕ) : ℝ) * (3 * (d : ℝ) + 1))
          ≤ (3 * (d : ℝ) ^ 2) * (4 * (d : ℝ) ^ 2) := mul_le_mul ha hb (by positivity) (by positivity)
        _ = 12 * (d : ℝ) ^ 4 := by ring
    linarith only [hp1, hp2, hp3, hd2_le, hd3_le, hd4_le]
  rw [hZ_split, hpm]
  have hsum_eq :
      (A_set.card : ℝ) * ((n : ℝ)⁻¹ + ((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ) * (n : ℝ)⁻¹) *
        (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) +
      (2 * (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ)) +
        (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ)) * (((d - 1 : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ))) *
        (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) =
      ((A_set.card : ℝ) * (1 + ((d - 1 - ℓ₀ : ℕ) : ℝ) * (A_set.card : ℝ)) +
       (2 * (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ)) +
        (((d - 1 : ℕ) : ℝ) * (A_set.card : ℝ)) * (((d - 1 : ℕ) : ℝ) * ((A_set.card + d : ℕ) : ℝ)))) *
        (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by ring
  calc (∑ z ∈ Z_in, _) + (∑ z ∈ Z_out, _)
      ≤ _ := add_le_add hsumA hsumB
    _ = _ := hsum_eq
    _ ≤ 30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * (((n : ℝ)⁻¹) ^ S.card * θ ^ B.card) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hcoeff (by positivity)

private noncomputable def firstDiffIdx {d : ℕ} (u v : Fin d → Bool) (huv : u ≠ v) : ℕ :=
  open Classical in
  Nat.find (show ∃ i : ℕ, ∃ hi : i < d, u ⟨i, hi⟩ ≠ v ⟨i, hi⟩ by
    by_contra hall
    push Not at hall
    exact huv (funext (fun i => hall i.1 i.2)))

private lemma firstDiffIdx_lt {d : ℕ} {u v : Fin d → Bool} (huv : u ≠ v) :
    firstDiffIdx u v huv < d := by
  classical
  exact (Nat.find_spec (show ∃ i : ℕ, ∃ hi : i < d, u ⟨i, hi⟩ ≠ v ⟨i, hi⟩ by
    by_contra hall; push Not at hall; exact huv (funext (fun i => hall i.1 i.2)))).1

private lemma firstDiffIdx_ne {d : ℕ} {u v : Fin d → Bool} (huv : u ≠ v) :
    u ⟨firstDiffIdx u v huv, firstDiffIdx_lt huv⟩ ≠
      v ⟨firstDiffIdx u v huv, firstDiffIdx_lt huv⟩ := by
  classical
  exact (Nat.find_spec (show ∃ i : ℕ, ∃ hi : i < d, u ⟨i, hi⟩ ≠ v ⟨i, hi⟩ by
    by_contra hall; push Not at hall; exact huv (funext (fun i => hall i.1 i.2)))).2

private lemma firstDiffIdx_agree {d : ℕ} {u v : Fin d → Bool} (huv : u ≠ v)
    (i : ℕ) (hi : i < firstDiffIdx u v huv) :
    u ⟨i, lt_trans hi (firstDiffIdx_lt huv)⟩ = v ⟨i, lt_trans hi (firstDiffIdx_lt huv)⟩ := by
  classical
  have hmin := Nat.find_min (show ∃ j : ℕ, ∃ hj : j < d, u ⟨j, hj⟩ ≠ v ⟨j, hj⟩ by
    by_contra hall; push Not at hall; exact huv (funext (fun j => hall j.1 j.2))) hi
  push Not at hmin
  exact hmin (lt_trans hi (firstDiffIdx_lt huv))

private lemma sum_pow_count_true (c : ℝ) (m : ℕ) :
    ∑ u : Fin m → Bool, c ^ (Finset.univ.filter (fun i : Fin m => u i = true)).card =
      (1 + c) ^ m := by
  have hterm : ∀ u : Fin m → Bool,
      c ^ (Finset.univ.filter (fun i : Fin m => u i = true)).card =
        ∏ i : Fin m, (if u i then c else 1) := by
    intro u
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then c else (1 : ℝ))]
  simp [add_comm]

private lemma sum_diff_word_weights (d : ℕ) (hd : 1 ≤ d) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
      θ ^ (2 * (List.ofFn u).count true +
        (Finset.univ.filter (fun j : Fin d =>
          j.1 < (if h : u ≠ v then firstDiffIdx u v h else 0) ∧ v j = true)).card +
        2 * (Finset.univ.filter (fun j : Fin d =>
          (if h : u ≠ v then firstDiffIdx u v h else 0) ≤ j.1 ∧ v j = true)).card) ≤
      (2 / (2 + θ ^ 2 - θ)) * (1 + θ ^ 2) ^ (2 * d) := by
  classical
  -- Rewrite as a sum over `ℓ₀ : Fin d` of fibers `{ (u, v) | u ≠ v ∧ firstDiffIdx u v = ℓ₀ }`:
  let S_all : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
    Finset.univ.filter (fun uv => uv.1 ≠ uv.2)
  let weight : (Fin d → Bool) × (Fin d → Bool) → ℝ := fun uv =>
    θ ^ (2 * (List.ofFn uv.1).count true +
      (Finset.univ.filter (fun j : Fin d =>
        j.1 < (if h : uv.1 ≠ uv.2 then firstDiffIdx uv.1 uv.2 h else 0) ∧ uv.2 j = true)).card +
      2 * (Finset.univ.filter (fun j : Fin d =>
        (if h : uv.1 ≠ uv.2 then firstDiffIdx uv.1 uv.2 h else 0) ≤ j.1 ∧ uv.2 j = true)).card)
  have hdouble :
      (∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u), weight (u, v)) =
        ∑ uv ∈ S_all, weight uv := by
    rw [show S_all = Finset.univ.biUnion (fun u : Fin d → Bool =>
        (Finset.univ.filter (fun v => v ≠ u)).map
          ⟨fun v => (u, v), fun a b h => congrArg Prod.snd h⟩) by
      ext ⟨u, v⟩
      simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hne; exact ⟨u, v, hne.symm, rfl⟩
      · rintro ⟨u', v', hne, heq⟩; cases heq; exact hne.symm]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_map]; rfl
    · intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro uv h1' h2'
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at h1' h2'
      obtain ⟨_, _, rfl⟩ := h1'
      obtain ⟨_, _, h2eq⟩ := h2'
      exact hne (congrArg Prod.fst h2eq).symm
  -- Partition `S_all` by `ℓ₀ : Fin d`:
  let fiber : Fin d → Finset ((Fin d → Bool) × (Fin d → Bool)) := fun ℓ₀ =>
    S_all.filter (fun uv => (if h : uv.1 ≠ uv.2 then firstDiffIdx uv.1 uv.2 h else 0) = ℓ₀.1)
  have hpart : ∑ uv ∈ S_all, weight uv = ∑ ℓ₀ : Fin d, ∑ uv ∈ fiber ℓ₀, weight uv := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext uv
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
      constructor
      · intro huv
        have hne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
        exact ⟨⟨firstDiffIdx uv.1 uv.2 hne, firstDiffIdx_lt hne⟩, huv, by simp [hne]⟩
      · rintro ⟨_, huv, _⟩; exact huv
    · intro l1 _ l2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro uv h1' h2'
      have e1 := (Finset.mem_filter.mp h1').2
      have e2 := (Finset.mem_filter.mp h2').2
      exact hne (Fin.ext (e1.symm.trans e2))
  -- Compute each fiber sum `∑ uv ∈ fiber ℓ₀, weight uv = 2 * θ² * (1 + θ³)^ℓ₀ * (1 + θ²)^(2*(d-1-ℓ₀))`:
  have hfiber : ∀ ℓ₀ : Fin d,
      ∑ uv ∈ fiber ℓ₀, weight uv =
        2 * θ ^ 2 * (1 + θ ^ 3) ^ ℓ₀.1 * ((1 + θ ^ 2) ^ 2) ^ (d - 1 - ℓ₀.1) := by
    intro ℓ₀
    set m := d - 1 - ℓ₀.1
    -- Bijection between `fiber ℓ₀` and `(Fin ℓ₀.1 → Bool) × Bool × (Fin m → Bool) × (Fin m → Bool)`:
    let toTuple : ((Fin d → Bool) × (Fin d → Bool)) →
        (Fin ℓ₀.1 → Bool) × Bool × (Fin m → Bool) × (Fin m → Bool) := fun uv =>
      (fun i => uv.1 ⟨i.1, by omega⟩,
       uv.1 ℓ₀,
       fun j => uv.1 ⟨ℓ₀.1 + 1 + j.1, by omega⟩,
       fun j => uv.2 ⟨ℓ₀.1 + 1 + j.1, by omega⟩)
    let fromTuple : (Fin ℓ₀.1 → Bool) × Bool × (Fin m → Bool) × (Fin m → Bool) →
        (Fin d → Bool) × (Fin d → Bool) := fun t =>
      (fun i => if h1' : i.1 < ℓ₀.1 then t.1 ⟨i.1, h1'⟩
                else if h2' : i.1 = ℓ₀.1 then t.2.1
                else t.2.2.1 ⟨i.1 - (ℓ₀.1 + 1), by omega⟩,
       fun i => if h1' : i.1 < ℓ₀.1 then t.1 ⟨i.1, h1'⟩
                else if h2' : i.1 = ℓ₀.1 then !t.2.1
                else t.2.2.2 ⟨i.1 - (ℓ₀.1 + 1), by omega⟩)
    have hbij : ∑ uv ∈ fiber ℓ₀, weight uv =
        ∑ t : (Fin ℓ₀.1 → Bool) × Bool × (Fin m → Bool) × (Fin m → Bool),
          θ ^ 2 *
            (θ ^ 3) ^ (Finset.univ.filter (fun i : Fin ℓ₀.1 => t.1 i = true)).card *
            (θ ^ 2) ^ (Finset.univ.filter (fun j : Fin m => t.2.2.1 j = true)).card *
            (θ ^ 2) ^ (Finset.univ.filter (fun j : Fin m => t.2.2.2 j = true)).card := by
      refine Finset.sum_bij (fun uv _ => toTuple uv) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro uv1 huv1 uv2 huv2 heq
        have hne1 : uv1.1 ≠ uv1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp huv1).1).2
        have hne2 : uv2.1 ≠ uv2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp huv2).1).2
        have hl1 : firstDiffIdx uv1.1 uv1.2 hne1 = ℓ₀.1 := by
          simpa [hne1] using (Finset.mem_filter.mp huv1).2
        have hl2 : firstDiffIdx uv2.1 uv2.2 hne2 = ℓ₀.1 := by
          simpa [hne2] using (Finset.mem_filter.mp huv2).2
        have hp : (toTuple uv1).1 = (toTuple uv2).1 := congrArg Prod.fst heq
        have hc : (toTuple uv1).2.1 = (toTuple uv2).2.1 := congrArg (fun x => x.2.1) heq
        have hu' : (toTuple uv1).2.2.1 = (toTuple uv2).2.2.1 := congrArg (fun x => x.2.2.1) heq
        have hv' : (toTuple uv1).2.2.2 = (toTuple uv2).2.2.2 := congrArg (fun x => x.2.2.2) heq
        apply Prod.ext
        · funext i
          by_cases hlt : i.1 < ℓ₀.1
          · exact congrFun hp ⟨i.1, hlt⟩
          · by_cases heq0 : i.1 = ℓ₀.1
            · have hi : i = ℓ₀ := Fin.ext heq0
              rw [hi]; exact hc
            · have h := congrFun hu' ⟨i.1 - (ℓ₀.1 + 1), by omega⟩
              simpa [toTuple, show ℓ₀.1 + 1 + (i.1 - (ℓ₀.1 + 1)) = i.1 by omega] using h
        · funext i
          by_cases hlt : i.1 < ℓ₀.1
          · have ha1 := firstDiffIdx_agree hne1 i.1 (by omega)
            have ha2 := firstDiffIdx_agree hne2 i.1 (by omega)
            have hp_i := congrFun hp ⟨i.1, hlt⟩
            dsimp [toTuple] at hp_i
            rw [← ha1, ← ha2]; exact hp_i
          · by_cases heq0 : i.1 = ℓ₀.1
            · have hi : i = ℓ₀ := Fin.ext heq0
              rw [hi]
              have hd1 := firstDiffIdx_ne hne1
              have hd2 := firstDiffIdx_ne hne2
              have hidx1 : (⟨firstDiffIdx uv1.1 uv1.2 hne1, firstDiffIdx_lt hne1⟩ : Fin d) = ℓ₀ :=
                Fin.ext hl1
              have hidx2 : (⟨firstDiffIdx uv2.1 uv2.2 hne2, firstDiffIdx_lt hne2⟩ : Fin d) = ℓ₀ :=
                Fin.ext hl2
              rw [hidx1] at hd1; rw [hidx2] at hd2
              dsimp [toTuple] at hc
              cases h1a : uv1.1 ℓ₀ <;> cases h1b : uv1.2 ℓ₀ <;>
                cases h2a : uv2.1 ℓ₀ <;> cases h2b : uv2.2 ℓ₀ <;> simp_all
            · have h := congrFun hv' ⟨i.1 - (ℓ₀.1 + 1), by omega⟩
              simpa [toTuple, show ℓ₀.1 + 1 + (i.1 - (ℓ₀.1 + 1)) = i.1 by omega] using h
      · intro t _
        refine ⟨fromTuple t, ?_, ?_⟩
        · have hne : (fromTuple t).1 ≠ (fromTuple t).2 := by
            intro heq
            have h := congrFun heq ℓ₀
            simp [fromTuple] at h
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
          rw [dif_pos hne]
          have hle : firstDiffIdx (fromTuple t).1 (fromTuple t).2 hne ≤ ℓ₀.1 := by
            apply Nat.find_min'
            refine ⟨ℓ₀.2, ?_⟩
            simp only [fromTuple, lt_irrefl, ↓reduceDIte]
            cases t.2.1 <;> decide
          have hge : ℓ₀.1 ≤ firstDiffIdx (fromTuple t).1 (fromTuple t).2 hne := by
            by_contra hlt
            push Not at hlt
            have hne_i := firstDiffIdx_ne hne
            simp only [fromTuple, hlt, ↓reduceDIte] at hne_i
            exact hne_i rfl
          omega
        · apply Prod.ext
          · funext i; simp [toTuple, fromTuple, i.2]
          · apply Prod.ext
            · simp [toTuple, fromTuple]
            · apply Prod.ext
              · funext j; simp [toTuple, fromTuple, show ¬ (ℓ₀.1 + 1 + j.1 < ℓ₀.1) by omega,
                  show ℓ₀.1 + 1 + j.1 ≠ ℓ₀.1 by omega]
              · funext j; simp [toTuple, fromTuple, show ¬ (ℓ₀.1 + 1 + j.1 < ℓ₀.1) by omega,
                  show ℓ₀.1 + 1 + j.1 ≠ ℓ₀.1 by omega]
      · intro uv huv
        have hne : uv.1 ≠ uv.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).2
        have hl : firstDiffIdx uv.1 uv.2 hne = ℓ₀.1 := by
          simpa [hne] using (Finset.mem_filter.mp huv).2
        have hdiff_l0 : uv.1 ℓ₀ ≠ uv.2 ℓ₀ := by
          have := firstDiffIdx_ne hne
          have hidx : (⟨firstDiffIdx uv.1 uv.2 hne, firstDiffIdx_lt hne⟩ : Fin d) = ℓ₀ := Fin.ext hl
          rwa [hidx] at this
        have hcount_u : (List.ofFn uv.1).count true =
            (Finset.univ.filter (fun i : Fin ℓ₀.1 => uv.1 ⟨i.1, by omega⟩ = true)).card +
            (if uv.1 ℓ₀ = true then 1 else 0) +
            (Finset.univ.filter (fun j : Fin m => uv.1 ⟨ℓ₀.1 + 1 + j.1, by omega⟩ = true)).card := by
          rw [count_ofFn_eq_card_filter]
          have hsplit : (Finset.univ.filter (fun i : Fin d => uv.1 i = true)).card =
              (Finset.univ.filter (fun i : Fin d => i.1 < ℓ₀.1 ∧ uv.1 i = true)).card +
              (Finset.univ.filter (fun i : Fin d => i.1 = ℓ₀.1 ∧ uv.1 i = true)).card +
              (Finset.univ.filter (fun i : Fin d => ℓ₀.1 < i.1 ∧ uv.1 i = true)).card := by
            have hd1 : Disjoint
                (Finset.univ.filter (fun i : Fin d => i.1 < ℓ₀.1 ∧ uv.1 i = true))
                (Finset.univ.filter (fun i : Fin d => i.1 = ℓ₀.1 ∧ uv.1 i = true)) := by
              rw [Finset.disjoint_filter]; intro i _ h1' h2'; omega
            have hd2 : Disjoint
                ((Finset.univ.filter (fun i : Fin d => i.1 < ℓ₀.1 ∧ uv.1 i = true)) ∪
                 (Finset.univ.filter (fun i : Fin d => i.1 = ℓ₀.1 ∧ uv.1 i = true)))
                (Finset.univ.filter (fun i : Fin d => ℓ₀.1 < i.1 ∧ uv.1 i = true)) := by
              rw [Finset.disjoint_left]; intro i h1' h2'
              have hgt := (Finset.mem_filter.mp h2').2.1
              rcases Finset.mem_union.mp h1' with ha | hb
              · have := (Finset.mem_filter.mp ha).2.1; omega
              · have := (Finset.mem_filter.mp hb).2.1; omega
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            constructor
            · intro hi
              rcases lt_trichotomy i.1 ℓ₀.1 with hlt | heq | hgt
              · exact Or.inl (Or.inl ⟨hlt, hi⟩)
              · exact Or.inl (Or.inr ⟨heq, hi⟩)
              · exact Or.inr ⟨hgt, hi⟩
            · rintro ((⟨_, hi⟩ | ⟨_, hi⟩) | ⟨_, hi⟩) <;> exact hi
          rw [hsplit]
          have h1c : (Finset.univ.filter (fun i : Fin d => i.1 < ℓ₀.1 ∧ uv.1 i = true)).card =
              (Finset.univ.filter (fun i : Fin ℓ₀.1 => uv.1 ⟨i.1, by omega⟩ = true)).card := by
            refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
            · intro i hi
              have hmem := (Finset.mem_filter.mp hi).2.2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hmem⟩
            · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
            · intro i hi
              have hl_lt := ℓ₀.2
              exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2, (Finset.mem_filter.mp hi).2⟩, rfl⟩
          have h2c : (Finset.univ.filter (fun i : Fin d => i.1 = ℓ₀.1 ∧ uv.1 i = true)).card =
              if uv.1 ℓ₀ = true then 1 else 0 := by
            by_cases hval : uv.1 ℓ₀ = true
            · rw [if_pos hval]
              rw [show Finset.univ.filter (fun i : Fin d => i.1 = ℓ₀.1 ∧ uv.1 i = true) = {ℓ₀} by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · intro ⟨hi, _⟩; exact Fin.ext hi
                · rintro rfl; exact ⟨rfl, hval⟩]
              simp
            · rw [if_neg hval]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _ ⟨hi, htr⟩
              have : i = ℓ₀ := Fin.ext hi
              rw [this] at htr; exact hval htr
          have h3c : (Finset.univ.filter (fun i : Fin d => ℓ₀.1 < i.1 ∧ uv.1 i = true)).card =
              (Finset.univ.filter (fun j : Fin m => uv.1 ⟨ℓ₀.1 + 1 + j.1, by omega⟩ = true)).card := by
            refine Finset.card_bij (fun i hi => ⟨i.1 - (ℓ₀.1 + 1), by have := i.2; have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
            · intro i hi
              have hi' := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hidx : (⟨ℓ₀.1 + 1 + (i.1 - (ℓ₀.1 + 1)), by have := i.2; omega⟩ : Fin d) = i :=
                Fin.ext (by dsimp; omega)
              rw [hidx]; exact hi'.2
            · intro a ha b hb h
              have ha1 := (Finset.mem_filter.mp ha).2.1
              have hb1 := (Finset.mem_filter.mp hb).2.1
              have hv := congrArg Fin.val h; dsimp at hv
              exact Fin.ext (by omega)
            · intro j hj
              refine ⟨⟨ℓ₀.1 + 1 + j.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩, ?_⟩
              exact Fin.ext (by dsimp; omega)
          rw [h1c, h2c, h3c]
        have hcount_v_lt : (Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀.1 ∧ uv.2 j = true)).card =
            (Finset.univ.filter (fun i : Fin ℓ₀.1 => uv.1 ⟨i.1, by omega⟩ = true)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
          · intro j hj
            have ⟨hlt, htr⟩ := (Finset.mem_filter.mp hj).2
            have hag := firstDiffIdx_agree hne j.1 (by omega)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hj_eq : (⟨j.1, by omega⟩ : Fin d) = j := Fin.ext rfl
            rw [hag, hj_eq]; exact htr
          · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
          · intro i hi
            have hag := firstDiffIdx_agree hne i.1 (by omega)
            refine ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2, ?_⟩, rfl⟩
            have htr := (Finset.mem_filter.mp hi).2
            rw [← hag]; exact htr
        have hcount_v_ge : (Finset.univ.filter (fun j : Fin d => ℓ₀.1 ≤ j.1 ∧ uv.2 j = true)).card =
            (if uv.2 ℓ₀ = true then 1 else 0) +
            (Finset.univ.filter (fun j : Fin m => uv.2 ⟨ℓ₀.1 + 1 + j.1, by omega⟩ = true)).card := by
          have hdisj : Disjoint
              (Finset.univ.filter (fun j : Fin d => j.1 = ℓ₀.1 ∧ uv.2 j = true))
              (Finset.univ.filter (fun j : Fin d => ℓ₀.1 < j.1 ∧ uv.2 j = true)) := by
            rw [Finset.disjoint_filter]; intro j _ h1' h2'; omega
          have hunion : Finset.univ.filter (fun j : Fin d => ℓ₀.1 ≤ j.1 ∧ uv.2 j = true) =
              (Finset.univ.filter (fun j : Fin d => j.1 = ℓ₀.1 ∧ uv.2 j = true)) ∪
              (Finset.univ.filter (fun j : Fin d => ℓ₀.1 < j.1 ∧ uv.2 j = true)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            constructor
            · intro ⟨hge, hv⟩
              rcases eq_or_lt_of_le hge with heq | hlt
              · exact Or.inl ⟨heq.symm, hv⟩
              · exact Or.inr ⟨hlt, hv⟩
            · rintro (⟨heq, hv⟩ | ⟨hlt, hv⟩)
              · exact ⟨by omega, hv⟩
              · exact ⟨by omega, hv⟩
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          congr 1
          · by_cases hval : uv.2 ℓ₀ = true
            · rw [if_pos hval]
              rw [show Finset.univ.filter (fun i : Fin d => i.1 = ℓ₀.1 ∧ uv.2 i = true) = {ℓ₀} by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · intro ⟨hi, _⟩; exact Fin.ext hi
                · rintro rfl; exact ⟨rfl, hval⟩]
              simp
            · rw [if_neg hval]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _ ⟨hi, htr⟩
              have : i = ℓ₀ := Fin.ext hi
              rw [this] at htr; exact hval htr
          · refine Finset.card_bij (fun i hi => ⟨i.1 - (ℓ₀.1 + 1), by have := i.2; have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
            · intro i hi
              have hi' := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hidx : (⟨ℓ₀.1 + 1 + (i.1 - (ℓ₀.1 + 1)), by have := i.2; omega⟩ : Fin d) = i :=
                Fin.ext (by dsimp; omega)
              rw [hidx]; exact hi'.2
            · intro a ha b hb h
              have ha1 := (Finset.mem_filter.mp ha).2.1
              have hb1 := (Finset.mem_filter.mp hb).2.1
              have hv := congrArg Fin.val h; dsimp at hv
              exact Fin.ext (by omega)
            · intro j hj
              refine ⟨⟨ℓ₀.1 + 1 + j.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩, ?_⟩
              exact Fin.ext (by dsimp; omega)
        have hbit : (if uv.1 ℓ₀ = true then 1 else 0) + (if uv.2 ℓ₀ = true then 1 else 0) = 1 := by
          cases h1a : uv.1 ℓ₀ <;> cases h1b : uv.2 ℓ₀ <;> simp_all
        have hw_eq : weight uv =
            θ ^ (2 * (List.ofFn uv.1).count true +
              (Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀.1 ∧ uv.2 j = true)).card +
              2 * (Finset.univ.filter (fun j : Fin d => ℓ₀.1 ≤ j.1 ∧ uv.2 j = true)).card) := by
          dsimp only [weight]
          congr 1
          have h1 : Finset.univ.filter (fun j : Fin d =>
              j.1 < (if h : uv.1 ≠ uv.2 then firstDiffIdx uv.1 uv.2 h else 0) ∧ uv.2 j = true) =
              Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀.1 ∧ uv.2 j = true) := by
            ext j; simp [hne, hl]
          have h2 : Finset.univ.filter (fun j : Fin d =>
              (if h : uv.1 ≠ uv.2 then firstDiffIdx uv.1 uv.2 h else 0) ≤ j.1 ∧ uv.2 j = true) =
              Finset.univ.filter (fun j : Fin d => ℓ₀.1 ≤ j.1 ∧ uv.2 j = true) := by
            ext j; simp [hne, hl]
          rw [h1, h2]
        rw [hw_eq, hcount_u, hcount_v_lt, hcount_v_ge]
        dsimp only [toTuple]
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
    rw [hbij]
    -- Factor the 4-fold sum over `(p, c, u', v')`:
    simp only [Fintype.sum_prod_type]
    have hfactor :
        ∑ p : Fin ℓ₀.1 → Bool, ∑ _c : Bool, ∑ u' : Fin m → Bool, ∑ v' : Fin m → Bool,
          θ ^ 2 *
            (θ ^ 3) ^ (Finset.univ.filter (fun i : Fin ℓ₀.1 => p i = true)).card *
            (θ ^ 2) ^ (Finset.univ.filter (fun j : Fin m => u' j = true)).card *
            (θ ^ 2) ^ (Finset.univ.filter (fun j : Fin m => v' j = true)).card =
        2 * θ ^ 2 *
          (∑ p : Fin ℓ₀.1 → Bool, (θ ^ 3) ^ (Finset.univ.filter (fun i : Fin ℓ₀.1 => p i = true)).card) *
          ((∑ u' : Fin m → Bool, (θ ^ 2) ^ (Finset.univ.filter (fun j : Fin m => u' j = true)).card) *
           (∑ v' : Fin m → Bool, (θ ^ 2) ^ (Finset.univ.filter (fun j : Fin m => v' j = true)).card)) := by
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat, ← Finset.sum_mul]
      ring
    trans (2 * θ ^ 2 *
        (∑ p : Fin ℓ₀.1 → Bool, (θ ^ 3) ^ (Finset.univ.filter (fun i : Fin ℓ₀.1 => p i = true)).card) *
        ((∑ u' : Fin m → Bool, (θ ^ 2) ^ (Finset.univ.filter (fun j : Fin m => u' j = true)).card) *
         (∑ v' : Fin m → Bool, (θ ^ 2) ^ (Finset.univ.filter (fun j : Fin m => v' j = true)).card)))
    · exact hfactor
    · rw [sum_pow_count_true, sum_pow_count_true]
      have hsq_m : (1 + θ ^ 2) ^ m * (1 + θ ^ 2) ^ m = ((1 + θ ^ 2) ^ 2) ^ m := by
        rw [← mul_pow, ← sq]
      rw [hsq_m]
  rw [hdouble, hpart]
  simp_rw [hfiber]
  -- Telescoping sum: `(b - a) * ∑_{ℓ=0}^{d-1} a^ℓ * b^(d - 1 - ℓ) = b^d - a^d ≤ b^d`
  set a : ℝ := 1 + θ ^ 3
  set b : ℝ := (1 + θ ^ 2) ^ 2
  have htele : (b - a) * ∑ ℓ₀ : Fin d, a ^ ℓ₀.1 * b ^ (d - 1 - ℓ₀.1) = b ^ d - a ^ d := by
    rw [Fin.sum_univ_eq_sum_range (fun k => a ^ k * b ^ (d - 1 - k))]
    have hgen : ∀ k : ℕ, 1 ≤ k →
        (b - a) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) = b ^ k - a ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ r ih =>
        by_cases hr : r = 0
        · subst hr; simp
        · rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
          have hshift : ∑ i ∈ Finset.range r, a ^ i * b ^ (r - i) =
              b * ∑ i ∈ Finset.range r, a ^ i * b ^ (r - 1 - i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            have hilt : i < r := Finset.mem_range.mp hi
            rw [show r - i = (r - 1 - i) + 1 by omega, pow_succ]
            ring
          rw [hshift, mul_add]
          have ih' := ih (by omega)
          calc (b - a) * (b * ∑ i ∈ Finset.range r, a ^ i * b ^ (r - 1 - i)) + (b - a) * a ^ r
              = b * ((b - a) * ∑ i ∈ Finset.range r, a ^ i * b ^ (r - 1 - i)) + (b - a) * a ^ r := by ring
            _ = b * (b ^ r - a ^ r) + (b - a) * a ^ r := by rw [ih']
            _ = b ^ (r + 1) - a ^ (r + 1) := by ring
    exact hgen d hd
  have hba : b - a = θ ^ 2 * (2 + θ ^ 2 - θ) := by unfold a b; ring
  have hdenom_pos : 0 < 2 + θ ^ 2 - θ := by nlinarith
  have ha_nonneg : 0 ≤ a ^ d := by unfold a; positivity
  have hsum_pull :
      ∑ ℓ₀ : Fin d, 2 * θ ^ 2 * a ^ ℓ₀.1 * b ^ (d - 1 - ℓ₀.1) =
        2 * θ ^ 2 * ∑ ℓ₀ : Fin d, a ^ ℓ₀.1 * b ^ (d - 1 - ℓ₀.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ℓ₀ _; ring
  rw [hsum_pull, div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
  calc (2 * θ ^ 2 * ∑ ℓ₀ : Fin d, a ^ ℓ₀.1 * b ^ (d - 1 - ℓ₀.1)) * (2 + θ ^ 2 - θ)
      = 2 * ((b - a) * ∑ ℓ₀ : Fin d, a ^ ℓ₀.1 * b ^ (d - 1 - ℓ₀.1)) := by rw [hba]; ring
    _ = 2 * (b ^ d - a ^ d) := by rw [htele]
    _ ≤ 2 * b ^ d := by linarith
    _ = 2 * (1 + θ ^ 2) ^ (2 * d) := by unfold b; rw [← pow_mul]

/-- Lemma 4.1(3) at `θ = 3/4`: for `n ≥ N₀` and `1 ≤ d ≤ 0.30 log₂ n`,
`E[uncappedQ A χ d] ≤ 5 * n * β_*^{2d}`. -/
private lemma expect_uncappedQ_thetaBlue (n d : ℕ) [NeZero n] (hn : N0 ≤ n)
    (hd1 : 1 ≤ d) (hd2 : (d : ℝ) ≤ (3 / 10 : ℝ) * log2Real n) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).expect
      (fun p => uncappedQ p.1 p.2 d) ≤
      5 * (n : ℝ) * betaStar ^ (2 * d) := by
  classical
  set θ := thetaBlue
  have h0 : 0 ≤ θ := by norm_num [θ, thetaBlue]
  have h1 : θ ≤ 1 := by norm_num [θ, thetaBlue]
  set P := dfaColorProb n θ h0 h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos_real hn
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hbeta_eq : 1 + θ ^ 2 = betaStar := by norm_num [θ, thetaBlue, betaStar]
  have hbeta_nonneg : 0 ≤ betaStar := by norm_num [betaStar]
  -- Helper: `P(I_{x,y,u}) ≤ n⁻¹ * θ^{2 #_b(u)}` for `x ≠ y`:
  have hprob_u_le : ∀ (x y : Fin n) (hxy : x ≠ y) (u : Fin d → Bool),
      P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) ≤
        (n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true) := by
    intro x y hxy u
    rw [prob_isSimpleBlueMerge_eq n d hd1 θ h0 h1 hxy u]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hdesc : ((n - 2).descFactorial (2 * d - 1) : ℝ) ≤ (n : ℝ) ^ (2 * d - 1) := by
      calc ((n - 2).descFactorial (2 * d - 1) : ℝ)
          ≤ ((n - 2 : ℕ) : ℝ) ^ (2 * d - 1) := descFactorial_le_pow (n - 2) (2 * d - 1)
        _ ≤ (n : ℝ) ^ (2 * d - 1) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le n 2) _
    have hpow : ((n : ℝ)⁻¹) ^ (2 * d) = ((n : ℝ) ^ (2 * d - 1))⁻¹ * (n : ℝ)⁻¹ := by
      calc ((n : ℝ)⁻¹) ^ (2 * d) = ((n : ℝ)⁻¹) ^ ((2 * d - 1) + 1) := by congr 1; omega
        _ = ((n : ℝ)⁻¹) ^ (2 * d - 1) * (n : ℝ)⁻¹ := pow_succ _ _
        _ = ((n : ℝ) ^ (2 * d - 1))⁻¹ * (n : ℝ)⁻¹ := by rw [inv_pow]
    rw [hpow, ← mul_assoc]
    have hle1 : ((n - 2).descFactorial (2 * d - 1) : ℝ) * ((n : ℝ) ^ (2 * d - 1))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact hdesc
    nlinarith only [hle1, inv_nonneg.mpr (le_of_lt hn_pos)]
  -- Expand `uncappedQ p = ∑ x, ∑ y ≠ x, ∑ z ≠ x, ∑ u, ∑ v, 1_{I_{x,y,u} ∧ I_{x,z,v}}`:
  have hexpand : P.expect (fun p => uncappedQ p.1 p.2 d) =
      ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => y ≠ x),
        ∑ z ∈ Finset.univ.filter (fun z => z ≠ x),
          ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
            P.prob (fun p =>
              isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
              isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) := by
    have hpt : ∀ p : BinaryDFA n × (Fin n → Bool),
        uncappedQ p.1 p.2 d =
          ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => y ≠ x),
            ∑ z ∈ Finset.univ.filter (fun z => z ≠ x),
              ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
                if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                   isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) then (1 : ℝ) else 0 := by
      intro p
      unfold uncappedQ
      apply Finset.sum_congr rfl
      intro x _
      have hdeg : (uncappedDeg p.1 p.2 d x : ℝ) =
          ∑ y ∈ Finset.univ.filter (fun y => y ≠ x), ∑ u : Fin d → Bool,
            if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) then (1 : ℝ) else 0 := by
        unfold uncappedDeg
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro u _; split_ifs <;> simp
      rw [hdeg, sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp_all
    simp_rw [hpt]
    rw [FinProb.expect_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [FinProb.expect_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [FinProb.expect_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [FinProb.expect_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [FinProb.expect_sum]
    apply Finset.sum_congr rfl; intro v _
    convert (FinProb.prob_eq_expect_indicator P _).symm
  -- Split for each fixed `(x, y)` with `y ≠ x`:
  -- `z = y, v = u` + `z = y, v ≠ u` + `z ≠ y, v = u` + `z ≠ y, v ≠ u`
  have hxy_bound : ∀ (x : Fin n), ∀ y ∈ Finset.univ.filter (fun y => y ≠ x),
      ∑ z ∈ Finset.univ.filter (fun z => z ≠ x),
        ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
          P.prob (fun p =>
            isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
            isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) ≤
      (1 + (d : ℝ) ^ 2) * (n : ℝ)⁻¹ * betaStar ^ d +
      (2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) * (n : ℝ)⁻¹ * betaStar ^ d +
      (32 / 29 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ (2 * d) +
      30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * (2 : ℝ) ^ d * (n : ℝ)⁻¹ * betaStar ^ d := by
    intro x y hy
    have hxy : x ≠ y := (Finset.mem_filter.mp hy).2.symm
    -- Separate `z = y` and `z ≠ y`:
    rw [← Finset.add_sum_erase _ _ hy]
    have herase_eq : (Finset.univ.filter (fun z : Fin n => z ≠ x)).erase y =
        Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y) := by
      ext z; simp [and_comm]
    rw [herase_eq]
    -- Part 1 (`z = y`): split `v = u` vs `v ≠ u`:
    have hz_eq_y :
        ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
          P.prob (fun p =>
            isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
            isSimpleBlueMerge p.1 p.2 x y (List.ofFn v)) ≤
        (n : ℝ)⁻¹ * betaStar ^ d +
        (2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) * (n : ℝ)⁻¹ * betaStar ^ d := by
      have hinner : ∀ u : Fin d → Bool,
          ∑ v : Fin d → Bool,
            P.prob (fun p =>
              isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
              isSimpleBlueMerge p.1 p.2 x y (List.ofFn v)) ≤
          P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
            (1 + (2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
        intro u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hdiag : P.prob (fun p =>
            isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
            isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) =
            P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) := by
          congr 1; ext p; simp
        have hoff : ∑ v ∈ Finset.univ.erase u,
            P.prob (fun p =>
              isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
              isSimpleBlueMerge p.1 p.2 x y (List.ofFn v)) ≤
            (2 : ℝ) ^ d * (P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
              ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
          calc ∑ v ∈ Finset.univ.erase u, _
              ≤ ∑ _v ∈ Finset.univ.erase u,
                  P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
                    ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) :=
                Finset.sum_le_sum (fun v hv =>
                  prob_double_witness n d hd1 θ h0 h1 hxy (Finset.ne_of_mem_erase hv).symm)
            _ = ((Finset.univ.erase u).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 : ℝ) ^ d * _ := by
                apply mul_le_mul_of_nonneg_right _ (mul_nonneg (FinProb.prob_nonneg _ _) (by positivity))
                have : (Finset.univ.erase u).card ≤ 2 ^ d := by
                  calc (Finset.univ.erase u).card ≤ (Finset.univ : Finset (Fin d → Bool)).card :=
                        Finset.card_le_univ _
                    _ = 2 ^ d := by simp [Fintype.card_bool, Fintype.card_fin]
                exact_mod_cast this
        rw [hdiag]; linarith only [hoff]
      have hsum_u : ∑ u : Fin d → Bool,
          P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) ≤
          (n : ℝ)⁻¹ * betaStar ^ d := by
        calc ∑ u : Fin d → Bool, P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u))
            ≤ ∑ u : Fin d → Bool, (n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true) :=
              Finset.sum_le_sum (fun u _ => hprob_u_le x y hxy u)
          _ = (n : ℝ)⁻¹ * ∑ u : Fin d → Bool, θ ^ (2 * (List.ofFn u).count true) :=
              (Finset.mul_sum _ _ _).symm
          _ = (n : ℝ)⁻¹ * betaStar ^ d := by rw [sum_theta_sq_count_true, hbeta_eq]
      calc ∑ u : Fin d → Bool, _
          ≤ ∑ u : Fin d → Bool,
              P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
                (1 + (2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) :=
            Finset.sum_le_sum (fun u _ => hinner u)
        _ = (∑ u : Fin d → Bool, P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u))) *
              (1 + (2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((n : ℝ)⁻¹ * betaStar ^ d) *
              (1 + (2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) :=
            mul_le_mul_of_nonneg_right hsum_u (by positivity)
        _ = _ := by ring
    -- Part 2 (`z ≠ x, z ≠ y`): swap `z` inside `u, v` and split `v = u` vs `v ≠ u`:
    have hz_ne_y :
        ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
          ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
            P.prob (fun p =>
              isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
              isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) ≤
        (d : ℝ) ^ 2 * (n : ℝ)⁻¹ * betaStar ^ d +
        (32 / 29 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ (2 * d) +
        30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * (2 : ℝ) ^ d * (n : ℝ)⁻¹ * betaStar ^ d := by
      -- Swap `∑ z` to the inside:
      have hswap :
          ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
            ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
              P.prob (fun p =>
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) =
          ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
            ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
              P.prob (fun p =>
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_comm]
      rw [hswap]
      -- Split `∑ v` into `v = u` and `v ≠ u`:
      have hsplit_v :
          (∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
            ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
              P.prob (fun p =>
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn v))) =
          (∑ u : Fin d → Bool,
            ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
              P.prob (fun p =>
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn u))) +
          (∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
            ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
              P.prob (fun p =>
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn v))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        congr 1
        rw [show Finset.univ.erase u = Finset.univ.filter (fun v => v ≠ u) by ext v; simp]
      rw [hsplit_v]
      -- Helper: `∑ τ ∈ validWitnesses d x y, P(matchesWitness u τ) = P(isSimpleBlueMerge x y u)`
      have hsum_wit : ∀ u : Fin d → Bool,
          ∑ τ ∈ validWitnesses d x y, P.prob (fun p => matchesWitness p.1 p.2 u τ) =
            P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) := by
        intro u
        rw [prob_isSimpleBlueMerge_eq n d hd1 θ h0 h1 hxy u]
        have hterm : ∀ τ ∈ validWitnesses d x y,
            P.prob (fun p => matchesWitness p.1 p.2 u τ) =
              ((n : ℝ)⁻¹) ^ (2 * d) * θ ^ (2 * (List.ofFn u).count true) :=
          fun τ hτ => prob_matchesWitness n d θ h0 h1 u (Finset.mem_filter.mp hτ).2.1
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_validWitnesses hd1 hxy]
        ring
      -- 2a: `v = u` via `prob_same_word_distinct_z`:
      have h2a :
          ∑ u : Fin d → Bool,
            ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
              P.prob (fun p =>
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) ≤
          (d : ℝ) ^ 2 * (n : ℝ)⁻¹ * betaStar ^ d := by
        have hper_u : ∀ u : Fin d → Bool,
            ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
              P.prob (fun p =>
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) ≤
            (d : ℝ) ^ 2 * P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) := by
          intro u
          calc ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                P.prob (fun p =>
                  isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                  isSimpleBlueMerge p.1 p.2 x z (List.ofFn u))
              ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                  ∑ τ ∈ validWitnesses d x y,
                    P.prob (fun p =>
                      matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) := by
                apply Finset.sum_le_sum; intro z _
                refine le_trans (FinProb.prob_mono _ ?_) (FinProb.prob_exists_finset_le _ _ _)
                intro p ⟨hu, hz⟩
                obtain ⟨τ, hτ, hm⟩ := (isSimpleBlueMerge_iff_exists_witness hd1 p.1 p.2 x y u).mp hu
                exact ⟨τ, hτ, hm, hz⟩
            _ = ∑ τ ∈ validWitnesses d x y,
                  ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                    P.prob (fun p =>
                      matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn u)) :=
                Finset.sum_comm
            _ ≤ ∑ τ ∈ validWitnesses d x y,
                  (d : ℝ) ^ 2 * P.prob (fun p => matchesWitness p.1 p.2 u τ) :=
                Finset.sum_le_sum (fun τ hτ => prob_same_word_distinct_z n d hd1 θ h0 h1 hxy u hτ)
            _ = (d : ℝ) ^ 2 * ∑ τ ∈ validWitnesses d x y,
                  P.prob (fun p => matchesWitness p.1 p.2 u τ) := (Finset.mul_sum _ _ _).symm
            _ = (d : ℝ) ^ 2 * P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) := by
                rw [hsum_wit u]
        calc ∑ u : Fin d → Bool, _
            ≤ ∑ u : Fin d → Bool, (d : ℝ) ^ 2 * P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) :=
              Finset.sum_le_sum (fun u _ => hper_u u)
          _ ≤ ∑ u : Fin d → Bool, (d : ℝ) ^ 2 * ((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true)) :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hprob_u_le x y hxy u) (by positivity))
          _ = (d : ℝ) ^ 2 * (n : ℝ)⁻¹ * ∑ u : Fin d → Bool, θ ^ (2 * (List.ofFn u).count true) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
          _ = (d : ℝ) ^ 2 * (n : ℝ)⁻¹ * betaStar ^ d := by rw [sum_theta_sq_count_true, hbeta_eq]
      -- 2b: `v ≠ u` via `prob_diff_word_distinct_z_avoid` + `prob_diff_word_distinct_z_hit` + `sum_diff_word_weights`:
      have h2b :
          ∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
            ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
              P.prob (fun p =>
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) ≤
          (32 / 29 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ (2 * d) +
          30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * (2 : ℝ) ^ d * (n : ℝ)⁻¹ * betaStar ^ d := by
        have hper_uv : ∀ (u : Fin d → Bool), ∀ v ∈ Finset.univ.filter (fun v => v ≠ u),
            ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
              P.prob (fun p =>
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) ≤
            (n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true +
              (Finset.univ.filter (fun j : Fin d =>
                j.1 < (if h : u ≠ v then firstDiffIdx u v h else 0) ∧ v j = true)).card +
              2 * (Finset.univ.filter (fun j : Fin d =>
                (if h : u ≠ v then firstDiffIdx u v h else 0) ≤ j.1 ∧ v j = true)).card) +
            30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true)) := by
          intro u v hv
          have huv : u ≠ v := (Finset.mem_filter.mp hv).2.symm
          set ℓ₀ := firstDiffIdx u v huv
          have hℓ : ℓ₀ < d := firstDiffIdx_lt huv
          have hagree : ∀ i (hi : i < ℓ₀), u ⟨i, by omega⟩ = v ⟨i, by omega⟩ :=
            fun i hi => firstDiffIdx_agree huv i hi
          have hdiff : u ⟨ℓ₀, hℓ⟩ ≠ v ⟨ℓ₀, hℓ⟩ := firstDiffIdx_ne huv
          set eB := (Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true)).card +
            2 * (Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true)).card
          have hper_wit : ∀ τ ∈ validWitnesses d x y,
              ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                P.prob (fun p =>
                  matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) ≤
              (θ ^ eB + 30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹) *
                P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
            intro τ hτ
            set A_set : Finset (Fin n) := Finset.univ.image τ
            have hsplit_z : ∀ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) ≤
                (if z ∉ A_set then
                  P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
                    (∀ i, 0 < i → i < d → applyWord p.1 ((List.ofFn v).take i) z ∉ A_set) ∧
                    (∀ i, ℓ₀ < i → i < d → applyWord p.1 ((List.ofFn v).take i) x ∉ A_set))
                 else 0) +
                P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
                  (z ∈ A_set ∨
                    (∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ A_set) ∨
                    (∃ i, ℓ₀ < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) x ∈ A_set))) := by
              intro z _
              by_cases hzA : z ∈ A_set
              · rw [ite_eq_right_iff.mpr (fun h => absurd hzA h), zero_add]
                exact FinProb.prob_mono P (fun p ⟨hm, hv'⟩ => ⟨hm, hv', Or.inl hzA⟩)
              · simp only [hzA, not_false_eq_true, ↓reduceIte]
                refine le_trans (FinProb.prob_mono _ ?_) (FinProb.prob_or_le _ _ _)
                intro p ⟨hm, hv'⟩
                by_cases hh : (∃ i, 0 < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) z ∈ A_set) ∨
                    (∃ i, ℓ₀ < i ∧ i < d ∧ applyWord p.1 ((List.ofFn v).take i) x ∈ A_set)
                · exact Or.inr ⟨hm, hv', Or.inr hh⟩
                · push Not at hh
                  exact Or.inl ⟨hm, hv', hh.1, hh.2⟩
            have hsum_avoid :
                ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                  (if z ∉ A_set then
                    P.prob (fun p => matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v) ∧
                      (∀ i, 0 < i → i < d → applyWord p.1 ((List.ofFn v).take i) z ∉ A_set) ∧
                      (∀ i, ℓ₀ < i → i < d → applyWord p.1 ((List.ofFn v).take i) x ∉ A_set))
                   else 0) ≤
                θ ^ eB * P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
              calc ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y), _
                  ≤ ∑ _z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                      (n : ℝ)⁻¹ * P.prob (fun p => matchesWitness p.1 p.2 u τ) * θ ^ eB := by
                    apply Finset.sum_le_sum; intro z _
                    by_cases hzA : z ∈ A_set
                    · simp only [hzA, not_true_eq_false, ↓reduceIte]
                      exact mul_nonneg (mul_nonneg (by positivity) (FinProb.prob_nonneg _ _)) (by positivity)
                    · simp only [hzA, not_false_eq_true, ↓reduceIte]
                      exact prob_diff_word_distinct_z_avoid n d hd1 θ h0 h1 u v ℓ₀ hℓ hagree hdiff hτ hzA
                _ = ((Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y)).card : ℝ) *
                      ((n : ℝ)⁻¹ * P.prob (fun p => matchesWitness p.1 p.2 u τ) * θ ^ eB) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (n : ℝ) * ((n : ℝ)⁻¹ * P.prob (fun p => matchesWitness p.1 p.2 u τ) * θ ^ eB) := by
                    apply mul_le_mul_of_nonneg_right _
                      (mul_nonneg (mul_nonneg (by positivity) (FinProb.prob_nonneg _ _)) (by positivity))
                    have : (Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y)).card ≤ n := by
                      calc (Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y)).card
                          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
                        _ = n := by simp [Fintype.card_fin]
                    exact_mod_cast this
                _ = θ ^ eB * P.prob (fun p => matchesWitness p.1 p.2 u τ) := by
                    field_simp [ne_of_gt hn_pos]
            have hsum_hit := prob_diff_word_distinct_z_hit n d hd1 θ h0 h1 u v ℓ₀ hℓ hagree hdiff hτ
            calc ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y), _
                ≤ (∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y), _) +
                  (∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y), _) := by
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_le_sum hsplit_z
              _ ≤ θ ^ eB * P.prob (fun p => matchesWitness p.1 p.2 u τ) +
                  30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * P.prob (fun p => matchesWitness p.1 p.2 u τ) :=
                  add_le_add hsum_avoid hsum_hit
              _ = (θ ^ eB + 30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹) *
                    P.prob (fun p => matchesWitness p.1 p.2 u τ) := by ring
          calc ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                P.prob (fun p =>
                  isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                  isSimpleBlueMerge p.1 p.2 x z (List.ofFn v))
              ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                  ∑ τ ∈ validWitnesses d x y,
                    P.prob (fun p =>
                      matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) := by
                apply Finset.sum_le_sum; intro z _
                refine le_trans (FinProb.prob_mono _ ?_) (FinProb.prob_exists_finset_le _ _ _)
                intro p ⟨hu, hz⟩
                obtain ⟨τ, hτ, hm⟩ := (isSimpleBlueMerge_iff_exists_witness hd1 p.1 p.2 x y u).mp hu
                exact ⟨τ, hτ, hm, hz⟩
            _ = ∑ τ ∈ validWitnesses d x y,
                  ∑ z ∈ Finset.univ.filter (fun z : Fin n => z ≠ x ∧ z ≠ y),
                    P.prob (fun p =>
                      matchesWitness p.1 p.2 u τ ∧ isSimpleBlueMerge p.1 p.2 x z (List.ofFn v)) :=
                Finset.sum_comm
            _ ≤ ∑ τ ∈ validWitnesses d x y,
                  (θ ^ eB + 30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹) *
                    P.prob (fun p => matchesWitness p.1 p.2 u τ) :=
                Finset.sum_le_sum hper_wit
            _ = (θ ^ eB + 30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹) *
                  P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) := by
                rw [← Finset.mul_sum, hsum_wit u]
            _ ≤ (θ ^ eB + 30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹) *
                  ((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true)) :=
                mul_le_mul_of_nonneg_left (hprob_u_le x y hxy u) (by positivity)
            _ = (n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true + eB) +
                30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true)) := by
                rw [pow_add]; ring
            _ = _ := by
                have h1 : Finset.univ.filter (fun j : Fin d =>
                    j.1 < (if h : u ≠ v then firstDiffIdx u v h else 0) ∧ v j = true) =
                    Finset.univ.filter (fun j : Fin d => j.1 < ℓ₀ ∧ v j = true) := by
                  ext j; simp [huv, ℓ₀]
                have h2 : Finset.univ.filter (fun j : Fin d =>
                    (if h : u ≠ v then firstDiffIdx u v h else 0) ≤ j.1 ∧ v j = true) =
                    Finset.univ.filter (fun j : Fin d => ℓ₀ ≤ j.1 ∧ v j = true) := by
                  ext j; simp [huv, ℓ₀]
                rw [h1, h2]
                dsimp only [eB]
                rw [add_assoc]
        calc ∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u), _
            ≤ ∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
                ((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true +
                  (Finset.univ.filter (fun j : Fin d =>
                    j.1 < (if h : u ≠ v then firstDiffIdx u v h else 0) ∧ v j = true)).card +
                  2 * (Finset.univ.filter (fun j : Fin d =>
                    (if h : u ≠ v then firstDiffIdx u v h else 0) ≤ j.1 ∧ v j = true)).card) +
                30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true))) :=
              Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v hv => hper_uv u v hv))
          _ = (n : ℝ)⁻¹ * (∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
                θ ^ (2 * (List.ofFn u).count true +
                  (Finset.univ.filter (fun j : Fin d =>
                    j.1 < (if h : u ≠ v then firstDiffIdx u v h else 0) ∧ v j = true)).card +
                  2 * (Finset.univ.filter (fun j : Fin d =>
                    (if h : u ≠ v then firstDiffIdx u v h else 0) ≤ j.1 ∧ v j = true)).card)) +
              30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
                (∑ u : Fin d → Bool, ∑ _v ∈ Finset.univ.filter (fun v => v ≠ u),
                  θ ^ (2 * (List.ofFn u).count true)) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          _ ≤ (n : ℝ)⁻¹ * ((2 / (2 + θ ^ 2 - θ)) * (1 + θ ^ 2) ^ (2 * d)) +
              30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ((2 : ℝ) ^ d * betaStar ^ d) := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left (sum_diff_word_weights d hd1 θ h0 h1) (by positivity)
              · apply mul_le_mul_of_nonneg_left _ (by positivity)
                calc ∑ u : Fin d → Bool, ∑ _v ∈ Finset.univ.filter (fun v => v ≠ u),
                      θ ^ (2 * (List.ofFn u).count true)
                    = ∑ u : Fin d → Bool,
                        ((Finset.univ.filter (fun v : Fin d → Bool => v ≠ u)).card : ℝ) *
                          θ ^ (2 * (List.ofFn u).count true) := by
                      apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ u : Fin d → Bool, (2 : ℝ) ^ d * θ ^ (2 * (List.ofFn u).count true) := by
                      apply Finset.sum_le_sum; intro u _
                      apply mul_le_mul_of_nonneg_right _ (by positivity)
                      have : (Finset.univ.filter (fun v : Fin d → Bool => v ≠ u)).card ≤ 2 ^ d := by
                        calc (Finset.univ.filter (fun v : Fin d → Bool => v ≠ u)).card
                            ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_le_univ _
                          _ = 2 ^ d := by simp [Fintype.card_bool, Fintype.card_fin]
                      exact_mod_cast this
                  _ = (2 : ℝ) ^ d * betaStar ^ d := by
                      rw [← Finset.mul_sum, sum_theta_sq_count_true, hbeta_eq]
          _ = (32 / 29 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ (2 * d) +
              30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * (2 : ℝ) ^ d * (n : ℝ)⁻¹ * betaStar ^ d := by
              rw [hbeta_eq]
              have h32 : 2 / (2 + θ ^ 2 - θ) = (32 / 29 : ℝ) := by norm_num [θ, thetaBlue]
              rw [h32]; ring
      linarith only [h2a, h2b]
    linarith only [hz_eq_y, hz_ne_y]
  -- Sum over `x : Fin n` and `y ≠ x` (`≤ n²` pairs):
  have hsum_xy :
      P.expect (fun p => uncappedQ p.1 p.2 d) ≤
        ((1 + (d : ℝ) ^ 2) * (n : ℝ) * betaStar ^ d +
         (2 : ℝ) ^ d * (1 + 8 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹) * betaStar ^ d +
         (32 / 29 : ℝ) * (n : ℝ) * betaStar ^ (2 * d) +
         30 * (d : ℝ) ^ 4 * (2 : ℝ) ^ d * betaStar ^ d) := by
    rw [hexpand]
    set C_xy := (1 + (d : ℝ) ^ 2) * (n : ℝ)⁻¹ * betaStar ^ d +
      (2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) * (n : ℝ)⁻¹ * betaStar ^ d +
      (32 / 29 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ (2 * d) +
      30 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ * (2 : ℝ) ^ d * (n : ℝ)⁻¹ * betaStar ^ d
    have hbeta_nonneg : 0 ≤ betaStar := by norm_num [betaStar]
    have hC_nonneg : 0 ≤ C_xy := by unfold C_xy; positivity
    calc ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y => y ≠ x), _
        ≤ ∑ x : Fin n, ∑ _y ∈ Finset.univ.filter (fun y => y ≠ x), C_xy :=
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y hy => hxy_bound x y hy))
      _ = ∑ x : Fin n, ((Finset.univ.filter (fun y : Fin n => y ≠ x)).card : ℝ) * C_xy := by
          apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _x : Fin n, (n : ℝ) * C_xy := by
          apply Finset.sum_le_sum; intro x _
          apply mul_le_mul_of_nonneg_right _ hC_nonneg
          have : (Finset.univ.filter (fun y : Fin n => y ≠ x)).card ≤ n := by
            calc (Finset.univ.filter (fun y : Fin n => y ≠ x)).card
                ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := by simp [Fintype.card_fin]
          exact_mod_cast this
      _ = (n : ℝ) ^ 2 * C_xy := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = _ := by unfold C_xy; field_simp [ne_of_gt hn_pos]
  -- Numerical comparison: `1 + d² ≤ 3 * β_*^d` for all `d ≥ 1`, and error terms `≤ 0.5 * n * β_*^{2d}`:
  have hd2_le_beta : (1 + (d : ℝ) ^ 2) ≤ 3 * betaStar ^ d := by
    have hall : ∀ k : ℕ, 1 ≤ k → 1 + (k : ℝ) ^ 2 ≤ 3 * (25 / 16 : ℝ) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ r ih =>
        rcases r with _ | _ | _ | _ | _ | _ | r'
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · have ihr := ih (by omega)
          have hr_real : (6 : ℝ) ≤ (r' : ℝ) + 6 := by
            linarith only [Nat.cast_nonneg (α := ℝ) r']
          have hstep : 1 + (((r' + 6) + 1 : ℕ) : ℝ) ^ 2 ≤
              (25 / 16 : ℝ) * (1 + ((r' + 6 : ℕ) : ℝ) ^ 2) := by
            push_cast; nlinarith only [hr_real]
          calc 1 + (((r' + 6) + 1 : ℕ) : ℝ) ^ 2
              ≤ (25 / 16 : ℝ) * (1 + ((r' + 6 : ℕ) : ℝ) ^ 2) := hstep
            _ ≤ (25 / 16 : ℝ) * (3 * (25 / 16 : ℝ) ^ (r' + 6)) :=
                mul_le_mul_of_nonneg_left ihr (by norm_num)
            _ = 3 * (25 / 16 : ℝ) ^ ((r' + 6) + 1) := by rw [pow_succ]; ring
    exact hall d hd1
  -- Error bound: `(1 + 8 d⁴ n⁻¹ + 30 d⁴) * 2^d ≤ 0.5 * n * β_*^d` (even `≤ 0.5 * n`!):
  have herr_le : (2 : ℝ) ^ d * (1 + 8 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ + 30 * (d : ℝ) ^ 4) ≤
      (1 / 2 : ℝ) * (n : ℝ) * betaStar ^ d := by
    have htwo_d : (2 : ℝ) ^ d ≤ (n : ℝ) ^ ((3 : ℝ) / 10) := by
      rw [rpow_eq_two_rpow_log2Real hn, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
    have hbeta_ge1 : (1 : ℝ) ≤ betaStar ^ d := one_le_pow₀ (by norm_num [betaStar])
    have hd4_le : 1 + 8 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ + 30 * (d : ℝ) ^ 4 ≤ 40 * (d : ℝ) ^ 4 := by
      have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hd4_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd1'
      have hinv : (n : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact_mod_cast (show 1 ≤ n by have := nat_ge_N0_ge_two hn; omega)
      nlinarith only [hd4_ge1, hinv]
    have hpoly : 40 * (d : ℝ) ^ 4 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 10) := by
      have hd4 : (d : ℝ) ^ 4 ≤ ((3 / 10 : ℝ) * log2Real n) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hd2 4
      have hpow4 := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 7 / 10 by norm_num)
        4 20 (by norm_num) (by norm_num)
      have hlin : 2 * log2Real n ≤
          (2 : ℝ) ^ (20 : ℕ) * (1 + (3 / 5 : ℝ) * (7 / 10 : ℝ) * (log2Real n - 500) / (4 : ℝ)) := by
        have : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
        rw [this]; linarith only [hL]
      have hL4 : 16 * (log2Real n) ^ 4 ≤ (n : ℝ) ^ ((7 : ℝ) / 10) := by
        calc 16 * (log2Real n) ^ 4 = (2 * log2Real n) ^ 4 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hlin 4
          _ ≤ (n : ℝ) ^ ((7 : ℝ) / 10) := by simpa using hpow4
      have hcoeff : 40 * ((3 / 10 : ℝ) * log2Real n) ^ 4 ≤ 8 * (log2Real n) ^ 4 := by
        have : 40 * (3 / 10 : ℝ) ^ 4 ≤ 8 := by norm_num
        calc 40 * ((3 / 10 : ℝ) * log2Real n) ^ 4
            = (40 * (3 / 10 : ℝ) ^ 4) * (log2Real n) ^ 4 := by ring
          _ ≤ 8 * (log2Real n) ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
      linarith only [hd4, hcoeff, hL4]
    have hmul_pow : (n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ) ^ ((7 : ℝ) / 10) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc (2 : ℝ) ^ d * (1 + 8 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ + 30 * (d : ℝ) ^ 4)
        ≤ (n : ℝ) ^ ((3 : ℝ) / 10) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 10)) :=
          mul_le_mul htwo_d (le_trans hd4_le hpoly) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (n : ℝ) := by rw [← mul_assoc, mul_comm ((n : ℝ) ^ _), mul_assoc, hmul_pow]
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) * betaStar ^ d := by
          have : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) := by positivity
          nlinarith only [hbeta_ge1, this]
  have hbeta_sq : betaStar ^ d * betaStar ^ d = betaStar ^ (2 * d) := by
    rw [← pow_add, two_mul]
  have hterm1 : (1 + (d : ℝ) ^ 2) * (n : ℝ) * betaStar ^ d ≤ 3 * (n : ℝ) * betaStar ^ (2 * d) := by
    calc (1 + (d : ℝ) ^ 2) * (n : ℝ) * betaStar ^ d
        ≤ (3 * betaStar ^ d) * (n : ℝ) * betaStar ^ d := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hd2_le_beta (le_of_lt hn_pos)
      _ = 3 * (n : ℝ) * (betaStar ^ d * betaStar ^ d) := by ring
      _ = 3 * (n : ℝ) * betaStar ^ (2 * d) := by rw [hbeta_sq]
  have hterm_err :
      (2 : ℝ) ^ d * (1 + 8 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹) * betaStar ^ d +
      30 * (d : ℝ) ^ 4 * (2 : ℝ) ^ d * betaStar ^ d ≤
      (1 / 2 : ℝ) * (n : ℝ) * betaStar ^ (2 * d) := by
    calc (2 : ℝ) ^ d * (1 + 8 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹) * betaStar ^ d +
          30 * (d : ℝ) ^ 4 * (2 : ℝ) ^ d * betaStar ^ d
        = ((2 : ℝ) ^ d * (1 + 8 * (d : ℝ) ^ 4 * (n : ℝ)⁻¹ + 30 * (d : ℝ) ^ 4)) * betaStar ^ d := by ring
      _ ≤ ((1 / 2 : ℝ) * (n : ℝ) * betaStar ^ d) * betaStar ^ d :=
          mul_le_mul_of_nonneg_right herr_le (by positivity)
      _ = (1 / 2 : ℝ) * (n : ℝ) * betaStar ^ (2 * d) := by rw [mul_assoc, hbeta_sq]
  have hnb_nonneg : 0 ≤ (n : ℝ) * betaStar ^ (2 * d) := by positivity
  linarith only [hsum_xy, hterm1, hterm_err, hnb_nonneg]

/-! ## Theorem 4.3(1): Individual McDiarmid Tails & Assembly of `prob_not_goodBlueEvent` -/

private lemma prob_bad_cappedBlueEdges (n d : ℕ) [NeZero n] (hn : N0 ≤ n)
    (hd1 : 1 ≤ d) (hd2 : (d : ℝ) ≤ (3 / 10 : ℝ) * log2Real n) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).prob
      (fun p => ((cappedBlueEdges p.1 p.2 (K_pair n) d).card : ℝ) <
        (9 / 20 : ℝ) * (n : ℝ) * betaStar ^ d) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  classical
  set θ := thetaBlue
  have h0 : 0 ≤ θ := by norm_num [θ, thetaBlue]
  have h1 : θ ≤ 1 := by norm_num [θ, thetaBlue]
  set P := dfaColorProb n θ h0 h1
  set K := K_pair n
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos_real hn
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hbeta_eq : 1 + θ ^ 2 = betaStar := by norm_num [θ, thetaBlue, betaStar]
  have hbeta_nonneg : 0 ≤ betaStar := by norm_num [betaStar]
  have hd_le_Dpair : d ≤ D_pair n := by
    have hle : (d : ℝ) ≤ (D_pair n : ℝ) := by
      have hDp : 9 * log2Real n ≤ (D_pair n : ℝ) := Nat.le_ceil _
      linarith only [hd2, hDp, hL]
    exact_mod_cast hle
  -- Set of ordered pairs `P_lt = {(x, y) | x < y}` with `P_lt.card = n(n-1)/2`:
  let P_lt : Finset (Fin n × Fin n) := Finset.univ.filter (fun q => q.1 < q.2)
  have hP_lt_eq : (P_lt.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hdisj : Disjoint P_lt (P_lt.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have h1' : q.1 < q.2 := (Finset.mem_filter.mp hq1).2
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hq2
      have h2' : r.1 < r.2 := (Finset.mem_filter.mp hr).2
      rw [← hreq] at h1'; exact lt_asymm h1' h2'
    have hunion : P_lt ∪ P_lt.image Prod.swap = Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.swap, Prod.mk.injEq, P_lt]
      constructor
      · rintro (hlt | ⟨⟨x, y⟩, hlt, rfl, rfl⟩)
        · exact ne_of_lt hlt
        · exact ne_of_gt hlt
      · intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr ⟨(b, a), hgt, rfl, rfl⟩
    have hdiag : (Finset.univ.filter (fun q : Fin n × Fin n => q.1 = q.2)).card = n := by
      have heq : Finset.univ.filter (fun q : Fin n × Fin n => q.1 = q.2) =
          Finset.univ.image (fun x : Fin n => (x, x)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have h2card : 2 * P_lt.card + n = n * n := by
      have h1' : (P_lt ∪ P_lt.image Prod.swap).card = 2 * P_lt.card := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Prod.swap_injective]; omega
      have h2' : (Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2)).card +
          (Finset.univ.filter (fun q : Fin n × Fin n => q.1 = q.2)).card = n * n := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun q => q.1 = q.2)
        have hneq : Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2) =
            Finset.univ.filter (fun q : Fin n × Fin n => ¬ q.1 = q.2) := by
          ext q; simp
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
        rw [hneq]; omega
      rw [← hunion, h1', hdiag] at h2'; exact h2'
    have h2real : 2 * (P_lt.card : ℝ) + (n : ℝ) = (n : ℝ) * (n : ℝ) := by exact_mod_cast h2card
    linarith only [h2real]
  -- Deterministic Bonferroni lower bound:
  -- `(blueGraphEdges A χ d).card ≥ ∑ q ∈ P_lt, (∑ u, I_{q,u} - ∑ u, ∑ v ≠ u, I_{q,u} I_{q,v})`
  let f : BinaryDFA n × (Fin n → Bool) → ℝ := fun p => ((cappedBlueEdges p.1 p.2 K d).card : ℝ)
  have hEf_ge : (48 / 100 : ℝ) * (n : ℝ) * betaStar ^ d ≤ P.expect f := by
    have hbonf : ∀ p : BinaryDFA n × (Fin n → Bool),
        (∑ q ∈ P_lt,
          ((∑ u : Fin d → Bool, if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) -
           ∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
             if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0)) -
          (if ¬ goodPreimageEvent n d K p.1 then (n : ℝ) ^ 2 else 0) ≤ f p := by
      intro p
      have hbe : (∑ q ∈ P_lt,
          ((∑ u : Fin d → Bool, if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) -
           ∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
             if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0)) ≤
          ((blueGraphEdges p.1 p.2 d).card : ℝ) := by
        have hsub : blueGraphEdges p.1 p.2 d ⊆ P_lt := fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩
        have hcard_eq : ((blueGraphEdges p.1 p.2 d).card : ℝ) =
            ∑ q ∈ P_lt, if q ∈ blueGraphEdges p.1 p.2 d then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter,
            show P_lt.filter (fun q => q ∈ blueGraphEdges p.1 p.2 d) = blueGraphEdges p.1 p.2 d by
              ext q; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h]
          simp
        rw [hcard_eq]
        apply Finset.sum_le_sum
        intro q hq
        set k : ℕ := (Finset.univ.filter (fun u : Fin d → Bool =>
          isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u))).card
        have hsum1 : (∑ u : Fin d → Bool,
            if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) = (k : ℝ) := by
          rw [← Finset.sum_filter]; simp [k]
        have hsum2 : (∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
            if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
               isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0) =
            (k : ℝ) * ((k : ℝ) - 1) := by
          have hsq : ((k : ℝ) ^ 2) = (k : ℝ) +
              ∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
                if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
                   isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0 := by
            rw [← hsum1, sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            have hinner : ∀ u : Fin d → Bool,
                (∑ v : Fin d → Bool,
                  (if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) *
                  (if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0)) =
                (if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) +
                ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
                  if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
                     isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0 := by
              intro u
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              congr 1
              · split_ifs <;> norm_num
              · rw [show Finset.univ.erase u = Finset.univ.filter (fun v => v ≠ u) by ext v; simp]
                apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp_all
            rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_add_distrib, hsum1]
          linarith only [hsq]
        rw [hsum1, hsum2]
        by_cases hk0 : k = 0
        · rw [hk0]; norm_num
          split_ifs <;> norm_num
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          have hmem : q ∈ blueGraphEdges p.1 p.2 d := by
            have hne : (Finset.univ.filter (fun u : Fin d → Bool =>
                isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u))).Nonempty :=
              Finset.card_pos.mp (by omega)
            obtain ⟨u, hu⟩ := hne
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2,
              u, (Finset.mem_filter.mp hu).2⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)]
          nlinarith only [hk1]
      by_cases hpre : goodPreimageEvent n d K p.1
      · simp only [hpre, not_true_eq_false, ↓reduceIte, sub_zero, f]
        rw [(capped_eq_on_goodPre hpre le_rfl).1]; exact hbe
      · simp only [hpre, not_false_eq_true, ↓reduceIte, f]
        have hle : (blueGraphEdges p.1 p.2 d).card ≤ n ^ 2 := by
          calc (blueGraphEdges p.1 p.2 d).card
              ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
            _ = n ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
        have hle' : ((blueGraphEdges p.1 p.2 d).card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle
        have hf0 : (0 : ℝ) ≤ ((cappedBlueEdges p.1 p.2 K d).card : ℝ) := by positivity
        linarith only [hbe, hle', hf0]
    have hE_mono := P.expect_mono hbonf
    rw [FinProb.expect_sub, FinProb.expect_sum] at hE_mono
    -- Power bounds: `d² ≤ n^{1/20}` and `2^d ≤ n^{3/10}` and `8 d⁴ ≤ n^{1/2}`:
    have htwo_d : (2 : ℝ) ^ d ≤ (n : ℝ) ^ ((3 : ℝ) / 10) := by
      rw [rpow_eq_two_rpow_log2Real hn, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
    have hd4_le_n : 8 * (d : ℝ) ^ 4 ≤ (1 / 1000 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 10) := by
      have hpow4 := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 7 / 10 by norm_num)
        4 20 (by norm_num) (by norm_num)
      have hd4 : (d : ℝ) ^ 4 ≤ ((3 / 10 : ℝ) * log2Real n) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hd2 4
      have hlin : 10 * log2Real n ≤
          (2 : ℝ) ^ (20 : ℕ) * (1 + (3 / 5 : ℝ) * (7 / 10 : ℝ) * (log2Real n - 500) / (4 : ℝ)) := by
        have : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
        rw [this]; linarith only [hL]
      have hL4 : 10000 * (log2Real n) ^ 4 ≤ (n : ℝ) ^ ((7 : ℝ) / 10) := by
        calc 10000 * (log2Real n) ^ 4 = (10 * log2Real n) ^ 4 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hlin 4
          _ ≤ (n : ℝ) ^ ((7 : ℝ) / 10) := by simpa using hpow4
      have hcoeff : 8 * ((3 / 10 : ℝ) * log2Real n) ^ 4 ≤ 1 * (log2Real n) ^ 4 := by
        have : 8 * (3 / 10 : ℝ) ^ 4 ≤ 1 := by norm_num
        calc 8 * ((3 / 10 : ℝ) * log2Real n) ^ 4
            = (8 * (3 / 10 : ℝ) ^ 4) * (log2Real n) ^ 4 := by ring
          _ ≤ 1 * (log2Real n) ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
      linarith only [hd4, hcoeff, hL4]
    have hnd : 2 * d + 1 ≤ n := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by have := nat_ge_N0_ge_two hn; omega)
      have hr : (n : ℝ) ^ ((7 : ℝ) / 10) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((7 : ℝ) / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hd4_ge : (d : ℝ) ≤ (d : ℝ) ^ 4 := by
        calc (d : ℝ) = (d : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1' (by norm_num)
      have hle : 2 * (d : ℝ) + 1 ≤ (n : ℝ) := by linarith only [hd1', hd4_ge, hd4_le_n, hr]
      exact_mod_cast hle
    have hper_q : ∀ q ∈ P_lt,
        (97 / 100 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ d ≤
          P.expect (fun p =>
            (∑ u : Fin d → Bool, if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) -
            ∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
              if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
                 isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0) := by
      intro q hq
      have hxy : q.1 ≠ q.2 := ne_of_lt (Finset.mem_filter.mp hq).2
      rw [FinProb.expect_sub, FinProb.expect_sum, FinProb.expect_sum]
      -- First moment for pair `q`:
      have h1st : (99 / 100 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ d ≤
          ∑ u : Fin d → Bool, P.expect (fun p =>
            if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) := by
        have heq : ∑ u : Fin d → Bool, P.expect (fun p =>
            if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) =
            (((n - 2).descFactorial (2 * d - 1) : ℝ) / (n : ℝ) ^ (2 * d - 1)) * (n : ℝ)⁻¹ * betaStar ^ d := by
          have hterm : ∀ u : Fin d → Bool,
              P.expect (fun p => if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) =
                ((((n - 2).descFactorial (2 * d - 1) : ℝ) / (n : ℝ) ^ (2 * d - 1)) * (n : ℝ)⁻¹) *
                  θ ^ (2 * (List.ofFn u).count true) := by
            intro u
            rw [show P.expect (fun p => if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) =
                P.prob (fun p => isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u)) by
              convert (FinProb.prob_eq_expect_indicator P _).symm]
            rw [prob_isSimpleBlueMerge_eq n d hd1 θ h0 h1 hxy u]
            have hpow : ((n : ℝ)⁻¹) ^ (2 * d) = ((n : ℝ) ^ (2 * d - 1))⁻¹ * (n : ℝ)⁻¹ := by
              calc ((n : ℝ)⁻¹) ^ (2 * d) = ((n : ℝ)⁻¹) ^ ((2 * d - 1) + 1) := by congr 1; omega
                _ = ((n : ℝ)⁻¹) ^ (2 * d - 1) * (n : ℝ)⁻¹ := pow_succ _ _
                _ = ((n : ℝ) ^ (2 * d - 1))⁻¹ * (n : ℝ)⁻¹ := by rw [inv_pow]
            rw [hpow]; ring
          simp_rw [hterm, ← Finset.mul_sum, sum_theta_sq_count_true, hbeta_eq]
        rw [heq]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hdesc := descFactorial_div_pow_ge n d hd1 hnd
        have hfrac : (2 * (d : ℝ) + 1) * (d : ℝ) / (n : ℝ) ≤ (1 / 100 : ℝ) := by
          rw [div_le_iff₀ hn_pos]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by have := nat_ge_N0_ge_two hn; omega)
          have hr : (n : ℝ) ^ ((7 : ℝ) / 10) ≤ (n : ℝ) := by
            calc (n : ℝ) ^ ((7 : ℝ) / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
              _ = (n : ℝ) := Real.rpow_one _
          have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hsq : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1' (by norm_num)
          nlinarith only [hd1', hsq, hd4_le_n, hr]
        linarith only [hdesc, hfrac]
      -- Double-witness upper bound for pair `q`:
      have h2nd : ∑ u : Fin d → Bool, P.expect (fun p =>
            ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
              if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
                 isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0) ≤
          (1 / 100 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ d := by
        have hu : ∀ u : Fin d → Bool,
            P.expect (fun p => ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
              if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
                 isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0) ≤
            (n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true) *
              ((2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
          intro u
          rw [FinProb.expect_sum]
          have hpu_le : P.prob (fun p => isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u)) ≤
              (n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true) := by
            rw [prob_isSimpleBlueMerge_eq n d hd1 θ h0 h1 hxy u]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hdesc : ((n - 2).descFactorial (2 * d - 1) : ℝ) ≤ (n : ℝ) ^ (2 * d - 1) :=
              le_trans (descFactorial_le_pow _ _) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le n 2) _)
            have hpow : ((n : ℝ)⁻¹) ^ (2 * d) = ((n : ℝ) ^ (2 * d - 1))⁻¹ * (n : ℝ)⁻¹ := by
              calc ((n : ℝ)⁻¹) ^ (2 * d) = ((n : ℝ)⁻¹) ^ ((2 * d - 1) + 1) := by congr 1; omega
                _ = ((n : ℝ)⁻¹) ^ (2 * d - 1) * (n : ℝ)⁻¹ := pow_succ _ _
                _ = ((n : ℝ) ^ (2 * d - 1))⁻¹ * (n : ℝ)⁻¹ := by rw [inv_pow]
            rw [hpow, ← mul_assoc]
            have hle1 : ((n - 2).descFactorial (2 * d - 1) : ℝ) * ((n : ℝ) ^ (2 * d - 1))⁻¹ ≤ 1 := by
              rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact hdesc
            nlinarith only [hle1, inv_nonneg.mpr (le_of_lt hn_pos)]
          calc ∑ v ∈ Finset.univ.filter (fun v => v ≠ u), _
              = ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
                  P.prob (fun p => isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
                    isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v)) := by
                apply Finset.sum_congr rfl; intro v _; convert (FinProb.prob_eq_expect_indicator P _).symm
            _ ≤ ∑ _v ∈ Finset.univ.filter (fun v => v ≠ u),
                  P.prob (fun p => isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u)) *
                    ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) :=
                Finset.sum_le_sum (fun v hv => prob_double_witness n d hd1 θ h0 h1 hxy (Finset.mem_filter.mp hv).2.symm)
            _ = ((Finset.univ.filter (fun v : Fin d → Bool => v ≠ u)).card : ℝ) * _ := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 : ℝ) ^ d * (((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true)) *
                  ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
                apply mul_le_mul _ (mul_le_mul_of_nonneg_right hpu_le (by positivity))
                  (mul_nonneg (FinProb.prob_nonneg _ _) (by positivity)) (by positivity)
                have : (Finset.univ.filter (fun v : Fin d → Bool => v ≠ u)).card ≤ 2 ^ d := by
                  calc (Finset.univ.filter (fun v : Fin d → Bool => v ≠ u)).card
                      ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_le_univ _
                    _ = 2 ^ d := by simp [Fintype.card_bool, Fintype.card_fin]
                exact_mod_cast this
            _ = _ := by ring
        have hfactor_le : (2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) ≤ (1 / 100 : ℝ) := by
          have h1' : (2 : ℝ) ^ d * (n : ℝ)⁻¹ ≤ (1 / 200 : ℝ) := by
            rw [mul_inv_le_iff₀ hn_pos]
            have hpow := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 7 / 10 by norm_num)
              1 20 le_rfl (by norm_num)
            simp only [pow_one, Nat.cast_one, div_one] at hpow
            have h200 : (200 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 10) := by
              have : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
              have hnonneg : 0 ≤ (3 / 5 : ℝ) * (7 / 10 : ℝ) * (log2Real n - 500) := by linarith only [hL]
              nlinarith only [hpow, this, hnonneg]
            have hmul : (n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ) ^ ((7 : ℝ) / 10) = (n : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            have hpos3 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 10) := by positivity
            nlinarith only [htwo_d, h200, hmul, hpos3]
          have h2' : (2 : ℝ) ^ d * (8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) ≤ (1 / 200 : ℝ) := by
            have hmul : (n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ) ^ ((7 : ℝ) / 10) = (n : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            have hnum : (2 : ℝ) ^ d * (8 * (d : ℝ) ^ 4) ≤ (1 / 1000 : ℝ) * (n : ℝ) := by
              calc (2 : ℝ) ^ d * (8 * (d : ℝ) ^ 4)
                  ≤ (n : ℝ) ^ ((3 : ℝ) / 10) * ((1 / 1000 : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 10)) :=
                    mul_le_mul htwo_d hd4_le_n (by positivity) (by positivity)
                _ = (1 / 1000 : ℝ) * (n : ℝ) := by
                    rw [← mul_assoc, mul_comm ((n : ℝ) ^ _), mul_assoc, hmul]
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by have := nat_ge_N0_ge_two hn; omega)
            have hinv1 : (n : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; exact hn1
            calc (2 : ℝ) ^ d * (8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)
                = ((2 : ℝ) ^ d * (8 * (d : ℝ) ^ 4)) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by ring
              _ ≤ ((1 / 1000 : ℝ) * (n : ℝ)) * ((n : ℝ)⁻¹ * 1) := by
                  apply mul_le_mul hnum (mul_le_mul_of_nonneg_left hinv1 (by positivity)) (by positivity) (by positivity)
              _ = (1 / 1000 : ℝ) := by field_simp [ne_of_gt hn_pos]
              _ ≤ (1 / 200 : ℝ) := by norm_num
          linarith only [h1', h2']
        calc ∑ u : Fin d → Bool, _
            ≤ ∑ u : Fin d → Bool, (n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true) *
                ((2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) :=
              Finset.sum_le_sum (fun u _ => hu u)
          _ = (n : ℝ)⁻¹ * (∑ u : Fin d → Bool, θ ^ (2 * (List.ofFn u).count true)) *
                ((2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = (n : ℝ)⁻¹ * betaStar ^ d *
                ((2 : ℝ) ^ d * ((n : ℝ)⁻¹ + 8 * (d : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
              rw [sum_theta_sq_count_true, hbeta_eq]
          _ ≤ (n : ℝ)⁻¹ * betaStar ^ d * (1 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left hfactor_le (by positivity)
          _ = (1 / 100 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ d := by ring
      have hnb_nn : 0 ≤ (n : ℝ)⁻¹ * betaStar ^ d := by positivity
      linarith only [h1st, h2nd, hnb_nn]
    -- Sum `hper_q` over `P_lt` (`n(n-1)/2 ≥ (99/200) * n²`? Actually `(n-1)/n ≥ 999/1000`):
    have hsum_P : (482 / 1000 : ℝ) * (n : ℝ) * betaStar ^ d ≤
        ∑ q ∈ P_lt, P.expect (fun p =>
          (∑ u : Fin d → Bool, if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) -
          ∑ u : Fin d → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
            if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) ∧
               isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn v) then (1 : ℝ) else 0) := by
      calc (482 / 1000 : ℝ) * (n : ℝ) * betaStar ^ d
          ≤ (P_lt.card : ℝ) * ((97 / 100 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ d) := by
            rw [hP_lt_eq]
            have hn200 : (200 : ℝ) ≤ (n : ℝ) := by
              have h200_nat : 200 ≤ 2 ^ 500 := by
                calc 200 ≤ 2 ^ 8 := by decide
                  _ ≤ 2 ^ 500 := Nat.pow_le_pow_right (by decide) (by decide)
              exact_mod_cast le_trans h200_nat hn
            have hcoef : (482 / 1000 : ℝ) * (n : ℝ) ≤
                ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((97 / 100 : ℝ) * (n : ℝ)⁻¹) := by
              have heq : ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((97 / 100 : ℝ) * (n : ℝ)⁻¹) =
                  (97 / 200 : ℝ) * ((n : ℝ) - 1) := by field_simp [ne_of_gt hn_pos]; ring
              rw [heq]; linarith only [hn200]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg hbeta_nonneg d)
        _ = ∑ _q ∈ P_lt, ((97 / 100 : ℝ) * (n : ℝ)⁻¹ * betaStar ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ P_lt, _ := Finset.sum_le_sum hper_q
    -- `E[if ¬ G_pre then n² else 0] ≤ n^{-10} ≤ (2/1000) * n * betaStar ^ d`:
    have hE_pre : P.expect (fun p => if ¬ goodPreimageEvent n d K p.1 then (n : ℝ) ^ 2 else 0) ≤
        (2 / 1000 : ℝ) * (n : ℝ) * betaStar ^ d := by
      have hfactor : (fun p : BinaryDFA n × (Fin n → Bool) =>
          if ¬ goodPreimageEvent n d K p.1 then (n : ℝ) ^ 2 else 0) =
          fun p => (n : ℝ) ^ 2 * (if ¬ goodPreimageEvent n d K p.1 then (1 : ℝ) else 0) := by
        ext p; split_ifs <;> ring
      rw [hfactor, FinProb.expect_const_mul,
        show P.expect (fun p => if ¬ goodPreimageEvent n d K p.1 then (1 : ℝ) else 0) =
          P.prob (fun p => ¬ goodPreimageEvent n d K p.1) by
        convert (FinProb.prob_eq_expect_indicator P _).symm]
      have hpr := prob_not_G_pre_of_le_Dpair n d hn hd_le_Dpair θ h0 h1
      have h1' : (n : ℝ) ^ 2 * P.prob (fun p => ¬ goodPreimageEvent n d K p.1) ≤
          (n : ℝ) ^ 2 * (n : ℝ) ^ (-(12 : ℤ)) :=
        mul_le_mul_of_nonneg_left hpr (by positivity)
      have h2' : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(12 : ℤ)) ≤ (2 / 1000 : ℝ) * (n : ℝ) * betaStar ^ d := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast nat_ge_N0_ge_two hn
        have h1_le : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn2]
        have hneg : (n : ℝ) ^ (-(12 : ℤ)) = ((n : ℝ) ^ (12 : ℕ))⁻¹ := by rw [zpow_neg]; norm_cast
        rw [hneg]
        have hle1 : (n : ℝ) ^ 2 * ((n : ℝ) ^ (12 : ℕ))⁻¹ ≤ (2 / 1000 : ℝ) := by
          rw [mul_inv_le_iff₀ (by positivity)]
          have hpow10 : (500 : ℝ) ≤ (n : ℝ) ^ (10 : ℕ) := by
            calc (500 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
              _ ≤ (n : ℝ) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2 10
          have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
          calc (n : ℝ) ^ 2 ≤ (2 / 1000 : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (10 : ℕ)) := by
                nlinarith only [hpow10, hn2_nonneg]
            _ = (2 / 1000 : ℝ) * (n : ℝ) ^ (12 : ℕ) := by rw [← pow_add]
        have hbeta_ge1 : (1 : ℝ) ≤ betaStar ^ d := one_le_pow₀ (by norm_num [betaStar])
        have hnb : (1 : ℝ) ≤ (n : ℝ) * betaStar ^ d := by nlinarith only [h1_le, hbeta_ge1]
        nlinarith only [hle1, hnb]
      exact le_trans h1' h2'
    linarith only [hE_mono, hsum_P, hE_pre]
  -- Apply McDiarmid lower tail at `t = (3 / 100) * n * betaStar ^ d`, `B = 2 * d^2 * 2^d * K^2`:
  set t : ℝ := (3 / 100 : ℝ) * (n : ℝ) * betaStar ^ d
  set B : ℝ := 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * (K : ℝ) ^ 2
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := by
      unfold K K_pair
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
    exact_mod_cast this
  have hB_pos : 0 < B := by positivity
  have ht_nonneg : 0 ≤ t := by positivity
  have hmono : P.prob (fun p => f p < (9 / 20 : ℝ) * (n : ℝ) * betaStar ^ d) ≤
      P.prob (fun p => t ≤ P.expect f - f p) := by
    apply FinProb.prob_mono
    intro p hlt
    dsimp only [t]
    linarith only [hlt, hEf_ge]
  have hmc := dfaColorProb_mcdiarmid_lower n θ h0 h1 f hB_pos ht_nonneg
    (fun A A' χ χ' v c hA hχ => cappedBlueEdges_diff hd1 A A' χ χ' K v c hA hχ)
  refine le_trans hmono (le_trans hmc ?_)
  -- Show `exp(-t² / (n B²)) ≤ n^{-12}`:
  rw [show (n : ℝ) ^ (-(12 : ℤ)) = Real.exp (-(12 * Real.log (n : ℝ))) by
    rw [zpow_neg, Real.exp_neg,
      show (12 : ℝ) * Real.log (n : ℝ) = ((12 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn_pos]
    norm_cast]
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hB_pos))]
  -- Need `12 * log n * (n * 4 * d^4 * 4^d * K^4) ≤ (9 / 10000) * n^2 * (betaStar^2)^d`
  -- i.e. `12 * log n * (40000 / 9) * d^4 * K^4 * (4 / betaStar^2)^d ≤ n`
  have hratio : ((4 : ℝ) / betaStar ^ 2) ^ d ≤ (n : ℝ) ^ ((9 : ℝ) / 40) := by
    have hbase : (4 : ℝ) / betaStar ^ 2 ≤ (2 : ℝ) ^ ((3 : ℝ) / 4) := by
      have hpow4 : ((4 : ℝ) / betaStar ^ 2) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        norm_num [betaStar]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
    calc ((4 : ℝ) / betaStar ^ 2) ^ d
        ≤ ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (2 : ℝ) ^ ((3 : ℝ) / 4 * (d : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((9 : ℝ) / 40 * log2Real n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd2])
      _ = (n : ℝ) ^ ((9 : ℝ) / 40) := (rpow_eq_two_rpow_log2Real hn _).symm
  have hpoly : 12 * Real.log (n : ℝ) * (40000 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 ≤
      (n : ℝ) ^ ((31 : ℝ) / 40) := by
    have hlog_le : Real.log (n : ℝ) ≤ (3 / 4 : ℝ) * log2Real n := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hEq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
        unfold log2Real; exact (div_mul_cancel₀ _ (ne_of_gt hlog2_pos)).symm
      rw [hEq]
      have hL0 : 0 ≤ log2Real n := by linarith only [hL]
      linarith only [mul_le_mul_of_nonneg_left log_two_le_three_fourths hL0]
    have hK_le : (K : ℝ) ≤ 2700 * (log2Real n) ^ 3 := K_pair_le_of_ge_N0 hn
    have hLHS : 12 * Real.log (n : ℝ) * (40000 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 ≤
        (10 * log2Real n) ^ 17 := by
      have hd4 : (d : ℝ) ^ 4 ≤ ((3 / 10 : ℝ) * log2Real n) ^ 4 := pow_le_pow_left₀ (by positivity) hd2 4
      have hK4 : (K : ℝ) ^ 4 ≤ (2700 * (log2Real n) ^ 3) ^ 4 := pow_le_pow_left₀ (by positivity) hK_le 4
      calc 12 * Real.log (n : ℝ) * (40000 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 4
          ≤ 12 * ((3 / 4 : ℝ) * log2Real n) * (40000 / 9 : ℝ) *
              (((3 / 10 : ℝ) * log2Real n) ^ 4) * ((2700 * (log2Real n) ^ 3) ^ 4) := by gcongr
        _ = (12 * (3 / 4 : ℝ) * (40000 / 9 : ℝ) * (3 / 10 : ℝ) ^ 4 * (2700 : ℝ) ^ 4) * (log2Real n) ^ 17 := by ring
        _ ≤ (10 : ℝ) ^ 17 * (log2Real n) ^ 17 := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (10 * log2Real n) ^ 17 := by ring
    have hpow17 := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 31 / 40 by norm_num)
      17 20 (by norm_num) (by norm_num)
    have hlin : 10 * log2Real n ≤
        (2 : ℝ) ^ (20 : ℕ) * (1 + (3 / 5 : ℝ) * (31 / 40 : ℝ) * (log2Real n - 500) / (17 : ℝ)) := by
      have : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
      rw [this]; linarith only [hL]
    exact le_trans hLHS (le_trans (pow_le_pow_left₀ (by positivity) hlin 17) (by simpa using hpow17))
  have hmul_n : (n : ℝ) ^ ((31 : ℝ) / 40) * (n : ℝ) ^ ((9 : ℝ) / 40) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hmain : 12 * Real.log (n : ℝ) * (40000 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 *
      ((4 : ℝ) / betaStar ^ 2) ^ d ≤ (n : ℝ) := by
    calc _ ≤ (n : ℝ) ^ ((31 : ℝ) / 40) * (n : ℝ) ^ ((9 : ℝ) / 40) :=
          mul_le_mul hpoly hratio (by positivity) (by positivity)
      _ = (n : ℝ) := hmul_n
  have hbeta_pos : 0 < betaStar := by norm_num [betaStar]
  have hB2_eq : B ^ 2 = 4 * (d : ℝ) ^ 4 * (4 : ℝ) ^ d * (K : ℝ) ^ 4 := by
    unfold B
    rw [mul_pow, mul_pow, mul_pow, show ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  have ht2_eq : t ^ 2 = (9 / 10000 : ℝ) * (n : ℝ) ^ 2 * (betaStar ^ 2) ^ d := by
    unfold t
    rw [mul_pow, mul_pow, show (betaStar ^ d) ^ 2 = (betaStar ^ 2) ^ d by
      rw [← pow_mul, mul_comm, pow_mul]]
    ring
  rw [hB2_eq, ht2_eq]
  have hrew : 12 * Real.log (n : ℝ) * ((n : ℝ) * (4 * (d : ℝ) ^ 4 * (4 : ℝ) ^ d * (K : ℝ) ^ 4)) =
      (9 / 10000 : ℝ) * (n : ℝ) * (betaStar ^ 2) ^ d *
        (12 * Real.log (n : ℝ) * (40000 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 *
          ((4 : ℝ) / betaStar ^ 2) ^ d) := by
    rw [div_pow]
    have hbp : (betaStar ^ 2) ^ d ≠ 0 := ne_of_gt (pow_pos (sq_pos_of_pos hbeta_pos) d)
    field_simp [hbp]
    ring
  rw [hrew]
  calc (9 / 10000 : ℝ) * (n : ℝ) * (betaStar ^ 2) ^ d * _
      ≤ (9 / 10000 : ℝ) * (n : ℝ) * (betaStar ^ 2) ^ d * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (9 / 10000 : ℝ) * (n : ℝ) ^ 2 * (betaStar ^ 2) ^ d := by ring

private lemma prob_bad_cappedQ (n d : ℕ) [NeZero n] (hn : N0 ≤ n)
    (hd1 : 1 ≤ d) (hd2 : (d : ℝ) ≤ (3 / 10 : ℝ) * log2Real n) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).prob
      (fun p => 8 * (n : ℝ) * betaStar ^ (2 * d) < cappedQ p.1 p.2 (K_pair n) d) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  classical
  set θ := thetaBlue
  have h0 : 0 ≤ θ := by norm_num [θ, thetaBlue]
  have h1 : θ ≤ 1 := by norm_num [θ, thetaBlue]
  set P := dfaColorProb n θ h0 h1
  set K := K_pair n
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos_real hn
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hbeta_pos : 0 < betaStar := by norm_num [betaStar]
  let f : BinaryDFA n × (Fin n → Bool) → ℝ := fun p => cappedQ p.1 p.2 K d
  have hEf_le : P.expect f ≤ 5 * (n : ℝ) * betaStar ^ (2 * d) :=
    le_trans (P.expect_mono (fun p => cappedQ_le_uncappedQ p.1 p.2 K d))
      (expect_uncappedQ_thetaBlue n d hn hd1 hd2)
  set t : ℝ := 3 * (n : ℝ) * betaStar ^ (2 * d)
  set B : ℝ := 8 * (d : ℝ) ^ 2 * (4 : ℝ) ^ d * (K : ℝ) ^ 3
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := by
      unfold K K_pair
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
    exact_mod_cast this
  have hB_pos : 0 < B := by positivity
  have ht_nonneg : 0 ≤ t := by positivity
  have hmono : P.prob (fun p => 8 * (n : ℝ) * betaStar ^ (2 * d) < f p) ≤
      P.prob (fun p => t ≤ f p - P.expect f) := by
    apply FinProb.prob_mono
    intro p hgt
    dsimp only [t]
    linarith only [hgt, hEf_le]
  have hmc := dfaColorProb_mcdiarmid_upper n θ h0 h1 f hB_pos ht_nonneg
    (fun A A' χ χ' v c hA hχ => cappedQ_diff hd1 A A' χ χ' K v c hA hχ)
  refine le_trans hmono (le_trans hmc ?_)
  rw [show (n : ℝ) ^ (-(12 : ℤ)) = Real.exp (-(12 * Real.log (n : ℝ))) by
    rw [zpow_neg, Real.exp_neg,
      show (12 : ℝ) * Real.log (n : ℝ) = ((12 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn_pos]
    norm_cast]
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hB_pos))]
  have hratio : ((16 : ℝ) / betaStar ^ 4) ^ d ≤ (n : ℝ) ^ ((3 : ℝ) / 7) := by
    have hbase : (16 : ℝ) / betaStar ^ 4 ≤ (2 : ℝ) ^ ((10 : ℝ) / 7) := by
      have hpow7 : ((16 : ℝ) / betaStar ^ 4) ^ (7 : ℕ) ≤ ((2 : ℝ) ^ ((10 : ℝ) / 7)) ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        norm_num [betaStar]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow7
    calc ((16 : ℝ) / betaStar ^ 4) ^ d
        ≤ ((2 : ℝ) ^ ((10 : ℝ) / 7)) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (2 : ℝ) ^ ((10 : ℝ) / 7 * (d : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 7 * log2Real n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd2])
      _ = (n : ℝ) ^ ((3 : ℝ) / 7) := (rpow_eq_two_rpow_log2Real hn _).symm
  have hpoly : 12 * Real.log (n : ℝ) * (64 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 6 ≤
      (n : ℝ) ^ ((4 : ℝ) / 7) := by
    have hlog_le : Real.log (n : ℝ) ≤ (3 / 4 : ℝ) * log2Real n := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hEq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
        unfold log2Real; exact (div_mul_cancel₀ _ (ne_of_gt hlog2_pos)).symm
      rw [hEq]
      have hL0 : 0 ≤ log2Real n := by linarith only [hL]
      linarith only [mul_le_mul_of_nonneg_left log_two_le_three_fourths hL0]
    have hK_le : (K : ℝ) ≤ 2700 * (log2Real n) ^ 3 := K_pair_le_of_ge_N0 hn
    have hLHS : 12 * Real.log (n : ℝ) * (64 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 6 ≤
        (8 * log2Real n) ^ 23 := by
      have hd4 : (d : ℝ) ^ 4 ≤ ((3 / 10 : ℝ) * log2Real n) ^ 4 := pow_le_pow_left₀ (by positivity) hd2 4
      have hK6 : (K : ℝ) ^ 6 ≤ (2700 * (log2Real n) ^ 3) ^ 6 := pow_le_pow_left₀ (by positivity) hK_le 6
      calc 12 * Real.log (n : ℝ) * (64 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 6
          ≤ 12 * ((3 / 4 : ℝ) * log2Real n) * (64 / 9 : ℝ) *
              (((3 / 10 : ℝ) * log2Real n) ^ 4) * ((2700 * (log2Real n) ^ 3) ^ 6) := by gcongr
        _ = (12 * (3 / 4 : ℝ) * (64 / 9 : ℝ) * (3 / 10 : ℝ) ^ 4 * (2700 : ℝ) ^ 6) * (log2Real n) ^ 23 := by ring
        _ ≤ (8 : ℝ) ^ 23 * (log2Real n) ^ 23 := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (8 * log2Real n) ^ 23 := by ring
    have hpow23 := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 4 / 7 by norm_num)
      23 12 (by norm_num) (by norm_num)
    have hlin : 8 * log2Real n ≤
        (2 : ℝ) ^ (12 : ℕ) * (1 + (3 / 5 : ℝ) * (4 / 7 : ℝ) * (log2Real n - 500) / (23 : ℝ)) := by
      have : (2 : ℝ) ^ (12 : ℕ) = 4096 := by norm_num
      rw [this]; linarith only [hL]
    exact le_trans hLHS (le_trans (pow_le_pow_left₀ (by positivity) hlin 23) (by simpa using hpow23))
  have hmul_n : (n : ℝ) ^ ((4 : ℝ) / 7) * (n : ℝ) ^ ((3 : ℝ) / 7) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hmain : 12 * Real.log (n : ℝ) * (64 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 6 *
      ((16 : ℝ) / betaStar ^ 4) ^ d ≤ (n : ℝ) := by
    calc _ ≤ (n : ℝ) ^ ((4 : ℝ) / 7) * (n : ℝ) ^ ((3 : ℝ) / 7) :=
          mul_le_mul hpoly hratio (by positivity) (by positivity)
      _ = (n : ℝ) := hmul_n
  have hB2_eq : B ^ 2 = 64 * (d : ℝ) ^ 4 * (16 : ℝ) ^ d * (K : ℝ) ^ 6 := by
    unfold B
    rw [mul_pow, mul_pow, mul_pow, show ((4 : ℝ) ^ d) ^ 2 = (16 : ℝ) ^ d by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  have ht2_eq : t ^ 2 = 9 * (n : ℝ) ^ 2 * (betaStar ^ 4) ^ d := by
    unfold t
    rw [mul_pow, mul_pow, show (betaStar ^ (2 * d)) ^ 2 = (betaStar ^ 4) ^ d by
      rw [← pow_mul, ← pow_mul]; congr 1; ring]
    ring
  rw [hB2_eq, ht2_eq]
  have hrew : 12 * Real.log (n : ℝ) * ((n : ℝ) * (64 * (d : ℝ) ^ 4 * (16 : ℝ) ^ d * (K : ℝ) ^ 6)) =
      9 * (n : ℝ) * (betaStar ^ 4) ^ d *
        (12 * Real.log (n : ℝ) * (64 / 9 : ℝ) * (d : ℝ) ^ 4 * (K : ℝ) ^ 6 *
          ((16 : ℝ) / betaStar ^ 4) ^ d) := by
    rw [div_pow]
    have hbp : (betaStar ^ 4) ^ d ≠ 0 := ne_of_gt (pow_pos (pow_pos hbeta_pos 4) d)
    field_simp [hbp]
  rw [hrew]
  calc 9 * (n : ℝ) * (betaStar ^ 4) ^ d * _
      ≤ 9 * (n : ℝ) * (betaStar ^ 4) ^ d * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 9 * (n : ℝ) ^ 2 * (betaStar ^ 4) ^ d := by ring

private lemma prob_bad_cappedMergePairsForWord (n d : ℕ) [NeZero n] (hn : N0 ≤ n)
    (hd1 : 1 ≤ d) (hd2 : (d : ℝ) ≤ (3 / 10 : ℝ) * log2Real n) (u : Fin d → Bool) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).prob
      (fun p => (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) <
        ((cappedMergePairsForWord p.1 p.2 (K_pair n) (List.ofFn u)).card : ℝ)) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  classical
  set θ := thetaBlue
  have h0 : 0 ≤ θ := by norm_num [θ, thetaBlue]
  have h1 : θ ≤ 1 := by norm_num [θ, thetaBlue]
  set P := dfaColorProb n θ h0 h1
  set K := K_pair n
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos_real hn
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hbeta_w : betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) =
      θ ^ (2 * (List.ofFn u).count true) := betaStar_mul_wordProbAlpha u
  let f : BinaryDFA n × (Fin n → Bool) → ℝ := fun p =>
    ((cappedMergePairsForWord p.1 p.2 K (List.ofFn u)).card : ℝ)
  -- Expectation upper bound `E[f] ≤ (1/2) * n * θ^{2 #_b(u)}`:
  have hEf_le : P.expect f ≤ (1 / 2 : ℝ) * (n : ℝ) * θ ^ (2 * (List.ofFn u).count true) := by
    let P_lt : Finset (Fin n × Fin n) := Finset.univ.filter (fun q => q.1 < q.2)
    have hP_lt_card : (P_lt.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have hdisj : Disjoint P_lt (P_lt.image Prod.swap) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have h1' : q.1 < q.2 := (Finset.mem_filter.mp hq1).2
        obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hq2
        have h2' : r.1 < r.2 := (Finset.mem_filter.mp hr).2
        rw [← hreq] at h1'; exact lt_asymm h1' h2'
      have h2card : 2 * P_lt.card ≤ n ^ 2 := by
        calc 2 * P_lt.card = P_lt.card + (P_lt.image Prod.swap).card := by
              rw [Finset.card_image_of_injective _ Prod.swap_injective]; omega
          _ = (P_lt ∪ P_lt.image Prod.swap).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
          _ = n ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
      have h2real : 2 * (P_lt.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2card
      linarith only [h2real]
    have hpt : ∀ p : BinaryDFA n × (Fin n → Bool),
        f p ≤ ∑ q ∈ P_lt, if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0 := by
      intro p
      have hsub : cappedMergePairsForWord p.1 p.2 K (List.ofFn u) ⊆
          P_lt.filter (fun q => isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u)) := by
        intro q hq
        have hq' := (Finset.mem_filter.mp hq).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'.1⟩, hq'.2.1⟩
      have hcard := Finset.card_le_card hsub
      have hcast : f p ≤ ((P_lt.filter (fun q => isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u))).card : ℝ) :=
        Nat.cast_le.mpr hcard
      rw [Finset.card_filter, Nat.cast_sum] at hcast
      simpa using hcast
    calc P.expect f
        ≤ P.expect (fun p => ∑ q ∈ P_lt,
            if isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u) then (1 : ℝ) else 0) :=
          P.expect_mono hpt
      _ = ∑ q ∈ P_lt, P.prob (fun p => isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u)) := by
          rw [FinProb.expect_sum]
          apply Finset.sum_congr rfl; intro q _; convert (FinProb.prob_eq_expect_indicator P _).symm
      _ ≤ ∑ _q ∈ P_lt, ((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true)) := by
          apply Finset.sum_le_sum; intro q hq
          have hxy : q.1 ≠ q.2 := ne_of_lt (Finset.mem_filter.mp hq).2
          rw [prob_isSimpleBlueMerge_eq n d hd1 θ h0 h1 hxy u]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hdesc : ((n - 2).descFactorial (2 * d - 1) : ℝ) ≤ (n : ℝ) ^ (2 * d - 1) :=
            le_trans (descFactorial_le_pow _ _) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le n 2) _)
          have hpow : ((n : ℝ)⁻¹) ^ (2 * d) = ((n : ℝ) ^ (2 * d - 1))⁻¹ * (n : ℝ)⁻¹ := by
            calc ((n : ℝ)⁻¹) ^ (2 * d) = ((n : ℝ)⁻¹) ^ ((2 * d - 1) + 1) := by congr 1; omega
              _ = ((n : ℝ)⁻¹) ^ (2 * d - 1) * (n : ℝ)⁻¹ := pow_succ _ _
              _ = ((n : ℝ) ^ (2 * d - 1))⁻¹ * (n : ℝ)⁻¹ := by rw [inv_pow]
          rw [hpow, ← mul_assoc]
          have hle1 : ((n - 2).descFactorial (2 * d - 1) : ℝ) * ((n : ℝ) ^ (2 * d - 1))⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact hdesc
          nlinarith only [hle1, inv_nonneg.mpr (le_of_lt hn_pos)]
      _ = (P_lt.card : ℝ) * ((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 2 / 2) * ((n : ℝ)⁻¹ * θ ^ (2 * (List.ofFn u).count true)) :=
          mul_le_mul_of_nonneg_right hP_lt_card (by positivity)
      _ = (1 / 2 : ℝ) * (n : ℝ) * θ ^ (2 * (List.ofFn u).count true) := by
          field_simp [ne_of_gt hn_pos]
  -- Apply McDiarmid upper tail at `t = (1/20) * n * θ^{2 #_b(u)}`, `B = 2 * d^2 * K^2`:
  set t : ℝ := (1 / 20 : ℝ) * (n : ℝ) * θ ^ (2 * (List.ofFn u).count true)
  set B : ℝ := 2 * (d : ℝ) ^ 2 * (K : ℝ) ^ 2
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := by
      unfold K K_pair
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
    exact_mod_cast this
  have hB_pos : 0 < B := by positivity
  have ht_nonneg : 0 ≤ t := by positivity
  have hmono : P.prob (fun p =>
        (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) < f p) ≤
      P.prob (fun p => t ≤ f p - P.expect f) := by
    apply FinProb.prob_mono
    intro p hgt
    rw [mul_assoc ((11 / 20 : ℝ) * (n : ℝ)), hbeta_w] at hgt
    dsimp only [t]
    linarith only [hgt, hEf_le]
  have hmc := dfaColorProb_mcdiarmid_upper n θ h0 h1 f hB_pos ht_nonneg
    (fun A A' χ χ' v c hA hχ => cappedMergePairsForWord_diff hd1 A A' χ χ' K v c hA hχ u)
  refine le_trans hmono (le_trans hmc ?_)
  rw [show (n : ℝ) ^ (-(12 : ℤ)) = Real.exp (-(12 * Real.log (n : ℝ))) by
    rw [zpow_neg, Real.exp_neg,
      show (12 : ℝ) * Real.log (n : ℝ) = ((12 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn_pos]
    norm_cast]
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hB_pos))]
  -- Since `#_b(u) ≤ d`, `θ^{4 #_b(u)} ≥ (81 / 256)^d ≥ n^{-1/2}`:
  have hcount_le : (List.ofFn u).count true ≤ d := by
    calc (List.ofFn u).count true ≤ (List.ofFn u).length := List.count_le_length
      _ = d := List.length_ofFn
  have htheta_ge : (81 / 256 : ℝ) ^ d ≤ (θ ^ (2 * (List.ofFn u).count true)) ^ 2 := by
    have hpow4 : (θ ^ (2 * (List.ofFn u).count true)) ^ 2 = (θ ^ 4) ^ ((List.ofFn u).count true) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hth4 : θ ^ 4 = (81 / 256 : ℝ) := by norm_num [θ, thetaBlue]
    rw [hpow4, hth4]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcount_le
  have hratio : ((256 : ℝ) / 81) ^ d ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hbase : (256 : ℝ) / 81 ≤ (2 : ℝ) ^ ((5 : ℝ) / 3) := by
      have hpow3 : ((256 : ℝ) / 81) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((5 : ℝ) / 3)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow3
    calc ((256 : ℝ) / 81) ^ d
        ≤ ((2 : ℝ) ^ ((5 : ℝ) / 3)) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (2 : ℝ) ^ ((5 : ℝ) / 3 * (d : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2 * log2Real n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hd2])
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) := (rpow_eq_two_rpow_log2Real hn _).symm
  have hpoly : 12 * Real.log (n : ℝ) * 1600 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 ≤
      (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hlog_le : Real.log (n : ℝ) ≤ (3 / 4 : ℝ) * log2Real n := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hEq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
        unfold log2Real; exact (div_mul_cancel₀ _ (ne_of_gt hlog2_pos)).symm
      rw [hEq]
      have hL0 : 0 ≤ log2Real n := by linarith only [hL]
      linarith only [mul_le_mul_of_nonneg_left log_two_le_three_fourths hL0]
    have hK_le : (K : ℝ) ≤ 2700 * (log2Real n) ^ 3 := K_pair_le_of_ge_N0 hn
    have hLHS : 12 * Real.log (n : ℝ) * 1600 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 ≤ (9 * log2Real n) ^ 17 := by
      have hd4 : (d : ℝ) ^ 4 ≤ ((3 / 10 : ℝ) * log2Real n) ^ 4 := pow_le_pow_left₀ (by positivity) hd2 4
      have hK4 : (K : ℝ) ^ 4 ≤ (2700 * (log2Real n) ^ 3) ^ 4 := pow_le_pow_left₀ (by positivity) hK_le 4
      calc 12 * Real.log (n : ℝ) * 1600 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4
          ≤ 12 * ((3 / 4 : ℝ) * log2Real n) * 1600 *
              (((3 / 10 : ℝ) * log2Real n) ^ 4) * ((2700 * (log2Real n) ^ 3) ^ 4) := by gcongr
        _ = (12 * (3 / 4 : ℝ) * 1600 * (3 / 10 : ℝ) ^ 4 * (2700 : ℝ) ^ 4) * (log2Real n) ^ 17 := by ring
        _ ≤ (9 : ℝ) ^ 17 * (log2Real n) ^ 17 := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (9 * log2Real n) ^ 17 := by ring
    have hpow17 := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 1 / 2 by norm_num)
      17 14 (by norm_num) (by norm_num)
    have hlin : 9 * log2Real n ≤
        (2 : ℝ) ^ (14 : ℕ) * (1 + (3 / 5 : ℝ) * (1 / 2 : ℝ) * (log2Real n - 500) / (17 : ℝ)) := by
      have : (2 : ℝ) ^ (14 : ℕ) = 16384 := by norm_num
      rw [this]; linarith only [hL]
    exact le_trans hLHS (le_trans (pow_le_pow_left₀ (by positivity) hlin 17) (by simpa using hpow17))
  have hmul_n : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hmain : 12 * Real.log (n : ℝ) * 1600 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 *
      ((256 : ℝ) / 81) ^ d ≤ (n : ℝ) := by
    calc _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul hpoly hratio (by positivity) (by positivity)
      _ = (n : ℝ) := hmul_n
  have hB2_eq : B ^ 2 = 4 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 := by unfold B; ring
  have ht2_ge : (1 / 400 : ℝ) * (n : ℝ) ^ 2 * (81 / 256 : ℝ) ^ d ≤ t ^ 2 := by
    unfold t
    rw [mul_pow, mul_pow]
    calc (1 / 400 : ℝ) * (n : ℝ) ^ 2 * (81 / 256 : ℝ) ^ d
        = (1 / 20 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (81 / 256 : ℝ) ^ d := by norm_num
      _ ≤ (1 / 20 : ℝ) ^ 2 * (n : ℝ) ^ 2 * (θ ^ (2 * (List.ofFn u).count true)) ^ 2 :=
          mul_le_mul_of_nonneg_left htheta_ge (by positivity)
  rw [hB2_eq]
  have hrew : 12 * Real.log (n : ℝ) * ((n : ℝ) * (4 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4)) =
      (1 / 400 : ℝ) * (n : ℝ) * (81 / 256 : ℝ) ^ d *
        (12 * Real.log (n : ℝ) * 1600 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 * ((256 : ℝ) / 81) ^ d) := by
    have hinv : (81 / 256 : ℝ) ^ d * ((256 : ℝ) / 81) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    calc 12 * Real.log (n : ℝ) * ((n : ℝ) * (4 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4))
        = (1 / 400 : ℝ) * (n : ℝ) * (12 * Real.log (n : ℝ) * 1600 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4) * 1 := by ring
      _ = (1 / 400 : ℝ) * (n : ℝ) * (12 * Real.log (n : ℝ) * 1600 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4) *
            ((81 / 256 : ℝ) ^ d * ((256 : ℝ) / 81) ^ d) := by rw [hinv]
      _ = _ := by ring
  calc 12 * Real.log (n : ℝ) * ((n : ℝ) * (4 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4))
      = (1 / 400 : ℝ) * (n : ℝ) * (81 / 256 : ℝ) ^ d *
          (12 * Real.log (n : ℝ) * 1600 * (d : ℝ) ^ 4 * (K : ℝ) ^ 4 * ((256 : ℝ) / 81) ^ d) := hrew
    _ ≤ (1 / 400 : ℝ) * (n : ℝ) * (81 / 256 : ℝ) ^ d * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (1 / 400 : ℝ) * (n : ℝ) ^ 2 * (81 / 256 : ℝ) ^ d := by ring
    _ ≤ t ^ 2 := ht2_ge

/-- Theorem 4.3(1): For `n ≥ N₀ = 2^500` and `1 ≤ D ≤ 0.30 log₂ n`, `G_blue(D)` fails on
`G_pre(D, K_pair)` with probability `≤ n^{-10}` under `dfaColorProb n (3/4)`. -/
theorem prob_not_goodBlueEvent (n D : ℕ) [NeZero n] (hn : N0 ≤ n)
    (hD1 : 1 ≤ D) (hD2 : (D : ℝ) ≤ (3 / 10 : ℝ) * log2Real n) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).prob
      (fun p => goodPreimageEvent n D (K_pair n) p.1 ∧ ¬ goodBlueEvent n D p.1 p.2) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  set θ := thetaBlue
  have h0 : 0 ≤ θ := by norm_num [θ, thetaBlue]
  have h1 : θ ≤ 1 := by norm_num [θ, thetaBlue]
  set P := dfaColorProb n θ h0 h1
  set K := K_pair n
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos_real hn
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  -- Union bound over `d ∈ Finset.Icc 1 D`:
  let badD : ℕ → BinaryDFA n × (Fin n → Bool) → Prop := fun d p =>
    (((cappedBlueEdges p.1 p.2 K d).card : ℝ) < (9 / 20 : ℝ) * (n : ℝ) * betaStar ^ d) ∨
    (8 * (n : ℝ) * betaStar ^ (2 * d) < cappedQ p.1 p.2 K d) ∨
    (∃ u : Fin d → Bool,
      (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) <
        ((cappedMergePairsForWord p.1 p.2 K (List.ofFn u)).card : ℝ))
  have hsub : ∀ p : BinaryDFA n × (Fin n → Bool),
      (goodPreimageEvent n D K p.1 ∧ ¬ goodBlueEvent n D p.1 p.2) →
      ∃ d ∈ Finset.Icc 1 D, badD d p := by
    intro p ⟨hpre, hnot⟩
    unfold goodBlueEvent at hnot
    push Not at hnot
    obtain ⟨d, hd1, hdD, hfail⟩ := hnot
    refine ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdD⟩, ?_⟩
    have hcap := capped_eq_on_goodPre (χ := p.2) hpre hdD
    by_cases h1' : (9 / 20 : ℝ) * (n : ℝ) * betaStar ^ d ≤ ((blueGraphEdges p.1 p.2 d).card : ℝ)
    · by_cases h2' : blueGraphQ p.1 p.2 d ≤ 8 * (n : ℝ) * betaStar ^ (2 * d)
      · obtain ⟨u, hu⟩ := hfail h1' h2'
        right; right
        exact ⟨u, by rwa [hcap.2.1 u]⟩
      · right; left
        push Not at h2'
        exact lt_of_lt_of_le h2' hcap.2.2
    · left
      push Not at h1'
      rwa [hcap.1]
  have hper_d : ∀ d ∈ Finset.Icc 1 D,
      P.prob (badD d) ≤ (2 + (2 : ℝ) ^ d) * (n : ℝ) ^ (-(12 : ℤ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
    have hd2 : (d : ℝ) ≤ (3 / 10 : ℝ) * log2Real n :=
      le_trans (Nat.cast_le.mpr hdD) hD2
    have h1' := prob_bad_cappedBlueEdges n d hn hd1 hd2
    have h2' := prob_bad_cappedQ n d hn hd1 hd2
    have h3' : P.prob (fun p => ∃ u : Fin d → Bool,
          (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) <
            ((cappedMergePairsForWord p.1 p.2 K (List.ofFn u)).card : ℝ)) ≤
        (2 : ℝ) ^ d * (n : ℝ) ^ (-(12 : ℤ)) := by
      have heq_ex : (fun p : BinaryDFA n × (Fin n → Bool) =>
            ∃ u : Fin d → Bool,
              (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) <
                ((cappedMergePairsForWord p.1 p.2 K (List.ofFn u)).card : ℝ)) =
          (fun p => ∃ u ∈ (Finset.univ : Finset (Fin d → Bool)),
            (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) <
              ((cappedMergePairsForWord p.1 p.2 K (List.ofFn u)).card : ℝ)) := by
        ext p; simp
      rw [heq_ex]
      calc P.prob (fun p => ∃ u ∈ (Finset.univ : Finset (Fin d → Bool)),
              (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) <
                ((cappedMergePairsForWord p.1 p.2 K (List.ofFn u)).card : ℝ))
          ≤ ∑ u ∈ (Finset.univ : Finset (Fin d → Bool)),
              P.prob (fun p =>
                (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) <
                  ((cappedMergePairsForWord p.1 p.2 K (List.ofFn u)).card : ℝ)) :=
            FinProb.prob_exists_finset_le _ _ _
        _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin d → Bool)), (n : ℝ) ^ (-(12 : ℤ)) :=
            Finset.sum_le_sum (fun u _ => prob_bad_cappedMergePairsForWord n d hn hd1 hd2 u)
        _ = (2 : ℝ) ^ d * (n : ℝ) ^ (-(12 : ℤ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
            simp [Fintype.card_bool, Fintype.card_fin]
    have hunion : P.prob (badD d) ≤
        P.prob (fun p => ((cappedBlueEdges p.1 p.2 K d).card : ℝ) < (9 / 20 : ℝ) * (n : ℝ) * betaStar ^ d) +
        (P.prob (fun p => 8 * (n : ℝ) * betaStar ^ (2 * d) < cappedQ p.1 p.2 K d) +
         P.prob (fun p => ∃ u : Fin d → Bool,
          (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) <
            ((cappedMergePairsForWord p.1 p.2 K (List.ofFn u)).card : ℝ))) :=
      le_trans (FinProb.prob_or_le _ _ _) (add_le_add le_rfl (FinProb.prob_or_le _ _ _))
    linarith only [hunion, h1', h2', h3']
  -- Combine: `∑_{d=1}^D (2 + 2^d) * n^{-12} ≤ D * (2 + 2^D) * n^{-12} ≤ n^2 * n^{-12} = n^{-10}`:
  have hcount : (D : ℝ) * (2 + (2 : ℝ) ^ D) ≤ (n : ℝ) ^ (2 : ℕ) := by
    have htwo_D : (2 : ℝ) ^ D ≤ (n : ℝ) ^ ((3 : ℝ) / 10) := by
      rw [rpow_eq_two_rpow_log2Real hn, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hD2
    have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by
      have hpow := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 1 by norm_num) 1 20 le_rfl (by norm_num)
      simp only [pow_one, Nat.cast_one, div_one, Real.rpow_one] at hpow
      have : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
      linarith only [hD2, hL, hpow, this]
    have h2_le : 2 + (2 : ℝ) ^ D ≤ (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast nat_ge_N0_ge_two hn
      have h1_le : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn2]
      have hpow : (n : ℝ) ^ ((3 : ℝ) / 10) ≤ (n : ℝ) / 2 := by
        have h7 := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 7 / 10 by norm_num) 1 20 le_rfl (by norm_num)
        simp only [pow_one, Nat.cast_one, div_one] at h7
        have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 10) := by
          have : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
          have hnn : 0 ≤ (3 / 5 : ℝ) * (7 / 10 : ℝ) * (log2Real n - 500) := by linarith only [hL]
          nlinarith only [h7, this, hnn]
        have hmul : (n : ℝ) ^ ((3 : ℝ) / 10) * (n : ℝ) ^ ((7 : ℝ) / 10) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hpos3 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 10) := by positivity
        nlinarith only [hge2, hmul, hpos3]
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
        have h4 : 4 ≤ 2 ^ 500 := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ 500 := Nat.pow_le_pow_right (by decide) (by decide)
        exact_mod_cast le_trans h4 hn
      linarith only [htwo_D, hpow, hn4]
    calc (D : ℝ) * (2 + (2 : ℝ) ^ D) ≤ (n : ℝ) * (n : ℝ) :=
          mul_le_mul hD_le_n h2_le (by positivity) (by positivity)
      _ = (n : ℝ) ^ (2 : ℕ) := by ring
  calc P.prob (fun p => goodPreimageEvent n D K p.1 ∧ ¬ goodBlueEvent n D p.1 p.2)
      ≤ P.prob (fun p => ∃ d ∈ Finset.Icc 1 D, badD d p) := FinProb.prob_mono _ hsub
    _ ≤ ∑ d ∈ Finset.Icc 1 D, P.prob (badD d) := FinProb.prob_exists_finset_le _ _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 D, (2 + (2 : ℝ) ^ d) * (n : ℝ) ^ (-(12 : ℤ)) :=
        Finset.sum_le_sum hper_d
    _ ≤ ∑ _d ∈ Finset.Icc 1 D, (2 + (2 : ℝ) ^ D) * (n : ℝ) ^ (-(12 : ℤ)) := by
        apply Finset.sum_le_sum; intro d hd
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hdD : d ≤ D := (Finset.mem_Icc.mp hd).2
        have hpow : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hdD
        linarith only [hpow]
    _ = ((Finset.Icc 1 D).card : ℝ) * ((2 + (2 : ℝ) ^ D) * (n : ℝ) ^ (-(12 : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((D : ℝ) * (2 + (2 : ℝ) ^ D)) * (n : ℝ) ^ (-(12 : ℤ)) := by
        rw [Nat.card_Icc, show D + 1 - 1 = D by omega]; ring
    _ ≤ (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-(12 : ℤ)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (n : ℝ) ^ (-(10 : ℤ)) := by
        rw [← zpow_natCast (n : ℝ) 2, ← zpow_add₀ (ne_of_gt hn_pos)]
        norm_num

/-- `G_blue`-measurable ordered dense blue pair-sync set `S_{d₁}^ord` (Theorem 4.3(2)). -/
noncomputable def denseBlueSyncSet {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d₁ : ℕ) :
    Finset (Fin n × Fin n) :=
  open Classical in
  Finset.univ.filter (fun p =>
    p.1 = p.2 ∨ ∃ u : Fin d₁ → Bool,
      isBlueSafe A χ (List.ofFn u) p.1 ∧
      isBlueSafe A χ (List.ofFn u) p.2 ∧
      applyWord A (List.ofFn u) p.1 = applyWord A (List.ofFn u) p.2)

private lemma prob_no_simpleBlueMerge_d1Pair (n : ℕ) [NeZero n] (hn : N0 ≤ n)
    (h0 : 0 ≤ 1 - p0Pair n) (h1 : 1 - p0Pair n ≤ 1)
    {x y : Fin n} (hxy : x ≠ y) :
    (dfaColorProb n (1 - p0Pair n) h0 h1).prob (fun p =>
      ¬ ∃ u : Fin (d1Pair n) → Bool,
        isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 25) := by
  classical
  set d₁ := d1Pair n
  set p₀ := p0Pair n
  set θ := 1 - p₀
  set β₁ := 1 + θ ^ 2
  set P := dfaColorProb n θ h0 h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos_real hn
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hd1_le : (d₁ : ℝ) ≤ (23 / 20 : ℝ) * log2Real n :=
    Nat.floor_le (by positivity)
  have hd1_gt : (23 / 20 : ℝ) * log2Real n - 1 < (d₁ : ℝ) :=
    Nat.sub_one_lt_floor _
  have hd1_ge1 : 1 ≤ d₁ := by
    have : (1 : ℝ) ≤ (d₁ : ℝ) := by linarith
    exact_mod_cast this
  -- Power bounds via `pow_linear_le_rpow_of_ge_N0`:
  have hL_le_rpow003 : 65 * log2Real n ≤ (n : ℝ) ^ ((3 : ℝ) / 100) := by
    have hpow := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 3 / 100 by norm_num)
      1 15 le_rfl (by norm_num)
    simp only [pow_one, Nat.cast_one, div_one] at hpow
    have hlin : 65 * log2Real n ≤
        (2 : ℝ) ^ (15 : ℕ) * (1 + (3 / 5 : ℝ) * (3 / 100 : ℝ) * (log2Real n - 500)) := by
      have : (2 : ℝ) ^ (15 : ℕ) = 32768 := by norm_num
      rw [this]; linarith
    exact le_trans hlin hpow
  have hL_le_rpow015 : 1000 * log2Real n ≤ (n : ℝ) ^ ((3 : ℝ) / 20) := by
    have hpow := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 3 / 20 by norm_num)
      1 20 le_rfl (by norm_num)
    simp only [pow_one, Nat.cast_one, div_one] at hpow
    have hlin : 1000 * log2Real n ≤
        (2 : ℝ) ^ (20 : ℕ) * (1 + (3 / 5 : ℝ) * (3 / 20 : ℝ) * (log2Real n - 500)) := by
      have : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
      rw [this]; linarith
    exact le_trans hlin hpow
  have hL4_le_rpow085 : 16 * (log2Real n) ^ 4 ≤ (n : ℝ) ^ ((17 : ℝ) / 20) := by
    have hpow := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 17 / 20 by norm_num)
      4 20 (by norm_num) (by norm_num)
    have hlin : 2 * log2Real n ≤
        (2 : ℝ) ^ (20 : ℕ) * (1 + (3 / 5 : ℝ) * (17 / 20 : ℝ) * (log2Real n - 500) / (4 : ℝ)) := by
      have : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
      rw [this]; linarith
    calc 16 * (log2Real n) ^ 4 = (2 * log2Real n) ^ 4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlin 4
      _ ≤ (n : ℝ) ^ ((17 : ℝ) / 20) := by simpa using hpow
  have hp0_pos : 0 < p₀ := Real.rpow_pos_of_pos hn_pos _
  have hp0_eq : p₀ = ((n : ℝ) ^ ((3 : ℝ) / 20))⁻¹ := by
    unfold p₀ p0Pair
    rw [show -(3 : ℝ) / 20 = -((3 : ℝ) / 20) by ring, Real.rpow_neg (le_of_lt hn_pos)]
  have hd1_p0_le : (d₁ : ℝ) * p₀ ≤ (1 / 100 : ℝ) := by
    rw [hp0_eq, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    linarith
  have hp0_le : p₀ ≤ (1 / 100 : ℝ) := by
    have hd1_1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd1_ge1
    nlinarith only [hd1_p0_le, hd1_1, hp0_pos]
  have hd1_4_div_n : 8 * (d₁ : ℝ) ^ 4 / (n : ℝ) ≤ p₀ := by
    rw [div_le_iff₀ hn_pos]
    have hpow_n : p₀ * (n : ℝ) = (n : ℝ) ^ ((17 : ℝ) / 20) := by
      unfold p₀ p0Pair
      rw [← Real.rpow_add_one (ne_of_gt hn_pos)]
      congr 1; norm_num
    rw [hpow_n]
    have hd1_4 : (d₁ : ℝ) ^ 4 ≤ ((23 / 20 : ℝ) * log2Real n) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hd1_le 4
    have hcoeff : 8 * ((23 / 20 : ℝ) * log2Real n) ^ 4 ≤ 16 * (log2Real n) ^ 4 := by
      have : 8 * (23 / 20 : ℝ) ^ 4 ≤ 16 := by norm_num
      calc 8 * ((23 / 20 : ℝ) * log2Real n) ^ 4
          = (8 * (23 / 20 : ℝ) ^ 4) * (log2Real n) ^ 4 := by ring
        _ ≤ 16 * (log2Real n) ^ 4 :=
            mul_le_mul_of_nonneg_right this (by positivity)
    linarith only [hd1_4, hcoeff, hL4_le_rpow085]
  have hnd1 : 2 * d₁ + 1 ≤ n := by
    have hle : (2 * (d₁ : ℝ) + 1) ≤ (n : ℝ) := by
      have h1 : (2 * (d₁ : ℝ) + 1) ≤ 8 * (d₁ : ℝ) ^ 4 := by
        have hd1_1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd1_ge1
        have hsq : (d₁ : ℝ) ≤ (d₁ : ℝ) ^ 4 := by
          calc (d₁ : ℝ) = (d₁ : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (d₁ : ℝ) ^ 4 := pow_le_pow_right₀ hd1_1 (by norm_num)
        nlinarith only [hd1_1, hsq]
      have h2 : 8 * (d₁ : ℝ) ^ 4 ≤ p₀ * (n : ℝ) := (div_le_iff₀ hn_pos).mp hd1_4_div_n
      nlinarith only [h1, h2, hp0_le, hn_pos]
    exact_mod_cast hle
  -- `2^{d₁}` bounds in terms of `n^{23/20}`:
  have htwo_d1_le : (2 : ℝ) ^ d₁ ≤ (n : ℝ) ^ ((23 : ℝ) / 20) := by
    rw [rpow_eq_two_rpow_log2Real hn, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1_le
  have htwo_d1_ge : (1 / 2 : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 20) ≤ (2 : ℝ) ^ d₁ := by
    rw [rpow_eq_two_rpow_log2Real hn, ← Real.rpow_natCast]
    have hdiv : (1 / 2 : ℝ) * (2 : ℝ) ^ ((23 : ℝ) / 20 * log2Real n) =
        (2 : ℝ) ^ ((23 : ℝ) / 20 * log2Real n - 1) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring
    rw [hdiv]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hd1_gt)
  -- `β₁` bounds:
  have hbeta1_ge : 2 * (1 - p₀) ≤ β₁ := by
    unfold β₁ θ; nlinarith only [sq_nonneg p₀]
  have hbeta1_pos : 0 < β₁ := by linarith only [hbeta1_ge, hp0_le]
  have hbeta1_pow_ge : (1 - (d₁ : ℝ) * p₀) * (2 : ℝ) ^ d₁ ≤ β₁ ^ d₁ := by
    have hbern : 1 - (d₁ : ℝ) * p₀ ≤ (1 - p₀) ^ d₁ := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p₀ by linarith only [hp0_le]) d₁
      rw [show (1 : ℝ) + -p₀ = 1 - p₀ by ring] at h
      linarith only [h]
    calc (1 - (d₁ : ℝ) * p₀) * (2 : ℝ) ^ d₁
        ≤ (1 - p₀) ^ d₁ * (2 : ℝ) ^ d₁ :=
          mul_le_mul_of_nonneg_right hbern (by positivity)
      _ = (2 * (1 - p₀)) ^ d₁ := by rw [← mul_pow]; ring
      _ ≤ β₁ ^ d₁ := pow_le_pow_left₀ (by linarith only [hp0_le]) hbeta1_ge d₁
  have hratio_beta1 : (2 : ℝ) ^ d₁ / β₁ ^ d₁ ≤ 1 + 2 * (d₁ : ℝ) * p₀ := by
    rw [div_le_iff₀ (pow_pos hbeta1_pos _)]
    have hdp0_nonneg : 0 ≤ (d₁ : ℝ) * p₀ := by positivity
    have h1 : (1 : ℝ) ≤ (1 + 2 * (d₁ : ℝ) * p₀) * (1 - (d₁ : ℝ) * p₀) := by
      nlinarith only [hd1_p0_le, hdp0_nonneg]
    calc (2 : ℝ) ^ d₁ = 1 * (2 : ℝ) ^ d₁ := (one_mul _).symm
      _ ≤ ((1 + 2 * (d₁ : ℝ) * p₀) * (1 - (d₁ : ℝ) * p₀)) * (2 : ℝ) ^ d₁ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 + 2 * (d₁ : ℝ) * p₀) * ((1 - (d₁ : ℝ) * p₀) * (2 : ℝ) ^ d₁) := by ring
      _ ≤ (1 + 2 * (d₁ : ℝ) * p₀) * β₁ ^ d₁ :=
          mul_le_mul_of_nonneg_left hbeta1_pow_ge (by positivity)
  -- `F = (n-2).descFactorial (2*d₁-1) / n^(2*d₁-1)` bounds:
  set F : ℝ := ((n - 2).descFactorial (2 * d₁ - 1) : ℝ) / (n : ℝ) ^ (2 * d₁ - 1)
  have hF_ge : 1 - p₀ ≤ F := by
    have h1 := descFactorial_div_pow_ge n d₁ hd1_ge1 hnd1
    have h2 : (2 * (d₁ : ℝ) + 1) * (d₁ : ℝ) ≤ 8 * (d₁ : ℝ) ^ 4 := by
      have hd1_1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd1_ge1
      have hsq : (d₁ : ℝ) ^ 2 ≤ (d₁ : ℝ) ^ 4 := pow_le_pow_right₀ hd1_1 (by norm_num)
      nlinarith only [hd1_1, hsq]
    have h3 : (2 * (d₁ : ℝ) + 1) * (d₁ : ℝ) / (n : ℝ) ≤ p₀ :=
      le_trans (div_le_div_of_nonneg_right h2 (le_of_lt hn_pos)) hd1_4_div_n
    linarith only [h1, h3]
  have hF_pos : 0 < F := by linarith only [hF_ge, hp0_le]
  -- Define `X(p) := ∑ u : Fin d₁ → Bool, if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) then 1 else 0`.
  let X : BinaryDFA n × (Fin n → Bool) → ℝ := fun p =>
    ∑ u : Fin d₁ → Bool, if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) then (1 : ℝ) else 0
  have hX_nonneg : ∀ p, 0 ≤ X p := fun p =>
    Finset.sum_nonneg (fun u _ => by split_ifs <;> norm_num)
  -- First moment `E[X] = F * β₁^{d₁} / n`:
  have hEX : P.expect X = F * β₁ ^ d₁ / (n : ℝ) := by
    simp only [X]
    rw [FinProb.expect_sum]
    have hterm : ∀ u : Fin d₁ → Bool,
        P.expect (fun p => if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) then (1 : ℝ) else 0) =
          (F / (n : ℝ)) * θ ^ (2 * (List.ofFn u).count true) := by
      intro u
      rw [← FinProb.prob_eq_expect_indicator,
        prob_isSimpleBlueMerge_eq n d₁ hd1_ge1 θ h0 h1 hxy u]
      have hpow_eq : ((n : ℝ)⁻¹) ^ (2 * d₁) = ((n : ℝ) ^ (2 * d₁ - 1))⁻¹ * (n : ℝ)⁻¹ := by
        calc ((n : ℝ)⁻¹) ^ (2 * d₁)
            = ((n : ℝ)⁻¹) ^ ((2 * d₁ - 1) + 1) := by congr 1; omega
          _ = ((n : ℝ)⁻¹) ^ (2 * d₁ - 1) * (n : ℝ)⁻¹ := pow_succ _ _
          _ = ((n : ℝ) ^ (2 * d₁ - 1))⁻¹ * (n : ℝ)⁻¹ := by rw [inv_pow]
      rw [hpow_eq]
      unfold F
      ring
    simp_rw [hterm, ← Finset.mul_sum, sum_theta_sq_count_true]
    ring
  have hEX_ge : (1 / 3 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 20) ≤ P.expect X := by
    rw [hEX]
    have hβ_ge : (99 / 200 : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 20) ≤ β₁ ^ d₁ := by
      calc (99 / 200 : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 20)
          = (99 / 100 : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 20)) := by ring
        _ ≤ (1 - (d₁ : ℝ) * p₀) * (2 : ℝ) ^ d₁ :=
            mul_le_mul (by linarith) htwo_d1_ge (by positivity) (by linarith)
        _ ≤ β₁ ^ d₁ := hbeta1_pow_ge
    have hF99 : (99 / 100 : ℝ) ≤ F := by linarith
    have hnum : (1 / 3 : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 20) ≤ F * β₁ ^ d₁ := by
      calc (1 / 3 : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 20)
          ≤ ((99 / 100 : ℝ) * (99 / 200 : ℝ)) * (n : ℝ) ^ ((23 : ℝ) / 20) := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (99 / 100 : ℝ) * ((99 / 200 : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 20)) := by ring
        _ ≤ F * β₁ ^ d₁ := mul_le_mul hF99 hβ_ge (by positivity) (by positivity)
    rw [le_div_iff₀ hn_pos]
    have hpow_mul : (n : ℝ) ^ ((3 : ℝ) / 20) * (n : ℝ) = (n : ℝ) ^ ((23 : ℝ) / 20) := by
      rw [← Real.rpow_add_one (ne_of_gt hn_pos)]
      congr 1; norm_num
    linarith [hpow_mul]
  have hEX_pos : 0 < P.expect X := lt_of_lt_of_le (by positivity) hEX_ge
  -- Second moment `E[X²] ≤ E[X] * (1 + 2^{d₁} * (n⁻¹ + 8 d₁⁴ n⁻²))`:
  have hEX2 : P.expect (fun p => X p ^ 2) ≤
      P.expect X * (1 + (2 : ℝ) ^ d₁ * ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
    have hX2_eq : ∀ p, X p ^ 2 =
        X p + ∑ u : Fin d₁ → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
          (if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
              isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) then (1 : ℝ) else 0) := by
      intro p
      simp only [X, sq]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hinner : ∀ u : Fin d₁ → Bool,
          (∑ v : Fin d₁ → Bool,
            (if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) then (1 : ℝ) else 0) *
            (if isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) then (1 : ℝ) else 0)) =
          (if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) then (1 : ℝ) else 0) +
          ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
            (if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) then (1 : ℝ) else 0) := by
        intro u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        congr 1
        · split_ifs <;> norm_num
        · rw [show Finset.univ.erase u = Finset.univ.filter (fun v => v ≠ u) by
            ext v; simp]
          apply Finset.sum_congr rfl
          intro v _
          split_ifs <;> simp_all
      rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_add_distrib]
    simp_rw [hX2_eq]
    rw [FinProb.expect_add]
    have hcross :
        P.expect (fun p => ∑ u : Fin d₁ → Bool, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
          if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
              isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) then (1 : ℝ) else 0) ≤
        P.expect X * ((2 : ℝ) ^ d₁ * ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
      rw [FinProb.expect_sum]
      have hu_bound : ∀ u : Fin d₁ → Bool,
          P.expect (fun p => ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
            if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) then (1 : ℝ) else 0) ≤
          P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
            ((2 : ℝ) ^ d₁ * ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
        intro u
        rw [FinProb.expect_sum]
        calc ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
              P.expect (fun p => if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) then (1 : ℝ) else 0)
            = ∑ v ∈ Finset.univ.filter (fun v => v ≠ u),
              P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) ∧
                isSimpleBlueMerge p.1 p.2 x y (List.ofFn v)) := by
              apply Finset.sum_congr rfl; intro v _
              convert (FinProb.prob_eq_expect_indicator P _).symm
          _ ≤ ∑ _v ∈ Finset.univ.filter (fun v => v ≠ u),
              P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
                ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2) := by
              apply Finset.sum_le_sum
              intro v hv
              have huv : u ≠ v := (Finset.mem_filter.mp hv).2.symm
              exact prob_double_witness n d₁ hd1_ge1 θ h0 h1 hxy huv
          _ = ((Finset.univ.filter (fun v : Fin d₁ → Bool => v ≠ u)).card : ℝ) *
              (P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
                ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ d₁ *
              (P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
                ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (mul_nonneg (FinProb.prob_nonneg _ _) (by positivity))
              have hcard : (Finset.univ.filter (fun v : Fin d₁ → Bool => v ≠ u)).card ≤ 2 ^ d₁ := by
                calc (Finset.univ.filter (fun v : Fin d₁ → Bool => v ≠ u)).card
                    ≤ (Finset.univ : Finset (Fin d₁ → Bool)).card := Finset.card_filter_le _ _
                  _ = 2 ^ d₁ := by simp [Fintype.card_bool, Fintype.card_fin]
              exact_mod_cast hcard
          _ = P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
                ((2 : ℝ) ^ d₁ * ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by ring
      calc ∑ u : Fin d₁ → Bool, _
          ≤ ∑ u : Fin d₁ → Bool,
              P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) *
                ((2 : ℝ) ^ d₁ * ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) :=
            Finset.sum_le_sum (fun u _ => hu_bound u)
        _ = (∑ u : Fin d₁ → Bool,
              P.prob (fun p => isSimpleBlueMerge p.1 p.2 x y (List.ofFn u))) *
              ((2 : ℝ) ^ d₁ * ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) :=
            (Finset.sum_mul _ _ _).symm
        _ = P.expect X * ((2 : ℝ) ^ d₁ * ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) := by
            congr 1
            simp only [X, FinProb.expect_sum]
            apply Finset.sum_congr rfl
            intro u _
            convert FinProb.prob_eq_expect_indicator P _
    rw [mul_add, mul_one]
    exact add_le_add le_rfl hcross
  -- Apply Paley–Zygmund at `θ = 0`:
  have hpz := FinProb.paley_zygmund P hX_nonneg le_rfl zero_le_one
  simp only [sub_zero, one_pow, one_mul, zero_mul] at hpz
  have hEX2_pos : 0 < P.expect (fun p => X p ^ 2) := by
    by_contra hle
    push Not at hle
    have hpos_sq : 0 < (P.expect X) ^ 2 := sq_pos_of_pos hEX_pos
    have hmul_le : P.expect (fun p => X p ^ 2) * P.prob (fun p => 0 < X p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (FinProb.prob_nonneg _ _)
    linarith
  have hprob_pos_ge : (P.expect X) ^ 2 / P.expect (fun p => X p ^ 2) ≤ P.prob (fun p => 0 < X p) :=
    (div_le_iff₀ hEX2_pos).mpr (by linarith)
  have hprob_zero_eq :
      P.prob (fun p => ¬ ∃ u : Fin d₁ → Bool, isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)) =
      1 - P.prob (fun p => 0 < X p) := by
    rw [← FinProb.prob_not]
    congr 1; ext p
    constructor
    · intro hnot hpos
      have hex : ∃ u : Fin d₁ → Bool,
          0 < (if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) then (1 : ℝ) else 0) := by
        by_contra hall
        push Not at hall
        have hsum0 : X p ≤ 0 := Finset.sum_nonpos (fun u _ => hall u)
        linarith
      obtain ⟨u, hu⟩ := hex
      by_cases hm : isSimpleBlueMerge p.1 p.2 x y (List.ofFn u)
      · exact hnot ⟨u, hm⟩
      · simp [hm] at hu
    · intro hnot ⟨u, hu⟩
      apply hnot
      have hterm_pos : (0 : ℝ) <
          (if isSimpleBlueMerge p.1 p.2 x y (List.ofFn u) then (1 : ℝ) else 0) := by
        simp [hu]
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum
          (f := fun v : Fin d₁ → Bool =>
            if isSimpleBlueMerge p.1 p.2 x y (List.ofFn v) then (1 : ℝ) else 0)
          (fun v _ => by split_ifs <;> norm_num) (Finset.mem_univ u))
  -- Bound `1 - (E[X])² / E[X²] ≤ E[X²] / (E[X])² - 1`:
  have hratio_le : 1 - (P.expect X) ^ 2 / P.expect (fun p => X p ^ 2) ≤
      P.expect (fun p => X p ^ 2) / (P.expect X) ^ 2 - 1 := by
    have hEX2_ge : (P.expect X) ^ 2 ≤ P.expect (fun p => X p ^ 2) := by
      calc (P.expect X) ^ 2 ≤ P.expect (fun p => X p ^ 2) * P.prob (fun p => 0 < X p) := hpz
        _ ≤ P.expect (fun p => X p ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (FinProb.prob_le_one _ _) (le_of_lt hEX2_pos)
        _ = P.expect (fun p => X p ^ 2) := mul_one _
    have hdiff_nonneg : 0 ≤ P.expect (fun p => X p ^ 2) - (P.expect X) ^ 2 := by linarith
    calc 1 - (P.expect X) ^ 2 / P.expect (fun p => X p ^ 2)
        = (P.expect (fun p => X p ^ 2) - (P.expect X) ^ 2) / P.expect (fun p => X p ^ 2) := by
          field_simp [ne_of_gt hEX2_pos]
      _ ≤ (P.expect (fun p => X p ^ 2) - (P.expect X) ^ 2) / (P.expect X) ^ 2 :=
          div_le_div_of_nonneg_left hdiff_nonneg (sq_pos_of_pos hEX_pos) hEX2_ge
      _ = P.expect (fun p => X p ^ 2) / (P.expect X) ^ 2 - 1 := by
          field_simp [ne_of_gt (sq_pos_of_pos hEX_pos)]
  -- Bound `E[X²] / (E[X])² - 1 ≤ (2 d₁ + 7) * p₀ ≤ (1/2) n^{-3/25}`:
  have hEX2_div_le : P.expect (fun p => X p ^ 2) / (P.expect X) ^ 2 ≤
      3 * p₀ + (1 + 2 * (d₁ : ℝ) * p₀) * (1 + 3 * p₀) := by
    have h1 : P.expect (fun p => X p ^ 2) / (P.expect X) ^ 2 ≤
        (P.expect X)⁻¹ +
          ((2 : ℝ) ^ d₁ / β₁ ^ d₁) * ((1 + 8 * (d₁ : ℝ) ^ 4 / (n : ℝ)) / F) := by
      have hdiv := div_le_div_of_nonneg_right hEX2 (le_of_lt (sq_pos_of_pos hEX_pos))
      refine le_trans hdiv ?_
      have heq :
          P.expect X * (1 + (2 : ℝ) ^ d₁ * ((n : ℝ)⁻¹ + 8 * (d₁ : ℝ) ^ 4 * ((n : ℝ)⁻¹) ^ 2)) /
            (P.expect X) ^ 2 =
          (P.expect X)⁻¹ +
            ((2 : ℝ) ^ d₁ / β₁ ^ d₁) * ((1 + 8 * (d₁ : ℝ) ^ 4 / (n : ℝ)) / F) := by
        have hEX_ne : P.expect X ≠ 0 := ne_of_gt hEX_pos
        have hF_ne : F ≠ 0 := ne_of_gt hF_pos
        have hβ_ne : β₁ ^ d₁ ≠ 0 := ne_of_gt (pow_pos hbeta1_pos _)
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        rw [hEX]
        field_simp [hF_ne, hβ_ne, hn_ne]
      exact le_of_eq heq
    have hinv_EX : (P.expect X)⁻¹ ≤ 3 * p₀ := by
      rw [inv_le_iff_one_le_mul₀ hEX_pos]
      calc (1 : ℝ) = (3 * p₀) * ((1 / 3 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 20)) := by
            rw [hp0_eq]
            have hpos := Real.rpow_pos_of_pos hn_pos ((3 : ℝ) / 20)
            field_simp [ne_of_gt hpos]
        _ ≤ (3 * p₀) * P.expect X := mul_le_mul_of_nonneg_left hEX_ge (by positivity)
    have hfrac : (1 + 8 * (d₁ : ℝ) ^ 4 / (n : ℝ)) / F ≤ 1 + 3 * p₀ := by
      rw [div_le_iff₀ hF_pos]
      calc 1 + 8 * (d₁ : ℝ) ^ 4 / (n : ℝ) ≤ 1 + p₀ := by linarith only [hd1_4_div_n]
        _ ≤ (1 + 3 * p₀) * (1 - p₀) := by nlinarith only [hp0_pos, hp0_le]
        _ ≤ (1 + 3 * p₀) * F := mul_le_mul_of_nonneg_left hF_ge (by positivity)
    have hprod : ((2 : ℝ) ^ d₁ / β₁ ^ d₁) * ((1 + 8 * (d₁ : ℝ) ^ 4 / (n : ℝ)) / F) ≤
        (1 + 2 * (d₁ : ℝ) * p₀) * (1 + 3 * p₀) :=
      mul_le_mul hratio_beta1 hfrac (by positivity) (by positivity)
    linarith only [h1, hinv_EX, hprod]
  have hfinal_p0 : (2 * (d₁ : ℝ) + 7) * p₀ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 25) := by
    have hmul_pow : (n : ℝ) ^ (-(3 : ℝ) / 25) = p₀ * (n : ℝ) ^ ((3 : ℝ) / 100) := by
      unfold p₀ p0Pair
      rw [← Real.rpow_add hn_pos]
      congr 1; norm_num
    rw [hmul_pow]
    have hlin : 2 * (d₁ : ℝ) + 7 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 100) := by
      linarith only [hd1_le, hL, hL_le_rpow003]
    calc (2 * (d₁ : ℝ) + 7) * p₀
        ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 100)) * p₀ :=
          mul_le_mul_of_nonneg_right hlin (le_of_lt hp0_pos)
      _ = (1 / 2 : ℝ) * (p₀ * (n : ℝ) ^ ((3 : ℝ) / 100)) := by ring
  rw [hprob_zero_eq]
  have hquad : (1 + 2 * (d₁ : ℝ) * p₀) * (1 + 3 * p₀) - 1 ≤ (2 * (d₁ : ℝ) + 4) * p₀ := by
    nlinarith only [hd1_p0_le, hp0_pos]
  linarith only [hprob_pos_ge, hratio_le, hEX2_div_le, hquad, hfinal_p0]

/-- Theorem 4.3(2): Direct 2-color dense blue pair-sync at `p₀ = n^{-0.15}`, `θ = 1 - p₀`,
`d₁ = ⌊1.15 log₂ n⌋`: `|[n]² \ S_{d₁}^ord| > 2 n^{1.88}` on `G_pre(d₁, K_pair)` fails with
probability `≤ n^{-10}` for `n ≥ N₀`. -/
theorem prob_not_denseBlueSync (n : ℕ) [NeZero n] (hn : N0 ≤ n)
    (h0 : 0 ≤ 1 - p0Pair n) (h1 : 1 - p0Pair n ≤ 1) :
    (dfaColorProb n (1 - p0Pair n) h0 h1).prob (fun p =>
      goodPreimageEvent n (d1Pair n) (K_pair n) p.1 ∧
      2 * (n : ℝ) ^ ((47 : ℝ) / 25) <
        ((Finset.univ \ denseBlueSyncSet p.1 p.2 (d1Pair n)).card : ℝ)) ≤
      (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  set d₁ := d1Pair n
  set K := K_pair n
  set θ := 1 - p0Pair n
  set P := dfaColorProb n θ h0 h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := nat_ge_N0_pos_real hn
  have hL : (500 : ℝ) ≤ log2Real n := log2Real_ge_500 hn
  have hd1_le : (d₁ : ℝ) ≤ (23 / 20 : ℝ) * log2Real n := Nat.floor_le (by positivity)
  have hd1_gt : (23 / 20 : ℝ) * log2Real n - 1 < (d₁ : ℝ) := Nat.sub_one_lt_floor _
  have hd1_ge1 : 1 ≤ d₁ := by
    have : (1 : ℝ) ≤ (d₁ : ℝ) := by linarith
    exact_mod_cast this
  have hd1_le_Dpair : d₁ ≤ D_pair n := by
    have hle : (d₁ : ℝ) ≤ (D_pair n : ℝ) := by
      have hDp : 9 * log2Real n ≤ (D_pair n : ℝ) := Nat.le_ceil _
      linarith
    exact_mod_cast hle
  -- Set of strictly ordered pairs `P_lt = {(x, y) | x < y}`:
  let P_lt : Finset (Fin n × Fin n) := Finset.univ.filter (fun q => q.1 < q.2)
  have hP_lt_card : (P_lt.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hdisj : Disjoint P_lt (P_lt.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have h1' : q.1 < q.2 := (Finset.mem_filter.mp hq1).2
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hq2
      have h2' : r.1 < r.2 := (Finset.mem_filter.mp hr).2
      rw [← hreq] at h1'
      exact lt_asymm h1' h2'
    have hcard_swap : (P_lt.image Prod.swap).card = P_lt.card :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have h2card : 2 * P_lt.card ≤ n ^ 2 := by
      calc 2 * P_lt.card = P_lt.card + (P_lt.image Prod.swap).card := by omega
        _ = (P_lt ∪ P_lt.image Prod.swap).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
        _ = n ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
    have h2real : 2 * (P_lt.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2card
    linarith
  -- Deterministic bound: `|univ \ denseBlueSyncSet| ≤ 2 * (P_lt.card - (cappedBlueEdges A χ K d₁).card)`
  have hdet : ∀ p : BinaryDFA n × (Fin n → Bool),
      ((Finset.univ \ denseBlueSyncSet p.1 p.2 d₁).card : ℝ) ≤
        2 * ((P_lt.card : ℝ) - ((cappedBlueEdges p.1 p.2 K d₁).card : ℝ)) := by
    intro p
    let miss := Finset.univ \ denseBlueSyncSet p.1 p.2 d₁
    let miss_lt := miss.filter (fun q => q.1 < q.2)
    let miss_gt := miss.filter (fun q => q.2 < q.1)
    have hmiss_sub : miss ⊆ miss_lt ∪ miss_gt := by
      intro q hq
      have hnot : q ∉ denseBlueSyncSet p.1 p.2 d₁ := (Finset.mem_sdiff.mp hq).2
      have hne : q.1 ≠ q.2 := by
        intro heq
        apply hnot
        simp only [denseBlueSyncSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inl heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hgt⟩)
    have hgt_card : miss_gt.card ≤ miss_lt.card := by
      have hsub_swap : miss_gt.image Prod.swap ⊆ miss_lt := by
        intro q hq
        obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hq
        have hr_miss := (Finset.mem_filter.mp hr).1
        have hr_gt := (Finset.mem_filter.mp hr).2
        subst hreq
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hr_gt⟩
        intro hmem
        apply (Finset.mem_sdiff.mp hr_miss).2
        simp only [denseBlueSyncSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        rcases hmem with heq | ⟨u, hu1, hu2, hueq⟩
        · exact Or.inl heq.symm
        · exact Or.inr ⟨u, hu2, hu1, hueq.symm⟩
      rw [← Finset.card_image_of_injective miss_gt Prod.swap_injective]
      exact Finset.card_le_card hsub_swap
    have hmiss_lt_disj : Disjoint miss_lt (cappedBlueEdges p.1 p.2 K d₁) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq1).1).2
      obtain ⟨_, u, hu⟩ := (Finset.mem_filter.mp hq2).2
      apply hnot
      simp only [denseBlueSyncSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨u, hu.1.2.1, hu.1.2.2.1, hu.1.2.2.2.1⟩
    have hmiss_lt_union : miss_lt ∪ cappedBlueEdges p.1 p.2 K d₁ ⊆ P_lt := by
      intro q hq
      rcases Finset.mem_union.mp hq with h1' | h2'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1').2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2').2.1⟩
    have hcard_lt : miss_lt.card + (cappedBlueEdges p.1 p.2 K d₁).card ≤ P_lt.card := by
      rw [← Finset.card_union_of_disjoint hmiss_lt_disj]
      exact Finset.card_le_card hmiss_lt_union
    have hcard_miss : miss.card ≤ 2 * miss_lt.card := by
      calc miss.card ≤ (miss_lt ∪ miss_gt).card := Finset.card_le_card hmiss_sub
        _ ≤ miss_lt.card + miss_gt.card := Finset.card_union_le _ _
        _ ≤ 2 * miss_lt.card := by omega
    have h1' : (miss.card : ℝ) ≤ 2 * (miss_lt.card : ℝ) := by exact_mod_cast hcard_miss
    have h2' : (miss_lt.card : ℝ) + ((cappedBlueEdges p.1 p.2 K d₁).card : ℝ) ≤ (P_lt.card : ℝ) := by
      exact_mod_cast hcard_lt
    linarith
  -- Expectation lower bound on `f(p) = (cappedBlueEdges p.1 p.2 K d₁).card`:
  let f : BinaryDFA n × (Fin n → Bool) → ℝ := fun p => ((cappedBlueEdges p.1 p.2 K d₁).card : ℝ)
  have hEf_ge : (P_lt.card : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((47 : ℝ) / 25) ≤ P.expect f := by
    have hpt : ∀ p : BinaryDFA n × (Fin n → Bool),
        ((blueGraphEdges p.1 p.2 d₁).card : ℝ) -
          (if ¬ goodPreimageEvent n d₁ K p.1 then (n : ℝ) ^ 2 else 0) ≤ f p := by
      intro p
      by_cases hpre : goodPreimageEvent n d₁ K p.1
      · simp only [hpre, not_true_eq_false, ↓reduceIte, sub_zero, f]
        rw [(capped_eq_on_goodPre hpre le_rfl).1]
      · simp only [hpre, not_false_eq_true, ↓reduceIte, f]
        have hle : (blueGraphEdges p.1 p.2 d₁).card ≤ n ^ 2 := by
          calc (blueGraphEdges p.1 p.2 d₁).card
              ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ _
            _ = n ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
        have hle' : ((blueGraphEdges p.1 p.2 d₁).card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle
        have hf0 : (0 : ℝ) ≤ ((cappedBlueEdges p.1 p.2 K d₁).card : ℝ) := by positivity
        linarith
    have hE_mono := P.expect_mono hpt
    rw [FinProb.expect_sub] at hE_mono
    -- Bound `E[P_lt.card - blueGraphEdges.card]`:
    have hE_miss : (P_lt.card : ℝ) - P.expect (fun p => ((blueGraphEdges p.1 p.2 d₁).card : ℝ)) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ ((47 : ℝ) / 25) := by
      have hdiff_eq : ∀ p : BinaryDFA n × (Fin n → Bool),
          (P_lt.card : ℝ) - ((blueGraphEdges p.1 p.2 d₁).card : ℝ) =
            ∑ q ∈ P_lt,
              if ¬ ∃ u : Fin d₁ → Bool, isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u)
              then (1 : ℝ) else 0 := by
        intro p
        have hsub : blueGraphEdges p.1 p.2 d₁ ⊆ P_lt := fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩
        have hcard_eq : (P_lt.card : ℝ) = ∑ _q ∈ P_lt, (1 : ℝ) := by simp
        have hbe_eq : ((blueGraphEdges p.1 p.2 d₁).card : ℝ) =
            ∑ q ∈ P_lt, if q ∈ blueGraphEdges p.1 p.2 d₁ then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter,
            show P_lt.filter (fun q => q ∈ blueGraphEdges p.1 p.2 d₁) =
              blueGraphEdges p.1 p.2 d₁ by
              ext q; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h]
          simp
        rw [hcard_eq, hbe_eq, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro q hq
        have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        by_cases hex : ∃ u : Fin d₁ → Bool, isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u)
        · have hmem : q ∈ blueGraphEdges p.1 p.2 d₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqlt, hex⟩
          simp [hex, hmem]
        · have hnot : q ∉ blueGraphEdges p.1 p.2 d₁ := by
            intro hmem; exact hex (Finset.mem_filter.mp hmem).2.2
          simp [hex, hnot]
      have hE_eq : (P_lt.card : ℝ) - P.expect (fun p => ((blueGraphEdges p.1 p.2 d₁).card : ℝ)) =
          P.expect (fun p => (P_lt.card : ℝ) - ((blueGraphEdges p.1 p.2 d₁).card : ℝ)) := by
        rw [FinProb.expect_sub, FinProb.expect_const]
      rw [hE_eq]
      simp_rw [hdiff_eq]
      rw [FinProb.expect_sum]
      calc ∑ q ∈ P_lt,
            P.expect (fun p =>
              if ¬ ∃ u : Fin d₁ → Bool, isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u)
              then (1 : ℝ) else 0)
          = ∑ q ∈ P_lt,
            P.prob (fun p =>
              ¬ ∃ u : Fin d₁ → Bool, isSimpleBlueMerge p.1 p.2 q.1 q.2 (List.ofFn u)) := by
            apply Finset.sum_congr rfl
            intro q _; convert (FinProb.prob_eq_expect_indicator P _).symm
        _ ≤ ∑ _q ∈ P_lt, ((1 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 25)) := by
            apply Finset.sum_le_sum
            intro q hq
            exact prob_no_simpleBlueMerge_d1Pair n hn h0 h1 (ne_of_lt (Finset.mem_filter.mp hq).2)
        _ = (P_lt.card : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 25)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) ^ 2 / 2) * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 25)) :=
            mul_le_mul_of_nonneg_right hP_lt_card (by positivity)
        _ = (1 / 4 : ℝ) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 25)) := by
            rw [Real.rpow_two]; ring
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ ((47 : ℝ) / 25) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
    -- Bound `E[if ¬ G_pre then n² else 0] ≤ n^{-10} ≤ (1/4) n^{47/25}`:
    have hE_pre : P.expect (fun p => if ¬ goodPreimageEvent n d₁ K p.1 then (n : ℝ) ^ 2 else 0) ≤
        (1 / 4 : ℝ) * (n : ℝ) ^ ((47 : ℝ) / 25) := by
      have hfactor : (fun p : BinaryDFA n × (Fin n → Bool) =>
          if ¬ goodPreimageEvent n d₁ K p.1 then (n : ℝ) ^ 2 else 0) =
          fun p => (n : ℝ) ^ 2 * (if ¬ goodPreimageEvent n d₁ K p.1 then (1 : ℝ) else 0) := by
        ext p; split_ifs <;> ring
      rw [hfactor, FinProb.expect_const_mul]
      have hind_eq : P.expect (fun p => if ¬ goodPreimageEvent n d₁ K p.1 then (1 : ℝ) else 0) =
          P.prob (fun p => ¬ goodPreimageEvent n d₁ K p.1) := by
        convert (FinProb.prob_eq_expect_indicator P _).symm
      rw [hind_eq]
      have hpr := prob_not_G_pre_of_le_Dpair n d₁ hn hd1_le_Dpair θ h0 h1
      have h1' : (n : ℝ) ^ 2 * P.prob (fun p => ¬ goodPreimageEvent n d₁ K p.1) ≤
          (n : ℝ) ^ 2 * (n : ℝ) ^ (-(12 : ℤ)) :=
        mul_le_mul_of_nonneg_left hpr (by positivity)
      have h2' : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(12 : ℤ)) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((47 : ℝ) / 25) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast nat_ge_N0_ge_two hn
        have h1_le : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn2]
        have hneg : (n : ℝ) ^ (-(12 : ℤ)) = ((n : ℝ) ^ (12 : ℕ))⁻¹ := by
          rw [zpow_neg]; norm_cast
        rw [hneg]
        have hle_quarter : (n : ℝ) ^ 2 * ((n : ℝ) ^ (12 : ℕ))⁻¹ ≤ (1 / 4 : ℝ) := by
          rw [mul_inv_le_iff₀ (by positivity)]
          have hpow10 : (4 : ℝ) ≤ (n : ℝ) ^ (10 : ℕ) := by
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              _ ≤ (n : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) hn2 2
              _ ≤ (n : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ h1_le (by norm_num)
          have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
          calc (n : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (10 : ℕ)) := by
                nlinarith only [hpow10, hn2_nonneg]
            _ = (1 / 4 : ℝ) * (n : ℝ) ^ (12 : ℕ) := by rw [← pow_add]
        have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((47 : ℝ) / 25) :=
          Real.one_le_rpow h1_le (by norm_num)
        nlinarith only [hle_quarter, hrpow_ge1]
      exact le_trans h1' h2'
    linarith only [hE_mono, hE_miss, hE_pre]
  -- Apply McDiarmid lower tail to `f` at `t = (1/2) n^{47/25}` and `B = 2 d₁² 2^{d₁} K²`:
  set t : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ ((47 : ℝ) / 25)
  set B : ℝ := 2 * (d₁ : ℝ) ^ 2 * (2 : ℝ) ^ d₁ * (K : ℝ) ^ 2
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have : 1 ≤ K := by
      unfold K K_pair
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
    exact_mod_cast this
  have hB_pos : 0 < B := by positivity
  have ht_nonneg : 0 ≤ t := by positivity
  have hmono : P.prob (fun p =>
      goodPreimageEvent n d₁ K p.1 ∧
      2 * (n : ℝ) ^ ((47 : ℝ) / 25) <
        ((Finset.univ \ denseBlueSyncSet p.1 p.2 d₁).card : ℝ)) ≤
      P.prob (fun p => t ≤ P.expect f - f p) := by
    apply FinProb.prob_mono
    intro p ⟨_, hgt⟩
    have hd := hdet p
    dsimp only [t, f] at *
    linarith only [hd, hgt, hEf_ge]
  have hmc := dfaColorProb_mcdiarmid_lower n θ h0 h1 f hB_pos ht_nonneg
    (fun A A' χ χ' v c hA hχ => cappedBlueEdges_diff hd1_ge1 A A' χ χ' K v c hA hχ)
  refine le_trans hmono (le_trans hmc ?_)
  -- Show `exp(-t² / (n B²)) ≤ n^{-10}`, i.e., `10 * Real.log n ≤ t² / (n B²)`:
  have hexp_le : Real.exp (-t ^ 2 / ((n : ℝ) * B ^ 2)) ≤ (n : ℝ) ^ (-(10 : ℤ)) := by
    rw [show (n : ℝ) ^ (-(10 : ℤ)) = Real.exp (-(10 * Real.log (n : ℝ))) by
      rw [zpow_neg, Real.exp_neg,
        show (10 : ℝ) * Real.log (n : ℝ) = ((10 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
      norm_cast]
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hB_pos))]
    -- We need `10 * log n * (n * B²) ≤ t² = (1/4) n^{94/25}`:
    -- Since `2^{d₁} ≤ n^{23/20}`, `B² ≤ 4 d₁⁴ n^{23/10} K⁴`, so `n * B² ≤ 4 d₁⁴ K⁴ n^{33/10}`.
    -- Dividing by `n^{33/10}`: we need `160 * log n * d₁⁴ * K⁴ ≤ n^{94/25 - 33/10} = n^{23/50}`!
    have htwo_d1_le : (2 : ℝ) ^ d₁ ≤ (n : ℝ) ^ ((23 : ℝ) / 20) := by
      rw [rpow_eq_two_rpow_log2Real hn, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1_le
    have hB_sq : B ^ 2 ≤ 4 * (d₁ : ℝ) ^ 4 * (K : ℝ) ^ 4 * (n : ℝ) ^ ((23 : ℝ) / 10) := by
      have hpow2 : ((2 : ℝ) ^ d₁) ^ 2 ≤ (n : ℝ) ^ ((23 : ℝ) / 10) := by
        calc ((2 : ℝ) ^ d₁) ^ 2 ≤ ((n : ℝ) ^ ((23 : ℝ) / 20)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) htwo_d1_le 2
          _ = (n : ℝ) ^ ((23 : ℝ) / 10) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
              congr 1; norm_num
      calc B ^ 2 = 4 * (d₁ : ℝ) ^ 4 * (K : ℝ) ^ 4 * ((2 : ℝ) ^ d₁) ^ 2 := by unfold B; ring
        _ ≤ 4 * (d₁ : ℝ) ^ 4 * (K : ℝ) ^ 4 * (n : ℝ) ^ ((23 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have ht_sq : t ^ 2 = (1 / 4 : ℝ) * (n : ℝ) ^ ((94 : ℝ) / 25) := by
      unfold t
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((47 : ℝ) / 25)) 2,
        ← Real.rpow_mul (le_of_lt hn_pos)]
      norm_num
    have hpoly : 160 * Real.log (n : ℝ) * (d₁ : ℝ) ^ 4 * (K : ℝ) ^ 4 ≤
        (n : ℝ) ^ ((23 : ℝ) / 50) := by
      have hlog_le : Real.log (n : ℝ) ≤ (3 / 4 : ℝ) * log2Real n := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hEq : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
          unfold log2Real; exact (div_mul_cancel₀ _ (ne_of_gt hlog2_pos)).symm
        rw [hEq]
        have hL0 : 0 ≤ log2Real n := by linarith only [hL]
        have hle := mul_le_mul_of_nonneg_left log_two_le_three_fourths hL0
        linarith only [hle]
      have hK_le : (K : ℝ) ≤ 2700 * (log2Real n) ^ 3 := K_pair_le_of_ge_N0 hn
      have hLHS : 160 * Real.log (n : ℝ) * (d₁ : ℝ) ^ 4 * (K : ℝ) ^ 4 ≤ (9 * log2Real n) ^ 17 := by
        have hd4 : (d₁ : ℝ) ^ 4 ≤ ((23 / 20 : ℝ) * log2Real n) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hd1_le 4
        have hK4 : (K : ℝ) ^ 4 ≤ (2700 * (log2Real n) ^ 3) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hK_le 4
        calc 160 * Real.log (n : ℝ) * (d₁ : ℝ) ^ 4 * (K : ℝ) ^ 4
            ≤ 160 * ((3 / 4 : ℝ) * log2Real n) *
                (((23 / 20 : ℝ) * log2Real n) ^ 4) * ((2700 * (log2Real n) ^ 3) ^ 4) := by
              gcongr
          _ = (160 * (3 / 4 : ℝ) * (23 / 20 : ℝ) ^ 4 * (2700 : ℝ) ^ 4) * (log2Real n) ^ 17 := by
              ring
          _ ≤ (9 : ℝ) ^ 17 * (log2Real n) ^ 17 := by
              apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (9 * log2Real n) ^ 17 := by ring
      have hpow17 := pow_linear_le_rpow_of_ge_N0 hn (show (0 : ℝ) < 23 / 50 by norm_num)
        17 13 (by norm_num) (by norm_num)
      have hlin : 9 * log2Real n ≤
          (2 : ℝ) ^ (13 : ℕ) * (1 + (3 / 5 : ℝ) * (23 / 50 : ℝ) * (log2Real n - 500) / (17 : ℝ)) := by
        have : (2 : ℝ) ^ (13 : ℕ) = 8192 := by norm_num
        rw [this]; linarith only [hL]
      exact le_trans hLHS (le_trans (pow_le_pow_left₀ (by positivity) hlin 17) (by simpa using hpow17))
    rw [ht_sq]
    have hpow_comb : (n : ℝ) ^ ((23 : ℝ) / 50) * ((n : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 10)) =
        (n : ℝ) ^ ((94 : ℝ) / 25) := by
      have h1' : (n : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 10) = (n : ℝ) ^ ((33 : ℝ) / 10) := by
        rw [mul_comm, ← Real.rpow_add_one (ne_of_gt hn_pos)]; congr 1; norm_num
      rw [h1', ← Real.rpow_add hn_pos]; congr 1; norm_num
    calc 10 * Real.log (n : ℝ) * ((n : ℝ) * B ^ 2)
        ≤ 10 * Real.log (n : ℝ) * ((n : ℝ) * (4 * (d₁ : ℝ) ^ 4 * (K : ℝ) ^ 4 * (n : ℝ) ^ ((23 : ℝ) / 10))) := by
          gcongr
      _ = (1 / 4 : ℝ) * ((160 * Real.log (n : ℝ) * (d₁ : ℝ) ^ 4 * (K : ℝ) ^ 4) *
            ((n : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 10))) := by ring
      _ ≤ (1 / 4 : ℝ) * ((n : ℝ) ^ ((23 : ℝ) / 50) * ((n : ℝ) * (n : ℝ) ^ ((23 : ℝ) / 10))) := by
          gcongr
      _ = (1 / 4 : ℝ) * (n : ℝ) ^ ((94 : ℝ) / 25) := by rw [hpow_comb]
  exact hexp_le

end SzykulaAvgReset
