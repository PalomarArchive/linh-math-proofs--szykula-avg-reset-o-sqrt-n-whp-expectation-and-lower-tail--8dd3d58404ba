module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import PreimageAndCycles
public import BlueGraph
public import WalkConcentration
public import MixingAndResolvent

@[expose] public section

/-!
# Phase2Algorithm: Macro-Block Exact-`ℙ_α` Law, Length, Cancelled `b`-Step RN & Word Events

Formalizes Section 6 (Part A — Lemmas 6.1, 6.3 and Theorem 6.2):
- **Lemma 6.1:** Valid fallback distribution `q_k^{miss}` and merge rate `α M_k > 0.0083`
  on good steps via the canonical min-lex partition `E(H''_{d_m}) = ⨆_u Ẽ''_u`.
- **Theorem 6.2:** Exact-`ℙ_α` word law `W ~ ℙ_α^{⊗ L_tot}` independent of `G_blue`,
  total length bound `L_tot ≤ K_len δ₀ ln(e/δ₀) √n + M L_max`, and cancelled `b`-step-only
  clean Radon–Nikodym coupling bound `≤ Λ^{0.405 B_macro} < 2 n^{0.125}` on `W_b(q)`.
- **Lemma 6.3:** Minimal clean monotone-lag exclusion `W_mon(q)` (`r = 7`, failure `≤ n^{-12}`)
  and two-sided blue-safe red-endpoint density `E_{D_R}` (failure `≤ 2 n^{-10}` off `G_cyc ∩ G_pre`).
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Single-Step Merge & Fallback Distributions (Lemma 6.1) -/

/-- Number of matching pairs `|M_k(Y)|` among `r` fresh targets `Y : Fin r → Fin n`
in the pruned blue graph `H''_d`. -/
noncomputable def mergePairCount {n r : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ)
    (Y : Fin r → Fin n) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun p : Fin r × Fin r =>
    p.1 < p.2 ∧ Y p.1 ≠ Y p.2 ∧
      ((Y p.1 < Y p.2 ∧ (Y p.1, Y p.2) ∈ prunedBlueEdges A χ d) ∨
       (Y p.2 < Y p.1 ∧ (Y p.2, Y p.1) ∈ prunedBlueEdges A χ d)))).card

/-- Single-step merge probability `q_k^{merge}(u)` for word `u : Fin d → Bool`: probability
under i.i.d. uniform `Y : Fin r → Fin n` that there is a unique matching pair and its
canonical min-lex witness is `u`. -/
noncomputable def qMerge {n d : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool)
    (r : ℕ) (u : Fin d → Bool) : ℝ :=
  (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).prob (fun Y =>
    mergePairCount A χ d Y = 1 ∧
    ∃ i j : Fin r, i < j ∧
      ((Y i < Y j ∧ (Y i, Y j) ∈ minLexCell A χ u) ∨
       (Y j < Y i ∧ (Y j, Y i) ∈ minLexCell A χ u)))

/-- Total single-step merge probability `M_k = ∑_u q_k^{merge}(u)`. -/
noncomputable def totalMergeProb {n : ℕ} [NeZero n] (A : BinaryDFA n) (χ : Fin n → Bool)
    (d r : ℕ) : ℝ :=
  ∑ u : Fin d → Bool, qMerge A χ r u

private def hitEdge {n : ℕ} (E : Finset (Fin n × Fin n)) (x y : Fin n) : Prop :=
  (x < y ∧ (x, y) ∈ E) ∨ (y < x ∧ (y, x) ∈ E)

private lemma hitEdge_symm {n : ℕ} (E : Finset (Fin n × Fin n)) (x y : Fin n) :
    hitEdge E x y ↔ hitEdge E y x := by
  unfold hitEdge; tauto

private lemma hitEdge_ne {n : ℕ} {E : Finset (Fin n × Fin n)} {x y : Fin n}
    (h : hitEdge E x y) : x ≠ y := by
  rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩
  · exact ne_of_lt hlt
  · exact ne_of_gt hlt

private lemma card_hitEdge_eq_prunedBlueDeg {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (d : ℕ) (v : Fin n) [DecidablePred (fun y => hitEdge (prunedBlueEdges A χ d) v y)] :
    (Finset.univ.filter (fun y => hitEdge (prunedBlueEdges A χ d) v y)).card =
      prunedBlueDeg A χ d v := by
  unfold prunedBlueDeg
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private lemma card_hitEdge_pairs {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ p ∈ E, p.1 < p.2) [DecidablePred (fun p : Fin n × Fin n => hitEdge E p.1 p.2)] :
    (Finset.univ.filter (fun p : Fin n × Fin n => hitEdge E p.1 p.2)).card = 2 * E.card := by
  have hdisj : Disjoint E (E.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp2
    rcases hp2 with ⟨q, hq, rfl⟩
    exact lt_asymm (hE (q.2, q.1) hp1) (hE q hq)
  have heq : Finset.univ.filter (fun p : Fin n × Fin n => hitEdge E p.1 p.2) =
      E ∪ E.image Prod.swap := by
    ext ⟨x, y⟩
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Prod.swap, Prod.mk.injEq]
    unfold hitEdge
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(y, x), h, rfl, rfl⟩
    · rintro (h | ⟨⟨a, b⟩, h, rfl, rfl⟩)
      · exact Or.inl ⟨hE (x, y) h, h⟩
      · exact Or.inr ⟨hE (a, b) h, h⟩
  rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective]
  omega

private lemma pi_uniform_prob_on_finset {n r : ℕ} [NeZero n] (S : Finset (Fin r))
    (Q : (S → Fin n) → Prop) :
    open Classical in
    (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).prob
      (fun Y => Q (fun x : S => Y x.1)) =
      ((Finset.univ.filter Q).card : ℝ) / ((n : ℝ) ^ S.card) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let P := FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))
  have hw : ∀ Y : Fin r → Fin n, P.weight Y = ((n : ℝ) ^ r)⁻¹ := by
    intro Y
    simp [P, FinProb.pi, FinProb.uniform]
  have hprob : P.prob (fun Y => Q (fun x : S => Y x.1)) =
      ((Finset.univ.filter (fun Y : Fin r → Fin n => Q (fun x : S => Y x.1))).card : ℝ) *
        ((n : ℝ) ^ r)⁻¹ := by
    unfold FinProb.prob
    rw [Finset.sum_congr rfl (fun Y _ => hw Y), Finset.sum_const, nsmul_eq_mul]
  rw [hprob]
  let e : (Fin r → Fin n) ≃ (S → Fin n) × ({k : Fin r // k ∉ S} → Fin n) :=
    { toFun := fun Y => (fun x => Y x.1, fun x => Y x.1)
      invFun := fun p k => if hk : k ∈ S then p.1 ⟨k, hk⟩ else p.2 ⟨k, hk⟩
      left_inv := fun Y => by funext k; by_cases hk : k ∈ S <;> simp [hk]
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · funext ⟨k, hk⟩; simp [hk]
        · funext ⟨k, hk⟩; simp [hk] }
  have hcard : (Finset.univ.filter (fun Y : Fin r → Fin n => Q (fun x : S => Y x.1))).card =
      (Finset.univ.filter Q).card * Fintype.card ({k : Fin r // k ∉ S} → Fin n) := by
    have hbij : (Finset.univ.filter (fun Y : Fin r → Fin n => Q (fun x : S => Y x.1))).card =
        ((Finset.univ.filter Q) ×ˢ (Finset.univ : Finset ({k : Fin r // k ∉ S} → Fin n))).card := by
      apply Finset.card_bij (fun Y _ => e Y)
      · intro Y hY
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
        simp [Finset.mem_product, e, hY]
      · intro Y₁ _ Y₂ _ h; exact e.injective h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfst : (fun x : S => e.symm p x.1) = p.1 := by
          funext ⟨k, hk⟩; simp [e, hk]
        rw [hfst]
        exact hp
    rw [hbij, Finset.card_product, Finset.card_univ]
  have hcomp_card : Fintype.card {k : Fin r // k ∉ S} = r - S.card := by
    have h1 : Fintype.card {k : Fin r // k ∉ S} = Sᶜ.card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp
    rw [h1, Finset.card_compl, Fintype.card_fin]
  have hScard_le : S.card ≤ r := by
    calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ S
      _ = r := Fintype.card_fin r
  rw [hcard, Fintype.card_fun, Fintype.card_fin, hcomp_card]
  push_cast
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  have hr_eq : (n : ℝ) ^ r = (n : ℝ) ^ S.card * (n : ℝ) ^ (r - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hScard_le]
  rw [hr_eq]
  field_simp [hn_ne]

private lemma pi_uniform_prob_pair {n r : ℕ} [NeZero n] {i j : Fin r} (hij : i ≠ j)
    (Q : Fin n → Fin n → Prop) :
    open Classical in
    (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).prob
      (fun Y => Q (Y i) (Y j)) =
      ((Finset.univ.filter (fun p : Fin n × Fin n => Q p.1 p.2)).card : ℝ) / ((n : ℝ) ^ 2) := by
  classical
  let S : Finset (Fin r) := {i, j}
  have hS : S.card = 2 := Finset.card_pair hij
  have hi : i ∈ S := by simp [S]
  have hj : j ∈ S := by simp [S]
  let Q' : (S → Fin n) → Prop := fun f => Q (f ⟨i, hi⟩) (f ⟨j, hj⟩)
  have h := pi_uniform_prob_on_finset (n := n) S Q'
  rw [hS] at h
  rw [h]
  congr 2
  apply Finset.card_bij (fun f _ => (f ⟨i, hi⟩, f ⟨j, hj⟩))
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q'] at hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hf
  · intro f₁ _ f₂ _ heq
    funext ⟨k, hk⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  · intro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨fun k => if k.1 = i then x else y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q', ↓reduceIte, hij.symm]
      exact hp
    · simp [hij.symm]

private lemma pi_uniform_prob_hitEdge {n r : ℕ} [NeZero n] {i j : Fin r} (hij : i ≠ j)
    (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 < p.2) :
    (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).prob
      (fun Y => hitEdge E (Y i) (Y j)) = 2 * (E.card : ℝ) / ((n : ℝ) ^ 2) := by
  classical
  rw [pi_uniform_prob_pair hij (hitEdge E)]
  have hc := card_hitEdge_pairs E hE
  rw [show (Finset.univ.filter (fun p : Fin n × Fin n => hitEdge E p.1 p.2)).card = 2 * E.card from by
    convert hc]
  push_cast; rfl

private lemma pi_uniform_prob_triple_hitEdge {n r : ℕ} [NeZero n] {a b c : Fin r}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (E₁ E₂ : Finset (Fin n × Fin n))
    [∀ v, DecidablePred (fun y => hitEdge E₁ v y)]
    [∀ v, DecidablePred (fun z => hitEdge E₂ v z)] :
    (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).prob
      (fun Y => hitEdge E₁ (Y a) (Y b) ∧ hitEdge E₂ (Y a) (Y c)) =
      (∑ v : Fin n,
        ((Finset.univ.filter (fun y => hitEdge E₁ v y)).card : ℝ) *
        ((Finset.univ.filter (fun z => hitEdge E₂ v z)).card : ℝ)) / ((n : ℝ) ^ 3) := by
  classical
  let S : Finset (Fin r) := {a, b, c}
  have hS : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  let Q' : (S → Fin n) → Prop :=
    fun f => hitEdge E₁ (f ⟨a, ha⟩) (f ⟨b, hb⟩) ∧ hitEdge E₂ (f ⟨a, ha⟩) (f ⟨c, hc⟩)
  have h := pi_uniform_prob_on_finset (n := n) S Q'
  rw [hS] at h
  rw [h]
  congr 1
  have hcard : (Finset.univ.filter Q').card =
      ∑ v : Fin n,
        (Finset.univ.filter (fun y => hitEdge E₁ v y)).card *
        (Finset.univ.filter (fun z => hitEdge E₂ v z)).card := by
    have h1 : (Finset.univ.filter Q').card =
        (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
          hitEdge E₁ t.1 t.2.1 ∧ hitEdge E₂ t.1 t.2.2)).card := by
      apply Finset.card_bij (fun f _ => (f ⟨a, ha⟩, f ⟨b, hb⟩, f ⟨c, hc⟩))
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q'] at hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hf
      · intro f₁ _ f₂ _ heq
        funext ⟨k, hk⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact congrArg Prod.fst heq
        · exact congrArg (fun t => t.2.1) heq
        · exact congrArg (fun t => t.2.2) heq
      · intro ⟨x, y, z⟩ ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨fun k => if k.1 = a then x else if k.1 = b then y else z, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q', ↓reduceIte,
            hab.symm, hac.symm, hbc.symm]
          exact ht
        · simp [hab.symm, hac.symm, hbc.symm]
    rw [h1]
    have h2 : (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
          hitEdge E₁ t.1 t.2.1 ∧ hitEdge E₂ t.1 t.2.2)) =
        Finset.univ.biUnion (fun v : Fin n =>
          ({v} : Finset (Fin n)) ×ˢ
            ((Finset.univ.filter (fun y => hitEdge E₁ v y)) ×ˢ
             (Finset.univ.filter (fun z => hitEdge E₂ v z)))) := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, Finset.mem_singleton]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x, rfl, h1, h2⟩
      · rintro ⟨v, rfl, h1, h2⟩; exact ⟨h1, h2⟩
    rw [h2, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v _
      simp only [Finset.card_product, Finset.card_singleton, one_mul]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨x, y, z⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hcast : ((Finset.univ.filter Q').card : ℝ) =
      ∑ v : Fin n,
        ((Finset.univ.filter (fun y => hitEdge E₁ v y)).card : ℝ) *
        ((Finset.univ.filter (fun z => hitEdge E₂ v z)).card : ℝ) := by
    rw [hcard]; push_cast; rfl
  convert hcast using 1
  congr 2
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma pi_uniform_prob_quad_hitEdge {n r : ℕ} [NeZero n] {a b c e : Fin r}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (E₁ E₂ : Finset (Fin n × Fin n))
    (hE₁ : ∀ p ∈ E₁, p.1 < p.2) (hE₂ : ∀ p ∈ E₂, p.1 < p.2) :
    (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).prob
      (fun Y => hitEdge E₁ (Y a) (Y b) ∧ hitEdge E₂ (Y c) (Y e)) =
      (2 * (E₁.card : ℝ) / ((n : ℝ) ^ 2)) * (2 * (E₂.card : ℝ) / ((n : ℝ) ^ 2)) := by
  classical
  let S : Finset (Fin r) := {a, b, c, e}
  have hS : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hae]),
        Finset.card_insert_of_notMem (by simp [hbc, hbe]),
        Finset.card_pair hce]
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  have he : e ∈ S := by simp [S]
  let Q' : (S → Fin n) → Prop :=
    fun f => hitEdge E₁ (f ⟨a, ha⟩) (f ⟨b, hb⟩) ∧ hitEdge E₂ (f ⟨c, hc⟩) (f ⟨e, he⟩)
  have h := pi_uniform_prob_on_finset (n := n) S Q'
  rw [hS] at h
  rw [h]
  have hcard : (Finset.univ.filter Q').card = (2 * E₁.card) * (2 * E₂.card) := by
    rw [← card_hitEdge_pairs E₁ hE₁, ← card_hitEdge_pairs E₂ hE₂, ← Finset.card_product]
    apply Finset.card_bij (fun f _ => ((f ⟨a, ha⟩, f ⟨b, hb⟩), (f ⟨c, hc⟩, f ⟨e, he⟩)))
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q'] at hf
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hf
    · intro f₁ _ f₂ _ heq
      funext ⟨k, hk⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact congrArg (fun p => p.1.1) heq
      · exact congrArg (fun p => p.1.2) heq
      · exact congrArg (fun p => p.2.1) heq
      · exact congrArg (fun p => p.2.2) heq
    · intro ⟨⟨x, y⟩, ⟨z, w⟩⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨fun k => if k.1 = a then x else if k.1 = b then y else if k.1 = c then z else w,
        ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q', ↓reduceIte,
          hab.symm, hac.symm, hae.symm, hbc.symm, hbe.symm, hce.symm]
        exact hp
      · simp [hab.symm, hac.symm, hae.symm, hbc.symm, hbe.symm, hce.symm]
  have hcard' : (Finset.univ.filter Q').card = (2 * E₁.card) * (2 * E₂.card) := hcard
  have hnum : ((Finset.univ.filter Q').card : ℝ) = (2 * (E₁.card : ℝ)) * (2 * (E₂.card : ℝ)) := by
    rw [hcard']; push_cast; rfl
  have hcast_eq : (∑ _ ∈ Finset.univ.filter Q', (1 : ℝ)) = (2 * (E₁.card : ℝ)) * (2 * (E₂.card : ℝ)) := by
    simp [hnum]
  convert (show ((2 * (E₁.card : ℝ)) * (2 * (E₂.card : ℝ))) / ((n : ℝ) ^ 4) =
      (2 * (E₁.card : ℝ) / ((n : ℝ) ^ 2)) * (2 * (E₂.card : ℝ) / ((n : ℝ) ^ 2)) by ring) using 2
  rw [← hnum]
  congr 2
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma wordProbAlpha_eq_wordDist_weight (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {d : ℕ} (u : Fin d → Bool) :
    wordProbAlpha α (List.ofFn u) = (FinProb.wordDist α h0 h1 d).weight u := by
  unfold wordProbAlpha FinProb.wordDist FinProb.pi FinProb.bernoulli
  dsimp only
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have ht : (List.ofFn u).count true = (Finset.univ.filter (fun i : Fin d => u i = true)).card := by
    rw [List.count_eq_length_filter]
    induction d with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.filter_cons]
      have hsplit : (Finset.univ.filter (fun i : Fin (k + 1) => u i = true)).card =
          (if u 0 = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin k => u i.succ = true)).card := by
        rw [Fin.univ_succ, Finset.filter_cons]
        have hmap : (Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩).filter
            (fun i : Fin (k + 1) => u i = true) =
            (Finset.univ.filter (fun i : Fin k => u i.succ = true)).map
              ⟨Fin.succ, Fin.succ_injective k⟩ := by
          ext x
          cases x using Fin.cases with
          | zero => simp
          | succ j => simp
        cases h0u : u 0
        · simp [hmap]
        · simp [hmap]; omega
      rw [hsplit, ← ih (fun i => u i.succ)]
      cases h0u : u 0 <;> simp
      omega
  have hf : (List.ofFn u).count false =
      (Finset.univ.filter (fun i : Fin d => ¬ u i = true)).card := by
    have hsum : (List.ofFn u).count true + (List.ofFn u).count false = d := by
      have hlen : (List.ofFn u).length = d := List.length_ofFn
      have hpart := List.length_eq_countP_add_countP (l := List.ofFn u) (p := (· == true))
      have hc1 : (List.ofFn u).count true = (List.ofFn u).countP (· == true) := rfl
      have hc2 : (List.ofFn u).count false =
          (List.ofFn u).countP (fun b => decide (¬ (b == true) = true)) := by
        rw [List.count]
        congr 1
      omega
    have hcard : (Finset.univ.filter (fun i : Fin d => u i = true)).card +
        (Finset.univ.filter (fun i : Fin d => ¬ u i = true)).card = d := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  rw [ht, hf, mul_comm]

private lemma sum_wordProbAlpha (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (d : ℕ) :
    ∑ u : Fin d → Bool, wordProbAlpha α (List.ofFn u) = 1 := by
  simp_rw [wordProbAlpha_eq_wordDist_weight α h0 h1]
  exact (FinProb.wordDist α h0 h1 d).sum_one

private lemma card_pairs_lt (r : ℕ) :
    (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).card = r.choose 2 := by
  have h1 : (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).card =
      (Finset.univ.powersetCard 2 : Finset (Finset (Fin r))).card := by
    apply Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin r)))
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt hp)]
    · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hmin : min i₁ j₁ = min i₂ j₂ := by
        have h1 : ({i₁, j₁} : Finset (Fin r)).min' (by simp) = min i₁ j₁ := by simp
        have h2 : ({i₂, j₂} : Finset (Fin r)).min' (by simp) = min i₂ j₂ := by simp
        rw [← h1, ← h2]
        congr 1
      have hmax : max i₁ j₁ = max i₂ j₂ := by
        have h1 : ({i₁, j₁} : Finset (Fin r)).max' (by simp) = max i₁ j₁ := by simp
        have h2 : ({i₂, j₂} : Finset (Fin r)).max' (by simp) = max i₂ j₂ := by simp
        rw [← h1, ← h2]
        congr 1
      rw [min_eq_left (le_of_lt hp₁), min_eq_left (le_of_lt hp₂)] at hmin
      rw [max_eq_right (le_of_lt hp₁), max_eq_right (le_of_lt hp₂)] at hmax
      exact Prod.ext hmin hmax
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma prunedBlueEdges_lt {n : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool} {d : ℕ}
    {p : Fin n × Fin n} (hp : p ∈ prunedBlueEdges A χ d) : p.1 < p.2 := by
  unfold prunedBlueEdges blueGraphEdges at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact hp.1.1

private lemma minLexCell_subset_pruned {n d : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    (u : Fin d → Bool) : minLexCell A χ u ⊆ prunedBlueEdges A χ d := by
  classical
  unfold minLexCell
  exact Finset.filter_subset _ _

private lemma minLexCell_lt {n d : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    {u : Fin d → Bool} {p : Fin n × Fin n} (hp : p ∈ minLexCell A χ u) : p.1 < p.2 :=
  prunedBlueEdges_lt (minLexCell_subset_pruned u hp)

private lemma mergePairCount_eq_card_pairs {n r : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (d : ℕ)
    (Y : Fin r → Fin n)
    [DecidablePred (fun p : Fin r × Fin r => p.1 < p.2 ∧ hitEdge (prunedBlueEdges A χ d) (Y p.1) (Y p.2))] :
    mergePairCount A χ d Y =
      (Finset.univ.filter (fun p : Fin r × Fin r =>
        p.1 < p.2 ∧ hitEdge (prunedBlueEdges A χ d) (Y p.1) (Y p.2))).card := by
  unfold mergePairCount
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ⟨hij, _, hhit⟩; exact ⟨hij, hhit⟩
  · intro ⟨hij, hhit⟩; exact ⟨hij, hitEdge_ne hhit, hhit⟩

private lemma totalMergeProb_eq_prob_eq_one {n D : ℕ} [NeZero n] {A : BinaryDFA n}
    {χ : Fin n → Bool} (hblue : goodBlueEvent n D A χ) {d r : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ D) :
    totalMergeProb A χ d r =
      (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).prob
        (fun Y => mergePairCount A χ d Y = 1) := by
  classical
  have hpart := (prunedBlue_props_of_goodBlueEvent hblue hd1 hd2).2.2.2.1
  let P := FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))
  let E_u : (Fin d → Bool) → Finset (Fin r → Fin n) := fun u =>
    Finset.univ.filter (fun Y =>
      mergePairCount A χ d Y = 1 ∧
      ∃ i j : Fin r, i < j ∧ hitEdge (minLexCell A χ u) (Y i) (Y j))
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → Bool)) E_u := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro Y hY₁ hY₂
    simp only [E_u, Finset.mem_filter, Finset.mem_univ, true_and] at hY₁ hY₂
    rcases hY₁ with ⟨hcnt, i₁, j₁, hij₁, hhit₁⟩
    rcases hY₂ with ⟨_, i₂, j₂, hij₂, hhit₂⟩
    have hmem : ∀ {i j : Fin r} {u : Fin d → Bool}, i < j → hitEdge (minLexCell A χ u) (Y i) (Y j) →
        (i, j) ∈ Finset.univ.filter (fun p : Fin r × Fin r =>
          p.1 < p.2 ∧ hitEdge (prunedBlueEdges A χ d) (Y p.1) (Y p.2)) := by
      intro i j u hij hhit
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hij, ?_⟩
      rcases hhit with ⟨hlt, h⟩ | ⟨hlt, h⟩
      · exact Or.inl ⟨hlt, minLexCell_subset_pruned u h⟩
      · exact Or.inr ⟨hlt, minLexCell_subset_pruned u h⟩
    have hm1 := hmem hij₁ hhit₁
    have hm2 := hmem hij₂ hhit₂
    have heq_pair : (i₁, j₁) = (i₂, j₂) := by
      have hcard1 : (Finset.univ.filter (fun p : Fin r × Fin r =>
          p.1 < p.2 ∧ hitEdge (prunedBlueEdges A χ d) (Y p.1) (Y p.2))).card = 1 := by
        rw [← mergePairCount_eq_card_pairs]; exact hcnt
      rcases Finset.card_eq_one.mp hcard1 with ⟨p0, hp0⟩
      rw [hp0] at hm1 hm2
      simp only [Finset.mem_singleton] at hm1 hm2
      exact hm1.trans hm2.symm
    cases heq_pair
    rcases hhit₁ with ⟨hlt, h1⟩ | ⟨hlt, h1⟩
    · rcases hhit₂ with ⟨_, h2⟩ | ⟨hgt, _⟩
      · have ⟨u0, _, huniq⟩ := hpart (Y i₁, Y j₁) (minLexCell_subset_pruned u₁ h1)
        exact hne ((huniq u₁ h1).trans (huniq u₂ h2).symm)
      · exact lt_asymm hlt hgt
    · rcases hhit₂ with ⟨hgt, _⟩ | ⟨_, h2⟩
      · exact lt_asymm hlt hgt
      · have ⟨u0, _, huniq⟩ := hpart (Y j₁, Y i₁) (minLexCell_subset_pruned u₁ h1)
        exact hne ((huniq u₁ h1).trans (huniq u₂ h2).symm)
  have hunion : Finset.univ.biUnion E_u =
      Finset.univ.filter (fun Y : Fin r → Fin n => mergePairCount A χ d Y = 1) := by
    ext Y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E_u, Finset.mem_filter]
    constructor
    · rintro ⟨_, hcnt, _⟩; exact hcnt
    · intro hcnt
      have hpos : 0 < (Finset.univ.filter (fun p : Fin r × Fin r =>
          p.1 < p.2 ∧ hitEdge (prunedBlueEdges A χ d) (Y p.1) (Y p.2))).card := by
        rw [← mergePairCount_eq_card_pairs, hcnt]; omega
      rcases Finset.card_pos.mp hpos with ⟨⟨i, j⟩, hp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hij, hhit⟩
      rcases hhit with ⟨hlt, hmem⟩ | ⟨hlt, hmem⟩
      · rcases hpart (Y i, Y j) hmem with ⟨u, hu, _⟩
        exact ⟨u, hcnt, i, j, hij, Or.inl ⟨hlt, hu⟩⟩
      · rcases hpart (Y j, Y i) hmem with ⟨u, hu, _⟩
        exact ⟨u, hcnt, i, j, hij, Or.inr ⟨hlt, hu⟩⟩
  unfold totalMergeProb qMerge FinProb.prob
  trans (∑ u : Fin d → Bool, ∑ Y ∈ E_u u, P.weight Y)
  · apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext Y; simp only [E_u, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  · rw [← Finset.sum_biUnion hdisj, hunion]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext Y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_prunedBlueEdges_le {n D : ℕ} {A : BinaryDFA n} {χ : Fin n → Bool}
    (hblue : goodBlueEvent n D A χ) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ D) :
    ((prunedBlueEdges A χ d).card : ℝ) ≤ (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d := by
  have hprops := prunedBlue_props_of_goodBlueEvent hblue hd1 hd2
  have hpart := hprops.2.2.2.1
  have hcell := hprops.2.2.2.2
  have hsub : prunedBlueEdges A χ d ⊆ Finset.univ.biUnion (fun u : Fin d → Bool => minLexCell A χ u) := by
    intro p hp
    rw [Finset.mem_biUnion]
    rcases hpart p hp with ⟨u, hu, _⟩
    exact ⟨u, Finset.mem_univ u, hu⟩
  have hcard : ((prunedBlueEdges A χ d).card : ℝ) ≤
      ∑ u : Fin d → Bool, ((minLexCell A χ u).card : ℝ) := by
    have h1 : (prunedBlueEdges A χ d).card ≤
        (Finset.univ.biUnion (fun u : Fin d → Bool => minLexCell A χ u)).card :=
      Finset.card_le_card hsub
    have h2 : (Finset.univ.biUnion (fun u : Fin d → Bool => minLexCell A χ u)).card ≤
        ∑ u : Fin d → Bool, (minLexCell A χ u).card := Finset.card_biUnion_le
    exact_mod_cast le_trans h1 h2
  calc ((prunedBlueEdges A χ d).card : ℝ)
      ≤ ∑ u : Fin d → Bool, ((minLexCell A χ u).card : ℝ) := hcard
    _ ≤ ∑ u : Fin d → Bool,
          (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * wordProbAlpha alphaTilt (List.ofFn u) :=
        Finset.sum_le_sum (fun u _ => hcell u)
    _ = (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d *
          ∑ u : Fin d → Bool, wordProbAlpha alphaTilt (List.ofFn u) := by
        rw [← Finset.mul_sum]
    _ = (11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d := by
        rw [sum_wordProbAlpha alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt]) d,
            mul_one]

private lemma choose_two_mul_two_eq (r : ℕ) (hr : 1 ≤ r) :
    ((r.choose 2 : ℕ) : ℝ) * 2 = (r : ℝ) * ((r : ℝ) - 1) := by
  have hnat : r.choose 2 * 2 = r * (r - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self r).two_dvd]
  have hcast : ((r.choose 2 * 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by rw [hnat]
  push_cast [Nat.cast_sub hr] at hcast
  exact hcast

private lemma pruned_edge_prob_sum_le {n D : ℕ} [NeZero n] {A : BinaryDFA n} {χ : Fin n → Bool}
    (hblue : goodBlueEvent n D A χ) {d r : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ D) (hr : 1 ≤ r)
    (hbeta2 : betaStar ^ d ≤ betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2)) :
    ((r.choose 2 : ℕ) : ℝ) *
      (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)) ≤ M_ub := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hchoose2_le : ((r.choose 2 : ℕ) : ℝ) * 2 ≤ (r : ℝ) ^ 2 := by
    rw [choose_two_mul_two_eq r hr]; nlinarith
  have hEcard := card_prunedBlueEdges_le hblue hd1 hd2
  have hmul : ((r.choose 2 : ℕ) : ℝ) * (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)) =
      (((r.choose 2 : ℕ) : ℝ) * 2) * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2) := by ring
  rw [hmul]
  calc (((r.choose 2 : ℕ) : ℝ) * 2) * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)
      ≤ (r : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d) / ((n : ℝ) ^ 2) := by gcongr
    _ ≤ (r : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * (betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2))) /
          ((n : ℝ) ^ 2) := by gcongr
    _ = M_ub := by
        unfold M_ub betaStar C0Param
        field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]
        ring

private lemma card_sharePairs_le (r : ℕ) :
    let pairs := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
    let offDiag := (pairs ×ˢ pairs).filter (fun q => q.1 ≠ q.2)
    let sharePairs := offDiag.filter (fun q =>
      ¬ (q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2))
    sharePairs.card ≤ r ^ 3 := by
  intro pairs offDiag sharePairs
  let f : (Fin r × Fin r) × (Fin r × Fin r) → Fin r × Fin r × Fin r := fun q =>
    if q.1.1 = q.2.1 then (q.1.1, q.1.2, q.2.2)
    else if q.1.1 = q.2.2 then (q.1.1, q.1.2, q.2.1)
    else if q.1.2 = q.2.1 then (q.1.2, q.1.1, q.2.2)
    else (q.1.2, q.1.1, q.2.1)
  have hrec : ∀ q ∈ sharePairs,
      let t := f q
      q.1 = (min t.1 t.2.1, max t.1 t.2.1) ∧ q.2 = (min t.1 t.2.2, max t.1 t.2.2) := by
    intro ⟨⟨a, b⟩, ⟨c, e⟩⟩ hq
    simp only [sharePairs, offDiag, pairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hq
    have hnot : a = c ∨ a = e ∨ b = c ∨ b = e := by
      by_contra h; push Not at h; exact hq.2 h
    dsimp only [f]
    by_cases h1 : a = c
    · subst h1; simp [min_eq_left (le_of_lt hq.1.1.1), max_eq_right (le_of_lt hq.1.1.1),
        min_eq_left (le_of_lt hq.1.1.2), max_eq_right (le_of_lt hq.1.1.2)]
    · by_cases h2 : a = e
      · subst h2; simp [h1, min_eq_left (le_of_lt hq.1.1.1), max_eq_right (le_of_lt hq.1.1.1),
          min_eq_right (le_of_lt hq.1.1.2), max_eq_left (le_of_lt hq.1.1.2)]
      · by_cases h3 : b = c
        · subst h3; simp [h1, h2, min_eq_right (le_of_lt hq.1.1.1),
            max_eq_left (le_of_lt hq.1.1.1), min_eq_left (le_of_lt hq.1.1.2),
            max_eq_right (le_of_lt hq.1.1.2)]
        · have h4 : b = e := by tauto
          subst h4; simp [h1, h2, h3, min_eq_right (le_of_lt hq.1.1.1),
            max_eq_left (le_of_lt hq.1.1.1), min_eq_right (le_of_lt hq.1.1.2),
            max_eq_left (le_of_lt hq.1.1.2)]
  have hinj : Set.InjOn f sharePairs := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hr1 := hrec q₁ hq₁
    have hr2 := hrec q₂ hq₂
    rw [heq] at hr1
    exact Prod.ext (hr1.1.trans hr2.1.symm) (hr1.2.trans hr2.2.symm)
  calc sharePairs.card = (sharePairs.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin r × Fin r × Fin r)).card := Finset.card_le_univ _
    _ = r ^ 3 := by simp [pow_three]

private lemma card_otherShare_le {r : ℕ} (e : Fin r × Fin r) :
    let pairs := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
    let otherShare := (pairs.filter (fun e' => e' ≠ e)).filter (fun e' =>
      ¬ (e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2))
    otherShare.card ≤ 2 * r := by
  intro pairs otherShare
  let g : Fin r × Fin r → Bool × Fin r := fun e' =>
    if e'.1 = e.1 then (false, e'.2)
    else if e'.2 = e.1 then (false, e'.1)
    else if e'.1 = e.2 then (true, e'.2)
    else (true, e'.1)
  have hrec : ∀ e' ∈ otherShare,
      let p := g e'
      let base := if p.1 = false then e.1 else e.2
      e' = (min base p.2, max base p.2) := by
    intro ⟨a, b⟩ he'
    simp only [otherShare, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    have hnot : e.1 = a ∨ e.1 = b ∨ e.2 = a ∨ e.2 = b := by
      by_contra h; push Not at h; exact he'.2 h
    dsimp only [g]
    by_cases h1 : a = e.1
    · subst h1; simp [min_eq_left (le_of_lt he'.1.1), max_eq_right (le_of_lt he'.1.1)]
    · by_cases h2 : b = e.1
      · subst h2; simp [h1, min_eq_right (le_of_lt he'.1.1), max_eq_left (le_of_lt he'.1.1)]
      · by_cases h3 : a = e.2
        · subst h3; simp [h1, h2, min_eq_left (le_of_lt he'.1.1), max_eq_right (le_of_lt he'.1.1)]
        · have h4 : b = e.2 := by tauto
          subst h4; simp [h1, h2, h3, min_eq_right (le_of_lt he'.1.1), max_eq_left (le_of_lt he'.1.1)]
  have hinj : Set.InjOn g otherShare := by
    intro e₁ he₁ e₂ he₂ heq
    have hr1 := hrec e₁ he₁
    have hr2 := hrec e₂ he₂
    rw [heq] at hr1
    exact hr1.trans hr2.symm
  calc otherShare.card = (otherShare.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Bool × Fin r)).card := Finset.card_le_univ _
    _ = 2 * r := by simp

private lemma prob_share_hitEdge_le {n r : ℕ} [NeZero n]
    {E₁ E₂ : Finset (Fin n × Fin n)} {i₁ j₁ i₂ j₂ : Fin r}
    (hij1 : i₁ < j₁) (hij2 : i₂ < j₂) (hneq : (i₁, j₁) ≠ (i₂, j₂))
    (hshare : ¬ (i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂))
    [∀ v, DecidablePred (fun y => hitEdge E₁ v y)]
    [∀ v, DecidablePred (fun z => hitEdge E₂ v z)] :
    (FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))).prob
      (fun Y => hitEdge E₁ (Y i₁) (Y j₁) ∧ hitEdge E₂ (Y i₂) (Y j₂)) =
      (∑ v : Fin n,
        ((Finset.univ.filter (fun y => hitEdge E₁ v y)).card : ℝ) *
        ((Finset.univ.filter (fun z => hitEdge E₂ v z)).card : ℝ)) / ((n : ℝ) ^ 3) := by
  have hnot : i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂ := by
    by_contra h; push Not at h; exact hshare h
  rcases hnot with rfl | rfl | rfl | rfl
  · have hj12 : j₁ ≠ j₂ := fun h => hneq (by rw [h])
    exact pi_uniform_prob_triple_hitEdge (ne_of_lt hij1) (ne_of_lt hij2) hj12 E₁ E₂
  · have hji : j₁ ≠ i₂ := ne_of_gt (lt_trans hij2 hij1)
    have hsym : ∀ Y : Fin r → Fin n,
        (hitEdge E₁ (Y i₁) (Y j₁) ∧ hitEdge E₂ (Y i₂) (Y i₁)) ↔
        (hitEdge E₁ (Y i₁) (Y j₁) ∧ hitEdge E₂ (Y i₁) (Y i₂)) := fun Y => by
      rw [hitEdge_symm _ (Y i₂) (Y i₁)]
    simp_rw [hsym]
    exact pi_uniform_prob_triple_hitEdge (ne_of_lt hij1) (ne_of_gt hij2) hji E₁ E₂
  · have hij : i₁ ≠ j₂ := ne_of_lt (lt_trans hij1 hij2)
    have hsym : ∀ Y : Fin r → Fin n,
        (hitEdge E₁ (Y i₁) (Y j₁) ∧ hitEdge E₂ (Y j₁) (Y j₂)) ↔
        (hitEdge E₁ (Y j₁) (Y i₁) ∧ hitEdge E₂ (Y j₁) (Y j₂)) := fun Y => by
      rw [hitEdge_symm _ (Y i₁) (Y j₁)]
    simp_rw [hsym]
    exact pi_uniform_prob_triple_hitEdge (ne_of_gt hij1) (ne_of_lt hij2) hij E₁ E₂
  · have hi12 : i₁ ≠ i₂ := fun h => hneq (by rw [h])
    have hsym : ∀ Y : Fin r → Fin n,
        (hitEdge E₁ (Y i₁) (Y j₁) ∧ hitEdge E₂ (Y i₂) (Y j₁)) ↔
        (hitEdge E₁ (Y j₁) (Y i₁) ∧ hitEdge E₂ (Y j₁) (Y i₂)) := fun Y => by
      rw [hitEdge_symm _ (Y i₁) (Y j₁), hitEdge_symm _ (Y i₂) (Y j₁)]
    simp_rw [hsym]
    exact pi_uniform_prob_triple_hitEdge (ne_of_gt hij1) (ne_of_gt hij2) hi12 E₁ E₂

/-- Lemma 6.1: On `goodBlueEvent n D_max`, for `d = dEpoch n δ₀ m` and `r = rEpoch n δ₀ m ≥ 4000`,
`qMerge u ≤ M_ub · ℙ_α(u)`, `M_k ≤ M_ub`, and `α · M_k > 0.0083`. -/
theorem lemma6_1_merge_rate {n D : ℕ} [NeZero n] {A : BinaryDFA n} {χ : Fin n → Bool}
    (hblue : goodBlueEvent n D A χ) {d r : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ D)
    (hr : 4000 ≤ r)
    (hbeta : C0Param * (n : ℝ) / (r : ℝ) ^ 2 ≤ betaStar ^ d ∧
             betaStar ^ d ≤ betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2)) :
    (∀ u : Fin d → Bool,
      qMerge A χ r u ≤ M_ub * wordProbAlpha alphaTilt (List.ofFn u)) ∧
    totalMergeProb A χ d r ≤ M_ub ∧
    (83 / 10000 : ℝ) < alphaTilt * totalMergeProb A χ d r := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hprops := prunedBlue_props_of_goodBlueEvent hblue hd1 hd2
  let P := FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))
  let pairs := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
  have hchoose2 := choose_two_mul_two_eq r (by omega)
  have hchoose2_le : ((r.choose 2 : ℕ) : ℝ) * 2 ≤ (r : ℝ) ^ 2 := by rw [hchoose2]; nlinarith
  -- Part 1: `qMerge u ≤ M_ub * p_α(u)`
  have hq_le : ∀ u : Fin d → Bool,
      qMerge A χ r u ≤ M_ub * wordProbAlpha alphaTilt (List.ofFn u) := by
    intro u
    have h1 : qMerge A χ r u ≤
        P.prob (fun Y => ∃ p ∈ pairs, hitEdge (minLexCell A χ u) (Y p.1) (Y p.2)) := by
      apply FinProb.prob_mono
      rintro Y ⟨_, i, j, hij, hhit⟩
      exact ⟨(i, j), by simp [pairs, hij], hhit⟩
    have h2 := FinProb.prob_exists_finset_le P pairs
      (fun p Y => hitEdge (minLexCell A χ u) (Y p.1) (Y p.2))
    have h3 : ∑ p ∈ pairs, P.prob (fun Y => hitEdge (minLexCell A χ u) (Y p.1) (Y p.2)) =
        ((r.choose 2 : ℕ) : ℝ) * (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) := by
      have hconst : ∀ p ∈ pairs,
          P.prob (fun Y => hitEdge (minLexCell A χ u) (Y p.1) (Y p.2)) =
            2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2) := by
        intro p hp
        exact pi_uniform_prob_hitEdge (ne_of_lt (Finset.mem_filter.mp hp).2)
          (minLexCell A χ u) (fun _ => minLexCell_lt)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_pairs_lt, nsmul_eq_mul]
    have hcell := hprops.2.2.2.2 u
    have hpa_nonneg : 0 ≤ wordProbAlpha alphaTilt (List.ofFn u) := by
      unfold wordProbAlpha alphaTilt; positivity
    have h4 : ((r.choose 2 : ℕ) : ℝ) * (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) ≤
        M_ub * wordProbAlpha alphaTilt (List.ofFn u) := by
      have hmul1 : ((r.choose 2 : ℕ) : ℝ) * (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) =
          (((r.choose 2 : ℕ) : ℝ) * 2) * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2) := by ring
      rw [hmul1]
      calc (((r.choose 2 : ℕ) : ℝ) * 2) * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)
          ≤ (r : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d *
              wordProbAlpha alphaTilt (List.ofFn u)) / ((n : ℝ) ^ 2) := by gcongr
        _ ≤ (r : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * (betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2)) *
              wordProbAlpha alphaTilt (List.ofFn u)) / ((n : ℝ) ^ 2) := by
            gcongr; exact hbeta.2
        _ = M_ub * wordProbAlpha alphaTilt (List.ofFn u) := by
            unfold M_ub betaStar C0Param
            field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]
            ring
    linarith
  -- Part 2: `M_k ≤ M_ub`
  have hM_le : totalMergeProb A χ d r ≤ M_ub := by
    unfold totalMergeProb
    calc ∑ u : Fin d → Bool, qMerge A χ r u
        ≤ ∑ u : Fin d → Bool, M_ub * wordProbAlpha alphaTilt (List.ofFn u) :=
          Finset.sum_le_sum (fun u _ => hq_le u)
      _ = M_ub * ∑ u : Fin d → Bool, wordProbAlpha alphaTilt (List.ofFn u) := by
          rw [← Finset.mul_sum]
      _ = M_ub := by
          rw [sum_wordProbAlpha alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt]) d,
              mul_one]
  -- Part 3: `α M_k > 0.0083` via Bonferroni `1[N = 1] ≥ N - N*(N - 1)`
  have hM_ge : (83 / 10000 : ℝ) < alphaTilt * totalMergeProb A χ d r := by
    rw [totalMergeProb_eq_prob_eq_one hblue hd1 hd2, FinProb.prob_eq_expect_indicator]
    let N : (Fin r → Fin n) → ℕ := fun Y => mergePairCount A χ d Y
    have hbonf : ∀ Y : Fin r → Fin n,
        (N Y : ℝ) - ((N Y * (N Y - 1) : ℕ) : ℝ) ≤
          if mergePairCount A χ d Y = 1 then (1 : ℝ) else 0 := by
      intro Y
      change (N Y : ℝ) - ((N Y * (N Y - 1) : ℕ) : ℝ) ≤ if N Y = 1 then (1 : ℝ) else 0
      rcases N Y with _ | k
      · simp
      · rcases k with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]
          have hne : m + 1 + 1 ≠ 1 := by omega
          simp only [hne, ↓reduceIte]
          push_cast; nlinarith
    have hbonf_exp : P.expect (fun Y => (N Y : ℝ)) -
        P.expect (fun Y => ((N Y * (N Y - 1) : ℕ) : ℝ)) ≤
        P.expect (fun Y => if mergePairCount A χ d Y = 1 then (1 : ℝ) else 0) := by
      rw [← FinProb.expect_sub]
      exact FinProb.expect_mono P hbonf
    have hN_eq : ∀ Y : Fin r → Fin n, (N Y : ℝ) =
        ∑ p ∈ pairs, if hitEdge (prunedBlueEdges A χ d) (Y p.1) (Y p.2) then (1 : ℝ) else 0 := by
      intro Y
      symm
      rw [Finset.sum_boole]
      dsimp only [N]
      rw [mergePairCount_eq_card_pairs]
      congr 2
      ext ⟨i, j⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    have hEN : P.expect (fun Y => (N Y : ℝ)) =
        ((r.choose 2 : ℕ) : ℝ) * (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)) := by
      simp_rw [hN_eq, FinProb.expect_sum, ← FinProb.prob_eq_expect_indicator]
      have hconst : ∀ p ∈ pairs,
          P.prob (fun Y => hitEdge (prunedBlueEdges A χ d) (Y p.1) (Y p.2)) =
            2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2) := by
        intro p hp
        exact pi_uniform_prob_hitEdge (ne_of_lt (Finset.mem_filter.mp hp).2)
          (prunedBlueEdges A χ d) (fun _ => prunedBlueEdges_lt)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_pairs_lt, nsmul_eq_mul]
    have hEN_ge : (43 / 100 : ℝ) * C0Param * (((r : ℝ) - 1) / (r : ℝ)) ≤
        P.expect (fun Y => (N Y : ℝ)) := by
      rw [hEN]
      have hmul : ((r.choose 2 : ℕ) : ℝ) * (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)) =
          ((r : ℝ) * ((r : ℝ) - 1)) * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2) := by
        rw [← hchoose2]; ring
      rw [hmul]
      calc (43 / 100 : ℝ) * C0Param * (((r : ℝ) - 1) / (r : ℝ))
          = ((r : ℝ) * ((r : ℝ) - 1)) * ((43 / 100 : ℝ) * (n : ℝ) * (C0Param * (n : ℝ) / (r : ℝ) ^ 2)) /
              ((n : ℝ) ^ 2) := by field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]
        _ ≤ ((r : ℝ) * ((r : ℝ) - 1)) * ((43 / 100 : ℝ) * (n : ℝ) * betaStar ^ d) / ((n : ℝ) ^ 2) := by
            gcongr; linarith; exact hbeta.1
        _ ≤ ((r : ℝ) * ((r : ℝ) - 1)) * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2) := by
            gcongr; linarith; exact hprops.1
    let offDiag := (pairs ×ˢ pairs).filter (fun q => q.1 ≠ q.2)
    have hN2_eq : ∀ Y : Fin r → Fin n, ((N Y * (N Y - 1) : ℕ) : ℝ) =
        ∑ q ∈ offDiag,
          if hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
             hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2) then (1 : ℝ) else 0 := by
      intro Y
      let M := pairs.filter (fun p => hitEdge (prunedBlueEdges A χ d) (Y p.1) (Y p.2))
      have hMcard : M.card = N Y := by
        dsimp only [N]
        rw [mergePairCount_eq_card_pairs]
        congr 1; ext ⟨i, j⟩
        simp only [M, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_off : (offDiag.filter (fun q =>
          hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
          hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2))).card = M.card * (M.card - 1) := by
        have heq : offDiag.filter (fun q =>
            hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
            hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2)) = M.offDiag := by
          ext ⟨p₁, p₂⟩
          simp only [offDiag, M, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
          tauto
        rw [heq, Finset.offDiag_card]
        rw [Nat.mul_sub_left_distrib, mul_one]
      symm
      rw [Finset.sum_boole, hcard_off, hMcard]
    let disjPairs := offDiag.filter (fun q =>
      q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)
    let sharePairs := offDiag.filter (fun q =>
      ¬ (q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2))
    have hE_edge_le := pruned_edge_prob_sum_le hblue hd1 hd2 (by omega) hbeta.2
    have hdisj_sum : ∑ q ∈ disjPairs,
        P.prob (fun Y => hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
                         hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2)) ≤ M_ub ^ 2 := by
      have hconst : ∀ q ∈ disjPairs,
          P.prob (fun Y => hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
                           hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2)) =
            (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)) ^ 2 := by
        intro q hq
        simp only [disjPairs, offDiag, pairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at hq
        rw [pi_uniform_prob_quad_hitEdge (ne_of_lt hq.1.1.1) hq.2.1 hq.2.2.1 hq.2.2.2.1
          hq.2.2.2.2 (ne_of_lt hq.1.1.2) _ _ (fun _ => prunedBlueEdges_lt)
          (fun _ => prunedBlueEdges_lt), ← sq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (disjPairs.card : ℝ) ≤ ((r.choose 2 : ℕ) : ℝ) ^ 2 := by
        have hsub : disjPairs ⊆ pairs ×ˢ pairs :=
          Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_product, card_pairs_lt] at hc
        exact_mod_cast (by simpa [sq] using hc)
      calc (disjPairs.card : ℝ) * (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)) ^ 2
          ≤ ((r.choose 2 : ℕ) : ℝ) ^ 2 *
              (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)) ^ 2 := by gcongr
        _ = (((r.choose 2 : ℕ) : ℝ) *
              (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2))) ^ 2 := by ring
        _ ≤ M_ub ^ 2 := pow_le_pow_left₀ (by positivity) hE_edge_le 2
    have hshare_sum : ∑ q ∈ sharePairs,
        P.prob (fun Y => hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
                         hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2)) ≤
        8 * betaStar ^ 2 * C0Param ^ 2 / (r : ℝ) := by
      have hterm : ∀ q ∈ sharePairs,
          P.prob (fun Y => hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
                           hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2)) ≤
            8 * (n : ℝ) * betaStar ^ (2 * d) / ((n : ℝ) ^ 3) := by
        intro ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩ hq
        simp only [sharePairs, offDiag, pairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at hq
        rw [prob_share_hitEdge_le hq.1.1.1 hq.1.1.2 hq.1.2 hq.2]
        gcongr
        have hsq : ∀ v : Fin n,
            ((Finset.univ.filter (fun y => hitEdge (prunedBlueEdges A χ d) v y)).card : ℝ) *
            ((Finset.univ.filter (fun z => hitEdge (prunedBlueEdges A χ d) v z)).card : ℝ) =
            ((prunedBlueDeg A χ d v : ℝ) ^ 2) := by
          intro v; rw [card_hitEdge_eq_prunedBlueDeg, sq]
        simp_rw [hsq]
        exact hprops.2.2.1
      have hcard_share : sharePairs.card ≤ r ^ 3 := card_sharePairs_le r
      calc ∑ q ∈ sharePairs,
              P.prob (fun Y => hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
                               hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2))
          ≤ ∑ _ ∈ sharePairs, 8 * (n : ℝ) * betaStar ^ (2 * d) / ((n : ℝ) ^ 3) :=
            Finset.sum_le_sum hterm
        _ = (sharePairs.card : ℝ) * (8 * (n : ℝ) * betaStar ^ (2 * d) / ((n : ℝ) ^ 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r : ℝ) ^ 3 * (8 * (n : ℝ) * (betaStar ^ d) ^ 2 / ((n : ℝ) ^ 3)) := by
            rw [show betaStar ^ (2 * d) = (betaStar ^ d) ^ 2 by rw [mul_comm, pow_mul]]
            have hcast : (sharePairs.card : ℝ) ≤ (r : ℝ) ^ 3 := by exact_mod_cast hcard_share
            gcongr
        _ ≤ (r : ℝ) ^ 3 *
              (8 * (n : ℝ) * (betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2)) ^ 2 / ((n : ℝ) ^ 3)) := by
            have hbd_nn : 0 ≤ betaStar ^ d := by unfold betaStar; positivity
            gcongr; exact hbeta.2
        _ = 8 * betaStar ^ 2 * C0Param ^ 2 / (r : ℝ) := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]
    have hEN2_le : P.expect (fun Y => ((N Y * (N Y - 1) : ℕ) : ℝ)) ≤
        M_ub ^ 2 + 8 * betaStar ^ 2 * C0Param ^ 2 / (r : ℝ) := by
      have h_ind : ∀ q : (Fin r × Fin r) × (Fin r × Fin r),
          P.expect (fun Y =>
            if hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
               hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2) then (1 : ℝ) else 0) =
          P.prob (fun Y => hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
                           hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2)) := by
        intro q
        rw [FinProb.prob_eq_expect_indicator]
        congr 1; funext Y; split_ifs <;> rfl
      simp_rw [hN2_eq, FinProb.expect_sum, h_ind]
      have hpart := Finset.sum_filter_add_sum_filter_not offDiag
        (fun q => q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧ q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2)
        (fun q => P.prob (fun Y => hitEdge (prunedBlueEdges A χ d) (Y q.1.1) (Y q.1.2) ∧
                                   hitEdge (prunedBlueEdges A χ d) (Y q.2.1) (Y q.2.2)))
      linarith
    have hr_ge : (4000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_ratio : (3999 / 4000 : ℝ) ≤ ((r : ℝ) - 1) / (r : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hr_pos]; linarith
    have hinv_r : 8 * betaStar ^ 2 * C0Param ^ 2 / (r : ℝ) ≤
        8 * betaStar ^ 2 * C0Param ^ 2 / 4000 := by
      have : (0 : ℝ) ≤ 8 * betaStar ^ 2 * C0Param ^ 2 := by unfold betaStar C0Param; positivity
      gcongr
    have hnum : (83 / 10000 : ℝ) <
        alphaTilt * ((43 / 100 : ℝ) * C0Param * (3999 / 4000 : ℝ) -
          (M_ub ^ 2 + 8 * betaStar ^ 2 * C0Param ^ 2 / 4000)) := by
      norm_num [alphaTilt, C0Param, M_ub, betaStar]
    have hlb : (43 / 100 : ℝ) * C0Param * (3999 / 4000 : ℝ) -
        (M_ub ^ 2 + 8 * betaStar ^ 2 * C0Param ^ 2 / 4000) ≤
        P.expect (fun Y => if mergePairCount A χ d Y = 1 then (1 : ℝ) else 0) := by
      have h1 : (43 / 100 : ℝ) * C0Param * (3999 / 4000 : ℝ) ≤
          (43 / 100 : ℝ) * C0Param * (((r : ℝ) - 1) / (r : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hr_ratio (by unfold C0Param; positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlb (by norm_num [alphaTilt] : (0 : ℝ) ≤ alphaTilt)
    convert lt_of_lt_of_le hnum hmul using 3
    funext Y; split_ifs <;> rfl
  exact ⟨hq_le, hM_le, hM_ge⟩

/-! ## Total Length & Clean RN Factor Bounds (Theorem 6.2) -/

/-- Deterministic macro-block length `L(m) = L_macro + B_macro · (1 + d_m)`. -/
noncomputable def macroBlockLen (n : ℕ) (δ₀ : ℝ) (m : ℕ) : ℕ :=
  L_macro n + B_macro n * (1 + dEpoch n δ₀ m)

/-- Total Phase 2 word length `L_tot = ∑_{m=1}^M Q_m · L(m)`. -/
noncomputable def phase2TotalLen (n : ℕ) (δ₀ : ℝ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 (M_epochs n), QEpoch n δ₀ m * macroBlockLen n δ₀ m

private lemma log_betaStar_ge : (44 / 100 : ℝ) ≤ Real.log betaStar := by
  have h1 : (4 / 5 : ℝ) ≤ Real.exp (-(22 / 100 : ℝ)) := by
    have hstep : (1 - 22 / 1000 : ℝ) ≤ Real.exp (-(22 / 1000 : ℝ)) := by
      have := Real.add_one_le_exp (-(22 / 1000 : ℝ))
      linarith
    have hpow : (1 - 22 / 1000 : ℝ) ^ (10 : ℕ) ≤ (Real.exp (-(22 / 1000 : ℝ))) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hstep 10
    rw [← Real.exp_nat_mul] at hpow
    have hnum : (4 / 5 : ℝ) ≤ (1 - 22 / 1000 : ℝ) ^ (10 : ℕ) := by norm_num
    have hexp : (10 : ℕ) * (-(22 / 1000 : ℝ)) = -(22 / 100 : ℝ) := by norm_num
    rw [hexp] at hpow
    exact le_trans hnum hpow
  have h2 : Real.exp (22 / 100 : ℝ) ≤ (5 / 4 : ℝ) := by
    rw [Real.exp_neg] at h1
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 5) h1
    rw [inv_inv] at hinv
    have h45 : ((4 / 5 : ℝ))⁻¹ = 5 / 4 := by norm_num
    rw [h45] at hinv
    exact hinv
  have h3 : (22 / 100 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact h2
  have hbeta : betaStar = (5 / 4 : ℝ) ^ (2 : ℕ) := by norm_num [betaStar]
  rw [hbeta, Real.log_pow]
  norm_num
  linarith

private lemma log_betaStar_pos : 0 < Real.log betaStar := by
  linarith [log_betaStar_ge]

private lemma log_two_lt : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 4
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

private lemma log_two_gt : (69 / 100 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hstep : (1 - 69 / 10000 : ℝ) ≤ Real.exp (-(69 / 10000 : ℝ)) := by
    have := Real.add_one_le_exp (-(69 / 10000 : ℝ))
    linarith
  have hpow : (1 - 69 / 10000 : ℝ) ^ (100 : ℕ) ≤ (Real.exp (-(69 / 10000 : ℝ))) ^ (100 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hstep 100
  rw [← Real.exp_nat_mul] at hpow
  have hnum : (1 / 2 : ℝ) < (1 - 69 / 10000 : ℝ) ^ (100 : ℕ) := by norm_num
  have hexp : (100 : ℕ) * (-(69 / 10000 : ℝ)) = -(69 / 100 : ℝ) := by norm_num
  rw [hexp, Real.exp_neg] at hpow
  have hlt : (1 / 2 : ℝ) < (Real.exp (69 / 100 : ℝ))⁻¹ := lt_of_lt_of_le hnum hpow
  have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlt
  rw [inv_inv] at hinv
  have h12 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [h12] at hinv
  exact hinv

private lemma sum_inv_two_pow_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
  induction M with
  | zero => simp
  | succ k ih =>
    have h_eq : ∑ m ∈ Finset.Icc 1 (k + 1), (2 : ℝ) ^ (-(m : ℤ)) =
        1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      clear ih
      induction k with
      | zero => norm_num
      | succ j ihj =>
        rw [Finset.sum_Icc_succ_top (by omega), ihj]
        have hstep : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) =
            2 * (2 : ℝ) ^ (-((j + 2 : ℕ) : ℤ)) := by
          rw [show -((j + 1 : ℕ) : ℤ) = 1 + -((j + 2 : ℕ) : ℤ) by omega,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        linarith
    rw [h_eq]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by positivity
    linarith

private lemma sum_mul_inv_two_pow_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ≤ 2 := by
  have h_eq : ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 k, (m : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) =
      2 - ((k : ℝ) + 2) * (2 : ℝ) ^ (-(k : ℤ)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hstep : (2 : ℝ) ^ (-(j : ℤ)) = 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
        rw [show -(j : ℤ) = 1 + -((j + 1 : ℕ) : ℤ) by omega,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [hstep]
      push_cast
      ring
  rw [h_eq M]
  have hpos : (0 : ℝ) ≤ ((M : ℝ) + 2) * (2 : ℝ) ^ (-(M : ℤ)) := by positivity
  linarith

private lemma dEpoch_le_D_max {n m : ℕ} {δ₀ : ℝ} (hn : N0 ≤ n)
    (hδ0 : 0 < δ₀) (hmM : m ≤ M_epochs n) :
    dEpoch n δ₀ m ≤ D_max n δ₀ := by
  have hlog2 : 500 ≤ log2Real n := log2Real_ge_500 hn
  have hlog2_pos : 0 < log2Real n := by linarith
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < N0 := by unfold N0; positivity
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this hn)
  -- `2^m ≤ 2 * log2Real n`
  have hM_lt : (M_epochs n : ℝ) < Real.log (log2Real n) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (by
      apply div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt (Real.log_pos (by norm_num))))
  have hm_le : (m : ℝ) ≤ Real.log (log2Real n) / Real.log 2 + 1 :=
    le_trans (Nat.cast_le.mpr hmM) (le_of_lt hM_lt)
  have h2m_le : (2 : ℝ) ^ m ≤ 2 * log2Real n := by
    have hpow : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [hpow]
    have hexp_le : (m : ℝ) * Real.log 2 ≤ Real.log (2 * log2Real n) := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hlog2_pos)]
      have := mul_le_mul_of_nonneg_right hm_le (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      rw [add_mul, div_mul_cancel₀ _ hlog2_ne, one_mul] at this
      linarith
    exact le_trans (Real.exp_le_exp.mpr hexp_le) (le_of_eq (Real.exp_log (by positivity)))
  -- `r_m ≥ s_m / 400`
  have hs_pos : 0 < sEpoch n δ₀ m := by
    unfold sEpoch; positivity
  have hr_ge : sEpoch n δ₀ m / 400 ≤ (rEpoch n δ₀ m : ℝ) := Nat.le_ceil _
  have hr_pos : 0 < (rEpoch n δ₀ m : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
  -- `C0 * n / r_m^2 ≤ 9600 * (2^m / δ₀)^2 ≤ 38400 * (log2Real n / δ₀)^2`
  have hratio : C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤
      38400 * (log2Real n / δ₀) ^ 2 := by
    have h1 : C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤
        C0Param * (n : ℝ) / (sEpoch n δ₀ m / 400) ^ 2 := by
      apply div_le_div_of_nonneg_left (by unfold C0Param; positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hr_ge 2
    have h2 : C0Param * (n : ℝ) / (sEpoch n δ₀ m / 400) ^ 2 =
        9600 * ((2 : ℝ) ^ m / δ₀) ^ 2 := by
      unfold C0Param sEpoch
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
      have hzp : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      rw [hzp]
      field_simp [ne_of_gt hn_pos, ne_of_gt hδ0]
      rw [hsq]
      ring
    have h3 : 9600 * ((2 : ℝ) ^ m / δ₀) ^ 2 ≤ 9600 * ((2 * log2Real n) / δ₀) ^ 2 := by
      gcongr
    have h4 : 9600 * ((2 * log2Real n) / δ₀) ^ 2 = 38400 * (log2Real n / δ₀) ^ 2 := by ring
    linarith
  -- `logBetaStar (C0 * n / r_m^2) ≤ 2 * logBetaStar (log2Real n / δ₀) + 35`
  have hlog_le : logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) ≤
      2 * logBetaStar (log2Real n / δ₀) + 35 := by
    unfold logBetaStar
    have harg_pos : 0 < C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 := by
      unfold C0Param; positivity
    have hle1 : Real.log (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) ≤
        Real.log (38400 * (log2Real n / δ₀) ^ 2) :=
      Real.log_le_log harg_pos hratio
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hle1
    have h38400 : Real.log (38400 : ℝ) ≤ 35 * Real.log betaStar := by
      have h35 : (35 : ℝ) * Real.log betaStar = ((35 : ℕ) : ℝ) * Real.log betaStar := by norm_num
      rw [h35, ← Real.log_pow]
      apply Real.log_le_log (by norm_num)
      have hb : (38400 : ℝ) ≤ betaStar ^ (24 : ℕ) := by norm_num [betaStar]
      have hb2 : betaStar ^ (24 : ℕ) ≤ betaStar ^ (35 : ℕ) :=
        pow_le_pow_right₀ (by norm_num [betaStar]) (by norm_num)
      exact le_trans hb hb2
    have hden := log_betaStar_pos
    rw [div_le_iff₀ hden]
    have : (2 * (Real.log (log2Real n / δ₀) / Real.log betaStar) + 35) * Real.log betaStar =
        2 * Real.log (log2Real n / δ₀) + 35 * Real.log betaStar := by
      field_simp [ne_of_gt hden]
    rw [this]
    push_cast at hle1
    linarith
  unfold dEpoch D_max
  apply Nat.ceil_le.mpr
  push_cast
  have hceil_ge : 2 * logBetaStar (log2Real n / δ₀) ≤
      (Nat.ceil (2 * logBetaStar (log2Real n / δ₀)) : ℝ) := Nat.le_ceil _
  linarith

/-- Theorem 6.2(1) (Length Bound): For `n ≥ N₀` and `0 < δ₀ ≤ delta0Base`,
`L_tot ≤ K_len δ₀ ln(e/δ₀) √n + M L_max`. -/
theorem theorem6_2_total_length (n : ℕ) (δ₀ : ℝ) (hn : N0 ≤ n)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ delta0Base)
    (hadm : Phase2Admissible n δ₀) :
    (phase2TotalLen n δ₀ : ℝ) ≤
      K_len * δ₀ * Real.log (Real.exp 1 / δ₀) * Real.sqrt n +
        (M_epochs n : ℝ) * (L_max n : ℝ) := by
  have hlog2 : 500 ≤ log2Real n := log2Real_ge_500 hn
  have hlog2_pos : 0 < log2Real n := by linarith
  have hB_ge : 4 * log2Real n ≤ (B_macro n : ℝ) := Nat.le_ceil _
  have hB_pos : 0 < (B_macro n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < N0 := by unfold N0; positivity
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this hn)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hLmacro_div : (L_macro n : ℝ) / (B_macro n : ℝ) ≤ 221 := by
    rw [div_le_iff₀ hB_pos]
    unfold L_macro tPad tEarly D_nu
    push_cast
    have ht : (tStar n : ℝ) + 1 ≤ (7 / 5 : ℝ) * log2Real n := tStar_add_one_le hn
    nlinarith
  have hlog_inv_pos : 0 ≤ Real.log (1 / δ₀) := by
    apply Real.log_nonneg
    rw [one_le_div hδ0]
    unfold delta0Base at hδ1
    linarith
  have hlog_9600 : Real.log (9600 : ℝ) / Real.log betaStar ≤ 23 := by
    rw [div_le_iff₀ log_betaStar_pos]
    have h23 : (23 : ℝ) * Real.log betaStar = ((23 : ℕ) : ℝ) * Real.log betaStar := by norm_num
    rw [h23, ← Real.log_pow]
    apply Real.log_le_log (by norm_num)
    norm_num [betaStar]
  have hlog2_beta : Real.log 2 / Real.log betaStar ≤ 2 := by
    rw [div_le_iff₀ log_betaStar_pos]
    have h2 : Real.log 2 < 7 / 10 := log_two_lt
    linarith [log_betaStar_ge]
  -- Bound each term in `phase2TotalLen`
  have hterm : ∀ m ∈ Finset.Icc 1 (M_epochs n),
      ((QEpoch n δ₀ m * macroBlockLen n δ₀ m : ℕ) : ℝ) ≤
        390 * sEpoch n δ₀ m *
          (247 + 4 * (m : ℝ) + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) +
        (L_max n : ℝ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hs_pos : 0 < sEpoch n δ₀ m := by unfold sEpoch; positivity
    have hQ_lt : (QEpoch n δ₀ m : ℝ) < 390 * sEpoch n δ₀ m / (B_macro n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdm_le_D : dEpoch n δ₀ m ≤ D_max n δ₀ := dEpoch_le_D_max hn hδ0 hm.2
    have hmb_le : macroBlockLen n δ₀ m ≤ L_max n := by
      unfold macroBlockLen
      have h1 : L_macro n + B_macro n * (1 + dEpoch n δ₀ m) ≤
          L_macro n + B_macro n * (1 + D_max n δ₀) := by gcongr
      have h2 := hadm.2.2.2.2.1
      omega
    -- Bound `dEpoch n δ₀ m` in terms of `m` and `log (1 / δ₀)`
    have hr_ge : sEpoch n δ₀ m / 400 ≤ (rEpoch n δ₀ m : ℝ) := Nat.le_ceil _
    have hr_pos : 0 < (rEpoch n δ₀ m : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
    have hratio : C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤
        9600 * ((2 : ℝ) ^ m * (1 / δ₀)) ^ 2 := by
      have h1 : C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 ≤
          C0Param * (n : ℝ) / (sEpoch n δ₀ m / 400) ^ 2 := by
        apply div_le_div_of_nonneg_left (by unfold C0Param; positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hr_ge 2
      have h2 : C0Param * (n : ℝ) / (sEpoch n δ₀ m / 400) ^ 2 =
          9600 * ((2 : ℝ) ^ m * (1 / δ₀)) ^ 2 := by
        unfold C0Param sEpoch
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
        have hzp : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ) ^ m)⁻¹ := by
          rw [zpow_neg, zpow_natCast]
        rw [hzp]
        field_simp [ne_of_gt hn_pos, ne_of_gt hδ0]
        rw [hsq]
        ring
      linarith
    have hdm_bound : (dEpoch n δ₀ m : ℝ) ≤
        24 + 4 * (m : ℝ) + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀) := by
      have harg_pos : 0 < C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2 := by
        unfold C0Param; positivity
      have hlog_le : logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) ≤
          23 + 4 * (m : ℝ) + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀) := by
        unfold logBetaStar
        have hle1 : Real.log (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2) ≤
            Real.log (9600 * ((2 : ℝ) ^ m * (1 / δ₀)) ^ 2) :=
          Real.log_le_log harg_pos hratio
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            Real.log_mul (by positivity) (by positivity), Real.log_pow] at hle1
        push_cast at hle1
        have hdiv := div_le_div_of_nonneg_right hle1 (le_of_lt log_betaStar_pos)
        rw [add_div, mul_add, add_div, mul_div_assoc (2 : ℝ), mul_div_assoc (m : ℝ),
            mul_div_assoc (2 : ℝ)] at hdiv
        have hterm2 : 2 * ((m : ℝ) * (Real.log 2 / Real.log betaStar)) ≤ 4 * (m : ℝ) := by
          have : (m : ℝ) * (Real.log 2 / Real.log betaStar) ≤ (m : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hlog2_beta (Nat.cast_nonneg m)
          linarith
        have hterm3 : 2 * (Real.log (1 / δ₀) / Real.log betaStar) ≤
            (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀) := by
          rw [div_mul_eq_mul_div, mul_div_assoc]
          gcongr
          exact log_betaStar_ge
        linarith
      by_cases hnonneg : 0 ≤ logBetaStar (C0Param * (n : ℝ) / (rEpoch n δ₀ m : ℝ) ^ 2)
      · have hceil := Nat.ceil_lt_add_one hnonneg
        unfold dEpoch
        linarith
      · have hceil0 : dEpoch n δ₀ m = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hnonneg)
        rw [hceil0]
        push_cast
        positivity
    push_cast
    calc (QEpoch n δ₀ m : ℝ) * (macroBlockLen n δ₀ m : ℝ)
        ≤ (390 * sEpoch n δ₀ m / (B_macro n : ℝ) + 1) * (macroBlockLen n δ₀ m : ℝ) := by
          gcongr
      _ = 390 * sEpoch n δ₀ m * ((macroBlockLen n δ₀ m : ℝ) / (B_macro n : ℝ)) +
            (macroBlockLen n δ₀ m : ℝ) := by ring
      _ ≤ 390 * sEpoch n δ₀ m *
            (247 + 4 * (m : ℝ) + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) +
          (L_max n : ℝ) := by
          have hmb_div : (macroBlockLen n δ₀ m : ℝ) / (B_macro n : ℝ) ≤
              247 + 4 * (m : ℝ) + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀) := by
            unfold macroBlockLen
            push_cast
            rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hB_pos)]
            linarith
          have hmb_cast : (macroBlockLen n δ₀ m : ℝ) ≤ (L_max n : ℝ) := Nat.cast_le.mpr hmb_le
          have hmul : 390 * sEpoch n δ₀ m * ((macroBlockLen n δ₀ m : ℝ) / (B_macro n : ℝ)) ≤
              390 * sEpoch n δ₀ m *
                (247 + 4 * (m : ℝ) + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) :=
            mul_le_mul_of_nonneg_left hmb_div (by positivity)
          linarith
  -- Sum over `m ∈ Icc 1 (M_epochs n)`
  unfold phase2TotalLen
  push_cast
  calc ∑ m ∈ Finset.Icc 1 (M_epochs n), ((QEpoch n δ₀ m : ℝ) * (macroBlockLen n δ₀ m : ℝ))
      ≤ ∑ m ∈ Finset.Icc 1 (M_epochs n),
          (390 * sEpoch n δ₀ m *
            (247 + 4 * (m : ℝ) + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) +
            (L_max n : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have := hterm m hm
        push_cast at this
        exact this
    _ = (390 * (247 + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) *
          (∑ m ∈ Finset.Icc 1 (M_epochs n), (2 : ℝ) ^ (-(m : ℤ))) +
        390 * 4 * (∑ m ∈ Finset.Icc 1 (M_epochs n), (m : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))) *
          (δ₀ * Real.sqrt (n : ℝ)) +
        ((Finset.Icc 1 (M_epochs n)).card : ℝ) * (L_max n : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 1
        simp_rw [sEpoch]
        rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _
        ring
    _ ≤ (390 * (247 + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) * 1 + 390 * 4 * 2) *
          (δ₀ * Real.sqrt (n : ℝ)) +
        (M_epochs n : ℝ) * (L_max n : ℝ) := by
        have hcard : (Finset.Icc 1 (M_epochs n)).card = M_epochs n := by simp
        rw [hcard]
        have hs1 := sum_inv_two_pow_le (M_epochs n)
        have hs2 := sum_mul_inv_two_pow_le (M_epochs n)
        have hcoeff_pos : 0 ≤ 390 * (247 + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) := by
          positivity
        have hsum_le : 390 * (247 + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) *
              (∑ m ∈ Finset.Icc 1 (M_epochs n), (2 : ℝ) ^ (-(m : ℤ))) +
            390 * 4 * (∑ m ∈ Finset.Icc 1 (M_epochs n), (m : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) ≤
            390 * (247 + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) * 1 + 390 * 4 * 2 := by
          nlinarith only [hs1, hs2, hcoeff_pos]
        have hmul := mul_le_mul_of_nonneg_right hsum_le (by positivity : 0 ≤ δ₀ * Real.sqrt (n : ℝ))
        linarith
    _ ≤ K_len * δ₀ * Real.log (Real.exp 1 / δ₀) * Real.sqrt n +
        (M_epochs n : ℝ) * (L_max n : ℝ) := by
        have hlog_eq : Real.log (Real.exp 1 / δ₀) = 1 + Real.log (1 / δ₀) := by
          rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hδ0), Real.log_exp,
              Real.log_div (by norm_num) (ne_of_gt hδ0), Real.log_one]
          ring
        rw [hlog_eq]
        unfold K_len
        have hcoeff : 390 * (247 + (2 / (44 / 100 : ℝ)) * Real.log (1 / δ₀)) * 1 + 390 * 4 * 2 ≤
            100000 * (1 + Real.log (1 / δ₀)) := by
          linarith only [hlog_inv_pos]
        have hmul := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ δ₀ * Real.sqrt (n : ℝ))
        linarith only [hmul]

private lemma handshaking_hitEdge {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ p ∈ E, p.1 < p.2) [∀ v, DecidablePred (fun y => hitEdge E v y)] :
    ∑ v : Fin n, ((Finset.univ.filter (fun y => hitEdge E v y)).card : ℝ) =
      2 * (E.card : ℝ) := by
  classical
  have h1 : ∑ v : Fin n, (Finset.univ.filter (fun y => hitEdge E v y)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n => hitEdge E p.1 p.2)).card := by
    have heq : Finset.univ.filter (fun p : Fin n × Fin n => hitEdge E p.1 p.2) =
        Finset.univ.biUnion (fun v : Fin n =>
          ({v} : Finset (Fin n)) ×ˢ Finset.univ.filter (fun y => hitEdge E v y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, Finset.mem_singleton]
      constructor
      · intro h; exact ⟨x, rfl, h⟩
      · rintro ⟨v, rfl, h⟩; exact h
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro v _; simp
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  rw [card_hitEdge_pairs E hE] at h1
  exact_mod_cast h1

private lemma step_rn_pair_ge {n D : ℕ} [NeZero n] {A : BinaryDFA n} {χ : Fin n → Bool}
    (hblue : goodBlueEvent n D A χ) {d r : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ D) (hr : 1 ≤ r)
    (hbeta2 : betaStar ^ d ≤ betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2))
    (u : Fin d → Bool) (e : Fin r × Fin r) (he_lt : e.1 < e.2) :
    let P := FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))
    let pairs := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
    let η₀ : ℝ := 1000 * betaStar * C0Param / (r : ℝ)
    (1 - M_ub - η₀) * (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) ≤
      P.prob (fun Y =>
        hitEdge (minLexCell A χ u) (Y e.1) (Y e.2) ∧
        ¬ ∃ e' ∈ pairs, e' ≠ e ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)) := by
  classical
  intro P pairs η₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hprops := prunedBlue_props_of_goodBlueEvent hblue hd1 hd2
  have hE_edge_le := pruned_edge_prob_sum_le hblue hd1 hd2 hr hbeta2
  let A_e : (Fin r → Fin n) → Prop := fun Y => hitEdge (minLexCell A χ u) (Y e.1) (Y e.2)
  let B_e : (Fin r → Fin n) → Prop :=
    fun Y => ∃ e' ∈ pairs, e' ≠ e ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)
  have hAe : P.prob A_e = 2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2) :=
    pi_uniform_prob_hitEdge (ne_of_lt he_lt) (minLexCell A χ u) (fun _ => minLexCell_lt)
  have hAe_nn : 0 ≤ P.prob A_e := FinProb.prob_nonneg P _
  have hsplit : P.prob A_e - P.prob (fun Y => A_e Y ∧ B_e Y) ≤
      P.prob (fun Y => A_e Y ∧ ¬ B_e Y) := by
    have h1 : P.prob A_e ≤ P.prob (fun Y => A_e Y ∧ ¬ B_e Y) + P.prob (fun Y => A_e Y ∧ B_e Y) :=
      le_trans (FinProb.prob_mono P (fun Y h => by by_cases hB : B_e Y <;> tauto))
        (FinProb.prob_or_le P _ _)
    linarith
  let other := pairs.filter (fun e' => e' ≠ e)
  let otherDisj := other.filter (fun e' =>
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2)
  let otherShare := other.filter (fun e' =>
    ¬ (e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2))
  have hAB_le : P.prob (fun Y => A_e Y ∧ B_e Y) ≤
      ∑ e' ∈ other, P.prob (fun Y => A_e Y ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)) :=
    le_trans (FinProb.prob_mono P (by
      rintro Y ⟨hA, e', he', hne, hhit⟩
      exact ⟨e', Finset.mem_filter.mpr ⟨he', hne⟩, hA, hhit⟩))
      (FinProb.prob_exists_finset_le P other _)
  have hdisj_le : ∑ e' ∈ otherDisj,
      P.prob (fun Y => A_e Y ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)) ≤
      M_ub * P.prob A_e := by
    have hconst : ∀ e' ∈ otherDisj,
        P.prob (fun Y => A_e Y ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)) =
          P.prob A_e * (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)) := by
      intro e' he'
      simp only [otherDisj, other, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      rw [hAe]
      exact pi_uniform_prob_quad_hitEdge (ne_of_lt he_lt) he'.2.1 he'.2.2.1 he'.2.2.2.1
        he'.2.2.2.2 (ne_of_lt he'.1.1) _ _ (fun _ => minLexCell_lt)
        (fun _ => prunedBlueEdges_lt)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (otherDisj.card : ℝ) ≤ ((r.choose 2 : ℕ) : ℝ) := by
      have hc := Finset.card_le_card
        (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _) : otherDisj ⊆ pairs)
      rw [card_pairs_lt] at hc; exact_mod_cast hc
    calc (otherDisj.card : ℝ) *
            (P.prob A_e * (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2)))
        = ((otherDisj.card : ℝ) * (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2))) *
            P.prob A_e := by ring
      _ ≤ (((r.choose 2 : ℕ) : ℝ) * (2 * ((prunedBlueEdges A χ d).card : ℝ) / ((n : ℝ) ^ 2))) *
            P.prob A_e := by gcongr
      _ ≤ M_ub * P.prob A_e := by gcongr
  have hshare_le : ∑ e' ∈ otherShare,
      P.prob (fun Y => A_e Y ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)) ≤
      η₀ * P.prob A_e := by
    have hhand := handshaking_hitEdge (minLexCell A χ u) (fun _ => minLexCell_lt)
    have hdeg_bound : (∑ v : Fin n,
        ((Finset.univ.filter (fun y => hitEdge (minLexCell A χ u) v y)).card : ℝ) *
        ((Finset.univ.filter (fun z => hitEdge (prunedBlueEdges A χ d) v z)).card : ℝ)) /
          ((n : ℝ) ^ 3) ≤ (500 * betaStar ^ d / (n : ℝ)) * P.prob A_e := by
      rw [hAe]
      have hsum_le : ∑ v : Fin n,
          ((Finset.univ.filter (fun y => hitEdge (minLexCell A χ u) v y)).card : ℝ) *
          ((Finset.univ.filter (fun z => hitEdge (prunedBlueEdges A χ d) v z)).card : ℝ) ≤
          (500 * betaStar ^ d) * (2 * ((minLexCell A χ u).card : ℝ)) := by
        calc ∑ v : Fin n,
              ((Finset.univ.filter (fun y => hitEdge (minLexCell A χ u) v y)).card : ℝ) *
              ((Finset.univ.filter (fun z => hitEdge (prunedBlueEdges A χ d) v z)).card : ℝ)
            ≤ ∑ v : Fin n,
              ((Finset.univ.filter (fun y => hitEdge (minLexCell A χ u) v y)).card : ℝ) *
              (500 * betaStar ^ d) := by
                apply Finset.sum_le_sum; intro v _
                have hd_v : ((Finset.univ.filter (fun z =>
                    hitEdge (prunedBlueEdges A χ d) v z)).card : ℝ) ≤ 500 * betaStar ^ d := by
                  rw [card_hitEdge_eq_prunedBlueDeg]; exact hprops.2.1 v
                exact mul_le_mul_of_nonneg_left hd_v (Nat.cast_nonneg _)
          _ = (500 * betaStar ^ d) * ∑ v : Fin n,
              ((Finset.univ.filter (fun y => hitEdge (minLexCell A χ u) v y)).card : ℝ) := by
                rw [← Finset.sum_mul, mul_comm]
          _ = (500 * betaStar ^ d) * (2 * ((minLexCell A χ u).card : ℝ)) := by rw [hhand]
      calc (∑ v : Fin n,
              ((Finset.univ.filter (fun y => hitEdge (minLexCell A χ u) v y)).card : ℝ) *
              ((Finset.univ.filter (fun z => hitEdge (prunedBlueEdges A χ d) v z)).card : ℝ)) /
              ((n : ℝ) ^ 3)
          ≤ ((500 * betaStar ^ d) * (2 * ((minLexCell A χ u).card : ℝ))) / ((n : ℝ) ^ 3) := by gcongr
        _ = (500 * betaStar ^ d / (n : ℝ)) *
              (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) := by
            field_simp [ne_of_gt hn_pos]
    have hterm_s : ∀ e' ∈ otherShare,
        P.prob (fun Y => A_e Y ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)) ≤
          (500 * betaStar ^ d / (n : ℝ)) * P.prob A_e := by
      intro ⟨i₂, j₂⟩ he'
      simp only [otherShare, other, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      rw [prob_share_hitEdge_le he_lt he'.1.1 he'.1.2.symm he'.2]
      exact hdeg_bound
    have hcard_s : otherShare.card ≤ 2 * r := card_otherShare_le e
    calc ∑ e' ∈ otherShare,
            P.prob (fun Y => A_e Y ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2))
        ≤ ∑ _ ∈ otherShare, (500 * betaStar ^ d / (n : ℝ)) * P.prob A_e :=
          Finset.sum_le_sum hterm_s
      _ = (otherShare.card : ℝ) * ((500 * betaStar ^ d / (n : ℝ)) * P.prob A_e) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (r : ℝ)) * ((500 * (betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2)) / (n : ℝ)) *
            P.prob A_e) := by
          have hcast : (otherShare.card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hcard_s
          have hbd_nn : 0 ≤ betaStar ^ d := by unfold betaStar; positivity
          gcongr
      _ = η₀ * P.prob A_e := by
          dsimp only [η₀]; field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]; ring
  have hpart := Finset.sum_filter_add_sum_filter_not other
    (fun e' => e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2)
    (fun e' => P.prob (fun Y => A_e Y ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)))
  rw [hAe] at hsplit hdisj_le hshare_le
  linarith

/-- Theorem 6.2(2) (Single-Step Cancelled `b`-Step RN Inequality): on `goodBlueEvent n D`,
when `r ≥ 10^5`, the Hit+Miss density ratio cancels `+ρ_u` and is bounded by `Λ < 1.055`. -/
theorem theorem6_2_step_rn_bound {n D : ℕ} [NeZero n] {A : BinaryDFA n} {χ : Fin n → Bool}
    (hblue : goodBlueEvent n D A χ) {d r : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ D)
    (hr : 100000 ≤ r)
    (hbeta : C0Param * (n : ℝ) / (r : ℝ) ^ 2 ≤ betaStar ^ d ∧
             betaStar ^ d ≤ betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2))
    (u : Fin d → Bool) :
    let pu := ((r.choose 2 : ℝ) * (2 * ((minLexCell A χ u).card : ℝ))) / ((n : ℝ) ^ 2)
    let M := totalMergeProb A χ d r
    let q := qMerge A χ r u
    let pα := wordProbAlpha alphaTilt (List.ofFn u)
    (pα - q) / (1 - M) + pu ≤ LambdaRN * pα := by
  classical
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hprops := prunedBlue_props_of_goodBlueEvent hblue hd1 hd2
  have h61 := lemma6_1_merge_rate hblue hd1 hd2 (by omega) hbeta
  let P := FinProb.pi (fun _ : Fin r => FinProb.uniform (Ω := Fin n))
  let pairs := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
  let η₀ : ℝ := 1000 * betaStar * C0Param / (r : ℝ)
  let U_e : Fin r × Fin r → Finset (Fin r → Fin n) := fun e =>
    Finset.univ.filter (fun Y =>
      hitEdge (minLexCell A χ u) (Y e.1) (Y e.2) ∧
      ¬ ∃ e' ∈ pairs, e' ≠ e ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2))
  have hdisj : Set.PairwiseDisjoint pairs U_e := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro Y hY₁ hY₂
    simp only [U_e, Finset.mem_filter, Finset.mem_univ, true_and] at hY₁ hY₂
    apply hY₁.2
    refine ⟨e₂, he₂, hne.symm, ?_⟩
    rcases hY₂.1 with ⟨hlt, h⟩ | ⟨hlt, h⟩
    · exact Or.inl ⟨hlt, minLexCell_subset_pruned u h⟩
    · exact Or.inr ⟨hlt, minLexCell_subset_pruned u h⟩
  have hsub_q : pairs.biUnion U_e ⊆ Finset.univ.filter (fun Y =>
      mergePairCount A χ d Y = 1 ∧
      ∃ i j : Fin r, i < j ∧ hitEdge (minLexCell A χ u) (Y i) (Y j)) := by
    intro Y hY
    rw [Finset.mem_biUnion] at hY
    rcases hY with ⟨e, he, hYe⟩
    simp only [pairs, U_e, Finset.mem_filter, Finset.mem_univ, true_and] at he hYe ⊢
    refine ⟨?_, e.1, e.2, he, hYe.1⟩
    rw [mergePairCount_eq_card_pairs]
    have hfilter_eq : Finset.univ.filter (fun p : Fin r × Fin r =>
        p.1 < p.2 ∧ hitEdge (prunedBlueEdges A χ d) (Y p.1) (Y p.2)) = {e} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨hp_lt, hp_hit⟩
        by_contra hne
        exact hYe.2 ⟨p, by simp [hp_lt], hne, hp_hit⟩
      · rintro rfl
        refine ⟨he, ?_⟩
        rcases hYe.1 with ⟨hlt, h⟩ | ⟨hlt, h⟩
        · exact Or.inl ⟨hlt, minLexCell_subset_pruned u h⟩
        · exact Or.inr ⟨hlt, minLexCell_subset_pruned u h⟩
    rw [hfilter_eq, Finset.card_singleton]
  have hq_ge_sum : ∑ e ∈ pairs, P.prob (fun Y =>
      hitEdge (minLexCell A χ u) (Y e.1) (Y e.2) ∧
      ¬ ∃ e' ∈ pairs, e' ≠ e ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)) ≤
      qMerge A χ r u := by
    unfold qMerge FinProb.prob
    have h1 : ∑ e ∈ pairs, P.prob (fun Y =>
        hitEdge (minLexCell A χ u) (Y e.1) (Y e.2) ∧
        ¬ ∃ e' ∈ pairs, e' ≠ e ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)) =
        ∑ e ∈ pairs, ∑ Y ∈ U_e e, P.weight Y := by
      unfold FinProb.prob
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext Y; simp only [U_e, Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : ∑ Y ∈ Finset.univ.filter (fun Y =>
          mergePairCount A χ d Y = 1 ∧
          ∃ i j : Fin r, i < j ∧ hitEdge (minLexCell A χ u) (Y i) (Y j)), P.weight Y =
        ∑ Y ∈ Finset.univ.filter (fun Y =>
          mergePairCount A χ d Y = 1 ∧
          ∃ i j : Fin r, i < j ∧
            ((Y i < Y j ∧ (Y i, Y j) ∈ minLexCell A χ u) ∨
             (Y j < Y i ∧ (Y j, Y i) ∈ minLexCell A χ u))), P.weight Y := by
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext Y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    calc _ = ∑ e ∈ pairs, ∑ Y ∈ U_e e, P.weight Y := by
            apply Finset.sum_congr rfl; intro e _
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext Y; simp only [U_e, Finset.mem_filter, Finset.mem_univ, true_and]
      _ = ∑ Y ∈ pairs.biUnion U_e, P.weight Y := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ Y ∈ Finset.univ.filter (fun Y =>
            mergePairCount A χ d Y = 1 ∧
            ∃ i j : Fin r, i < j ∧ hitEdge (minLexCell A χ u) (Y i) (Y j)), P.weight Y :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_q (fun Y _ _ => P.nonneg Y)
      _ = _ := by
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext Y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  set pu : ℝ := ((r.choose 2 : ℕ) : ℝ) * (2 * ((minLexCell A χ u).card : ℝ)) / ((n : ℝ) ^ 2)
  set M : ℝ := totalMergeProb A χ d r
  set q : ℝ := qMerge A χ r u
  set pα : ℝ := wordProbAlpha alphaTilt (List.ofFn u)
  have hq_lb : (1 - M_ub - η₀) * pu ≤ q := by
    calc (1 - M_ub - η₀) * pu
        = ∑ _ ∈ pairs, (1 - M_ub - η₀) * (2 * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)) := by
          dsimp only [pu]; rw [Finset.sum_const, card_pairs_lt, nsmul_eq_mul]; ring
      _ ≤ ∑ e ∈ pairs, P.prob (fun Y =>
            hitEdge (minLexCell A χ u) (Y e.1) (Y e.2) ∧
            ¬ ∃ e' ∈ pairs, e' ≠ e ∧ hitEdge (prunedBlueEdges A χ d) (Y e'.1) (Y e'.2)) :=
          Finset.sum_le_sum (fun e he =>
            step_rn_pair_ge hblue hd1 hd2 (by omega) hbeta.2 u e (Finset.mem_filter.mp he).2)
      _ ≤ q := hq_ge_sum
  have hpα_nn : 0 ≤ pα := by unfold pα wordProbAlpha alphaTilt; positivity
  have hchoose2_le : ((r.choose 2 : ℕ) : ℝ) * 2 ≤ (r : ℝ) ^ 2 := by
    rw [choose_two_mul_two_eq r (by omega)]; nlinarith
  have hpu_le : pu ≤ M_ub * pα := by
    have hcell := hprops.2.2.2.2 u
    have hmul : pu = (((r.choose 2 : ℕ) : ℝ) * 2) * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2) := by
      dsimp only [pu]; ring
    rw [hmul]
    calc (((r.choose 2 : ℕ) : ℝ) * 2) * ((minLexCell A χ u).card : ℝ) / ((n : ℝ) ^ 2)
        ≤ (r : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * betaStar ^ d * pα) / ((n : ℝ) ^ 2) := by gcongr
      _ ≤ (r : ℝ) ^ 2 * ((11 / 20 : ℝ) * (n : ℝ) * (betaStar * (C0Param * (n : ℝ) / (r : ℝ) ^ 2)) *
            pα) / ((n : ℝ) ^ 2) := by gcongr; exact hbeta.2
      _ = M_ub * pα := by
          unfold M_ub betaStar C0Param
          field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]; ring
  have h1mMub_pos : (0 : ℝ) < 1 - M_ub := by norm_num [M_ub]
  have h1mM_ge : 1 - M_ub ≤ 1 - M := by linarith [h61.2.1]
  have hpa_sub_q_nn : 0 ≤ pα - q := by
    have hq_le := h61.1 u
    have : M_ub ≤ 1 := by norm_num [M_ub]
    nlinarith
  have hη₀_nn : 0 ≤ η₀ := by dsimp only [η₀]; unfold betaStar C0Param; positivity
  have hη₀_mul : η₀ * M_ub ≤ 1 / 10000 := by
    have hr_ge : (100000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hη_le : η₀ ≤ 1000 * betaStar * C0Param / 100000 := by
      dsimp only [η₀]
      have : (0 : ℝ) ≤ 1000 * betaStar * C0Param := by unfold betaStar C0Param; positivity
      gcongr
    have hnum : (1000 * betaStar * C0Param / 100000) * M_ub ≤ 1 / 10000 := by
      norm_num [betaStar, C0Param, M_ub]
    have hMub_nn : (0 : ℝ) ≤ M_ub := by norm_num [M_ub]
    nlinarith
  calc (pα - q) / (1 - M) + pu
      ≤ (pα - q) / (1 - M_ub) + pu := by gcongr
    _ ≤ (pα - (1 - M_ub - η₀) * pu) / (1 - M_ub) + pu := by gcongr
    _ = (pα + η₀ * pu) / (1 - M_ub) := by field_simp [ne_of_gt h1mMub_pos]; ring
    _ ≤ (pα + η₀ * (M_ub * pα)) / (1 - M_ub) := by gcongr
    _ = ((1 + η₀ * M_ub) / (1 - M_ub)) * pα := by ring
    _ ≤ LambdaRN * pα := by unfold LambdaRN; gcongr; linarith

/-- Theorem 6.2(2) (`W_b(q)` Hoeffding & RN product bound): for `n ≥ N₀`,
`ℙ_α(#_b(c₁..c_{B_macro}) > 0.405 B_macro) < 0.0005` and `Λ^{0.405 B_macro} < 2 n^{0.125}`. -/
theorem theorem6_2_Wb_bounds (n : ℕ) (hn : N0 ≤ n) :
    (FinProb.wordDist alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt])
      (B_macro n)).prob (fun c =>
        (405 / 1000 : ℝ) * (B_macro n : ℝ) <
          ((Finset.univ.filter (fun i => c i = true)).card : ℝ)) <
      5 / 10000 ∧
    LambdaRN ^ ((405 / 1000 : ℝ) * (B_macro n : ℝ)) <
      2 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
  have hlog2 : 500 ≤ log2Real n := log2Real_ge_500 hn
  have hB_ge_4 : 4 * log2Real n ≤ (B_macro n : ℝ) := Nat.le_ceil _
  have hB_ge : (2000 : ℝ) ≤ (B_macro n : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B_macro n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < N0 := by unfold N0; positivity
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this hn)
  constructor
  · -- Part 1: Hoeffding upper tail on `wordDist`
    let P : Fin (B_macro n) → FinProb Bool :=
      fun _ => FinProb.bernoulli alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt])
    let f : ∀ _ : Fin (B_macro n), Bool → ℝ := fun _ b => if b = true then 1 else 0
    have hfab : ∀ (i : Fin (B_macro n)) (x : Bool), (0 : ℝ) ≤ f i x ∧ f i x ≤ 1 := by
      intro i x; cases x <;> simp [f]
    have hexp : ∀ i : Fin (B_macro n), (P i).expect (f i) = alphaTilt := by
      intro i; simp [P, f, FinProb.expect, FinProb.bernoulli]
    have hsum_exp : ∑ i : Fin (B_macro n), (P i).expect (f i) = (B_macro n : ℝ) * alphaTilt := by
      simp [hexp]
    have hsum_f : ∀ c : Fin (B_macro n) → Bool,
        ∑ i : Fin (B_macro n), f i (c i) =
          ((Finset.univ.filter (fun i => c i = true)).card : ℝ) := by
      intro c; simp [f, Finset.sum_boole]
    have hden : (0 : ℝ) < ∑ _ : Fin (B_macro n), ((1 : ℝ) - 0) ^ 2 := by
      simpa using hB_pos
    have hhoeff := FinProb.hoeffding_pi_upper P f (fun _ => 0) (fun _ => 1) hfab
      (t := (9 / 200 : ℝ) * (B_macro n : ℝ)) (by positivity) hden
    have hmono : (FinProb.wordDist alphaTilt (by norm_num [alphaTilt])
        (by norm_num [alphaTilt]) (B_macro n)).prob (fun c =>
          (405 / 1000 : ℝ) * (B_macro n : ℝ) <
            ((Finset.univ.filter (fun i => c i = true)).card : ℝ)) ≤
        (FinProb.pi P).prob (fun c =>
          (9 / 200 : ℝ) * (B_macro n : ℝ) ≤
            (∑ i, f i (c i)) - ∑ i, (P i).expect (f i)) := by
      apply FinProb.prob_mono
      intro c hc
      rw [hsum_f, hsum_exp]
      unfold alphaTilt
      linarith
    have hexp_bound : Real.exp (-2 * ((9 / 200 : ℝ) * (B_macro n : ℝ)) ^ 2 /
        ∑ _ : Fin (B_macro n), ((1 : ℝ) - 0) ^ 2) < 5 / 10000 := by
      have hsimp : -2 * ((9 / 200 : ℝ) * (B_macro n : ℝ)) ^ 2 /
          ∑ _ : Fin (B_macro n), ((1 : ℝ) - 0) ^ 2 = -(81 / 20000 : ℝ) * (B_macro n : ℝ) := by
        simp only [sub_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        field_simp [ne_of_gt hB_pos]
        ring
      rw [hsimp]
      have hle_neg8 : -(81 / 20000 : ℝ) * (B_macro n : ℝ) ≤ -8 := by linarith
      have hexp8 : (2000 : ℝ) < Real.exp 8 := by
        have hstep : (11 / 10 : ℝ) ≤ Real.exp (1 / 10 : ℝ) := by
          have := Real.add_one_le_exp (1 / 10 : ℝ)
          linarith
        have hpow : (11 / 10 : ℝ) ^ (80 : ℕ) ≤ (Real.exp (1 / 10 : ℝ)) ^ (80 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hstep 80
        rw [← Real.exp_nat_mul] at hpow
        have hnum : (2000 : ℝ) < (11 / 10 : ℝ) ^ (80 : ℕ) := by norm_num
        have h8 : (80 : ℕ) * (1 / 10 : ℝ) = 8 := by norm_num
        rw [h8] at hpow
        exact lt_of_lt_of_le hnum hpow
      calc Real.exp (-(81 / 20000 : ℝ) * (B_macro n : ℝ))
          ≤ Real.exp (-8) := Real.exp_le_exp.mpr hle_neg8
        _ = (Real.exp 8)⁻¹ := Real.exp_neg 8
        _ < (2000 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp8
        _ = 5 / 10000 := by norm_num
    exact lt_of_le_of_lt (le_trans hmono hhoeff) hexp_bound
  · -- Part 2: `Λ^{0.405 B_macro} < 2 n^{1/8}`
    have hLam_pos : 0 < LambdaRN := by norm_num [LambdaRN, M_ub]
    have hLam_le : LambdaRN ≤ Real.exp (531 / 10000 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (531 / 10000 : ℝ)) (by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hnum : LambdaRN ≤ 1 + (531 / 10000 : ℝ) + (531 / 10000 : ℝ) ^ 2 / 2 := by
        norm_num [LambdaRN, M_ub]
      linarith
    have hlog_Lam : Real.log LambdaRN ≤ 531 / 10000 := by
      rw [Real.log_le_iff_le_exp hLam_pos]
      exact hLam_le
    have hB_lt : (B_macro n : ℝ) < 4 * log2Real n + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := log_two_gt
    have hlog_n : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
      unfold log2Real
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    have hexp_lt : ((405 / 1000 : ℝ) * (B_macro n : ℝ)) * Real.log LambdaRN <
        Real.log (2 * (n : ℝ) ^ ((1 : ℝ) / 8)) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos, hlog_n]
      have h1 : ((405 / 1000 : ℝ) * (B_macro n : ℝ)) * Real.log LambdaRN ≤
          ((405 / 1000 : ℝ) * (4 * log2Real n + 1)) * (531 / 10000 : ℝ) := by
        have hle1 : (405 / 1000 : ℝ) * (B_macro n : ℝ) ≤ (405 / 1000 : ℝ) * (4 * log2Real n + 1) := by
          linarith
        have hlog_nonneg : 0 ≤ Real.log LambdaRN := Real.log_nonneg (by norm_num [LambdaRN, M_ub])
        calc ((405 / 1000 : ℝ) * (B_macro n : ℝ)) * Real.log LambdaRN
            ≤ ((405 / 1000 : ℝ) * (4 * log2Real n + 1)) * Real.log LambdaRN :=
              mul_le_mul_of_nonneg_right hle1 hlog_nonneg
          _ ≤ ((405 / 1000 : ℝ) * (4 * log2Real n + 1)) * (531 / 10000 : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_Lam (by linarith)
      nlinarith only [h1, hlog2, hlog2_gt]
    rw [Real.rpow_def_of_pos hLam_pos, mul_comm]
    calc Real.exp (((405 / 1000 : ℝ) * (B_macro n : ℝ)) * Real.log LambdaRN)
        < Real.exp (Real.log (2 * (n : ℝ) ^ ((1 : ℝ) / 8))) := Real.exp_lt_exp.mpr hexp_lt
      _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 8) := Real.exp_log (by positivity)

/-! ## Monotone-Lag Word Event `W_mon` & Blue-Safe Red-Endpoint Density `E_{D_R}` (Lemma 6.3) -/

/-- Monotone-lag exclusion event `W_mon` on a word `w` of length `L ≥ 8 t_early`:
no non-increasing sequence `t_early - 1 ≥ ℓ₁ ≥ … ≥ ℓ_{7 t_early} ≥ 1` matches `w` at every
step `t_early + i` with `t_early + i - ℓ_i`. -/
def monotoneLagFree (t_e : ℕ) (w : List Bool) : Prop :=
  ¬ ∃ ℓ : Fin (7 * t_e) → ℕ,
      (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ t_e - 1) ∧
      (∀ i j : Fin (7 * t_e), i ≤ j → ℓ j ≤ ℓ i) ∧
      (∀ i : Fin (7 * t_e),
        w[t_e + i.1]? = w[t_e + i.1 - ℓ i]?)

private lemma strictMono_eq_of_image_eq {k M : ℕ} {g₁ g₂ : Fin k → Fin M}
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂)
    (him : Finset.univ.image g₁ = Finset.univ.image g₂) : g₁ = g₂ := by
  funext i
  induction h : i.1 using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    have hmem₁ : g₁ i ∈ Finset.univ.image g₂ := by
      rw [← him]; exact Finset.mem_image_of_mem g₁ (Finset.mem_univ i)
    have hmem₂ : g₂ i ∈ Finset.univ.image g₁ := by
      rw [him]; exact Finset.mem_image_of_mem g₂ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem₁ with ⟨j₂, _, hj₂⟩
    rcases Finset.mem_image.mp hmem₂ with ⟨j₁, _, hj₁⟩
    have hle₁ : i ≤ j₂ := by
      by_contra hlt
      have hlt' : j₂ < i := lt_of_not_ge hlt
      have heq := ih j₂.1 (by omega) j₂ rfl
      rw [← heq] at hj₂
      exact ne_of_lt (hg₁ hlt') hj₂
    have hle₂ : i ≤ j₁ := by
      by_contra hlt
      have hlt' : j₁ < i := lt_of_not_ge hlt
      have heq := ih j₁.1 (by omega) j₁ rfl
      rw [heq] at hj₁
      exact ne_of_lt (hg₂ hlt') hj₁
    exact le_antisymm (by rw [← hj₁]; exact hg₁.monotone hle₂) (by rw [← hj₂]; exact hg₂.monotone hle₁)

private lemma card_antitone_lags_le (t_e : ℕ) (ht : 2 ≤ t_e) :
    (Finset.univ.filter (fun f : Fin (7 * t_e) → Fin (t_e - 1) =>
      ∀ i j : Fin (7 * t_e), i ≤ j → f j ≤ f i)).card ≤ (8 * t_e).choose t_e := by
  let S := Finset.univ.filter (fun f : Fin (7 * t_e) → Fin (t_e - 1) =>
    ∀ i j : Fin (7 * t_e), i ≤ j → f j ≤ f i)
  let mkMap : (Fin (7 * t_e) → Fin (t_e - 1)) → Fin (7 * t_e) → Fin (8 * t_e) := fun f i =>
    ⟨(f ⟨7 * t_e - 1 - i.1, by omega⟩).1 + i.1, by
      have h1 := (f ⟨7 * t_e - 1 - i.1, by omega⟩).2
      have h2 := i.2
      omega⟩
  have hstrict : ∀ f ∈ S, StrictMono (mkMap f) := by
    intro f hf i j hij
    have hant := (Finset.mem_filter.mp hf).2
    have hrev : (⟨7 * t_e - 1 - j.1, by omega⟩ : Fin (7 * t_e)) ≤
        ⟨7 * t_e - 1 - i.1, by omega⟩ := by
      change 7 * t_e - 1 - j.1 ≤ 7 * t_e - 1 - i.1
      have : i.1 < j.1 := hij
      omega
    have hfle := hant _ _ hrev
    change (f ⟨7 * t_e - 1 - i.1, by omega⟩).1 + i.1 <
      (f ⟨7 * t_e - 1 - j.1, by omega⟩).1 + j.1
    have hle_nat : (f ⟨7 * t_e - 1 - i.1, by omega⟩).1 ≤ (f ⟨7 * t_e - 1 - j.1, by omega⟩).1 := hfle
    have hij_nat : i.1 < j.1 := hij
    omega
  let Φ : (Fin (7 * t_e) → Fin (t_e - 1)) → Finset (Fin (8 * t_e)) :=
    fun f => Finset.univ.image (mkMap f)
  have hinj : Set.InjOn Φ S := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hmap_eq := strictMono_eq_of_image_eq (hstrict f₁ hf₁) (hstrict f₂ hf₂) heq
    funext k
    have hval := congrArg (fun g => (g ⟨7 * t_e - 1 - k.1, by omega⟩).1) hmap_eq
    dsimp only [mkMap] at hval
    have hidx : ∀ h : 7 * t_e - 1 - (7 * t_e - 1 - k.1) < 7 * t_e,
        (⟨7 * t_e - 1 - (7 * t_e - 1 - k.1), h⟩ : Fin (7 * t_e)) = k :=
      fun _ => Fin.ext (by dsimp only; have := k.2; omega)
    rw [hidx] at hval
    exact Fin.ext (by omega)
  have hsub : S.image Φ ⊆ (Finset.univ : Finset (Fin (8 * t_e))).powersetCard (7 * t_e) := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨f, hf, rfl⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (hstrict f hf).injective, Finset.card_univ, Fintype.card_fin]
  have hcard : S.card ≤ (8 * t_e).choose (7 * t_e) := by
    calc S.card = (S.image Φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (Fin (8 * t_e))).powersetCard (7 * t_e)).card :=
          Finset.card_le_card hsub
      _ = (8 * t_e).choose (7 * t_e) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsym : (8 * t_e).choose (7 * t_e) = (8 * t_e).choose t_e := by
    rw [← Nat.choose_symm (by omega : 7 * t_e ≤ 8 * t_e)]
    congr 1; omega
  exact le_trans hcard (le_of_eq hsym)

private lemma choose_eight_le_pow (t_e : ℕ) :
    (((8 * t_e).choose t_e : ℕ) : ℝ) ≤ ((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) ^ t_e := by
  have hbin := add_pow (1 / 8 : ℝ) (7 / 8 : ℝ) (8 * t_e)
  have h1 : ((1 / 8 : ℝ) + 7 / 8) ^ (8 * t_e) = 1 := by norm_num
  rw [h1] at hbin
  have hterm : (1 / 8 : ℝ) ^ t_e * (7 / 8 : ℝ) ^ (8 * t_e - t_e) * (((8 * t_e).choose t_e : ℕ) : ℝ) ≤ 1 := by
    calc (1 / 8 : ℝ) ^ t_e * (7 / 8 : ℝ) ^ (8 * t_e - t_e) * (((8 * t_e).choose t_e : ℕ) : ℝ)
        ≤ ∑ m ∈ Finset.range (8 * t_e + 1),
            (1 / 8 : ℝ) ^ m * (7 / 8 : ℝ) ^ (8 * t_e - m) * (((8 * t_e).choose m : ℕ) : ℝ) :=
          Finset.single_le_sum (f := fun m =>
            (1 / 8 : ℝ) ^ m * (7 / 8 : ℝ) ^ (8 * t_e - m) * (((8 * t_e).choose m : ℕ) : ℝ))
            (fun m _ => by positivity) (Finset.mem_range.mpr (show t_e < 8 * t_e + 1 by omega))
      _ = 1 := hbin.symm
  have hsub : 8 * t_e - t_e = 7 * t_e := by omega
  rw [hsub] at hterm
  have hprod : ((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) ^ t_e *
      ((1 / 8 : ℝ) ^ t_e * (7 / 8 : ℝ) ^ (7 * t_e)) = 1 := by
    rw [show (7 / 8 : ℝ) ^ (7 * t_e) = ((7 / 8 : ℝ) ^ (7 : ℕ)) ^ t_e by rw [pow_mul]]
    rw [← mul_pow, ← mul_pow]
    have : ((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) * ((1 / 8 : ℝ) * (7 / 8 : ℝ) ^ (7 : ℕ)) = 1 := by norm_num
    rw [this, one_pow]
  have hmul := mul_le_mul_of_nonneg_left hterm
    (by positivity : (0 : ℝ) ≤ ((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) ^ t_e)
  calc (((8 * t_e).choose t_e : ℕ) : ℝ)
      = (((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) ^ t_e *
          ((1 / 8 : ℝ) ^ t_e * (7 / 8 : ℝ) ^ (7 * t_e))) *
          (((8 * t_e).choose t_e : ℕ) : ℝ) := by rw [hprod, one_mul]
    _ = ((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) ^ t_e *
          ((1 / 8 : ℝ) ^ t_e * (7 / 8 : ℝ) ^ (7 * t_e) * (((8 * t_e).choose t_e : ℕ) : ℝ)) := by ring
    _ ≤ ((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) ^ t_e * 1 := hmul
    _ = ((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) ^ t_e := mul_one _

private lemma wordDist_prob_match_fixed_lag_le {L t_e : ℕ} (hL : 8 * t_e ≤ L)
    (ℓ : Fin (7 * t_e) → ℕ) (hℓ1 : ∀ i, 1 ≤ ℓ i) (hℓ2 : ∀ i, ℓ i ≤ t_e - 1) :
    ∀ k : ℕ, (hk : k ≤ 7 * t_e) →
      (FinProb.wordDist alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt]) L).prob
        (fun w => ∀ i : Fin k,
          w ⟨t_e + i.1, by omega⟩ = w ⟨t_e + i.1 - ℓ ⟨i.1, by omega⟩, by omega⟩) ≤
        (1 - alphaTilt) ^ k := by
  classical
  let P := FinProb.wordDist alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt]) L
  intro k hk
  induction k with
  | zero =>
    rw [pow_zero]
    exact FinProb.prob_le_one P _
  | succ m ih =>
    have hm : m ≤ 7 * t_e := by omega
    have ih' := ih hm
    let idx : Fin L := ⟨t_e + m, by omega⟩
    let prev : Fin L := ⟨t_e + m - ℓ ⟨m, by omega⟩, by omega⟩
    have hprev_lt : prev < idx := by
      change t_e + m - ℓ ⟨m, by omega⟩ < t_e + m
      have h1 := hℓ1 ⟨m, by omega⟩
      have h2 := hℓ2 ⟨m, by omega⟩
      omega
    let E_m : (Fin L → Bool) → Prop := fun w =>
      ∀ i : Fin m, w ⟨t_e + i.1, by omega⟩ = w ⟨t_e + i.1 - ℓ ⟨i.1, by omega⟩, by omega⟩
    let E_s : (Fin L → Bool) → Prop := fun w =>
      ∀ i : Fin (m + 1), w ⟨t_e + i.1, by omega⟩ = w ⟨t_e + i.1 - ℓ ⟨i.1, by omega⟩, by omega⟩
    let flip : (Fin L → Bool) → (Fin L → Bool) := fun w => Function.update w idx (!w idx)
    have hflip_invol : ∀ w, flip (flip w) = w := by
      intro w; funext j
      by_cases hj : j = idx
      · subst hj; simp [flip]
      · simp [flip, hj]
    have hflip_inj : Function.Injective flip := Function.LeftInverse.injective hflip_invol
    have hE_s_iff : ∀ w, E_s w ↔ E_m w ∧ w idx = w prev := by
      intro w; constructor
      · intro h
        refine ⟨fun i => h ⟨i.1, by omega⟩, h ⟨m, by omega⟩⟩
      · rintro ⟨hmw, hlast⟩ ⟨j, hj⟩
        by_cases hjm : j < m
        · exact hmw ⟨j, hjm⟩
        · have hj_eq : j = m := by omega
          subst hj_eq; exact hlast
    have hflip_E_m : ∀ w, E_m (flip w) ↔ E_m w := by
      intro w
      have hne1 : ∀ i : Fin m, (⟨t_e + i.1, by omega⟩ : Fin L) ≠ idx := by
        intro i h; have := congrArg Fin.val h; dsimp [idx] at this; omega
      have hne2 : ∀ i : Fin m, (⟨t_e + i.1 - ℓ ⟨i.1, by omega⟩, by omega⟩ : Fin L) ≠ idx := by
        intro i h; have := congrArg Fin.val h; dsimp [idx] at this; omega
      constructor <;> intro h i
      · have hi := h i; simpa [flip, hne1 i, hne2 i] using hi
      · simp [flip, hne1 i, hne2 i, h i]
    have hflip_prev : ∀ w, flip w prev = w prev := fun w => by
      simp [flip, ne_of_lt hprev_lt]
    have hweight_le : ∀ w, P.weight w ≤ (1 - alphaTilt) * (P.weight w + P.weight (flip w)) := by
      intro w
      let rest : ℝ := ∏ j ∈ Finset.univ.erase idx,
        (FinProb.bernoulli alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt])).weight (w j)
      have hrest_nn : 0 ≤ rest := Finset.prod_nonneg (fun j _ => FinProb.nonneg _ _)
      have hw1 : P.weight w =
          (FinProb.bernoulli alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt])).weight (w idx) *
          rest := by
        unfold P FinProb.wordDist FinProb.pi; dsimp only
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
      have hw2 : P.weight (flip w) =
          (FinProb.bernoulli alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt])).weight (!w idx) *
          rest := by
        unfold P FinProb.wordDist FinProb.pi; dsimp only
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
        simp only [flip, Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hw1, hw2, ← add_mul]
      cases hwi : w idx
      · simp [FinProb.bernoulli]
      · simp [FinProb.bernoulli]
        have hα : alphaTilt ≤ 1 - alphaTilt := by norm_num [alphaTilt]
        nlinarith
    let S_s := Finset.univ.filter E_s
    let S_m := Finset.univ.filter E_m
    have hdisj : Disjoint S_s (S_s.image flip) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw2 with ⟨w', hw', rfl⟩
      have h1 := (hE_s_iff (flip w')).mp (Finset.mem_filter.mp hw1).2
      have h2 := (hE_s_iff w').mp (Finset.mem_filter.mp hw').2
      rw [hflip_prev] at h1
      have hcontr : (!w' idx) = w' idx := by
        have : flip w' idx = !w' idx := by simp [flip]
        rw [← this, h1.2, h2.2]
      cases h : w' idx <;> simp [h] at hcontr
    have hsub : S_s ∪ S_s.image flip ⊆ S_m := by
      intro w hw
      rw [Finset.mem_union] at hw
      simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with hw1 | hw2
      · exact ((hE_s_iff w).mp (Finset.mem_filter.mp hw1).2).1
      · rcases Finset.mem_image.mp hw2 with ⟨w', hw', rfl⟩
        exact (hflip_E_m w').mpr ((hE_s_iff w').mp (Finset.mem_filter.mp hw').2).1
    have hstep : P.prob E_s ≤ (1 - alphaTilt) * P.prob E_m := by
      have hprob_s : P.prob E_s = ∑ w ∈ S_s, P.weight w := by
        unfold FinProb.prob; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext w; simp [S_s]
      have hprob_m : P.prob E_m = ∑ w ∈ S_m, P.weight w := by
        unfold FinProb.prob; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext w; simp [S_m]
      rw [hprob_s, hprob_m]
      calc ∑ w ∈ S_s, P.weight w
          ≤ ∑ w ∈ S_s, (1 - alphaTilt) * (P.weight w + P.weight (flip w)) :=
            Finset.sum_le_sum (fun w _ => hweight_le w)
        _ = (1 - alphaTilt) * (∑ w ∈ S_s, P.weight w + ∑ w ∈ S_s.image flip, P.weight w) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_image (fun _ _ _ _ h => hflip_inj h)]
        _ = (1 - alphaTilt) * ∑ w ∈ S_s ∪ S_s.image flip, P.weight w := by
            rw [Finset.sum_union hdisj]
        _ ≤ (1 - alphaTilt) * ∑ w ∈ S_m, P.weight w := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num [alphaTilt])
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => P.nonneg w)
    calc P.prob E_s ≤ (1 - alphaTilt) * P.prob E_m := hstep
      _ ≤ (1 - alphaTilt) * (1 - alphaTilt) ^ m :=
          mul_le_mul_of_nonneg_left ih' (by norm_num [alphaTilt])
      _ = (1 - alphaTilt) ^ (m + 1) := by rw [pow_succ']

/-- Lemma 6.3(1): Under `ℙ_α^{⊗ L}` (`L ≥ 8 t_early`, `n ≥ N₀`), `W_mon` fails with
probability `≤ n^{-12}`. -/
theorem lemma6_3_monotone_lag (n L : ℕ) (hn : N0 ≤ n) (hL : 8 * tEarly n ≤ L) :
    (FinProb.wordDist alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt]) L).prob
      (fun w => ¬ monotoneLagFree (tEarly n) (List.ofFn w)) ≤
      (n : ℝ) ^ (-(12 : ℤ)) := by
  classical
  let t_e := tEarly n
  have hlog2 : 500 ≤ log2Real n := log2Real_ge_500 hn
  have hlog2_pos : 0 < log2Real n := by linarith only [hlog2]
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < N0 := by unfold N0; positivity
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this hn)
  have hte_ge : 79 * log2Real n ≤ (t_e : ℝ) := by
    have hh2 : (113 / 100 : ℝ) * log2Real n ≤ (h2Param n : ℝ) := by
      unfold h2Param; push_cast
      have := Nat.le_ceil ((113 / 100 : ℝ) * log2Real n)
      linarith only [this]
    have htstar : (h2Param n : ℝ) ≤ (tStar n : ℝ) := by
      unfold tStar; push_cast; linarith only []
    change 79 * log2Real n ≤ (tEarly n : ℝ)
    unfold tEarly; push_cast
    linarith only [hh2, htstar, hlog2_pos]
  have hte_ge2 : 2 ≤ t_e := by
    have : (2 : ℝ) ≤ (t_e : ℝ) := by linarith only [hte_ge, hlog2]
    exact_mod_cast this
  let P := FinProb.wordDist alphaTilt (by norm_num [alphaTilt]) (by norm_num [alphaTilt]) L
  let S := Finset.univ.filter (fun f : Fin (7 * t_e) → Fin (t_e - 1) =>
    ∀ i j : Fin (7 * t_e), i ≤ j → f j ≤ f i)
  have hmono : P.prob (fun w => ¬ monotoneLagFree t_e (List.ofFn w)) ≤
      P.prob (fun w => ∃ f ∈ S, ∀ i : Fin (7 * t_e),
        w ⟨t_e + i.1, by omega⟩ = w ⟨t_e + i.1 - ((f i).1 + 1), by omega⟩) := by
    apply FinProb.prob_mono
    intro w hw
    unfold monotoneLagFree at hw
    push Not at hw
    rcases hw with ⟨ℓ, hℓb, hℓm, hℓeq⟩
    refine ⟨fun i => ⟨ℓ i - 1, by have := (hℓb i).1; have := (hℓb i).2; omega⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      change ℓ j - 1 ≤ ℓ i - 1
      have := hℓm i j hij
      omega
    · intro i
      have h1 := (hℓb i).1
      have hsub_eq : ℓ i - 1 + 1 = ℓ i := by omega
      have heqi := hℓeq i
      simp only [List.getElem?_ofFn, show t_e + i.1 < L by omega,
        show t_e + i.1 - ℓ i < L by omega, ↓reduceDIte, Option.some.injEq] at heqi
      convert heqi using 2
      ext; dsimp only; omega
  have hunion : P.prob (fun w => ∃ f ∈ S, ∀ i : Fin (7 * t_e),
      w ⟨t_e + i.1, by omega⟩ = w ⟨t_e + i.1 - ((f i).1 + 1), by omega⟩) ≤
      ∑ f ∈ S, P.prob (fun w => ∀ i : Fin (7 * t_e),
        w ⟨t_e + i.1, by omega⟩ = w ⟨t_e + i.1 - ((f i).1 + 1), by omega⟩) :=
    FinProb.prob_exists_finset_le P S _
  have hterm : ∀ f ∈ S, P.prob (fun w => ∀ i : Fin (7 * t_e),
      w ⟨t_e + i.1, by omega⟩ = w ⟨t_e + i.1 - ((f i).1 + 1), by omega⟩) ≤
      (1 - alphaTilt) ^ (7 * t_e) := by
    intro f _
    exact wordDist_prob_match_fixed_lag_le hL (fun i => (f i).1 + 1)
      (fun i => by omega) (fun i => by have := (f i).2; omega) (7 * t_e) le_rfl
  have hbound : P.prob (fun w => ¬ monotoneLagFree t_e (List.ofFn w)) ≤
      (9 / 10 : ℝ) ^ t_e := by
    calc P.prob (fun w => ¬ monotoneLagFree t_e (List.ofFn w))
        ≤ ∑ f ∈ S, P.prob (fun w => ∀ i : Fin (7 * t_e),
            w ⟨t_e + i.1, by omega⟩ = w ⟨t_e + i.1 - ((f i).1 + 1), by omega⟩) :=
          le_trans hmono hunion
      _ ≤ ∑ _ ∈ S, (1 - alphaTilt) ^ (7 * t_e) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (1 - alphaTilt) ^ (7 * t_e) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((8 * t_e).choose t_e : ℕ) : ℝ) * (1 - alphaTilt) ^ (7 * t_e) := by
          have hcard : (S.card : ℝ) ≤ (((8 * t_e).choose t_e : ℕ) : ℝ) := by
            exact_mod_cast card_antitone_lags_le t_e hte_ge2
          have hnn : 0 ≤ (1 - alphaTilt) ^ (7 * t_e) := by unfold alphaTilt; positivity
          gcongr
      _ ≤ ((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) ^ t_e * ((1 - alphaTilt) ^ (7 : ℕ)) ^ t_e := by
          rw [← pow_mul]
          have hch := choose_eight_le_pow t_e
          have hnn : 0 ≤ (1 - alphaTilt) ^ (7 * t_e) := by unfold alphaTilt; positivity
          exact mul_le_mul_of_nonneg_right hch hnn
      _ = (((8 : ℝ) ^ 8 / (7 : ℝ) ^ 7) * (1 - alphaTilt) ^ (7 : ℕ)) ^ t_e := by rw [← mul_pow]
      _ ≤ (9 / 10 : ℝ) ^ t_e := by
          apply pow_le_pow_left₀ (by norm_num [alphaTilt])
          norm_num [alphaTilt]
  -- Final step: `(9/10)^t_e ≤ n^(-12)`
  have hfinal : (9 / 10 : ℝ) ^ t_e ≤ (n : ℝ) ^ (-(12 : ℤ)) := by
    have hlog910_neg : Real.log (9 / 10 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have hlog_ineq : (79 : ℝ) * Real.log (9 / 10 : ℝ) ≤ -(12 : ℝ) * Real.log 2 := by
      have hrat : (9 / 10 : ℝ) ^ (79 : ℕ) * (2 : ℝ) ^ (12 : ℕ) ≤ 1 := by norm_num
      have hlog := Real.log_le_log (by positivity) hrat
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Real.log_one] at hlog
      push_cast at hlog
      linarith only [hlog]
    have hexp_le : (t_e : ℝ) * Real.log (9 / 10 : ℝ) ≤ -(12 : ℝ) * Real.log (n : ℝ) := by
      have h1 : (t_e : ℝ) * Real.log (9 / 10 : ℝ) ≤ (79 * log2Real n) * Real.log (9 / 10 : ℝ) :=
        mul_le_mul_of_nonpos_right hte_ge hlog910_neg
      have h2 : (79 * log2Real n) * Real.log (9 / 10 : ℝ) =
          log2Real n * ((79 : ℝ) * Real.log (9 / 10 : ℝ)) := by ring
      have h3 : log2Real n * ((79 : ℝ) * Real.log (9 / 10 : ℝ)) ≤
          log2Real n * (-(12 : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_ineq (le_of_lt hlog2_pos)
      have h4 : log2Real n * (-(12 : ℝ) * Real.log 2) = -(12 : ℝ) * Real.log (n : ℝ) := by
        unfold log2Real
        field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      linarith only [h1, h2, h3, h4]
    have hlhs : (9 / 10 : ℝ) ^ t_e = Real.exp ((t_e : ℝ) * Real.log (9 / 10 : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 10), mul_comm]
    have hrhs : (n : ℝ) ^ (-(12 : ℤ)) = Real.exp (-(12 : ℝ) * Real.log (n : ℝ)) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn_pos]
      push_cast; ring_nf
    rw [hlhs, hrhs]
    exact Real.exp_le_exp.mpr hexp_le
  exact le_trans hbound hfinal

/-- Set `D(w)` of `w`-blue-safe starting vertices. -/
noncomputable def blueSafeStarts {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (w : List Bool) :
    Finset (Fin n) :=
  open Classical in Finset.univ.filter (fun y => isBlueSafe A χ w y)

/-- Set `D_R(w)` of `w`-blue-safe starting vertices landing in Red (`χ(δ_w(y)) = false`). -/
noncomputable def blueSafeRedEnds {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool) (w : List Bool) :
    Finset (Fin n) :=
  open Classical in
  (blueSafeStarts A χ w).filter (fun y => χ (applyWord A w y) = false)

/-- Two-sided blue-safe red-endpoint density event `E_{D_R}` (Lemma 6.3(2)). -/
def eventEDR (n : ℕ) (A : BinaryDFA n) (χ : Fin n → Bool) : Prop :=
  ∀ w : List Bool, w.length ≤ L_max n → w.count true < J0Param n →
    let base := (n : ℝ) * (thetaBlue ^ (w.count true))
    (96 / 100 : ℝ) * base ≤ ((blueSafeStarts A χ w).card : ℝ) ∧
    ((blueSafeStarts A χ w).card : ℝ) ≤ (104 / 100 : ℝ) * base ∧
    (90 / 100 : ℝ) * pRed * ((blueSafeStarts A χ w).card : ℝ) ≤ ((blueSafeRedEnds A χ w).card : ℝ) ∧
    ((blueSafeRedEnds A χ w).card : ℝ) ≤ (105 / 100 : ℝ) * pRed * ((blueSafeStarts A χ w).card : ℝ)

private lemma prod_prob_le_of_fiber {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P : FinProb Ω₁) (Q : FinProb Ω₂) (E₁ : Ω₁ → Prop) (E₂ : Ω₁ → Ω₂ → Prop)
    {bound : ℝ} (hb : 0 ≤ bound) (h : ∀ ω₁, E₁ ω₁ → Q.prob (E₂ ω₁) ≤ bound) :
    (P.prod Q).prob (fun p => E₁ p.1 ∧ E₂ p.1 p.2) ≤ bound := by
  classical
  rw [FinProb.prob_eq_expect_indicator]
  unfold FinProb.expect FinProb.prod
  dsimp only
  rw [Fintype.sum_prod_type]
  calc _ = ∑ ω₁ : Ω₁, P.weight ω₁ *
          (if E₁ ω₁ then Q.prob (E₂ ω₁) else 0) := by
        apply Finset.sum_congr rfl; intro ω₁ _
        by_cases h1 : E₁ ω₁
        · simp only [h1, true_and, ↓reduceIte, FinProb.prob_eq_expect_indicator, FinProb.expect]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω₂ _
          split_ifs <;> ring
        · simp [h1]
    _ ≤ ∑ ω₁ : Ω₁, P.weight ω₁ * bound := by
        apply Finset.sum_le_sum; intro ω₁ _
        apply mul_le_mul_of_nonneg_left _ (P.nonneg ω₁)
        by_cases h1 : E₁ ω₁
        · simp only [h1, ↓reduceIte]; exact h ω₁ h1
        · simp only [h1, ↓reduceIte]; exact hb
    _ = bound := by rw [← Finset.sum_mul, P.sum_one, one_mul]

private lemma isBlueSafe_iff_forall_take {n : ℕ} (A : BinaryDFA n) (χ : Fin n → Bool)
    (w : List Bool) (y : Fin n) :
    isBlueSafe A χ w y ↔
      ∀ i : Fin w.length, w[i] = true → χ (applyWord A (w.take i.1) y) = true := by
  induction w generalizing y with
  | nil =>
    simp [isBlueSafe]
  | cons c ws ih =>
    simp only [isBlueSafe, ih]
    constructor
    · rintro ⟨hc, hws⟩ i hi
      cases i using Fin.cases with
      | zero => simpa using hc hi
      | succ j =>
        simpa [applyWord_cons] using hws j hi
    · intro h
      refine ⟨fun hc => by simpa using h 0 hc, fun j hj => ?_⟩
      simpa [applyWord_cons] using h j.succ hj

private lemma pi_bernoulli_prob_subset_eq {n : ℕ} (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (S_true S_false : Finset (Fin n)) (hdisj : Disjoint S_true S_false) :
    (FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1)).prob
      (fun χ => (∀ v ∈ S_true, χ v = true) ∧ (∀ v ∈ S_false, χ v = false)) =
      θ ^ S_true.card * (1 - θ) ^ S_false.card := by
  classical
  let Pχ := FinProb.pi (fun _ : Fin n => FinProb.bernoulli θ h0 h1)
  let f : Fin n → Bool → ℝ := fun v b =>
    if v ∈ S_true then (if b = true then 1 else 0)
    else if v ∈ S_false then (if b = false then 1 else 0)
    else 1
  have hprod : ∀ χ : Fin n → Bool,
      ∏ v : Fin n, f v (χ v) =
        if (∀ v ∈ S_true, χ v = true) ∧ (∀ v ∈ S_false, χ v = false) then 1 else 0 := by
    intro χ
    by_cases h : (∀ v ∈ S_true, χ v = true) ∧ (∀ v ∈ S_false, χ v = false)
    · rw [ite_eq_left_iff.mpr (fun h' => absurd h h')]
      apply Finset.prod_eq_one; intro v _
      dsimp only [f]
      by_cases ht : v ∈ S_true
      · simp [ht, h.1 v ht]
      · by_cases hf : v ∈ S_false
        · simp [ht, hf, h.2 v hf]
        · simp only [ht, hf, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      push Not at h
      by_cases h1' : ∀ v ∈ S_true, χ v = true
      · rcases h h1' with ⟨v, hv, hne⟩
        apply Finset.prod_eq_zero (Finset.mem_univ v)
        have hnt : v ∉ S_true := Finset.disjoint_right.mp hdisj hv
        simp [f, hnt, hv, hne]
      · push Not at h1'
        rcases h1' with ⟨v, hv, hne⟩
        apply Finset.prod_eq_zero (Finset.mem_univ v)
        simp [f, hv, hne]
  have hexp_v : ∀ v : Fin n, (FinProb.bernoulli θ h0 h1).expect (f v) =
      if v ∈ S_true then θ else if v ∈ S_false then 1 - θ else 1 := by
    intro v
    dsimp only [f]
    by_cases ht : v ∈ S_true
    · simp [ht, FinProb.expect, FinProb.bernoulli]
    · by_cases hf : v ∈ S_false
      · simp [ht, hf, FinProb.expect, FinProb.bernoulli]
      · simp [ht, hf, FinProb.expect, FinProb.bernoulli]
  rw [FinProb.prob_eq_expect_indicator]
  trans (Pχ.expect (fun χ => ∏ v : Fin n, f v (χ v)))
  · congr 1; funext χ; rw [hprod χ]; split_ifs <;> tauto
  rw [FinProb.expect_pi_prod]
  simp_rw [hexp_v]
  have hpart : (Finset.univ : Finset (Fin n)) = S_true ∪ S_false ∪ (Finset.univ \ (S_true ∪ S_false)) := by
    ext v; simp
  have hdisj2 : Disjoint (S_true ∪ S_false) (Finset.univ \ (S_true ∪ S_false)) :=
    disjoint_sdiff_self_right
  rw [hpart, Finset.prod_union hdisj2, Finset.prod_union hdisj]
  have hp1 : ∏ v ∈ S_true, (if v ∈ S_true then θ else if v ∈ S_false then 1 - θ else 1) =
      θ ^ S_true.card := by
    rw [Finset.prod_congr (g := fun _ => θ) rfl (fun v hv => by simp [hv]), Finset.prod_const]
  have hp2 : ∏ v ∈ S_false, (if v ∈ S_true then θ else if v ∈ S_false then 1 - θ else 1) =
      (1 - θ) ^ S_false.card := by
    rw [Finset.prod_congr (g := fun _ => 1 - θ) rfl (fun v hv => by
      have hnt : v ∉ S_true := Finset.disjoint_right.mp hdisj hv
      simp [hnt, hv]), Finset.prod_const]
  have hp3 : ∏ v ∈ Finset.univ \ (S_true ∪ S_false),
      (if v ∈ S_true then θ else if v ∈ S_false then 1 - θ else 1) = 1 := by
    apply Finset.prod_eq_one; intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hv
    simp [hv.2.1, hv.2.2]
  rw [hp1, hp2, hp3, mul_one]

private lemma count_true_eq_card_filter (w : List Bool) :
    w.count true = (Finset.univ.filter (fun i : Fin w.length => w[i] = true)).card := by
  induction w with
  | nil => simp
  | cons c ws ih =>
    rw [List.count_cons, ih]
    have hsplit : (Finset.univ.filter (fun i : Fin (ws.length + 1) => (c :: ws)[i] = true)).card =
        (if c = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin ws.length => ws[i] = true)).card := by
      rw [Fin.univ_succ, Finset.filter_cons]
      cases c
      · have hmap : (Finset.univ.map ⟨Fin.succ, Fin.succ_injective ws.length⟩).filter
            (fun i : Fin (ws.length + 1) => (false :: ws)[i] = true) =
            (Finset.univ.filter (fun i : Fin ws.length => ws[i] = true)).map
              ⟨Fin.succ, Fin.succ_injective ws.length⟩ := by
          ext x
          cases x using Fin.cases with
          | zero => simp
          | succ j => simp
        simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Bool.false_eq_true,
          ↓reduceIte, zero_add]
        rw [show (Finset.univ.map ⟨Fin.succ, Fin.succ_injective ws.length⟩).filter
            (fun i : Fin (ws.length + 1) => (false :: ws)[i.1] = true) =
            (Finset.univ.filter (fun i : Fin ws.length => ws[i] = true)).map
              ⟨Fin.succ, Fin.succ_injective ws.length⟩ from hmap, Finset.card_map]
        rfl
      · have hmap : (Finset.univ.map ⟨Fin.succ, Fin.succ_injective ws.length⟩).filter
            (fun i : Fin (ws.length + 1) => (true :: ws)[i] = true) =
            (Finset.univ.filter (fun i : Fin ws.length => ws[i] = true)).map
              ⟨Fin.succ, Fin.succ_injective ws.length⟩ := by
          ext x
          cases x using Fin.cases with
          | zero => simp
          | succ j => simp
        simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, ↓reduceIte,
          Finset.card_cons]
        rw [show (Finset.univ.map ⟨Fin.succ, Fin.succ_injective ws.length⟩).filter
            (fun i : Fin (ws.length + 1) => (true :: ws)[i.1] = true) =
            (Finset.univ.filter (fun i : Fin ws.length => ws[i] = true)).map
              ⟨Fin.succ, Fin.succ_injective ws.length⟩ from hmap, Finset.card_map]
        simp only [Fin.getElem_fin]
        omega
    change _ = (Finset.univ.filter (fun i : Fin (ws.length + 1) => (c :: ws)[i] = true)).card
    rw [hsplit]
    cases c <;> simp
    omega

private lemma edr_nonrep_prob {n : ℕ} (A : BinaryDFA n) (w : List Bool) (y : Fin n)
    (hnonrep : ¬ repeatsAlongWord A w y) :
    let Pχ := FinProb.pi (fun _ : Fin n =>
      FinProb.bernoulli thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue]))
    Pχ.prob (fun χ => isBlueSafe A χ w y) = thetaBlue ^ (w.count true) ∧
    Pχ.prob (fun χ => isBlueSafe A χ w y ∧ χ (applyWord A w y) = false) =
      pRed * thetaBlue ^ (w.count true) := by
  classical
  intro Pχ
  let idxTrue := Finset.univ.filter (fun i : Fin w.length => w[i] = true)
  let S_true : Finset (Fin n) := idxTrue.image (fun i => applyWord A (w.take i.1) y)
  have hinj : Function.Injective (fun i : Fin w.length => applyWord A (w.take i.1) y) := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnonrep ⟨i.1, j.1, hlt, le_of_lt j.2, heq⟩
    · exact hnonrep ⟨j.1, i.1, hgt, le_of_lt i.2, heq.symm⟩
  have hScard : S_true.card = w.count true := by
    rw [Finset.card_image_of_injective _ hinj, count_true_eq_card_filter]
  have hend_notMem : applyWord A w y ∉ S_true := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have htake : w.take w.length = w := List.take_length
    exact hnonrep ⟨i.1, w.length, i.2, le_rfl, by rw [htake]; exact hi⟩
  have hiff1 : ∀ χ : Fin n → Bool,
      isBlueSafe A χ w y ↔ (∀ v ∈ S_true, χ v = true) ∧ (∀ v ∈ (∅ : Finset (Fin n)), χ v = false) := by
    intro χ
    rw [isBlueSafe_iff_forall_take]
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, S_true,
      Finset.mem_image, idxTrue, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro h v ⟨i, hi, rfl⟩; exact h i hi
    · intro h i hi; exact h _ ⟨i, hi, rfl⟩
  have hiff2 : ∀ χ : Fin n → Bool,
      (isBlueSafe A χ w y ∧ χ (applyWord A w y) = false) ↔
      (∀ v ∈ S_true, χ v = true) ∧ (∀ v ∈ ({applyWord A w y} : Finset (Fin n)), χ v = false) := by
    intro χ
    rw [hiff1 χ]
    simp
  constructor
  · have heq : Pχ.prob (fun χ => isBlueSafe A χ w y) =
        Pχ.prob (fun χ => (∀ v ∈ S_true, χ v = true) ∧
          (∀ v ∈ (∅ : Finset (Fin n)), χ v = false)) := by
      unfold FinProb.prob; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext χ; simp [hiff1 χ]
    rw [heq, pi_bernoulli_prob_subset_eq _ _ _ S_true ∅ (Finset.disjoint_empty_right _),
        hScard, Finset.card_empty, pow_zero, mul_one]
  · have heq : Pχ.prob (fun χ => isBlueSafe A χ w y ∧ χ (applyWord A w y) = false) =
        Pχ.prob (fun χ => (∀ v ∈ S_true, χ v = true) ∧
          (∀ v ∈ ({applyWord A w y} : Finset (Fin n)), χ v = false)) := by
      unfold FinProb.prob; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext χ; simp [hiff2 χ]
    have hdisj : Disjoint S_true {applyWord A w y} :=
      Finset.disjoint_singleton_right.mpr hend_notMem
    rw [heq, pi_bernoulli_prob_subset_eq _ _ _ S_true {applyWord A w y} hdisj,
        hScard, Finset.card_singleton, pow_one]
    have hp : 1 - thetaBlue = pRed := by norm_num [thetaBlue, pRed]
    rw [hp, mul_comm]

private lemma card_repeatsAlongWord_le {n : ℕ} {A : BinaryDFA n}
    (hcyc : goodCycleEvent n (L_max n) A) (hpre : goodPreimageEvent n (L_max n) (K_pre n) A)
    {w : List Bool} (hw : w.length ≤ L_max n) :
    open Classical in
    (Finset.univ.filter (repeatsAlongWord A w)).card ≤ (L_max n) ^ 3 * c_cyc n * K_pre n := by
  classical
  by_cases hw0 : w.length = 0
  · have hempty : Finset.univ.filter (repeatsAlongWord A w) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨i, j, hij, hj, _⟩; omega
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · have hw1 : 1 ≤ w.length := by omega
    have hsub : Finset.univ.filter (repeatsAlongWord A w) ⊆
        (cyclicEndSet A w).biUnion (fun z => preimageSet A w z) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Finset.mem_biUnion]
      refine ⟨applyWord A w y, ?_, ?_⟩
      · unfold cyclicEndSet
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
      · simp [preimageSet]
    calc (Finset.univ.filter (repeatsAlongWord A w)).card
        ≤ ((cyclicEndSet A w).biUnion (fun z => preimageSet A w z)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ z ∈ cyclicEndSet A w, (preimageSet A w z).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ cyclicEndSet A w, K_pre n :=
          Finset.sum_le_sum (fun z _ => hpre z w hw1 hw)
      _ = (cyclicEndSet A w).card * K_pre n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((L_max n) ^ 3 * c_cyc n) * K_pre n :=
          Nat.mul_le_mul_right _ (card_cyclicEndSet_le_of_goodCycleEvent hcyc hw)

private lemma edr_expect_bounds {n : ℕ} {A : BinaryDFA n}
    (hcyc : goodCycleEvent n (L_max n) A) (hpre : goodPreimageEvent n (L_max n) (K_pre n) A)
    {w : List Bool} (hw : w.length ≤ L_max n) :
    let Pχ := FinProb.pi (fun _ : Fin n =>
      FinProb.bernoulli thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue]))
    let base : ℝ := (n : ℝ) * thetaBlue ^ (w.count true)
    let err : ℝ := ((L_max n : ℝ) ^ 3) * (c_cyc n : ℝ) * (K_pre n : ℝ)
    |Pχ.expect (fun χ => ((blueSafeStarts A χ w).card : ℝ)) - base| ≤ err ∧
    |Pχ.expect (fun χ => ((blueSafeRedEnds A χ w).card : ℝ)) - pRed * base| ≤ err := by
  classical
  intro Pχ base err
  have hrep_card : ((Finset.univ.filter (repeatsAlongWord A w)).card : ℝ) ≤ err := by
    have h := card_repeatsAlongWord_le hcyc hpre hw
    have hc : ((Finset.univ.filter (repeatsAlongWord A w)).card : ℝ) ≤
        (((L_max n) ^ 3 * c_cyc n * K_pre n : ℕ) : ℝ) := by exact_mod_cast h
    have herr_eq : (((L_max n) ^ 3 * c_cyc n * K_pre n : ℕ) : ℝ) = err := by
      dsimp only [err]; push_cast; ring
    rw [← herr_eq]; exact hc
  have hbase_le1 : 0 ≤ thetaBlue ^ (w.count true) ∧ thetaBlue ^ (w.count true) ≤ 1 := by
    refine ⟨by unfold thetaBlue; positivity, pow_le_one₀ (by norm_num [thetaBlue]) (by norm_num [thetaBlue])⟩
  have hpRed_le1 : 0 ≤ pRed * thetaBlue ^ (w.count true) ∧ pRed * thetaBlue ^ (w.count true) ≤ 1 := by
    constructor
    · unfold pRed thetaBlue; positivity
    · have hp : pRed ≤ 1 := by norm_num [pRed]
      nlinarith [hbase_le1.1, hbase_le1.2]
  -- Generic helper: for any event `E y χ` matching `target` on non-repeating `y`
  have hgen : ∀ (E : Fin n → (Fin n → Bool) → Prop) (target : ℝ),
      (0 ≤ target ∧ target ≤ 1) →
      (∀ y, ¬ repeatsAlongWord A w y → Pχ.prob (E y) = target) →
      |Pχ.expect (fun χ => ((Finset.univ.filter (fun y => E y χ)).card : ℝ)) - (n : ℝ) * target| ≤ err := by
    intro E target ht hnonrep
    have hexp_eq : Pχ.expect (fun χ => ((Finset.univ.filter (fun y => E y χ)).card : ℝ)) =
        ∑ y : Fin n, Pχ.prob (E y) := by
      have hcard_eq : ∀ χ, ((Finset.univ.filter (fun y => E y χ)).card : ℝ) =
          ∑ y : Fin n, if E y χ then (1 : ℝ) else 0 := by
        intro χ; symm; rw [Finset.sum_boole]
      simp_rw [hcard_eq, FinProb.expect_sum]
      apply Finset.sum_congr rfl; intro y _
      rw [FinProb.prob_eq_expect_indicator]
    rw [hexp_eq]
    have hdiff : ∑ y : Fin n, Pχ.prob (E y) - (n : ℝ) * target =
        ∑ y : Fin n, (Pχ.prob (E y) - target) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdiff]
    calc |∑ y : Fin n, (Pχ.prob (E y) - target)|
        ≤ ∑ y : Fin n, |Pχ.prob (E y) - target| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y ∈ Finset.univ.filter (repeatsAlongWord A w), |Pχ.prob (E y) - target| := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (repeatsAlongWord A w)]
          have hzero : ∑ y ∈ Finset.univ.filter (fun y => ¬ repeatsAlongWord A w y),
              |Pχ.prob (E y) - target| = 0 := by
            apply Finset.sum_eq_zero; intro y hy
            rw [hnonrep y (Finset.mem_filter.mp hy).2, sub_self, abs_zero]
          rw [hzero, add_zero]
      _ ≤ ∑ _ ∈ Finset.univ.filter (repeatsAlongWord A w), (1 : ℝ) := by
          apply Finset.sum_le_sum; intro y _
          have h0 := FinProb.prob_nonneg Pχ (E y)
          have h1 := FinProb.prob_le_one Pχ (E y)
          rw [abs_le]; constructor <;> linarith
      _ = ((Finset.univ.filter (repeatsAlongWord A w)).card : ℝ) := by simp
      _ ≤ err := hrep_card
  constructor
  · have h1 := hgen (fun y χ => isBlueSafe A χ w y) (thetaBlue ^ (w.count true)) hbase_le1
      (fun y hy => (edr_nonrep_prob A w y hy).1)
    have heq : (fun χ => ((blueSafeStarts A χ w).card : ℝ)) =
        (fun χ => ((Finset.univ.filter (fun y => isBlueSafe A χ w y)).card : ℝ)) := by
      funext χ; unfold blueSafeStarts; congr 2
    rw [heq]; exact h1
  · have h2 := hgen (fun y χ => isBlueSafe A χ w y ∧ χ (applyWord A w y) = false)
      (pRed * thetaBlue ^ (w.count true)) hpRed_le1 (fun y hy => (edr_nonrep_prob A w y hy).2)
    have hmul : pRed * base = (n : ℝ) * (pRed * thetaBlue ^ (w.count true)) := by dsimp only [base]; ring
    have heq : (fun χ => ((blueSafeRedEnds A χ w).card : ℝ)) =
        (fun χ => ((Finset.univ.filter (fun y => isBlueSafe A χ w y ∧ χ (applyWord A w y) = false)).card : ℝ)) := by
      funext χ; unfold blueSafeRedEnds blueSafeStarts; congr 2; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hmul, heq]; convert h2 using 2
    congr 2; funext χ; congr 2; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma edr_bounded_diff {n : ℕ} [NeZero n] {A : BinaryDFA n}
    (hpre : goodPreimageEvent n (L_max n) (K_pre n) A) (hKpos : 1 ≤ K_pre n)
    {w : List Bool} (hw : w.length ≤ L_max n) :
    let c : Fin n → ℝ := fun v =>
      ∑ r ∈ Finset.range (w.length + 1), ((preimageSet A (w.take r) v).card : ℝ)
    (∀ v, 0 ≤ c v) ∧
    (0 < ∑ v : Fin n, c v ^ 2) ∧
    (∑ v : Fin n, c v ^ 2 ≤ ((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ)) ∧
    (∀ (χ : Fin n → Bool) (v : Fin n) (b : Bool),
      |((blueSafeStarts A χ w).card : ℝ) -
        ((blueSafeStarts A (Function.update χ v b) w).card : ℝ)| ≤ c v) ∧
    (∀ (χ : Fin n → Bool) (v : Fin n) (b : Bool),
      |((blueSafeRedEnds A χ w).card : ℝ) -
        ((blueSafeRedEnds A (Function.update χ v b) w).card : ℝ)| ≤ c v) := by
  classical
  intro c
  have hc_nn : ∀ v, 0 ≤ c v := fun v => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hc_ge1 : ∀ v : Fin n, (1 : ℝ) ≤ c v := by
    intro v
    have h0 : (1 : ℝ) ≤ ((preimageSet A (w.take 0) v).card : ℝ) := by
      have : preimageSet A (w.take 0) v = {v} := by
        rw [List.take_zero]; ext x; rw [preimageSet, Finset.mem_filter, Finset.mem_singleton]
        simp [applyWord_nil]
      rw [this, Finset.card_singleton]; norm_num
    exact le_trans h0 (Finset.single_le_sum
      (f := fun r => ((preimageSet A (w.take r) v).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  have hden_pos : 0 < ∑ v : Fin n, c v ^ 2 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Nonempty.intro ⟨0, NeZero.pos n⟩)
    rcases hne with ⟨v0, hv0⟩
    have h1 : (0 : ℝ) < c v0 ^ 2 := by have := hc_ge1 v0; nlinarith
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun v _ => sq_nonneg (c v)) hv0)
  have hc_le : ∀ v : Fin n, c v ≤ ((L_max n : ℝ) + 1) * (K_pre n : ℝ) := by
    intro v
    have hterm : ∀ r ∈ Finset.range (w.length + 1),
        ((preimageSet A (w.take r) v).card : ℝ) ≤ (K_pre n : ℝ) := by
      intro r hr
      have hr_le : r ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hr0 : r = 0
      · subst hr0
        have : preimageSet A (w.take 0) v = {v} := by
          rw [List.take_zero]; ext x; rw [preimageSet, Finset.mem_filter, Finset.mem_singleton]
          simp [applyWord_nil]
        rw [this, Finset.card_singleton]; exact_mod_cast hKpos
      · have hlen : (w.take r).length = r := List.length_take_of_le hr_le
        exact_mod_cast hpre v (w.take r) (by omega) (by omega)
    calc c v ≤ ∑ _ ∈ Finset.range (w.length + 1), (K_pre n : ℝ) := Finset.sum_le_sum hterm
      _ = ((w.length + 1 : ℕ) : ℝ) * (K_pre n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((L_max n : ℝ) + 1) * (K_pre n : ℝ) := by
          have : ((w.length + 1 : ℕ) : ℝ) ≤ (L_max n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hw
          gcongr
  have hsum_c : ∑ v : Fin n, c v ≤ ((L_max n : ℝ) + 1) * (n : ℝ) := by
    have hswap : ∑ v : Fin n, c v =
        ∑ r ∈ Finset.range (w.length + 1), ∑ v : Fin n, ((preimageSet A (w.take r) v).card : ℝ) :=
      Finset.sum_comm
    have hfiber : ∀ u : List Bool, ∑ v : Fin n, ((preimageSet A u v).card : ℝ) = (n : ℝ) := by
      intro u
      have hnat : ∑ v : Fin n, (preimageSet A u v).card = (Finset.univ : Finset (Fin n)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp [preimageSet]
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro x hx1 hx2; simp [preimageSet] at hx1 hx2
          exact hne (hx1.symm.trans hx2)
      rw [Finset.card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat
    rw [hswap]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((w.length + 1 : ℕ) : ℝ) ≤ (L_max n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hw
    gcongr
  have hsum_sq : ∑ v : Fin n, c v ^ 2 ≤ ((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ) := by
    calc ∑ v : Fin n, c v ^ 2
        = ∑ v : Fin n, c v * c v := by simp_rw [sq]
      _ ≤ ∑ v : Fin n, (((L_max n : ℝ) + 1) * (K_pre n : ℝ)) * c v :=
          Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hc_le v) (hc_nn v))
      _ = (((L_max n : ℝ) + 1) * (K_pre n : ℝ)) * ∑ v : Fin n, c v := by rw [← Finset.mul_sum]
      _ ≤ (((L_max n : ℝ) + 1) * (K_pre n : ℝ)) * (((L_max n : ℝ) + 1) * (n : ℝ)) := by gcongr
      _ = ((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ) := by ring
  -- Helper for symmetric difference cardinality bound
  have hcard_diff : ∀ (S₁ S₂ : Finset (Fin n)) (v : Fin n),
      (∀ y : Fin n, (∀ r ∈ Finset.range (w.length + 1), applyWord A (w.take r) y ≠ v) →
        (y ∈ S₁ ↔ y ∈ S₂)) →
      |(S₁.card : ℝ) - (S₂.card : ℝ)| ≤ c v := by
    intro S₁ S₂ v hagree
    let B := (Finset.range (w.length + 1)).biUnion (fun r => preimageSet A (w.take r) v)
    have hB_le : (B.card : ℝ) ≤ c v := by
      have hnat : B.card ≤ ∑ r ∈ Finset.range (w.length + 1), (preimageSet A (w.take r) v).card :=
        Finset.card_biUnion_le
      dsimp only [c]; exact_mod_cast hnat
    have hsub1 : S₁ \ S₂ ⊆ B := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      by_contra hnotB
      have hne : ∀ r ∈ Finset.range (w.length + 1), applyWord A (w.take r) y ≠ v := by
        intro r hr heq
        exact hnotB (Finset.mem_biUnion.mpr ⟨r, hr, by simp [preimageSet, heq]⟩)
      exact hy.2 ((hagree y hne).mp hy.1)
    have hsub2 : S₂ \ S₁ ⊆ B := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      by_contra hnotB
      have hne : ∀ r ∈ Finset.range (w.length + 1), applyWord A (w.take r) y ≠ v := by
        intro r hr heq
        exact hnotB (Finset.mem_biUnion.mpr ⟨r, hr, by simp [preimageSet, heq]⟩)
      exact hy.2 ((hagree y hne).mpr hy.1)
    have h1 : (S₁.card : ℝ) - (S₂.card : ℝ) ≤ (B.card : ℝ) := by
      have hle : S₁.card ≤ S₂.card + (S₁ \ S₂).card := by
        have := Finset.card_le_card (show S₁ ⊆ S₂ ∪ (S₁ \ S₂) from fun x hx => by
          by_cases h : x ∈ S₂ <;> simp [h, hx])
        exact le_trans this (Finset.card_union_le _ _)
      have hle2 : (S₁ \ S₂).card ≤ B.card := Finset.card_le_card hsub1
      have : (S₁.card : ℝ) ≤ (S₂.card : ℝ) + (B.card : ℝ) := by exact_mod_cast le_trans hle (by omega)
      linarith
    have h2 : (S₂.card : ℝ) - (S₁.card : ℝ) ≤ (B.card : ℝ) := by
      have hle : S₂.card ≤ S₁.card + (S₂ \ S₁).card := by
        have := Finset.card_le_card (show S₂ ⊆ S₁ ∪ (S₂ \ S₁) from fun x hx => by
          by_cases h : x ∈ S₁ <;> simp [h, hx])
        exact le_trans this (Finset.card_union_le _ _)
      have hle2 : (S₂ \ S₁).card ≤ B.card := Finset.card_le_card hsub2
      have : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + (B.card : ℝ) := by exact_mod_cast le_trans hle (by omega)
      linarith
    rw [abs_le]; constructor <;> linarith
  have hagree_safe : ∀ (χ : Fin n → Bool) (v : Fin n) (b : Bool) (y : Fin n),
      (∀ r ∈ Finset.range (w.length + 1), applyWord A (w.take r) y ≠ v) →
      (isBlueSafe A χ w y ↔ isBlueSafe A (Function.update χ v b) w y) := by
    intro χ v b y hne
    rw [isBlueSafe_iff_forall_take, isBlueSafe_iff_forall_take]
    constructor <;> intro h i hi
    · have hneq := hne i.1 (Finset.mem_range.mpr (by omega))
      rw [Function.update_of_ne hneq]; exact h i hi
    · have hneq := hne i.1 (Finset.mem_range.mpr (by omega))
      have hi' := h i hi; rwa [Function.update_of_ne hneq] at hi'
  refine ⟨hc_nn, hden_pos, hsum_sq, ?_, ?_⟩
  · intro χ v b
    apply hcard_diff
    intro y hne
    simp only [blueSafeStarts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hagree_safe χ v b y hne
  · intro χ v b
    apply hcard_diff
    intro y hne
    simp only [blueSafeRedEnds, blueSafeStarts, Finset.mem_filter, Finset.mem_univ, true_and]
    have hneq_end : applyWord A w y ≠ v := by
      have := hne w.length (Finset.mem_range.mpr (Nat.lt_succ_self _))
      rwa [List.take_length] at this
    rw [Function.update_of_ne hneq_end, hagree_safe χ v b y hne]

private lemma edr_numeric_bounds {n : ℕ} (hn : N0 ≤ n) :
    1 ≤ K_pre n ∧
    ((L_max n : ℝ) ^ 3 * (c_cyc n : ℝ) * (K_pre n : ℝ) ≤
      (1 / 1000 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ∧
    (4 * (2 : ℝ) ^ (L_max n + 1) *
      Real.exp (-2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
        (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))) ≤
      2 * (n : ℝ) ^ (-(10 : ℤ))) := by
  have hlog2 : 500 ≤ log2Real n := log2Real_ge_500 hn
  have hlog_ge : 346 ≤ Real.log (n : ℝ) := log_ge_346 hn
  have hlog2_pos : 0 < log2Real n := by linarith only [hlog2]
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < N0 := by unfold N0; positivity
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this hn)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
    have h1 : 2 ≤ N0 := by
      unfold N0
      have h2 : 2 ^ 1 ≤ 2 ^ 500 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h2
    exact_mod_cast le_trans h1 hn
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := log_two_gt
  have hlog2_lt : Real.log 2 < 7 / 10 := log_two_lt
  have hlog_n : Real.log (n : ℝ) = log2Real n * Real.log 2 := by
    unfold log2Real; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  -- Step 1: `log2Real n ≤ (1 / 6) * n ^ (1 / 40)`
  have hx_le : log2Real n ≤ (1 / 6 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 40) := by
    let u : ℝ := (1 / 40 : ℝ) * Real.log (n : ℝ)
    have hu_ge : (865 / 100 : ℝ) ≤ u := by dsimp only [u]; linarith only [hlog_ge]
    have hu_pos : 0 ≤ u := by linarith only [hu_ge]
    have hexp_ge := Real.sum_le_exp_of_nonneg hu_pos 11
    have hterm_ge : ∀ k ∈ Finset.Icc 6 10,
        (865 / 100 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * u ≤ u ^ k / (k.factorial : ℝ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : k = (k - 1) + 1 := by omega
      have hpow : (865 / 100 : ℝ) ^ (k - 1) * u ≤ u ^ k := by
        conv_rhs => rw [hk1, pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hu_ge _) hu_pos
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    have hsum_sub : ∑ k ∈ Finset.Icc 6 10, u ^ k / (k.factorial : ℝ) ≤
        ∑ k ∈ Finset.range 11, u ^ k / (k.factorial : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
      · intro k _ _; positivity
    have hsum_num : (6 * (40 / (69 / 100 : ℝ)) : ℝ) * u ≤
        ∑ k ∈ Finset.Icc 6 10, (865 / 100 : ℝ) ^ (k - 1) / (k.factorial : ℝ) * u := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hu_pos
      have hval : (6 * (40 / (69 / 100 : ℝ)) : ℝ) ≤
          ∑ k ∈ Finset.Icc 6 10, (865 / 100 : ℝ) ^ (k - 1) / (k.factorial : ℝ) := by
        norm_num [Finset.sum_Icc_succ_top, Nat.factorial]
      exact hval
    have h6x : 6 * log2Real n ≤ (6 * (40 / (69 / 100 : ℝ))) * u := by
      dsimp only [u]; rw [hlog_n]
      have h1 : 6 * log2Real n = (6 * (40 / (69 / 100 : ℝ))) * ((1 / 40 : ℝ) * (log2Real n * (69 / 100 : ℝ))) := by ring
      rw [h1]
      have hmul : log2Real n * (69 / 100 : ℝ) ≤ log2Real n * Real.log 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog2_gt) (le_of_lt hlog2_pos)
      linarith only [hmul]
    have hnrpow : Real.exp u = (n : ℝ) ^ ((1 : ℝ) / 40) := by
      rw [Real.rpow_def_of_pos hn_pos]; dsimp only [u]; ring_nf
    have hle_exp : 6 * log2Real n ≤ Real.exp u :=
      le_trans h6x (le_trans hsum_num (le_trans (Finset.sum_le_sum hterm_ge) (le_trans hsum_sub hexp_ge)))
    rw [hnrpow] at hle_exp
    linarith only [hle_exp]
  -- Step 2: `log₂(max 2 (log2Real n)) ≤ 3 * (log2Real n)^(1/5)`
  have hloglog : Real.log (max 2 (log2Real n)) / Real.log 2 ≤ 3 * (log2Real n) ^ ((1 : ℝ) / 5) := by
    rw [max_eq_right (by linarith only [hlog2])]
    have he_gt : (27 / 10 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith only [hsum]
    have hlog_div_e : ∀ t : ℝ, 0 < t → Real.log t ≤ t / Real.exp 1 := by
      intro t ht
      have h1 := Real.log_le_sub_one_of_pos (div_pos ht (Real.exp_pos 1))
      rw [Real.log_div (ne_of_gt ht) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h1
      linarith only [h1]
    have h5 : Real.log (log2Real n) ≤ (5 / Real.exp 1) * (log2Real n) ^ ((1 : ℝ) / 5) := by
      have h1 := hlog_div_e ((log2Real n) ^ ((1 : ℝ) / 5)) (Real.rpow_pos_of_pos hlog2_pos _)
      rw [Real.log_rpow hlog2_pos] at h1
      have h2 : 5 * ((1 / 5 : ℝ) * Real.log (log2Real n)) ≤
          5 * ((log2Real n) ^ ((1 : ℝ) / 5) / Real.exp 1) := by linarith only [h1]
      have h3 : 5 * ((log2Real n) ^ ((1 : ℝ) / 5) / Real.exp 1) =
          (5 / Real.exp 1) * (log2Real n) ^ ((1 : ℝ) / 5) := by ring
      linarith only [h2, h3]
    have hcoeff : (5 / Real.exp 1) / Real.log 2 ≤ 3 := by
      have hden_pos : 0 < Real.exp 1 * Real.log 2 := mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num))
      rw [div_div, div_le_iff₀ hden_pos]
      nlinarith only [he_gt, hlog2_gt]
    have hdiv := div_le_div_of_nonneg_right h5 (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    rw [mul_div_right_comm] at hdiv
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (le_of_lt hlog2_pos) _))
  -- Step 3: `L_max n + 1 ≤ 89 * n^(3/100)`
  have hLmax_le : (L_max n : ℝ) + 1 ≤ 89 * (n : ℝ) ^ ((3 : ℝ) / 100) := by
    have hceil_lt : (L_max n : ℝ) <
        175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) + 1 := by
      unfold L_max
      apply Nat.ceil_lt_add_one
      have h1 : 0 ≤ Real.log (max 2 (log2Real n)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (log2Real n)]))
          (le_of_lt (Real.log_pos (by norm_num)))
      positivity
    have hprod : 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) ≤
        525 * (log2Real n) ^ ((6 : ℝ) / 5) := by
      have h1 : 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) ≤
          175 * log2Real n * (3 * (log2Real n) ^ ((1 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left hloglog (by linarith only [hlog2_pos])
      have hpow : log2Real n * (log2Real n) ^ ((1 : ℝ) / 5) = (log2Real n) ^ ((6 : ℝ) / 5) := by
        calc log2Real n * (log2Real n) ^ ((1 : ℝ) / 5)
            = (log2Real n) ^ (1 : ℝ) * (log2Real n) ^ ((1 : ℝ) / 5) := by rw [Real.rpow_one]
          _ = (log2Real n) ^ ((1 : ℝ) + (1 : ℝ) / 5) := (Real.rpow_add hlog2_pos _ _).symm
          _ = (log2Real n) ^ ((6 : ℝ) / 5) := by norm_num
      linarith only [h1, hpow]
    have hx65 : (log2Real n) ^ ((6 : ℝ) / 5) ≤ (1 / 6 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 100) := by
      have h1 := Real.rpow_le_rpow (le_of_lt hlog2_pos) hx_le (by norm_num : (0 : ℝ) ≤ 6 / 5)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hn_pos) _),
          ← Real.rpow_mul (le_of_lt hn_pos)] at h1
      have h16 : (1 / 6 : ℝ) ^ ((6 : ℝ) / 5) ≤ 1 / 6 := by
        calc (1 / 6 : ℝ) ^ ((6 : ℝ) / 5) ≤ (1 / 6 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          _ = 1 / 6 := Real.rpow_one _
      have hexp : (1 / 40 : ℝ) * (6 / 5 : ℝ) = 3 / 100 := by norm_num
      rw [hexp] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg (le_of_lt hn_pos) _))
    have hn3100_ge : (2 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 100) := by
      have hN0 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (2 : ℝ) = ((2 : ℝ) ^ (500 : ℕ)) ^ ((1 : ℝ) / 500) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((2 : ℝ) ^ (500 : ℕ)) ^ ((3 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_exponent_le (by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (500 : ℕ) := one_le_pow₀ (by norm_num)
              exact this) (by norm_num)
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 100) :=
            Real.rpow_le_rpow (by positivity) hN0 (by norm_num)
    linarith only [hceil_lt, hprod, hx65, hn3100_ge]
  have hLmax_ge : (1 : ℝ) ≤ (L_max n : ℝ) := by
    unfold L_max
    have : (1 : ℝ) ≤ 175 * log2Real n * (Real.log (max 2 (log2Real n)) / Real.log 2) := by
      have h1 : (1 : ℝ) ≤ Real.log (max 2 (log2Real n)) / Real.log 2 := by
        rw [one_le_div (Real.log_pos (by norm_num))]
        exact Real.log_le_log (by norm_num) (le_max_left 2 _)
      nlinarith only [hlog2, h1]
    exact le_trans this (Nat.le_ceil _)
  -- Step 4: `1 ≤ K_pre n` and `K_pre n ≤ 2 * 10^6 * n^(9/100)`
  have hKpre_ge1 : 1 ≤ K_pre n := by
    unfold K_pre
    have hpos : (0 : ℝ) < 2 * ((L_max n : ℝ) + 1) ^ 2 *
        (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) := by
      have hln : 0 < Real.log (n : ℝ) := by linarith only [hlog_ge]
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos)
  have hKpre_le : (K_pre n : ℝ) ≤ 2000000 * (n : ℝ) ^ ((9 : ℝ) / 100) := by
    have hceil_lt : (K_pre n : ℝ) <
        2 * ((L_max n : ℝ) + 1) ^ 2 *
          (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) + 1 := by
      unfold K_pre
      apply Nat.ceil_lt_add_one
      have hln : 0 ≤ Real.log (n : ℝ) := by linarith only [hlog_ge]
      have hln2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
      positivity
    have hlogn_le : 11 * Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 100) := by
      have h1 : Real.log (n : ℝ) ≤ (7 / 60 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 40) := by
        rw [hlog_n]
        calc log2Real n * Real.log 2 ≤ log2Real n * (7 / 10) :=
              mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt) (le_of_lt hlog2_pos)
          _ ≤ ((1 / 6 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 40)) * (7 / 10) :=
              mul_le_mul_of_nonneg_right hx_le (by norm_num)
          _ = (7 / 60 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 40) := by ring
      have h2 : (n : ℝ) ^ ((1 : ℝ) / 40) ≤ (n : ℝ) ^ ((3 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) (by norm_num)
      have h3 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 100) := Real.rpow_nonneg (le_of_lt hn_pos) _
      linarith only [h1, h2, h3]
    have hinner : ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) ≤
        90 * (n : ℝ) ^ ((3 : ℝ) / 100) := by
      have h1 : ((L_max n : ℝ) + 2) * Real.log 2 ≤ ((L_max n : ℝ) + 2) * (7 / 10) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt) (by linarith only [hLmax_ge])
      have h2 : (L_max n : ℝ) + 2 ≤ 2 * ((L_max n : ℝ) + 1) := by linarith only [hLmax_ge]
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 100) :=
        Real.one_le_rpow (by linarith only [hn_ge2]) (by norm_num)
      linarith only [h1, hLmax_le, hlogn_le, h3]
    have hcub : ((n : ℝ) ^ ((3 : ℝ) / 100)) ^ 3 = (n : ℝ) ^ ((9 : ℝ) / 100) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
    have hmain : 2 * ((L_max n : ℝ) + 1) ^ 2 *
        (((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ)) ≤
        2 * (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 2 * (90 * (n : ℝ) ^ ((3 : ℝ) / 100)) := by
      have hsq : ((L_max n : ℝ) + 1) ^ 2 ≤ (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hLmax_ge]) hLmax_le 2
      have hnn : 0 ≤ ((L_max n : ℝ) + 2) * Real.log 2 + 11 * Real.log (n : ℝ) := by
        have hln : 0 ≤ Real.log (n : ℝ) := by linarith only [hlog_ge]
        have hln2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
        positivity
      nlinarith only [hsq, hinner, hnn]
    have h9 : (1 : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / 100) :=
      Real.one_le_rpow (by linarith only [hn_ge2]) (by norm_num)
    have hring : 2 * (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 2 * (90 * (n : ℝ) ^ ((3 : ℝ) / 100)) =
        1425780 * (n : ℝ) ^ ((9 : ℝ) / 100) := by
      rw [← hcub]; ring
    linarith only [hceil_lt, hmain, hring, h9]
  -- Step 5: `c_cyc n ≤ 2 * n^(1/4)`
  have hccyc_le : (c_cyc n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (c_cyc n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (le_of_lt hn_pos) _)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith only [hn_ge2]) (by norm_num)
    linarith only [h1, h2]
  -- Step 6: Prove bound (a)
  have hbound_a : (L_max n : ℝ) ^ 3 * (c_cyc n : ℝ) * (K_pre n : ℝ) ≤
      (1 / 1000 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20) := by
    have hL3 : (L_max n : ℝ) ^ 3 ≤ (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hLmax_ge]) (by linarith only [hLmax_le]) 3
    have hprod1 : (L_max n : ℝ) ^ 3 * (c_cyc n : ℝ) * (K_pre n : ℝ) ≤
        (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 3 * (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) *
          (2000000 * (n : ℝ) ^ ((9 : ℝ) / 100)) := by
      gcongr
    have hrpow_a : (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 3 * (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) *
        (2000000 * (n : ℝ) ^ ((9 : ℝ) / 100)) =
        (89 ^ 3 * 4000000 : ℝ) * (n : ℝ) ^ ((43 : ℝ) / 100) := by
      have h1 : ((n : ℝ) ^ ((3 : ℝ) / 100)) ^ 3 = (n : ℝ) ^ ((9 : ℝ) / 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
      have h2 : (n : ℝ) ^ ((9 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((9 : ℝ) / 100) =
          (n : ℝ) ^ ((43 : ℝ) / 100) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
      calc (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 3 * (2 * (n : ℝ) ^ ((1 : ℝ) / 4)) *
            (2000000 * (n : ℝ) ^ ((9 : ℝ) / 100))
          = (89 ^ 3 * 4000000 : ℝ) *
              (((n : ℝ) ^ ((3 : ℝ) / 100)) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((9 : ℝ) / 100)) := by ring
        _ = (89 ^ 3 * 4000000 : ℝ) * (n : ℝ) ^ ((43 : ℝ) / 100) := by rw [h1, h2]
    have hn22 : (1000 * 89 ^ 3 * 4000000 : ℝ) ≤ (n : ℝ) ^ ((22 : ℝ) / 100) := by
      have hN0 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2_110 : (1000 * 89 ^ 3 * 4000000 : ℝ) ≤ (2 : ℝ) ^ (110 : ℕ) := by norm_num
      have hpow : (2 : ℝ) ^ (110 : ℕ) = ((2 : ℝ) ^ (500 : ℕ)) ^ ((22 : ℝ) / 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      calc (1000 * 89 ^ 3 * 4000000 : ℝ) ≤ (2 : ℝ) ^ (110 : ℕ) := h2_110
        _ = ((2 : ℝ) ^ (500 : ℕ)) ^ ((22 : ℝ) / 100) := hpow
        _ ≤ (n : ℝ) ^ ((22 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hN0 (by norm_num)
    have hsplit : (n : ℝ) ^ ((13 : ℝ) / 20) = (n : ℝ) ^ ((22 : ℝ) / 100) * (n : ℝ) ^ ((43 : ℝ) / 100) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hsplit]
    have h43_nn : 0 ≤ (n : ℝ) ^ ((43 : ℝ) / 100) := Real.rpow_nonneg (le_of_lt hn_pos) _
    have hmul := mul_le_mul_of_nonneg_right hn22 h43_nn
    linarith only [hprod1, hrpow_a, hmul]
  -- Step 7: Prove bound (b)
  have hbound_b : 4 * (2 : ℝ) ^ (L_max n + 1) *
      Real.exp (-2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
        (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))) ≤
      2 * (n : ℝ) ^ (-(10 : ℤ)) := by
    have hden_pos : 0 < ((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ) := by
      have : (0 : ℝ) < (K_pre n : ℝ) := Nat.cast_pos.mpr hKpre_ge1
      positivity
    have hden_le : ((L_max n : ℝ) + 1) ^ 2 * (K_pre n : ℝ) ≤
        20000000000 * (n : ℝ) ^ ((15 : ℝ) / 100) := by
      have hsq : ((L_max n : ℝ) + 1) ^ 2 ≤ (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hLmax_ge]) hLmax_le 2
      have h1 : ((L_max n : ℝ) + 1) ^ 2 * (K_pre n : ℝ) ≤
          (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 2 * (2000000 * (n : ℝ) ^ ((9 : ℝ) / 100)) := by gcongr
      have h2 : (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 2 * (2000000 * (n : ℝ) ^ ((9 : ℝ) / 100)) =
          (89 ^ 2 * 2000000 : ℝ) * (n : ℝ) ^ ((15 : ℝ) / 100) := by
        have hp : ((n : ℝ) ^ ((3 : ℝ) / 100)) ^ 2 * (n : ℝ) ^ ((9 : ℝ) / 100) =
            (n : ℝ) ^ ((15 : ℝ) / 100) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_add hn_pos]; norm_num
        calc (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) ^ 2 * (2000000 * (n : ℝ) ^ ((9 : ℝ) / 100))
            = (89 ^ 2 * 2000000 : ℝ) * (((n : ℝ) ^ ((3 : ℝ) / 100)) ^ 2 * (n : ℝ) ^ ((9 : ℝ) / 100)) := by ring
          _ = (89 ^ 2 * 2000000 : ℝ) * (n : ℝ) ^ ((15 : ℝ) / 100) := by rw [hp]
      have h15_nn : 0 ≤ (n : ℝ) ^ ((15 : ℝ) / 100) := Real.rpow_nonneg (le_of_lt hn_pos) _
      linarith only [h1, h2, h15_nn]
    -- Show `log 2 + 10 * log n + (L_max n + 1) * log 2 ≤ 2 * (3/400 * n^(13/20))^2 / ((L_max+1)^2 * n * K_pre)`
    have hexp_dom : Real.log 2 + 10 * Real.log (n : ℝ) + ((L_max n + 1 : ℕ) : ℝ) * Real.log 2 ≤
        2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
          (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ)) := by
      have hlhs_le : Real.log 2 + 10 * Real.log (n : ℝ) + ((L_max n + 1 : ℕ) : ℝ) * Real.log 2 ≤
          95 * (n : ℝ) ^ ((3 : ℝ) / 100) := by
        push_cast
        have h1 : ((L_max n : ℝ) + 1) * Real.log 2 ≤ (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) * (7 / 10) := by
          have hln2_nn : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
          calc ((L_max n : ℝ) + 1) * Real.log 2
              ≤ ((L_max n : ℝ) + 1) * (7 / 10) := mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt) (by linarith only [hLmax_ge])
            _ ≤ (89 * (n : ℝ) ^ ((3 : ℝ) / 100)) * (7 / 10) := mul_le_mul_of_nonneg_right hLmax_le (by norm_num)
        have h2 : 10 * Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 100) := by
          have ha : Real.log (n : ℝ) ≤ (7 / 60 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 40) := by
            rw [hlog_n]
            calc log2Real n * Real.log 2 ≤ log2Real n * (7 / 10) :=
                  mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt) (le_of_lt hlog2_pos)
              _ ≤ ((1 / 6 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 40)) * (7 / 10) :=
                  mul_le_mul_of_nonneg_right hx_le (by norm_num)
              _ = (7 / 60 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 40) := by ring
          have hb : (n : ℝ) ^ ((1 : ℝ) / 40) ≤ (n : ℝ) ^ ((3 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hn_ge2]) (by norm_num)
          have hc : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 100) := Real.rpow_nonneg (le_of_lt hn_pos) _
          linarith only [ha, hb, hc]
        have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 100) :=
          Real.one_le_rpow (by linarith only [hn_ge2]) (by norm_num)
        linarith only [h1, h2, h3, hlog2_lt]
      have hrhs_ge : (5 / 1000000000000000 : ℝ) * (n : ℝ) ^ ((15 : ℝ) / 100) ≤
          2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
            (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ)) := by
        have hnum_eq : 2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 =
            (9 / 80000 : ℝ) * ((n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10)) := by
          have hp : ((n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 = (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := by
            calc ((n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2
                = (n : ℝ) ^ (((13 : ℝ) / 20) * (2 : ℕ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
              _ = (n : ℝ) ^ ((1 : ℝ) + (3 : ℝ) / 10) := by norm_num
              _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := Real.rpow_add hn_pos _ _
              _ = (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := by rw [Real.rpow_one]
          rw [mul_pow, hp]; ring
        rw [hnum_eq]
        have hcancel : (9 / 80000 : ℝ) * ((n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10)) /
            (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ)) =
            (9 / 80000 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) /
              (((L_max n : ℝ) + 1) ^ 2 * (K_pre n : ℝ)) := by
          field_simp [ne_of_gt hn_pos]
        rw [hcancel]
        have hden2_pos : 0 < ((L_max n : ℝ) + 1) ^ 2 * (K_pre n : ℝ) := by
          have : (0 : ℝ) < (K_pre n : ℝ) := Nat.cast_pos.mpr hKpre_ge1
          positivity
        calc (5 / 1000000000000000 : ℝ) * (n : ℝ) ^ ((15 : ℝ) / 100)
            ≤ (9 / 80000 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) /
                (20000000000 * (n : ℝ) ^ ((15 : ℝ) / 100)) := by
              rw [le_div_iff₀ (by positivity)]
              have hp : (n : ℝ) ^ ((15 : ℝ) / 100) * (n : ℝ) ^ ((15 : ℝ) / 100) =
                  (n : ℝ) ^ ((3 : ℝ) / 10) := by
                rw [← Real.rpow_add hn_pos]; norm_num
              have hnn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg (le_of_lt hn_pos) _
              calc (5 / 1000000000000000 : ℝ) * (n : ℝ) ^ ((15 : ℝ) / 100) *
                    (20000000000 * (n : ℝ) ^ ((15 : ℝ) / 100))
                  = (1 / 10000 : ℝ) * ((n : ℝ) ^ ((15 : ℝ) / 100) * (n : ℝ) ^ ((15 : ℝ) / 100)) := by ring
                _ = (1 / 10000 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := by rw [hp]
                _ ≤ (9 / 80000 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := by linarith only [hnn]
          _ ≤ (9 / 80000 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) /
                (((L_max n : ℝ) + 1) ^ 2 * (K_pre n : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hden2_pos hden_le
      have hn12 : (19000000000000000 : ℝ) ≤ (n : ℝ) ^ ((12 : ℝ) / 100) := by
        have hN0 : (2 : ℝ) ^ (500 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2_60 : (19000000000000000 : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ) := by norm_num
        have hpow : (2 : ℝ) ^ (60 : ℕ) = ((2 : ℝ) ^ (500 : ℕ)) ^ ((12 : ℝ) / 100) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        calc (19000000000000000 : ℝ) ≤ (2 : ℝ) ^ (60 : ℕ) := h2_60
          _ = ((2 : ℝ) ^ (500 : ℕ)) ^ ((12 : ℝ) / 100) := hpow
          _ ≤ (n : ℝ) ^ ((12 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hN0 (by norm_num)
      have hsplit : (n : ℝ) ^ ((15 : ℝ) / 100) = (n : ℝ) ^ ((12 : ℝ) / 100) * (n : ℝ) ^ ((3 : ℝ) / 100) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h3_nn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 100) := Real.rpow_nonneg (le_of_lt hn_pos) _
      have hmid : 95 * (n : ℝ) ^ ((3 : ℝ) / 100) ≤
          (5 / 1000000000000000 : ℝ) * (n : ℝ) ^ ((15 : ℝ) / 100) := by
        rw [hsplit]
        have hmul := mul_le_mul_of_nonneg_right hn12 h3_nn
        linarith only [hmul]
      exact le_trans hlhs_le (le_trans hmid hrhs_ge)
    -- Exponentiate `hexp_dom`
    have hexp_eq : Real.exp (Real.log 2 + 10 * Real.log (n : ℝ) + ((L_max n + 1 : ℕ) : ℝ) * Real.log 2) =
        2 * (n : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (L_max n + 1) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
          show (10 : ℝ) * Real.log (n : ℝ) = ((10 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity),
          ← Real.log_pow, Real.exp_log (by positivity)]
    have hle1 : 2 * (n : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (L_max n + 1) ≤
        Real.exp (2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
          (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))) := by
      rw [← hexp_eq]
      exact Real.exp_le_exp.mpr hexp_dom
    have hneg : Real.exp (-2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
          (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))) =
        (Real.exp (2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
          (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]
    have hinv := inv_anti₀ (by positivity) hle1
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (L_max n + 1))
    calc 4 * (2 : ℝ) ^ (L_max n + 1) *
          (Real.exp (2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
            (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))))⁻¹
        ≤ 4 * (2 : ℝ) ^ (L_max n + 1) * (2 * (n : ℝ) ^ (10 : ℕ) * (2 : ℝ) ^ (L_max n + 1))⁻¹ := hmul
      _ = 2 * (n : ℝ) ^ (-(10 : ℤ)) := by
          rw [zpow_neg]
          have h2p : (2 : ℝ) ^ (L_max n + 1) ≠ 0 := by positivity
          have hn10 : (n : ℝ) ^ (10 : ℕ) ≠ 0 := by positivity
          have h10 : (n : ℝ) ^ (10 : ℤ) = (n : ℝ) ^ (10 : ℕ) := zpow_natCast _ 10
          rw [h10]
          field_simp [h2p, hn10]
          ring
  exact ⟨hKpre_ge1, hbound_a, hbound_b⟩

private lemma base_ge_rpow_of_lt_J0 {n : ℕ} (hn : N0 ≤ n) {w : List Bool}
    (hwJ : w.count true < J0Param n) :
    (n : ℝ) ^ ((13 : ℝ) / 20) ≤ (n : ℝ) * thetaBlue ^ (w.count true) := by
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < N0 := by unfold N0; positivity
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this hn)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc_le : (w.count true : ℝ) ≤ (7 / 20 : ℝ) * log43Real n := by
    have hlt : w.count true < Nat.ceil ((7 / 20 : ℝ) * log43Real n) := hwJ
    by_contra hgt
    push Not at hgt
    have hle : Nat.ceil ((7 / 20 : ℝ) * log43Real n) ≤ w.count true :=
      Nat.ceil_le.mpr (le_of_lt hgt)
    omega
  have hpow_ge : (n : ℝ) ^ (-(7 : ℝ) / 20) ≤ thetaBlue ^ (w.count true) := by
    have hlog_eq : Real.log thetaBlue = -Real.log (4 / 3 : ℝ) := by
      have : thetaBlue = (4 / 3 : ℝ)⁻¹ := by norm_num [thetaBlue]
      rw [this, Real.log_inv]
    have h1 : -(7 / 20 : ℝ) * Real.log (n : ℝ) ≤ (w.count true : ℝ) * Real.log thetaBlue := by
      rw [hlog_eq]
      have hmul := mul_le_mul_of_nonneg_right hc_le (le_of_lt hlog43_pos)
      unfold log43Real at hmul
      rw [mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hlog43_pos)] at hmul
      linarith only [hmul]
    have hlhs : (n : ℝ) ^ (-(7 : ℝ) / 20) = Real.exp (-(7 / 20 : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; ring_nf
    have hrhs : thetaBlue ^ (w.count true) = Real.exp ((w.count true : ℝ) * Real.log thetaBlue) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num [thetaBlue]), mul_comm]
    rw [hlhs, hrhs]
    exact Real.exp_le_exp.mpr h1
  have hsplit : (n : ℝ) ^ ((13 : ℝ) / 20) = (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by
    calc (n : ℝ) ^ ((13 : ℝ) / 20)
        = (n : ℝ) ^ ((1 : ℝ) + -(7 : ℝ) / 20) := by norm_num
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := Real.rpow_add hn_pos _ _
      _ = (n : ℝ) * (n : ℝ) ^ (-(7 : ℝ) / 20) := by rw [Real.rpow_one]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hn_pos)

/-- Lemma 6.3(2): On `G_cyc(L_max) ∩ G_pre(L_max, K_pre)`, `E_{D_R}` fails with probability
`≤ 2 n^{-10}` for `n ≥ N₀`. -/
theorem lemma6_3_eventEDR (n : ℕ) [NeZero n] (hn : N0 ≤ n) :
    (dfaColorProb n thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])).prob
      (fun p =>
        goodCycleEvent n (L_max n) p.1 ∧
        goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
        ¬ eventEDR n p.1 p.2) ≤
      2 * (n : ℝ) ^ (-(10 : ℤ)) := by
  classical
  have hnum := edr_numeric_bounds hn
  have hKpos : 1 ≤ K_pre n := hnum.1
  have hbound_a := hnum.2.1
  have hbound_b := hnum.2.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let Pχ := FinProb.pi (fun _ : Fin n =>
    FinProb.bernoulli thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue]))
  unfold dfaColorProb
  have hre : (fun p : BinaryDFA n × (Fin n → Bool) =>
      goodCycleEvent n (L_max n) p.1 ∧
      goodPreimageEvent n (L_max n) (K_pre n) p.1 ∧
      ¬ eventEDR n p.1 p.2) =
      (fun p => (goodCycleEvent n (L_max n) p.1 ∧ goodPreimageEvent n (L_max n) (K_pre n) p.1) ∧
        ¬ eventEDR n p.1 p.2) := by
    funext p; exact propext and_assoc.symm
  rw [hre]
  change ((dfaProb n).prod Pχ).prob _ ≤ _
  apply prod_prob_le_of_fiber (dfaProb n) Pχ
    (fun A => goodCycleEvent n (L_max n) A ∧ goodPreimageEvent n (L_max n) (K_pre n) A)
    (fun A χ => ¬ eventEDR n A χ) (by positivity)
  intro A ⟨hcyc, hpre⟩
  -- Enumerate all words of length `≤ L_max n` as `(k : Fin (L_max n + 1), u : Fin k → Bool)`
  let W_all : Finset (Σ k : Fin (L_max n + 1), Fin k.1 → Bool) := Finset.univ
  have hW_card : (W_all.card : ℝ) ≤ (2 : ℝ) ^ (L_max n + 1) := by
    have hnat : W_all.card = ∑ k : Fin (L_max n + 1), 2 ^ k.1 := by
      simp [W_all, Fintype.card_sigma]
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k < 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hsum_eq : ∑ k : Fin (L_max n + 1), 2 ^ k.1 = ∑ k ∈ Finset.range (L_max n + 1), 2 ^ k := by
      rw [Fin.sum_univ_eq_sum_range]
    have hlt : W_all.card < 2 ^ (L_max n + 1) := by rw [hnat, hsum_eq]; exact hgeom _
    exact_mod_cast le_of_lt hlt
  let badWord : (Σ k : Fin (L_max n + 1), Fin k.1 → Bool) → (Fin n → Bool) → Prop :=
    fun s χ =>
      let w := List.ofFn s.2
      w.count true < J0Param n ∧
      let base := (n : ℝ) * thetaBlue ^ (w.count true)
      ¬ ((96 / 100 : ℝ) * base ≤ ((blueSafeStarts A χ w).card : ℝ) ∧
         ((blueSafeStarts A χ w).card : ℝ) ≤ (104 / 100 : ℝ) * base ∧
         (90 / 100 : ℝ) * pRed * ((blueSafeStarts A χ w).card : ℝ) ≤ ((blueSafeRedEnds A χ w).card : ℝ) ∧
         ((blueSafeRedEnds A χ w).card : ℝ) ≤ (105 / 100 : ℝ) * pRed * ((blueSafeStarts A χ w).card : ℝ))
  have hmono : Pχ.prob (fun χ => ¬ eventEDR n A χ) ≤
      Pχ.prob (fun χ => ∃ s ∈ W_all, badWord s χ) := by
    apply FinProb.prob_mono
    intro χ hnot
    by_contra hnone
    push Not at hnone
    apply hnot
    intro w hwlen hwJ
    let s : Σ k : Fin (L_max n + 1), Fin k.1 → Bool :=
      ⟨⟨w.length, Nat.lt_succ_of_le hwlen⟩, fun i => w.get i⟩
    have hnotbad := hnone s (Finset.mem_univ s)
    dsimp only [badWord, s] at hnotbad
    have hof : List.ofFn (fun i : Fin w.length => w.get i) = w := List.ofFn_get w
    rw [hof] at hnotbad
    by_contra hfail
    exact hnotbad ⟨hwJ, hfail⟩
  have hword_prob : ∀ s ∈ W_all,
      Pχ.prob (badWord s) ≤
        4 * Real.exp (-2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
          (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))) := by
    intro s _
    let w := List.ofFn s.2
    have hwlen : w.length ≤ L_max n := by
      have : w.length = s.1.1 := List.length_ofFn
      have := s.1.2; omega
    by_cases hwJ : w.count true < J0Param n
    · have hbase_ge := base_ge_rpow_of_lt_J0 hn hwJ
      let base : ℝ := (n : ℝ) * thetaBlue ^ (w.count true)
      let t : ℝ := (3 / 400 : ℝ) * base
      have hbase_pos : 0 < base := by dsimp only [base]; unfold thetaBlue; positivity
      have ht_nn : 0 ≤ t := by dsimp only [t]; linarith only [hbase_pos]
      have herr_le : ((L_max n : ℝ) ^ 3) * (c_cyc n : ℝ) * (K_pre n : ℝ) ≤ (1 / 1000 : ℝ) * base :=
        le_trans hbound_a (mul_le_mul_of_nonneg_left hbase_ge (by norm_num))
      have hexp := edr_expect_bounds hcyc hpre hwlen
      have hbd := edr_bounded_diff hpre hKpos hwlen
      let f₁ : (Fin n → Bool) → ℝ := fun χ => ((blueSafeStarts A χ w).card : ℝ)
      let f₂ : (Fin n → Bool) → ℝ := fun χ => ((blueSafeRedEnds A χ w).card : ℝ)
      let c : Fin n → ℝ := fun v =>
        ∑ r ∈ Finset.range (w.length + 1), ((preimageSet A (w.take r) v).card : ℝ)
      have hsub_bad : Pχ.prob (badWord s) ≤
          Pχ.prob (fun χ => t ≤ f₁ χ - Pχ.expect f₁) +
          Pχ.prob (fun χ => t ≤ Pχ.expect f₁ - f₁ χ) +
          Pχ.prob (fun χ => t ≤ f₂ χ - Pχ.expect f₂) +
          Pχ.prob (fun χ => t ≤ Pχ.expect f₂ - f₂ χ) := by
        have h1 : Pχ.prob (badWord s) ≤
            Pχ.prob (fun χ =>
              ((t ≤ f₁ χ - Pχ.expect f₁) ∨ (t ≤ Pχ.expect f₁ - f₁ χ)) ∨
              ((t ≤ f₂ χ - Pχ.expect f₂) ∨ (t ≤ Pχ.expect f₂ - f₂ χ))) := by
          apply FinProb.prob_mono
          intro χ hbad
          by_contra hall
          push Not at hall
          rcases hall with ⟨⟨h1u, h1l⟩, ⟨h2u, h2l⟩⟩
          have he1 : -(((L_max n : ℝ) ^ 3) * (c_cyc n : ℝ) * (K_pre n : ℝ)) ≤ Pχ.expect f₁ - base ∧
              Pχ.expect f₁ - base ≤ ((L_max n : ℝ) ^ 3) * (c_cyc n : ℝ) * (K_pre n : ℝ) :=
            abs_le.mp hexp.1
          have he2 : -(((L_max n : ℝ) ^ 3) * (c_cyc n : ℝ) * (K_pre n : ℝ)) ≤ Pχ.expect f₂ - pRed * base ∧
              Pχ.expect f₂ - pRed * base ≤ ((L_max n : ℝ) ^ 3) * (c_cyc n : ℝ) * (K_pre n : ℝ) :=
            abs_le.mp hexp.2
          apply hbad.2
          change (96 / 100 : ℝ) * base ≤ f₁ χ ∧ f₁ χ ≤ (104 / 100 : ℝ) * base ∧
            (90 / 100 : ℝ) * pRed * f₁ χ ≤ f₂ χ ∧ f₂ χ ≤ (105 / 100 : ℝ) * pRed * f₁ χ
          have hf1_lo : (991 / 1000 : ℝ) * base ≤ f₁ χ := by
            dsimp only [t] at h1l; linarith only [h1l, he1.1, herr_le, hbase_pos]
          have hf1_hi : f₁ χ ≤ (1009 / 1000 : ℝ) * base := by
            dsimp only [t] at h1u; linarith only [h1u, he1.2, herr_le, hbase_pos]
          have hf2_lo : (241 / 1000 : ℝ) * base ≤ f₂ χ := by
            dsimp only [t] at h2l; unfold pRed at he2; linarith only [h2l, he2.1, herr_le, hbase_pos]
          have hf2_hi : f₂ χ ≤ (259 / 1000 : ℝ) * base := by
            dsimp only [t] at h2u; unfold pRed at he2; linarith only [h2u, he2.2, herr_le, hbase_pos]
          refine ⟨by linarith only [hf1_lo, hbase_pos], by linarith only [hf1_hi, hbase_pos], ?_, ?_⟩
          · unfold pRed; linarith only [hf2_lo, hf1_hi, hbase_pos]
          · unfold pRed; linarith only [hf2_hi, hf1_lo, hbase_pos]
        have h2 := FinProb.prob_or_le Pχ
          (fun χ => (t ≤ f₁ χ - Pχ.expect f₁) ∨ (t ≤ Pχ.expect f₁ - f₁ χ))
          (fun χ => (t ≤ f₂ χ - Pχ.expect f₂) ∨ (t ≤ Pχ.expect f₂ - f₂ χ))
        have h3 := FinProb.prob_or_le Pχ (fun χ => t ≤ f₁ χ - Pχ.expect f₁) (fun χ => t ≤ Pχ.expect f₁ - f₁ χ)
        have h4 := FinProb.prob_or_le Pχ (fun χ => t ≤ f₂ χ - Pχ.expect f₂) (fun χ => t ≤ Pχ.expect f₂ - f₂ χ)
        linarith only [h1, h2, h3, h4]
      have hmc_exp : Real.exp (-2 * t ^ 2 / ∑ v : Fin n, c v ^ 2) ≤
          Real.exp (-2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
            (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hnum_le : ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 ≤ t ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          dsimp only [t]; exact mul_le_mul_of_nonneg_left hbase_ge (by norm_num)
        have hden_le : ∑ v : Fin n, c v ^ 2 ≤ ((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ) := hbd.2.2.1
        have hdiv : 2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
              (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ)) ≤
            2 * t ^ 2 / ∑ v : Fin n, c v ^ 2 := by
          calc 2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
                (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))
              ≤ 2 * t ^ 2 / (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ)) := by gcongr
            _ ≤ 2 * t ^ 2 / ∑ v : Fin n, c v ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) hbd.2.1 hden_le
        have hneg1 : -2 * t ^ 2 / ∑ v : Fin n, c v ^ 2 = -(2 * t ^ 2 / ∑ v : Fin n, c v ^ 2) := by ring
        have hneg2 : -2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
            (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ)) =
            -(2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
              (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))) := by ring
        rw [hneg1, hneg2]
        linarith only [hdiv]
      let P_bern : Fin n → FinProb Bool :=
        fun _ => FinProb.bernoulli thetaBlue (by norm_num [thetaBlue]) (by norm_num [thetaBlue])
      have hm1u := FinProb.mcdiarmid_upper P_bern f₁ c hbd.1 hbd.2.2.2.1 ht_nn hbd.2.1
      have hm1l := FinProb.mcdiarmid_lower P_bern f₁ c hbd.1 hbd.2.2.2.1 ht_nn hbd.2.1
      have hm2u := FinProb.mcdiarmid_upper P_bern f₂ c hbd.1 hbd.2.2.2.2 ht_nn hbd.2.1
      have hm2l := FinProb.mcdiarmid_lower P_bern f₂ c hbd.1 hbd.2.2.2.2 ht_nn hbd.2.1
      linarith only [hsub_bad, hm1u, hm1l, hm2u, hm2l, hmc_exp]
    · have hle0 : Pχ.prob (badWord s) ≤ 0 :=
        le_trans (FinProb.prob_mono Pχ (fun χ h => False.elim (hwJ h.1)))
          (by unfold FinProb.prob; rw [Finset.filter_false, Finset.sum_empty])
      exact le_trans hle0 (by positivity)
  calc Pχ.prob (fun χ => ¬ eventEDR n A χ)
      ≤ Pχ.prob (fun χ => ∃ s ∈ W_all, badWord s χ) := hmono
    _ ≤ ∑ s ∈ W_all, Pχ.prob (badWord s) := FinProb.prob_exists_finset_le Pχ W_all badWord
    _ ≤ ∑ _ ∈ W_all,
          4 * Real.exp (-2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
            (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))) :=
        Finset.sum_le_sum hword_prob
    _ = (W_all.card : ℝ) *
          (4 * Real.exp (-2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
            (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (L_max n + 1) *
          (4 * Real.exp (-2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
            (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ)))) := by gcongr
    _ = 4 * (2 : ℝ) ^ (L_max n + 1) *
          Real.exp (-2 * ((3 / 400 : ℝ) * (n : ℝ) ^ ((13 : ℝ) / 20)) ^ 2 /
            (((L_max n : ℝ) + 1) ^ 2 * (n : ℝ) * (K_pre n : ℝ))) := by ring
    _ ≤ 2 * (n : ℝ) ^ (-(10 : ℤ)) := hbound_b

end SzykulaAvgReset
