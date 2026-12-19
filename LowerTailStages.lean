module

public import Defs
public import FinProb
public import Parameters
public import DFABasics
public import Phase1Contraction
public import CayleyForest
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# LowerTailStages: Stage-1 Boost, Stage-2 Sine-Squared Tilt & Stage-3 Block-Forest Lower Bound

Formalizes Section 7 (Part B — Lemmas 7.3a, 7.3b Case `c = 0`, and Proposition 7.3(2)):
- **Lemma 7.3a:** Pointwise RN of `GW(1)` vs `GW(λ)`, `[2/2]`-Padé survival bound,
  Paley–Zygmund + Markov Stage-1 boost, and disjoint `k₀`-tree sum.
- **Lemma 7.3b (Case `c = 0`):** Sine-squared Stage-2 non-homogeneous Poisson tilt,
  KL divergence bound `D_KL ≤ D_KL^{base}`, variance `Var(M_T) = A`, and total-mass SD bound.
- **Proposition 7.3(2):** Exact `2π² / x²` cycle–height lower tail for `δ_a` on
  `0 < y ≤ x ≤ (ε / 200)^7`, plus the IVT root existence for `(x, y)` in Theorem C.
-/

namespace SzykulaAvgReset

open Finset BigOperators

/-! ## Cycle–Height Event `E_dec(x, y)` -/

/-- Single-letter cycle–height event `E_dec(x, y) = {|C(δ_a)| ≤ y √n ∧ Height(δ_a) ≤ ⌊x √n⌋}`. -/
noncomputable def eventEdec (n : ℕ) (x y : ℝ) (A : BinaryDFA n) : Prop :=
  ((cyclicVertices (A false)).card : ℝ) ≤ y * Real.sqrt n ∧
  hasHeightLe (A false) (Nat.floor (x * Real.sqrt n))

/-- Explicit small-`x` threshold `N_dec^{(b)}(x, y, ε) = ⌈10^{16} / (ε^{12} x⁶ y_eff²)⌉`. -/
noncomputable def N_dec_b (x y ε : ℝ) : ℕ :=
  let y_eff := min y ((125 / 1000000 : ℝ) * ε * x)
  Nat.ceil ((10 : ℝ) ^ 16 / (ε ^ 12 * x ^ 6 * y_eff ^ 2))

/-- Explicit Stage 1–3 lower-tail probability bound `P_lb^{(b)}(x, y, ε)`. -/
noncomputable def P_lb_b (x y ε : ℝ) : ℝ :=
  let y_eff := min y ((125 / 1000000 : ℝ) * ε * x)
  (y_eff / x) ^ 2 * Real.exp (-(2 * Real.pi ^ 2 + (85 / 100 : ℝ) * ε) / x ^ 2)

/-! ## Layer 1: Elementary Analytic, Padé, Stirling & Poisson Bounds -/

/-- Relative entropy kernel `φ(v) = v ln v - v + 1`. -/
noncomputable def phi (v : ℝ) : ℝ := v * Real.log v - v + 1

lemma phi_one : phi 1 = 0 := by simp [phi]

private lemma hasDerivAt_phi {v : ℝ} (hv : 0 < v) : HasDerivAt phi (Real.log v) v := by
  unfold phi
  have h1 : HasDerivAt (fun t => t * Real.log t) (1 * Real.log v + v * v⁻¹) v :=
    (hasDerivAt_id' v).mul (Real.hasDerivAt_log hv.ne')
  have h2 : HasDerivAt (fun t => t * Real.log t - t + 1) (1 * Real.log v + v * v⁻¹ - 1 + 0) v :=
    (h1.sub (hasDerivAt_id' v)).add (hasDerivAt_const v 1)
  have hval : 1 * Real.log v + v * v⁻¹ - 1 + 0 = Real.log v := by
    rw [mul_inv_cancel₀ hv.ne']; ring
  rwa [hval] at h2

lemma phi_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ phi v := by
  unfold phi
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at h
  have hmul := mul_le_mul_of_nonneg_left h hv.le
  rw [mul_sub, mul_inv_cancel₀ hv.ne', mul_one] at hmul
  linarith

private lemma hasDerivAt_sub_one_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (t - 1)) t := by
  have h := ((hasDerivAt_id' t).sub (hasDerivAt_const t 1)).pow 2
  convert h using 1; norm_num

private lemma hasDerivAt_sub_one_sq_div_two (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s - 1) ^ 2 / 2) (t - 1) t := by
  convert (hasDerivAt_sub_one_sq t).div_const 2 using 1; ring

private lemma hasDerivAt_sub_one_sq_div_two_mul {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (s - 1) ^ 2 / (2 * s)) ((1 - 1 / t ^ 2) / 2) t := by
  have hb : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    convert (hasDerivAt_id' t).const_mul 2 using 1; ring
  convert (hasDerivAt_sub_one_sq t).div hb (by positivity : 2 * t ≠ 0) using 1
  field_simp [ht.ne']; ring

private lemma hasDerivAt_one_sub_inv_sq_div_two {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (1 - 1 / s ^ 2) / 2) (1 / t ^ 3) t := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert (hasDerivAt_id' t).pow 2 using 1; norm_num
  have hinv : HasDerivAt (fun s : ℝ => 1 / s ^ 2) (-(2 * t) / (t ^ 2) ^ 2) t := by
    have := hsq.inv (by positivity : t ^ 2 ≠ 0)
    convert this using 1; ext s; simp [one_div]
  convert ((hasDerivAt_const t 1).sub hinv).div_const 2 using 1
  field_simp [ht.ne']; ring

private lemma phi_le_sq_div_two_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    phi u ≤ (u - 1) ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => (t - 1) ^ 2 / 2 - phi t
  have hg_deriv : ∀ t > 0, HasDerivAt g (t - 1 - Real.log t) t :=
    fun t ht => (hasDerivAt_sub_one_sq_div_two t).sub (hasDerivAt_phi ht)
  have hg1 : g 1 = 0 := by simp [g, phi]
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht; exact (hg_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
    · intro t ht
      exact (hg_deriv t (lt_of_lt_of_le zero_lt_one (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht)
      rw [(hg_deriv t ht0).deriv]
      linarith [Real.log_le_sub_one_of_pos ht0]
  have hge := hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hu hu
  dsimp only [g] at hge hg1
  linarith

private lemma phi_le_sq_div_two_mul_of_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    phi u ≤ (u - 1) ^ 2 / (2 * u) := by
  let g : ℝ → ℝ := fun t => (t - 1) ^ 2 / (2 * t) - phi t
  let g' : ℝ → ℝ := fun t => (1 - 1 / t ^ 2) / 2 - Real.log t
  have hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t :=
    fun t ht => (hasDerivAt_sub_one_sq_div_two_mul ht).sub (hasDerivAt_phi ht)
  have hg'_deriv : ∀ t > 0, HasDerivAt g' (1 / t ^ 3 - 1 / t) t := fun t ht =>
    (hasDerivAt_one_sub_inv_sq_div_two ht).sub (by simpa [one_div] using Real.hasDerivAt_log ht.ne')
  have hg'_nonpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g' t ≤ 0 := by
    intro t ht
    have hmono : MonotoneOn g' (Set.Ioc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      · intro s hs; exact (hg'_deriv s hs.1).continuousAt.continuousWithinAt
      · intro s hs; exact (hg'_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 < s := (interior_subset hs).1
        have hs1 : s ≤ 1 := (interior_subset hs).2
        rw [(hg'_deriv s hs0).deriv]
        have : 1 / s ^ 3 - 1 / s = (1 - s ^ 2) / s ^ 3 := by field_simp [hs0.ne']
        rw [this]
        have : 0 ≤ 1 - s ^ 2 := by nlinarith
        positivity
    have h1 : g' 1 = 0 := by simp [g']
    linarith [hmono ht ⟨zero_lt_one, le_rfl⟩ ht.2]
  have hanti : AntitoneOn g (Set.Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
    · intro s hs; exact (hg_deriv s hs.1).continuousAt.continuousWithinAt
    · intro s hs; exact (hg_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hg_deriv s hs'.1).deriv]
      exact hg'_nonpos s hs'
  have hg1 : g 1 = 0 := by simp [g, phi]
  have hge := hanti ⟨hu0, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
  dsimp only [g] at hge hg1
  linarith

private lemma phi_le_div_min {u : ℝ} (hu : 0 < u) :
    phi u ≤ (u - 1) ^ 2 / (2 * min 1 u) := by
  rcases le_total 1 u with h | h
  · rw [min_eq_left h, mul_one]; exact phi_le_sq_div_two_of_one_le h
  · rw [min_eq_right h]; exact phi_le_sq_div_two_mul_of_le_one hu h

private lemma sq_div_two_le_phi_of_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (u - 1) ^ 2 / 2 ≤ phi u := by
  let g : ℝ → ℝ := fun t => phi t - (t - 1) ^ 2 / 2
  have hg_deriv : ∀ t > 0, HasDerivAt g (Real.log t - (t - 1)) t :=
    fun t ht => (hasDerivAt_phi ht).sub (hasDerivAt_sub_one_sq_div_two t)
  have hanti : AntitoneOn g (Set.Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
    · intro s hs; exact (hg_deriv s hs.1).continuousAt.continuousWithinAt
    · intro s hs; exact (hg_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 < s := (interior_subset hs).1
      rw [(hg_deriv s hs0).deriv]
      linarith [Real.log_le_sub_one_of_pos hs0]
  have hg1 : g 1 = 0 := by simp [g, phi]
  have hge := hanti ⟨hu0, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
  dsimp only [g] at hge hg1
  linarith

private lemma sq_div_two_mul_le_phi_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    (u - 1) ^ 2 / (2 * u) ≤ phi u := by
  let g : ℝ → ℝ := fun t => phi t - (t - 1) ^ 2 / (2 * t)
  let g' : ℝ → ℝ := fun t => Real.log t - (1 - 1 / t ^ 2) / 2
  have hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t :=
    fun t ht => (hasDerivAt_phi ht).sub (hasDerivAt_sub_one_sq_div_two_mul ht)
  have hg'_deriv : ∀ t > 0, HasDerivAt g' (1 / t - 1 / t ^ 3) t := by
    intro t ht
    have hlog : HasDerivAt Real.log (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log ht.ne'
    exact hlog.sub (hasDerivAt_one_sub_inv_sq_div_two ht)
  have hg'_nonneg : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ g' t := by
    intro t ht
    have hmono : MonotoneOn g' (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · intro s hs; exact (hg'_deriv s (lt_of_lt_of_le zero_lt_one hs)).continuousAt.continuousWithinAt
      · intro s hs
        exact (hg'_deriv s (lt_of_lt_of_le zero_lt_one (interior_subset hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs1 : 1 ≤ s := interior_subset hs
        have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
        rw [(hg'_deriv s hs0).deriv]
        have : 1 / s - 1 / s ^ 3 = (s ^ 2 - 1) / s ^ 3 := by field_simp [hs0.ne']
        rw [this]
        have : 0 ≤ s ^ 2 - 1 := by nlinarith
        positivity
    have h1 : g' 1 = 0 := by simp [g']
    linarith [hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) ht ht]
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro s hs; exact (hg_deriv s (lt_of_lt_of_le zero_lt_one hs)).continuousAt.continuousWithinAt
    · intro s hs
      exact (hg_deriv s (lt_of_lt_of_le zero_lt_one (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs1 : 1 ≤ s := interior_subset hs
      rw [(hg_deriv s (lt_of_lt_of_le zero_lt_one hs1)).deriv]
      exact hg'_nonneg s hs1
  have hg1 : g 1 = 0 := by simp [g, phi]
  have hge := hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hu hu
  dsimp only [g] at hge hg1
  linarith

private lemma div_max_le_phi {u : ℝ} (hu : 0 < u) :
    (u - 1) ^ 2 / (2 * max 1 u) ≤ phi u := by
  rcases le_total 1 u with h | h
  · rw [max_eq_right h]; exact sq_div_two_mul_le_phi_of_one_le h
  · rw [max_eq_left h, mul_one]; exact sq_div_two_le_phi_of_le_one hu h

lemma phi_sq_le {u : ℝ} (hu : 0 < u) :
    phi (u ^ 2) ≤ 2 * (1 + max (u - 1) 0 / 3) * (u - 1) ^ 2 := by
  have hphi_sq_deriv : ∀ t > 0, HasDerivAt (fun s => phi (s ^ 2)) (4 * t * Real.log t) t := by
    intro t ht
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1; norm_num
    have hcomp : HasDerivAt (fun s => phi (s ^ 2)) (Real.log (t ^ 2) * (2 * t)) t :=
      HasDerivAt.comp (h₂ := phi) t (hasDerivAt_phi (pow_pos ht 2)) hsq
    convert hcomp using 1
    rw [Real.log_pow]; push_cast; ring
  have h4log_deriv : ∀ t > 0, HasDerivAt (fun s : ℝ => 4 * s * Real.log s) (4 * Real.log t + 4) t := by
    intro t ht
    have := ((hasDerivAt_id' t).const_mul 4).mul (Real.hasDerivAt_log ht.ne')
    convert this using 1; field_simp [ht.ne']
  rcases le_total u 1 with hu1 | hu1
  · rw [max_eq_right (by linarith : u - 1 ≤ 0)]
    let g : ℝ → ℝ := fun t => 2 * (t - 1) ^ 2 - phi (t ^ 2)
    let g' : ℝ → ℝ := fun t => 4 * (t - 1) - 4 * t * Real.log t
    have hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => 2 * (s - 1) ^ 2) (4 * (t - 1)) t := by
        convert (hasDerivAt_sub_one_sq t).const_mul 2 using 1; ring
      exact h1.sub (hphi_sq_deriv t ht)
    have hg'_deriv : ∀ t > 0, HasDerivAt g' (-4 * Real.log t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => 4 * (s - 1)) 4 t := by
        convert ((hasDerivAt_id' t).sub (hasDerivAt_const t 1)).const_mul 4 using 1; ring
      convert h1.sub (h4log_deriv t ht) using 1; ring
    have hg'_nonpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g' t ≤ 0 := by
      intro t ht
      have hmono : MonotoneOn g' (Set.Ioc 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
        · intro s hs; exact (hg'_deriv s hs.1).continuousAt.continuousWithinAt
        · intro s hs; exact (hg'_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          rw [(hg'_deriv s hs'.1).deriv]
          have : Real.log s ≤ 0 := Real.log_nonpos hs'.1.le hs'.2
          linarith
      have h1 : g' 1 = 0 := by simp [g']
      linarith [hmono ht ⟨zero_lt_one, le_rfl⟩ ht.2]
    have hanti : AntitoneOn g (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      · intro s hs; exact (hg_deriv s hs.1).continuousAt.continuousWithinAt
      · intro s hs; exact (hg_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt
      · intro s hs; rw [(hg_deriv s (interior_subset hs).1).deriv]; exact hg'_nonpos s (interior_subset hs)
    have hg1 : g 1 = 0 := by simp [g, phi]
    have hge := hanti ⟨hu, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
    dsimp only [g] at hge hg1
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ u - 1)]
    let g : ℝ → ℝ := fun t => 2 * (1 + (t - 1) / 3) * (t - 1) ^ 2 - phi (t ^ 2)
    let g' : ℝ → ℝ := fun t => 4 * (t - 1) + 2 * (t - 1) ^ 2 - 4 * t * Real.log t
    have hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => 2 * (1 + (s - 1) / 3) * (s - 1) ^ 2)
          (4 * (t - 1) + 2 * (t - 1) ^ 2) t := by
        have hrew : (fun s : ℝ => 2 * (1 + (s - 1) / 3) * (s - 1) ^ 2) =
            (fun s : ℝ => 2 * (s - 1) ^ 2 + (2 / 3) * (s - 1) ^ 3) := by
          ext s; ring
        rw [hrew]
        have ha : HasDerivAt (fun s : ℝ => 2 * (s - 1) ^ 2) (4 * (t - 1)) t := by
          convert (hasDerivAt_sub_one_sq t).const_mul 2 using 1; ring
        have h3 : HasDerivAt (fun s : ℝ => (s - 1) ^ 3) (3 * (t - 1) ^ 2) t := by
          convert ((hasDerivAt_id' t).sub (hasDerivAt_const t 1)).pow 3 using 1; norm_num
        have hb : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * (s - 1) ^ 3) (2 * (t - 1) ^ 2) t := by
          convert h3.const_mul (2 / 3 : ℝ) using 1; ring
        exact ha.add hb
      exact h1.sub (hphi_sq_deriv t ht)
    have hg'_deriv : ∀ t > 0, HasDerivAt g' (4 * (t - 1 - Real.log t)) t := by
      intro t ht
      have ha : HasDerivAt (fun s : ℝ => 4 * (s - 1)) 4 t := by
        convert ((hasDerivAt_id' t).sub (hasDerivAt_const t 1)).const_mul 4 using 1; ring
      have hb : HasDerivAt (fun s : ℝ => 2 * (s - 1) ^ 2) (4 * (t - 1)) t := by
        convert (hasDerivAt_sub_one_sq t).const_mul 2 using 1; ring
      convert (ha.add hb).sub (h4log_deriv t ht) using 1; ring
    have hg'_nonneg : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ g' t := by
      intro t ht
      have hmono : MonotoneOn g' (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · intro s hs; exact (hg'_deriv s (lt_of_lt_of_le zero_lt_one hs)).continuousAt.continuousWithinAt
        · intro s hs
          exact (hg'_deriv s (lt_of_lt_of_le zero_lt_one (interior_subset hs))).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one (interior_subset hs)
          rw [(hg'_deriv s hs0).deriv]
          linarith [Real.log_le_sub_one_of_pos hs0]
      have h1 : g' 1 = 0 := by simp [g']
      linarith [hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) ht ht]
    have hmono : MonotoneOn g (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · intro s hs; exact (hg_deriv s (lt_of_lt_of_le zero_lt_one hs)).continuousAt.continuousWithinAt
      · intro s hs
        exact (hg_deriv s (lt_of_lt_of_le zero_lt_one (interior_subset hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg_deriv s (lt_of_lt_of_le zero_lt_one (interior_subset hs))).deriv]
        exact hg'_nonneg s (interior_subset hs)
    have hg1 : g 1 = 0 := by simp [g, phi]
    have hge := hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hu1 hu1
    dsimp only [g] at hge hg1
    linarith

/-- `[2/2]`-Padé lower bound: `1 / u + 1 / 2 ≤ 1 / (1 - e^{-u})` for `u > 0`. -/
private lemma pade_lower {u : ℝ} (hu : 0 < u) :
    1 / u + 1 / 2 ≤ 1 / (1 - Real.exp (-u)) := by
  have h1me : 0 < 1 - Real.exp (-u) := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h1 : (1 - u / 2) ≤ (1 + u / 2) * Real.exp (-u) := by
    let h : ℝ → ℝ := fun t => (1 + t / 2) * Real.exp (-t) - (1 - t / 2)
    have hderiv : ∀ t : ℝ, HasDerivAt h ((1 - (1 + t) * Real.exp (-t)) / 2) t := by
      intro t
      have ha : HasDerivAt (fun s : ℝ => 1 + s / 2) (1 / 2) t := by
        convert (hasDerivAt_const t 1).add ((hasDerivAt_id' t).div_const 2) using 1; ring
      have hb : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        have hcomp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
          HasDerivAt.comp t (Real.hasDerivAt_exp (-t)) (hasDerivAt_id' t).neg
        convert hcomp using 1; ring
      have hc : HasDerivAt (fun s : ℝ => 1 - s / 2) (-(1 / 2)) t := by
        convert (hasDerivAt_const t 1).sub ((hasDerivAt_id' t).div_const 2) using 1; ring
      convert (ha.mul hb).sub hc using 1; ring
    have hmono : MonotoneOn h (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro s _; exact (hderiv s).continuousAt.continuousWithinAt
      · intro s _; exact (hderiv s).differentiableAt.differentiableWithinAt
      · intro s _
        rw [(hderiv s).deriv]
        have hexp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
        have hmul : (1 + s) * Real.exp (-s) ≤ Real.exp s * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        linarith
    have h0 : h 0 = 0 := by simp [h]
    have hge := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu.le hu.le
    dsimp only [h] at hge h0
    linarith
  have hrew : 1 / u + 1 / 2 = (1 + u / 2) / u := by field_simp [hu.ne']
  rw [hrew, div_le_div_iff₀ hu h1me]
  nlinarith

/-- `[2/2]`-Padé upper bound: `1 / (1 - e^{-u}) ≤ 1 / u + 1 / 2 + u / 12` for `u > 0`. -/
private lemma pade_upper {u : ℝ} (hu : 0 < u) :
    1 / (1 - Real.exp (-u)) ≤ 1 / u + 1 / 2 + u / 12 := by
  have h1me : 0 < 1 - Real.exp (-u) := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hsq_div12 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 12) (t / 6) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1; norm_num
    convert hsq.div_const 12 using 1; ring
  have hk_nonneg : 0 ≤ (1 - u / 2 + u ^ 2 / 12) * Real.exp u - (1 + u / 2 + u ^ 2 / 12) := by
    let k0 : ℝ → ℝ := fun t => (1 - t / 2 + t ^ 2 / 12) * Real.exp t - (1 + t / 2 + t ^ 2 / 12)
    let k1 : ℝ → ℝ := fun t => (1 / 2 - t / 3 + t ^ 2 / 12) * Real.exp t - (1 / 2 + t / 6)
    let k2 : ℝ → ℝ := fun t => (1 / 6 - t / 6 + t ^ 2 / 12) * Real.exp t - 1 / 6
    have hk2_deriv : ∀ t : ℝ, HasDerivAt k2 (t ^ 2 / 12 * Real.exp t) t := by
      intro t
      have ha : HasDerivAt (fun s : ℝ => 1 / 6 - s / 6 + s ^ 2 / 12) (-1 / 6 + t / 6) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 / 6 - s / 6) (-1 / 6) t := by
          convert (hasDerivAt_const t (1 / 6 : ℝ)).sub ((hasDerivAt_id' t).div_const 6) using 1; ring
        exact h1.add (hsq_div12 t)
      convert (ha.mul (Real.hasDerivAt_exp t)).sub (hasDerivAt_const t (1 / 6 : ℝ)) using 1; ring
    have hk2_nonneg : ∀ t ≥ 0, 0 ≤ k2 t := by
      intro t ht
      have hmono : MonotoneOn k2 (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro s _; exact (hk2_deriv s).continuousAt.continuousWithinAt
        · intro s _; exact (hk2_deriv s).differentiableAt.differentiableWithinAt
        · intro s _; rw [(hk2_deriv s).deriv]; positivity
      have h0 : k2 0 = 0 := by simp [k2]
      linarith [hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht]
    have hk1_deriv : ∀ t : ℝ, HasDerivAt k1 (k2 t) t := by
      intro t
      have ha : HasDerivAt (fun s : ℝ => 1 / 2 - s / 3 + s ^ 2 / 12) (-1 / 3 + t / 6) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 / 2 - s / 3) (-1 / 3) t := by
          convert (hasDerivAt_const t (1 / 2 : ℝ)).sub ((hasDerivAt_id' t).div_const 3) using 1; ring
        exact h1.add (hsq_div12 t)
      have hb : HasDerivAt (fun s : ℝ => 1 / 2 + s / 6) (1 / 6) t := by
        convert (hasDerivAt_const t (1 / 2 : ℝ)).add ((hasDerivAt_id' t).div_const 6) using 1; ring
      convert (ha.mul (Real.hasDerivAt_exp t)).sub hb using 1; dsimp only [k2]; ring
    have hk1_nonneg : ∀ t ≥ 0, 0 ≤ k1 t := by
      intro t ht
      have hmono : MonotoneOn k1 (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro s _; exact (hk1_deriv s).continuousAt.continuousWithinAt
        · intro s _; exact (hk1_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [(hk1_deriv s).deriv]; exact hk2_nonneg s (interior_subset hs)
      have h0 : k1 0 = 0 := by simp [k1]
      linarith [hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht]
    have hk0_deriv : ∀ t : ℝ, HasDerivAt k0 (k1 t) t := by
      intro t
      have ha : HasDerivAt (fun s : ℝ => 1 - s / 2 + s ^ 2 / 12) (-1 / 2 + t / 6) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s / 2) (-1 / 2) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const 2) using 1; ring
        exact h1.add (hsq_div12 t)
      have hb : HasDerivAt (fun s : ℝ => 1 + s / 2 + s ^ 2 / 12) (1 / 2 + t / 6) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + s / 2) (1 / 2) t := by
          convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).div_const 2) using 1; ring
        exact h1.add (hsq_div12 t)
      convert (ha.mul (Real.hasDerivAt_exp t)).sub hb using 1; dsimp only [k1]; ring
    have hmono : MonotoneOn k0 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro s _; exact (hk0_deriv s).continuousAt.continuousWithinAt
      · intro s _; exact (hk0_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs; rw [(hk0_deriv s).deriv]; exact hk1_nonneg s (interior_subset hs)
    have h0 : k0 0 = 0 := by simp [k0]
    exact h0 ▸ hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu.le hu.le
  have hmul := mul_nonneg hk_nonneg (Real.exp_pos (-u)).le
  have hexp : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hbound : (1 + u / 2 + u ^ 2 / 12) * Real.exp (-u) ≤ 1 - u / 2 + u ^ 2 / 12 := by
    have : ((1 - u / 2 + u ^ 2 / 12) * Real.exp u - (1 + u / 2 + u ^ 2 / 12)) * Real.exp (-u) =
        (1 - u / 2 + u ^ 2 / 12) - (1 + u / 2 + u ^ 2 / 12) * Real.exp (-u) := by
      calc ((1 - u / 2 + u ^ 2 / 12) * Real.exp u - (1 + u / 2 + u ^ 2 / 12)) * Real.exp (-u)
          = (1 - u / 2 + u ^ 2 / 12) * (Real.exp u * Real.exp (-u)) -
              (1 + u / 2 + u ^ 2 / 12) * Real.exp (-u) := by ring
        _ = (1 - u / 2 + u ^ 2 / 12) - (1 + u / 2 + u ^ 2 / 12) * Real.exp (-u) := by
            rw [hexp, mul_one]
    linarith
  have hrew : 1 / u + 1 / 2 + u / 12 = (1 + u / 2 + u ^ 2 / 12) / u := by field_simp [hu.ne']
  rw [hrew, div_le_div_iff₀ h1me hu]
  nlinarith

/-- Robbins' Stirling upper bound: `q! ≤ √(2π q) (q / e)^q exp(1 / (12 q))` for `q ≥ 1`. -/
lemma stirling_upper {q : ℕ} (hq : 1 ≤ q) :
    (q.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * (q : ℝ)) * ((q : ℝ) / Real.exp 1) ^ q *
        Real.exp (1 / (12 * (q : ℝ))) := by
  have hq0 : q ≠ 0 := Nat.pos_iff_ne_zero.mp hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog_le : Real.log (Stirling.stirlingSeq q) - Real.log (Real.sqrt Real.pi) ≤
      1 / (12 * (q : ℝ)) := by
    have hstep : ∀ m : ℕ,
        Real.log (Stirling.stirlingSeq q) - Real.log (Stirling.stirlingSeq (q + m)) ≤
          1 / (12 * (q : ℝ)) - 1 / (12 * ((q + m : ℕ) : ℝ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hdiff := Stirling.log_stirlingSeq_sdiff_le (q + m)
        have hqm_pos : (0 : ℝ) < ((q + m : ℕ) : ℝ) := by positivity
        have hfrac : 1 / (12 * ((q + m : ℕ) : ℝ) * (((q + m : ℕ) : ℝ) + 1)) =
            1 / (12 * ((q + m : ℕ) : ℝ)) - 1 / (12 * (((q + (m + 1) : ℕ) : ℝ))) := by
          push_cast
          field_simp [hqm_pos.ne']
          ring
        have hstep' : Real.log (Stirling.stirlingSeq (q + m)) -
            Real.log (Stirling.stirlingSeq (q + (m + 1))) ≤
            1 / (12 * ((q + m : ℕ) : ℝ)) - 1 / (12 * (((q + (m + 1) : ℕ) : ℝ))) := by
          rw [← hfrac]
          simpa [Nat.add_assoc] using hdiff
        linarith
    have hlim1 : Filter.Tendsto (fun m : ℕ =>
        Real.log (Stirling.stirlingSeq q) - Real.log (Stirling.stirlingSeq (q + m)))
        Filter.atTop (nhds (Real.log (Stirling.stirlingSeq q) - Real.log (Real.sqrt Real.pi))) := by
      refine Filter.Tendsto.const_sub _ ?_
      have hcomp := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat q)
      have hcomp' : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (q + m)) Filter.atTop
          (nhds (Real.sqrt Real.pi)) := by
        simpa [Function.comp_def, add_comm] using hcomp
      exact (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hcomp'
    have hlim2 : Filter.Tendsto (fun m : ℕ =>
        1 / (12 * (q : ℝ)) - 1 / (12 * ((q + m : ℕ) : ℝ)))
        Filter.atTop (nhds (1 / (12 * (q : ℝ)) - 0)) := by
      refine Filter.Tendsto.const_sub _ ?_
      have h1 : Filter.Tendsto (fun m : ℕ => 12 * ((q + m : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        refine Filter.Tendsto.const_mul_atTop (by norm_num) ?_
        simpa [Function.comp_def, add_comm] using
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat q)
      exact tendsto_const_nhds.div_atTop h1
    have hle := le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall hstep)
    linarith
  have hst_pos : 0 < Stirling.stirlingSeq q := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    exact Stirling.stirlingSeq'_pos r
  have hexp : Stirling.stirlingSeq q ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (q : ℝ))) := by
    rw [← Real.log_le_log_iff hst_pos (by positivity)]
    rw [Real.log_mul (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  have hdef : Stirling.stirlingSeq q =
      (q.factorial : ℝ) / (Real.sqrt (2 * (q : ℝ)) * ((q : ℝ) / Real.exp 1) ^ q) := rfl
  rw [hdef, div_le_iff₀ (by positivity)] at hexp
  have hsqrt : Real.sqrt (2 * Real.pi * (q : ℝ)) = Real.sqrt Real.pi * Real.sqrt (2 * (q : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
  rw [hsqrt]
  linarith

/-- Stirling-based lower bound on `poisProb lam q` for `lam > 0` and `q ≥ 1`. -/
lemma poisProb_lower {lam : ℝ} (hlam : 0 < lam) {q : ℕ} (hq : 1 ≤ q) :
    Real.exp (-1 / (12 * (q : ℝ))) * Real.exp (-lam * phi ((q : ℝ) / lam)) /
      Real.sqrt (2 * Real.pi * (q : ℝ)) ≤ poisProb lam q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hst := stirling_upper hq
  unfold poisProb
  have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have h1 : Real.exp (-lam) * lam ^ q /
      (Real.sqrt (2 * Real.pi * (q : ℝ)) * ((q : ℝ) / Real.exp 1) ^ q *
        Real.exp (1 / (12 * (q : ℝ)))) ≤
      Real.exp (-lam) * lam ^ q / (q.factorial : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hfac_pos hst
  refine le_trans (le_of_eq ?_) h1
  have hphi : -lam * phi ((q : ℝ) / lam) = -(q : ℝ) * Real.log ((q : ℝ) / lam) + (q : ℝ) - lam := by
    unfold phi; field_simp [hlam.ne']; ring
  have hpow : lam ^ q / ((q : ℝ) / Real.exp 1) ^ q =
      Real.exp (-(q : ℝ) * Real.log ((q : ℝ) / lam) + (q : ℝ)) := by
    rw [← div_pow, div_div_eq_mul_div, Real.exp_add, neg_mul, Real.exp_neg]
    rw [show (q : ℝ) * Real.log ((q : ℝ) / lam) = Real.log ((q : ℝ) / lam) * (q : ℝ) by ring]
    rw [← Real.rpow_def_of_pos (div_pos hq_pos hlam), Real.rpow_natCast]
    rw [show (q : ℝ) = (q : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
    rw [← inv_pow, inv_div, ← mul_pow]
    ring
  rw [hphi]
  have hneg : Real.exp (-1 / (12 * (q : ℝ))) = (Real.exp (1 / (12 * (q : ℝ))))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  rw [hneg]
  have hexp_split : Real.exp (-(q : ℝ) * Real.log ((q : ℝ) / lam) + (q : ℝ) - lam) =
      Real.exp (-lam) * Real.exp (-(q : ℝ) * Real.log ((q : ℝ) / lam) + (q : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← hpow]
  field_simp [hlam.ne', hq_pos.ne']

/-- Stirling-based upper bound on `poisProb lam q` for `lam > 0` and `q ≥ 1`. -/
lemma poisProb_upper {lam : ℝ} (hlam : 0 < lam) {q : ℕ} (hq : 1 ≤ q) :
    poisProb lam q ≤
      Real.exp (-lam * phi ((q : ℝ) / lam)) / Real.sqrt (2 * Real.pi * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hst := Stirling.le_factorial_stirling q
  unfold poisProb
  have h1 : Real.exp (-lam) * lam ^ q / (q.factorial : ℝ) ≤
      Real.exp (-lam) * lam ^ q / (Real.sqrt (2 * Real.pi * (q : ℝ)) * ((q : ℝ) / Real.exp 1) ^ q) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hst
  refine le_trans h1 (le_of_eq ?_)
  have hphi : -lam * phi ((q : ℝ) / lam) = -(q : ℝ) * Real.log ((q : ℝ) / lam) + (q : ℝ) - lam := by
    unfold phi; field_simp [hlam.ne']; ring
  have hpow : lam ^ q / ((q : ℝ) / Real.exp 1) ^ q =
      Real.exp (-(q : ℝ) * Real.log ((q : ℝ) / lam) + (q : ℝ)) := by
    rw [← div_pow, div_div_eq_mul_div, Real.exp_add, neg_mul, Real.exp_neg]
    rw [show (q : ℝ) * Real.log ((q : ℝ) / lam) = Real.log ((q : ℝ) / lam) * (q : ℝ) by ring]
    rw [← Real.rpow_def_of_pos (div_pos hq_pos hlam), Real.rpow_natCast]
    rw [show (q : ℝ) = (q : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
    rw [← inv_pow, inv_div, ← mul_pow]
    ring
  rw [hphi]
  have hexp_split : Real.exp (-(q : ℝ) * Real.log ((q : ℝ) / lam) + (q : ℝ) - lam) =
      Real.exp (-lam) * Real.exp (-(q : ℝ) * Real.log ((q : ℝ) / lam) + (q : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← hpow]
  field_simp [hlam.ne', hq_pos.ne']

/-- Marginal of `dfaProb n` onto the `a`-transition `A false : Fin n → Fin n` is uniform. -/
lemma dfaProb_prob_false (n : ℕ) [NeZero n] (P : (Fin n → Fin n) → Prop) :
    (dfaProb n).prob (fun A => P (A false)) =
      (FinProb.uniform (Ω := Fin n → Fin n)).prob P := by
  classical
  let e : BinaryDFA n ≃ (Fin n → Fin n) × (Fin n → Fin n) :=
    { toFun := fun A => (A false, A true)
      invFun := fun p b => if b then p.2 else p.1
      left_inv := fun A => by ext b q; cases b <;> rfl
      right_inv := fun p => by ext <;> rfl }
  have hcard : Fintype.card (BinaryDFA n) =
      Fintype.card (Fin n → Fin n) * Fintype.card (Fin n → Fin n) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hfilt : (Finset.univ.filter (fun A : BinaryDFA n => P (A false))).card =
      (Finset.univ.filter P).card * Fintype.card (Fin n → Fin n) := by
    have hbij : (Finset.univ.filter (fun A : BinaryDFA n => P (A false))).card =
        ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin n → Fin n))).card := by
      refine Finset.card_bij (fun A _ => e A) ?_ ?_ ?_
      · intro A hA; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
        simp [e, hA]
      · intro A₁ _ A₂ _ h; exact e.injective h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨e.symm p, by simp [e, hp], e.apply_symm_apply p⟩
    rw [hbij, Finset.card_product, Finset.card_univ]
  simp only [dfaProb, FinProb.prob, FinProb.uniform, Finset.sum_const, nsmul_eq_mul]
  rw [hfilt, hcard]
  have hne : (Fintype.card (Fin n → Fin n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp [hne]

/-- Distance-0 layer `distLayer f 0` is `cyclicVertices f`. -/
lemma distLayer_zero_eq_cyclic {V : Type*} [Fintype V] (f : V → V) :
    distLayer f 0 = cyclicVertices f := by
  classical
  ext v
  simp [distLayer]

/-! ## Layer 2: Poisson Algebra, Lemma 7.3a (RN & Padé Survival) & KL–Jensen -/

lemma poisProb_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ poisProb lam k := by
  unfold poisProb; positivity

lemma poisProb_zero (lam : ℝ) : poisProb lam 0 = Real.exp (-lam) := by
  simp [poisProb]

lemma poisProb_conv (lam₁ lam₂ : ℝ) (c : ℕ) :
    ∑ a ∈ Finset.range (c + 1), poisProb lam₁ a * poisProb lam₂ (c - a) =
      poisProb (lam₁ + lam₂) c := by
  unfold poisProb
  have hterm : ∀ a ∈ Finset.range (c + 1),
      Real.exp (-lam₁) * lam₁ ^ a / (a.factorial : ℝ) *
        (Real.exp (-lam₂) * lam₂ ^ (c - a) / ((c - a).factorial : ℝ)) =
      Real.exp (-(lam₁ + lam₂)) / (c.factorial : ℝ) *
        (lam₁ ^ a * lam₂ ^ (c - a) * (c.choose a : ℝ)) := by
    intro a ha
    have hac : a ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hchoose : (c.choose a : ℝ) * (a.factorial : ℝ) * ((c - a).factorial : ℝ) =
        (c.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hac
    have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hfb : ((c - a).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c - a))
    have hfc : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    have hexp : Real.exp (-(lam₁ + lam₂)) = Real.exp (-lam₁) * Real.exp (-lam₂) := by
      rw [neg_add, Real.exp_add]
    have hch_ne : (c.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hac).ne'
    rw [hexp, ← hchoose]
    field_simp [hfa, hfb, hfc, hch_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
  ring

lemma gwTrajProb_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k₀ : ℕ) (ks : List ℕ) :
    0 ≤ gwTrajProb lam k₀ ks := by
  induction ks generalizing k₀ with
  | nil => simp [gwTrajProb]
  | cons k₁ rest ih =>
    simp only [gwTrajProb]
    exact mul_nonneg (poisProb_nonneg (by positivity) k₁) (ih k₁)

lemma gwTrajProb_append (lam : ℝ) (k₀ : ℕ) (ks₁ ks₂ : List ℕ) :
    gwTrajProb lam k₀ (ks₁ ++ ks₂) =
      gwTrajProb lam k₀ ks₁ * gwTrajProb lam (ks₁.getLastD k₀) ks₂ := by
  induction ks₁ generalizing k₀ with
  | nil => simp [gwTrajProb]
  | cons k₁ rest ih =>
    simp only [List.cons_append, gwTrajProb, List.getLastD_cons]
    rw [ih k₁, mul_assoc]

/-- Lemma 7.3a(1): Pointwise Radon–Nikodym lower bound between `GW(1)` and `GW(λ)` (`λ ≥ 1`). -/
private lemma lemma7_3a_rn_lower {lam : ℝ} (hlam : 1 ≤ lam) (k₀ : ℕ) (ks : List ℕ) :
    lam ^ (k₀ : ℤ) * lam ^ (-(ks.getLastD k₀ : ℤ)) * gwTrajProb lam k₀ ks ≤
      gwTrajProb 1 k₀ ks := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  induction ks generalizing k₀ with
  | nil =>
    simp only [gwTrajProb, List.getLastD_nil, mul_one]
    rw [← zpow_add₀ hlam_pos.ne', add_neg_cancel, zpow_zero]
  | cons k₁ rest ih =>
    simp only [gwTrajProb, List.getLastD_cons]
    have hstep : lam ^ (k₀ : ℤ) * lam ^ (-(k₁ : ℤ)) * poisProb (lam * (k₀ : ℝ)) k₁ ≤
        poisProb (1 * (k₀ : ℝ)) k₁ := by
      unfold poisProb
      rw [one_mul, mul_pow, zpow_natCast, zpow_neg, zpow_natCast]
      have hexp_ge : lam ^ k₀ ≤ Real.exp ((lam - 1) * (k₀ : ℝ)) := by
        have h1 : lam ≤ Real.exp (lam - 1) := by linarith [Real.add_one_le_exp (lam - 1)]
        calc lam ^ k₀ ≤ (Real.exp (lam - 1)) ^ k₀ := pow_le_pow_left₀ hlam_pos.le h1 k₀
          _ = Real.exp ((k₀ : ℕ) * (lam - 1)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp ((lam - 1) * (k₀ : ℝ)) := by ring_nf
      have hfac : (0 : ℝ) < (k₁.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k₁)
      have hlampow : lam ^ k₁ ≠ 0 := pow_ne_zero k₁ hlam_pos.ne'
      have hlhs : lam ^ k₀ * (lam ^ k₁)⁻¹ *
          (Real.exp (-(lam * (k₀ : ℝ))) * (lam ^ k₁ * (k₀ : ℝ) ^ k₁) / (k₁.factorial : ℝ)) =
          lam ^ k₀ * Real.exp (-(lam * (k₀ : ℝ))) * (k₀ : ℝ) ^ k₁ / (k₁.factorial : ℝ) := by
        field_simp [hlampow, hfac.ne']
      rw [hlhs]
      have hprod : lam ^ k₀ * Real.exp (-(lam * (k₀ : ℝ))) ≤ Real.exp (-(k₀ : ℝ)) := by
        calc lam ^ k₀ * Real.exp (-(lam * (k₀ : ℝ)))
            ≤ Real.exp ((lam - 1) * (k₀ : ℝ)) * Real.exp (-(lam * (k₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
          _ = Real.exp ((lam - 1) * (k₀ : ℝ) + -(lam * (k₀ : ℝ))) := (Real.exp_add _ _).symm
          _ = Real.exp (-(k₀ : ℝ)) := by congr 1; ring
      have hk0_nonneg : 0 ≤ (k₀ : ℝ) ^ k₁ := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hk0_nonneg) hfac.le
    have hcomb : lam ^ (k₀ : ℤ) * lam ^ (-(rest.getLastD k₁ : ℤ)) =
        (lam ^ (k₀ : ℤ) * lam ^ (-(k₁ : ℤ))) * (lam ^ (k₁ : ℤ) * lam ^ (-(rest.getLastD k₁ : ℤ))) := by
      have h1 : lam ^ (-(k₁ : ℤ)) * lam ^ (k₁ : ℤ) = 1 := by
        rw [← zpow_add₀ hlam_pos.ne', neg_add_cancel, zpow_zero]
      calc lam ^ (k₀ : ℤ) * lam ^ (-(rest.getLastD k₁ : ℤ))
          = lam ^ (k₀ : ℤ) * 1 * lam ^ (-(rest.getLastD k₁ : ℤ)) := by ring
        _ = lam ^ (k₀ : ℤ) * (lam ^ (-(k₁ : ℤ)) * lam ^ (k₁ : ℤ)) *
              lam ^ (-(rest.getLastD k₁ : ℤ)) := by rw [h1]
        _ = _ := by ring
    rw [hcomb]
    calc (lam ^ (k₀ : ℤ) * lam ^ (-(k₁ : ℤ))) * (lam ^ (k₁ : ℤ) * lam ^ (-(rest.getLastD k₁ : ℤ))) *
          (poisProb (lam * (k₀ : ℝ)) k₁ * gwTrajProb lam k₁ rest)
        = (lam ^ (k₀ : ℤ) * lam ^ (-(k₁ : ℤ)) * poisProb (lam * (k₀ : ℝ)) k₁) *
          (lam ^ (k₁ : ℤ) * lam ^ (-(rest.getLastD k₁ : ℤ)) * gwTrajProb lam k₁ rest) := by ring
      _ ≤ poisProb (1 * (k₀ : ℝ)) k₁ * gwTrajProb 1 k₁ rest :=
          mul_le_mul hstep (ih k₁)
            (mul_nonneg (mul_nonneg (zpow_nonneg hlam_pos.le _) (zpow_nonneg hlam_pos.le _))
              (gwTrajProb_nonneg hlam_pos.le k₁ rest))
            (poisProb_nonneg (by positivity) k₁)

/-- Survival probability recurrence `p_0(λ) = 1`, `p_{t+1}(λ) = 1 - exp(-λ p_t(λ))`. -/
private noncomputable def gwSurvProb (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => 1 - Real.exp (-lam * gwSurvProb lam t)

private lemma gwSurvProb_pos_and_le_one {lam : ℝ} (hlam : 0 < lam) :
    ∀ t : ℕ, 0 < gwSurvProb lam t ∧ gwSurvProb lam t ≤ 1
  | 0 => ⟨zero_lt_one, le_rfl⟩
  | t + 1 => by
    obtain ⟨hp, _⟩ := gwSurvProb_pos_and_le_one hlam t
    simp only [gwSurvProb]
    have h1 : Real.exp (-lam * gwSurvProb lam t) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have h2 : 0 < Real.exp (-lam * gwSurvProb lam t) := Real.exp_pos _
    exact ⟨by linarith, by linarith⟩

/-- Lemma 7.3a(2): Padé-tightened two-sided bounds on `gwSurvProb lam s₀`. -/
private lemma lemma7_3a_surv_bounds {lam : ℝ} (hlam1 : 1 < lam) (hlam_ub : lam ≤ 10025 / 10000)
    (s₀ : ℕ) (hs : 2 ≤ lam ^ s₀) :
    (lam - 1) / ((588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ)))) ≤ gwSurvProb lam s₀ ∧
    gwSurvProb lam s₀ ≤ 2 * (lam - 1) / (lam * (1 - lam ^ (-(s₀ : ℤ)))) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam1
  have hstep : ∀ t : ℕ,
      1 / (lam * gwSurvProb lam t) + 1 / 2 ≤ 1 / gwSurvProb lam (t + 1) ∧
      1 / gwSurvProb lam (t + 1) ≤ 1 / (lam * gwSurvProb lam t) + (584 / 1000 : ℝ) := by
    intro t
    obtain ⟨hp, hp1⟩ := gwSurvProb_pos_and_le_one hlam0 t
    have hu : 0 < lam * gwSurvProb lam t := mul_pos hlam0 hp
    have hdef : gwSurvProb lam (t + 1) = 1 - Real.exp (-(lam * gwSurvProb lam t)) := by
      simp [gwSurvProb, neg_mul]
    rw [hdef]
    refine ⟨pade_lower hu, le_trans (pade_upper hu) ?_⟩
    have h12 : lam * gwSurvProb lam t / 12 ≤ (84 / 1000 : ℝ) := by
      have : lam * gwSurvProb lam t ≤ (10025 / 10000 : ℝ) := by nlinarith
      linarith
    linarith
  have hiter : ∀ t : ℕ,
      lam ^ (-(t : ℤ)) + (1 / 2 : ℝ) * (lam * (1 - lam ^ (-(t : ℤ))) / (lam - 1)) ≤
        1 / gwSurvProb lam t ∧
      1 / gwSurvProb lam t ≤
        lam ^ (-(t : ℤ)) + (584 / 1000 : ℝ) * (lam * (1 - lam ^ (-(t : ℤ))) / (lam - 1)) := by
    intro t
    induction t with
    | zero => simp [gwSurvProb]
    | succ t ih =>
      obtain ⟨hlo_s, hhi_s⟩ := hstep t
      have hlam_ne : lam ≠ 0 := hlam0.ne'
      have hsub_ne : lam - 1 ≠ 0 := by linarith
      have hdiv_inv : 1 / (lam * gwSurvProb lam t) = lam⁻¹ * (1 / gwSurvProb lam t) := by
        field_simp [hlam_ne]
      have hgeom : ∀ c : ℝ,
          lam⁻¹ * (lam ^ (-(t : ℤ)) + c * (lam * (1 - lam ^ (-(t : ℤ))) / (lam - 1))) + c =
          lam ^ (-((t + 1 : ℕ) : ℤ)) + c * (lam * (1 - lam ^ (-((t + 1 : ℕ) : ℤ))) / (lam - 1)) := by
        intro c
        have hz : lam ^ (-((t + 1 : ℕ) : ℤ)) = lam⁻¹ * lam ^ (-(t : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hlam_ne, zpow_neg_one, mul_comm]
        rw [hz]
        field_simp [hlam_ne, hsub_ne]
        ring
      constructor
      · have h1 := mul_le_mul_of_nonneg_left ih.1 (inv_nonneg.mpr hlam0.le)
        rw [← hdiv_inv] at h1
        linarith [hgeom (1 / 2 : ℝ)]
      · have h1 := mul_le_mul_of_nonneg_left ih.2 (inv_nonneg.mpr hlam0.le)
        rw [← hdiv_inv] at h1
        linarith [hgeom (584 / 1000 : ℝ)]
  obtain ⟨hlo, hhi⟩ := hiter s₀
  obtain ⟨hp, _⟩ := gwSurvProb_pos_and_le_one hlam0 s₀
  have hz_le : lam ^ (-(s₀ : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast]
    have hpow_pos : (0 : ℝ) < lam ^ s₀ := pow_pos hlam0 s₀
    rw [inv_le_iff_one_le_mul₀ hpow_pos]
    linarith
  have hz_pos : 0 < lam ^ (-(s₀ : ℤ)) := zpow_pos hlam0 _
  have h1mz_pos : 0 < 1 - lam ^ (-(s₀ : ℤ)) := by linarith
  have hlmz_pos : 0 < lam - lam ^ (-(s₀ : ℤ)) := by linarith
  have hsub_pos : 0 < lam - 1 := by linarith
  constructor
  · have hhi' : 1 / gwSurvProb lam s₀ ≤
        (588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ))) / (lam - 1) := by
      have hdiff : lam ^ (-(s₀ : ℤ)) + (584 / 1000 : ℝ) * (lam * (1 - lam ^ (-(s₀ : ℤ))) / (lam - 1)) ≤
          (588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ))) / (lam - 1) := by
        rw [le_div_iff₀ hsub_pos]
        have hmul_eq : (lam ^ (-(s₀ : ℤ)) + (584 / 1000 : ℝ) * (lam * (1 - lam ^ (-(s₀ : ℤ))) / (lam - 1))) *
            (lam - 1) =
            lam ^ (-(s₀ : ℤ)) * (lam - 1) + (584 / 1000 : ℝ) * lam * (1 - lam ^ (-(s₀ : ℤ))) := by
          field_simp [hsub_pos.ne']
        rw [hmul_eq]
        nlinarith
      exact le_trans hhi hdiff
    have hpos_rhs : 0 < (588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ))) / (lam - 1) := by positivity
    have hinv := inv_anti₀ (by positivity : 0 < 1 / gwSurvProb lam s₀) hhi'
    rw [one_div, inv_inv, inv_div] at hinv
    exact hinv
  · have hlo' : (1 / 2 : ℝ) * (lam * (1 - lam ^ (-(s₀ : ℤ))) / (lam - 1)) ≤
        1 / gwSurvProb lam s₀ := by linarith
    have hinv := inv_anti₀ (by positivity : 0 < (1 / 2 : ℝ) * (lam * (1 - lam ^ (-(s₀ : ℤ))) / (lam - 1))) hlo'
    rw [one_div, inv_inv] at hinv
    refine le_trans hinv (le_of_eq ?_)
    field_simp [hsub_pos.ne', hlam0.ne', h1mz_pos.ne']

/-- Finite-set KL–Jensen lower bound: if `Q, P ≥ 0` on `S` with `∑_{a ∈ S} Q a = p_g > 0`,
`P a > 0` whenever `Q a > 0`, and `∑_{a ∈ S, Q a > 0} Q a * log (Q a / P a) ≤ D`, then
`p_g * exp (-D / p_g) ≤ ∑_{a ∈ S} P a`. -/
lemma kl_jensen_finset {α : Type*} [DecidableEq α] (S : Finset α)
    (Q P : α → ℝ) (hQ : ∀ a ∈ S, 0 ≤ Q a) (hP : ∀ a ∈ S, 0 ≤ P a)
    (habs : ∀ a ∈ S, 0 < Q a → 0 < P a)
    {p_g D : ℝ} (hpg : 0 < p_g) (hsumQ : ∑ a ∈ S, Q a = p_g)
    (hKL : ∑ a ∈ S, (if Q a = 0 then 0 else Q a * Real.log (Q a / P a)) ≤ D) :
    p_g * Real.exp (-D / p_g) ≤ ∑ a ∈ S, P a := by
  let S' := S.filter (fun a => Q a ≠ 0)
  have hsumQ' : ∑ a ∈ S', Q a = p_g := by
    rw [← hsumQ]
    exact Finset.sum_filter_ne_zero (s := S) (f := Q)
  have hKL' : ∑ a ∈ S', Q a * Real.log (Q a / P a) ≤ D := by
    refine le_trans (le_of_eq ?_) hKL
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hQa : Q a = 0
    · simp [hQa]
    · simp [hQa]
  have hsumP_le : ∑ a ∈ S', P a ≤ ∑ a ∈ S, P a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun a ha _ => hP a ha)
  suffices h : p_g * Real.exp (-D / p_g) ≤ ∑ a ∈ S', P a from le_trans h hsumP_le
  have hterm : ∀ a ∈ S',
      Q a * (1 + Real.log (P a / Q a) + D / p_g) ≤
        P a * Real.exp (D / p_g) := by
    intro a ha
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hQa_ne : Q a ≠ 0 := (Finset.mem_filter.mp ha).2
    have hQa_pos : 0 < Q a := lt_of_le_of_ne (hQ a haS) (Ne.symm hQa_ne)
    have hPa_pos : 0 < P a := habs a haS hQa_pos
    have h1 : 1 + (Real.log (P a / Q a) + D / p_g) ≤ Real.exp (Real.log (P a / Q a) + D / p_g) := by
      linarith [Real.add_one_le_exp (Real.log (P a / Q a) + D / p_g)]
    rw [Real.exp_add, Real.exp_log (div_pos hPa_pos hQa_pos)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hQa_pos.le
    have hsimp : Q a * (P a / Q a * Real.exp (D / p_g)) = P a * Real.exp (D / p_g) := by
      field_simp [hQa_pos.ne']
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hlhs : ∑ a ∈ S', Q a * (1 + Real.log (P a / Q a) + D / p_g) =
      p_g - (∑ a ∈ S', Q a * Real.log (Q a / P a)) + D := by
    have hrew : ∀ a ∈ S',
        Q a * (1 + Real.log (P a / Q a) + D / p_g) =
          Q a - Q a * Real.log (Q a / P a) + Q a * (D / p_g) := by
      intro a ha
      have haS : a ∈ S := (Finset.mem_filter.mp ha).1
      have hQa_pos : 0 < Q a := lt_of_le_of_ne (hQ a haS) (Ne.symm (Finset.mem_filter.mp ha).2)
      have hPa_pos : 0 < P a := habs a haS hQa_pos
      have hlog : Real.log (P a / Q a) = -Real.log (Q a / P a) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsumQ']
    field_simp [hpg.ne']
  rw [hlhs, ← Finset.sum_mul] at hsum
  have hpg_le : p_g ≤ (∑ a ∈ S', P a) * Real.exp (D / p_g) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hpg_le (Real.exp_pos (-D / p_g)).le
  have hexp : Real.exp (D / p_g) * Real.exp (-D / p_g) = 1 := by
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  have hcancel : (∑ a ∈ S', P a) * Real.exp (D / p_g) * Real.exp (-D / p_g) = ∑ a ∈ S', P a := by
    rw [mul_assoc, hexp, mul_one]
  linarith

/-! ## Layer 3: Lemma 7.3b (Case `c = 0`) Sine-Squared Sums & `D_KL^{base}` Bound -/

lemma sin_sq_sum_formula (θ₀ ω : ℝ) (hsin : Real.sin ω ≠ 0) (T : ℕ) :
    ∑ j ∈ Finset.range T, Real.sin (θ₀ + (j : ℝ) * ω) ^ 2 =
      (T : ℝ) / 2 -
        (Real.sin (2 * (θ₀ + (T : ℝ) * ω) - ω) - Real.sin (2 * θ₀ - ω)) / (4 * Real.sin ω) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    set α := θ₀ + (T : ℝ) * ω
    have hdiff : Real.sin (2 * (θ₀ + ((T + 1 : ℕ) : ℝ) * ω) - ω) - Real.sin (2 * α - ω) =
        2 * Real.cos (2 * α) * Real.sin ω := by
      have h1 : 2 * (θ₀ + ((T + 1 : ℕ) : ℝ) * ω) - ω = 2 * α + ω := by
        dsimp only [α]; push_cast; ring
      rw [h1, Real.sin_add, Real.sin_sub]
      ring
    have hcos2 : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
      have := Real.cos_two_mul' α
      have := Real.sin_sq_add_cos_sq α
      linarith
    have hstep : Real.sin α ^ 2 =
        1 / 2 - (Real.sin (2 * (θ₀ + ((T + 1 : ℕ) : ℝ) * ω) - ω) - Real.sin (2 * α - ω)) /
          (4 * Real.sin ω) := by
      rw [hdiff, hcos2]
      field_simp [hsin]
      ring
    rw [hstep]
    push_cast
    ring

lemma cos_sq_sum_formula (θ₀ ω : ℝ) (hsin : Real.sin ω ≠ 0) (T : ℕ) :
    ∑ j ∈ Finset.range T, Real.cos (θ₀ + (j : ℝ) * ω + ω / 2) ^ 2 =
      (T : ℝ) / 2 +
        (Real.sin (2 * (θ₀ + (T : ℝ) * ω)) - Real.sin (2 * θ₀)) / (4 * Real.sin ω) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    set α := θ₀ + (T : ℝ) * ω
    have hdiff : Real.sin (2 * (θ₀ + ((T + 1 : ℕ) : ℝ) * ω)) - Real.sin (2 * α) =
        2 * Real.cos (2 * α + ω) * Real.sin ω := by
      have h1 : 2 * (θ₀ + ((T + 1 : ℕ) : ℝ) * ω) = (2 * α + ω) + ω := by
        dsimp only [α]; push_cast; ring
      have h2 : 2 * α = (2 * α + ω) - ω := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    have hcos2 : Real.cos (2 * α + ω) = 2 * Real.cos (α + ω / 2) ^ 2 - 1 := by
      rw [show 2 * α + ω = 2 * (α + ω / 2) by ring, Real.cos_two_mul]
    have hstep : Real.cos (α + ω / 2) ^ 2 =
        1 / 2 + (Real.sin (2 * (θ₀ + ((T + 1 : ℕ) : ℝ) * ω)) - Real.sin (2 * α)) /
          (4 * Real.sin ω) := by
      rw [hdiff, hcos2]
      field_simp [hsin]
      ring
    rw [hstep]
    push_cast
    ring

/-- Lemma 7.3b (`D_KL^{base}` bound): for `μ_j = C sin²(θ₀ + j ω)` with `0 < θ₀ ≤ π/2`,
`0 < ω`, `θ₀ + T ω < π`,
`∑_{j < T} μ_j φ(μ_{j+1} / μ_j) ≤ 2 (1 + ω / (3 sin θ₀)) C ω² (T / 2 + (sin(2 θ_T) - sin(2 θ₀)) / (4 sin ω))`. -/
lemma lemma7_3b_dkl_base_le {C θ₀ ω : ℝ} (hC : 0 < C)
    (hθ₀0 : 0 < θ₀) (hθ₀_le : θ₀ ≤ Real.pi / 2) (hω0 : 0 < ω)
    (T : ℕ) (hθT : θ₀ + (T : ℝ) * ω < Real.pi) (hsinω : 0 < Real.sin ω) :
    let μ : ℕ → ℝ := fun j => C * Real.sin (θ₀ + (j : ℝ) * ω) ^ 2
    ∑ j ∈ Finset.range T, μ j * phi (μ (j + 1) / μ j) ≤
      2 * (1 + ω / (3 * Real.sin θ₀)) * C * ω ^ 2 *
        ((T : ℝ) / 2 + (Real.sin (2 * (θ₀ + (T : ℝ) * ω)) - Real.sin (2 * θ₀)) / (4 * Real.sin ω)) := by
  intro μ
  have hsinθ₀ : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀0 (by linarith [Real.pi_pos])
  rw [← cos_sq_sum_formula θ₀ ω hsinω.ne' T, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hjT : j < T := Finset.mem_range.mp hj
  have hj_le : ((j : ℝ) + 1) ≤ (T : ℝ) := by exact_mod_cast hjT
  set θj := θ₀ + (j : ℝ) * ω
  set θj1 := θ₀ + ((j + 1 : ℕ) : ℝ) * ω
  have hθj_pos : 0 < θj := by dsimp only [θj]; positivity
  have hθj1_eq : θj1 = θj + ω := by dsimp only [θj, θj1]; push_cast; ring
  have hθj1_lt : θj1 < Real.pi := by
    have : θj1 ≤ θ₀ + (T : ℝ) * ω := by
      rw [hθj1_eq]; dsimp only [θj]; nlinarith
    linarith
  have hθj_lt : θj < Real.pi := by linarith
  have hsinj : 0 < Real.sin θj := Real.sin_pos_of_pos_of_lt_pi hθj_pos hθj_lt
  have hsinj1 : 0 < Real.sin θj1 := Real.sin_pos_of_pos_of_lt_pi (by linarith) hθj1_lt
  set u := Real.sin θj1 / Real.sin θj
  have hu_pos : 0 < u := div_pos hsinj1 hsinj
  have hratio : μ (j + 1) / μ j = u ^ 2 := by
    dsimp only [μ, u, θj, θj1]
    field_simp [hC.ne', hsinj.ne']
  have hphi := phi_sq_le hu_pos
  have hmax_le : max (u - 1) 0 ≤ ω / Real.sin θ₀ := by
    refine max_le ?_ (by positivity)
    by_cases hgt : Real.sin θj < Real.sin θj1
    · have hdiff : Real.sin θj1 - Real.sin θj =
          2 * Real.cos (θj + ω / 2) * Real.sin (ω / 2) := by
        have ha : θj1 = (θj + ω / 2) + ω / 2 := by rw [hθj1_eq]; ring
        have hb : θj = (θj + ω / 2) - ω / 2 := by ring
        conv_lhs => rw [ha, hb]
        rw [Real.sin_add, Real.sin_sub]; ring
      have hsin_half_pos : 0 < Real.sin (ω / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcos_pos : 0 < Real.cos (θj + ω / 2) := by
        nlinarith [hdiff, hgt, hsin_half_pos]
      have hθj_lt_pi2 : θj + ω / 2 < Real.pi / 2 := by
        by_contra hge
        push Not at hge
        have hcos_nonpos : Real.cos (θj + ω / 2) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
        linarith
      have hsin_ge : Real.sin θ₀ ≤ Real.sin θj := by
        have hθj_ge : θ₀ ≤ θj := by dsimp only [θj]; nlinarith
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hθj_ge
      have hdiff_le : Real.sin θj1 - Real.sin θj ≤ ω := by
        have hcos1 : Real.cos (θj + ω / 2) ≤ 1 := Real.cos_le_one _
        have hsin_le : Real.sin (ω / 2) ≤ ω / 2 := (Real.sin_le (by linarith)).trans le_rfl
        nlinarith
      have hu_sub : u - 1 = (Real.sin θj1 - Real.sin θj) / Real.sin θj := by
        dsimp only [u]; field_simp [hsinj.ne']
      rw [hu_sub]
      calc (Real.sin θj1 - Real.sin θj) / Real.sin θj
          ≤ ω / Real.sin θj := div_le_div_of_nonneg_right hdiff_le hsinj.le
        _ ≤ ω / Real.sin θ₀ := div_le_div_of_nonneg_left hω0.le hsinθ₀ hsin_ge
    · push Not at hgt
      have hu_le : u ≤ 1 := (div_le_one hsinj).mpr hgt
      linarith [div_pos hω0 hsinθ₀]
  have hdiff_eq : Real.sin θj1 - Real.sin θj =
      2 * Real.cos (θj + ω / 2) * Real.sin (ω / 2) := by
    have ha : θj1 = (θj + ω / 2) + ω / 2 := by rw [hθj1_eq]; ring
    have hb : θj = (θj + ω / 2) - ω / 2 := by ring
    conv_lhs => rw [ha, hb]
    rw [Real.sin_add, Real.sin_sub]; ring
  have hsin_half_sq : 4 * Real.sin (ω / 2) ^ 2 ≤ ω ^ 2 := by
    have h1 : 0 ≤ Real.sin (ω / 2) := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    have h2 : Real.sin (ω / 2) ≤ ω / 2 := Real.sin_le (by linarith)
    nlinarith
  have hdiff_sq : (Real.sin θj1 - Real.sin θj) ^ 2 ≤ ω ^ 2 * Real.cos (θj + ω / 2) ^ 2 := by
    rw [hdiff_eq]
    have hrew : (2 * Real.cos (θj + ω / 2) * Real.sin (ω / 2)) ^ 2 =
        (4 * Real.sin (ω / 2) ^ 2) * Real.cos (θj + ω / 2) ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hsin_half_sq (sq_nonneg _)
  have hμj_mul : μ j * (u - 1) ^ 2 = C * (Real.sin θj1 - Real.sin θj) ^ 2 := by
    have hsub : u - 1 = (Real.sin θj1 - Real.sin θj) / Real.sin θj := by
      dsimp only [u]; field_simp [hsinj.ne']
    rw [hsub]
    dsimp only [μ]
    change C * Real.sin θj ^ 2 * ((Real.sin θj1 - Real.sin θj) / Real.sin θj) ^ 2 =
      C * (Real.sin θj1 - Real.sin θj) ^ 2
    field_simp [hsinj.ne']
  have hμj_nonneg : 0 ≤ μ j := by dsimp only [μ]; positivity
  have hcoef_le : 2 * (1 + max (u - 1) 0 / 3) ≤ 2 * (1 + ω / (3 * Real.sin θ₀)) := by
    have : max (u - 1) 0 / 3 ≤ ω / (3 * Real.sin θ₀) := by
      have hdiv := div_le_div_of_nonneg_right hmax_le (by norm_num : (0 : ℝ) ≤ 3)
      simpa [div_div, mul_comm] using hdiv
    linarith
  calc μ j * phi (μ (j + 1) / μ j)
      = μ j * phi (u ^ 2) := by rw [hratio]
    _ ≤ μ j * (2 * (1 + max (u - 1) 0 / 3) * (u - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hphi hμj_nonneg
    _ = (2 * (1 + max (u - 1) 0 / 3)) * (μ j * (u - 1) ^ 2) := by ring
    _ ≤ (2 * (1 + ω / (3 * Real.sin θ₀))) * (μ j * (u - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef_le (mul_nonneg hμj_nonneg (sq_nonneg _))
    _ = (2 * (1 + ω / (3 * Real.sin θ₀))) * C * (Real.sin θj1 - Real.sin θj) ^ 2 := by
        rw [hμj_mul]; ring
    _ ≤ (2 * (1 + ω / (3 * Real.sin θ₀))) * C * (ω ^ 2 * Real.cos (θj + ω / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
    _ = 2 * (1 + ω / (3 * Real.sin θ₀)) * C * ω ^ 2 * Real.cos (θj + ω / 2) ^ 2 := by ring

/-! ## Layer 4: Stage-3 Subcritical Survival & `B`-Block Cardinality Bounds -/

/-- Stage-3 subcritical `GW(ν)` survival bound (`0 < ν < 1`):
`gwSurvProb ν h ≤ 2 (1 - ν) / (exp ((1 - ν) h) - 1)` for `h ≥ 1`. -/
private lemma stage3_subcrit_surv_bound {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {h : ℕ} (hh : 1 ≤ h) :
    gwSurvProb ν h ≤ 2 * (1 - ν) / (Real.exp ((1 - ν) * (h : ℝ)) - 1) := by
  have h1mν : 0 < 1 - ν := by linarith
  have hstep : ∀ t : ℕ, 1 / (ν * gwSurvProb ν t) + 1 / 2 ≤ 1 / gwSurvProb ν (t + 1) := by
    intro t
    obtain ⟨hp, _⟩ := gwSurvProb_pos_and_le_one hν0 t
    have hdef : gwSurvProb ν (t + 1) = 1 - Real.exp (-(ν * gwSurvProb ν t)) := by
      simp [gwSurvProb, neg_mul]
    rw [hdef]
    exact pade_lower (mul_pos hν0 hp)
  have hiter : ∀ t : ℕ,
      ν ^ (-(t : ℤ)) + ν / (2 * (1 - ν)) * (ν ^ (-(t : ℤ)) - 1) ≤ 1 / gwSurvProb ν t := by
    intro t
    induction t with
    | zero => simp [gwSurvProb]
    | succ t ih =>
      have h1 := mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hν0.le)
      have hdiv : 1 / (ν * gwSurvProb ν t) = ν⁻¹ * (1 / gwSurvProb ν t) := by
        field_simp [hν0.ne']
      have hz : ν ^ (-((t + 1 : ℕ) : ℤ)) = ν⁻¹ * ν ^ (-(t : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hν0.ne', zpow_neg_one, mul_comm]
      have halg : ν⁻¹ * (ν ^ (-(t : ℤ)) + ν / (2 * (1 - ν)) * (ν ^ (-(t : ℤ)) - 1)) + 1 / 2 =
          ν ^ (-((t + 1 : ℕ) : ℤ)) + ν / (2 * (1 - ν)) * (ν ^ (-((t + 1 : ℕ) : ℤ)) - 1) := by
        rw [hz]
        field_simp [hν0.ne', h1mν.ne']
        ring
      linarith [hstep t]
  have hih := hiter h
  have hpow_ge : Real.exp ((1 - ν) * (h : ℝ)) ≤ ν ^ (-(h : ℤ)) := by
    have h1 : ν ≤ Real.exp (-(1 - ν)) := by linarith [Real.add_one_le_exp (-(1 - ν))]
    have h2 : ν ^ h ≤ (Real.exp (-(1 - ν))) ^ h := pow_le_pow_left₀ hν0.le h1 h
    have h3 : (Real.exp (-(1 - ν))) ^ h = Real.exp (-((1 - ν) * (h : ℝ))) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h3] at h2
    rw [zpow_neg, zpow_natCast]
    have hinv := inv_anti₀ (pow_pos hν0 h) h2
    rwa [← Real.exp_neg, neg_neg] at hinv
  have hexp_gt_1 : 1 < Real.exp ((1 - ν) * (h : ℝ)) := by
    rw [Real.one_lt_exp_iff]
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    positivity
  have hge_rhs : (Real.exp ((1 - ν) * (h : ℝ)) - 1) / (2 * (1 - ν)) ≤ 1 / gwSurvProb ν h := by
    have hcoef : 1 / (2 * (1 - ν)) ≤ 1 + ν / (2 * (1 - ν)) := by
      have : 1 + ν / (2 * (1 - ν)) = (2 - ν) / (2 * (1 - ν)) := by
        field_simp [h1mν.ne']; ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hrew : ν ^ (-(h : ℤ)) + ν / (2 * (1 - ν)) * (ν ^ (-(h : ℤ)) - 1) =
        1 + (1 + ν / (2 * (1 - ν))) * (ν ^ (-(h : ℤ)) - 1) := by ring
    have h1 : 1 / (2 * (1 - ν)) * (Real.exp ((1 - ν) * (h : ℝ)) - 1) ≤
        (1 + ν / (2 * (1 - ν))) * (ν ^ (-(h : ℤ)) - 1) :=
      mul_le_mul hcoef (by linarith) (by linarith) (by positivity)
    have h2 : (Real.exp ((1 - ν) * (h : ℝ)) - 1) / (2 * (1 - ν)) =
        1 / (2 * (1 - ν)) * (Real.exp ((1 - ν) * (h : ℝ)) - 1) := by ring
    linarith
  obtain ⟨hp, _⟩ := gwSurvProb_pos_and_le_one hν0 h
  have hinv := inv_anti₀ (by positivity : 0 < (Real.exp ((1 - ν) * (h : ℝ)) - 1) / (2 * (1 - ν))) hge_rhs
  rwa [one_div, inv_inv, inv_div] at hinv

/-- Second moment of a single uniform integer on `[-Δ, Δ]`:
`∑ x ∈ Icc (-Δ) Δ, x² = (2 Δ + 1) * Δ * (Δ + 1) / 3`. -/
private lemma sum_sq_Icc_symm (Δ : ℕ) :
    (∑ x ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ), ((x : ℝ) ^ 2)) =
      ((2 * Δ + 1 : ℕ) : ℝ) * (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 := by
  induction Δ with
  | zero => simp
  | succ Δ ih =>
    have hsplit : Finset.Icc (-((Δ + 1 : ℕ) : ℤ)) ((Δ + 1 : ℕ) : ℤ) =
        insert (-((Δ + 1 : ℕ) : ℤ)) (insert ((Δ + 1 : ℕ) : ℤ) (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((Δ + 1 : ℕ) : ℤ) ∉ insert ((Δ + 1 : ℕ) : ℤ) (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((Δ + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    push_cast
    ring

/-- Sum of a single uniform integer on `[-Δ, Δ]` is `0`. -/
private lemma sum_Icc_symm (Δ : ℕ) :
    (∑ x ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ), (x : ℝ)) = 0 := by
  induction Δ with
  | zero => simp
  | succ Δ ih =>
    have hsplit : Finset.Icc (-((Δ + 1 : ℕ) : ℤ)) ((Δ + 1 : ℕ) : ℤ) =
        insert (-((Δ + 1 : ℕ) : ℤ)) (insert ((Δ + 1 : ℕ) : ℤ) (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : -((Δ + 1 : ℕ) : ℤ) ∉ insert ((Δ + 1 : ℕ) : ℤ) (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((Δ + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    push_cast
    ring

/-- Product-of-sums identity on `Fintype.piFinset (fun _ : Fin k => s)`. -/
lemma prod_sum_piFinset {α : Type*} [DecidableEq α] (s : Finset α) :
    ∀ (k : ℕ) (g : Fin k → α → ℝ),
      ∏ i : Fin k, ∑ x ∈ s, g i x =
        ∑ U ∈ Fintype.piFinset (fun _ : Fin k => s), ∏ i : Fin k, g i (U i)
  | 0, g => by simp [Fintype.piFinset]
  | k + 1, g => by
    rw [Fin.prod_univ_succ, prod_sum_piFinset s k (fun i => g i.succ)]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun (p : α × (Fin k → α)) _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      intro i; refine Fin.cases hp.1 (fun j => hp.2 j) i
    · intro p₁ _ p₂ _ h
      ext1
      · simpa using congr_fun h 0
      · ext j; simpa using congr_fun h j.succ
    · intro U hU
      simp only [Fintype.mem_piFinset] at hU
      refine ⟨(U 0, fun j => U j.succ), ?_, ?_⟩
      · simp only [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨hU 0, fun j => hU j.succ⟩
      · ext i; refine Fin.cases rfl (fun j => rfl) i
    · intro p _
      rw [Fin.prod_univ_succ]
      simp

/-- Second moment of the sum of `b₂` i.i.d. uniform integers on `[-Δ, Δ]`. -/
private lemma sum_sq_pi_Icc_symm (b₂ Δ : ℕ) :
    let I := Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)
    let Ω := Fintype.piFinset (fun _ : Fin b₂ => I)
    (∑ U ∈ Ω, ((∑ j : Fin b₂, (U j : ℝ)) ^ 2)) =
      (b₂ : ℝ) * (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) * (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 := by
  intro I Ω
  have hIcard : (I.card : ℝ) = ((2 * Δ + 1 : ℕ) : ℝ) := by
    have : I.card = 2 * Δ + 1 := by
      simp only [I, Int.card_Icc]; omega
    exact_mod_cast this
  have hsq : ∀ U : Fin b₂ → ℤ,
      (∑ j : Fin b₂, (U j : ℝ)) ^ 2 =
        ∑ i : Fin b₂, ∑ j : Fin b₂, (U i : ℝ) * (U j : ℝ) := by
    intro U; rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin b₂,
      ∑ U ∈ Ω, ∑ j : Fin b₂, (U i : ℝ) * (U j : ℝ) =
        (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) * (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 := by
    intro i
    rw [Finset.sum_comm]
    have hsplit : ∀ j : Fin b₂,
        ∑ U ∈ Ω, (U i : ℝ) * (U j : ℝ) =
          if j = i then (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) * (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        have hprod : ∑ U ∈ Ω, (U j : ℝ) * (U j : ℝ) =
            ∏ k : Fin b₂, ∑ x ∈ I, (if k = j then (x : ℝ) ^ 2 else 1) := by
          rw [prod_sum_piFinset I b₂ (fun k x => if k = j then (x : ℝ) ^ 2 else 1)]
          refine Finset.sum_congr rfl (fun U _ => ?_)
          rw [Finset.prod_ite_eq' Finset.univ j (fun k => (U k : ℝ) ^ 2)]
          simp [sq]
        rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hself : (∑ x ∈ I, if j = j then (x : ℝ) ^ 2 else 1) =
            ((2 * Δ + 1 : ℕ) : ℝ) * (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 := by
          simpa using sum_sq_Icc_symm Δ
        have hrest : (∏ k ∈ Finset.univ.erase j, ∑ x ∈ I, if k = j then (x : ℝ) ^ 2 else 1) =
            ((2 * Δ + 1 : ℕ) : ℝ) ^ (b₂ - 1) := by
          have h1 : ∀ k ∈ Finset.univ.erase j, (∑ x ∈ I, if k = j then (x : ℝ) ^ 2 else 1) =
              ((2 * Δ + 1 : ℕ) : ℝ) := by
            intro k hk
            have hne : k ≠ j := (Finset.mem_erase.mp hk).1
            simp [hne, hIcard]
          rw [Finset.prod_congr rfl h1, Finset.prod_const]
          have hcard : (Finset.univ.erase j : Finset (Fin b₂)).card = b₂ - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          rw [hcard]
        rw [hself, hrest]
        have hb2 : 1 ≤ b₂ := Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨j⟩).ne'
        have hpow : ((2 * Δ + 1 : ℕ) : ℝ) * ((2 * Δ + 1 : ℕ) : ℝ) ^ (b₂ - 1) =
            ((2 * Δ + 1 : ℕ) : ℝ) ^ b₂ := by
          conv_rhs => rw [← Nat.sub_add_cancel hb2, pow_succ, mul_comm]
        calc ((2 * Δ + 1 : ℕ) : ℝ) * (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 *
              ((2 * Δ + 1 : ℕ) : ℝ) ^ (b₂ - 1)
            = (((2 * Δ + 1 : ℕ) : ℝ) * ((2 * Δ + 1 : ℕ) : ℝ) ^ (b₂ - 1)) *
                (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 := by ring
          _ = (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) * (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 := by rw [hpow]
      · simp only [hji, ↓reduceIte]
        have hprod : ∑ U ∈ Ω, (U i : ℝ) * (U j : ℝ) =
            ∏ k : Fin b₂, ∑ x ∈ I, (if k = i then (x : ℝ) else if k = j then (x : ℝ) else 1) := by
          rw [prod_sum_piFinset I b₂ (fun k x => if k = i then (x : ℝ) else if k = j then (x : ℝ) else 1)]
          refine Finset.sum_congr rfl (fun U _ => ?_)
          have hpair : ∏ k : Fin b₂, (if k = i then (U k : ℝ) else if k = j then (U k : ℝ) else 1) =
              (U i : ℝ) * (U j : ℝ) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]
            have hjmem : j ∈ (Finset.univ : Finset (Fin b₂)).erase i :=
              Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            rw [← Finset.mul_prod_erase _ _ hjmem]
            simp only [hji, ↓reduceIte]
            have hones : ∏ k ∈ ((Finset.univ : Finset (Fin b₂)).erase i).erase j,
                (if k = i then (U k : ℝ) else if k = j then (U k : ℝ) else 1) = 1 := by
              refine Finset.prod_eq_one (fun k hk => ?_)
              have h1 := (Finset.mem_erase.mp hk).1
              have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [h1, h2]
            rw [hones, mul_one]
          exact hpair.symm
        rw [hprod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simpa using sum_Icc_symm Δ
    simp_rw [hsplit]
    simp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Step 2 of `stage3_B_block_card_lower`: lower bound on `|{(U, V) ∈ Ω × Ω : |∑ U - ∑ V| ≤ Δ}|`
via `K_B = ⌈3 √b₂⌉` intervals, Cauchy–Schwarz, and Chebyshev. -/
private lemma stage3_S_pair_card_lower (b₂ Δ : ℕ) (hb2_pos : 1 ≤ b₂) (hΔ1 : 1 ≤ Δ) :
    let I : Finset ℤ := Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)
    let Ω := Fintype.piFinset (fun _ : Fin b₂ => I)
    let S_pair : Finset ((Fin b₂ → ℤ) × (Fin b₂ → ℤ)) :=
      (Ω ×ˢ Ω).filter (fun p => |(∑ j : Fin b₂, p.1 j) - (∑ j : Fin b₂, p.2 j)| ≤ (Δ : ℤ))
    (23 / 27 : ℝ) ^ 2 / (4 * Real.sqrt (b₂ : ℝ)) * (Ω.card : ℝ) ^ 2 ≤ (S_pair.card : ℝ) := by
  intro I Ω S_pair
  have hIcard : I.card = 2 * Δ + 1 := by simp only [I, Int.card_Icc]; omega
  have hΩcard : Ω.card = (2 * Δ + 1) ^ b₂ := by
    simp [Ω, Fintype.card_piFinset, hIcard]
  set K_B : ℕ := Nat.ceil (3 * Real.sqrt (b₂ : ℝ))
  have hKB_ge : 3 * Real.sqrt (b₂ : ℝ) ≤ (K_B : ℝ) := Nat.le_ceil _
  have hKB_pos : 1 ≤ K_B := Nat.ceil_pos.mpr (by positivity)
  have hKB_posR : (0 : ℝ) < (K_B : ℝ) := Nat.cast_pos.mpr hKB_pos
  have hKB_le : (K_B : ℝ) ≤ 4 * Real.sqrt (b₂ : ℝ) := by
    have h1 : (K_B : ℝ) < 3 * Real.sqrt (b₂ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ Real.sqrt (b₂ : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hb2_pos
    linarith
  set L_B : ℕ := K_B * (Δ + 1)
  set a₀ : ℤ := -((L_B : ℤ) / 2)
  let J : Fin K_B → Finset (Fin b₂ → ℤ) := fun ι =>
    Ω.filter (fun U =>
      a₀ + (ι.1 : ℤ) * ((Δ : ℤ) + 1) ≤ ∑ j : Fin b₂, U j ∧
      ∑ j : Fin b₂, U j < a₀ + ((ι.1 : ℤ) + 1) * ((Δ : ℤ) + 1))
  have hJ_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K_B)) (fun ι => J ι ×ˢ J ι) := by
    intro ι₁ _ ι₂ _ hne
    change Disjoint (J ι₁ ×ˢ J ι₁) (J ι₂ ×ˢ J ι₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, J, Finset.mem_filter] at hp1 hp2
    have hne' : ι₁.1 ≠ ι₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : ((ι₁.1 : ℤ) + 1) * ((Δ : ℤ) + 1) ≤ (ι₂.1 : ℤ) * ((Δ : ℤ) + 1) := by nlinarith
      linarith
    · have : ((ι₂.1 : ℤ) + 1) * ((Δ : ℤ) + 1) ≤ (ι₁.1 : ℤ) * ((Δ : ℤ) + 1) := by nlinarith
      linarith
  have hJ_sub : Finset.univ.biUnion (fun ι : Fin K_B => J ι ×ˢ J ι) ⊆ S_pair := by
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, J,
      Finset.mem_filter] at hp
    obtain ⟨ι, ⟨hUΩ, hU1, hU2⟩, ⟨hVΩ, hV1, hV2⟩⟩ := hp
    simp only [S_pair, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hUΩ, hVΩ⟩, ?_⟩
    have hstep : ((ι.1 : ℤ) + 1) * ((Δ : ℤ) + 1) = (ι.1 : ℤ) * ((Δ : ℤ) + 1) + (Δ : ℤ) + 1 := by ring
    rw [abs_le]
    constructor <;> linarith
  have hSpair_ge_sq : ∑ ι : Fin K_B, ((J ι).card : ℝ) ^ 2 ≤ (S_pair.card : ℝ) := by
    have hcard := Finset.card_le_card hJ_sub
    rw [Finset.card_biUnion hJ_disj] at hcard
    have hcard' : ∑ ι : Fin K_B, (J ι).card ^ 2 ≤ S_pair.card := by
      simpa [Finset.card_product, sq] using hcard
    exact_mod_cast hcard'
  have hCS : (∑ ι : Fin K_B, ((J ι).card : ℝ)) ^ 2 ≤
      (K_B : ℝ) * ∑ ι : Fin K_B, ((J ι).card : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K_B))
      (fun _ => (1 : ℝ)) (fun ι => ((J ι).card : ℝ))
    simpa [Finset.sum_const] using h
  let Ω_good := Ω.filter (fun U => a₀ ≤ ∑ j : Fin b₂, U j ∧ ∑ j : Fin b₂, U j < a₀ + (L_B : ℤ))
  let Ω_bad := Ω.filter (fun U => ¬ (a₀ ≤ ∑ j : Fin b₂, U j ∧ ∑ j : Fin b₂, U j < a₀ + (L_B : ℤ)))
  have hJ_disj1 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K_B)) J := by
    intro ι₁ _ ι₂ _ hne
    change Disjoint (J ι₁) (J ι₂)
    rw [Finset.disjoint_left]
    intro U h1 h2
    simp only [J, Finset.mem_filter] at h1 h2
    have hne' : ι₁.1 ≠ ι₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : ((ι₁.1 : ℤ) + 1) * ((Δ : ℤ) + 1) ≤ (ι₂.1 : ℤ) * ((Δ : ℤ) + 1) := by nlinarith
      linarith
    · have : ((ι₂.1 : ℤ) + 1) * ((Δ : ℤ) + 1) ≤ (ι₁.1 : ℤ) * ((Δ : ℤ) + 1) := by nlinarith
      linarith
  have hJ_union : Finset.univ.biUnion J = Ω_good := by
    ext U
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, J, Ω_good, Finset.mem_filter]
    constructor
    · rintro ⟨ι, hUΩ, h1, h2⟩
      refine ⟨hUΩ, ?_, ?_⟩
      · have : 0 ≤ (ι.1 : ℤ) * ((Δ : ℤ) + 1) := by positivity
        linarith
      · have hle : ((ι.1 : ℤ) + 1) * ((Δ : ℤ) + 1) ≤ (L_B : ℤ) := by
          have hι : (ι.1 : ℤ) + 1 ≤ (K_B : ℤ) := by exact_mod_cast ι.2
          have : (L_B : ℤ) = (K_B : ℤ) * ((Δ : ℤ) + 1) := by dsimp only [L_B]; push_cast; ring
          rw [this]; nlinarith
        linarith
    · rintro ⟨hUΩ, h1, h2⟩
      set d : ℤ := (∑ j : Fin b₂, U j) - a₀
      have hd0 : 0 ≤ d := by linarith
      have hdL : d < (L_B : ℤ) := by linarith
      have hq_nonneg : 0 ≤ d / ((Δ : ℤ) + 1) := Int.ediv_nonneg hd0 (by omega)
      have hq_lt : (d / ((Δ : ℤ) + 1)).toNat < K_B := by
        have h1' : (d / ((Δ : ℤ) + 1)) * ((Δ : ℤ) + 1) ≤ d := Int.ediv_mul_le d (by omega)
        have hL : (L_B : ℤ) = (K_B : ℤ) * ((Δ : ℤ) + 1) := by dsimp only [L_B]; push_cast; ring
        have hlt' : d / ((Δ : ℤ) + 1) < (K_B : ℤ) := by nlinarith
        omega
      refine ⟨⟨(d / ((Δ : ℤ) + 1)).toNat, hq_lt⟩, hUΩ, ?_, ?_⟩
      · have h1' : (d / ((Δ : ℤ) + 1)) * ((Δ : ℤ) + 1) ≤ d := Int.ediv_mul_le d (by omega)
        have htoNat : ((d / ((Δ : ℤ) + 1)).toNat : ℤ) = d / ((Δ : ℤ) + 1) :=
          Int.toNat_of_nonneg hq_nonneg
        rw [htoNat]; linarith
      · have hmod := Int.emod_lt_of_pos d (by omega : (0 : ℤ) < (Δ : ℤ) + 1)
        have hdiv := Int.mul_ediv_add_emod d ((Δ : ℤ) + 1)
        have htoNat : ((d / ((Δ : ℤ) + 1)).toNat : ℤ) = d / ((Δ : ℤ) + 1) :=
          Int.toNat_of_nonneg hq_nonneg
        rw [htoNat]; nlinarith
  have hsumJ : ∑ ι : Fin K_B, ((J ι).card : ℝ) = (Ω_good.card : ℝ) := by
    have : ∑ ι : Fin K_B, (J ι).card = Ω_good.card := by
      rw [← Finset.card_biUnion hJ_disj1, hJ_union]
    exact_mod_cast this
  have hgood_add_bad : (Ω_good.card : ℝ) + (Ω_bad.card : ℝ) = (Ω.card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not
      (s := Ω) (p := fun U => a₀ ≤ ∑ j : Fin b₂, U j ∧ ∑ j : Fin b₂, U j < a₀ + (L_B : ℤ))
    exact_mod_cast this
  have hbad_le : (Ω_bad.card : ℝ) ≤ (4 / 27 : ℝ) * (Ω.card : ℝ) := by
    have hmarkov : ((L_B : ℝ) / 2) ^ 2 * (Ω_bad.card : ℝ) ≤
        ∑ U ∈ Ω, ((∑ j : Fin b₂, (U j : ℝ)) ^ 2) := by
      calc ((L_B : ℝ) / 2) ^ 2 * (Ω_bad.card : ℝ)
          = ∑ _U ∈ Ω_bad, ((L_B : ℝ) / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ U ∈ Ω_bad, ((∑ j : Fin b₂, (U j : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum (fun U hU => ?_)
            have hnot := (Finset.mem_filter.mp hU).2
            set S : ℤ := ∑ j : Fin b₂, U j
            have hcast : (∑ j : Fin b₂, (U j : ℝ)) = (S : ℝ) := by simp [S]
            rw [hcast]
            have habs : (L_B : ℝ) / 2 ≤ |(S : ℝ)| := by
              have hcases : S < a₀ ∨ a₀ + (L_B : ℤ) ≤ S := by omega
              rcases hcases with hlt | hge
              · have hneg : (L_B : ℝ) / 2 ≤ -(S : ℝ) := by
                  have h1 : (L_B : ℤ) / 2 + 1 ≤ -S := by dsimp only [a₀] at hlt; omega
                  have h2 : (L_B : ℤ) ≤ 2 * ((L_B : ℤ) / 2) + 1 := by omega
                  have h3 : (L_B : ℤ) ≤ 2 * (-S) := by omega
                  have h4 : (L_B : ℝ) ≤ 2 * (-(S : ℝ)) := by exact_mod_cast h3
                  linarith
                exact le_trans hneg (neg_le_abs _)
              · have hpos : (L_B : ℝ) / 2 ≤ (S : ℝ) := by
                  have h1 : (L_B : ℤ) - (L_B : ℤ) / 2 ≤ S := by dsimp only [a₀] at hge; omega
                  have h2 : (L_B : ℤ) ≤ 2 * S := by omega
                  have h3 : (L_B : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast h2
                  linarith
                exact le_trans hpos (le_abs_self _)
            calc ((L_B : ℝ) / 2) ^ 2 ≤ |(S : ℝ)| ^ 2 :=
                  pow_le_pow_left₀ (by positivity) habs 2
              _ = (S : ℝ) ^ 2 := sq_abs _
        _ ≤ ∑ U ∈ Ω, ((∑ j : Fin b₂, (U j : ℝ)) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Ω) (fun _ _ _ => sq_nonneg _)
    rw [sum_sq_pi_Icc_symm b₂ Δ] at hmarkov
    have hΩR : (Ω.card : ℝ) = ((2 * Δ + 1 : ℕ) : ℝ) ^ b₂ := by exact_mod_cast hΩcard
    rw [hΩR]
    have hLB_sq : ((L_B : ℝ) / 2) ^ 2 = (K_B : ℝ) ^ 2 * ((Δ : ℝ) + 1) ^ 2 / 4 := by
      dsimp only [L_B]; push_cast; ring
    have hKB_sq : 9 * (b₂ : ℝ) ≤ (K_B : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hKB_ge 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith
    have hden_pos : (0 : ℝ) < (K_B : ℝ) ^ 2 * ((Δ : ℝ) + 1) ^ 2 / 4 := by positivity
    have h1 : (Ω_bad.card : ℝ) ≤
        ((b₂ : ℝ) * (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) * (Δ : ℝ) * ((Δ : ℝ) + 1) / 3) /
          ((K_B : ℝ) ^ 2 * ((Δ : ℝ) + 1) ^ 2 / 4) := by
      rw [le_div_iff₀ hden_pos, mul_comm, ← hLB_sq]
      exact hmarkov
    refine le_trans h1 ?_
    rw [div_le_iff₀ hden_pos]
    have hstep : (b₂ : ℝ) * (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) * (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 ≤
        (b₂ : ℝ) * (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) * ((Δ : ℝ) + 1) ^ 2 / 3 := by
      have : (Δ : ℝ) * ((Δ : ℝ) + 1) ≤ ((Δ : ℝ) + 1) ^ 2 := by nlinarith
      have hnonneg : 0 ≤ (b₂ : ℝ) * (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) := by positivity
      have := mul_le_mul_of_nonneg_left this hnonneg
      linarith
    have hstep2 : (b₂ : ℝ) * (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) * ((Δ : ℝ) + 1) ^ 2 / 3 ≤
        (4 / 27 : ℝ) * (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) *
          ((K_B : ℝ) ^ 2 * ((Δ : ℝ) + 1) ^ 2 / 4) := by
      have hpos : 0 ≤ (((2 * Δ + 1 : ℕ) : ℝ) ^ b₂) * ((Δ : ℝ) + 1) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hKB_sq hpos]
    linarith
  have hgood_ge : (23 / 27 : ℝ) * (Ω.card : ℝ) ≤ (Ω_good.card : ℝ) := by linarith
  have hSpair_ge : (23 / 27 : ℝ) ^ 2 / (K_B : ℝ) * (Ω.card : ℝ) ^ 2 ≤ (S_pair.card : ℝ) := by
    have h1 : ((23 / 27 : ℝ) * (Ω.card : ℝ)) ^ 2 ≤ (K_B : ℝ) * (S_pair.card : ℝ) := by
      calc ((23 / 27 : ℝ) * (Ω.card : ℝ)) ^ 2
          ≤ (Ω_good.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hgood_ge 2
        _ = (∑ ι : Fin K_B, ((J ι).card : ℝ)) ^ 2 := by rw [hsumJ]
        _ ≤ (K_B : ℝ) * ∑ ι : Fin K_B, ((J ι).card : ℝ) ^ 2 := hCS
        _ ≤ (K_B : ℝ) * (S_pair.card : ℝ) := mul_le_mul_of_nonneg_left hSpair_ge_sq hKB_posR.le
    rw [mul_pow] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hKB_posR]
    linarith
  have hdiv_le : (23 / 27 : ℝ) ^ 2 / (4 * Real.sqrt (b₂ : ℝ)) ≤ (23 / 27 : ℝ) ^ 2 / (K_B : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hKB_posR hKB_le
  exact le_trans (mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)) hSpair_ge

/-- Stage-3 `B`-block balanced partition cardinality bound:
for `B ≥ 2`, `Δ ≥ max 1 (B - 1)`, `m₀' = n' / B`, `e_B = n' - B * m₀' < B`,
the set `M_B` of `m : Fin B → ℤ` with `∑ j, m j = n'` and `∀ j, |m j - m₀'| ≤ 2 Δ`
has cardinality `≥ (2 Δ + 1)^{B - 1} / (4 √B)`. -/
private lemma stage3_B_block_card_lower (B n' Δ : ℕ) (hB : 2 ≤ B) (hΔ1 : 1 ≤ Δ)
    (hΔB : B - 1 ≤ Δ) :
    let m₀' : ℤ := (n' / B : ℕ)
    let M_B : Finset (Fin B → ℤ) :=
      (Fintype.piFinset (fun _ : Fin B => Finset.Icc (m₀' - 2 * Δ) (m₀' + 2 * Δ))).filter
        (fun m => ∑ j : Fin B, m j = (n' : ℤ))
    ((2 * Δ + 1 : ℕ) : ℝ) ^ (B - 1) / (4 * Real.sqrt (B : ℝ)) ≤ (M_B.card : ℝ) := by
  intro m₀' M_B
  set e_B : ℤ := (n' : ℤ) - (B : ℤ) * m₀'
  have hdiv_le : (B : ℤ) * m₀' ≤ (n' : ℤ) := by
    dsimp only [m₀']
    have : B * (n' / B) ≤ n' := Nat.mul_div_le n' B
    exact_mod_cast this
  have hdiv_lt : (n' : ℤ) < (B : ℤ) * m₀' + (B : ℤ) := by
    dsimp only [m₀']
    have hB0 : 0 < B := by omega
    have : n' < B * (n' / B) + B := by
      have := Nat.lt_div_mul_add hB0 (a := n')
      rwa [mul_comm] at this
    exact_mod_cast this
  have heB_nonneg : 0 ≤ e_B := by dsimp only [e_B]; omega
  have heB_lt : e_B < (B : ℤ) := by dsimp only [e_B]; omega
  have heB_le_Δ : e_B ≤ (Δ : ℤ) := by omega
  set I : Finset ℤ := Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)
  have hIcard : I.card = 2 * Δ + 1 := by simp only [I, Int.card_Icc]; omega
  by_cases hB2 : B = 2
  · subst hB2
    have hcard_ge : (2 * Δ + 1 : ℕ) ≤ M_B.card := by
      rw [← hIcard]
      refine Finset.card_le_card_of_injOn
        (fun t => fun j : Fin 2 => if j.1 = 0 then m₀' + e_B + t else m₀' - t) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, I, Finset.mem_Icc] at ht
        simp only [Finset.mem_coe, M_B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨fun j => ?_, ?_⟩
        · fin_cases j <;> simp <;> omega
        · rw [Fin.sum_univ_two]; simp; omega
      · intro t₁ _ t₂ _ h
        have h1 := congr_fun h ⟨1, by omega⟩
        simp at h1
        omega
    have hcardR : ((2 * Δ + 1 : ℕ) : ℝ) ≤ (M_B.card : ℝ) := by exact_mod_cast hcard_ge
    have hsqrt2 : (1 : ℝ) ≤ 4 * Real.sqrt (2 : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hdiv : ((2 * Δ + 1 : ℕ) : ℝ) ^ (2 - 1) / (4 * Real.sqrt (2 : ℝ)) ≤
        ((2 * Δ + 1 : ℕ) : ℝ) := by
      rw [show 2 - 1 = 1 by rfl, pow_one]
      exact div_le_self (by positivity) hsqrt2
    exact le_trans hdiv hcardR
  · have hB3 : 3 ≤ B := by omega
    set b₂ : ℕ := (B - 1) / 2
    have hb2_pos : 1 ≤ b₂ := by omega
    set Ω := Fintype.piFinset (fun _ : Fin b₂ => I)
    have hΩcard : Ω.card = (2 * Δ + 1) ^ b₂ := by
      simp [Ω, Fintype.card_piFinset, hIcard]
    set S_pair : Finset ((Fin b₂ → ℤ) × (Fin b₂ → ℤ)) :=
      (Ω ×ˢ Ω).filter (fun p => |(∑ j : Fin b₂, p.1 j) - (∑ j : Fin b₂, p.2 j)| ≤ (Δ : ℤ))
    have hMB_ge_pair :
        (S_pair.card : ℝ) * (if B % 2 = 0 then ((2 * Δ + 1 : ℕ) : ℝ) else 1) ≤ (M_B.card : ℝ) := by
      have hsum_range_blocks : ∀ (f : Fin B → ℤ) (k₁ : ℕ) (hk : 2 * k₁ < B),
          (∑ j : Fin B, f j) =
            (∑ i : Fin k₁, f ⟨i.1, by omega⟩) +
            (∑ i : Fin k₁, f ⟨k₁ + i.1, by omega⟩) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin B => 2 * k₁ ≤ j.1), f j) := by
        intro f k₁ hk
        let A₁ : Finset (Fin B) := Finset.univ.filter (fun j : Fin B => j.1 < k₁)
        let A₂ : Finset (Fin B) := Finset.univ.filter (fun j : Fin B => k₁ ≤ j.1 ∧ j.1 < 2 * k₁)
        let A₃ : Finset (Fin B) := Finset.univ.filter (fun j : Fin B => 2 * k₁ ≤ j.1)
        have hunion : (Finset.univ : Finset (Fin B)) = (A₁ ∪ A₂) ∪ A₃ := by
          ext j; simp only [Finset.mem_univ, Finset.mem_union, A₁, A₂, A₃, Finset.mem_filter,
            true_and, true_iff]; omega
        have hd12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr (fun j h1 h2 => by
          simp only [A₁, A₂, Finset.mem_filter] at h1 h2; omega)
        have hd123 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_left.mpr (fun j h1 h2 => by
          simp only [Finset.mem_union, A₁, A₂, A₃, Finset.mem_filter] at h1 h2; omega)
        have hsum_u : ∑ j : Fin B, f j = (∑ j ∈ A₁, f j) + (∑ j ∈ A₂, f j) + (∑ j ∈ A₃, f j) := by
          conv_lhs => rw [hunion]
          rw [Finset.sum_union hd123, Finset.sum_union hd12]
        rw [hsum_u]
        have hA1 : ∑ j ∈ A₁, f j = ∑ i : Fin k₁, f ⟨i.1, by omega⟩ := by
          refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ h
            have hv : j₁.1 = j₂.1 := by simpa using congr_arg Fin.val h
            exact Fin.ext hv
          · intro i _; exact ⟨⟨i.1, by omega⟩, by simp [A₁, i.2], rfl⟩
          · intro _ _; rfl
        have hA2 : ∑ j ∈ A₂, f j = ∑ i : Fin k₁, f ⟨k₁ + i.1, by omega⟩ := by
          refine Finset.sum_bij (fun j hj => ⟨j.1 - k₁, by
            have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hv : j₁.1 - k₁ = j₂.1 - k₁ := by simpa using congr_arg Fin.val h
            exact Fin.ext (by omega)
          · intro i _
            refine ⟨⟨k₁ + i.1, by omega⟩, by simp [A₂]; omega, ?_⟩
            exact Fin.ext (by simp)
          · intro j hj
            have h1 := (Finset.mem_filter.mp hj).2
            congr 1; exact Fin.ext (by simp; omega)
        rw [hA1, hA2]
      by_cases heven : B % 2 = 0
      · simp only [heven, ↓reduceIte]
        have h2b2 : 2 * b₂ + 2 = B := by omega
        have hBm0 : (B : ℤ) * m₀' = (b₂ : ℤ) * m₀' + (b₂ : ℤ) * m₀' + 2 * m₀' := by
          have : (B : ℤ) = (b₂ : ℤ) + (b₂ : ℤ) + 2 := by exact_mod_cast (by omega : B = b₂ + b₂ + 2)
          rw [this]; ring
        have hnat : S_pair.card * I.card ≤ M_B.card := by
          rw [← Finset.card_product]
          refine Finset.card_le_card_of_injOn
            (fun pt => fun j : Fin B =>
              if h1 : j.1 < b₂ then m₀' + pt.1.1 ⟨j.1, h1⟩
              else if h2 : j.1 < 2 * b₂ then m₀' - pt.1.2 ⟨j.1 - b₂, by omega⟩
              else if j.1 = 2 * b₂ then m₀' + e_B + pt.2
              else m₀' - pt.2 - ((∑ k : Fin b₂, pt.1.1 k) - (∑ k : Fin b₂, pt.1.2 k))) ?_ ?_
          · intro pt hpt
            simp only [Finset.mem_coe, Finset.mem_product, S_pair, Finset.mem_filter, Ω,
              Fintype.mem_piFinset, I, Finset.mem_Icc] at hpt
            obtain ⟨⟨⟨hU, hV⟩, hdiff⟩, ht⟩ := hpt
            simp only [Finset.mem_coe, M_B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
            refine ⟨fun j => ?_, ?_⟩
            · split_ifs with h1 h2 h3
              · have := hU ⟨j.1, h1⟩; omega
              · have := hV ⟨j.1 - b₂, by omega⟩; omega
              · omega
              · rw [abs_le] at hdiff; omega
            · rw [hsum_range_blocks _ b₂ (by omega)]
              have hS1 : (∑ i : Fin b₂,
                  if h1 : (⟨i.1, by omega⟩ : Fin B).1 < b₂ then m₀' + pt.1.1 ⟨i.1, h1⟩
                  else if h2 : i.1 < 2 * b₂ then m₀' - pt.1.2 ⟨i.1 - b₂, by omega⟩
                  else if i.1 = 2 * b₂ then m₀' + e_B + pt.2
                  else m₀' - pt.2 - ((∑ k : Fin b₂, pt.1.1 k) - (∑ k : Fin b₂, pt.1.2 k))) =
                  ∑ i : Fin b₂, (m₀' + pt.1.1 i) :=
                Finset.sum_congr rfl (fun i _ => by simp [i.2])
              have hS2 : (∑ i : Fin b₂,
                  if h1 : (⟨b₂ + i.1, by omega⟩ : Fin B).1 < b₂ then m₀' + pt.1.1 ⟨b₂ + i.1, h1⟩
                  else if h2 : b₂ + i.1 < 2 * b₂ then m₀' - pt.1.2 ⟨b₂ + i.1 - b₂, by omega⟩
                  else if b₂ + i.1 = 2 * b₂ then m₀' + e_B + pt.2
                  else m₀' - pt.2 - ((∑ k : Fin b₂, pt.1.1 k) - (∑ k : Fin b₂, pt.1.2 k))) =
                  ∑ i : Fin b₂, (m₀' - pt.1.2 i) :=
                Finset.sum_congr rfl (fun i _ => by
                  have h1 : ¬ (b₂ + i.1 < b₂) := by omega
                  have h2 : b₂ + i.1 < 2 * b₂ := by omega
                  simp only [h1, h2, ↓reduceDIte]
                  have hfin : (⟨b₂ + i.1 - b₂, by omega⟩ : Fin b₂) = i := Fin.ext (by simp)
                  rw [hfin])
              have hA3_eq : Finset.univ.filter (fun j : Fin B => 2 * b₂ ≤ j.1) =
                  {⟨2 * b₂, by omega⟩, ⟨2 * b₂ + 1, by omega⟩} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff]; omega
              have hne : (⟨2 * b₂, by omega⟩ : Fin B) ≠ ⟨2 * b₂ + 1, by omega⟩ := by
                simp [Fin.ext_iff]
              rw [hS1, hS2, hA3_eq, Finset.sum_pair hne]
              simp only [show ¬ (2 * b₂ < b₂) by omega, show ¬ (2 * b₂ < 2 * b₂) by omega,
                show ¬ (2 * b₂ + 1 < b₂) by omega, show ¬ (2 * b₂ + 1 < 2 * b₂) by omega,
                show ¬ (2 * b₂ + 1 = 2 * b₂) by omega, ↓reduceDIte, ↓reduceIte]
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [e_B]; linarith
          · intro pt₁ _ pt₂ _ h
            ext1
            · ext1
              · ext k
                have hk := congr_fun h ⟨k.1, by omega⟩
                simp only [k.2, ↓reduceDIte] at hk
                have hfin : (⟨k.1, k.2⟩ : Fin b₂) = k := Fin.eta k k.2
                rw [hfin] at hk; omega
              · ext k
                have hk := congr_fun h ⟨b₂ + k.1, by omega⟩
                have h1 : ¬ (b₂ + k.1 < b₂) := by omega
                have h2 : b₂ + k.1 < 2 * b₂ := by omega
                simp only [h1, h2, ↓reduceDIte] at hk
                have hfin : (⟨b₂ + k.1 - b₂, by omega⟩ : Fin b₂) = k := Fin.ext (by simp)
                rw [hfin] at hk; omega
            · have hk := congr_fun h ⟨2 * b₂, by omega⟩
              have h1 : ¬ (2 * b₂ < b₂) := by omega
              have h2 : ¬ (2 * b₂ < 2 * b₂) := by omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hk; omega
        rw [hIcard] at hnat
        exact_mod_cast hnat
      · simp only [heven, ↓reduceIte, mul_one]
        have h2b2 : 2 * b₂ + 1 = B := by omega
        have hBm0 : (B : ℤ) * m₀' = (b₂ : ℤ) * m₀' + (b₂ : ℤ) * m₀' + m₀' := by
          have : (B : ℤ) = (b₂ : ℤ) + (b₂ : ℤ) + 1 := by exact_mod_cast (by omega : B = b₂ + b₂ + 1)
          rw [this]; ring
        have hnat : S_pair.card ≤ M_B.card := by
          refine Finset.card_le_card_of_injOn
            (fun p => fun j : Fin B =>
              if h1 : j.1 < b₂ then m₀' + p.1 ⟨j.1, h1⟩
              else if h2 : j.1 < 2 * b₂ then m₀' - p.2 ⟨j.1 - b₂, by omega⟩
              else m₀' + e_B - ((∑ k : Fin b₂, p.1 k) - (∑ k : Fin b₂, p.2 k))) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, S_pair, Finset.mem_filter, Finset.mem_product, Ω,
              Fintype.mem_piFinset, I, Finset.mem_Icc] at hp
            obtain ⟨⟨hU, hV⟩, hdiff⟩ := hp
            simp only [Finset.mem_coe, M_B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
            refine ⟨fun j => ?_, ?_⟩
            · split_ifs with h1 h2
              · have := hU ⟨j.1, h1⟩; omega
              · have := hV ⟨j.1 - b₂, by omega⟩; omega
              · rw [abs_le] at hdiff; omega
            · rw [hsum_range_blocks _ b₂ (by omega)]
              have hS1 : (∑ i : Fin b₂,
                  if h1 : (⟨i.1, by omega⟩ : Fin B).1 < b₂ then m₀' + p.1 ⟨i.1, h1⟩
                  else if h2 : i.1 < 2 * b₂ then m₀' - p.2 ⟨i.1 - b₂, by omega⟩
                  else m₀' + e_B - ((∑ k : Fin b₂, p.1 k) - (∑ k : Fin b₂, p.2 k))) =
                  ∑ i : Fin b₂, (m₀' + p.1 i) :=
                Finset.sum_congr rfl (fun i _ => by simp [i.2])
              have hS2 : (∑ i : Fin b₂,
                  if h1 : (⟨b₂ + i.1, by omega⟩ : Fin B).1 < b₂ then m₀' + p.1 ⟨b₂ + i.1, h1⟩
                  else if h2 : b₂ + i.1 < 2 * b₂ then m₀' - p.2 ⟨b₂ + i.1 - b₂, by omega⟩
                  else m₀' + e_B - ((∑ k : Fin b₂, p.1 k) - (∑ k : Fin b₂, p.2 k))) =
                  ∑ i : Fin b₂, (m₀' - p.2 i) :=
                Finset.sum_congr rfl (fun i _ => by
                  have h1 : ¬ (b₂ + i.1 < b₂) := by omega
                  have h2 : b₂ + i.1 < 2 * b₂ := by omega
                  simp only [h1, h2, ↓reduceDIte]
                  have hfin : (⟨b₂ + i.1 - b₂, by omega⟩ : Fin b₂) = i := Fin.ext (by simp)
                  rw [hfin])
              have hA3_eq : Finset.univ.filter (fun j : Fin B => 2 * b₂ ≤ j.1) =
                  {⟨2 * b₂, by omega⟩} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, Fin.ext_iff]; omega
              rw [hS1, hS2, hA3_eq, Finset.sum_singleton]
              simp only [show ¬ (2 * b₂ < b₂) by omega, show ¬ (2 * b₂ < 2 * b₂) by omega,
                ↓reduceDIte]
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [e_B]; linarith
          · intro p₁ _ p₂ _ h
            ext1
            · ext k
              have hk := congr_fun h ⟨k.1, by omega⟩
              simp only [k.2, ↓reduceDIte] at hk
              have hfin : (⟨k.1, k.2⟩ : Fin b₂) = k := Fin.eta k k.2
              rw [hfin] at hk; omega
            · ext k
              have hk := congr_fun h ⟨b₂ + k.1, by omega⟩
              have h1 : ¬ (b₂ + k.1 < b₂) := by omega
              have h2 : b₂ + k.1 < 2 * b₂ := by omega
              simp only [h1, h2, ↓reduceDIte] at hk
              have hfin : (⟨b₂ + k.1 - b₂, by omega⟩ : Fin b₂) = k := Fin.ext (by simp)
              rw [hfin] at hk; omega
        exact_mod_cast hnat
    have hSpair_ge := stage3_S_pair_card_lower b₂ Δ hb2_pos hΔ1
    have hcoef_ge : 1 / (4 * Real.sqrt (B : ℝ)) ≤ (23 / 27 : ℝ) ^ 2 / (4 * Real.sqrt (b₂ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2b2_le : 2 * (b₂ : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 2 * b₂ ≤ B)
      have hsqrt_le : Real.sqrt 2 * Real.sqrt (b₂ : ℝ) ≤ Real.sqrt (B : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt h2b2_le
      have h3 : (1 : ℝ) ≤ Real.sqrt 2 * (23 / 27 : ℝ) ^ 2 := by
        have : (1 : ℝ) / (23 / 27 : ℝ) ^ 2 ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hpos : (0 : ℝ) < (23 / 27 : ℝ) ^ 2 := by norm_num
        rwa [div_le_iff₀ hpos] at this
      have h4 : 4 * Real.sqrt (b₂ : ℝ) ≤ (4 * Real.sqrt (b₂ : ℝ)) * (Real.sqrt 2 * (23 / 27 : ℝ) ^ 2) :=
        le_mul_of_one_le_right (by positivity) h3
      nlinarith
    have hΩsq : (Ω.card : ℝ) ^ 2 * (if B % 2 = 0 then ((2 * Δ + 1 : ℕ) : ℝ) else 1) =
        ((2 * Δ + 1 : ℕ) : ℝ) ^ (B - 1) := by
      have hΩR : (Ω.card : ℝ) = ((2 * Δ + 1 : ℕ) : ℝ) ^ b₂ := by exact_mod_cast hΩcard
      rw [hΩR, ← pow_mul, mul_comm b₂ 2]
      by_cases heven : B % 2 = 0
      · simp only [heven, ↓reduceIte, ← pow_succ]; congr 1; omega
      · simp only [heven, ↓reduceIte, mul_one]; congr 1; omega
    have hfac_nonneg : 0 ≤ (if B % 2 = 0 then ((2 * Δ + 1 : ℕ) : ℝ) else 1) := by
      split_ifs <;> positivity
    calc ((2 * Δ + 1 : ℕ) : ℝ) ^ (B - 1) / (4 * Real.sqrt (B : ℝ))
        = (1 / (4 * Real.sqrt (B : ℝ))) *
            ((Ω.card : ℝ) ^ 2 * (if B % 2 = 0 then ((2 * Δ + 1 : ℕ) : ℝ) else 1)) := by
          rw [hΩsq]; ring
      _ ≤ ((23 / 27 : ℝ) ^ 2 / (4 * Real.sqrt (b₂ : ℝ))) *
            ((Ω.card : ℝ) ^ 2 * (if B % 2 = 0 then ((2 * Δ + 1 : ℕ) : ℝ) else 1)) :=
          mul_le_mul_of_nonneg_right hcoef_ge (mul_nonneg (sq_nonneg _) hfac_nonneg)
      _ = ((23 / 27 : ℝ) ^ 2 / (4 * Real.sqrt (b₂ : ℝ)) * (Ω.card : ℝ) ^ 2) *
            (if B % 2 = 0 then ((2 * Δ + 1 : ℕ) : ℝ) else 1) := by ring
      _ ≤ (S_pair.card : ℝ) * (if B % 2 = 0 then ((2 * Δ + 1 : ℕ) : ℝ) else 1) :=
          mul_le_mul_of_nonneg_right hSpair_ge hfac_nonneg
      _ ≤ (M_B.card : ℝ) := hMB_ge_pair

/-! ## Layer 5: Poisson Moments, Non-Homogeneous Branching Toolkit & Lemma 7.3a(2)–(3) -/

private lemma poisProb_hasSum_one (lam : ℝ) : HasSum (poisProb lam) 1 := by
  have hexp : HasSum (fun k : ℕ => lam ^ k / (k.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ]
    simp [NormedSpace.expSeries_div_hasSum_exp]
  have hmul := hexp.mul_left (Real.exp (-lam))
  have h1 : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at hmul
  refine hmul.congr_fun (fun k => ?_)
  unfold poisProb; ring

private lemma poisProb_hasSum_mean (lam : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * poisProb lam k) lam := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h1 := (poisProb_hasSum_one lam).mul_left lam
  rw [mul_one] at h1
  refine h1.congr_fun (fun k => ?_)
  unfold poisProb
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hfk]

private lemma poisProb_hasSum_sq (lam : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * poisProb lam k) (lam ^ 2 + lam) := by
  have hfall : HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * poisProb lam k) (lam ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_mul, sub_self, mul_zero, add_zero, sub_zero]
    have h1 := (poisProb_hasSum_one lam).mul_left (lam ^ 2)
    rw [mul_one] at h1
    refine h1.congr_fun (fun k => ?_)
    unfold poisProb
    rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk1, hk2, hfk]
    ring
  have hadd := hfall.add (poisProb_hasSum_mean lam)
  refine hadd.congr_fun (fun k => ?_)
  ring

private lemma poisProb_hasSum_pow (lam r : ℝ) :
    HasSum (fun k : ℕ => poisProb lam k * r ^ k) (Real.exp (lam * (r - 1))) := by
  have h1 := (poisProb_hasSum_one (lam * r)).mul_left (Real.exp (lam * (r - 1)))
  rw [mul_one] at h1
  refine h1.congr_fun (fun k => ?_)
  unfold poisProb
  rw [mul_pow]
  have hexp : Real.exp (lam * (r - 1)) * Real.exp (-(lam * r)) = Real.exp (-lam) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) * r ^ k
      = (Real.exp (lam * (r - 1)) * Real.exp (-(lam * r))) * lam ^ k / (k.factorial : ℝ) * r ^ k := by
          rw [hexp]
    _ = Real.exp (lam * (r - 1)) * (Real.exp (-(lam * r)) * (lam ^ k * r ^ k) / (k.factorial : ℝ)) := by
          ring

private lemma poisProb_hasSum_quad (lam a b c : ℝ) :
    HasSum (fun k : ℕ => poisProb lam k * (a + b * (k : ℝ) + c * (k : ℝ) ^ 2))
      (a + b * lam + c * (lam ^ 2 + lam)) := by
  have h1 := (poisProb_hasSum_one lam).mul_left a
  have h2 := (poisProb_hasSum_mean lam).mul_left b
  have h3 := (poisProb_hasSum_sq lam).mul_left c
  rw [mul_one] at h1
  refine ((h1.add h2).add h3).congr_fun (fun k => ?_)
  ring

/-- Non-homogeneous Poisson branching trajectory probability with step multipliers `u : ℕ → ℝ`. -/
private noncomputable def nhTrajProb (u : ℕ → ℝ) : (j k₀ t : ℕ) → (Fin t → ℕ) → ℝ
  | _, _, 0, _ => 1
  | j, k₀, t + 1, w =>
      poisProb (u j * (k₀ : ℝ)) (w 0) * nhTrajProb u (j + 1) (w 0) t (fun i => w i.succ)

private lemma nhTrajProb_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) :
    ∀ (j k₀ t : ℕ) (w : Fin t → ℕ), 0 ≤ nhTrajProb u j k₀ t w
  | _, _, 0, _ => zero_le_one
  | j, k₀, t + 1, w =>
      mul_nonneg (poisProb_nonneg (mul_nonneg (hu j) (Nat.cast_nonneg k₀)) (w 0))
        (nhTrajProb_nonneg hu (j + 1) (w 0) t (fun i => w i.succ))

private lemma nhTrajProb_const_eq_gwTrajProb (lam : ℝ) :
    ∀ (j k₀ t : ℕ) (w : Fin t → ℕ),
      nhTrajProb (fun _ => lam) j k₀ t w = gwTrajProb lam k₀ (List.ofFn w)
  | _, _, 0, _ => by simp [nhTrajProb, gwTrajProb]
  | j, k₀, t + 1, w => by
      simp only [nhTrajProb, List.ofFn_succ, gwTrajProb]
      rw [nhTrajProb_const_eq_gwTrajProb lam (j + 1) (w 0) t (fun i => w i.succ)]

/-- Iterated expectation under the non-homogeneous Poisson branching chain with multipliers `u`. -/
private noncomputable def nhExpect (u : ℕ → ℝ) : (j k₀ t : ℕ) → ((Fin t → ℕ) → ℝ) → ℝ
  | _, _, 0, f => f Fin.elim0
  | j, k₀, t + 1, f =>
      ∑' k₁ : ℕ, poisProb (u j * (k₀ : ℝ)) k₁ *
        nhExpect u (j + 1) k₁ t (fun rest => f (Fin.cons k₁ rest))

/-- Inductive summability certificate for `nhExpect`. -/
private def nhSummable (u : ℕ → ℝ) : (j k₀ t : ℕ) → ((Fin t → ℕ) → ℝ) → Prop
  | _, _, 0, _ => True
  | j, k₀, t + 1, f =>
      (∀ k₁ : ℕ, nhSummable u (j + 1) k₁ t (fun rest => f (Fin.cons k₁ rest))) ∧
      Summable (fun k₁ : ℕ => poisProb (u j * (k₀ : ℝ)) k₁ *
        nhExpect u (j + 1) k₁ t (fun rest => f (Fin.cons k₁ rest)))

private lemma nhExpect_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) :
    ∀ (j k₀ t : ℕ) (f : (Fin t → ℕ) → ℝ), (∀ w, 0 ≤ f w) → 0 ≤ nhExpect u j k₀ t f
  | _, _, 0, f, hf => hf Fin.elim0
  | j, k₀, t + 1, f, hf => by
      simp only [nhExpect]
      exact tsum_nonneg (fun k₁ =>
        mul_nonneg (poisProb_nonneg (mul_nonneg (hu j) (Nat.cast_nonneg k₀)) k₁)
          (nhExpect_nonneg hu (j + 1) k₁ t _ (fun rest => hf (Fin.cons k₁ rest))))

private lemma nhExpect_congr {u : ℕ → ℝ} :
    ∀ (j k₀ t : ℕ) {f g : (Fin t → ℕ) → ℝ}, (∀ w, f w = g w) →
      nhExpect u j k₀ t f = nhExpect u j k₀ t g
  | _, _, 0, _, _, h => h Fin.elim0
  | j, k₀, t + 1, _, _, h => by
      simp only [nhExpect]
      congr 1; ext k₁; congr 1
      exact nhExpect_congr (j + 1) k₁ t (fun rest => h (Fin.cons k₁ rest))

private lemma nhSummable_congr {u : ℕ → ℝ} :
    ∀ (j k₀ t : ℕ) {f g : (Fin t → ℕ) → ℝ}, (∀ w, f w = g w) →
      nhSummable u j k₀ t f → nhSummable u j k₀ t g
  | _, _, 0, _, _, _, _ => trivial
  | j, k₀, t + 1, _, _, h, ⟨h1, h2⟩ => by
      refine ⟨fun k₁ => nhSummable_congr (j + 1) k₁ t (fun rest => h (Fin.cons k₁ rest)) (h1 k₁), ?_⟩
      refine h2.congr (fun k₁ => ?_)
      congr 1
      exact nhExpect_congr (j + 1) k₁ t (fun rest => h (Fin.cons k₁ rest))

private lemma nhExpect_mono {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) :
    ∀ (j k₀ t : ℕ) {f g : (Fin t → ℕ) → ℝ},
      (∀ w, f w ≤ g w) → nhSummable u j k₀ t f → nhSummable u j k₀ t g →
      nhExpect u j k₀ t f ≤ nhExpect u j k₀ t g
  | _, _, 0, _, _, hfg, _, _ => hfg Fin.elim0
  | j, k₀, t + 1, _, _, hfg, ⟨hf1, hf2⟩, ⟨hg1, hg2⟩ => by
      simp only [nhExpect]
      exact Summable.tsum_le_tsum (fun k₁ =>
        mul_le_mul_of_nonneg_left
          (nhExpect_mono hu (j + 1) k₁ t (fun rest => hfg (Fin.cons k₁ rest)) (hf1 k₁) (hg1 k₁))
          (poisProb_nonneg (mul_nonneg (hu j) (Nat.cast_nonneg k₀)) k₁)) hf2 hg2

private lemma nhSummable_of_nonneg_le {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) :
    ∀ (j k₀ t : ℕ) {f g : (Fin t → ℕ) → ℝ},
      (∀ w, 0 ≤ f w) → (∀ w, f w ≤ g w) → nhSummable u j k₀ t g →
      nhSummable u j k₀ t f
  | _, _, 0, _, _, _, _, _ => trivial
  | j, k₀, t + 1, f, _, hf0, hfg, ⟨hg1, hg2⟩ => by
      have hf1 : ∀ k₁, nhSummable u (j + 1) k₁ t (fun rest => f (Fin.cons k₁ rest)) :=
        fun k₁ => nhSummable_of_nonneg_le hu (j + 1) k₁ t
          (fun rest => hf0 (Fin.cons k₁ rest)) (fun rest => hfg (Fin.cons k₁ rest)) (hg1 k₁)
      refine ⟨hf1, Summable.of_nonneg_of_le (fun k₁ =>
        mul_nonneg (poisProb_nonneg (mul_nonneg (hu j) (Nat.cast_nonneg k₀)) k₁)
          (nhExpect_nonneg hu (j + 1) k₁ t _ (fun rest => hf0 (Fin.cons k₁ rest))))
        (fun k₁ => mul_le_mul_of_nonneg_left
          (nhExpect_mono hu (j + 1) k₁ t (fun rest => hfg (Fin.cons k₁ rest)) (hf1 k₁) (hg1 k₁))
          (poisProb_nonneg (mul_nonneg (hu j) (Nat.cast_nonneg k₀)) k₁)) hg2⟩

private lemma nhExpect_add {u : ℕ → ℝ} :
    ∀ (j k₀ t : ℕ) {f g : (Fin t → ℕ) → ℝ},
      nhSummable u j k₀ t f → nhSummable u j k₀ t g →
      nhSummable u j k₀ t (fun w => f w + g w) ∧
      nhExpect u j k₀ t (fun w => f w + g w) = nhExpect u j k₀ t f + nhExpect u j k₀ t g
  | _, _, 0, _, _, _, _ => ⟨trivial, rfl⟩
  | j, k₀, t + 1, f, g, ⟨hf1, hf2⟩, ⟨hg1, hg2⟩ => by
      have hrec := fun k₁ => nhExpect_add (j + 1) k₁ t (hf1 k₁) (hg1 k₁)
      have hterm : ∀ k₁,
          poisProb (u j * (k₀ : ℝ)) k₁ *
            nhExpect u (j + 1) k₁ t (fun rest => f (Fin.cons k₁ rest) + g (Fin.cons k₁ rest)) =
          poisProb (u j * (k₀ : ℝ)) k₁ * nhExpect u (j + 1) k₁ t (fun rest => f (Fin.cons k₁ rest)) +
          poisProb (u j * (k₀ : ℝ)) k₁ * nhExpect u (j + 1) k₁ t (fun rest => g (Fin.cons k₁ rest)) := by
        intro k₁; rw [(hrec k₁).2, mul_add]
      refine ⟨⟨fun k₁ => (hrec k₁).1, (hf2.add hg2).congr (fun k₁ => (hterm k₁).symm)⟩, ?_⟩
      simp only [nhExpect, hterm]
      exact hf2.tsum_add hg2

private lemma nhExpect_const_mul {u : ℕ → ℝ} (c : ℝ) :
    ∀ (j k₀ t : ℕ) {f : (Fin t → ℕ) → ℝ},
      nhSummable u j k₀ t f →
      nhSummable u j k₀ t (fun w => c * f w) ∧
      nhExpect u j k₀ t (fun w => c * f w) = c * nhExpect u j k₀ t f
  | _, _, 0, _, _ => ⟨trivial, rfl⟩
  | j, k₀, t + 1, f, ⟨hf1, hf2⟩ => by
      have hrec := fun k₁ => nhExpect_const_mul c (j + 1) k₁ t (hf1 k₁)
      have hterm : ∀ k₁,
          poisProb (u j * (k₀ : ℝ)) k₁ *
            nhExpect u (j + 1) k₁ t (fun rest => c * f (Fin.cons k₁ rest)) =
          c * (poisProb (u j * (k₀ : ℝ)) k₁ *
            nhExpect u (j + 1) k₁ t (fun rest => f (Fin.cons k₁ rest))) := by
        intro k₁; rw [(hrec k₁).2]; ring
      refine ⟨⟨fun k₁ => (hrec k₁).1, (hf2.mul_left c).congr (fun k₁ => (hterm k₁).symm)⟩, ?_⟩
      simp only [nhExpect, hterm, tsum_mul_left]

private lemma nhExpect_sub {u : ℕ → ℝ} {j k₀ t : ℕ} {f g : (Fin t → ℕ) → ℝ}
    (hf : nhSummable u j k₀ t f) (hg : nhSummable u j k₀ t g) :
    nhSummable u j k₀ t (fun w => f w - g w) ∧
    nhExpect u j k₀ t (fun w => f w - g w) = nhExpect u j k₀ t f - nhExpect u j k₀ t g := by
  have hneg := nhExpect_const_mul (-1 : ℝ) j k₀ t hg
  have hadd := nhExpect_add j k₀ t hf hneg.1
  have heq : ∀ w, f w + (-1 : ℝ) * g w = f w - g w := fun w => by ring
  refine ⟨nhSummable_congr j k₀ t heq hadd.1, ?_⟩
  rw [← nhExpect_congr j k₀ t heq, hadd.2, hneg.2]; ring

private lemma nhExpect_const {u : ℕ → ℝ} (c : ℝ) :
    ∀ (j k₀ t : ℕ),
      nhSummable u j k₀ t (fun _ => c) ∧ nhExpect u j k₀ t (fun _ => c) = c
  | _, _, 0 => ⟨trivial, rfl⟩
  | j, k₀, t + 1 => by
      have hrec := fun k₁ => nhExpect_const (u := u) c (j + 1) k₁ t
      have hsum : HasSum (fun k₁ => poisProb (u j * (k₀ : ℝ)) k₁ * c) c := by
        simpa [mul_one] using (poisProb_hasSum_one (u j * (k₀ : ℝ))).mul_right c
      refine ⟨⟨fun k₁ => (hrec k₁).1, ?_⟩, ?_⟩
      · exact hsum.summable.congr (fun k₁ => by rw [(hrec k₁).2])
      · simp only [nhExpect, fun k₁ => (hrec k₁).2]
        exact hsum.tsum_eq

private lemma nhExpect_finset_indicator {u : ℕ → ℝ} :
    ∀ (j k₀ t : ℕ) (S : Finset (Fin t → ℕ)) (f : (Fin t → ℕ) → ℝ),
      nhSummable u j k₀ t (fun w => if w ∈ S then f w else 0) ∧
      nhExpect u j k₀ t (fun w => if w ∈ S then f w else 0) =
        ∑ w ∈ S, nhTrajProb u j k₀ t w * f w
  | _, _, 0, S, f => by
      refine ⟨trivial, ?_⟩
      simp only [nhExpect, nhTrajProb, one_mul]
      by_cases h : Fin.elim0 ∈ S
      · have hS : S = {Fin.elim0} := by
          ext w; simp only [Finset.mem_singleton]
          have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
          subst hw; simp [h]
        rw [hS]; simp
      · have hS : S = ∅ := by
          ext w; simp only [Finset.notMem_empty, iff_false]
          have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
          subst hw; exact h
        rw [hS]; simp
  | j, k₀, t + 1, S, f => by
      let K : Finset ℕ := S.image (fun w => w 0)
      let slice : ℕ → Finset (Fin t → ℕ) := fun k₁ =>
        (S.filter (fun w => w 0 = k₁)).image (fun w i => w i.succ)
      have hmem_slice : ∀ k₁ (rest : Fin t → ℕ),
          Fin.cons k₁ rest ∈ S ↔ rest ∈ slice k₁ := by
        intro k₁ rest
        simp only [slice, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro h
          exact ⟨Fin.cons k₁ rest, ⟨h, by simp⟩, by ext i; simp⟩
        · rintro ⟨w, ⟨hwS, hw0⟩, hrest⟩
          have heq : Fin.cons k₁ rest = w := by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [hw0]
            · intro i'; simp [← hrest]
          rwa [heq]
      have hrec : ∀ k₁,
          nhSummable u (j + 1) k₁ t (fun rest => if Fin.cons k₁ rest ∈ S then f (Fin.cons k₁ rest) else 0) ∧
          nhExpect u (j + 1) k₁ t (fun rest => if Fin.cons k₁ rest ∈ S then f (Fin.cons k₁ rest) else 0) =
            ∑ rest ∈ slice k₁, nhTrajProb u (j + 1) k₁ t rest * f (Fin.cons k₁ rest) := by
        intro k₁
        have h := nhExpect_finset_indicator (u := u) (j + 1) k₁ t (slice k₁) (fun rest => f (Fin.cons k₁ rest))
        have hcongr : ∀ rest,
            (if rest ∈ slice k₁ then f (Fin.cons k₁ rest) else 0) =
            (if Fin.cons k₁ rest ∈ S then f (Fin.cons k₁ rest) else 0) :=
          fun rest => by simp [hmem_slice]
        exact ⟨nhSummable_congr (j + 1) k₁ t hcongr h.1, by rw [← nhExpect_congr (j + 1) k₁ t hcongr, h.2]⟩
      have hzero : ∀ k₁ ∉ K,
          poisProb (u j * (k₀ : ℝ)) k₁ *
            nhExpect u (j + 1) k₁ t (fun rest => if Fin.cons k₁ rest ∈ S then f (Fin.cons k₁ rest) else 0) = 0 := by
        intro k₁ hk₁
        rw [(hrec k₁).2]
        have hempty : slice k₁ = ∅ := by
          ext rest; simp only [Finset.notMem_empty, iff_false, ← hmem_slice]
          intro hmem
          exact hk₁ (Finset.mem_image.mpr ⟨Fin.cons k₁ rest, hmem, by simp⟩)
        rw [hempty, Finset.sum_empty, mul_zero]
      refine ⟨⟨fun k₁ => (hrec k₁).1, summable_of_ne_finset_zero hzero⟩, ?_⟩
      simp only [nhExpect]
      rw [tsum_eq_sum hzero]
      have hslice_sum : ∀ k₁ ∈ K,
          poisProb (u j * (k₀ : ℝ)) k₁ *
            nhExpect u (j + 1) k₁ t (fun rest => if Fin.cons k₁ rest ∈ S then f (Fin.cons k₁ rest) else 0) =
          ∑ w ∈ S.filter (fun w => w 0 = k₁), nhTrajProb u j k₀ (t + 1) w * f w := by
        intro k₁ _
        rw [(hrec k₁).2, Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun w _ => fun i : Fin t => w i.succ) ?_ ?_ ?_ ?_
        · intro w hw
          simp only [slice, Finset.mem_image]
          exact ⟨w, hw, rfl⟩
        · intro w₁ hw₁ w₂ hw₂ heq
          have h01 := (Finset.mem_filter.mp hw₁).2
          have h02 := (Finset.mem_filter.mp hw₂).2
          ext i; refine Fin.cases ?_ ?_ i
          · exact h01.trans h02.symm
          · intro i'; exact congr_fun heq i'
        · intro rest hrest
          simp only [slice, Finset.mem_image] at hrest
          rcases hrest with ⟨w, hw, rfl⟩
          exact ⟨w, hw, rfl⟩
        · intro w hw
          have hw0 : w 0 = k₁ := (Finset.mem_filter.mp hw).2
          have hcons : Fin.cons k₁ (fun i : Fin t => w i.succ) = w := by
            ext i; refine Fin.cases (by simp [hw0]) (fun i' => by simp) i
          simp only [nhTrajProb, hw0, hcons, mul_assoc]
      rw [Finset.sum_congr rfl hslice_sum]
      exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem _ hw) _

/-- Last generation value `W_t` of a `t`-step trajectory starting from `k₀`. -/
def lastVal (k₀ : ℕ) : ∀ {t : ℕ}, (Fin t → ℕ) → ℕ
  | 0, _ => k₀
  | t + 1, w => w (Fin.last t)

private lemma lastVal_cons (k₀ k₁ : ℕ) :
    ∀ {t : ℕ} (rest : Fin t → ℕ), lastVal k₀ (Fin.cons k₁ rest) = lastVal k₁ rest
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Cumulative pre-last population `S_t = k₀ + ∑_{i < t - 1} w_i` (with `S_0 = 0`, `S_1 = k₀`). -/
def sumPre (k₀ : ℕ) : ∀ {t : ℕ}, (Fin t → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, w => k₀ + sumPre (w 0) (fun i => w i.succ)

private lemma sumPre_cons (k₀ k₁ : ℕ) {t : ℕ} (rest : Fin t → ℕ) :
    sumPre k₀ (Fin.cons k₁ rest) = k₀ + sumPre k₁ rest := rfl

private lemma gw_extinct_prob {lam : ℝ} (hlam : 0 < lam) :
    ∀ (j k₀ t : ℕ),
      nhSummable (fun _ => lam) j k₀ t (fun w => if lastVal k₀ w = 0 then (1 : ℝ) else 0) ∧
      nhExpect (fun _ => lam) j k₀ t (fun w => if lastVal k₀ w = 0 then (1 : ℝ) else 0) =
        (1 - gwSurvProb lam t) ^ k₀
  | _, k₀, 0 => by
      refine ⟨trivial, ?_⟩
      simp only [nhExpect, lastVal, gwSurvProb, sub_self]
      cases k₀ <;> simp
  | j, k₀, t + 1 => by
      have hrec := fun k₁ => gw_extinct_prob hlam (j + 1) k₁ t
      have hsum := poisProb_hasSum_pow (lam * (k₀ : ℝ)) (1 - gwSurvProb lam t)
      have hexp : Real.exp (lam * (k₀ : ℝ) * ((1 - gwSurvProb lam t) - 1)) =
          (1 - gwSurvProb lam (t + 1)) ^ k₀ := by
        simp only [gwSurvProb, sub_sub_cancel]
        rw [show lam * (k₀ : ℝ) * (1 - gwSurvProb lam t - 1) = (k₀ : ℕ) * (-lam * gwSurvProb lam t) by ring]
        rw [Real.exp_nat_mul]
      rw [hexp] at hsum
      have hcongr : ∀ k₁ : ℕ,
          nhSummable (fun _ => lam) (j + 1) k₁ t (fun rest => if lastVal k₀ (Fin.cons k₁ rest) = 0 then (1 : ℝ) else 0) ∧
          nhExpect (fun _ => lam) (j + 1) k₁ t (fun rest => if lastVal k₀ (Fin.cons k₁ rest) = 0 then (1 : ℝ) else 0) =
            (1 - gwSurvProb lam t) ^ k₁ := by
        intro k₁
        have heq : ∀ rest : Fin t → ℕ,
            (if lastVal k₁ rest = 0 then (1 : ℝ) else 0) =
            (if lastVal k₀ (Fin.cons k₁ rest) = 0 then (1 : ℝ) else 0) :=
          fun rest => by rw [lastVal_cons]
        exact ⟨nhSummable_congr (j + 1) k₁ t heq (hrec k₁).1,
          by rw [← nhExpect_congr (j + 1) k₁ t heq, (hrec k₁).2]⟩
      refine ⟨⟨fun k₁ => (hcongr k₁).1, hsum.summable.congr (fun k₁ => by rw [(hcongr k₁).2])⟩, ?_⟩
      simp only [nhExpect, fun k₁ => (hcongr k₁).2]
      exact hsum.tsum_eq

private lemma gw_surv_prob_eq {lam : ℝ} (hlam : 0 < lam) (j k₀ t : ℕ) :
    nhSummable (fun _ => lam) j k₀ t (fun w => if 0 < lastVal k₀ w then (1 : ℝ) else 0) ∧
    nhExpect (fun _ => lam) j k₀ t (fun w => if 0 < lastVal k₀ w then (1 : ℝ) else 0) =
      1 - (1 - gwSurvProb lam t) ^ k₀ := by
  have h1 := nhExpect_const (u := fun _ => lam) (1 : ℝ) j k₀ t
  have h0 := gw_extinct_prob hlam j k₀ t
  have hsub := nhExpect_sub h1.1 h0.1
  have heq : ∀ w : Fin t → ℕ,
      (1 : ℝ) - (if lastVal k₀ w = 0 then (1 : ℝ) else 0) =
      (if 0 < lastVal k₀ w then (1 : ℝ) else 0) := by
    intro w
    rcases Nat.eq_zero_or_pos (lastVal k₀ w) with hz | hp
    · simp [hz]
    · simp [hp.ne', hp]
  refine ⟨nhSummable_congr j k₀ t heq hsub.1, ?_⟩
  rw [← nhExpect_congr j k₀ t heq, hsub.2, h1.2, h0.2]

private lemma gw_last_mean (lam : ℝ) :
    ∀ (j k₀ t : ℕ),
      nhSummable (fun _ => lam) j k₀ t (fun w => (lastVal k₀ w : ℝ)) ∧
      nhExpect (fun _ => lam) j k₀ t (fun w => (lastVal k₀ w : ℝ)) = (k₀ : ℝ) * lam ^ t
  | _, k₀, 0 => ⟨trivial, by simp [nhExpect, lastVal]⟩
  | j, k₀, t + 1 => by
      have hrec := fun k₁ => gw_last_mean lam (j + 1) k₁ t
      have hsum := (poisProb_hasSum_mean (lam * (k₀ : ℝ))).mul_right (lam ^ t)
      have hval : lam * (k₀ : ℝ) * lam ^ t = (k₀ : ℝ) * lam ^ (t + 1) := by rw [pow_succ]; ring
      rw [hval] at hsum
      have hcongr : ∀ k₁ : ℕ,
          nhSummable (fun _ => lam) (j + 1) k₁ t (fun rest => (lastVal k₀ (Fin.cons k₁ rest) : ℝ)) ∧
          nhExpect (fun _ => lam) (j + 1) k₁ t (fun rest => (lastVal k₀ (Fin.cons k₁ rest) : ℝ)) =
            (k₁ : ℝ) * lam ^ t := by
        intro k₁
        have heq : ∀ rest : Fin t → ℕ, (lastVal k₁ rest : ℝ) = (lastVal k₀ (Fin.cons k₁ rest) : ℝ) :=
          fun rest => by rw [lastVal_cons]
        exact ⟨nhSummable_congr (j + 1) k₁ t heq (hrec k₁).1,
          by rw [← nhExpect_congr (j + 1) k₁ t heq, (hrec k₁).2]⟩
      have hsum' : HasSum (fun k₁ : ℕ => poisProb (lam * (k₀ : ℝ)) k₁ * ((k₁ : ℝ) * lam ^ t))
          ((k₀ : ℝ) * lam ^ (t + 1)) :=
        hsum.congr_fun (fun k₁ => by ring)
      refine ⟨⟨fun k₁ => (hcongr k₁).1, hsum'.summable.congr (fun k₁ => by rw [(hcongr k₁).2])⟩, ?_⟩
      simp only [nhExpect, fun k₁ => (hcongr k₁).2]
      exact hsum'.tsum_eq

private lemma gw_last_sq (lam : ℝ) :
    ∀ (j k₀ t : ℕ),
      nhSummable (fun _ => lam) j k₀ t (fun w => ((lastVal k₀ w : ℝ) ^ 2)) ∧
      nhExpect (fun _ => lam) j k₀ t (fun w => ((lastVal k₀ w : ℝ) ^ 2)) =
        (k₀ : ℝ) ^ 2 * lam ^ (2 * t) +
          (k₀ : ℝ) * lam ^ t * (∑ i ∈ Finset.range t, lam ^ i)
  | _, k₀, 0 => ⟨trivial, by simp [nhExpect, lastVal]⟩
  | j, k₀, t + 1 => by
      have hrec := fun k₁ => gw_last_sq lam (j + 1) k₁ t
      set G := ∑ i ∈ Finset.range t, lam ^ i
      have hsum := poisProb_hasSum_quad (lam * (k₀ : ℝ)) 0 (lam ^ t * G) (lam ^ (2 * t))
      have hval : 0 + lam ^ t * G * (lam * (k₀ : ℝ)) +
          lam ^ (2 * t) * ((lam * (k₀ : ℝ)) ^ 2 + lam * (k₀ : ℝ)) =
          (k₀ : ℝ) ^ 2 * lam ^ (2 * (t + 1)) +
            (k₀ : ℝ) * lam ^ (t + 1) * (∑ i ∈ Finset.range (t + 1), lam ^ i) := by
        rw [Finset.sum_range_succ, show 2 * (t + 1) = 2 * t + 2 by omega, pow_add, pow_succ]
        dsimp only [G]; ring
      rw [hval] at hsum
      have hcongr : ∀ k₁ : ℕ,
          nhSummable (fun _ => lam) (j + 1) k₁ t (fun rest => ((lastVal k₀ (Fin.cons k₁ rest) : ℝ) ^ 2)) ∧
          nhExpect (fun _ => lam) (j + 1) k₁ t (fun rest => ((lastVal k₀ (Fin.cons k₁ rest) : ℝ) ^ 2)) =
            0 + (lam ^ t * G) * (k₁ : ℝ) + lam ^ (2 * t) * (k₁ : ℝ) ^ 2 := by
        intro k₁
        have heq : ∀ rest : Fin t → ℕ, ((lastVal k₁ rest : ℝ) ^ 2) = ((lastVal k₀ (Fin.cons k₁ rest) : ℝ) ^ 2) :=
          fun rest => by rw [lastVal_cons]
        exact ⟨nhSummable_congr (j + 1) k₁ t heq (hrec k₁).1,
          by rw [← nhExpect_congr (j + 1) k₁ t heq, (hrec k₁).2]; dsimp only [G]; ring⟩
      refine ⟨⟨fun k₁ => (hcongr k₁).1, hsum.summable.congr (fun k₁ => by rw [(hcongr k₁).2])⟩, ?_⟩
      simp only [nhExpect, fun k₁ => (hcongr k₁).2]
      exact hsum.tsum_eq

private lemma gw_sumPre_mean (lam : ℝ) :
    ∀ (j k₀ t : ℕ),
      nhSummable (fun _ => lam) j k₀ t (fun w => (sumPre k₀ w : ℝ)) ∧
      nhExpect (fun _ => lam) j k₀ t (fun w => (sumPre k₀ w : ℝ)) =
        (k₀ : ℝ) * (∑ i ∈ Finset.range t, lam ^ i)
  | _, k₀, 0 => ⟨trivial, by simp [nhExpect, sumPre]⟩
  | j, k₀, t + 1 => by
      have hrec := fun k₁ => gw_sumPre_mean lam (j + 1) k₁ t
      set G := ∑ i ∈ Finset.range t, lam ^ i
      have hcongr : ∀ k₁ : ℕ,
          nhSummable (fun _ => lam) (j + 1) k₁ t (fun rest => (sumPre k₀ (Fin.cons k₁ rest) : ℝ)) ∧
          nhExpect (fun _ => lam) (j + 1) k₁ t (fun rest => (sumPre k₀ (Fin.cons k₁ rest) : ℝ)) =
            (k₀ : ℝ) + G * (k₁ : ℝ) + 0 * (k₁ : ℝ) ^ 2 := by
        intro k₁
        have hc := nhExpect_const (u := fun _ => lam) (k₀ : ℝ) (j + 1) k₁ t
        have hadd := nhExpect_add (j + 1) k₁ t hc.1 (hrec k₁).1
        have heq : ∀ rest : Fin t → ℕ, (k₀ : ℝ) + (sumPre k₁ rest : ℝ) = (sumPre k₀ (Fin.cons k₁ rest) : ℝ) :=
          fun rest => by simp [sumPre_cons]
        refine ⟨nhSummable_congr (j + 1) k₁ t heq hadd.1, ?_⟩
        rw [← nhExpect_congr (j + 1) k₁ t heq, hadd.2, hc.2, (hrec k₁).2]
        dsimp only [G]; ring
      have hsum := poisProb_hasSum_quad (lam * (k₀ : ℝ)) (k₀ : ℝ) G 0
      have hval : (k₀ : ℝ) + G * (lam * (k₀ : ℝ)) + 0 * ((lam * (k₀ : ℝ)) ^ 2 + lam * (k₀ : ℝ)) =
          (k₀ : ℝ) * (∑ i ∈ Finset.range (t + 1), lam ^ i) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', ← Finset.mul_sum]
        dsimp only [G]; ring
      rw [hval] at hsum
      refine ⟨⟨fun k₁ => (hcongr k₁).1, hsum.summable.congr (fun k₁ => by rw [(hcongr k₁).2])⟩, ?_⟩
      simp only [nhExpect, fun k₁ => (hcongr k₁).2]
      exact hsum.tsum_eq

/-- Critical `GW(1)` survival upper bound via `pade_lower`: `gwSurvProb 1 t ≤ 2 / (t + 2)`. -/
private lemma gwSurvProb_one_le : ∀ t : ℕ, gwSurvProb 1 t ≤ 2 / ((t : ℝ) + 2) := by
  have hinv : ∀ t : ℕ, 1 + (t : ℝ) / 2 ≤ 1 / gwSurvProb 1 t := by
    intro t
    induction t with
    | zero => simp [gwSurvProb]
    | succ t ih =>
      obtain ⟨hp, _⟩ := gwSurvProb_pos_and_le_one zero_lt_one t
      have hdef : gwSurvProb 1 (t + 1) = 1 - Real.exp (-gwSurvProb 1 t) := by
        simp [gwSurvProb]
      rw [hdef]
      have hpad := pade_lower hp
      push_cast
      linarith
  intro t
  obtain ⟨hp, _⟩ := gwSurvProb_pos_and_le_one zero_lt_one t
  have h1 := hinv t
  have hpos : (0 : ℝ) < 1 + (t : ℝ) / 2 := by positivity
  have hanti := inv_anti₀ hpos h1
  rw [one_div, inv_inv] at hanti
  refine le_trans hanti (le_of_eq ?_)
  field_simp [show (t : ℝ) + 2 ≠ 0 by positivity]
  ring

set_option maxHeartbeats 1200000 in
/-- Lemma 7.3a(2): Single-tree `GW(1)` lower bound on the Stage-1 target event `E_1`. -/
private lemma lemma7_3a_single_tree_lower {a : ℝ} (ha : 1 ≤ a) {s₀ : ℕ}
    (hs₀_1000 : 1000 ≤ s₀) (hs₀_a : 200 * (a ^ 2 + 1) ≤ (s₀ : ℝ)) :
    let f_a : ℝ := (Real.exp a - 1) / a
    let s_a : ℝ := (Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2
    let E1 : Finset (Fin s₀ → ℕ) :=
      (Fintype.piFinset (fun _ : Fin s₀ => Finset.range (Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ)) + 2))).filter
        (fun w =>
          (123 / 1000 : ℝ) * f_a * (s₀ : ℝ) ≤ (lastVal 1 w : ℝ) ∧
          (lastVal 1 w : ℝ) ≤ (325 / 100 : ℝ) * f_a * (s₀ : ℝ) ∧
          (sumPre 1 w : ℝ) ≤ (184 / 10 : ℝ) * s_a * (s₀ : ℝ) ^ 2)
    (67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)) ≤
      ∑ w ∈ E1, gwTrajProb 1 1 (List.ofFn w) := by
  intro f_a s_a E1
  have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by positivity
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  set lam : ℝ := 1 + a / (s₀ : ℝ)
  have has₀_le : a / (s₀ : ℝ) ≤ 1 / 400 := by
    rw [div_le_iff₀ hs₀_pos]
    have h2a : 2 * a ≤ a ^ 2 + 1 := by nlinarith
    nlinarith
  have hlam1 : 1 < lam := by dsimp only [lam]; linarith [div_pos ha_pos hs₀_pos]
  have hlam_ub : lam ≤ 10025 / 10000 := by dsimp only [lam]; linarith
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam1
  have hlam_sub : lam - 1 = a / (s₀ : ℝ) := by dsimp only [lam]; ring
  -- Bounds on `lam ^ s₀`: `exp(a - 1/400) ≤ lam ^ s₀ ≤ exp a`
  have hlam_pow_le : lam ^ s₀ ≤ Real.exp a := by
    have h1 : lam ≤ Real.exp (a / (s₀ : ℝ)) := by
      dsimp only [lam]; linarith [Real.add_one_le_exp (a / (s₀ : ℝ))]
    calc lam ^ s₀ ≤ (Real.exp (a / (s₀ : ℝ))) ^ s₀ := pow_le_pow_left₀ hlam0.le h1 s₀
      _ = Real.exp ((s₀ : ℕ) * (a / (s₀ : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp a := by congr 1; field_simp [hs₀_pos.ne']
  have hlog_ge : a - 1 / 400 ≤ (s₀ : ℝ) * Real.log lam := by
    set u := a / (s₀ : ℝ)
    have hu0 : 0 < u := div_pos ha_pos hs₀_pos
    have hlog1 : u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
      have h1 : 1 + u - u ^ 2 / 2 ≤ 1 + u := by nlinarith
      -- Prove via derivative of `g(t) = log(1 + t) - (t - t^2/2)` on `[0, u]`
      let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
      have hderiv : ∀ t ≥ 0, HasDerivAt g (t ^ 2 / (1 + t)) t := by
        intro t ht
        have h1t : 0 < 1 + t := by linarith
        have ha' : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
          have hcomp : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + t)⁻¹ * (0 + 1)) t :=
            HasDerivAt.comp (h₂ := Real.log) t (Real.hasDerivAt_log h1t.ne')
              ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t))
          convert hcomp using 1; ring
        have hb' : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1; ring
          exact (hasDerivAt_id' t).sub hsq
        convert ha'.sub hb' using 1
        field_simp [h1t.ne']; ring
      have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
        · intro s hs; exact (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs0 : (0 : ℝ) ≤ s := interior_subset hs
          rw [(hderiv s hs0).deriv]; positivity
      have h0 : g 0 = 0 := by simp [g]
      have hge := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu0.le hu0.le
      dsimp only [g] at hge h0; linarith
    have hmul : (s₀ : ℝ) * (u - u ^ 2 / 2) ≤ (s₀ : ℝ) * Real.log lam :=
      mul_le_mul_of_nonneg_left hlog1 hs₀_pos.le
    have hsu : (s₀ : ℝ) * (u - u ^ 2 / 2) = a - a ^ 2 / (2 * (s₀ : ℝ)) := by
      dsimp only [u]; field_simp [hs₀_pos.ne']
    have ha2 : a ^ 2 / (2 * (s₀ : ℝ)) ≤ 1 / 400 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hlam_pow_ge : Real.exp (a - 1 / 400) ≤ lam ^ s₀ := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (pow_pos hlam0 s₀), Real.log_exp, Real.log_pow]
    exact hlog_ge
  have hlam_pow_ge2 : 2 ≤ lam ^ s₀ := by
    have h1 : (2 : ℝ) ≤ Real.exp (399 / 400 : ℝ) := by
      have h := Real.add_one_le_exp (399 / 400 : ℝ)
      have hsq : Real.exp (399 / 400 : ℝ) = (Real.exp (399 / 800 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hhalf : (1 + 399 / 800 : ℝ) ≤ Real.exp (399 / 800 : ℝ) := by
        linarith [Real.add_one_le_exp (399 / 800 : ℝ)]
      have h2 : (1 + 399 / 800 : ℝ) ^ 2 ≤ Real.exp (399 / 400 : ℝ) := by
        rw [hsq]; exact pow_le_pow_left₀ (by norm_num) hhalf 2
      nlinarith
    exact le_trans h1 (le_trans (Real.exp_le_exp.mpr (by linarith)) hlam_pow_ge)
  -- Survival probability bounds from `lemma7_3a_surv_bounds`
  obtain ⟨hp_lo, hp_hi⟩ := lemma7_3a_surv_bounds hlam1 hlam_ub s₀ hlam_pow_ge2
  set p := gwSurvProb lam s₀
  obtain ⟨hp_pos, hp_le1⟩ := gwSurvProb_pos_and_le_one hlam0 s₀
  set μ_c := lam ^ s₀ / p
  set S_c := (lam ^ s₀ - 1) / ((lam - 1) * p)
  have hμ_pos : 0 < μ_c := div_pos (pow_pos hlam0 s₀) hp_pos
  have hSc_pos : 0 < S_c := div_pos (by linarith) (mul_pos (by linarith) hp_pos)
  -- Compare `μ_c` and `S_c` with `f_a s₀` and `s_a s₀^2`
  have hea_gt1 : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha_pos
  have hea_ge : (27 / 10 : ℝ) ≤ Real.exp a := by
    have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact le_trans h1 (Real.exp_le_exp.mpr ha)
  have hfa_pos : 0 < f_a := div_pos (by linarith) ha_pos
  have hsa_pos : 0 < s_a := by
    have : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact div_pos (mul_pos (by linarith) (by linarith)) (pow_pos ha_pos 2)
  have hμ_ge : (495 / 1000 : ℝ) * f_a * (s₀ : ℝ) ≤ μ_c := by
    have h1 : lam ^ s₀ * (lam * (1 - lam ^ (-(s₀ : ℤ)))) / (2 * (lam - 1)) ≤ μ_c := by
      dsimp only [μ_c]
      rw [div_le_div_iff₀ (by positivity) hp_pos]
      have h2 := mul_le_mul_of_nonneg_left hp_hi (pow_pos hlam0 s₀).le
      have h3 : 0 < lam * (1 - lam ^ (-(s₀ : ℤ))) := by
        have : lam ^ (-(s₀ : ℤ)) ≤ 1 / 2 := by
          rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hlam0 s₀)]; linarith
        nlinarith
      rw [mul_div_assoc', le_div_iff₀ h3] at h2
      have h4 : lam ^ s₀ * p * (lam * (1 - lam ^ (-(s₀ : ℤ)))) ≤
          lam ^ s₀ * (2 * (lam - 1)) := by linarith
      nlinarith
    have h2 : lam ^ s₀ * (1 - lam ^ (-(s₀ : ℤ))) = lam ^ s₀ - 1 := by
      rw [mul_sub, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero s₀ hlam0.ne')]
    have h3 : lam ^ s₀ - 1 ≥ (99 / 100 : ℝ) * (Real.exp a - 1) := by
      have he400 : (399 / 400 : ℝ) ≤ Real.exp (-1 / 400 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 400 : ℝ)]
      have hsplit : Real.exp (a - 1 / 400) = Real.exp a * Real.exp (-1 / 400) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have h4 : (495 / 1000 : ℝ) * f_a * (s₀ : ℝ) ≤ lam * (lam ^ s₀ - 1) / (2 * (lam - 1)) := by
      rw [hlam_sub, show lam * (lam ^ s₀ - 1) / (2 * (a / (s₀ : ℝ))) =
        lam * (lam ^ s₀ - 1) / (2 * a) * (s₀ : ℝ) by field_simp [hs₀_pos.ne', ha_pos.ne']]
      dsimp only [f_a]
      rw [show (495 / 1000 : ℝ) * ((Real.exp a - 1) / a) * (s₀ : ℝ) =
        ((99 / 100 : ℝ) * (Real.exp a - 1)) / (2 * a) * (s₀ : ℝ) by ring]
      have hnum : (99 / 100 : ℝ) * (Real.exp a - 1) ≤ lam * (lam ^ s₀ - 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (by positivity)) hs₀_pos.le
    have h5 : lam ^ s₀ * (lam * (1 - lam ^ (-(s₀ : ℤ)))) / (2 * (lam - 1)) =
        lam * (lam ^ s₀ - 1) / (2 * (lam - 1)) := by
      rw [show lam ^ s₀ * (lam * (1 - lam ^ (-(s₀ : ℤ)))) =
        lam * (lam ^ s₀ * (1 - lam ^ (-(s₀ : ℤ)))) by ring, h2]
    linarith
  have hμ_le : μ_c ≤ (588 / 1000 : ℝ) * (lam ^ (s₀ + 1) - 1) / (lam - 1) := by
    dsimp only [μ_c]
    have hlmz : 0 < lam - lam ^ (-(s₀ : ℤ)) := by
      have : lam ^ (-(s₀ : ℤ)) ≤ 1 / 2 := by
        rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hlam0 s₀)]; linarith
      linarith
    rw [div_le_div_iff₀ hp_pos (by linarith)]
    have h1 := mul_le_mul_of_nonneg_left hp_lo (pow_pos hlam0 s₀).le
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h1
    have h2 : lam ^ s₀ * (lam - lam ^ (-(s₀ : ℤ))) = lam ^ (s₀ + 1) - 1 := by
      rw [mul_sub, pow_succ, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero s₀ hlam0.ne')]
    nlinarith
  have hlam_s1_le : lam ^ (s₀ + 1) - 1 ≤ (1004 / 1000 : ℝ) * (Real.exp a - 1) := by
    rw [pow_succ]
    have h1 : lam ^ s₀ * lam ≤ Real.exp a * (10025 / 10000 : ℝ) :=
      mul_le_mul hlam_pow_le hlam_ub hlam0.le (Real.exp_pos a).le
    nlinarith
  have hμ_le_fa : μ_c ≤ (5905 / 10000 : ℝ) * f_a * (s₀ : ℝ) := by
    have h1 : (588 / 1000 : ℝ) * (lam ^ (s₀ + 1) - 1) / (lam - 1) ≤
        (5905 / 10000 : ℝ) * f_a * (s₀ : ℝ) := by
      rw [hlam_sub]
      dsimp only [f_a]
      rw [show (588 / 1000 : ℝ) * (lam ^ (s₀ + 1) - 1) / (a / (s₀ : ℝ)) =
        (588 / 1000 : ℝ) * (lam ^ (s₀ + 1) - 1) / a * (s₀ : ℝ) by field_simp [hs₀_pos.ne', ha_pos.ne']]
      rw [show (5905 / 10000 : ℝ) * ((Real.exp a - 1) / a) * (s₀ : ℝ) =
        (5905 / 10000 : ℝ) * (Real.exp a - 1) / a * (s₀ : ℝ) by ring]
      have hnum : (588 / 1000 : ℝ) * (lam ^ (s₀ + 1) - 1) ≤ (5905 / 10000 : ℝ) * (Real.exp a - 1) := by
        nlinarith
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum ha_pos.le) hs₀_pos.le
    linarith
  have hSc_le : S_c ≤ (102 / 100 : ℝ) * s_a * (s₀ : ℝ) ^ 2 := by
    dsimp only [S_c, s_a]
    have h1 : S_c ≤ (lam ^ s₀ - 1) * ((588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ)))) / (lam - 1) ^ 2 := by
      dsimp only [S_c]
      rw [div_le_div_iff₀ (mul_pos (by linarith) hp_pos) (pow_pos (by linarith) 2)]
      have hlmz : 0 < lam - lam ^ (-(s₀ : ℤ)) := by
        have : lam ^ (-(s₀ : ℤ)) ≤ 1 / 2 := by
          rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hlam0 s₀)]; linarith
        linarith
      have hp1 : (lam - 1) ≤ p * ((588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ)))) := by
        rwa [div_le_iff₀ (by positivity)] at hp_lo
      have hmul := mul_le_mul_of_nonneg_left hp1 (mul_nonneg (by linarith only [hlam_pow_ge2] : 0 ≤ lam ^ s₀ - 1) (by linarith only [hlam1] : 0 ≤ lam - 1))
      linarith only [hmul]
    have h2 : lam - lam ^ (-(s₀ : ℤ)) ≤ (1005 / 1000 : ℝ) * (1 - Real.exp (-a)) := by
      have hz_ge : Real.exp (-a) ≤ lam ^ (-(s₀ : ℤ)) := by
        rw [zpow_neg, zpow_natCast, Real.exp_neg]
        exact inv_anti₀ (pow_pos hlam0 s₀) hlam_pow_le
      have hema_le : Real.exp (-a) ≤ 10 / 27 := by
        rw [Real.exp_neg]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 27 / 10) hea_ge
        linarith only [this]
      linarith only [hlam_ub, hz_ge, hema_le]
    have h3 : (lam ^ s₀ - 1) * ((588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ)))) / (lam - 1) ^ 2 ≤
        (102 / 100 : ℝ) * ((Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2) * (s₀ : ℝ) ^ 2 := by
      rw [hlam_sub, div_pow]
      have hrew : (lam ^ s₀ - 1) * ((588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ)))) /
          (a ^ 2 / (s₀ : ℝ) ^ 2) =
          ((lam ^ s₀ - 1) * ((588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ)))) / a ^ 2) * (s₀ : ℝ) ^ 2 := by
        field_simp [hs₀_pos.ne', ha_pos.ne']
      rw [hrew]
      have hrew2 : (102 / 100 : ℝ) * ((Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2) * (s₀ : ℝ) ^ 2 =
          ((102 / 100 : ℝ) * (Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2) * (s₀ : ℝ) ^ 2 := by ring
      rw [hrew2]
      have h1me_pos : 0 < 1 - Real.exp (-a) := by
        have : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [ha_pos])
        linarith only [this]
      have hnum : (lam ^ s₀ - 1) * ((588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ)))) ≤
          (102 / 100 : ℝ) * (Real.exp a - 1) * (1 - Real.exp (-a)) := by
        have hA : lam ^ s₀ - 1 ≤ Real.exp a - 1 := by linarith only [hlam_pow_le]
        have hB : (588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ))) ≤ (102 / 100 : ℝ) * (1 - Real.exp (-a)) := by
          linarith only [h2, h1me_pos]
        have hA0 : 0 ≤ lam ^ s₀ - 1 := by linarith only [hlam_pow_ge2]
        have hB0 : 0 ≤ (588 / 1000 : ℝ) * (lam - lam ^ (-(s₀ : ℤ))) := by
          have : lam ^ (-(s₀ : ℤ)) ≤ 1 / 2 := by
            rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hlam0 s₀)]; linarith only [hlam_pow_ge2]
          linarith only [hlam1, this]
        have hmul := mul_le_mul hA hB hB0 (by linarith only [hea_gt1])
        linarith only [hmul]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (sq_nonneg a)) (sq_nonneg _)
    exact le_trans h1 h3
  -- Define inner finite event `E1'` and prove `E1' ⊆ E1`
  let Bnd : ℕ := Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ)) + 2
  let Box : Finset (Fin s₀ → ℕ) := Fintype.piFinset (fun _ : Fin s₀ => Finset.range Bnd)
  let E1' : Finset (Fin s₀ → ℕ) := Box.filter (fun w =>
    μ_c / 4 ≤ (lastVal 1 w : ℝ) ∧
    (lastVal 1 w : ℝ) ≤ (55 / 10 : ℝ) * μ_c ∧
    (sumPre 1 w : ℝ) ≤ 18 * S_c)
  have hE1'_sub : E1' ⊆ E1 := by
    intro w hw
    simp only [E1', Finset.mem_filter] at hw
    obtain ⟨hwBox, hlo, hhi, hS⟩ := hw
    simp only [E1, Finset.mem_filter]
    refine ⟨hwBox, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  -- Show any `w` satisfying the `E1'` bounds lies in `Box`
  have hcoord_le_sumPre : ∀ (k₀ t : ℕ) (w : Fin t → ℕ) (i : Fin t),
      (w i : ℕ) ≤ sumPre k₀ w + lastVal k₀ w := by
    intro k₀ t
    induction t generalizing k₀ with
    | zero => intro w i; exact Fin.elim0 i
    | succ t ih =>
      intro w i
      refine Fin.cases ?_ ?_ i
      · cases t with
        | zero => simp [lastVal]
        | succ t' =>
          simp only [sumPre]
          have h0 : w 0 ≤ sumPre (w 0) (fun j => w j.succ) := by simp [sumPre]
          omega
      · intro i'
        have hrec := ih (w 0) (fun j => w j.succ) i'
        simp only [sumPre, lastVal]
        cases t with
        | zero => exact Fin.elim0 i'
        | succ t' =>
          simp only [lastVal] at hrec
          have hfl : (Fin.last t').succ = Fin.last (t' + 1) := Fin.succ_last t'
          rw [hfl] at hrec
          omega
  have hmem_E1'_iff : ∀ w : Fin s₀ → ℕ,
      w ∈ E1' ↔
        (μ_c / 4 ≤ (lastVal 1 w : ℝ) ∧
         (lastVal 1 w : ℝ) ≤ (55 / 10 : ℝ) * μ_c ∧
         (sumPre 1 w : ℝ) ≤ 18 * S_c) := by
    intro w
    simp only [E1', Finset.mem_filter, Box, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    rintro ⟨_, hhi, hS⟩ i
    have hle : (w i : ℝ) ≤ (sumPre 1 w : ℝ) + (lastVal 1 w : ℝ) := by
      exact_mod_cast hcoord_le_sumPre 1 s₀ w i
    have hlt : (w i : ℝ) < (Bnd : ℝ) := by
      have hfl : 19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ) <
          (Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      dsimp only [Bnd]; push_cast
      nlinarith
    exact_mod_cast hlt
  -- Moments under `GW(lam)` at `k₀ = 1`
  have hsurv := gw_surv_prob_eq hlam0 0 1 s₀
  have hmean := gw_last_mean lam 0 1 s₀
  have hsq := gw_last_sq lam 0 1 s₀
  have hsumPre := gw_sumPre_mean lam 0 1 s₀
  have hsurv_val : nhExpect (fun _ => lam) 0 1 s₀ (fun w => if 0 < lastVal 1 w then (1 : ℝ) else 0) = p := by
    rw [hsurv.2]; simp [p]
  have hmean_val : nhExpect (fun _ => lam) 0 1 s₀ (fun w => (lastVal 1 w : ℝ)) = lam ^ s₀ := by
    rw [hmean.2]; ring
  have hgeom : ∑ i ∈ Finset.range s₀, lam ^ i = (lam ^ s₀ - 1) / (lam - 1) := by
    rw [eq_div_iff (by linarith)]
    exact geom_sum_mul lam s₀
  have hsq_val : nhExpect (fun _ => lam) 0 1 s₀ (fun w => ((lastVal 1 w : ℝ) ^ 2)) =
      lam ^ (2 * s₀) + lam ^ s₀ * ((lam ^ s₀ - 1) / (lam - 1)) := by
    rw [hsq.2, hgeom]; ring
  have hsumPre_val : nhExpect (fun _ => lam) 0 1 s₀ (fun w => (sumPre 1 w : ℝ)) =
      (lam ^ s₀ - 1) / (lam - 1) := by
    rw [hsumPre.2, hgeom]; ring
  -- Second moment ratio `E[W^2] ≤ 2.01 * p * μ_c^2`
  set EW2 := lam ^ (2 * s₀) + lam ^ s₀ * ((lam ^ s₀ - 1) / (lam - 1))
  have hEW2_pos : 0 < EW2 :=
    add_pos (pow_pos hlam0 _) (mul_pos (pow_pos hlam0 _) (div_pos (by linarith only [hlam_pow_ge2]) (by linarith only [hlam1])))
  have hEW2_le : EW2 ≤ (201 / 100 : ℝ) * (lam ^ s₀) ^ 2 / p := by
    rw [le_div_iff₀ hp_pos]
    have h1 : p * (lam ^ (2 * s₀) + lam ^ s₀ * ((lam ^ s₀ - 1) / (lam - 1))) =
        (lam ^ s₀) ^ 2 * (p + p * ((1 - lam ^ (-(s₀ : ℤ))) / (lam - 1))) := by
      rw [pow_mul', zpow_neg, zpow_natCast]
      have hne : lam ^ s₀ ≠ 0 := pow_ne_zero s₀ hlam0.ne'
      field_simp [hne, show lam - 1 ≠ 0 by linarith only [hlam1]]
    rw [mul_comm, h1]
    have h1mz : 0 < 1 - lam ^ (-(s₀ : ℤ)) := by
      have : lam ^ (-(s₀ : ℤ)) ≤ 1 / 2 := by
        rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hlam0 s₀)]; linarith only [hlam_pow_ge2]
      linarith only [this]
    have hp_term1 : p * ((1 - lam ^ (-(s₀ : ℤ))) / (lam - 1)) ≤ 2 := by
      have h := mul_le_mul_of_nonneg_right hp_hi (div_pos h1mz (sub_pos.mpr hlam1)).le
      have hsimp : 2 * (lam - 1) / (lam * (1 - lam ^ (-(s₀ : ℤ)))) * ((1 - lam ^ (-(s₀ : ℤ))) / (lam - 1)) =
          2 / lam := by
        field_simp [hlam0.ne', h1mz.ne', (sub_pos.mpr hlam1).ne']
      rw [hsimp] at h
      have : 2 / lam ≤ 2 := by rw [div_le_iff₀ hlam0]; linarith only [hlam1]
      linarith only [h, this]
    have hp_term2 : p ≤ 1 / 100 := by
      have h1mz_ge : 1 / 2 ≤ 1 - lam ^ (-(s₀ : ℤ)) := by
        have : lam ^ (-(s₀ : ℤ)) ≤ 1 / 2 := by
          rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hlam0 s₀)]; linarith
        linarith
      have h2 : 2 * (lam - 1) / (lam * (1 - lam ^ (-(s₀ : ℤ)))) ≤ 1 / 100 := by
        rw [div_le_iff₀ (mul_pos hlam0 h1mz)]
        nlinarith
      linarith
    nlinarith [pow_pos hlam0 s₀]
  -- Paley–Zygmund via AM-GM + Markov on `GW(lam)`
  let indLow : (Fin s₀ → ℕ) → ℝ := fun w => if μ_c / 4 ≤ (lastVal 1 w : ℝ) then 1 else 0
  have hindLow_sum : nhSummable (fun _ => lam) 0 1 s₀ indLow :=
    nhSummable_of_nonneg_le (fun _ => hlam0.le) 0 1 s₀
      (fun w => by dsimp only [indLow]; split_ifs <;> norm_num)
      (fun w => by dsimp only [indLow]; split_ifs <;> norm_num)
      (nhExpect_const (u := fun _ => lam) 1 0 1 s₀).1
  set c_pz : ℝ := (3 / 4 : ℝ) * lam ^ s₀ / EW2
  have hcpz_pos : 0 < c_pz := div_pos (by positivity) hEW2_pos
  have hpz_ptwise : ∀ w : Fin s₀ → ℕ,
      (lastVal 1 w : ℝ) ≤
        (μ_c / 4) * (if 0 < lastVal 1 w then (1 : ℝ) else 0) +
        (1 / (2 * c_pz)) * indLow w + (c_pz / 2) * ((lastVal 1 w : ℝ) ^ 2) := by
    intro w
    dsimp only [indLow]
    rcases Nat.eq_zero_or_pos (lastVal 1 w) with hz | hp
    · simp only [hz, Nat.cast_zero, lt_self_iff_false, ↓reduceIte, mul_zero, zero_add]
      split_ifs <;> positivity
    · simp only [hp, ↓reduceIte, mul_one]
      by_cases hge : μ_c / 4 ≤ (lastVal 1 w : ℝ)
      · simp only [hge, ↓reduceIte, mul_one]
        have hamgm : (lastVal 1 w : ℝ) ≤ 1 / (2 * c_pz) + c_pz / 2 * (lastVal 1 w : ℝ) ^ 2 := by
          have hsq0 : 0 ≤ (1 - c_pz * (lastVal 1 w : ℝ)) ^ 2 := sq_nonneg _
          have h1 : 2 * c_pz * (lastVal 1 w : ℝ) ≤ 1 + c_pz ^ 2 * (lastVal 1 w : ℝ) ^ 2 := by
            nlinarith only [hsq0]
          have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * c_pz)
          have h3 : 2 * c_pz * (lastVal 1 w : ℝ) / (2 * c_pz) = (lastVal 1 w : ℝ) := by
            field_simp [hcpz_pos.ne']
          have h4 : (1 + c_pz ^ 2 * (lastVal 1 w : ℝ) ^ 2) / (2 * c_pz) =
              1 / (2 * c_pz) + c_pz / 2 * (lastVal 1 w : ℝ) ^ 2 := by
            field_simp [hcpz_pos.ne']
          linarith only [h2, h3, h4]
        linarith only [hamgm, hμ_pos]
      · simp only [hge, ↓reduceIte, mul_zero, add_zero]
        have : 0 ≤ c_pz / 2 * (lastVal 1 w : ℝ) ^ 2 := by positivity
        linarith
  have hPZ_ge : (9 / 16 : ℝ) / (201 / 100 : ℝ) * p ≤ nhExpect (fun _ => lam) 0 1 s₀ indLow := by
    have h1 := nhExpect_const_mul (μ_c / 4) 0 1 s₀ hsurv.1
    have h2 := nhExpect_const_mul (1 / (2 * c_pz)) 0 1 s₀ hindLow_sum
    have h3 := nhExpect_const_mul (c_pz / 2) 0 1 s₀ hsq.1
    have h12 := nhExpect_add 0 1 s₀ h1.1 h2.1
    have h123 := nhExpect_add 0 1 s₀ h12.1 h3.1
    have hmono := nhExpect_mono (fun _ => hlam0.le) 0 1 s₀ hpz_ptwise hmean.1 h123.1
    rw [hmean_val, h123.2, h12.2, h1.2, h2.2, h3.2, hsurv_val, hsq_val] at hmono
    have hp_ne : p ≠ 0 := hp_pos.ne'
    have hμp : (μ_c / 4) * p = (1 / 4 : ℝ) * lam ^ s₀ := by
      dsimp only [μ_c]; field_simp [hp_ne]
    have hcEW2 : (c_pz / 2) * EW2 = (3 / 8 : ℝ) * lam ^ s₀ := by
      dsimp only [c_pz]; field_simp [hEW2_pos.ne']; ring
    rw [hμp, hcEW2] at hmono
    have hlow : (3 / 8 : ℝ) * lam ^ s₀ ≤ (1 / (2 * c_pz)) * nhExpect (fun _ => lam) 0 1 s₀ indLow := by
      linarith only [hmono]
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 * c_pz)
    have hcancel : 2 * c_pz * (1 / (2 * c_pz) * nhExpect (fun _ => lam) 0 1 s₀ indLow) =
        nhExpect (fun _ => lam) 0 1 s₀ indLow := by
      field_simp [hcpz_pos.ne']
    have hlhs_eq : 2 * c_pz * ((3 / 8 : ℝ) * lam ^ s₀) = (9 / 16 : ℝ) * (lam ^ s₀) ^ 2 / EW2 := by
      dsimp only [c_pz]; field_simp [hEW2_pos.ne']; ring
    rw [hcancel, hlhs_eq] at hmul
    have hratio : (9 / 16 : ℝ) / (201 / 100 : ℝ) * p ≤ (9 / 16 : ℝ) * (lam ^ s₀) ^ 2 / EW2 := by
      rw [le_div_iff₀ hEW2_pos]
      have h2' := mul_le_mul_of_nonneg_left hEW2_le (by positivity : (0 : ℝ) ≤ (9 / 16 : ℝ) / (201 / 100 : ℝ) * p)
      have hsimp : (9 / 16 : ℝ) / (201 / 100 : ℝ) * p * ((201 / 100 : ℝ) * (lam ^ s₀) ^ 2 / p) =
          (9 / 16 : ℝ) * (lam ^ s₀) ^ 2 := by
        field_simp [hp_ne]
      linarith only [h2', hsimp]
    linarith only [hmul, hratio]
  -- Subtract Markov bounds for `W > 5.5 μ_c` and `S > 18 S_c`
  have hE1'_ind := nhExpect_finset_indicator (u := fun _ => lam) 0 1 s₀ E1' (fun _ => (1 : ℝ))
  have hmarkov_ptwise : ∀ w : Fin s₀ → ℕ,
      indLow w ≤ (if w ∈ E1' then (1 : ℝ) else 0) +
        (1 / ((55 / 10 : ℝ) * μ_c)) * (lastVal 1 w : ℝ) +
        (1 / (18 * S_c)) * (sumPre 1 w : ℝ) := by
    intro w
    dsimp only [indLow]
    by_cases hge : μ_c / 4 ≤ (lastVal 1 w : ℝ)
    · simp only [hge, ↓reduceIte]
      by_cases hmem : w ∈ E1'
      · simp only [hmem, ↓reduceIte]
        have : 0 ≤ 1 / ((55 / 10 : ℝ) * μ_c) * (lastVal 1 w : ℝ) + 1 / (18 * S_c) * (sumPre 1 w : ℝ) := by
          positivity
        linarith
      · simp only [hmem, ↓reduceIte, zero_add]
        rw [hmem_E1'_iff] at hmem
        push Not at hmem
        by_cases hW : (lastVal 1 w : ℝ) ≤ (55 / 10 : ℝ) * μ_c
        · have hS_gt : 18 * S_c < (sumPre 1 w : ℝ) := hmem hge hW
          have h1 : 1 ≤ 1 / (18 * S_c) * (sumPre 1 w : ℝ) := by
            rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; linarith
          have h2 : 0 ≤ 1 / ((55 / 10 : ℝ) * μ_c) * (lastVal 1 w : ℝ) := by positivity
          linarith
        · push Not at hW
          have h1 : 1 ≤ 1 / ((55 / 10 : ℝ) * μ_c) * (lastVal 1 w : ℝ) := by
            rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; linarith
          have h2 : 0 ≤ 1 / (18 * S_c) * (sumPre 1 w : ℝ) := by positivity
          linarith
    · simp only [hge, ↓reduceIte]
      split_ifs <;> positivity
  have hE1'_lam_ge : (40 / 1000 : ℝ) * p ≤ ∑ w ∈ E1', gwTrajProb lam 1 (List.ofFn w) := by
    have h1 := nhExpect_const_mul (1 / ((55 / 10 : ℝ) * μ_c)) 0 1 s₀ hmean.1
    have h2 := nhExpect_const_mul (1 / (18 * S_c)) 0 1 s₀ hsumPre.1
    have h01 := nhExpect_add 0 1 s₀ hE1'_ind.1 h1.1
    have h012 := nhExpect_add 0 1 s₀ h01.1 h2.1
    have hmono := nhExpect_mono (fun _ => hlam0.le) 0 1 s₀ hmarkov_ptwise hindLow_sum h012.1
    rw [h012.2, h01.2, hE1'_ind.2, h1.2, h2.2, hmean_val, hsumPre_val] at hmono
    have hW_eq : 1 / ((55 / 10 : ℝ) * μ_c) * lam ^ s₀ = p / (55 / 10 : ℝ) := by
      dsimp only [μ_c]; field_simp [hp_pos.ne', (pow_pos hlam0 s₀).ne']
    have hS_eq : 1 / (18 * S_c) * ((lam ^ s₀ - 1) / (lam - 1)) = p / 18 := by
      dsimp only [S_c]
      have hne1 : lam ^ s₀ - 1 ≠ 0 := by linarith
      have hne2 : lam - 1 ≠ 0 := by linarith
      field_simp [hp_pos.ne', hne1, hne2]
    rw [hW_eq, hS_eq] at hmono
    have hsum_eq : ∑ w ∈ E1', nhTrajProb (fun _ => lam) 0 1 s₀ w * 1 =
        ∑ w ∈ E1', gwTrajProb lam 1 (List.ofFn w) := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [mul_one, nhTrajProb_const_eq_gwTrajProb]
    rw [hsum_eq] at hmono
    nlinarith
  -- Pointwise Radon–Nikodym transfer from `GW(lam)` to `GW(1)` on `E1'`
  have hRN_factor : ∀ w ∈ E1',
      Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)) * gwTrajProb lam 1 (List.ofFn w) ≤
        gwTrajProb 1 1 (List.ofFn w) := by
    intro w hw
    have hrn := lemma7_3a_rn_lower hlam1.le 1 (List.ofFn w)
    have hlast_eq : (List.ofFn w).getLastD 1 = lastVal 1 w := by
      have hgen : ∀ (k₀ t : ℕ) (v : Fin t → ℕ), (List.ofFn v).getLastD k₀ = lastVal k₀ v := by
        intro k₀ t
        induction t generalizing k₀ with
        | zero => intro _; simp [lastVal]
        | succ t ih =>
          intro v
          rw [List.ofFn_succ, List.getLastD_cons, ih (v 0) (fun i => v i.succ)]
          cases t with
          | zero => simp [lastVal]
          | succ t' => simp [lastVal, Fin.succ_last]
      exact hgen 1 s₀ w
    rw [hlast_eq] at hrn
    have h1_ge : (1 : ℝ) ≤ lam ^ (1 : ℤ) := by simp [hlam1.le]
    have hW_hi : (lastVal 1 w : ℝ) ≤ (55 / 10 : ℝ) * μ_c := ((hmem_E1'_iff w).mp hw).2.1
    have hW_exp : Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)) ≤ lam ^ (-(lastVal 1 w : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      have hlam_pow_W : lam ^ (lastVal 1 w) ≤ Real.exp ((325 / 100 : ℝ) * (Real.exp a - 1)) := by
        have hle1 : lam ≤ Real.exp (a / (s₀ : ℝ)) := by
          dsimp only [lam]; linarith [Real.add_one_le_exp (a / (s₀ : ℝ))]
        calc lam ^ (lastVal 1 w)
            ≤ (Real.exp (a / (s₀ : ℝ))) ^ (lastVal 1 w) := pow_le_pow_left₀ hlam0.le hle1 _
          _ = Real.exp ((lastVal 1 w : ℝ) * (a / (s₀ : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp ((325 / 100 : ℝ) * (Real.exp a - 1)) := by
              apply Real.exp_le_exp.mpr
              have h1 : (lastVal 1 w : ℝ) * (a / (s₀ : ℝ)) ≤
                  (55 / 10 : ℝ) * ((5905 / 10000 : ℝ) * f_a * (s₀ : ℝ)) * (a / (s₀ : ℝ)) := by
                gcongr; nlinarith
              have h2 : (55 / 10 : ℝ) * ((5905 / 10000 : ℝ) * f_a * (s₀ : ℝ)) * (a / (s₀ : ℝ)) =
                  (55 / 10 : ℝ) * (5905 / 10000 : ℝ) * (Real.exp a - 1) := by
                dsimp only [f_a]; field_simp [hs₀_pos.ne', ha_pos.ne']
              nlinarith
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ (pow_pos hlam0 _) hlam_pow_W
    have hfac_le : Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)) ≤
        lam ^ (1 : ℤ) * lam ^ (-(lastVal 1 w : ℤ)) := by
      calc Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1))
          = 1 * Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)) := (one_mul _).symm
        _ ≤ lam ^ (1 : ℤ) * lam ^ (-(lastVal 1 w : ℤ)) :=
            mul_le_mul h1_ge hW_exp (Real.exp_pos _).le (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_right hfac_le (gwTrajProb_nonneg hlam0.le 1 _)) hrn
  have hp_ge_a : (67 / 1000 : ℝ) * a / (s₀ : ℝ) ≤ (40 / 1000 : ℝ) * p := by
    have hlmz_le : lam - lam ^ (-(s₀ : ℤ)) ≤ 10025 / 10000 := by
      have : 0 < lam ^ (-(s₀ : ℤ)) := zpow_pos hlam0 _
      linarith
    have h1 : (lam - 1) / ((588 / 1000 : ℝ) * (10025 / 10000 : ℝ)) ≤ p := by
      refine le_trans ?_ hp_lo
      have hlmz_pos : 0 < lam - lam ^ (-(s₀ : ℤ)) := by
        have : lam ^ (-(s₀ : ℤ)) ≤ 1 / 2 := by
          rw [zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hlam0 s₀)]; linarith
        linarith
      exact div_le_div_of_nonneg_left (by linarith only [hlam1]) (by positivity)
        (mul_le_mul_of_nonneg_left hlmz_le (by norm_num))
    rw [hlam_sub] at h1
    have h2 : (67 / 1000 : ℝ) * a / (s₀ : ℝ) ≤
        (40 / 1000 : ℝ) * ((a / (s₀ : ℝ)) / ((588 / 1000 : ℝ) * (10025 / 10000 : ℝ))) := by
      have hcoef : (67 / 1000 : ℝ) ≤ (40 / 1000 : ℝ) / ((588 / 1000 : ℝ) * (10025 / 10000 : ℝ)) := by norm_num
      have hrew : (40 / 1000 : ℝ) * ((a / (s₀ : ℝ)) / ((588 / 1000 : ℝ) * (10025 / 10000 : ℝ))) =
          ((40 / 1000 : ℝ) / ((588 / 1000 : ℝ) * (10025 / 10000 : ℝ))) * (a / (s₀ : ℝ)) := by ring
      rw [hrew, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (div_pos ha_pos hs₀_pos).le
    linarith only [h1, h2]
  calc (67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1))
      ≤ ((40 / 1000 : ℝ) * p) * Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)) :=
        mul_le_mul_of_nonneg_right hp_ge_a (Real.exp_pos _).le
    _ ≤ (∑ w ∈ E1', gwTrajProb lam 1 (List.ofFn w)) * Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)) :=
        mul_le_mul_of_nonneg_right hE1'_lam_ge (Real.exp_pos _).le
    _ = ∑ w ∈ E1', Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)) * gwTrajProb lam 1 (List.ofFn w) := by
        rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ w ∈ E1', gwTrajProb 1 1 (List.ofFn w) := Finset.sum_le_sum hRN_factor
    _ ≤ ∑ w ∈ E1, gwTrajProb 1 1 (List.ofFn w) :=
        Finset.sum_le_sum_of_subset_of_nonneg hE1'_sub (fun w _ _ => gwTrajProb_nonneg zero_le_one 1 _)

/-- Two-way branching convolution for `GW(1)`: summing `gwTrajProb 1 k_a u * gwTrajProb 1 k_b (w - u)`
over `u ≤ w` equals `gwTrajProb 1 (k_a + k_b) w`. -/
private lemma gwTrajProb_conv_add :
    ∀ (t k_a k_b : ℕ) (w : Fin t → ℕ),
      ∑ u ∈ Fintype.piFinset (fun i : Fin t => Finset.range (w i + 1)),
        gwTrajProb 1 k_a (List.ofFn u) *
          gwTrajProb 1 k_b (List.ofFn (fun i => w i - u i)) =
      gwTrajProb 1 (k_a + k_b) (List.ofFn w)
  | 0, k_a, k_b, w => by
      simp [gwTrajProb]
  | t + 1, k_a, k_b, w => by
      have hsplit :
          ∑ u ∈ Fintype.piFinset (fun i : Fin (t + 1) => Finset.range (w i + 1)),
            gwTrajProb 1 k_a (List.ofFn u) *
              gwTrajProb 1 k_b (List.ofFn (fun i => w i - u i)) =
          ∑ u₀ ∈ Finset.range (w 0 + 1),
            ∑ u' ∈ Fintype.piFinset (fun i : Fin t => Finset.range (w i.succ + 1)),
              (poisProb (1 * (k_a : ℝ)) u₀ * poisProb (1 * (k_b : ℝ)) (w 0 - u₀)) *
              (gwTrajProb 1 u₀ (List.ofFn u') *
                gwTrajProb 1 (w 0 - u₀) (List.ofFn (fun i => w i.succ - u' i))) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun u _ => (u 0, fun i : Fin t => u i.succ)) ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Fintype.mem_piFinset, Finset.mem_range] at hu
          simp only [Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset]
          exact ⟨hu 0, fun i => hu i.succ⟩
        · intro u₁ _ u₂ _ h
          have h0 : u₁ 0 = u₂ 0 := congr_arg Prod.fst h
          have h' := congr_arg Prod.snd h
          ext i; refine Fin.cases h0 (fun i' => congr_fun h' i') i
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset] at hp
          refine ⟨Fin.cons p.1 p.2, ?_, by ext <;> simp⟩
          simp only [Fintype.mem_piFinset, Finset.mem_range]
          intro i; refine Fin.cases hp.1 hp.2 i
        · intro u _
          simp only [List.ofFn_succ, gwTrajProb]; ring
      rw [hsplit]
      have hinner : ∀ u₀ ∈ Finset.range (w 0 + 1),
          ∑ u' ∈ Fintype.piFinset (fun i : Fin t => Finset.range (w i.succ + 1)),
            (poisProb (1 * (k_a : ℝ)) u₀ * poisProb (1 * (k_b : ℝ)) (w 0 - u₀)) *
            (gwTrajProb 1 u₀ (List.ofFn u') *
              gwTrajProb 1 (w 0 - u₀) (List.ofFn (fun i => w i.succ - u' i))) =
          (poisProb (1 * (k_a : ℝ)) u₀ * poisProb (1 * (k_b : ℝ)) (w 0 - u₀)) *
            gwTrajProb 1 (w 0) (List.ofFn (fun i : Fin t => w i.succ)) := by
        intro u₀ hu₀
        rw [← Finset.mul_sum, gwTrajProb_conv_add t u₀ (w 0 - u₀) (fun i => w i.succ)]
        have hle : u₀ ≤ w 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu₀)
        rw [Nat.add_sub_of_le hle]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
      simp only [one_mul, List.ofFn_succ, gwTrajProb]
      rw [poisProb_conv (k_a : ℝ) (k_b : ℝ) (w 0)]
      push_cast; rfl

/-- `k₀`-way branching convolution for `GW(1)`: for `k₀ ≥ 1`, summing `∏ j, gwTrajProb 1 1 (u j)`
over all `u : Fin k₀ → (Fin t → ℕ)` with pointwise sum `w` equals `gwTrajProb 1 k₀ w`. -/
private lemma gwTrajProb_conv_fin (t : ℕ) :
    ∀ (k₀ : ℕ) (w : Fin t → ℕ),
      (∑ u ∈ (Fintype.piFinset (fun _ : Fin k₀ => Fintype.piFinset (fun i : Fin t => Finset.range (w i + 1)))).filter
          (fun u => ∀ i : Fin t, ∑ j : Fin k₀, u j i = w i),
        ∏ j : Fin k₀, gwTrajProb 1 1 (List.ofFn (u j))) =
      gwTrajProb 1 k₀ (List.ofFn w)
  | 0, w => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
      by_cases hw : ∀ i : Fin t, 0 = w i
      · have hcard : ((Fintype.piFinset (fun _ : Fin 0 => Fintype.piFinset (fun i : Fin t => Finset.range (w i + 1)))).filter
            (fun _ => ∀ i : Fin t, (0 : ℕ) = w i)).card = 1 := by
          refine Finset.card_eq_one.mpr ⟨Fin.elim0, ?_⟩
          ext u
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
          exact ⟨fun _ => Subsingleton.elim u Fin.elim0, fun hu => ⟨fun j => Fin.elim0 j, hw⟩⟩
        rw [hcard, Nat.cast_one]
        clear hcard
        induction t with
        | zero => simp [gwTrajProb]
        | succ t ih =>
          simp only [List.ofFn_succ, gwTrajProb, Nat.cast_zero, mul_zero, ← hw 0, poisProb_zero,
            neg_zero, Real.exp_zero, one_mul]
          exact ih (fun i => w i.succ) (fun i => hw i.succ)
      · have hcard : ((Fintype.piFinset (fun _ : Fin 0 => Fintype.piFinset (fun i : Fin t => Finset.range (w i + 1)))).filter
            (fun _ => ∀ i : Fin t, (0 : ℕ) = w i)).card = 0 := by
          simp [hw]
        rw [hcard, Nat.cast_zero]
        push Not at hw
        obtain ⟨i₀, hi₀⟩ := hw
        have hzero : ∀ (t' : ℕ) (w' : Fin t' → ℕ), (∃ i, w' i ≠ 0) → gwTrajProb 1 0 (List.ofFn w') = 0 := by
          intro t'
          induction t' with
          | zero => intro w' ⟨i, _⟩; exact Fin.elim0 i
          | succ t' ih =>
            intro w' ⟨i, hi⟩
            simp only [List.ofFn_succ, gwTrajProb, Nat.cast_zero, mul_zero]
            by_cases h0 : w' 0 = 0
            · rw [h0]
              refine Fin.cases (fun h => absurd h0 h) (fun i' hi' => ?_) i hi
              rw [ih (fun j => w' j.succ) ⟨i', hi'⟩, mul_zero]
            · unfold poisProb
              rw [zero_pow h0, mul_zero, zero_div, zero_mul]
        exact (hzero t w ⟨i₀, hi₀.symm⟩).symm
  | k₀ + 1, w => by
      have hconv := gwTrajProb_conv_add t 1 k₀ w
      rw [show (1 : ℕ) + k₀ = k₀ + 1 by omega] at hconv
      rw [← hconv]
      have hrew : ∀ a ∈ Fintype.piFinset (fun i : Fin t => Finset.range (w i + 1)),
          gwTrajProb 1 1 (List.ofFn a) * gwTrajProb 1 k₀ (List.ofFn (fun i => w i - a i)) =
          ∑ u' ∈ (Fintype.piFinset (fun _ : Fin k₀ => Fintype.piFinset (fun i : Fin t => Finset.range (w i - a i + 1)))).filter
              (fun u' => ∀ i : Fin t, ∑ j : Fin k₀, u' j i = w i - a i),
            gwTrajProb 1 1 (List.ofFn a) * ∏ j : Fin k₀, gwTrajProb 1 1 (List.ofFn (u' j)) := by
        intro a _
        rw [← gwTrajProb_conv_fin t k₀ (fun i => w i - a i), Finset.mul_sum]
      rw [Finset.sum_congr rfl hrew, Finset.sum_sigma']
      refine Finset.sum_bij (fun u _ => ⟨u 0, fun j => u j.succ⟩) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hu
        simp only [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_filter]
        refine ⟨fun i => hu.1 0 i, ⟨fun j i => ?_, fun i => ?_⟩⟩
        · have hsum_i := hu.2 i
          rw [Fin.sum_univ_succ] at hsum_i
          have hjle : u j.succ i ≤ ∑ j' : Fin k₀, u j'.succ i :=
            Finset.single_le_sum (f := fun j' : Fin k₀ => u j'.succ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        · have hsum_i := hu.2 i
          rw [Fin.sum_univ_succ] at hsum_i
          omega
      · intro u₁ _ u₂ _ h
        have h0 : u₁ 0 = u₂ 0 := congr_arg Sigma.fst h
        have h' : (fun j : Fin k₀ => u₁ j.succ) = (fun j : Fin k₀ => u₂ j.succ) :=
          eq_of_heq (Sigma.mk.inj_iff.mp h).2
        ext j i
        refine Fin.cases (congr_fun h0 i) (fun j' => congr_fun (congr_fun h' j') i) j
      · intro p hp
        simp only [Finset.mem_sigma, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_filter] at hp
        refine ⟨Fin.cons p.1 p.2, ?_, by ext <;> simp⟩
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨fun j i => ?_, fun i => ?_⟩
        · refine Fin.cases (hp.1 i) (fun j' => ?_) j
          simp only [Fin.cons_succ]
          have := hp.2.1 j' i
          have := hp.1 i
          omega
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have := hp.2.2 i
          have := hp.1 i
          omega
      · intro u _
        rw [Fin.prod_univ_succ]

/-- Helper: `sumPre` is additive across `k₀` trees. -/
private lemma sumPre_fin_sum :
    ∀ (t k₀ : ℕ) (u : Fin k₀ → (Fin t → ℕ)),
      sumPre k₀ (fun i : Fin t => ∑ j : Fin k₀, u j i) = ∑ j : Fin k₀, sumPre 1 (u j)
  | 0, _, _ => by simp [sumPre]
  | t + 1, k₀, u => by
      simp only [sumPre]
      have hrec : sumPre (∑ j : Fin k₀, u j 0) (fun i : Fin t => ∑ j : Fin k₀, u j i.succ) =
          ∑ j : Fin k₀, sumPre (u j 0) (fun i : Fin t => u j i.succ) := by
        -- Generalize `k₀` to arbitrary initial vector `c : Fin k₀ → ℕ`
        have hgen : ∀ (t' : ℕ) (c : Fin k₀ → ℕ) (v : Fin k₀ → (Fin t' → ℕ)),
            sumPre (∑ j : Fin k₀, c j) (fun i : Fin t' => ∑ j : Fin k₀, v j i) =
              ∑ j : Fin k₀, sumPre (c j) (v j) := by
          intro t'
          induction t' with
          | zero => intro _ _; simp [sumPre]
          | succ t' ih =>
            intro c v
            simp only [sumPre, Finset.sum_add_distrib]
            rw [ih (fun j => v j 0) (fun j i => v j i.succ)]
        exact hgen t (fun j => u j 0) (fun j i => u j i.succ)
      rw [hrec, Finset.sum_add_distrib]
      simp

/-- Helper: `lastVal` is additive across `k₀` trees (for `t ≥ 1`). -/
private lemma lastVal_fin_sum {t : ℕ} (ht : 1 ≤ t) (k₀ : ℕ) (u : Fin k₀ → (Fin t → ℕ)) :
    lastVal k₀ (fun i : Fin t => ∑ j : Fin k₀, u j i) = ∑ j : Fin k₀, lastVal 1 (u j) := by
  cases t with
  | zero => omega
  | succ t' => simp [lastVal]

/-- Lemma 7.3a(3): Disjoint `k₀`-tree Stage-1 lower bound for `1 ≤ k₀ ≤ 0.05 s₀`. -/
lemma lemma7_3a_k0_trees_lower {a : ℝ} (ha : 1 ≤ a) {s₀ k₀ : ℕ}
    (hs₀_1000 : 1000 ≤ s₀) (hs₀_a : 200 * (a ^ 2 + 1) ≤ (s₀ : ℝ))
    (hk₀_pos : 1 ≤ k₀) (hk₀_le : (k₀ : ℝ) ≤ (5 / 100 : ℝ) * (s₀ : ℝ)) :
    let f_a : ℝ := (Real.exp a - 1) / a
    let s_a : ℝ := (Real.exp a - 1) * (1 - Real.exp (-a)) / a ^ 2
    let Ek0 : Finset (Fin s₀ → ℕ) :=
      (Fintype.piFinset (fun _ : Fin s₀ => Finset.range (Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ) + 4 * (k₀ : ℝ) * (s₀ : ℝ)) + 2))).filter
        (fun w =>
          (123 / 1000 : ℝ) * f_a * (s₀ : ℝ) ≤ (lastVal k₀ w : ℝ) ∧
          (lastVal k₀ w : ℝ) ≤ (325 / 100 : ℝ) * f_a * (s₀ : ℝ) ∧
          (sumPre k₀ w : ℝ) ≤ ((184 / 10 : ℝ) * s_a + (21 / 100 : ℝ)) * (s₀ : ℝ) ^ 2)
    (44 / 100 : ℝ) * (k₀ : ℝ) *
      ((67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1))) ≤
      ∑ w ∈ Ek0, gwTrajProb 1 k₀ (List.ofFn w) := by
  intro f_a s_a Ek0
  have hs₀_pos : 1 ≤ s₀ := by omega
  have hs₀R_pos : (0 : ℝ) < (s₀ : ℝ) := by positivity
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hfa_pos : 0 < f_a := div_pos (by linarith [Real.one_lt_exp_iff.mpr ha_pos]) ha_pos
  have hsa_pos : 0 < s_a := by
    have h1 : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha_pos
    have h2 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact div_pos (mul_pos (by linarith) (by linarith)) (pow_pos ha_pos 2)
  let B1 : ℕ := Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ)) + 2
  let E1 : Finset (Fin s₀ → ℕ) :=
    (Fintype.piFinset (fun _ : Fin s₀ => Finset.range B1)).filter (fun w =>
      (123 / 1000 : ℝ) * f_a * (s₀ : ℝ) ≤ (lastVal 1 w : ℝ) ∧
      (lastVal 1 w : ℝ) ≤ (325 / 100 : ℝ) * f_a * (s₀ : ℝ) ∧
      (sumPre 1 w : ℝ) ≤ (184 / 10 : ℝ) * s_a * (s₀ : ℝ) ^ 2)
  have hE1_ge := lemma7_3a_single_tree_lower ha hs₀_1000 hs₀_a
  -- Extinction + small-total-mass event `D` for `k₀ - 1` trees
  let BD : ℕ := 4 * k₀ * s₀ + 1
  let D : Finset (Fin s₀ → ℕ) :=
    (Fintype.piFinset (fun _ : Fin s₀ => Finset.range BD)).filter (fun v =>
      lastVal (k₀ - 1) v = 0 ∧ sumPre (k₀ - 1) v ≤ 4 * k₀ * s₀)
  have hcoord_le : ∀ (c t : ℕ) (v : Fin t → ℕ) (i : Fin t), v i ≤ sumPre c v + lastVal c v := by
    intro c t
    induction t generalizing c with
    | zero => intro v i; exact Fin.elim0 i
    | succ t ih =>
      intro v i
      refine Fin.cases ?_ ?_ i
      · cases t with
        | zero => simp [lastVal]
        | succ t' =>
          simp only [sumPre]
          have h0 : v 0 ≤ sumPre (v 0) (fun j => v j.succ) := by simp [sumPre]
          omega
      · intro i'
        have hrec := ih (v 0) (fun j => v j.succ) i'
        cases t with
        | zero => exact Fin.elim0 i'
        | succ t' =>
          simp only [sumPre, lastVal] at hrec ⊢
          have hfl : (Fin.last t').succ = Fin.last (t' + 1) := Fin.succ_last t'
          rw [hfl] at hrec
          omega
  have hD_ge : (44 / 100 : ℝ) ≤ ∑ v ∈ D, gwTrajProb 1 (k₀ - 1) (List.ofFn v) := by
    have hext := gw_extinct_prob zero_lt_one 0 (k₀ - 1) s₀
    have hsumP := gw_sumPre_mean 1 0 (k₀ - 1) s₀
    have hD_ind := nhExpect_finset_indicator (u := fun _ => (1 : ℝ)) 0 (k₀ - 1) s₀ D (fun _ => (1 : ℝ))
    have hpt : ∀ v : Fin s₀ → ℕ,
        (if lastVal (k₀ - 1) v = 0 then (1 : ℝ) else 0) ≤
          (if v ∈ D then (1 : ℝ) else 0) + (1 / (4 * (k₀ : ℝ) * (s₀ : ℝ))) * (sumPre (k₀ - 1) v : ℝ) := by
      intro v
      by_cases hz : lastVal (k₀ - 1) v = 0
      · simp only [hz, ↓reduceIte]
        by_cases hS : sumPre (k₀ - 1) v ≤ 4 * k₀ * s₀
        · have hvD : v ∈ D := by
            simp only [D, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
            refine ⟨fun i => ?_, hz, hS⟩
            have := hcoord_le (k₀ - 1) s₀ v i; omega
          simp only [hvD, ↓reduceIte]
          have : 0 ≤ (1 / (4 * (k₀ : ℝ) * (s₀ : ℝ))) * (sumPre (k₀ - 1) v : ℝ) := by positivity
          linarith
        · have hS_gt : 4 * k₀ * s₀ < sumPre (k₀ - 1) v := by omega
          have h1 : (1 : ℝ) ≤ (1 / (4 * (k₀ : ℝ) * (s₀ : ℝ))) * (sumPre (k₀ - 1) v : ℝ) := by
            rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
            exact_mod_cast hS_gt.le
          have h2 : 0 ≤ (if v ∈ D then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
      · simp only [hz, ↓reduceIte]
        have h1 : 0 ≤ (if v ∈ D then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have h2 : 0 ≤ (1 / (4 * (k₀ : ℝ) * (s₀ : ℝ))) * (sumPre (k₀ - 1) v : ℝ) := by positivity
        linarith
    have hmul := nhExpect_const_mul (1 / (4 * (k₀ : ℝ) * (s₀ : ℝ))) 0 (k₀ - 1) s₀ hsumP.1
    have hadd := nhExpect_add 0 (k₀ - 1) s₀ hD_ind.1 hmul.1
    have hmono := nhExpect_mono (fun _ => zero_le_one) 0 (k₀ - 1) s₀ hpt hext.1 hadd.1
    rw [hext.2, hadd.2, hD_ind.2, hmul.2, hsumP.2] at hmono
    have hsum_eq : ∑ v ∈ D, nhTrajProb (fun _ => (1 : ℝ)) 0 (k₀ - 1) s₀ v * 1 =
        ∑ v ∈ D, gwTrajProb 1 (k₀ - 1) (List.ofFn v) := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [mul_one, nhTrajProb_const_eq_gwTrajProb]
    rw [hsum_eq] at hmono
    have hsurv1 : gwSurvProb 1 s₀ ≤ 2 / (s₀ : ℝ) := by
      have h := gwSurvProb_one_le s₀
      have h2 : 2 / ((s₀ : ℝ) + 2) ≤ 2 / (s₀ : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hs₀R_pos (by linarith)
      linarith
    have hext_ge : (9 / 10 : ℝ) ≤ (1 - gwSurvProb 1 s₀) ^ (k₀ - 1) := by
      have hp01 := gwSurvProb_pos_and_le_one zero_lt_one s₀
      have hbern : 1 - ((k₀ - 1 : ℕ) : ℝ) * gwSurvProb 1 s₀ ≤ (1 - gwSurvProb 1 s₀) ^ (k₀ - 1) := by
        have h := one_add_mul_le_pow (a := -gwSurvProb 1 s₀) (by linarith [hp01.2]) (k₀ - 1)
        simpa [sub_eq_add_neg, mul_neg] using h
      have hmul_le : ((k₀ - 1 : ℕ) : ℝ) * gwSurvProb 1 s₀ ≤ 1 / 10 := by
        have hk_le : ((k₀ - 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast Nat.sub_le k₀ 1
        calc ((k₀ - 1 : ℕ) : ℝ) * gwSurvProb 1 s₀
            ≤ (k₀ : ℝ) * (2 / (s₀ : ℝ)) := mul_le_mul hk_le hsurv1 hp01.1.le (by positivity)
          _ ≤ ((5 / 100 : ℝ) * (s₀ : ℝ)) * (2 / (s₀ : ℝ)) := by gcongr
          _ = 1 / 10 := by field_simp [hs₀R_pos.ne']; norm_num
      linarith
    have hmarkov_le : 1 / (4 * (k₀ : ℝ) * (s₀ : ℝ)) * (((k₀ - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range s₀, (1 : ℝ) ^ i) ≤ 1 / 4 := by
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hk_le : ((k₀ - 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast Nat.sub_le k₀ 1
      have hrew : 1 / (4 * (k₀ : ℝ) * (s₀ : ℝ)) * (((k₀ - 1 : ℕ) : ℝ) * (s₀ : ℝ)) =
          ((k₀ - 1 : ℕ) : ℝ) / (4 * (k₀ : ℝ)) := by
        field_simp [hs₀R_pos.ne', show (k₀ : ℝ) ≠ 0 by positivity]
      rw [hrew, div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- Now lift `(E1, D)` to `Ek0` via `k₀`-way disjoint tree union and `gwTrajProb_conv_fin`
  let Btot : ℕ := Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ) + 4 * (k₀ : ℝ) * (s₀ : ℝ)) + 2
  let Uall : Finset (Fin k₀ → (Fin s₀ → ℕ)) :=
    Fintype.piFinset (fun _ : Fin k₀ => Fintype.piFinset (fun _ : Fin s₀ => Finset.range Btot))
  let F : Fin k₀ → Finset (Fin k₀ → (Fin s₀ → ℕ)) := fun idx =>
    Uall.filter (fun u =>
      u idx ∈ E1 ∧
      (∀ j : Fin k₀, j ≠ idx → lastVal 1 (u j) = 0) ∧
      (∑ j ∈ Finset.univ.erase idx, sumPre 1 (u j)) ≤ 4 * k₀ * s₀)
  have hF_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k₀)) F := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hui huj
    have h1 : u i ∈ E1 := (Finset.mem_filter.mp hui).2.1
    have hpos : (123 / 1000 : ℝ) * f_a * (s₀ : ℝ) ≤ (lastVal 1 (u i) : ℝ) :=
      (Finset.mem_filter.mp h1).2.1
    have hz : lastVal 1 (u i) = 0 := (Finset.mem_filter.mp huj).2.2.1 i hij
    rw [hz, Nat.cast_zero] at hpos
    have : 0 < (123 / 1000 : ℝ) * f_a * (s₀ : ℝ) := by positivity
    linarith
  -- For each `idx`, `∑ u ∈ F idx, ∏ j, gwTrajProb 1 1 (u j) = (∑ E1) * (∑ D)`
  have hF_eval : ∀ idx : Fin k₀,
      ∑ u ∈ F idx, (∏ j : Fin k₀, gwTrajProb 1 1 (List.ofFn (u j))) =
        (∑ w₁ ∈ E1, gwTrajProb 1 1 (List.ofFn w₁)) *
          (∑ v ∈ D, gwTrajProb 1 (k₀ - 1) (List.ofFn v)) := by
    intro idx
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    -- Re-index `Fin k₀` as `idx` + `Fin (k₀ - 1)` via an equiv `e : Fin k₀ ≃ Option (Fin (k₀ - 1))`
    let e : Fin k₀ ≃ Option (Fin (k₀ - 1)) := by
      have hcard : Fintype.card (Fin k₀) = Fintype.card (Option (Fin (k₀ - 1))) := by
        simp; omega
      exact (Fintype.equivOfCardEq hcard).trans (Equiv.swap ((Fintype.equivOfCardEq hcard) idx) none)
    have he_idx : e idx = none := by simp [e]
    -- Use `gwTrajProb_conv_fin` on the `k₀ - 1` remaining coordinates for each `(w₁, v) ∈ E1 ×ˢ D`
    have hD_expand : ∀ p ∈ E1 ×ˢ D,
        gwTrajProb 1 1 (List.ofFn p.1) * gwTrajProb 1 (k₀ - 1) (List.ofFn p.2) =
        ∑ u' ∈ (Fintype.piFinset (fun _ : Fin (k₀ - 1) => Fintype.piFinset (fun i : Fin s₀ => Finset.range (p.2 i + 1)))).filter
            (fun u' => ∀ i : Fin s₀, ∑ j : Fin (k₀ - 1), u' j i = p.2 i),
          gwTrajProb 1 1 (List.ofFn p.1) * ∏ j : Fin (k₀ - 1), gwTrajProb 1 1 (List.ofFn (u' j)) := by
      intro p _
      rw [← gwTrajProb_conv_fin s₀ (k₀ - 1) p.2, Finset.mul_sum]
    rw [Finset.sum_congr rfl hD_expand, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun u _ => ⟨(u idx, fun i : Fin s₀ => ∑ j : Fin (k₀ - 1), u (e.symm (some j)) i),
        fun j : Fin (k₀ - 1) => u (e.symm (some j))⟩) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [F, Finset.mem_filter] at hu
      obtain ⟨_, huE1, hzero, hsumS⟩ := hu
      simp only [Finset.mem_sigma, Finset.mem_product, D, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_range]
      have hne_idx : ∀ j : Fin (k₀ - 1), e.symm (some j) ≠ idx := by
        intro j h; have := congr_arg e h; simp [he_idx] at this
      have herase : Finset.univ.image (fun j : Fin (k₀ - 1) => e.symm (some j)) = Finset.univ.erase idx := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · rintro ⟨j, rfl⟩; exact hne_idx j
        · intro hx
          cases h : e x with
          | none => exact absurd (e.injective (h.trans he_idx.symm)) hx
          | some j => exact ⟨j, by rw [← h, Equiv.symm_apply_apply]⟩
      have hsum_erase : ∑ j : Fin (k₀ - 1), sumPre 1 (u (e.symm (some j))) =
          ∑ x ∈ Finset.univ.erase idx, sumPre 1 (u x) := by
        rw [← herase, Finset.sum_image]
        intro a _ b _ hab
        exact Option.some.inj (e.symm.injective hab)
      have hv_last : lastVal (k₀ - 1) (fun i : Fin s₀ => ∑ j : Fin (k₀ - 1), u (e.symm (some j)) i) = 0 := by
        rw [lastVal_fin_sum hs₀_pos]
        exact Finset.sum_eq_zero (fun j _ => hzero _ (hne_idx j))
      have hv_sum : sumPre (k₀ - 1) (fun i : Fin s₀ => ∑ j : Fin (k₀ - 1), u (e.symm (some j)) i) ≤ 4 * k₀ * s₀ := by
        rw [sumPre_fin_sum, hsum_erase]; exact hsumS
      refine ⟨⟨huE1, ⟨fun i => ?_, hv_last, hv_sum⟩⟩, ⟨fun j i => ?_, fun _ => trivial⟩⟩
      · have hle := hcoord_le (k₀ - 1) s₀ (fun i => ∑ j : Fin (k₀ - 1), u (e.symm (some j)) i) i
        omega
      · have hjle : u (e.symm (some j)) i ≤ ∑ j' : Fin (k₀ - 1), u (e.symm (some j')) i :=
          Finset.single_le_sum (f := fun j' : Fin (k₀ - 1) => u (e.symm (some j')) i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
    · intro u₁ _ u₂ _ h
      have h1 : u₁ idx = u₂ idx := congr_arg (fun q => q.1.1) h
      have h2 : (fun j : Fin (k₀ - 1) => u₁ (e.symm (some j))) = (fun j : Fin (k₀ - 1) => u₂ (e.symm (some j))) :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      ext x i
      cases hx : e x with
      | none =>
        have : x = idx := e.injective (hx.trans he_idx.symm)
        subst this; exact congr_fun h1 i
      | some j =>
        have hx' : x = e.symm (some j) := by rw [← hx, Equiv.symm_apply_apply]
        rw [hx']; exact congr_fun (congr_fun h2 j) i
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_product, D, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hq
      obtain ⟨⟨hq1, ⟨hv_box, hv_last, hv_sum⟩⟩, ⟨hu'_box, hu'_sum⟩⟩ := hq
      let u : Fin k₀ → (Fin s₀ → ℕ) := fun x =>
        match e x with
        | none => q.1.1
        | some j => q.2 j
      have hu_idx : u idx = q.1.1 := by simp [u, he_idx]
      have hu_some : ∀ j : Fin (k₀ - 1), u (e.symm (some j)) = q.2 j := by
        intro j; simp [u]
      refine ⟨u, ?_, ?_⟩
      · simp only [F, Finset.mem_filter, Uall, Fintype.mem_piFinset, Finset.mem_range]
        have hB1_le : B1 ≤ Btot := by
          dsimp only [B1, Btot]
          have : Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ)) ≤
              Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ) + 4 * (k₀ : ℝ) * (s₀ : ℝ)) :=
            Nat.floor_mono (by linarith [show 0 ≤ 4 * (k₀ : ℝ) * (s₀ : ℝ) by positivity])
          omega
        have hBD_le : BD ≤ Btot := by
          dsimp only [BD, Btot]
          have : 4 * k₀ * s₀ ≤ Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ) + 4 * (k₀ : ℝ) * (s₀ : ℝ)) := by
            rw [Nat.le_floor_iff (by positivity)]
            push_cast
            have : 0 ≤ 19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ) := by positivity
            linarith
          omega
        have hlast_zero : ∀ j : Fin (k₀ - 1), lastVal 1 (q.2 j) = 0 := by
          have hsum_eq : ∑ j : Fin (k₀ - 1), lastVal 1 (q.2 j) = 0 := by
            rw [← lastVal_fin_sum hs₀_pos]
            have hfun : (fun i : Fin s₀ => ∑ j : Fin (k₀ - 1), q.2 j i) = q.1.2 := funext hu'_sum
            rw [hfun]; exact hv_last
          exact fun j => (Finset.sum_eq_zero_iff.mp hsum_eq) j (Finset.mem_univ j)
        have herase : Finset.univ.image (fun j : Fin (k₀ - 1) => e.symm (some j)) = Finset.univ.erase idx := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨j, rfl⟩ h; have := congr_arg e h; simp [he_idx] at this
          · intro hx
            cases h : e x with
            | none => exact absurd (e.injective (h.trans he_idx.symm)) hx
            | some j => exact ⟨j, by rw [← h, Equiv.symm_apply_apply]⟩
        refine ⟨fun x i => ?_, by rw [hu_idx]; exact hq1, fun x hx => ?_, ?_⟩
        · cases h : e x with
          | none =>
            have h1 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hq1).1) i
            simp only [Finset.mem_range] at h1
            simp only [u, h]; omega
          | some j =>
            have h1 := hu'_box j i
            have h2 := hv_box i
            simp only [u, h]; omega
        · cases h : e x with
          | none => exact absurd (e.injective (h.trans he_idx.symm)) hx
          | some j => simp only [u, h]; exact hlast_zero j
        · rw [← herase, Finset.sum_image (fun a _ b _ hab => Option.some.inj (e.symm.injective hab))]
          simp only [hu_some]
          rw [← sumPre_fin_sum]
          have hfun : (fun i : Fin s₀ => ∑ j : Fin (k₀ - 1), q.2 j i) = q.1.2 := funext hu'_sum
          rw [hfun]; exact hv_sum
      · exact Sigma.ext (Prod.ext hu_idx (funext (fun i => by simp [hu_some, hu'_sum])))
          (heq_of_eq (funext (fun j => hu_some j)))
    · intro u _
      have hprod : ∏ j : Fin k₀, gwTrajProb 1 1 (List.ofFn (u j)) =
          ∏ opt : Option (Fin (k₀ - 1)), gwTrajProb 1 1 (List.ofFn (u (e.symm opt))) := by
        refine Fintype.prod_equiv e _ _ (fun x => by simp)
      rw [hprod, Fintype.prod_option]
      have : e.symm none = idx := by rw [← he_idx, Equiv.symm_apply_apply]
      rw [this]
  -- Every `u ∈ F idx` maps to `w = ∑ j, u j ∈ Ek0`
  have hmaps : ∀ idx : Fin k₀, ∀ u ∈ F idx,
      (fun i : Fin s₀ => ∑ j : Fin k₀, u j i) ∈ Ek0 := by
    intro idx u hu
    simp only [F, Finset.mem_filter] at hu
    obtain ⟨_, huE1, hzero, hsumS⟩ := hu
    have huE1' := (Finset.mem_filter.mp huE1).2
    have hlast_eq : lastVal k₀ (fun i : Fin s₀ => ∑ j : Fin k₀, u j i) = lastVal 1 (u idx) := by
      rw [lastVal_fin_sum hs₀_pos, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
      have h0 : ∑ j ∈ Finset.univ.erase idx, lastVal 1 (u j) = 0 :=
        Finset.sum_eq_zero (fun j hj => hzero j (Finset.mem_erase.mp hj).1)
      omega
    have hsum_eq : sumPre k₀ (fun i : Fin s₀ => ∑ j : Fin k₀, u j i) =
        sumPre 1 (u idx) + ∑ j ∈ Finset.univ.erase idx, sumPre 1 (u j) := by
      rw [sumPre_fin_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    simp only [Ek0, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · have hle : (∑ j : Fin k₀, u j i : ℝ) ≤
          (sumPre k₀ (fun i => ∑ j : Fin k₀, u j i) : ℝ) +
          (lastVal k₀ (fun i => ∑ j : Fin k₀, u j i) : ℝ) := by
        exact_mod_cast hcoord_le k₀ s₀ (fun i => ∑ j : Fin k₀, u j i) i
      rw [hlast_eq, hsum_eq] at hle
      push_cast at hle
      have hSrest : ∑ j ∈ Finset.univ.erase idx, (sumPre 1 (u j) : ℝ) ≤ 4 * (k₀ : ℝ) * (s₀ : ℝ) := by
        exact_mod_cast hsumS
      have hfl := Nat.lt_floor_add_one (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ) + 4 * (k₀ : ℝ) * (s₀ : ℝ))
      have hlt : ((∑ j : Fin k₀, u j i : ℕ) : ℝ) <
          ((Nat.floor (19 * s_a * (s₀ : ℝ) ^ 2 + 4 * f_a * (s₀ : ℝ) + 4 * (k₀ : ℝ) * (s₀ : ℝ)) + 2 : ℕ) : ℝ) := by
        push_cast; nlinarith [huE1'.2.1, huE1'.2.2]
      exact_mod_cast hlt
    · rw [hlast_eq]; exact huE1'.1
    · rw [hlast_eq]; exact huE1'.2.1
    · rw [hsum_eq]; push_cast
      have hSrest : ∑ j ∈ Finset.univ.erase idx, (sumPre 1 (u j) : ℝ) ≤ 4 * (k₀ : ℝ) * (s₀ : ℝ) := by
        exact_mod_cast hsumS
      have h4ks : 4 * (k₀ : ℝ) * (s₀ : ℝ) ≤ (21 / 100 : ℝ) * (s₀ : ℝ) ^ 2 := by nlinarith
      nlinarith [huE1'.2.2]
  -- Assemble the lower bound
  let Ftot := Finset.univ.biUnion F
  have hFtot_le : ∑ u ∈ Ftot, (∏ j : Fin k₀, gwTrajProb 1 1 (List.ofFn (u j))) ≤
      ∑ w ∈ Ek0, gwTrajProb 1 k₀ (List.ofFn w) := by
    have hsum_w : ∑ w ∈ Ek0, gwTrajProb 1 k₀ (List.ofFn w) =
        ∑ w ∈ Ek0, ∑ u ∈ (Fintype.piFinset (fun _ : Fin k₀ => Fintype.piFinset (fun i : Fin s₀ => Finset.range (w i + 1)))).filter
            (fun u => ∀ i : Fin s₀, ∑ j : Fin k₀, u j i = w i),
          ∏ j : Fin k₀, gwTrajProb 1 1 (List.ofFn (u j)) :=
      Finset.sum_congr rfl (fun w _ => (gwTrajProb_conv_fin s₀ k₀ w).symm)
    rw [hsum_w]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Ftot) (t := Ek0)
      (g := fun u i => ∑ j : Fin k₀, u j i)
      (f := fun u => ∏ j : Fin k₀, gwTrajProb 1 1 (List.ofFn (u j)))
      (fun u hu => by
        rcases Finset.mem_biUnion.mp hu with ⟨idx, _, hidx⟩
        exact hmaps idx u hidx)
    rw [← hfib]
    refine Finset.sum_le_sum (fun w hw => ?_)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ =>
      Finset.prod_nonneg (fun j _ => gwTrajProb_nonneg zero_le_one 1 _))
    intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    refine ⟨?_, fun i => congr_fun hu.2 i⟩
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    intro j i
    have hsum_i : ∑ j' : Fin k₀, u j' i = w i := congr_fun hu.2 i
    have hjle : u j i ≤ ∑ j' : Fin k₀, u j' i :=
      Finset.single_le_sum (f := fun j' : Fin k₀ => u j' i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hFtot_eq : ∑ u ∈ Ftot, (∏ j : Fin k₀, gwTrajProb 1 1 (List.ofFn (u j))) =
      (k₀ : ℝ) * ((∑ w₁ ∈ E1, gwTrajProb 1 1 (List.ofFn w₁)) *
        (∑ v ∈ D, gwTrajProb 1 (k₀ - 1) (List.ofFn v))) := by
    rw [Finset.sum_biUnion hF_disj]
    simp only [hF_eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hFtot_eq] at hFtot_le
  calc (44 / 100 : ℝ) * (k₀ : ℝ) *
        ((67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1)))
      = (k₀ : ℝ) * (((67 / 1000 : ℝ) * a / (s₀ : ℝ) * Real.exp (-(325 / 100 : ℝ) * (Real.exp a - 1))) *
          (44 / 100 : ℝ)) := by ring
    _ ≤ (k₀ : ℝ) * ((∑ w₁ ∈ E1, gwTrajProb 1 1 (List.ofFn w₁)) *
          (∑ v ∈ D, gwTrajProb 1 (k₀ - 1) (List.ofFn v))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hE1_ge hD_ge (by norm_num) ?_) (by positivity)
        exact Finset.sum_nonneg (fun w _ => gwTrajProb_nonneg zero_le_one 1 _)
    _ ≤ ∑ w ∈ Ek0, gwTrajProb 1 k₀ (List.ofFn w) := hFtot_le

/-! ## Layer 6: Stage-2 Non-Homogeneous Poisson Tilt (Lemma 7.3b, Case `c = 0`) -/

private lemma poisProb_eq_zero_iff {lam : ℝ} (_hlam : 0 ≤ lam) (k : ℕ) :
    poisProb lam k = 0 ↔ lam = 0 ∧ k ≠ 0 := by
  unfold poisProb
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_eq_zero_iff, mul_eq_zero]
  simp only [hfac, or_false, (Real.exp_pos (-lam)).ne', false_or, pow_eq_zero_iff']

private lemma poisProb_pos_of_pos_mul {u : ℝ} (hu : 0 < u) (z k : ℕ) :
    poisProb (u * (z : ℝ)) k = 0 ↔ poisProb (1 * (z : ℝ)) k = 0 := by
  rw [poisProb_eq_zero_iff (by positivity), poisProb_eq_zero_iff (by positivity)]
  simp [hu.ne']

/-- Radix-ratio `P_{GW(1)}(w) / Q(w)` (set to `0` when `Q(w) = 0`). -/
private noncomputable def nhRnRatio (u : ℕ → ℝ) (j z t : ℕ) (w : Fin t → ℕ) : ℝ :=
  if nhTrajProb u j z t w = 0 then 0 else nhTrajProb (fun _ => 1) j z t w / nhTrajProb u j z t w

private lemma nhRnRatio_nonneg {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) (j z t : ℕ) (w : Fin t → ℕ) :
    0 ≤ nhRnRatio u j z t w := by
  unfold nhRnRatio
  split_ifs
  · exact le_rfl
  · exact div_nonneg (nhTrajProb_nonneg (fun _ => zero_le_one) j z t w)
      (nhTrajProb_nonneg (fun i => (hu i).le) j z t w)

private lemma nhExpect_rnRatio {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) :
    ∀ (j z t : ℕ),
      nhSummable u j z t (nhRnRatio u j z t) ∧
      nhExpect u j z t (nhRnRatio u j z t) = 1
  | _, _, 0 => ⟨trivial, by simp [nhExpect, nhRnRatio, nhTrajProb]⟩
  | j, z, t + 1 => by
      have hrec := fun k₁ => nhExpect_rnRatio hu (j + 1) k₁ t
      have hstep : ∀ k₁ : ℕ,
          nhSummable u (j + 1) k₁ t (fun rest => nhRnRatio u j z (t + 1) (Fin.cons k₁ rest)) ∧
          poisProb (u j * (z : ℝ)) k₁ *
            nhExpect u (j + 1) k₁ t (fun rest => nhRnRatio u j z (t + 1) (Fin.cons k₁ rest)) =
          poisProb (1 * (z : ℝ)) k₁ := by
        intro k₁
        by_cases hp0 : poisProb (u j * (z : ℝ)) k₁ = 0
        · have hp1 : poisProb (1 * (z : ℝ)) k₁ = 0 := (poisProb_pos_of_pos_mul (hu j) z k₁).mp hp0
          have hcongr : ∀ rest : Fin t → ℕ, (0 : ℝ) = nhRnRatio u j z (t + 1) (Fin.cons k₁ rest) := by
            intro rest; simp [nhRnRatio, nhTrajProb, hp0]
          have hc0 := nhExpect_const (u := u) (0 : ℝ) (j + 1) k₁ t
          refine ⟨nhSummable_congr (j + 1) k₁ t hcongr hc0.1, ?_⟩
          rw [hp0, hp1, zero_mul]
        · set c : ℝ := poisProb (1 * (z : ℝ)) k₁ / poisProb (u j * (z : ℝ)) k₁
          have hcongr : ∀ rest : Fin t → ℕ,
              c * nhRnRatio u (j + 1) k₁ t rest = nhRnRatio u j z (t + 1) (Fin.cons k₁ rest) := by
            intro rest
            simp only [nhRnRatio, nhTrajProb, Fin.cons_zero, Fin.cons_succ]
            by_cases hr : nhTrajProb u (j + 1) k₁ t rest = 0
            · simp [hr]
            · have hprod : poisProb (u j * (z : ℝ)) k₁ * nhTrajProb u (j + 1) k₁ t rest ≠ 0 :=
                mul_ne_zero hp0 hr
              simp only [hr, hprod, ↓reduceIte]
              dsimp only [c]
              field_simp [hp0, hr]
          have hcm := nhExpect_const_mul c (j + 1) k₁ t (hrec k₁).1
          refine ⟨nhSummable_congr (j + 1) k₁ t hcongr hcm.1, ?_⟩
          rw [← nhExpect_congr (j + 1) k₁ t hcongr, hcm.2, (hrec k₁).2, mul_one]
          dsimp only [c]
          field_simp [hp0]
      have hsum := poisProb_hasSum_one (1 * (z : ℝ))
      refine ⟨⟨fun k₁ => (hstep k₁).1, hsum.summable.congr (fun k₁ => (hstep k₁).2.symm)⟩, ?_⟩
      simp only [nhExpect, fun k₁ => (hstep k₁).2]
      exact hsum.tsum_eq

/-- Log-likelihood ratio `L(w) = ∑_{i < t} (w_i ln u_{j+i} - (u_{j+i} - 1) prev_i)`
satisfying `L(w) = log(Q(w) / P(w))` whenever `Q(w) > 0`. -/
private noncomputable def nhLogLR (u : ℕ → ℝ) : (j z t : ℕ) → (Fin t → ℕ) → ℝ
  | _, _, 0, _ => 0
  | j, z, t + 1, w =>
      ((w 0 : ℝ) * Real.log (u j) - (u j - 1) * (z : ℝ)) +
        nhLogLR u (j + 1) (w 0) t (fun i => w i.succ)

private lemma nhLogLR_eq_log_div {u : ℕ → ℝ} (hu : ∀ j, 0 < u j) :
    ∀ (j z t : ℕ) (w : Fin t → ℕ),
      0 < nhTrajProb u j z t w →
      nhLogLR u j z t w = Real.log (nhTrajProb u j z t w / nhTrajProb (fun _ => 1) j z t w)
  | _, _, 0, _, _ => by simp [nhLogLR, nhTrajProb]
  | j, z, t + 1, w, hpos => by
      simp only [nhTrajProb] at hpos ⊢
      have hp_nn : 0 ≤ poisProb (u j * (z : ℝ)) (w 0) :=
        poisProb_nonneg (mul_nonneg (hu j).le (Nat.cast_nonneg z)) (w 0)
      have hrest_nn : 0 ≤ nhTrajProb u (j + 1) (w 0) t (fun i => w i.succ) :=
        nhTrajProb_nonneg (fun i => (hu i).le) (j + 1) (w 0) t (fun i => w i.succ)
      have hp_pos : 0 < poisProb (u j * (z : ℝ)) (w 0) := by
        rcases eq_or_lt_of_le hp_nn with h0 | hlt
        · rw [← h0, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
        · exact hlt
      have hrest_pos : 0 < nhTrajProb u (j + 1) (w 0) t (fun i => w i.succ) := by
        rcases eq_or_lt_of_le hrest_nn with h0 | hlt
        · rw [← h0, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
        · exact hlt
      have hp1_pos : 0 < poisProb (1 * (z : ℝ)) (w 0) := by
        have hnn : 0 ≤ poisProb (1 * (z : ℝ)) (w 0) := poisProb_nonneg (by positivity) (w 0)
        have hne : poisProb (1 * (z : ℝ)) (w 0) ≠ 0 := by
          intro h0; exact hp_pos.ne' ((poisProb_pos_of_pos_mul (hu j) z (w 0)).mpr h0)
        exact lt_of_le_of_ne hnn hne.symm
      have hrest1_pos : 0 < nhTrajProb (fun _ => 1) (j + 1) (w 0) t (fun i => w i.succ) := by
        have hgen : ∀ (j' z' t' : ℕ) (w' : Fin t' → ℕ),
            0 < nhTrajProb u j' z' t' w' → 0 < nhTrajProb (fun _ => 1) j' z' t' w' := by
          intro j' z' t'
          induction t' generalizing j' z' with
          | zero => intro _ _; simp [nhTrajProb]
          | succ t' ih =>
            intro w' h
            simp only [nhTrajProb] at h ⊢
            have ha0 : poisProb (u j' * (z' : ℝ)) (w' 0) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl 0 h
            have hb0 : nhTrajProb u (j' + 1) (w' 0) t' (fun i => w' i.succ) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl 0 h
            have ha1 : 0 < poisProb (1 * (z' : ℝ)) (w' 0) :=
              lt_of_le_of_ne (poisProb_nonneg (by positivity) _)
                (Ne.symm (fun h0 => ha0 ((poisProb_pos_of_pos_mul (hu j') z' (w' 0)).mpr h0)))
            have hb1 : 0 < nhTrajProb u (j' + 1) (w' 0) t' (fun i => w' i.succ) :=
              lt_of_le_of_ne (nhTrajProb_nonneg (fun i => (hu i).le) _ _ _ _) hb0.symm
            exact mul_pos ha1 (ih (j' + 1) (w' 0) (fun i => w' i.succ) hb1)
        exact hgen (j + 1) (w 0) t (fun i => w i.succ) hrest_pos
      have hstep_log : ((w 0 : ℝ) * Real.log (u j) - (u j - 1) * (z : ℝ)) =
          Real.log (poisProb (u j * (z : ℝ)) (w 0) / poisProb (1 * (z : ℝ)) (w 0)) := by
        by_cases hz : z = 0
        · subst hz
          have hw0 : w 0 = 0 := by
            by_contra hne
            have : poisProb (u j * (0 : ℕ)) (w 0) = 0 :=
              (poisProb_eq_zero_iff (by simp) (w 0)).mpr ⟨by simp, hne⟩
            exact hp_pos.ne' this
          simp [hw0, poisProb]
        · have hfac : ((w 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hzpos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
          have hdiv : poisProb (u j * (z : ℝ)) (w 0) / poisProb (1 * (z : ℝ)) (w 0) =
              Real.exp (-(u j - 1) * (z : ℝ)) * (u j) ^ (w 0) := by
            unfold poisProb
            rw [one_mul, mul_pow]
            have hexp : Real.exp (-(u j * (z : ℝ))) / Real.exp (-(z : ℝ)) =
                Real.exp (-(u j - 1) * (z : ℝ)) := by
              rw [← Real.exp_sub]; congr 1; ring
            have hzne : (z : ℝ) ^ (w 0) ≠ 0 := pow_ne_zero _ hzpos.ne'
            have hene : Real.exp (-(z : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
            calc (Real.exp (-(u j * (z : ℝ))) * ((u j) ^ (w 0) * (z : ℝ) ^ (w 0)) / ((w 0).factorial : ℝ)) /
                  (Real.exp (-(z : ℝ)) * (z : ℝ) ^ (w 0) / ((w 0).factorial : ℝ))
                = (Real.exp (-(u j * (z : ℝ))) / Real.exp (-(z : ℝ))) * (u j) ^ (w 0) := by
                  field_simp [hfac, hzne, hene]
              _ = Real.exp (-(u j - 1) * (z : ℝ)) * (u j) ^ (w 0) := by rw [hexp]
          rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (pow_pos (hu j) _).ne', Real.log_exp, Real.log_pow]
          ring
      have hdiv_prod :
          (poisProb (u j * (z : ℝ)) (w 0) * nhTrajProb u (j + 1) (w 0) t (fun i => w i.succ)) /
          (poisProb (1 * (z : ℝ)) (w 0) * nhTrajProb (fun _ => 1) (j + 1) (w 0) t (fun i => w i.succ)) =
          (poisProb (u j * (z : ℝ)) (w 0) / poisProb (1 * (z : ℝ)) (w 0)) *
          (nhTrajProb u (j + 1) (w 0) t (fun i => w i.succ) /
            nhTrajProb (fun _ => 1) (j + 1) (w 0) t (fun i => w i.succ)) := by
        field_simp [hp1_pos.ne', hrest1_pos.ne']
      rw [nhLogLR, hdiv_prod, Real.log_mul (div_pos hp_pos hp1_pos).ne' (div_pos hrest_pos hrest1_pos).ne',
        hstep_log, nhLogLR_eq_log_div hu (j + 1) (w 0) t (fun i => w i.succ) hrest_pos]

/-- Exact moments and KL identity for the Stage-2 non-homogeneous Poisson chain `u j = μ (j+1) / μ j`. -/
private lemma q_last_mean {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) :
    let u : ℕ → ℝ := fun j => μ (j + 1) / μ j
    ∀ (j z t : ℕ),
      nhSummable u j z t (fun w => (lastVal z w : ℝ)) ∧
      nhExpect u j z t (fun w => (lastVal z w : ℝ)) = (z : ℝ) * (μ (j + t) / μ j) := by
  intro u j z t
  induction t generalizing j z with
  | zero =>
    refine ⟨trivial, ?_⟩
    simp only [nhExpect, lastVal, add_zero, div_self (hμ j).ne', mul_one]
  | succ t ih =>
    have hrec := fun k₁ => ih (j + 1) k₁
    have hcongr : ∀ k₁ : ℕ,
        nhSummable u (j + 1) k₁ t (fun rest => (lastVal z (Fin.cons k₁ rest) : ℝ)) ∧
        nhExpect u (j + 1) k₁ t (fun rest => (lastVal z (Fin.cons k₁ rest) : ℝ)) =
          (k₁ : ℝ) * (μ (j + 1 + t) / μ (j + 1)) := by
      intro k₁
      have heq : ∀ rest : Fin t → ℕ, (lastVal k₁ rest : ℝ) = (lastVal z (Fin.cons k₁ rest) : ℝ) :=
        fun rest => by rw [lastVal_cons]
      exact ⟨nhSummable_congr (j + 1) k₁ t heq (hrec k₁).1,
        by rw [← nhExpect_congr (j + 1) k₁ t heq, (hrec k₁).2]⟩
    have hsum := (poisProb_hasSum_mean (u j * (z : ℝ))).mul_right (μ (j + 1 + t) / μ (j + 1))
    have hval : u j * (z : ℝ) * (μ (j + 1 + t) / μ (j + 1)) = (z : ℝ) * (μ (j + (t + 1)) / μ j) := by
      dsimp only [u]
      rw [show j + 1 + t = j + (t + 1) by omega]
      field_simp [(hμ j).ne', (hμ (j + 1)).ne']
    rw [hval] at hsum
    have hsum' : HasSum (fun k₁ : ℕ => poisProb (u j * (z : ℝ)) k₁ * ((k₁ : ℝ) * (μ (j + 1 + t) / μ (j + 1))))
        ((z : ℝ) * (μ (j + (t + 1)) / μ j)) :=
      hsum.congr_fun (fun k₁ => by ring)
    refine ⟨⟨fun k₁ => (hcongr k₁).1, hsum'.summable.congr (fun k₁ => by rw [(hcongr k₁).2])⟩, ?_⟩
    simp only [nhExpect, fun k₁ => (hcongr k₁).2]
    exact hsum'.tsum_eq

private lemma q_last_sq {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) :
    let u : ℕ → ℝ := fun j => μ (j + 1) / μ j
    ∀ (j z t : ℕ),
      nhSummable u j z t (fun w => ((lastVal z w : ℝ) / μ (j + t)) ^ 2) ∧
      nhExpect u j z t (fun w => ((lastVal z w : ℝ) / μ (j + t)) ^ 2) =
        ((z : ℝ) / μ j) ^ 2 + ((z : ℝ) / μ j) * (∑ i ∈ Finset.range t, 1 / μ (j + 1 + i)) := by
  intro u j z t
  induction t generalizing j z with
  | zero =>
    refine ⟨trivial, ?_⟩
    simp [nhExpect, lastVal]
  | succ t ih =>
    have hrec := fun k₁ => ih (j + 1) k₁
    set S := ∑ i ∈ Finset.range t, 1 / μ (j + 1 + 1 + i)
    have hcongr : ∀ k₁ : ℕ,
        nhSummable u (j + 1) k₁ t (fun rest => ((lastVal z (Fin.cons k₁ rest) : ℝ) / μ (j + (t + 1))) ^ 2) ∧
        nhExpect u (j + 1) k₁ t (fun rest => ((lastVal z (Fin.cons k₁ rest) : ℝ) / μ (j + (t + 1))) ^ 2) =
          0 + (S / μ (j + 1)) * (k₁ : ℝ) + (1 / μ (j + 1) ^ 2) * (k₁ : ℝ) ^ 2 := by
      intro k₁
      have heq : ∀ rest : Fin t → ℕ,
          ((lastVal k₁ rest : ℝ) / μ (j + 1 + t)) ^ 2 =
          ((lastVal z (Fin.cons k₁ rest) : ℝ) / μ (j + (t + 1))) ^ 2 :=
        fun rest => by rw [lastVal_cons, show j + 1 + t = j + (t + 1) by omega]
      refine ⟨nhSummable_congr (j + 1) k₁ t heq (hrec k₁).1, ?_⟩
      rw [← nhExpect_congr (j + 1) k₁ t heq, (hrec k₁).2]
      dsimp only [S]; ring
    have hsum := poisProb_hasSum_quad (u j * (z : ℝ)) 0 (S / μ (j + 1)) (1 / μ (j + 1) ^ 2)
    have hval : 0 + S / μ (j + 1) * (u j * (z : ℝ)) +
        1 / μ (j + 1) ^ 2 * ((u j * (z : ℝ)) ^ 2 + u j * (z : ℝ)) =
        ((z : ℝ) / μ j) ^ 2 + ((z : ℝ) / μ j) * (∑ i ∈ Finset.range (t + 1), 1 / μ (j + 1 + i)) := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      have hshift : ∑ i ∈ Finset.range t, 1 / μ (j + 1 + (i + 1)) = S := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        congr 2; omega
      rw [hshift]
      dsimp only [u]
      field_simp [(hμ j).ne', (hμ (j + 1)).ne']
      ring
    rw [hval] at hsum
    refine ⟨⟨fun k₁ => (hcongr k₁).1, hsum.summable.congr (fun k₁ => by rw [(hcongr k₁).2])⟩, ?_⟩
    simp only [nhExpect, fun k₁ => (hcongr k₁).2]
    exact hsum.tsum_eq

noncomputable def tailSum (μ : ℕ → ℝ) (j t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, μ (j + i)

private noncomputable def tailVar (μ : ℕ → ℝ) : (j t : ℕ) → ℝ
  | _, 0 => 0
  | j, t + 1 => (tailSum μ (j + 1) t) ^ 2 / μ (j + 1) + tailVar μ (j + 1) t

private lemma tailVar_le {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) :
    ∀ (j t : ℕ), tailVar μ j t ≤ (tailSum μ j t) ^ 2 * (∑ i ∈ Finset.range t, 1 / μ (j + 1 + i))
  | _, 0 => by simp [tailVar]
  | j, t + 1 => by
      have ih := tailVar_le hμ (j + 1) t
      have hR_le : tailSum μ (j + 1) t ≤ tailSum μ j (t + 1) := by
        unfold tailSum
        rw [Finset.sum_range_succ']
        have hshift : ∑ i ∈ Finset.range t, μ (j + (i + 1)) = ∑ i ∈ Finset.range t, μ (j + 1 + i) :=
          Finset.sum_congr rfl (fun i _ => by congr 1; omega)
        rw [hshift, add_zero]
        linarith [hμ j]
      have hR_nn : 0 ≤ tailSum μ (j + 1) t :=
        Finset.sum_nonneg (fun i _ => (hμ (j + 1 + i)).le)
      have hsq_le : (tailSum μ (j + 1) t) ^ 2 ≤ (tailSum μ j (t + 1)) ^ 2 :=
        pow_le_pow_left₀ hR_nn hR_le 2
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range t, 1 / μ (j + 1 + 1 + i) :=
        Finset.sum_nonneg (fun i _ => div_nonneg zero_le_one (hμ (j + 1 + 1 + i)).le)
      rw [tailVar, Finset.sum_range_succ']
      have hshift : ∑ i ∈ Finset.range t, 1 / μ (j + 1 + (i + 1)) =
          ∑ i ∈ Finset.range t, 1 / μ (j + 1 + 1 + i) :=
        Finset.sum_congr rfl (fun i _ => by congr 2; omega)
      rw [hshift, add_zero]
      have h1 : (tailSum μ (j + 1) t) ^ 2 / μ (j + 1) ≤ (tailSum μ j (t + 1)) ^ 2 * (1 / μ (j + 1)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hsq_le (hμ (j + 1)).le
      have h2 : tailVar μ (j + 1) t ≤ (tailSum μ j (t + 1)) ^ 2 * (∑ i ∈ Finset.range t, 1 / μ (j + 1 + 1 + i)) :=
        le_trans ih (mul_le_mul_of_nonneg_right hsq_le hsum_nn)
      linarith

private lemma q_sumPre_mean {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) :
    let u : ℕ → ℝ := fun j => μ (j + 1) / μ j
    ∀ (j z t : ℕ),
      nhSummable u j z t (fun w => (sumPre z w : ℝ)) ∧
      nhExpect u j z t (fun w => (sumPre z w : ℝ)) = ((z : ℝ) / μ j) * tailSum μ j t := by
  intro u j z t
  induction t generalizing j z with
  | zero => exact ⟨trivial, by simp [nhExpect, sumPre, tailSum]⟩
  | succ t ih =>
    have hrec := fun k₁ => ih (j + 1) k₁
    set R := tailSum μ (j + 1) t
    have hcongr : ∀ k₁ : ℕ,
        nhSummable u (j + 1) k₁ t (fun rest => (sumPre z (Fin.cons k₁ rest) : ℝ)) ∧
        nhExpect u (j + 1) k₁ t (fun rest => (sumPre z (Fin.cons k₁ rest) : ℝ)) =
          (z : ℝ) + (R / μ (j + 1)) * (k₁ : ℝ) + 0 * (k₁ : ℝ) ^ 2 := by
      intro k₁
      have hc := nhExpect_const (u := u) (z : ℝ) (j + 1) k₁ t
      have hadd := nhExpect_add (j + 1) k₁ t hc.1 (hrec k₁).1
      have heq : ∀ rest : Fin t → ℕ, (z : ℝ) + (sumPre k₁ rest : ℝ) = (sumPre z (Fin.cons k₁ rest) : ℝ) :=
        fun rest => by simp [sumPre_cons]
      refine ⟨nhSummable_congr (j + 1) k₁ t heq hadd.1, ?_⟩
      rw [← nhExpect_congr (j + 1) k₁ t heq, hadd.2, hc.2, (hrec k₁).2]
      dsimp only [R]; ring
    have hsum := poisProb_hasSum_quad (u j * (z : ℝ)) (z : ℝ) (R / μ (j + 1)) 0
    have hval : (z : ℝ) + R / μ (j + 1) * (u j * (z : ℝ)) + 0 * ((u j * (z : ℝ)) ^ 2 + u j * (z : ℝ)) =
        ((z : ℝ) / μ j) * tailSum μ j (t + 1) := by
      unfold tailSum
      rw [Finset.sum_range_succ']
      have hshift : ∑ i ∈ Finset.range t, μ (j + (i + 1)) = R :=
        Finset.sum_congr rfl (fun i _ => by congr 1; omega)
      rw [hshift, add_zero]
      dsimp only [u]
      field_simp [(hμ j).ne', (hμ (j + 1)).ne']
      ring
    rw [hval] at hsum
    refine ⟨⟨fun k₁ => (hcongr k₁).1, hsum.summable.congr (fun k₁ => by rw [(hcongr k₁).2])⟩, ?_⟩
    simp only [nhExpect, fun k₁ => (hcongr k₁).2]
    exact hsum.tsum_eq

private lemma q_sumPre_sq {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) :
    let u : ℕ → ℝ := fun j => μ (j + 1) / μ j
    ∀ (j z t : ℕ),
      nhSummable u j z t (fun w => ((sumPre z w : ℝ) ^ 2)) ∧
      nhExpect u j z t (fun w => ((sumPre z w : ℝ) ^ 2)) =
        (((z : ℝ) / μ j) * tailSum μ j t) ^ 2 + ((z : ℝ) / μ j) * tailVar μ j t := by
  intro u j z t
  induction t generalizing j z with
  | zero => exact ⟨trivial, by simp [nhExpect, sumPre, tailSum, tailVar]⟩
  | succ t ih =>
    have hrec_sq := fun k₁ => ih (j + 1) k₁
    have hrec_m := fun k₁ => q_sumPre_mean hμ (j + 1) k₁ t
    set R := tailSum μ (j + 1) t
    set V := tailVar μ (j + 1) t
    have hcongr : ∀ k₁ : ℕ,
        nhSummable u (j + 1) k₁ t (fun rest => ((sumPre z (Fin.cons k₁ rest) : ℝ) ^ 2)) ∧
        nhExpect u (j + 1) k₁ t (fun rest => ((sumPre z (Fin.cons k₁ rest) : ℝ) ^ 2)) =
          (z : ℝ) ^ 2 + (2 * (z : ℝ) * (R / μ (j + 1)) + V / μ (j + 1)) * (k₁ : ℝ) +
            (R / μ (j + 1)) ^ 2 * (k₁ : ℝ) ^ 2 := by
      intro k₁
      have hc := nhExpect_const (u := u) ((z : ℝ) ^ 2) (j + 1) k₁ t
      have h2z := nhExpect_const_mul (2 * (z : ℝ)) (j + 1) k₁ t (hrec_m k₁).1
      have h12 := nhExpect_add (j + 1) k₁ t hc.1 h2z.1
      have h123 := nhExpect_add (j + 1) k₁ t h12.1 (hrec_sq k₁).1
      have heq : ∀ rest : Fin t → ℕ,
          (z : ℝ) ^ 2 + 2 * (z : ℝ) * (sumPre k₁ rest : ℝ) + (sumPre k₁ rest : ℝ) ^ 2 =
          ((sumPre z (Fin.cons k₁ rest) : ℝ) ^ 2) := by
        intro rest; simp only [sumPre_cons, Nat.cast_add]; ring
      refine ⟨nhSummable_congr (j + 1) k₁ t heq h123.1, ?_⟩
      rw [← nhExpect_congr (j + 1) k₁ t heq, h123.2, h12.2, hc.2, h2z.2, (hrec_m k₁).2, (hrec_sq k₁).2]
      dsimp only [R, V]; ring
    have hsum := poisProb_hasSum_quad (u j * (z : ℝ)) ((z : ℝ) ^ 2)
      (2 * (z : ℝ) * (R / μ (j + 1)) + V / μ (j + 1)) ((R / μ (j + 1)) ^ 2)
    have hval : (z : ℝ) ^ 2 + (2 * (z : ℝ) * (R / μ (j + 1)) + V / μ (j + 1)) * (u j * (z : ℝ)) +
        (R / μ (j + 1)) ^ 2 * ((u j * (z : ℝ)) ^ 2 + u j * (z : ℝ)) =
        (((z : ℝ) / μ j) * tailSum μ j (t + 1)) ^ 2 + ((z : ℝ) / μ j) * tailVar μ j (t + 1) := by
      have hRsucc : tailSum μ j (t + 1) = μ j + R := by
        unfold tailSum
        rw [Finset.sum_range_succ', add_zero]
        have hshift : ∑ i ∈ Finset.range t, μ (j + (i + 1)) = R :=
          Finset.sum_congr rfl (fun i _ => by congr 1; omega)
        rw [hshift]; ring
      rw [hRsucc, tailVar]
      dsimp only [u, R, V]
      field_simp [(hμ j).ne', (hμ (j + 1)).ne']
      ring
    rw [hval] at hsum
    refine ⟨⟨fun k₁ => (hcongr k₁).1, hsum.summable.congr (fun k₁ => by rw [(hcongr k₁).2])⟩, ?_⟩
    simp only [nhExpect, fun k₁ => (hcongr k₁).2]
    exact hsum.tsum_eq

private lemma q_logLR_expect {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) :
    let u : ℕ → ℝ := fun j => μ (j + 1) / μ j
    ∀ (j z t : ℕ),
      nhSummable u j z t (nhLogLR u j z t) ∧
      nhExpect u j z t (nhLogLR u j z t) =
        ((z : ℝ) / μ j) * ∑ i ∈ Finset.range t, μ (j + i) * phi (u (j + i)) := by
  intro u j z t
  induction t generalizing j z with
  | zero => exact ⟨trivial, by simp [nhExpect, nhLogLR]⟩
  | succ t ih =>
    have hrec := fun k₁ => ih (j + 1) k₁
    set D := ∑ i ∈ Finset.range t, μ (j + 1 + i) * phi (u (j + 1 + i))
    have hcongr : ∀ k₁ : ℕ,
        nhSummable u (j + 1) k₁ t (fun rest => nhLogLR u j z (t + 1) (Fin.cons k₁ rest)) ∧
        nhExpect u (j + 1) k₁ t (fun rest => nhLogLR u j z (t + 1) (Fin.cons k₁ rest)) =
          (-(u j - 1) * (z : ℝ)) + (Real.log (u j) + D / μ (j + 1)) * (k₁ : ℝ) + 0 * (k₁ : ℝ) ^ 2 := by
      intro k₁
      have hc := nhExpect_const (u := u) ((k₁ : ℝ) * Real.log (u j) - (u j - 1) * (z : ℝ)) (j + 1) k₁ t
      have hadd := nhExpect_add (j + 1) k₁ t hc.1 (hrec k₁).1
      have heq : ∀ rest : Fin t → ℕ,
          ((k₁ : ℝ) * Real.log (u j) - (u j - 1) * (z : ℝ)) + nhLogLR u (j + 1) k₁ t rest =
          nhLogLR u j z (t + 1) (Fin.cons k₁ rest) := fun rest => rfl
      refine ⟨nhSummable_congr (j + 1) k₁ t heq hadd.1, ?_⟩
      rw [← nhExpect_congr (j + 1) k₁ t heq, hadd.2, hc.2, (hrec k₁).2]
      dsimp only [D]; ring
    have hsum := poisProb_hasSum_quad (u j * (z : ℝ)) (-(u j - 1) * (z : ℝ)) (Real.log (u j) + D / μ (j + 1)) 0
    have hval : (-(u j - 1) * (z : ℝ)) + (Real.log (u j) + D / μ (j + 1)) * (u j * (z : ℝ)) +
        0 * ((u j * (z : ℝ)) ^ 2 + u j * (z : ℝ)) =
        ((z : ℝ) / μ j) * ∑ i ∈ Finset.range (t + 1), μ (j + i) * phi (u (j + i)) := by
      rw [Finset.sum_range_succ', add_zero]
      have hshift : ∑ i ∈ Finset.range t, μ (j + (i + 1)) * phi (u (j + (i + 1))) = D :=
        Finset.sum_congr rfl (fun i _ => by rw [show j + (i + 1) = j + 1 + i by omega])
      rw [hshift]
      unfold phi
      dsimp only [u]
      field_simp [(hμ j).ne', (hμ (j + 1)).ne']
      ring
    rw [hval] at hsum
    refine ⟨⟨fun k₁ => (hcongr k₁).1, hsum.summable.congr (fun k₁ => by rw [(hcongr k₁).2])⟩, ?_⟩
    simp only [nhExpect, fun k₁ => (hcongr k₁).2]
    exact hsum.tsum_eq

/-- Elementary telescoping bound on `∑_{j=1}^T 1 / sin²(θ₀ + j ω)` for `0 < θ₀`, `0 < ω`, `θ₀ + T ω < π`. -/
lemma sum_inv_sin_sq_le {θ₀ ω : ℝ} (hθ₀ : 0 < θ₀) (hω : 0 < ω)
    (T : ℕ) (hθT : θ₀ + (T : ℝ) * ω < Real.pi) :
    ∑ i ∈ Finset.range T, 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
      (Real.pi / 2) ^ 2 / ω * (1 / θ₀ + 1 / (Real.pi - (θ₀ + (T : ℝ) * ω))) +
        2 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_ge_left : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 2 → (2 / Real.pi) * θ ≤ Real.sin θ :=
    fun θ h0 h1 => Real.mul_le_sin h0 h1
  have hsin_ge_right : ∀ θ : ℝ, Real.pi / 2 ≤ θ → θ ≤ Real.pi → (2 / Real.pi) * (Real.pi - θ) ≤ Real.sin θ := by
    intro θ h0 h1
    rw [← Real.sin_pi_sub]
    exact Real.mul_le_sin (by linarith) (by linarith)
  -- Split `i ∈ range T` into `θ₀ + (i+1) ω ≤ π/2` and `> π/2`
  let L := (Finset.range T).filter (fun i => θ₀ + ((i + 1 : ℕ) : ℝ) * ω ≤ Real.pi / 2)
  let R := (Finset.range T).filter (fun i => ¬ (θ₀ + ((i + 1 : ℕ) : ℝ) * ω ≤ Real.pi / 2))
  have hsplit : ∑ i ∈ Finset.range T, 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 =
      (∑ i ∈ L, 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2) +
      (∑ i ∈ R, 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range T) _ _).symm
  rw [hsplit]
  -- Left sum: `≤ (π/2)^2 / ω * (1 / θ₀)` by telescoping
  have hL_le : ∑ i ∈ L, 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
      (Real.pi / 2) ^ 2 / ω * (1 / θ₀) := by
    have hterm : ∀ i ∈ L,
        1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
          (Real.pi / 2) ^ 2 / ω * (1 / (θ₀ + (i : ℝ) * ω) - 1 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) := by
      intro i hi
      have hle : θ₀ + ((i + 1 : ℕ) : ℝ) * ω ≤ Real.pi / 2 := (Finset.mem_filter.mp hi).2
      have hpos1 : 0 < θ₀ + (i : ℝ) * ω := by positivity
      have hpos2 : 0 < θ₀ + ((i + 1 : ℕ) : ℝ) * ω := by positivity
      have hsin : (2 / Real.pi) * (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ≤ Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) :=
        hsin_ge_left _ hpos2.le hle
      have hsq : ((2 / Real.pi) * (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) ^ 2 ≤ Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin 2
      have h1 : 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
          (Real.pi / 2) ^ 2 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 := by
        have := div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
        refine le_trans this (le_of_eq ?_)
        field_simp [hpi.ne', hpos2.ne']
      have h2 : 1 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
          1 / ((θ₀ + (i : ℝ) * ω) * (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) := by
        apply div_le_div_of_nonneg_left zero_le_one (mul_pos hpos1 hpos2)
        have hlt : θ₀ + (i : ℝ) * ω ≤ θ₀ + ((i + 1 : ℕ) : ℝ) * ω := by push_cast; linarith
        nlinarith
      have htel : 1 / ((θ₀ + (i : ℝ) * ω) * (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) =
          (1 / ω) * (1 / (θ₀ + (i : ℝ) * ω) - 1 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) := by
        push_cast
        field_simp [hω.ne', hpos1.ne', show θ₀ + ((i : ℝ) + 1) * ω ≠ 0 by positivity]
        ring
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.pi / 2))
      rw [htel] at h3
      have hrew : (Real.pi / 2) ^ 2 * (1 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2) =
          (Real.pi / 2) ^ 2 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 := by ring
      have hrew2 : (Real.pi / 2) ^ 2 * (1 / ω * (1 / (θ₀ + (i : ℝ) * ω) - 1 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω))) =
          (Real.pi / 2) ^ 2 / ω * (1 / (θ₀ + (i : ℝ) * ω) - 1 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) := by ring
      linarith
    have hsum_le : ∑ i ∈ L, 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
        ∑ i ∈ Finset.range T,
          (Real.pi / 2) ^ 2 / ω * (1 / (θ₀ + (i : ℝ) * ω) - 1 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) := by
      refine le_trans (Finset.sum_le_sum hterm) ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => ?_)
      have hpos1 : 0 < θ₀ + (i : ℝ) * ω := by positivity
      have hpos2 : 0 < θ₀ + ((i + 1 : ℕ) : ℝ) * ω := by positivity
      have hle : θ₀ + (i : ℝ) * ω ≤ θ₀ + ((i + 1 : ℕ) : ℝ) * ω := by push_cast; linarith
      have hsub : 0 ≤ 1 / (θ₀ + (i : ℝ) * ω) - 1 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) := by
        have := div_le_div_of_nonneg_left zero_le_one hpos1 hle; linarith
      positivity
    rw [← Finset.mul_sum] at hsum_le
    have htele : ∀ N : ℕ, ∑ i ∈ Finset.range N, (1 / (θ₀ + (i : ℝ) * ω) - 1 / (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) =
        1 / θ₀ - 1 / (θ₀ + (N : ℝ) * ω) := by
      intro N
      induction N with
      | zero => simp
      | succ N' ih =>
        rw [Finset.sum_range_succ, ih]; ring
    rw [htele T] at hsum_le
    have hposT : 0 < 1 / (θ₀ + (T : ℝ) * ω) := by positivity
    nlinarith [show 0 ≤ (Real.pi / 2) ^ 2 / ω by positivity]
  -- Right sum: separate the last term `i = T - 1` and telescope the rest
  have hR_le : ∑ i ∈ R, 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
      (Real.pi / 2) ^ 2 / ω * (1 / (Real.pi - (θ₀ + (T : ℝ) * ω))) +
        2 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2 := by
    let R' := R.filter (fun i => i + 1 < T)
    have hR_sub : ∑ i ∈ R, 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
        (∑ i ∈ R', 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2) +
        1 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not R (fun i => i + 1 < T)]
      refine add_le_add le_rfl ?_
      have hcard_le : (R.filter (fun i => ¬ (i + 1 < T))).card ≤ 1 := by
        refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
        have ha1 : a < T := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        have ha2 : ¬ (a + 1 < T) := (Finset.mem_filter.mp ha).2
        have hb1 : b < T := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
        have hb2 : ¬ (b + 1 < T) := (Finset.mem_filter.mp hb).2
        omega
      have hterm_eq : ∀ i ∈ R.filter (fun i => ¬ (i + 1 < T)),
          1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 = 1 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2 := by
        intro i hi
        have hi1 : i < T := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        have hi2 : ¬ (i + 1 < T) := (Finset.mem_filter.mp hi).2
        have hEq : i + 1 = T := by omega
        rw [hEq]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      have hle1 : ((R.filter (fun i => ¬ (i + 1 < T))).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
      have hnn : 0 ≤ 1 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2 := by positivity
      nlinarith
    have hR'_le : ∑ i ∈ R', 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
        (Real.pi / 2) ^ 2 / ω * (1 / (Real.pi - (θ₀ + (T : ℝ) * ω))) := by
      have hterm : ∀ i ∈ R',
          1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
            (Real.pi / 2) ^ 2 / ω *
              (1 / (Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)) -
               1 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω))) := by
        intro i hi
        have hiR := (Finset.mem_filter.mp hi).1
        have hilt : i + 1 < T := (Finset.mem_filter.mp hi).2
        have hgt : Real.pi / 2 < θ₀ + ((i + 1 : ℕ) : ℝ) * ω := by
          have := (Finset.mem_filter.mp hiR).2; linarith
        have hi2_le : ((i + 2 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hilt
        have hpos2 : 0 < Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω) := by
          have : θ₀ + ((i + 2 : ℕ) : ℝ) * ω ≤ θ₀ + (T : ℝ) * ω := by nlinarith
          linarith
        have hpos1 : 0 < Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) := by
          have : θ₀ + ((i + 1 : ℕ) : ℝ) * ω < θ₀ + ((i + 2 : ℕ) : ℝ) * ω := by push_cast; linarith
          linarith
        have hsin : (2 / Real.pi) * (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) ≤
            Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) :=
          hsin_ge_right _ hgt.le (by linarith)
        have hsq : ((2 / Real.pi) * (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω))) ^ 2 ≤
            Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsin 2
        have h1 : 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
            (Real.pi / 2) ^ 2 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) ^ 2 := by
          have := div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
          refine le_trans this (le_of_eq ?_)
          field_simp [hpi.ne', hpos1.ne']
        have h2 : 1 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) ^ 2 ≤
            1 / ((Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)) * (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω))) := by
          apply div_le_div_of_nonneg_left zero_le_one (mul_pos hpos2 hpos1)
          have hlt : Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω) ≤ Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) := by
            push_cast; linarith
          nlinarith
        have htel : 1 / ((Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)) * (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω))) =
            (1 / ω) * (1 / (Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)) -
              1 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω))) := by
          set a := Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)
          set b := Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)
          have hab : a - b = ω := by dsimp only [a, b]; push_cast; ring
          have ha0 : a ≠ 0 := hpos1.ne'
          have hb0 : b ≠ 0 := hpos2.ne'
          field_simp [hω.ne', ha0, hb0]
          linarith only [hab]
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.pi / 2))
        rw [htel] at h3
        have hrew : (Real.pi / 2) ^ 2 * (1 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) ^ 2) =
            (Real.pi / 2) ^ 2 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) ^ 2 := by ring
        have hrew2 : (Real.pi / 2) ^ 2 * (1 / ω * (1 / (Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)) -
            1 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)))) =
            (Real.pi / 2) ^ 2 / ω * (1 / (Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)) -
              1 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω))) := by ring
        linarith
      cases T with
      | zero =>
        simp only [R', R, Finset.range_zero, Finset.filter_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
        have h1 : 0 < Real.pi - θ₀ := by simpa using hθT
        positivity
      | succ T' =>
        have hR'_sub : R' ⊆ Finset.range T' := by
          intro i hi
          have hilt : i + 1 < T' + 1 := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by omega)
        have hsum_le : ∑ i ∈ R', 1 / Real.sin (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) ^ 2 ≤
            ∑ i ∈ Finset.range T',
              (Real.pi / 2) ^ 2 / ω *
                (1 / (Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)) -
                 1 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω))) := by
          refine le_trans (Finset.sum_le_sum hterm) ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg hR'_sub (fun i hi _ => ?_)
          have hiT' : i < T' := Finset.mem_range.mp hi
          have hi2_le : ((i + 2 : ℕ) : ℝ) ≤ ((T' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ T' + 1)
          have hpos2 : 0 < Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω) := by
            have : θ₀ + ((i + 2 : ℕ) : ℝ) * ω ≤ θ₀ + ((T' + 1 : ℕ) : ℝ) * ω := by nlinarith
            linarith
          have hle : Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω) ≤ Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω) := by
            push_cast; linarith
          have hsub : 0 ≤ 1 / (Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)) -
              1 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω)) := by
            have := div_le_div_of_nonneg_left zero_le_one hpos2 hle; linarith
          positivity
        rw [← Finset.mul_sum] at hsum_le
        have htele : ∀ N : ℕ, ∑ i ∈ Finset.range N,
            (1 / (Real.pi - (θ₀ + ((i + 2 : ℕ) : ℝ) * ω)) -
             1 / (Real.pi - (θ₀ + ((i + 1 : ℕ) : ℝ) * ω))) =
            1 / (Real.pi - (θ₀ + ((N + 1 : ℕ) : ℝ) * ω)) - 1 / (Real.pi - (θ₀ + ω)) := by
          intro N
          induction N with
          | zero => simp
          | succ N' ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring
        rw [htele T'] at hsum_le
        have hpos_first : 0 < 1 / (Real.pi - (θ₀ + ω)) := by
          have : θ₀ + ω ≤ θ₀ + ((T' + 1 : ℕ) : ℝ) * ω := by
            have : (1 : ℝ) ≤ ((T' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T'
            nlinarith
          have : 0 < Real.pi - (θ₀ + ω) := by linarith
          positivity
        nlinarith [show 0 ≤ (Real.pi / 2) ^ 2 / ω by positivity]
    have hnn : 0 ≤ 1 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2 := by positivity
    have h2x : 2 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2 =
        1 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2 + 1 / Real.sin (θ₀ + (T : ℝ) * ω) ^ 2 := by ring
    linarith only [hR_sub, hR'_le, hnn, h2x]
  nlinarith

/-- Lemma 7.3b (Case `c = 0`): Stage-2 `GW(1)` lower bound on any good finite set `E_good`
of trajectories `w : Fin T → ℕ` around `μ_j = C sin²(θ₀ + j ω)` starting from `z₀ = μ_0`. -/
lemma lemma7_3b_c0_lower_bound {C θ₀ ω : ℝ} (hC : 0 < C)
    (hθ₀0 : 0 < θ₀) (hθ₀_le : θ₀ ≤ Real.pi / 2) (hω0 : 0 < ω)
    (T z₀ : ℕ) (hθT : θ₀ + (T : ℝ) * ω < Real.pi) (hsinω : 0 < Real.sin ω)
    (hz₀ : (z₀ : ℝ) = C * Real.sin θ₀ ^ 2)
    {δ_z N_tol : ℝ} (hδz : 0 < δ_z) (hNtol : 0 < N_tol)
    (B_box : ℕ) (hB_box : ∀ w : Fin T → ℕ,
      |(lastVal z₀ w : ℝ) - C * Real.sin (θ₀ + (T : ℝ) * ω) ^ 2| ≤ δ_z * (C * Real.sin (θ₀ + (T : ℝ) * ω) ^ 2) →
      |(sumPre z₀ w : ℝ) - tailSum (fun j => C * Real.sin (θ₀ + (j : ℝ) * ω) ^ 2) 0 T| ≤ N_tol →
      ∀ i : Fin T, w i < B_box) :
    let μ : ℕ → ℝ := fun j => C * Real.sin (θ₀ + (j : ℝ) * ω) ^ 2
    let M2 : ℝ := tailSum μ 0 T
    let A : ℝ := ∑ i ∈ Finset.range T, 1 / μ (1 + i)
    let p_g : ℝ := 1 - A / δ_z ^ 2 - M2 ^ 2 * A / N_tol ^ 2
    let D_base : ℝ :=
      2 * (1 + ω / (3 * Real.sin θ₀)) * C * ω ^ 2 *
        ((T : ℝ) / 2 + (Real.sin (2 * (θ₀ + (T : ℝ) * ω)) - Real.sin (2 * θ₀)) / (4 * Real.sin ω))
    let E_good : Finset (Fin T → ℕ) :=
      (Fintype.piFinset (fun _ : Fin T => Finset.range B_box)).filter (fun w =>
        |(lastVal z₀ w : ℝ) - μ T| ≤ δ_z * μ T ∧
        |(sumPre z₀ w : ℝ) - M2| ≤ N_tol)
    0 < p_g →
    p_g * Real.exp (-(D_base + 1) / p_g) ≤ ∑ w ∈ E_good, gwTrajProb 1 z₀ (List.ofFn w) := by
  intro μ M2 A p_g D_base E_good hpg_pos
  -- Positivity of `μ j` on `j ≤ T` (extend with `1` for `j > T` so `∀ j, 0 < μ' j`)
  let μ' : ℕ → ℝ := fun j => if j ≤ T then μ j else 1
  have hμ'_pos : ∀ j, 0 < μ' j := by
    intro j; dsimp only [μ']
    split_ifs with h
    · have hj_le : (j : ℝ) ≤ (T : ℝ) := by exact_mod_cast h
      have hpos : 0 < θ₀ + (j : ℝ) * ω := by positivity
      have hlt : θ₀ + (j : ℝ) * ω < Real.pi := by nlinarith
      have hsin : 0 < Real.sin (θ₀ + (j : ℝ) * ω) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      dsimp only [μ]; positivity
    · exact zero_lt_one
  have hμ'_eq : ∀ j ≤ T, μ' j = μ j := fun j hj => by simp [μ', hj]
  let u : ℕ → ℝ := fun j => μ' (j + 1) / μ' j
  have hu_pos : ∀ j, 0 < u j := fun j => div_pos (hμ'_pos (j + 1)) (hμ'_pos j)
  have hz₀_eq : (z₀ : ℝ) / μ' 0 = 1 := by
    rw [hμ'_eq 0 (Nat.zero_le T)]
    have h0 : μ 0 = C * Real.sin θ₀ ^ 2 := by simp [μ]
    rw [h0, hz₀, div_self]
    have : 0 < C * Real.sin θ₀ ^ 2 := by rw [← h0, ← hμ'_eq 0 (Nat.zero_le T)]; exact hμ'_pos 0
    exact this.ne'
  have hM2_eq : tailSum μ' 0 T = M2 := by
    unfold tailSum; refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [zero_add, hμ'_eq i (le_of_lt (Finset.mem_range.mp hi))]
  have hA_eq : ∑ i ∈ Finset.range T, 1 / μ' (0 + 1 + i) = A := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hiT : i < T := Finset.mem_range.mp hi
    rw [zero_add, hμ'_eq (1 + i) (by omega)]
  -- Chebyshev under `Q` on `E_good`: `Q(E_good) ≥ p_g`
  have hlast_m := q_last_mean hμ'_pos 0 z₀ T
  have hlast_sq := q_last_sq hμ'_pos 0 z₀ T
  have hsum_m := q_sumPre_mean hμ'_pos 0 z₀ T
  have hsum_sq := q_sumPre_sq hμ'_pos 0 z₀ T
  have hconst1 := nhExpect_const (u := u) (1 : ℝ) 0 z₀ T
  have hE_ind := nhExpect_finset_indicator (u := u) 0 z₀ T E_good (fun _ => (1 : ℝ))
  -- Variance of `Z_T / μ_T - 1` equals `A`
  have hvarZ : nhSummable u 0 z₀ T (fun w => ((lastVal z₀ w : ℝ) / μ' T - 1) ^ 2) ∧
      nhExpect u 0 z₀ T (fun w => ((lastVal z₀ w : ℝ) / μ' T - 1) ^ 2) = A := by
    have hlin := nhExpect_const_mul (-2 / μ' T) 0 z₀ T hlast_m.1
    have h12 := nhExpect_add 0 z₀ T hlast_sq.1 hlin.1
    have h123 := nhExpect_add 0 z₀ T h12.1 hconst1.1
    have heq : ∀ w : Fin T → ℕ,
        ((lastVal z₀ w : ℝ) / μ' (0 + T)) ^ 2 + (-2 / μ' T) * (lastVal z₀ w : ℝ) + 1 =
        ((lastVal z₀ w : ℝ) / μ' T - 1) ^ 2 := by intro w; rw [zero_add]; ring
    refine ⟨nhSummable_congr 0 z₀ T heq h123.1, ?_⟩
    rw [← nhExpect_congr 0 z₀ T heq, h123.2, h12.2, hlast_sq.2, hlin.2, hlast_m.2, hconst1.2,
      hz₀_eq, hA_eq, zero_add]
    have hne : μ' T ≠ 0 := (hμ'_pos T).ne'
    have h0ne : μ' 0 ≠ 0 := (hμ'_pos 0).ne'
    have hzm : (z₀ : ℝ) = μ' 0 := by rw [← mul_one (μ' 0), ← hz₀_eq]; field_simp [h0ne]
    rw [hzm]; field_simp [hne, h0ne]; ring
  -- Variance of `sumPre - M2` equals `tailVar μ' 0 T ≤ M2^2 * A`
  have hvarS : nhSummable u 0 z₀ T (fun w => ((sumPre z₀ w : ℝ) - M2) ^ 2) ∧
      nhExpect u 0 z₀ T (fun w => ((sumPre z₀ w : ℝ) - M2) ^ 2) ≤ M2 ^ 2 * A := by
    have hlin := nhExpect_const_mul (-2 * M2) 0 z₀ T hsum_m.1
    have hcM := nhExpect_const (u := u) (M2 ^ 2) 0 z₀ T
    have h12 := nhExpect_add 0 z₀ T hsum_sq.1 hlin.1
    have h123 := nhExpect_add 0 z₀ T h12.1 hcM.1
    have heq : ∀ w : Fin T → ℕ,
        ((sumPre z₀ w : ℝ) ^ 2) + (-2 * M2) * (sumPre z₀ w : ℝ) + M2 ^ 2 =
        ((sumPre z₀ w : ℝ) - M2) ^ 2 := fun w => by ring
    refine ⟨nhSummable_congr 0 z₀ T heq h123.1, ?_⟩
    rw [← nhExpect_congr 0 z₀ T heq, h123.2, h12.2, hsum_sq.2, hlin.2, hsum_m.2, hcM.2,
      hz₀_eq, hM2_eq]
    have htv := tailVar_le hμ'_pos 0 T
    rw [hM2_eq, hA_eq] at htv
    linarith
  -- Pointwise Chebyshev bound: `1 ≤ 1_{E_good} + ((Z_T/μ_T - 1)/δ_z)^2 + ((S - M2)/N_tol)^2`
  have hcheb_pt : ∀ w : Fin T → ℕ,
      (1 : ℝ) ≤ (if w ∈ E_good then (1 : ℝ) else 0) +
        (1 / δ_z ^ 2) * ((lastVal z₀ w : ℝ) / μ' T - 1) ^ 2 +
        (1 / N_tol ^ 2) * ((sumPre z₀ w : ℝ) - M2) ^ 2 := by
    intro w
    by_cases hw : w ∈ E_good
    · simp only [hw, ↓reduceIte]
      have : 0 ≤ (1 / δ_z ^ 2) * ((lastVal z₀ w : ℝ) / μ' T - 1) ^ 2 +
          (1 / N_tol ^ 2) * ((sumPre z₀ w : ℝ) - M2) ^ 2 := by positivity
      linarith
    · simp only [hw, ↓reduceIte, zero_add]
      have hnot : ¬ (|(lastVal z₀ w : ℝ) - μ T| ≤ δ_z * μ T ∧ |(sumPre z₀ w : ℝ) - M2| ≤ N_tol) := by
        intro hboth
        apply hw
        simp only [E_good, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        exact ⟨hB_box w hboth.1 hboth.2, hboth⟩
      push Not at hnot
      by_cases hZ : |(lastVal z₀ w : ℝ) - μ T| ≤ δ_z * μ T
      · have hS_gt : N_tol < |(sumPre z₀ w : ℝ) - M2| := hnot hZ
        have h1 : (1 : ℝ) ≤ (1 / N_tol ^ 2) * ((sumPre z₀ w : ℝ) - M2) ^ 2 := by
          rw [one_div, inv_mul_eq_div, one_le_div (pow_pos hNtol 2), ← sq_abs ((sumPre z₀ w : ℝ) - M2)]
          exact pow_le_pow_left₀ hNtol.le hS_gt.le 2
        have h2 : 0 ≤ (1 / δ_z ^ 2) * ((lastVal z₀ w : ℝ) / μ' T - 1) ^ 2 := by positivity
        linarith
      · push Not at hZ
        have hμT_pos : 0 < μ' T := hμ'_pos T
        rw [hμ'_eq T le_rfl] at hμT_pos ⊢
        have hdiv_gt : δ_z < |(lastVal z₀ w : ℝ) / μ T - 1| := by
          have heq : |(lastVal z₀ w : ℝ) / μ T - 1| = |(lastVal z₀ w : ℝ) - μ T| / μ T := by
            rw [show (lastVal z₀ w : ℝ) / μ T - 1 = ((lastVal z₀ w : ℝ) - μ T) / μ T by
              field_simp [hμT_pos.ne'], abs_div, abs_of_pos hμT_pos]
          rw [heq, lt_div_iff₀ hμT_pos]; exact hZ
        have h1 : (1 : ℝ) ≤ (1 / δ_z ^ 2) * ((lastVal z₀ w : ℝ) / μ T - 1) ^ 2 := by
          rw [one_div, inv_mul_eq_div, one_le_div (pow_pos hδz 2), ← sq_abs ((lastVal z₀ w : ℝ) / μ T - 1)]
          exact pow_le_pow_left₀ hδz.le hdiv_gt.le 2
        have h2 : 0 ≤ (1 / N_tol ^ 2) * ((sumPre z₀ w : ℝ) - M2) ^ 2 := by positivity
        linarith
  set q_g : ℝ := ∑ w ∈ E_good, nhTrajProb u 0 z₀ T w
  have hqg_ge : p_g ≤ q_g := by
    have h1 := nhExpect_const_mul (1 / δ_z ^ 2) 0 z₀ T hvarZ.1
    have h2 := nhExpect_const_mul (1 / N_tol ^ 2) 0 z₀ T hvarS.1
    have h01 := nhExpect_add 0 z₀ T hE_ind.1 h1.1
    have h012 := nhExpect_add 0 z₀ T h01.1 h2.1
    have hmono := nhExpect_mono (fun j => (hu_pos j).le) 0 z₀ T hcheb_pt hconst1.1 h012.1
    rw [hconst1.2, h012.2, h01.2, hE_ind.2, h1.2, h2.2, hvarZ.2] at hmono
    have hq_eq : ∑ w ∈ E_good, nhTrajProb u 0 z₀ T w * 1 = q_g := by
      simp [q_g]
    rw [hq_eq] at hmono
    have hS_le : 1 / N_tol ^ 2 * nhExpect u 0 z₀ T (fun w => ((sumPre z₀ w : ℝ) - M2) ^ 2) ≤
        M2 ^ 2 * A / N_tol ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hvarS.2 (by positivity : (0 : ℝ) ≤ 1 / N_tol ^ 2)
      have hrew : 1 / N_tol ^ 2 * (M2 ^ 2 * A) = M2 ^ 2 * A / N_tol ^ 2 := by ring
      linarith only [hmul, hrew]
    have hZ_eq : 1 / δ_z ^ 2 * A = A / δ_z ^ 2 := by ring
    dsimp only [p_g]
    linarith
  have hqg_pos : 0 < q_g := lt_of_lt_of_le hpg_pos hqg_ge
  -- KL upper bound on `E_good`: `∑_{w ∈ E_good, Q w > 0} Q w log(Q w / P w) ≤ D_base + 1`
  have hKL_sum : ∑ w ∈ E_good,
      (if nhTrajProb u 0 z₀ T w = 0 then (0 : ℝ) else
        nhTrajProb u 0 z₀ T w * Real.log (nhTrajProb u 0 z₀ T w / nhTrajProb (fun _ => 1) 0 z₀ T w)) ≤
      D_base + 1 := by
    have hLR := q_logLR_expect hμ'_pos 0 z₀ T
    have hRN := nhExpect_rnRatio hu_pos 0 z₀ T
    have hL_ind := nhExpect_finset_indicator (u := u) 0 z₀ T E_good (nhLogLR u 0 z₀ T)
    -- Pointwise: `(if w ∈ E_good then L w else 0) ≤ L w + rnRatio w` whenever `Q w > 0`
    -- Since `nhExpect` multiplies by `Q w`, compare `Q w * ...` via `if Q w = 0 then 0 else ...`
    let f_lhs : (Fin T → ℕ) → ℝ := fun w => if w ∈ E_good then (if nhTrajProb u 0 z₀ T w = 0 then 0 else nhLogLR u 0 z₀ T w) else 0
    have hf_lhs_ind := nhExpect_finset_indicator (u := u) 0 z₀ T E_good
      (fun w => if nhTrajProb u 0 z₀ T w = 0 then 0 else nhLogLR u 0 z₀ T w)
    -- Notice `nhExpect u 0 z₀ T (fun w => if Q w = 0 then 0 else L w) = nhExpect u 0 z₀ T L`
    -- Even simpler: prove `∀ w, (if w ∈ E_good then L w else 0) * Q w ≤ (L w + rnRatio w) * Q w`?
    -- Wait: on `Q w = 0`, `L w` might be negative, so `0 ≤ L w + 0` could fail!
    -- Fix: for `w ∉ E_good` with `Q w = 0`, we don't care because `nhExpect` ignores `Q w = 0`!
    -- Prove a tiny lemma: `nhExpect_congr_of_pos`: if `∀ w, 0 < nhTrajProb u j z t w → f w ≤ g w`, then `nhExpect f ≤ nhExpect g`!
    have hmono_pos : ∀ (j z t : ℕ) {f g : (Fin t → ℕ) → ℝ},
        (∀ w, 0 < nhTrajProb u j z t w → f w ≤ g w) →
        nhSummable u j z t f → nhSummable u j z t g →
        nhExpect u j z t f ≤ nhExpect u j z t g := by
      intro j z t
      induction t generalizing j z with
      | zero =>
        intro f g hfg _ _
        exact hfg Fin.elim0 (by simp [nhTrajProb])
      | succ t ih =>
        intro f g hfg ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
        simp only [nhExpect]
        refine Summable.tsum_le_tsum (fun k₁ => ?_) hf2 hg2
        have hp_nn : 0 ≤ poisProb (u j * (z : ℝ)) k₁ :=
          poisProb_nonneg (mul_nonneg (hu_pos j).le (Nat.cast_nonneg z)) k₁
        rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
        · rw [← hp0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left (ih (j + 1) k₁ (fun rest hrest => ?_) (hf1 k₁) (hg1 k₁)) hp_pos.le
          exact hfg (Fin.cons k₁ rest) (by simp only [nhTrajProb, Fin.cons_zero, Fin.cons_succ]; exact mul_pos hp_pos hrest)
    have hpt_pos : ∀ w : Fin T → ℕ, 0 < nhTrajProb u 0 z₀ T w →
        (if w ∈ E_good then nhLogLR u 0 z₀ T w else 0) ≤ nhLogLR u 0 z₀ T w + nhRnRatio u 0 z₀ T w := by
      intro w hQpos
      by_cases hw : w ∈ E_good
      · simp only [hw, ↓reduceIte]
        linarith [nhRnRatio_nonneg hu_pos 0 z₀ T w]
      · simp only [hw, ↓reduceIte]
        rw [nhLogLR_eq_log_div hu_pos 0 z₀ T w hQpos]
        unfold nhRnRatio
        simp only [hQpos.ne', ↓reduceIte]
        have hPpos : 0 < nhTrajProb (fun _ => 1) 0 z₀ T w := by
          -- since `Q w > 0`, `P w > 0`
          have hgen : ∀ (j' z' t' : ℕ) (w' : Fin t' → ℕ),
              0 < nhTrajProb u j' z' t' w' → 0 < nhTrajProb (fun _ => 1) j' z' t' w' := by
            intro j' z' t'
            induction t' generalizing j' z' with
            | zero => intro _ _; simp [nhTrajProb]
            | succ t' ih =>
              intro w' h
              simp only [nhTrajProb] at h ⊢
              have ha0 : poisProb (u j' * (z' : ℝ)) (w' 0) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl 0 h
              have hb0 : nhTrajProb u (j' + 1) (w' 0) t' (fun i => w' i.succ) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl 0 h
              have ha1 : 0 < poisProb (1 * (z' : ℝ)) (w' 0) :=
                lt_of_le_of_ne (poisProb_nonneg (by positivity) _)
                  (Ne.symm (fun h0 => ha0 ((poisProb_pos_of_pos_mul (hu_pos j') z' (w' 0)).mpr h0)))
              have hb1 : 0 < nhTrajProb u (j' + 1) (w' 0) t' (fun i => w' i.succ) :=
                lt_of_le_of_ne (nhTrajProb_nonneg (fun i => (hu_pos i).le) _ _ _ _) hb0.symm
              exact mul_pos ha1 (ih (j' + 1) (w' 0) (fun i => w' i.succ) hb1)
          exact hgen 0 z₀ T w hQpos
        have hlog_inv : -Real.log (nhTrajProb u 0 z₀ T w / nhTrajProb (fun _ => 1) 0 z₀ T w) =
            Real.log (nhTrajProb (fun _ => 1) 0 z₀ T w / nhTrajProb u 0 z₀ T w) := by
          rw [← Real.log_inv, inv_div]
        have hle := Real.log_le_sub_one_of_pos (div_pos hPpos hQpos)
        linarith
    have hadd := nhExpect_add 0 z₀ T hLR.1 hRN.1
    have hle := hmono_pos 0 z₀ T hpt_pos hL_ind.1 hadd.1
    rw [hL_ind.2, hadd.2, hLR.2, hRN.2, hz₀_eq, one_mul] at hle
    have hsum_eq : ∑ w ∈ E_good,
        (if nhTrajProb u 0 z₀ T w = 0 then (0 : ℝ) else
          nhTrajProb u 0 z₀ T w * Real.log (nhTrajProb u 0 z₀ T w / nhTrajProb (fun _ => 1) 0 z₀ T w)) =
        ∑ w ∈ E_good, nhTrajProb u 0 z₀ T w * nhLogLR u 0 z₀ T w := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases h0 : nhTrajProb u 0 z₀ T w = 0
      · simp [h0]
      · have hpos : 0 < nhTrajProb u 0 z₀ T w :=
          lt_of_le_of_ne (nhTrajProb_nonneg (fun j => (hu_pos j).le) 0 z₀ T w) (Ne.symm h0)
        simp only [h0, ↓reduceIte, nhLogLR_eq_log_div hu_pos 0 z₀ T w hpos]
    rw [hsum_eq]
    have hD_le : ∑ i ∈ Finset.range T, μ' (0 + i) * phi (u (0 + i)) ≤ D_base := by
      have heq_sum : ∑ i ∈ Finset.range T, μ' (0 + i) * phi (u (0 + i)) =
          ∑ i ∈ Finset.range T, μ i * phi (μ (i + 1) / μ i) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hiT : i < T := Finset.mem_range.mp hi
        dsimp only [u]
        rw [zero_add, hμ'_eq i (le_of_lt hiT), hμ'_eq (i + 1) hiT]
      rw [heq_sum]
      exact lemma7_3b_dkl_base_le hC hθ₀0 hθ₀_le hω0 T hθT hsinω
    linarith
  -- Apply `kl_jensen_finset`
  have hkl := kl_jensen_finset E_good
    (fun w => nhTrajProb u 0 z₀ T w)
    (fun w => nhTrajProb (fun _ => 1) 0 z₀ T w)
    (fun w _ => nhTrajProb_nonneg (fun j => (hu_pos j).le) 0 z₀ T w)
    (fun w _ => nhTrajProb_nonneg (fun _ => zero_le_one) 0 z₀ T w)
    (fun w _ hQpos => by
      have hgen : ∀ (j' z' t' : ℕ) (w' : Fin t' → ℕ),
          0 < nhTrajProb u j' z' t' w' → 0 < nhTrajProb (fun _ => 1) j' z' t' w' := by
        intro j' z' t'
        induction t' generalizing j' z' with
        | zero => intro _ _; simp [nhTrajProb]
        | succ t' ih =>
          intro w' h
          simp only [nhTrajProb] at h ⊢
          have ha0 : poisProb (u j' * (z' : ℝ)) (w' 0) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl 0 h
          have hb0 : nhTrajProb u (j' + 1) (w' 0) t' (fun i => w' i.succ) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl 0 h
          have ha1 : 0 < poisProb (1 * (z' : ℝ)) (w' 0) :=
            lt_of_le_of_ne (poisProb_nonneg (by positivity) _)
              (Ne.symm (fun h0 => ha0 ((poisProb_pos_of_pos_mul (hu_pos j') z' (w' 0)).mpr h0)))
          have hb1 : 0 < nhTrajProb u (j' + 1) (w' 0) t' (fun i => w' i.succ) :=
            lt_of_le_of_ne (nhTrajProb_nonneg (fun i => (hu_pos i).le) _ _ _ _) hb0.symm
          exact mul_pos ha1 (ih (j' + 1) (w' 0) (fun i => w' i.succ) hb1)
      exact hgen 0 z₀ T w hQpos)
    hqg_pos rfl hKL_sum
  have hP_eq : ∑ w ∈ E_good, nhTrajProb (fun _ => 1) 0 z₀ T w =
      ∑ w ∈ E_good, gwTrajProb 1 z₀ (List.ofFn w) :=
    Finset.sum_congr rfl (fun w _ => nhTrajProb_const_eq_gwTrajProb 1 0 z₀ T w)
  rw [hP_eq] at hkl
  -- Monotonicity of `p ↦ p * exp(-(D_base + 1) / p)` for `D_base + 1 ≥ 0` and `0 < p_g ≤ q_g`
  have hD_nn : 0 ≤ D_base + 1 := by
    have hD0 : 0 ≤ ∑ i ∈ Finset.range T, μ i * phi (μ (i + 1) / μ i) := by
      refine Finset.sum_nonneg (fun i hi => ?_)
      have hiT : i < T := Finset.mem_range.mp hi
      have h1 : 0 < μ i := hμ'_eq i (le_of_lt hiT) ▸ hμ'_pos i
      have h2 : 0 < μ (i + 1) := hμ'_eq (i + 1) hiT ▸ hμ'_pos (i + 1)
      exact mul_nonneg h1.le (phi_nonneg (div_pos h2 h1))
    have hD_le := lemma7_3b_dkl_base_le hC hθ₀0 hθ₀_le hω0 T hθT hsinω
    dsimp only [D_base] at hD_le ⊢
    linarith only [hD0, hD_le]
  have hexp_mono : Real.exp (-(D_base + 1) / p_g) ≤ Real.exp (-(D_base + 1) / q_g) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hD_nn hpg_pos hqg_ge
  exact le_trans (mul_le_mul hqg_ge hexp_mono (Real.exp_pos _).le hqg_pos.le) hkl

/-! ## Layer 7: Stage-3 Forest Height Bound & `B`-Block Forest Decomposition -/

/-- Exact total-progeny weight `G_r^ν(m') = (r / m') * poisProb (ν m') (m' - r)`. -/
private noncomputable def stage3G (r m' : ℕ) (ν : ℝ) : ℝ :=
  ((r : ℝ) / (m' : ℝ)) * poisProb (ν * (m' : ℝ)) (m' - r)

/-- Elementary `s^3 e^{-s} ≤ 27 e^{-3}` for `s ≥ 0`. -/
private lemma cube_mul_exp_neg_le {s : ℝ} (hs : 0 ≤ s) :
    s ^ 3 * Real.exp (-s) ≤ 27 * Real.exp (-3) := by
  have h1 : s / 3 ≤ Real.exp (s / 3 - 1) := by linarith [Real.add_one_le_exp (s / 3 - 1)]
  have h3 : (s / 3) ^ 3 ≤ (Real.exp (s / 3 - 1)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  rw [← Real.exp_nat_mul] at h3
  have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-s)).le
  rw [← Real.exp_add] at hmul
  have hexp : (3 : ℕ) * (s / 3 - 1) + -s = -3 := by push_cast; ring
  rw [hexp] at hmul
  have hlhs : (s / 3) ^ 3 * Real.exp (-s) = s ^ 3 * Real.exp (-s) / 27 := by ring
  rw [hlhs] at hmul
  linarith

/-- Elementary `-log(1 - t) ≤ t + t^2 / (2 (1 - t))` for `t ∈ [0, 1)`. -/
private lemma neg_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    -Real.log (1 - t) ≤ t + t ^ 2 / (2 * (1 - t)) := by
  let g : ℝ → ℝ := fun s => s + s ^ 2 / (2 * (1 - s)) + Real.log (1 - s)
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (s ^ 2 / (2 * (1 - s) ^ 2)) s := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have ha : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id' s
    have hb : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * (1 - x))) ((2 * s - s ^ 2) / (2 * (1 - s) ^ 2)) s := by
      have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        convert (hasDerivAt_id' s).pow 2 using 1; norm_num
      have hden : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) s := by
        convert ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).const_mul 2 using 1; ring
      convert hnum.div hden (by positivity : 2 * (1 - s) ≠ 0) using 1
      field_simp [h1s.ne']; ring
    have hc : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - s)) s := by
      have hcomp : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - s)⁻¹ * (0 - 1)) s :=
        HasDerivAt.comp (h₂ := Real.log) s (Real.hasDerivAt_log h1s.ne')
          ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s))
      convert hcomp using 1; field_simp [h1s.ne']; ring
    convert (ha.add hb).add hc using 1
    field_simp [h1s.ne']; ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs; exact (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hderiv s hs').deriv]; positivity
  have h0 : g 0 = 0 := by simp [g]
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [g] at hge h0
  linarith

set_option maxHeartbeats 1200000 in
/-- Stage-3 local-limit ratio bound: `G_{r-1}^ν(ℓ) ≤ 1.58 G_r^ν(m')` for all `r - 1 ≤ ℓ ≤ m'`. -/
private lemma stage3_G_ratio_le {r m' : ℕ} (hr : 200 ≤ r) (hm'_r : 50 * r ≤ m')
    (hm'_10k : 10000 ≤ m') (hρ : (251 / 100 : ℝ) ≤ (r : ℝ) / Real.sqrt (m' : ℝ))
    {ℓ : ℕ} (hℓ_lo : r - 1 ≤ ℓ) (hℓ_hi : ℓ ≤ m') :
    let ν : ℝ := 1 - (r : ℝ) / (m' : ℝ)
    stage3G (r - 1) ℓ ν ≤ (158 / 100 : ℝ) * stage3G r m' ν := by
  intro ν
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    have : 1 ≤ ℓ := by omega
    exact Nat.cast_pos.mpr this
  have hrm'_le : (r : ℝ) / (m' : ℝ) ≤ 1 / 50 := by
    rw [div_le_iff₀ hm'_pos]
    have h50 : (50 : ℝ) * (r : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_r
    linarith only [h50]
  have hν_ge : (49 / 50 : ℝ) ≤ ν := by dsimp only [ν]; linarith
  have hν_pos : 0 < ν := by linarith
  have hν_lt1 : ν < 1 := by dsimp only [ν]; linarith [div_pos hr_pos hm'_pos]
  have hνm' : ν * (m' : ℝ) = ((m' - r : ℕ) : ℝ) := by
    have hle : r ≤ m' := by omega
    rw [Nat.cast_sub hle]; dsimp only [ν]; field_simp [hm'_pos.ne']
  have hmr_ge : 1 ≤ m' - r := by omega
  have hmr_pos : (0 : ℝ) < ((m' - r : ℕ) : ℝ) := Nat.cast_pos.mpr hmr_ge
  -- Lower bound on `stage3G r m' ν`
  have hG_lo : Real.exp (-1 / (12 * ((m' - r : ℕ) : ℝ))) * (r : ℝ) /
      ((m' : ℝ) * Real.sqrt (2 * Real.pi * ((m' - r : ℕ) : ℝ))) ≤ stage3G r m' ν := by
    unfold stage3G
    rw [hνm']
    have hpl := poisProb_lower hmr_pos hmr_ge
    rw [div_self hmr_pos.ne', phi_one, mul_zero, Real.exp_zero, mul_one] at hpl
    have hmul := mul_le_mul_of_nonneg_left hpl (div_pos hr_pos hm'_pos).le
    refine le_trans (le_of_eq ?_) hmul
    ring
  have hmr_ge_9800 : (9800 : ℝ) ≤ ((m' - r : ℕ) : ℝ) := by
    have : 9800 ≤ m' - r := by omega
    exact_mod_cast this
  have hexp_mr : (9999 / 10000 : ℝ) ≤ Real.exp (-1 / (12 * ((m' - r : ℕ) : ℝ))) := by
    have h1 : -1 / 10000 ≤ -1 / (12 * ((m' - r : ℕ) : ℝ)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact le_trans (by linarith [Real.add_one_le_exp (-1 / 10000 : ℝ)]) (Real.exp_le_exp.mpr h1)
  have hG_lo' : (9999 / 10000 : ℝ) * (r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ))) ≤
      stage3G r m' ν := by
    refine le_trans ?_ hG_lo
    have hsqrt_le : Real.sqrt (2 * Real.pi * ((m' - r : ℕ) : ℝ)) ≤ Real.sqrt (2 * Real.pi * (m' : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have hle : ((m' - r : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast Nat.sub_le m' r
      nlinarith [Real.pi_pos]
    have h1 : (9999 / 10000 : ℝ) * (r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ))) ≤
        Real.exp (-1 / (12 * ((m' - r : ℕ) : ℝ))) * (r : ℝ) /
          ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ))) := by gcongr
    have h2 : Real.exp (-1 / (12 * ((m' - r : ℕ) : ℝ))) * (r : ℝ) /
          ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ))) ≤
        Real.exp (-1 / (12 * ((m' - r : ℕ) : ℝ))) * (r : ℝ) /
          ((m' : ℝ) * Real.sqrt (2 * Real.pi * ((m' - r : ℕ) : ℝ))) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hsqrt_le hm'_pos.le
    linarith
  have hm'_le_r2 : (m' : ℝ) ≤ (r : ℝ) ^ 2 / (251 / 100 : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 : (251 / 100 : ℝ) * Real.sqrt (m' : ℝ) ≤ (r : ℝ) := by
      rwa [le_div_iff₀ (Real.sqrt_pos.mpr hm'_pos)] at hρ
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt hm'_pos.le] at h2
    linarith
  -- Split into the 3 regimes for `ℓ`
  by_cases hcase1 : m' / 2 ≤ ℓ
  · -- Regime 1: `m' / 2 ≤ ℓ ≤ m'`
    have hq_ge1 : 1 ≤ ℓ - (r - 1) := by omega
    have hq_pos : (0 : ℝ) < ((ℓ - (r - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hq_ge1
    have hG_up : stage3G (r - 1) ℓ ν ≤
        ((r : ℝ) / (ℓ : ℝ)) *
          (Real.exp (-(ν * (ℓ : ℝ)) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)))) /
            Real.sqrt (2 * Real.pi * ((ℓ - (r - 1) : ℕ) : ℝ))) := by
      unfold stage3G
      have hpu := poisProb_upper (mul_pos hν_pos hℓ_pos) hq_ge1
      have hr'_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have h1 := mul_le_mul_of_nonneg_left hpu (by positivity : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) / (ℓ : ℝ))
      have h2 : ((r - 1 : ℕ) : ℝ) / (ℓ : ℝ) ≤ (r : ℝ) / (ℓ : ℝ) :=
        div_le_div_of_nonneg_right hr'_le hℓ_pos.le
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
    set u : ℝ := (ℓ : ℝ) / (m' : ℝ)
    set t : ℝ := 1 - u
    have hu_ge : (499 / 1000 : ℝ) ≤ u := by
      dsimp only [u]; rw [le_div_iff₀ hm'_pos]
      have : m' ≤ 2 * ℓ + 1 := by omega
      have h1 : (m' : ℝ) ≤ 2 * (ℓ : ℝ) + 1 := by exact_mod_cast this
      have h2 : (10000 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_10k
      linarith
    have hu_le1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one hm'_pos]; exact_mod_cast hℓ_hi
    have hu_pos : 0 < u := by linarith
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht_le : t ≤ 501 / 1000 := by dsimp only [t]; linarith
    have hq_ge_095 : (95 / 100 : ℝ) * (ℓ : ℝ) ≤ ((ℓ - (r - 1) : ℕ) : ℝ) := by
      have : 20 * (r - 1) ≤ ℓ := by omega
      have h1 : 20 * ((r - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hℓ_lo]; linarith
    -- Ratio of prefactors: `(r / ℓ) / √(2π q) ≤ 1.03 * u^{-3/2} * (r / m') / √(2π m')`
    have hpref_ratio : ((r : ℝ) / (ℓ : ℝ)) / Real.sqrt (2 * Real.pi * ((ℓ - (r - 1) : ℕ) : ℝ)) ≤
        (103 / 100 : ℝ) * (1 / (u * Real.sqrt u)) *
          ((r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) := by
      have hsq_q : Real.sqrt ((95 / 100 : ℝ) * (ℓ : ℝ)) ≤ Real.sqrt ((ℓ - (r - 1) : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt hq_ge_095
      have hsq_split1 : Real.sqrt (2 * Real.pi * ((ℓ - (r - 1) : ℕ) : ℝ)) =
          Real.sqrt (2 * Real.pi) * Real.sqrt ((ℓ - (r - 1) : ℕ) : ℝ) :=
        Real.sqrt_mul (by positivity) _
      have hsq_split2 : Real.sqrt (2 * Real.pi * (m' : ℝ)) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (m' : ℝ) :=
        Real.sqrt_mul (by positivity) _
      have hsq_u : Real.sqrt u = Real.sqrt (ℓ : ℝ) / Real.sqrt (m' : ℝ) :=
        Real.sqrt_div (Nat.cast_nonneg ℓ) (m' : ℝ)
      have h95 : (1 : ℝ) / Real.sqrt (95 / 100 : ℝ) ≤ 103 / 100 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have : (1 : ℝ) ≤ (103 / 100 : ℝ) ^ 2 * (95 / 100 : ℝ) := by norm_num
        have hsq : ((103 / 100 : ℝ) * Real.sqrt (95 / 100 : ℝ)) ^ 2 = (103 / 100 : ℝ) ^ 2 * (95 / 100 : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        nlinarith [sq_nonneg ((103 / 100 : ℝ) * Real.sqrt (95 / 100 : ℝ) - 1),
          show 0 ≤ (103 / 100 : ℝ) * Real.sqrt (95 / 100 : ℝ) by positivity]
      rw [hsq_split1, hsq_split2, hsq_u]
      have h1 : ((r : ℝ) / (ℓ : ℝ)) / (Real.sqrt (2 * Real.pi) * Real.sqrt ((ℓ - (r - 1) : ℕ) : ℝ)) ≤
          ((r : ℝ) / (ℓ : ℝ)) / (Real.sqrt (2 * Real.pi) * (Real.sqrt (95 / 100 : ℝ) * Real.sqrt (ℓ : ℝ))) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [← Real.sqrt_mul (by norm_num)]
        exact mul_le_mul_of_nonneg_left hsq_q (by positivity)
      refine le_trans h1 ?_
      have hrew : ((r : ℝ) / (ℓ : ℝ)) / (Real.sqrt (2 * Real.pi) * (Real.sqrt (95 / 100 : ℝ) * Real.sqrt (ℓ : ℝ))) =
          (1 / Real.sqrt (95 / 100 : ℝ)) * (1 / (u * (Real.sqrt (ℓ : ℝ) / Real.sqrt (m' : ℝ)))) *
            ((r : ℝ) / ((m' : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt (m' : ℝ)))) := by
        dsimp only [u]
        have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have h95ne : Real.sqrt (95 / 100 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsl : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓ_pos).ne'
        have hsm : Real.sqrt (m' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm'_pos).ne'
        field_simp [hℓ_pos.ne', hm'_pos.ne', h2pi, h95ne, hsl, hsm]
      rw [hrew]
      gcongr
    -- Bound `(1 / (u * √u)) * exp(-ν ℓ * phi(q / (ν ℓ))) ≤ 1.50`
    have hexp_comb : (1 / (u * Real.sqrt u)) *
        Real.exp (-(ν * (ℓ : ℝ)) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)))) ≤ 150 / 100 := by
      have hlog_u : Real.log (1 / (u * Real.sqrt u)) = -(3 / 2 : ℝ) * Real.log (1 - t) := by
        have h1 : u = 1 - t := by dsimp only [t]; ring
        rw [h1, one_div, Real.log_inv, Real.log_mul (by linarith) (Real.sqrt_pos.mpr (by linarith)).ne',
          Real.log_sqrt (by linarith)]
        ring
      have hneg_log : -(3 / 2 : ℝ) * Real.log (1 - t) ≤ (3 / 2 : ℝ) * (t + t ^ 2 / (2 * (1 - t))) := by
        have h := neg_log_one_sub_le ht0 (by linarith)
        linarith
      -- Lower bound `ν ℓ * phi(q / (ν ℓ))`
      have hphi_lb : (max ((251 / 100 : ℝ) * t - 1 / 100) 0) ^ 2 / (2 * (1 - t)) ≤
          ν * (ℓ : ℝ) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ))) := by
        by_cases hrt : (251 / 100 : ℝ) * t ≤ 1 / 100
        · rw [max_eq_right (by linarith), zero_pow (by norm_num), zero_div]
          exact mul_nonneg (mul_pos hν_pos hℓ_pos).le (phi_nonneg (div_pos hq_pos (mul_pos hν_pos hℓ_pos)))
        · push Not at hrt
          rw [max_eq_left (by linarith)]
          have hdiff : ν * (ℓ : ℝ) - ((ℓ - (r - 1) : ℕ) : ℝ) = (r : ℝ) * t - 1 := by
            have hr1 : 1 ≤ r := by omega
            rw [Nat.cast_sub hℓ_lo, Nat.cast_sub hr1, Nat.cast_one]
            dsimp only [ν, t, u]; field_simp [hm'_pos.ne']; ring
          have hrt_ge : (251 / 100 : ℝ) * t - 1 / 100 ≤ ((r : ℝ) * t - 1) / Real.sqrt (m' : ℝ) := by
            have h1 : 1 / Real.sqrt (m' : ℝ) ≤ 1 / 100 := by
              rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hm'_pos) (by norm_num), one_mul, one_mul]
              rw [Real.le_sqrt (by norm_num) hm'_pos.le]
              have h10k : (10000 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_10k
              linarith only [h10k]
            have h2 : (251 / 100 : ℝ) * t ≤ ((r : ℝ) / Real.sqrt (m' : ℝ)) * t :=
              mul_le_mul_of_nonneg_right hρ ht0
            rw [sub_div, mul_div_right_comm]
            linarith only [h1, h2]
          have hdiff_pos : 0 < (r : ℝ) * t - 1 := by
            have : 0 < ((r : ℝ) * t - 1) / Real.sqrt (m' : ℝ) := by linarith
            exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hm'_pos)).mp this
          have hrat_le1 : ((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)) ≤ 1 := by
            rw [div_le_one (mul_pos hν_pos hℓ_pos)]; linarith
          have hphi_ge := div_max_le_phi (div_pos hq_pos (mul_pos hν_pos hℓ_pos))
          rw [max_eq_left hrat_le1, mul_one] at hphi_ge
          have h1 : (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)) - 1) ^ 2 =
              ((r : ℝ) * t - 1) ^ 2 / (ν * (ℓ : ℝ)) ^ 2 := by
            rw [show ((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)) - 1 = -((r : ℝ) * t - 1) / (ν * (ℓ : ℝ)) by
              field_simp [(mul_pos hν_pos hℓ_pos).ne']; linarith]
            ring
          rw [h1] at hphi_ge
          have hmul := mul_le_mul_of_nonneg_left hphi_ge (mul_pos hν_pos hℓ_pos).le
          have hsimp : ν * (ℓ : ℝ) * (((r : ℝ) * t - 1) ^ 2 / (ν * (ℓ : ℝ)) ^ 2 / 2) =
              ((r : ℝ) * t - 1) ^ 2 / (2 * (ν * (ℓ : ℝ))) := by
            field_simp [(mul_pos hν_pos hℓ_pos).ne']
          rw [hsimp] at hmul
          have hden : 2 * (ν * (ℓ : ℝ)) ≤ 2 * (1 - t) * (m' : ℝ) := by
            have h1u : 1 - t = u := by dsimp only [t]; ring
            rw [h1u]; dsimp only [u]; field_simp [hm'_pos.ne']
            nlinarith
          have h2 : ((r : ℝ) * t - 1) ^ 2 / (2 * (1 - t) * (m' : ℝ)) ≤
              ((r : ℝ) * t - 1) ^ 2 / (2 * (ν * (ℓ : ℝ))) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
          have h3 : ((251 / 100 : ℝ) * t - 1 / 100) ^ 2 / (2 * (1 - t)) ≤
              ((r : ℝ) * t - 1) ^ 2 / (2 * (1 - t) * (m' : ℝ)) := by
            have hsq := pow_le_pow_left₀ (by linarith) hrt_ge 2
            rw [div_pow, Real.sq_sqrt hm'_pos.le] at hsq
            have hdiv := div_le_div_of_nonneg_right hsq (by linarith only [ht_le] : (0 : ℝ) ≤ 2 * (1 - t))
            refine le_trans hdiv (le_of_eq ?_)
            field_simp [hm'_pos.ne', show (1 : ℝ) - t ≠ 0 by linarith]
          linarith
      -- Now compare log LHS ≤ 0.35 ≤ log(1.50)
      rw [← Real.log_le_log_iff (by positivity) (by norm_num)]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, hlog_u]
      have hquad : (3 / 2 : ℝ) * (t + t ^ 2 / (2 * (1 - t))) -
          (max ((251 / 100 : ℝ) * t - 1 / 100) 0) ^ 2 / (2 * (1 - t)) ≤ 33 / 100 := by
        have h1mt : (499 / 1000 : ℝ) ≤ 1 - t := by linarith
        have h1mt_pos : 0 < 1 - t := by linarith
        rw [show (3 / 2 : ℝ) * (t + t ^ 2 / (2 * (1 - t))) -
            (max ((251 / 100 : ℝ) * t - 1 / 100) 0) ^ 2 / (2 * (1 - t)) =
            (3 * t * (1 - t) + (3 / 2 : ℝ) * t ^ 2 - (max ((251 / 100 : ℝ) * t - 1 / 100) 0) ^ 2) /
              (2 * (1 - t)) by field_simp [h1mt_pos.ne']]
        rw [div_le_iff₀ (by positivity)]
        by_cases hrt : (251 / 100 : ℝ) * t ≤ 1 / 100
        · rw [max_eq_right (by linarith)]; nlinarith
        · push Not at hrt; rw [max_eq_left (by linarith)]; nlinarith
      have hlog15 : (33 / 100 : ℝ) ≤ Real.log (150 / 100 : ℝ) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h1 : Real.exp (-(33 / 100 : ℝ)) ≥ 67 / 100 := by linarith [Real.add_one_le_exp (-(33 / 100 : ℝ))]
        have h2 : Real.exp (33 / 100 : ℝ) * Real.exp (-(33 / 100 : ℝ)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos (33 / 100 : ℝ)]
      linarith
    calc stage3G (r - 1) ℓ ν
        ≤ (((r : ℝ) / (ℓ : ℝ)) / Real.sqrt (2 * Real.pi * ((ℓ - (r - 1) : ℕ) : ℝ))) *
            Real.exp (-(ν * (ℓ : ℝ)) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)))) := by
          linarith [show ((r : ℝ) / (ℓ : ℝ)) *
            (Real.exp (-(ν * (ℓ : ℝ)) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)))) /
              Real.sqrt (2 * Real.pi * ((ℓ - (r - 1) : ℕ) : ℝ))) =
            (((r : ℝ) / (ℓ : ℝ)) / Real.sqrt (2 * Real.pi * ((ℓ - (r - 1) : ℕ) : ℝ))) *
              Real.exp (-(ν * (ℓ : ℝ)) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)))) by ring]
      _ ≤ ((103 / 100 : ℝ) * (1 / (u * Real.sqrt u)) *
            ((r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ))))) *
            Real.exp (-(ν * (ℓ : ℝ)) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)))) :=
          mul_le_mul_of_nonneg_right hpref_ratio (Real.exp_pos _).le
      _ = (103 / 100 : ℝ) * ((1 / (u * Real.sqrt u)) *
            Real.exp (-(ν * (ℓ : ℝ)) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ))))) *
            ((r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) := by ring
      _ ≤ (103 / 100 : ℝ) * (150 / 100 : ℝ) *
            ((r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) := by gcongr
      _ ≤ (158 / 100 : ℝ) * ((9999 / 10000 : ℝ) * (r : ℝ) /
            ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) := by
          have hnn : 0 ≤ (r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ))) := by positivity
          have hrew : (158 / 100 : ℝ) * ((9999 / 10000 : ℝ) * (r : ℝ) /
              ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) =
              ((158 / 100 : ℝ) * (9999 / 10000 : ℝ)) *
                ((r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ ≤ (158 / 100 : ℝ) * stage3G r m' ν := by gcongr
  · -- `ℓ < m' / 2`
    by_cases hcase2 : 2 * (r - 1) ≤ ℓ
    · -- Regime 2: `2 * (r - 1) ≤ ℓ < m' / 2`
      have hq_ge1 : 1 ≤ ℓ - (r - 1) := by omega
      have hq_pos : (0 : ℝ) < ((ℓ - (r - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hq_ge1
      have hq_ge_half : (ℓ : ℝ) / 2 ≤ ((ℓ - (r - 1) : ℕ) : ℝ) := by
        have : ℓ ≤ 2 * (ℓ - (r - 1)) := by omega
        have h1 : (ℓ : ℝ) ≤ 2 * ((ℓ - (r - 1) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hℓ_lt_half : (ℓ : ℝ) < (m' : ℝ) / 2 := by
        have : 2 * ℓ < m' := by omega
        have h1 : 2 * (ℓ : ℝ) < (m' : ℝ) := by exact_mod_cast this
        linarith
      have hdiff_ge : (495 / 1000 : ℝ) * (r : ℝ) ≤ ν * (ℓ : ℝ) - ((ℓ - (r - 1) : ℕ) : ℝ) := by
        have hr1 : 1 ≤ r := by omega
        rw [Nat.cast_sub hℓ_lo, Nat.cast_sub hr1, Nat.cast_one]
        dsimp only [ν]
        have h1 : (r : ℝ) / (m' : ℝ) * (ℓ : ℝ) ≤ (r : ℝ) / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hm'_pos]; nlinarith
        have h2 : (200 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hphi_lb : (1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ) ≤
          ν * (ℓ : ℝ) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ))) := by
        have hrat_le1 : ((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)) ≤ 1 := by
          rw [div_le_one (mul_pos hν_pos hℓ_pos)]; nlinarith
        have hphi_ge := div_max_le_phi (div_pos hq_pos (mul_pos hν_pos hℓ_pos))
        rw [max_eq_left hrat_le1, mul_one] at hphi_ge
        have hmul := mul_le_mul_of_nonneg_left hphi_ge (mul_pos hν_pos hℓ_pos).le
        have hsimp : ν * (ℓ : ℝ) * ((((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)) - 1) ^ 2 / 2) =
            (ν * (ℓ : ℝ) - ((ℓ - (r - 1) : ℕ) : ℝ)) ^ 2 / (2 * (ν * (ℓ : ℝ))) := by
          field_simp [(mul_pos hν_pos hℓ_pos).ne']; ring
        rw [hsimp] at hmul
        have hsq : ((495 / 1000 : ℝ) * (r : ℝ)) ^ 2 ≤ (ν * (ℓ : ℝ) - ((ℓ - (r - 1) : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiff_ge 2
        have h1 : ((495 / 1000 : ℝ) * (r : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) ≤
            (ν * (ℓ : ℝ) - ((ℓ - (r - 1) : ℕ) : ℝ)) ^ 2 / (2 * (ν * (ℓ : ℝ))) :=
          div_le_div₀ (by positivity) hsq (by positivity) (by nlinarith)
        have h2 : (1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ) ≤ ((495 / 1000 : ℝ) * (r : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) := by
          rw [div_le_div_iff₀ hℓ_pos (by positivity)]
          nlinarith only [hℓ_pos, sq_nonneg (r : ℝ)]
        linarith
      -- Bound `(m'/ℓ)^{3/2} * exp(-0.1225 r^2 / ℓ) ≤ 0.70` via `cube_mul_exp_neg_le`
      have hml_exp : ((m' : ℝ) / (ℓ : ℝ)) * Real.sqrt ((m' : ℝ) / (ℓ : ℝ)) *
          Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) ≤ 70 / 100 := by
        have hsq_le : (((m' : ℝ) / (ℓ : ℝ)) * Real.sqrt ((m' : ℝ) / (ℓ : ℝ)) *
            Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ))) ^ 2 ≤ (70 / 100 : ℝ) ^ 2 := by
          have hpow : (((m' : ℝ) / (ℓ : ℝ)) * Real.sqrt ((m' : ℝ) / (ℓ : ℝ)) *
              Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ))) ^ 2 =
              ((m' : ℝ) / (ℓ : ℝ)) ^ 3 * Real.exp (-(245 / 1000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
            have hexp : (2 : ℕ) * (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) =
                -(245 / 1000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ) := by push_cast; ring
            rw [hexp]; ring
          rw [hpow]
          set s := (245 / 1000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)
          have hs_nn : 0 ≤ s := by positivity
          have hcub := cube_mul_exp_neg_le hs_nn
          have he3 : Real.exp (-3) ≤ 1 / 19 := by
            rw [Real.exp_neg]
            have h1 : (19 : ℝ) ≤ Real.exp 3 := by
              have h := Real.exp_one_gt_d9
              rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
              have h3 : (27 / 10 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
                pow_le_pow_left₀ (by norm_num) (by linarith) 3
              linarith
            exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 3)).mpr (by linarith)
          have hmr3 : ((m' : ℝ) / (r : ℝ) ^ 2) ^ 3 ≤ (1 / (251 / 100 : ℝ) ^ 2) ^ 3 := by
            apply pow_le_pow_left₀ (by positivity) _ 3
            rw [div_le_iff₀ (pow_pos hr_pos 2), one_div_mul_eq_div]
            exact hm'_le_r2
          have hsplit : ((m' : ℝ) / (ℓ : ℝ)) ^ 3 * Real.exp (-s) =
              ((m' : ℝ) / (r : ℝ) ^ 2) ^ 3 * (1 / (245 / 1000 : ℝ)) ^ 3 * (s ^ 3 * Real.exp (-s)) := by
            dsimp only [s]; field_simp [hr_pos.ne', hℓ_pos.ne']
          rw [show -(245 / 1000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ) = -s by dsimp only [s]; ring, hsplit]
          have h1 : ((m' : ℝ) / (r : ℝ) ^ 2) ^ 3 * (1 / (245 / 1000 : ℝ)) ^ 3 * (s ^ 3 * Real.exp (-s)) ≤
              (1 / (251 / 100 : ℝ) ^ 2) ^ 3 * (1 / (245 / 1000 : ℝ)) ^ 3 * (27 * (1 / 19 : ℝ)) := by
            have h27 : s ^ 3 * Real.exp (-s) ≤ 27 * (1 / 19 : ℝ) := by linarith
            gcongr
          linarith [show (1 / (251 / 100 : ℝ) ^ 2) ^ 3 * (1 / (245 / 1000 : ℝ)) ^ 3 * (27 * (1 / 19 : ℝ)) ≤
            (70 / 100 : ℝ) ^ 2 by norm_num]
        nlinarith [show 0 ≤ ((m' : ℝ) / (ℓ : ℝ)) * Real.sqrt ((m' : ℝ) / (ℓ : ℝ)) *
          Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) by positivity]
      have hpu := poisProb_upper (mul_pos hν_pos hℓ_pos) hq_ge1
      have hG_up : stage3G (r - 1) ℓ ν ≤
          Real.sqrt 2 * ((m' : ℝ) / (ℓ : ℝ)) * Real.sqrt ((m' : ℝ) / (ℓ : ℝ)) *
            Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) *
            ((r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) := by
        unfold stage3G
        have hr'_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
        have h1 : stage3G (r - 1) ℓ ν ≤ ((r : ℝ) / (ℓ : ℝ)) *
            (Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) /
              Real.sqrt (2 * Real.pi * ((ℓ : ℝ) / 2))) := by
          unfold stage3G
          have hexp_le : Real.exp (-(ν * (ℓ : ℝ)) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)))) ≤
              Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hneg : -(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ) =
                -((1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) := by ring
            linarith only [hphi_lb, hneg]
          have hsq_le : Real.sqrt (2 * Real.pi * ((ℓ : ℝ) / 2)) ≤ Real.sqrt (2 * Real.pi * ((ℓ - (r - 1) : ℕ) : ℝ)) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
          have h2 : poisProb (ν * (ℓ : ℝ)) (ℓ - (r - 1)) ≤
              Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) / Real.sqrt (2 * Real.pi * ((ℓ : ℝ) / 2)) :=
            le_trans hpu (div_le_div₀ (Real.exp_pos _).le hexp_le (by positivity) hsq_le)
          exact mul_le_mul (div_le_div_of_nonneg_right hr'_le hℓ_pos.le) h2 (poisProb_nonneg (by positivity) _) (by positivity)
        refine le_trans h1 (le_of_eq ?_)
        have hs1 : Real.sqrt (2 * Real.pi * ((ℓ : ℝ) / 2)) = Real.sqrt (2 * Real.pi) * (Real.sqrt (ℓ : ℝ) / Real.sqrt 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_div (Nat.cast_nonneg ℓ)]
        have hs2 : Real.sqrt (2 * Real.pi * (m' : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (m' : ℝ) :=
          Real.sqrt_mul (by positivity) _
        have hs3 : Real.sqrt ((m' : ℝ) / (ℓ : ℝ)) = Real.sqrt (m' : ℝ) / Real.sqrt (ℓ : ℝ) :=
          Real.sqrt_div (Nat.cast_nonneg m') (ℓ : ℝ)
        rw [hs1, hs2, hs3]
        have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsl : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓ_pos).ne'
        have hsm : Real.sqrt (m' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm'_pos).ne'
        have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hℓ_pos.ne', hm'_pos.ne', h2pi, hsl, hsm, hs2ne]
      have hsq2 : Real.sqrt 2 ≤ 142 / 100 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hcoef : Real.sqrt 2 * ((m' : ℝ) / (ℓ : ℝ)) * Real.sqrt ((m' : ℝ) / (ℓ : ℝ)) *
          Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ)) ≤ (158 / 100 : ℝ) * (9999 / 10000 : ℝ) := by
        have h1 : Real.sqrt 2 * (((m' : ℝ) / (ℓ : ℝ)) * Real.sqrt ((m' : ℝ) / (ℓ : ℝ)) *
            Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ))) ≤ (142 / 100 : ℝ) * (70 / 100 : ℝ) :=
          mul_le_mul hsq2 hml_exp (by positivity) (by norm_num)
        linarith
      calc stage3G (r - 1) ℓ ν
          ≤ (Real.sqrt 2 * ((m' : ℝ) / (ℓ : ℝ)) * Real.sqrt ((m' : ℝ) / (ℓ : ℝ)) *
              Real.exp (-(1225 / 10000 : ℝ) * (r : ℝ) ^ 2 / (ℓ : ℝ))) *
              ((r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) := hG_up
        _ ≤ ((158 / 100 : ℝ) * (9999 / 10000 : ℝ)) *
              ((r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (158 / 100 : ℝ) * ((9999 / 10000 : ℝ) * (r : ℝ) /
              ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)))) := by ring
        _ ≤ (158 / 100 : ℝ) * stage3G r m' ν := by gcongr
    · -- Regime 3: `r - 1 ≤ ℓ < 2 * (r - 1)`
      have hℓ_lt : ℓ < 2 * (r - 1) := by omega
      have hG_up : stage3G (r - 1) ℓ ν ≤ Real.exp (-(22 / 100 : ℝ) * (r : ℝ)) := by
        unfold stage3G
        have hfrac_le1 : ((r - 1 : ℕ) : ℝ) / (ℓ : ℝ) ≤ 1 := by
          rw [div_le_one hℓ_pos]; exact_mod_cast hℓ_lo
        have hpois_le : poisProb (ν * (ℓ : ℝ)) (ℓ - (r - 1)) ≤ Real.exp (-(22 / 100 : ℝ) * (r : ℝ)) := by
          by_cases hq0 : ℓ - (r - 1) = 0
          · rw [hq0, poisProb_zero]
            apply Real.exp_le_exp.mpr
            have h1 : (r - 1 : ℕ) ≤ ℓ := hℓ_lo
            have h2 : ((r - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h1
            have h3 : (200 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have h4 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
            nlinarith
          · have hq_ge1 : 1 ≤ ℓ - (r - 1) := Nat.pos_of_ne_zero hq0
            have hq_pos : (0 : ℝ) < ((ℓ - (r - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hq_ge1
            have hpu := poisProb_upper (mul_pos hν_pos hℓ_pos) hq_ge1
            have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((ℓ - (r - 1) : ℕ) : ℝ)) := by
              rw [Real.le_sqrt zero_le_one (by positivity)]
              have : (1 : ℝ) ≤ ((ℓ - (r - 1) : ℕ) : ℝ) := by exact_mod_cast hq_ge1
              nlinarith [Real.pi_gt_three]
            have h1 : poisProb (ν * (ℓ : ℝ)) (ℓ - (r - 1)) ≤
                Real.exp (-(ν * (ℓ : ℝ)) * phi (((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)))) :=
              le_trans hpu (div_le_self (Real.exp_pos _).le hsq_ge1)
            refine le_trans h1 (Real.exp_le_exp.mpr ?_)
            have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
            have hdiff_ge : (95 / 100 : ℝ) * (r : ℝ) ≤ ν * (ℓ : ℝ) - ((ℓ - (r - 1) : ℕ) : ℝ) := by
              rw [Nat.cast_sub hℓ_lo, hr1]
              have hℓ_le : (ℓ : ℝ) ≤ 2 * (r : ℝ) := by
                have : ℓ ≤ 2 * r := by omega
                exact_mod_cast this
              have h3 : (200 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              nlinarith
            have hrat_le1 : ((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)) ≤ 1 := by
              rw [div_le_one (mul_pos hν_pos hℓ_pos)]; nlinarith
            have hphi_ge := div_max_le_phi (div_pos hq_pos (mul_pos hν_pos hℓ_pos))
            rw [max_eq_left hrat_le1, mul_one] at hphi_ge
            have hmul := mul_le_mul_of_nonneg_left hphi_ge (mul_pos hν_pos hℓ_pos).le
            have hsimp : ν * (ℓ : ℝ) * ((((ℓ - (r - 1) : ℕ) : ℝ) / (ν * (ℓ : ℝ)) - 1) ^ 2 / 2) =
                (ν * (ℓ : ℝ) - ((ℓ - (r - 1) : ℕ) : ℝ)) ^ 2 / (2 * (ν * (ℓ : ℝ))) := by
              field_simp [(mul_pos hν_pos hℓ_pos).ne']; ring
            rw [hsimp] at hmul
            have hℓ_le : (ℓ : ℝ) ≤ 2 * (r : ℝ) := by
              have hle : ℓ ≤ 2 * r := by omega
              exact_mod_cast hle
            have h2 : (22 / 100 : ℝ) * (r : ℝ) ≤ (ν * (ℓ : ℝ) - ((ℓ - (r - 1) : ℕ) : ℝ)) ^ 2 / (2 * (ν * (ℓ : ℝ))) := by
              rw [le_div_iff₀ (by positivity)]
              have hsq : ((95 / 100 : ℝ) * (r : ℝ)) ^ 2 ≤ (ν * (ℓ : ℝ) - ((ℓ - (r - 1) : ℕ) : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hdiff_ge 2
              have hνl : ν * (ℓ : ℝ) ≤ 2 * (r : ℝ) := by nlinarith only [hν_lt1, hℓ_pos, hℓ_le]
              nlinarith only [hsq, hνl, hr_pos]
            linarith
        exact le_trans (mul_le_mul_of_nonneg_right hfrac_le1 (poisProb_nonneg (by positivity) _)) (by linarith)
      -- Lower bound `stage3G r m' ν ≥ 5 / r^2`
      have hG_ge_r2 : (5 : ℝ) / (r : ℝ) ^ 2 ≤ stage3G r m' ν := by
        refine le_trans ?_ hG_lo'
        have hsqrt_m : Real.sqrt (m' : ℝ) ≤ (r : ℝ) / (251 / 100 : ℝ) := by
          rw [le_div_iff₀ (by norm_num)]
          have h1 := (le_div_iff₀ (Real.sqrt_pos.mpr hm'_pos)).mp hρ
          linarith only [h1]
        have hsqrt_2pi : Real.sqrt (2 * Real.pi) ≤ 26 / 10 := by
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
          have := Real.pi_lt_d2; linarith
        have hden_le : (m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ)) ≤
            (r : ℝ) ^ 3 * (26 / 10 : ℝ) / (251 / 100 : ℝ) ^ 3 := by
          rw [Real.sqrt_mul (by positivity)]
          have h1 : (m' : ℝ) * Real.sqrt (m' : ℝ) ≤ ((r : ℝ) ^ 2 / (251 / 100 : ℝ) ^ 2) * ((r : ℝ) / (251 / 100 : ℝ)) :=
            mul_le_mul hm'_le_r2 hsqrt_m (Real.sqrt_nonneg _) (by positivity)
          have h2 : (m' : ℝ) * (Real.sqrt (2 * Real.pi) * Real.sqrt (m' : ℝ)) =
              Real.sqrt (2 * Real.pi) * ((m' : ℝ) * Real.sqrt (m' : ℝ)) := by ring
          rw [h2]
          have h3 := mul_le_mul hsqrt_2pi h1 (by positivity) (by norm_num)
          linarith [show (26 / 10 : ℝ) * ((r : ℝ) ^ 2 / (251 / 100 : ℝ) ^ 2 * ((r : ℝ) / (251 / 100 : ℝ))) =
            (r : ℝ) ^ 3 * (26 / 10 : ℝ) / (251 / 100 : ℝ) ^ 3 by ring]
        have h1 : (9999 / 10000 : ℝ) * (r : ℝ) / ((r : ℝ) ^ 3 * (26 / 10 : ℝ) / (251 / 100 : ℝ) ^ 3) ≤
            (9999 / 10000 : ℝ) * (r : ℝ) / ((m' : ℝ) * Real.sqrt (2 * Real.pi * (m' : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        refine le_trans ?_ h1
        have hrew : (9999 / 10000 : ℝ) * (r : ℝ) / ((r : ℝ) ^ 3 * (26 / 10 : ℝ) / (251 / 100 : ℝ) ^ 3) =
            ((9999 / 10000 : ℝ) * (251 / 100 : ℝ) ^ 3 / (26 / 10 : ℝ)) / (r : ℝ) ^ 2 := by
          field_simp [hr_pos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      -- Compare `exp(-0.22 r) ≤ 1.58 * (5 / r^2)` via `cube_mul_exp_neg_le`
      have hcub := cube_mul_exp_neg_le (show 0 ≤ (22 / 100 : ℝ) * (r : ℝ) by positivity)
      have he3 : Real.exp (-3) ≤ 1 / 19 := by
        rw [Real.exp_neg]
        have h1 : (19 : ℝ) ≤ Real.exp 3 := by
          have h := Real.exp_one_gt_d9
          rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          have h3 : (27 / 10 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 3
          linarith
        exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 3)).mpr (by linarith)
      have hr200 : (200 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hfin : Real.exp (-(22 / 100 : ℝ) * (r : ℝ)) ≤ (158 / 100 : ℝ) * ((5 : ℝ) / (r : ℝ) ^ 2) := by
        rw [show -(22 / 100 : ℝ) * (r : ℝ) = -((22 / 100 : ℝ) * (r : ℝ)) by ring]
        have h1 : ((22 / 100 : ℝ) * (r : ℝ)) ^ 3 * Real.exp (-((22 / 100 : ℝ) * (r : ℝ))) ≤ 27 * (1 / 19 : ℝ) := by
          linarith only [hcub, he3]
        have h2 : (22 / 100 : ℝ) ^ 3 * (200 : ℝ) * ((r : ℝ) ^ 2 * Real.exp (-((22 / 100 : ℝ) * (r : ℝ)))) ≤
            ((22 / 100 : ℝ) * (r : ℝ)) ^ 3 * Real.exp (-((22 / 100 : ℝ) * (r : ℝ))) := by
          have : (22 / 100 : ℝ) ^ 3 * (200 : ℝ) * (r : ℝ) ^ 2 ≤ ((22 / 100 : ℝ) * (r : ℝ)) ^ 3 := by
            rw [mul_pow]; nlinarith
          nlinarith [Real.exp_pos (-((22 / 100 : ℝ) * (r : ℝ)))]
        have h3 : (r : ℝ) ^ 2 * Real.exp (-((22 / 100 : ℝ) * (r : ℝ))) ≤ (158 / 100 : ℝ) * 5 := by
          nlinarith
        rw [show (158 / 100 : ℝ) * (5 / (r : ℝ) ^ 2) = (158 / 100 : ℝ) * 5 / (r : ℝ) ^ 2 by ring,
          le_div_iff₀ (pow_pos hr_pos 2)]
        linarith
      linarith [mul_le_mul_of_nonneg_left hG_ge_r2 (by norm_num : (0 : ℝ) ≤ 158 / 100)]

/-! ### Stage-3 Forest-Height Survival Bound via 1-Rooted Tree Recursion -/

/-- Canonical root set `{v : Fin m | v.1 < r}` used in `forestHeightLeProb`. -/
private def canonR (r m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun v : Fin m => v.1 < r)

private lemma card_canonR {r m : ℕ} (h : r ≤ m) : (canonR r m).card = r := by
  have hbij : (canonR r m).card = (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v₁ _ v₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro i _; exact ⟨⟨i.1, lt_of_lt_of_le i.2 h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, by ext; rfl⟩
  simpa using hbij

/-- Optional height bound (`none` = unconstrained, `some h` = height `≤ h`). -/
private def forestHasHeightLeOpt {V : Type*} [Fintype V] (R : Finset V) (f : V → V) :
    Option ℕ → Prop
  | none => True
  | some h => forestHasHeightLe R f h

private def optSucc : Option ℕ → Option ℕ
  | none => none
  | some h => some (h + 1)

/-- Number of 1-rooted in-forests on `Fin k` rooted at `0` satisfying `forestHasHeightLeOpt · o`. -/
private noncomputable def treeCount (k : ℕ) (o : Option ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun f : Fin k → Fin k =>
    isRootedInForest (canonR 1 k) f ∧ forestHasHeightLeOpt (canonR 1 k) f o)).card

/-- Transport of rooted in-forest count with optional height bound along an equivalence. -/
private lemma card_rootedInForest_opt_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (R : Finset V) (o : Option ℕ)
    [DecidablePred (fun f : V → V => isRootedInForest R f ∧ forestHasHeightLeOpt R f o)]
    [DecidablePred (fun g : W → W => isRootedInForest (R.map e.toEmbedding) g ∧ forestHasHeightLeOpt (R.map e.toEmbedding) g o)] :
    (Finset.univ.filter (fun f : V → V =>
      isRootedInForest R f ∧ forestHasHeightLeOpt R f o)).card =
    (Finset.univ.filter (fun g : W → W =>
      isRootedInForest (R.map e.toEmbedding) g ∧
      forestHasHeightLeOpt (R.map e.toEmbedding) g o)).card := by
  classical
  have hiter : ∀ (f : V → V) (m : ℕ) (v : V),
      ((fun w => e (f (e.symm w)))^[m]) (e v) = e ((f^[m]) v) := by
    intro f m
    induction m with
    | zero => intro v; rfl
    | succ m ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih v, e.symm_apply_apply]
  refine Finset.card_bij (fun f _ => fun w => e (f (e.symm w))) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rcases hf with ⟨⟨hfix, hreach⟩, hht⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro w hw
      rw [Finset.mem_map] at hw
      rcases hw with ⟨v, hv, rfl⟩
      simp [hfix v hv]
    · intro w
      obtain ⟨m, hm⟩ := hreach (e.symm w)
      refine ⟨m, ?_⟩
      have h1 := hiter f m (e.symm w)
      rw [e.apply_symm_apply] at h1
      rw [h1, Finset.mem_map]
      exact ⟨(f^[m]) (e.symm w), hm, rfl⟩
    · cases o with
      | none => trivial
      | some h =>
        intro w
        have h1 := hiter f h (e.symm w)
        rw [e.apply_symm_apply] at h1
        rw [h1, Finset.mem_map]
        exact ⟨(f^[h]) (e.symm w), hht (e.symm w), rfl⟩
  · intro f₁ _ f₂ _ heq
    ext v
    have h1 := congr_fun heq (e v)
    simp only [e.symm_apply_apply] at h1
    exact e.injective h1
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨⟨hfix, hreach⟩, hht⟩
    let f : V → V := fun v => e.symm (g (e v))
    have hf_eq : (fun w => e (f (e.symm w))) = g := by
      ext w; simp [f]
    refine ⟨f, ?_, hf_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v hv
      have hgv := hfix (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
      simp [f, hgv]
    · intro v
      obtain ⟨m, hm⟩ := hreach (e v)
      refine ⟨m, ?_⟩
      have h1 := hiter f m v
      rw [hf_eq] at h1
      rw [h1, Finset.mem_map] at hm
      rcases hm with ⟨u, hu, heq⟩
      have : u = (f^[m]) v := e.injective heq
      rwa [← this]
    · cases o with
      | none => trivial
      | some h =>
        intro v
        have h1 := hiter f h v
        rw [hf_eq] at h1
        have hm := hht (e v)
        rw [h1, Finset.mem_map] at hm
        rcases hm with ⟨u, hu, heq⟩
        have : u = (f^[h]) v := e.injective heq
        rwa [← this]

private lemma card_rootedInForest_single_eq_treeCount {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (k : ℕ) (hV : Fintype.card V = k) (o : Option ℕ)
    [DecidablePred (fun f : V → V => isRootedInForest {u} f ∧ forestHasHeightLeOpt {u} f o)] :
    (Finset.univ.filter (fun f : V → V =>
      isRootedInForest {u} f ∧ forestHasHeightLeOpt {u} f o)).card = treeCount k o := by
  classical
  have hk_pos : 0 < k := by
    rw [← hV]; exact Fintype.card_pos_iff.mpr ⟨u⟩
  let e0 : V ≃ Fin k := Fintype.equivFinOfCardEq hV
  let r0 : Fin k := ⟨0, hk_pos⟩
  let e : V ≃ Fin k := e0.trans (Equiv.swap (e0 u) r0)
  have heu : e u = r0 := by simp [e]
  have hmap : ({u} : Finset V).map e.toEmbedding = canonR 1 k := by
    ext x
    simp only [Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding, canonR,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, rfl, rfl⟩; simp [heu, r0]
    · intro hx
      refine ⟨u, rfl, ?_⟩
      rw [heu]; ext; simp [r0]; omega
  rw [card_rootedInForest_opt_equiv e {u} o, hmap]
  unfold treeCount
  exact Finset.card_bij (fun g _ => g) (fun g hg => by simpa using hg)
    (fun _ _ _ _ h => h) (fun g hg => ⟨g, by simpa using hg, rfl⟩)

private lemma card_rootedInForest_eq_canon {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (r m : ℕ) (hV : Fintype.card V = m) (hR : R.card = r) (o : Option ℕ)
    [DecidablePred (fun f : V → V => isRootedInForest R f ∧ forestHasHeightLeOpt R f o)]
    [DecidablePred (fun g : Fin m → Fin m => isRootedInForest (canonR r m) g ∧ forestHasHeightLeOpt (canonR r m) g o)] :
    (Finset.univ.filter (fun f : V → V =>
      isRootedInForest R f ∧ forestHasHeightLeOpt R f o)).card =
    (Finset.univ.filter (fun g : Fin m → Fin m =>
      isRootedInForest (canonR r m) g ∧ forestHasHeightLeOpt (canonR r m) g o)).card := by
  classical
  have hr_le : r ≤ m := by rw [← hR, ← hV]; exact Finset.card_le_univ R
  have hR_compl : (Finset.univ \ R).card = m - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV, hR]
  have hC_card : (canonR r m).card = r := card_canonR hr_le
  have hC_compl : (Finset.univ \ canonR r m).card = m - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hC_card]
  have eR : {v : V // v ∈ R} ≃ {w : Fin m // w ∈ canonR r m} :=
    Fintype.equivOfCardEq (by simp [hR, hC_card])
  have eC : {v : V // v ∉ R} ≃ {w : Fin m // w ∉ canonR r m} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {v : V // v ∉ R} = (Finset.univ \ R).card := by
        rw [Fintype.card_subtype]; congr 1; ext v; simp
      have h2 : Fintype.card {w : Fin m // w ∉ canonR r m} = (Finset.univ \ canonR r m).card := by
        rw [Fintype.card_subtype]; congr 1; ext w; simp
      rw [h1, h2, hR_compl, hC_compl])
  let e : V ≃ Fin m :=
    (Equiv.sumCompl (· ∈ R)).symm.trans ((Equiv.sumCongr eR eC).trans (Equiv.sumCompl (· ∈ canonR r m)))
  have hmap : R.map e.toEmbedding = canonR r m := by
    ext w
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simp [e, hv]
    · intro hw
      refine ⟨(eR.symm ⟨w, hw⟩).1, (eR.symm ⟨w, hw⟩).2, ?_⟩
      simp [e, (eR.symm ⟨w, hw⟩).2]
  rw [card_rootedInForest_opt_equiv e R o, hmap]
  exact Finset.card_bij (fun g _ => g) (fun g hg => by simpa using hg)
    (fun _ _ _ _ h => h) (fun g hg => ⟨g, by simpa using hg, rfl⟩)

private lemma card_all_canonR (r m : ℕ) (hr : 1 ≤ r) (hle : r ≤ m) :
    open Classical in
    (Finset.univ.filter (fun g : Fin m → Fin m => isRootedInForest (canonR r m) g)).card =
      if r = m then 1 else r * m ^ (m - r - 1) := by
  classical
  split_ifs with hrm
  · subst hrm
    have hR : canonR r r = Finset.univ := by
      ext v; simp [canonR]
    rw [hR]
    convert card_rootedInForest_univ (V := Fin r)
  · have hlt : r < m := lt_of_le_of_ne hle hrm
    have hR_ne : (canonR r m).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; have := card_canonR hle; rw [h, Finset.card_empty] at this; omega
    have hR_lt : (canonR r m).card < Fintype.card (Fin m) := by
      rw [card_canonR hle, Fintype.card_fin]; exact hlt
    have h := card_rootedInForest (canonR r m) hR_ne hR_lt
    rw [card_canonR hle, Fintype.card_fin] at h
    convert h

/-- Exact formula linking `stage3G` and the rooted in-forest count on `Fin m` with `r` roots. -/
private lemma stage3G_eq_weight_mul_allCard {r m : ℕ} (hr : 1 ≤ r) (hle : r ≤ m) {ν : ℝ} (hν : 0 < ν) :
    open Classical in
    stage3G r m ν =
      Real.exp (-ν * (m : ℝ)) * ν ^ (m - r) / ((m - r).factorial : ℝ) *
        ((Finset.univ.filter (fun g : Fin m → Fin m => isRootedInForest (canonR r m) g)).card : ℝ) := by
  classical
  rw [card_all_canonR r m hr hle]
  unfold stage3G poisProb
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  split_ifs with hrm
  · subst hrm
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      div_self hm_pos.ne', one_mul, neg_mul]
  · have hlt : r < m := lt_of_le_of_ne hle hrm
    have hexp : m - r = (m - r - 1) + 1 := by omega
    rw [mul_pow, hexp, pow_succ]
    push_cast
    rw [pow_succ, neg_mul]
    field_simp [hm_pos.ne']

/-- Number of colorings `c : V → Fin d` with prescribed fiber sizes `ks : Fin d → ℕ`
satisfies `count * ∏ i, (ks i)! = (|V|)!`. -/
private lemma card_colorings_mul_fact :
    ∀ (d : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (ks : Fin d → ℕ),
      (∑ i : Fin d, ks i = Fintype.card V) →
      (Finset.univ.filter (fun c : V → Fin d =>
        ∀ i : Fin d, (Finset.univ.filter (fun v => c v = i)).card = ks i)).card *
        (∏ i : Fin d, (ks i).factorial) = (Fintype.card V).factorial
  | 0, V, _, _, ks, hsum => by
    have hV0 : Fintype.card V = 0 := by simpa using hsum.symm
    have hne : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    have hfilt : (Finset.univ.filter (fun c : V → Fin 0 =>
        ∀ i : Fin 0, (Finset.univ.filter (fun v => c v = i)).card = ks i)).card = 1 := by
      have : Finset.univ.filter (fun c : V → Fin 0 =>
          ∀ i : Fin 0, (Finset.univ.filter (fun v => c v = i)).card = ks i) = Finset.univ := by
        ext c; simp
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hV0, pow_zero]
    rw [hfilt, Fin.prod_univ_zero, hV0]; norm_num
  | d + 1, V, _, _, ks, hsum => by
    have hks0_le : ks 0 ≤ Fintype.card V := by
      rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    let C := Finset.univ.filter (fun c : V → Fin (d + 1) =>
      ∀ i : Fin (d + 1), (Finset.univ.filter (fun v => c v = i)).card = ks i)
    let P := Finset.powersetCard (ks 0) (Finset.univ : Finset V)
    have hfiber : ∀ S ∈ P,
        (C.filter (fun c => Finset.univ.filter (fun v => c v = 0) = S)).card *
          (∏ i : Fin d, (ks i.succ).factorial) = (Fintype.card V - ks 0).factorial := by
      intro S hS
      have hScard : S.card = ks 0 := (Finset.mem_powersetCard.mp hS).2
      let W := {v : V // v ∉ S}
      have hWcard : Fintype.card W = Fintype.card V - ks 0 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
      have hWsum : ∑ i : Fin d, ks i.succ = Fintype.card W := by
        rw [hWcard]
        have hsplit := Fin.sum_univ_succ ks
        omega
      have ih := card_colorings_mul_fact d (V := W) (fun i => ks i.succ) hWsum
      rw [hWcard] at ih
      suffices hbij :
          (C.filter (fun c => Finset.univ.filter (fun v => c v = 0) = S)).card =
          (Finset.univ.filter (fun c' : W → Fin d =>
            ∀ i : Fin d, (Finset.univ.filter (fun w => c' w = i)).card = ks i.succ)).card by
        rw [hbij]; exact ih
      refine Finset.card_bij
        (fun c hc => fun w : W =>
          (c w.1).pred (by
            intro h0
            have hmem : w.1 ∈ Finset.univ.filter (fun v => c v = 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            rw [(Finset.mem_filter.mp hc).2] at hmem
            exact w.2 hmem)) ?_ ?_ ?_
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcC, hcS⟩
        have hc_sizes := (Finset.mem_filter.mp hcC).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        rw [← hc_sizes i.succ]
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hne : c w.1 ≠ 0 := by
            intro h0
            have hmem : w.1 ∈ Finset.univ.filter (fun v => c v = 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            rw [hcS] at hmem; exact w.2 hmem
          have := congrArg Fin.succ hw
          rwa [Fin.succ_pred] at this
        · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hvS : v ∉ S := by
            rw [← hcS]; simp [hv]
          exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hv]⟩, rfl⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        have hS1 := (Finset.mem_filter.mp hc₁).2
        have hS2 := (Finset.mem_filter.mp hc₂).2
        ext v
        by_cases hv : v ∈ S
        · have h1 : c₁ v = 0 := by
            have : v ∈ Finset.univ.filter (fun x => c₁ x = 0) := by rwa [hS1]
            exact (Finset.mem_filter.mp this).2
          have h2 : c₂ v = 0 := by
            have : v ∈ Finset.univ.filter (fun x => c₂ x = 0) := by rwa [hS2]
            exact (Finset.mem_filter.mp this).2
          rw [h1, h2]
        · have h1 : c₁ v ≠ 0 := by
            intro h0; have : v ∈ S := by rw [← hS1]; simp [h0]
            exact hv this
          have h2 : c₂ v ≠ 0 := by
            intro h0; have : v ∈ S := by rw [← hS2]; simp [h0]
            exact hv this
          have hp := congr_fun heq ⟨v, hv⟩
          have hs := congrArg Fin.succ hp
          simp only [Fin.succ_pred] at hs
          exact congrArg Fin.val hs
      · intro c' hc'
        have hc'_sizes := (Finset.mem_filter.mp hc').2
        let c : V → Fin (d + 1) := fun v => if hv : v ∈ S then 0 else (c' ⟨v, hv⟩).succ
        have hcS : Finset.univ.filter (fun v => c v = 0) = S := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
          split_ifs with hv
          · simp [hv]
          · simp [hv]
        refine ⟨c, ?_, ?_⟩
        · simp only [Finset.mem_filter, C, Finset.mem_univ, true_and]
          refine ⟨fun i => ?_, hcS⟩
          refine Fin.cases ?_ ?_ i
          · rw [hcS, hScard]
          · intro j
            rw [← hc'_sizes j]
            refine Finset.card_bij (fun v hv => ⟨v, by
                have := (Finset.mem_filter.mp hv).2
                intro hvS; simp [c, hvS] at this; exact Fin.succ_ne_zero j this.symm⟩) ?_ ?_ ?_
            · intro v hv
              have hv' := (Finset.mem_filter.mp hv).2
              have hvS : v ∉ S := fun h => by simp [c, h] at hv'; exact Fin.succ_ne_zero j hv'.symm
              simp only [c, dite_eq_right_iff] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_injective _ (by
                have h2 : c v = (c' ⟨v, hvS⟩).succ := by simp [c, hvS]
                exact h2.symm.trans (Finset.mem_filter.mp hv).2)⟩
            · intro v₁ _ v₂ _ heq; exact congrArg Subtype.val heq
            · intro w hw
              have hw' := (Finset.mem_filter.mp hw).2
              exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c, w.2, hw']⟩, rfl⟩
        · ext w; simp [c, w.2]
    have hpart : C.card = ∑ S ∈ P, (C.filter (fun c => Finset.univ.filter (fun v => c v = 0) = S)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext c; simp only [Finset.mem_biUnion, Finset.mem_filter, P, Finset.mem_powersetCard]
        constructor
        · intro hc
          exact ⟨Finset.univ.filter (fun v => c v = 0), ⟨Finset.subset_univ _, (Finset.mem_filter.mp hc).2 0⟩, hc, rfl⟩
        · rintro ⟨_, _, hc, _⟩; exact hc
      · intro S₁ _ S₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro c hc1 hc2
        exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
    rw [hpart, Fin.prod_univ_succ, ← mul_assoc, mul_comm _ (ks 0).factorial, mul_assoc,
      Finset.sum_mul, Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul, ← mul_assoc]
    have hch := Nat.choose_mul_factorial_mul_factorial hks0_le
    linarith [show (Fintype.card V).choose (ks 0) * (ks 0).factorial * (Fintype.card V - ks 0).factorial =
      (Fintype.card V).factorial from by
        have := Nat.choose_mul_factorial_mul_factorial hks0_le; linarith]

private lemma forest_iterate_fix {V : Type*} {f : V → V} {v : V} (hv : f v = v) :
    ∀ t : ℕ, (f^[t]) v = v
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply, hv, forest_iterate_fix hv t]

private lemma forest_iterate_mem_of_le {V : Type*} [Fintype V] {R : Finset V} {f : V → V}
    (hfix : ∀ u ∈ R, f u = u) {v : V} {t₁ t₂ : ℕ} (ht : (f^[t₁]) v ∈ R) (hle : t₁ ≤ t₂) :
    (f^[t₂]) v = (f^[t₁]) v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply, forest_iterate_fix (hfix _ ht) d]

/-- Root-children decomposition for 1-rooted in-forests on `Fin k` (`k ≥ 1`). -/
private lemma treeCount_recursion {k : ℕ} (hk : 1 ≤ k) (o : Option ℕ) :
    (treeCount k (optSucc o) : ℝ) / ((k - 1).factorial : ℝ) =
      ∑ d ∈ Finset.range k,
        (1 / (d.factorial : ℝ)) *
          ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (k - 1))).filter
              (fun ks => ∑ i : Fin d, ks i = k - 1),
            ∏ i : Fin d, ((treeCount (ks i) o : ℝ) / ((ks i - 1).factorial : ℝ)) := by
  classical
  let r0 : Fin k := ⟨0, by omega⟩
  have hR1 : canonR 1 k = {r0} := by
    ext v; simp only [canonR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, r0]; omega
  let Good : Finset (Fin k → Fin k) :=
    Finset.univ.filter (fun f => isRootedInForest {r0} f ∧ forestHasHeightLeOpt {r0} f (optSucc o))
  have hGood_card : Good.card = treeCount k (optSucc o) := by
    unfold treeCount; rw [hR1]
  let V' := {v : Fin k // v ≠ r0}
  have hV'_card : Fintype.card V' = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let childrenOf (f : Fin k → Fin k) : Finset V' :=
    Finset.univ.filter (fun v : V' => f v.1 = r0)
  have hpart_d : Good.card = ∑ d ∈ Finset.range k, (Good.filter (fun f => (childrenOf f).card = d)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hf
        refine ⟨(childrenOf f).card, ?_, hf, rfl⟩
        have hle : (childrenOf f).card ≤ Fintype.card V' := Finset.card_le_univ _
        omega
      · rintro ⟨_, _, hf, _⟩; exact hf
    · intro d₁ _ d₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f hf1 hf2
      exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
  -- For each `d < k`, prove the exact identity after multiplying by `d! * (k - 1)!`.
  have hd_eq : ∀ d ∈ Finset.range k,
      ((Good.filter (fun f => (childrenOf f).card = d)).card : ℝ) / ((k - 1).factorial : ℝ) =
        (1 / (d.factorial : ℝ)) *
          ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (k - 1))).filter
              (fun ks => ∑ i : Fin d, ks i = k - 1),
            ∏ i : Fin d, ((treeCount (ks i) o : ℝ) / ((ks i - 1).factorial : ℝ)) := by
    intro d hd
    let Gd := Good.filter (fun f => (childrenOf f).card = d)
    let KS := (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (k - 1))).filter
      (fun ks => ∑ i : Fin d, ks i = k - 1)
    -- Count pairs `(f, σ)` where `f ∈ Gd` and `σ : Fin d → V'` is an injection onto `childrenOf f`.
    let OrderedGd : Finset ((Fin k → Fin k) × (Fin d → V')) :=
      (Gd ×ˢ Finset.univ).filter (fun p =>
        Function.Injective p.2 ∧ Finset.univ.image p.2 = childrenOf p.1)
    have hOrd_lhs : OrderedGd.card = d.factorial * Gd.card := by
      have hfib : ∀ f ∈ Gd,
          (OrderedGd.filter (fun p => p.1 = f)).card = d.factorial := by
        intro f hf
        have hcf : (childrenOf f).card = d := (Finset.mem_filter.mp hf).2
        have heq : (OrderedGd.filter (fun p => p.1 = f)).card =
            Fintype.card (Fin d ≃ {v : V' // v ∈ childrenOf f}) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun p hp =>
              Equiv.ofBijective
                (fun i => ⟨p.2 i, by
                  have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
                  rw [← (Finset.mem_filter.mp hp).2, ← hmem]
                  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
                ⟨fun i j hij => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
                    (congrArg Subtype.val hij),
                  fun y => by
                    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
                    have hy : y.1 ∈ Finset.univ.image p.2 := by
                      rw [hmem, (Finset.mem_filter.mp hp).2]; exact y.2
                    rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
                    exact ⟨i, Subtype.ext hi⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ heq => by
              have h1 := (Finset.mem_filter.mp hp₁).2
              have h2 := (Finset.mem_filter.mp hp₂).2
              refine Prod.ext (h1.trans h2.symm) ?_
              funext i
              exact Subtype.ext (congrArg (fun x => x.1.1) (Equiv.ext_iff.mp heq i)))
            (fun e _ => by
              refine ⟨(f, fun i => (e i).1), ?_, ?_⟩
              · simp only [Finset.mem_filter, OrderedGd, Finset.mem_product, Finset.mem_univ,
                  and_true, hf, true_and]
                refine ⟨fun i j hij => e.injective (Subtype.ext hij), ?_⟩
                ext v
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨i, rfl⟩; exact (e i).2
                · intro hv; exact ⟨e.symm ⟨v, hv⟩, by simp⟩
              · ext i; rfl)
        rw [heq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hcf])), Fintype.card_fin]
      have hsum : OrderedGd.card = ∑ f ∈ Gd, (OrderedGd.filter (fun p => p.1 = f)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hp
            exact ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, hp, rfl⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro f₁ _ f₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    -- Handle `d = 0` separately (`childrenOf f = ∅` iff `k = 1`).
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · by_cases hk1 : k = 1
      · subst hk1
        have hGd1 : Gd.card = 1 := by
          have heq : Gd = {id} := by
            ext f
            simp only [Gd, Good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨⟨hfix, _⟩, _⟩, _⟩
              funext v; have hv : v = r0 := Subsingleton.elim v r0
              rw [hv]; exact hfix r0 (Finset.mem_singleton_self r0)
            · rintro rfl
              refine ⟨⟨⟨fun _ _ => rfl, fun v => ⟨0, by simp [Subsingleton.elim v r0]⟩⟩, ?_⟩, ?_⟩
              · cases o with
                | none => trivial
                | some h => intro v; exact Finset.mem_singleton.mpr (Subsingleton.elim _ r0)
              · rw [Finset.card_eq_zero]; ext v; exact (v.2 (Subsingleton.elim v.1 r0)).elim
          rw [heq, Finset.card_singleton]
        have hKS1 : KS = {Fin.elim0} := by
          ext ks; simp only [KS, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
          constructor
          · intro _; funext i; exact Fin.elim0 i
          · rintro rfl; exact ⟨fun i => Fin.elim0 i, by simp⟩
        rw [hGd1]
        have hsum1 : ∑ ks ∈ KS, ∏ i : Fin 0, ((treeCount (ks i) o : ℝ) / ((ks i - 1).factorial : ℝ)) = 1 := by
          rw [hKS1]; simp
        simpa [hsum1]
      · have hk2 : 2 ≤ k := by omega
        have hGd0 : Gd.card = 0 := by
          rw [Finset.card_eq_zero]; ext f
          simp only [Gd, Good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨⟨hf, _⟩, hch0⟩
          have hv : (⟨1, by omega⟩ : Fin k) ≠ r0 := by intro h; simp [r0, Fin.ext_iff] at h
          set t := Nat.find (hf.2 ⟨1, by omega⟩) with ht_def
          have ht_pos : 1 ≤ t := by
            by_contra h0; push Not at h0
            have ht0 : t = 0 := by omega
            have hspec : (f^[t]) ⟨1, by omega⟩ ∈ ({r0} : Finset (Fin k)) := Nat.find_spec (hf.2 ⟨1, by omega⟩)
            rw [ht0] at hspec; simp at hspec; exact hv hspec
          have hc_ne : (f^[t - 1]) ⟨1, by omega⟩ ≠ r0 := by
            have hnot := Nat.find_min (hf.2 ⟨1, by omega⟩) (by omega : t - 1 < t)
            simpa using hnot
          have hc_mem : (⟨(f^[t - 1]) ⟨1, by omega⟩, hc_ne⟩ : V') ∈ childrenOf f := by
            simp only [childrenOf, Finset.mem_filter, Finset.mem_univ, true_and]
            have hspec : (f^[t]) ⟨1, by omega⟩ ∈ ({r0} : Finset (Fin k)) := Nat.find_spec (hf.2 ⟨1, by omega⟩)
            have hstep : f ((f^[t - 1]) ⟨1, by omega⟩) = (f^[t]) ⟨1, by omega⟩ := by
              conv_rhs => rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply']
            rw [hstep]; exact Finset.mem_singleton.mp hspec
          have : 0 < (childrenOf f).card := Finset.card_pos.mpr ⟨_, hc_mem⟩
          omega
        have hKS0 : KS = ∅ := by
          ext ks; simp only [KS, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨_, hsum⟩; rw [Fin.sum_univ_zero] at hsum; omega
        have hsum0 : ∑ ks ∈ KS, ∏ i : Fin 0, ((treeCount (ks i) o : ℝ) / ((ks i - 1).factorial : ℝ)) = 0 := by
          rw [hKS0]; simp
        rw [hGd0]
        simp only [Nat.cast_zero, zero_div]
        have hKS_eq : (∑ ks ∈ (Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 (k - 1))).filter
            (fun ks => ∑ i : Fin 0, ks i = k - 1),
            ∏ i : Fin 0, ((treeCount (ks i) o : ℝ) / ((ks i - 1).factorial : ℝ))) = 0 := hsum0
        rw [hKS_eq, mul_zero]
    -- Now `d ≥ 1`: decompose `OrderedGd` by the induced coloring `col : V' → Fin d` and roots `σ : Fin d → V'`.
    let colOf (p : (Fin k → Fin k) × (Fin d → V')) : V' → Fin d := fun v =>
      if h : p ∈ OrderedGd then
        let hf : isRootedInForest {r0} p.1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1).1).2.1
        let t := Nat.find (hf.2 v.1)
        let c_val := (p.1^[t - 1]) v.1
        have ht_pos : 1 ≤ t := by
          by_contra h0; push Not at h0
          have ht0 : t = 0 := by omega
          have hmem : (p.1^[t]) v.1 ∈ ({r0} : Finset (Fin k)) := Nat.find_spec (hf.2 v.1)
          rw [ht0] at hmem; simp at hmem; exact v.2 hmem
        have hc_ne : c_val ≠ r0 := by
          have hnot := Nat.find_min (hf.2 v.1) (by omega : t - 1 < t)
          simpa [c_val] using hnot
        have hc_child : (⟨c_val, hc_ne⟩ : V') ∈ childrenOf p.1 := by
          simp only [childrenOf, Finset.mem_filter, Finset.mem_univ, true_and, c_val]
          have hspec : (p.1^[t]) v.1 ∈ ({r0} : Finset (Fin k)) := Nat.find_spec (hf.2 v.1)
          have hstep : p.1 ((p.1^[t - 1]) v.1) = (p.1^[t]) v.1 := by
            conv_rhs => rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply']
          rw [hstep]; exact Finset.mem_singleton.mp hspec
        have himg : (⟨c_val, hc_ne⟩ : V') ∈ Finset.univ.image p.2 := by
          rw [(Finset.mem_filter.mp h).2.2]; exact hc_child
        Classical.choose (Finset.mem_image.mp himg)
      else ⟨0, hd0⟩
    have hcolOf_spec : ∀ p (hp : p ∈ OrderedGd) (hf : isRootedInForest {r0} p.1) (v : V'),
        (p.2 (colOf p v)).1 = (p.1^[Nat.find (hf.2 v.1) - 1]) v.1 := by
      intro p hp hf v
      simp only [colOf, dif_pos hp]
      have ht_pos : 1 ≤ Nat.find (hf.2 v.1) := by
        by_contra h0; push Not at h0
        have ht0 : Nat.find (hf.2 v.1) = 0 := by omega
        have hmem := Nat.find_spec (hf.2 v.1)
        rw [ht0] at hmem; simp at hmem; exact v.2 hmem
      have hc_ne : (p.1^[Nat.find (hf.2 v.1) - 1]) v.1 ≠ r0 := by
        have hnot := Nat.find_min (hf.2 v.1) (by omega : Nat.find (hf.2 v.1) - 1 < Nat.find (hf.2 v.1))
        simpa using hnot
      have hc_child : (⟨(p.1^[Nat.find (hf.2 v.1) - 1]) v.1, hc_ne⟩ : V') ∈ childrenOf p.1 := by
        simp only [childrenOf, Finset.mem_filter, Finset.mem_univ, true_and]
        have hspec := Nat.find_spec (hf.2 v.1)
        have hstep : p.1 ((p.1^[Nat.find (hf.2 v.1) - 1]) v.1) = (p.1^[Nat.find (hf.2 v.1)]) v.1 := by
          conv_rhs => rw [show Nat.find (hf.2 v.1) = (Nat.find (hf.2 v.1) - 1) + 1 by omega, Function.iterate_succ_apply']
        rw [hstep]; exact Finset.mem_singleton.mp hspec
      have himg : (⟨(p.1^[Nat.find (hf.2 v.1) - 1]) v.1, hc_ne⟩ : V') ∈ Finset.univ.image p.2 := by
        rw [(Finset.mem_filter.mp hp).2.2]; exact hc_child
      exact congrArg Subtype.val (Classical.choose_spec (Finset.mem_image.mp himg)).2
    have hcolOf_child : ∀ p (hp : p ∈ OrderedGd) (i : Fin d), colOf p (p.2 i) = i := by
      intro p hp i
      have hp_inj := (Finset.mem_filter.mp hp).2.1
      have hp_img := (Finset.mem_filter.mp hp).2.2
      have hmem_ch : p.2 i ∈ childrenOf p.1 := by
        rw [← hp_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hf_pi : p.1 (p.2 i).1 = r0 := (Finset.mem_filter.mp hmem_ch).2
      have hf : isRootedInForest {r0} p.1 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1).2.1
      have hspec := hcolOf_spec p hp hf (p.2 i)
      have ht1 : Nat.find (hf.2 (p.2 i).1) = 1 := by
        have hle : Nat.find (hf.2 (p.2 i).1) ≤ 1 := Nat.find_min' (hf.2 (p.2 i).1) (by simpa using hf_pi)
        have hge : 1 ≤ Nat.find (hf.2 (p.2 i).1) := by
          by_contra h0; push Not at h0
          have ht0 : Nat.find (hf.2 (p.2 i).1) = 0 := by omega
          have h0' := Nat.find_spec (hf.2 (p.2 i).1)
          rw [ht0] at h0'; simp at h0'; exact (p.2 i).2 h0'
        omega
      rw [ht1] at hspec
      simp only [Nat.sub_self, Function.iterate_zero, id_eq] at hspec
      exact hp_inj (Subtype.ext hspec)
    -- Fiber count for a fixed coloring `col : V' → Fin d` with positive fiber sizes `ks i ≥ 1`.
    have hfib_col : ∀ (ks : Fin d → ℕ) (hks : ks ∈ KS) (col : V' → Fin d)
        (hcol : ∀ i : Fin d, (Finset.univ.filter (fun v : V' => col v = i)).card = ks i),
        (OrderedGd.filter (fun p => colOf p = col)).card =
          ∏ i : Fin d, (ks i * treeCount (ks i) o) := by
      intro ks hks col hcol
      let S (i : Fin d) : Finset V' := Finset.univ.filter (fun v : V' => col v = i)
      let SubTree (i : Fin d) :=
        Finset.univ.filter (fun q : {v : V' // v ∈ S i} × ({v : V' // v ∈ S i} → {v : V' // v ∈ S i}) =>
          isRootedInForest {q.1} q.2 ∧ forestHasHeightLeOpt {q.1} q.2 o)
      have hSubTree_card : ∀ i : Fin d, (SubTree i).card = ks i * treeCount (ks i) o := by
        intro i
        have hpart : (SubTree i).card =
            ∑ c : {v : V' // v ∈ S i}, ((SubTree i).filter (fun q => q.1 = c)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext q; simp
          · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro q h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hfib_c : ∀ c : {v : V' // v ∈ S i},
            ((SubTree i).filter (fun q => q.1 = c)).card = treeCount (ks i) o := by
          intro c
          have hcard_Si : Fintype.card {v : V' // v ∈ S i} = ks i := by
            rw [Fintype.card_coe]; exact hcol i
          have hbij : ((SubTree i).filter (fun q => q.1 = c)).card =
              (Finset.univ.filter (fun g : {v : V' // v ∈ S i} → {v : V' // v ∈ S i} =>
                isRootedInForest {c} g ∧ forestHasHeightLeOpt {c} g o)).card := by
            refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
            · intro q hq
              rcases Finset.mem_filter.mp hq with ⟨hqS, hqc⟩
              have hqP := (Finset.mem_filter.mp hqS).2
              rw [hqc] at hqP
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqP⟩
            · intro q₁ hq₁ q₂ hq₂ heq
              exact Prod.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) heq
            · intro g hg
              exact ⟨(c, g), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hg).2⟩, rfl⟩, rfl⟩
          rw [hbij]
          convert card_rootedInForest_single_eq_treeCount c (ks i) hcard_Si o
        rw [hpart, Finset.sum_congr rfl (fun c _ => hfib_c c), Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, hcol i, smul_eq_mul]
      rw [← Finset.prod_congr rfl (fun i _ => hSubTree_card i), ← Fintype.card_piFinset]
      -- Bijection between `OrderedGd.filter (colOf · = col)` and `Fintype.piFinset SubTree`
      refine Finset.card_bij
        (fun p hp => fun i : Fin d =>
          let hpO := (Finset.mem_filter.mp hp).1
          let hpC := (Finset.mem_filter.mp hp).2
          let ci : {v : V' // v ∈ S i} := ⟨p.2 i, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hpC]
            exact hcolOf_child p hpO i⟩
          let gi : {v : V' // v ∈ S i} → {v : V' // v ∈ S i} := fun v =>
            if hv : v = ci then ci
            else ⟨⟨p.1 v.1.1, by
              intro h0
              have hch : v.1 ∈ childrenOf p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
              rw [← (Finset.mem_filter.mp hpO).2.2] at hch
              rcases Finset.mem_image.mp hch with ⟨j, _, hj⟩
              have hcol_v : col v.1 = i := (Finset.mem_filter.mp v.2).2
              have hcol_j : col v.1 = j := by rw [← hpC, ← hj]; exact hcolOf_child p hpO j
              have hij : j = i := hcol_j.symm.trans hcol_v
              exact hv (Subtype.ext (by rw [← hj, hij]))⟩, by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hpC]
                have hf : isRootedInForest {r0} p.1 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpO).1).1).1).2.1
                have hv_ne_r0 : p.1 v.1.1 ≠ r0 := by
                  intro h0
                  have hch : v.1 ∈ childrenOf p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
                  rw [← (Finset.mem_filter.mp hpO).2.2] at hch
                  rcases Finset.mem_image.mp hch with ⟨j, _, hj⟩
                  have hcol_v : col v.1 = i := (Finset.mem_filter.mp v.2).2
                  have hcol_j : col v.1 = j := by rw [← hpC, ← hj]; exact hcolOf_child p hpO j
                  exact hv (Subtype.ext (by rw [← hj, hcol_j.symm.trans hcol_v]))
                have hspec1 := hcolOf_spec p hpO hf ⟨p.1 v.1.1, hv_ne_r0⟩
                have hspec2 := hcolOf_spec p hpO hf v.1
                have ht_eq : Nat.find (hf.2 v.1.1) = Nat.find (hf.2 (p.1 v.1.1)) + 1 := by
                  set t1 := Nat.find (hf.2 v.1.1)
                  set t2 := Nat.find (hf.2 (p.1 v.1.1))
                  have ht1_ge2 : 2 ≤ t1 := by
                    by_contra hlt; push Not at hlt
                    have hspec : (p.1^[t1]) v.1.1 ∈ ({r0} : Finset (Fin k)) := Nat.find_spec (hf.2 v.1.1)
                    rcases (by omega : t1 = 0 ∨ t1 = 1) with h0 | h1
                    · rw [h0] at hspec; simp at hspec; exact v.1.2 hspec
                    · rw [h1] at hspec; simp at hspec; exact hv_ne_r0 hspec
                  have hle1 : t2 ≤ t1 - 1 := Nat.find_min' (hf.2 (p.1 v.1.1)) (by
                    have h1 : (p.1^[t1 - 1]) (p.1 v.1.1) = (p.1^[t1]) v.1.1 := by
                      conv_rhs => rw [show t1 = (t1 - 1) + 1 by omega, Function.iterate_succ_apply]
                    rw [h1]; exact Nat.find_spec (hf.2 v.1.1))
                  have hle2 : t1 ≤ t2 + 1 := Nat.find_min' (hf.2 v.1.1) (by
                    rw [Function.iterate_succ_apply]; exact Nat.find_spec (hf.2 (p.1 v.1.1)))
                  omega
                have hval : (p.2 (colOf p ⟨p.1 v.1.1, hv_ne_r0⟩)).1 = (p.2 (colOf p v.1)).1 := by
                  rw [hspec1, hspec2, ht_eq, Nat.add_sub_cancel]
                  have ht2_pos : 1 ≤ Nat.find (hf.2 (p.1 v.1.1)) := by
                    by_contra h0; push Not at h0
                    have h0' : Nat.find (hf.2 (p.1 v.1.1)) = 0 := by omega
                    have hs := Nat.find_spec (hf.2 (p.1 v.1.1))
                    rw [h0'] at hs; simp at hs; exact hv_ne_r0 hs
                  conv_rhs => rw [show Nat.find (hf.2 (p.1 v.1.1)) = (Nat.find (hf.2 (p.1 v.1.1)) - 1) + 1 by omega,
                    Function.iterate_succ_apply]
                have hcol_eq : colOf p ⟨p.1 v.1.1, hv_ne_r0⟩ = colOf p v.1 :=
                  (Finset.mem_filter.mp hpO).2.1 (Subtype.ext hval)
                rw [hcol_eq, hpC]; exact (Finset.mem_filter.mp v.2).2⟩
          (ci, gi)) ?_ ?_ ?_
      · intro p hp
        rw [Fintype.mem_piFinset]
        intro i
        simp only [SubTree, Finset.mem_filter, Finset.mem_univ, true_and]
        have hpO := (Finset.mem_filter.mp hp).1
        have hpC := (Finset.mem_filter.mp hp).2
        have hf_all := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpO).1).1).1).2
        rcases hf_all with ⟨hf, hht⟩
        set ci : {v : V' // v ∈ S i} := ⟨p.2 i, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hpC]
          exact hcolOf_child p hpO i⟩
        -- Helper: iterating `gi` tracks `p.1` until hitting `ci`.
        let gi : {v : V' // v ∈ S i} → {v : V' // v ∈ S i} := fun v =>
          if hv : v = ci then ci
          else ⟨⟨p.1 v.1.1, by
            intro h0
            have hch : v.1 ∈ childrenOf p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            rw [← (Finset.mem_filter.mp hpO).2.2] at hch
            rcases Finset.mem_image.mp hch with ⟨j, _, hj⟩
            have hcol_v : col v.1 = i := (Finset.mem_filter.mp v.2).2
            have hcol_j : col v.1 = j := by rw [← hpC, ← hj]; exact hcolOf_child p hpO j
            exact hv (Subtype.ext (by rw [← hj, hcol_j.symm.trans hcol_v]))⟩, by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hpC]
              have hv_ne_r0 : p.1 v.1.1 ≠ r0 := by
                intro h0
                have hch : v.1 ∈ childrenOf p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
                rw [← (Finset.mem_filter.mp hpO).2.2] at hch
                rcases Finset.mem_image.mp hch with ⟨j, _, hj⟩
                have hcol_v : col v.1 = i := (Finset.mem_filter.mp v.2).2
                have hcol_j : col v.1 = j := by rw [← hpC, ← hj]; exact hcolOf_child p hpO j
                exact hv (Subtype.ext (by rw [← hj, hcol_j.symm.trans hcol_v]))
              have hspec1 := hcolOf_spec p hpO hf ⟨p.1 v.1.1, hv_ne_r0⟩
              have hspec2 := hcolOf_spec p hpO hf v.1
              have ht_eq : Nat.find (hf.2 v.1.1) = Nat.find (hf.2 (p.1 v.1.1)) + 1 := by
                set t1 := Nat.find (hf.2 v.1.1)
                set t2 := Nat.find (hf.2 (p.1 v.1.1))
                have ht1_ge2 : 2 ≤ t1 := by
                  by_contra hlt; push Not at hlt
                  have hspec : (p.1^[t1]) v.1.1 ∈ ({r0} : Finset (Fin k)) := Nat.find_spec (hf.2 v.1.1)
                  rcases (by omega : t1 = 0 ∨ t1 = 1) with h0 | h1
                  · rw [h0] at hspec; simp at hspec; exact v.1.2 hspec
                  · rw [h1] at hspec; simp at hspec; exact hv_ne_r0 hspec
                have hle1 : t2 ≤ t1 - 1 := Nat.find_min' (hf.2 (p.1 v.1.1)) (by
                  have h1 : (p.1^[t1 - 1]) (p.1 v.1.1) = (p.1^[t1]) v.1.1 := by
                    conv_rhs => rw [show t1 = (t1 - 1) + 1 by omega, Function.iterate_succ_apply]
                  rw [h1]; exact Nat.find_spec (hf.2 v.1.1))
                have hle2 : t1 ≤ t2 + 1 := Nat.find_min' (hf.2 v.1.1) (by
                  rw [Function.iterate_succ_apply]; exact Nat.find_spec (hf.2 (p.1 v.1.1)))
                omega
              have hval : (p.2 (colOf p ⟨p.1 v.1.1, hv_ne_r0⟩)).1 = (p.2 (colOf p v.1)).1 := by
                rw [hspec1, hspec2, ht_eq, Nat.add_sub_cancel]
                have ht2_pos : 1 ≤ Nat.find (hf.2 (p.1 v.1.1)) := by
                  by_contra h0; push Not at h0
                  have h0' : Nat.find (hf.2 (p.1 v.1.1)) = 0 := by omega
                  have hs := Nat.find_spec (hf.2 (p.1 v.1.1))
                  rw [h0'] at hs; simp at hs; exact hv_ne_r0 hs
                conv_rhs => rw [show Nat.find (hf.2 (p.1 v.1.1)) = (Nat.find (hf.2 (p.1 v.1.1)) - 1) + 1 by omega,
                  Function.iterate_succ_apply]
              have hcol_eq : colOf p ⟨p.1 v.1.1, hv_ne_r0⟩ = colOf p v.1 :=
                (Finset.mem_filter.mp hpO).2.1 (Subtype.ext hval)
              rw [hcol_eq, hpC]; exact (Finset.mem_filter.mp v.2).2⟩
        have hgi_iter : ∀ (t : ℕ) (v : {v : V' // v ∈ S i}),
            t < Nat.find (hf.2 v.1.1) → ((gi^[t]) v).1.1 = (p.1^[t]) v.1.1 := by
          intro t
          induction t with
          | zero => intro v _; rfl
          | succ t ih =>
            intro v hlt
            have hne : v ≠ ci := by
              intro heq
              have hmem_ch : p.2 i ∈ childrenOf p.1 := by
                rw [← (Finset.mem_filter.mp hpO).2.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              have hf_v : p.1 v.1.1 = r0 := by rw [heq]; exact (Finset.mem_filter.mp hmem_ch).2
              have : Nat.find (hf.2 v.1.1) ≤ 1 := Nat.find_min' (hf.2 v.1.1) (by simpa using hf_v)
              omega
            have hstep : (gi v).1.1 = p.1 v.1.1 := by simp [gi, hne]
            have hlt' : t < Nat.find (hf.2 (gi v).1.1) := by
              rw [hstep]
              by_contra hle; push Not at hle
              have hle2 : Nat.find (hf.2 v.1.1) ≤ Nat.find (hf.2 (p.1 v.1.1)) + 1 :=
                Nat.find_min' (hf.2 v.1.1) (by rw [Function.iterate_succ_apply]; exact Nat.find_spec (hf.2 (p.1 v.1.1)))
              omega
            rw [Function.iterate_succ_apply, ih (gi v) hlt', hstep, ← Function.iterate_succ_apply]
        have hgi_hit : ∀ v : {v : V' // v ∈ S i},
            (gi^[Nat.find (hf.2 v.1.1) - 1]) v = ci := by
          intro v
          have ht_pos : 1 ≤ Nat.find (hf.2 v.1.1) := by
            by_contra h0; push Not at h0
            have ht0 : Nat.find (hf.2 v.1.1) = 0 := by omega
            have hspec := Nat.find_spec (hf.2 v.1.1)
            rw [ht0] at hspec; simp at hspec; exact v.1.2 hspec
          have h1 := hgi_iter (Nat.find (hf.2 v.1.1) - 1) v (by omega)
          have h2 := hcolOf_spec p hpO hf v.1
          have hcol_v : colOf p v.1 = i := by rw [hpC]; exact (Finset.mem_filter.mp v.2).2
          rw [hcol_v] at h2
          exact Subtype.ext (Subtype.ext (h1.trans h2.symm))
        refine ⟨⟨fun v hv => by rw [Finset.mem_singleton.mp hv]; simp [gi],
            fun v => ⟨Nat.find (hf.2 v.1.1) - 1, Finset.mem_singleton.mpr (hgi_hit v)⟩⟩, ?_⟩
        cases o with
        | none => trivial
        | some h =>
          intro v
          have hv_ht : (p.1^[h + 1]) v.1.1 ∈ ({r0} : Finset (Fin k)) := hht v.1.1
          have hle : Nat.find (hf.2 v.1.1) ≤ h + 1 := Nat.find_min' (hf.2 v.1.1) hv_ht
          have hsub : Nat.find (hf.2 v.1.1) - 1 ≤ h := by omega
          have heq := forest_iterate_mem_of_le (R := {ci})
            (fun u hu => by rw [Finset.mem_singleton.mp hu]; simp [gi])
            (Finset.mem_singleton.mpr (hgi_hit v)) hsub
          rw [heq, hgi_hit v]; exact Finset.mem_singleton_self ci
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp₁O := (Finset.mem_filter.mp hp₁).1
        have hp₂O := (Finset.mem_filter.mp hp₂).1
        have hp₁C := (Finset.mem_filter.mp hp₁).2
        have hp₂C := (Finset.mem_filter.mp hp₂).2
        have hσ : p₁.2 = p₂.2 := by
          funext i
          have hi := congrArg Prod.fst (congr_fun heq i)
          dsimp only at hi
          exact congrArg (fun x : {v : V' // v ∈ S i} => x.1) hi
        refine Prod.ext ?_ hσ
        funext v
        by_cases hv : v = r0
        · rw [hv]
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁O).1).1).1).2.1.1 r0 (Finset.mem_singleton_self r0)
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂O).1).1).1).2.1.1 r0 (Finset.mem_singleton_self r0)
          exact h1.trans h2.symm
        · let v' : V' := ⟨v, hv⟩
          let i := col v'
          have hvS : v' ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          by_cases hch : v' = p₁.2 i
          · have h1 : p₁.1 v = r0 := by
              have : v' ∈ childrenOf p₁.1 := by
                rw [hch, ← (Finset.mem_filter.mp hp₁O).2.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              exact (Finset.mem_filter.mp this).2
            have h2 : p₂.1 v = r0 := by
              have : v' ∈ childrenOf p₂.1 := by
                rw [hch, hσ, ← (Finset.mem_filter.mp hp₂O).2.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              exact (Finset.mem_filter.mp this).2
            exact h1.trans h2.symm
          · have hch2 : v' ≠ p₂.2 i := by rwa [← hσ]
            have hi := congr_fun (congrArg Prod.snd (congr_fun heq i)) ⟨v', hvS⟩
            have h1 : (⟨v', hvS⟩ : {x : V' // x ∈ S i}) ≠ ⟨p₁.2 i, by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hp₁C]
                exact hcolOf_child p₁ hp₁O i⟩ := fun h => hch (congrArg Subtype.val h)
            have h2 : (⟨v', hvS⟩ : {x : V' // x ∈ S i}) ≠ ⟨p₂.2 i, by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hp₂C]
                exact hcolOf_child p₂ hp₂O i⟩ := fun h => hch2 (congrArg Subtype.val h)
            dsimp only at hi
            rw [dif_neg h1, dif_neg h2] at hi
            exact congrArg (fun x : {y : V' // y ∈ S i} => x.1.1) hi
      · intro Q hQ
        rw [Fintype.mem_piFinset] at hQ
        let σ : Fin d → V' := fun i => (Q i).1.1
        let f : Fin k → Fin k := fun v =>
          if hv : v = r0 then r0
          else
            let v' : V' := ⟨v, hv⟩
            let i := col v'
            let hvS : v' ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            if v' = σ i then r0 else ((Q i).2 ⟨v', hvS⟩).1.1
        have hσ_col : ∀ i, col (σ i) = i := fun i => (Finset.mem_filter.mp (Q i).1.2).2
        have hσ_inj : Function.Injective σ := by
          intro i j hij; rw [← hσ_col i, hij, hσ_col j]
        have hf_ch : childrenOf f = Finset.univ.image σ := by
          ext v'
          simp only [childrenOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hfv
            simp only [f, dif_neg v'.2] at hfv
            split_ifs at hfv with hEq
            · exact ⟨col v', hEq.symm⟩
            · exact (((Q (col v')).2 ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1.2 hfv).elim
          · rintro ⟨i, rfl⟩
            simp [f, (σ i).2, hσ_col i]
        have hf_step_root : ∀ (i : Fin d) (v : {x : V' // x ∈ S i}),
            v = (Q i).1 → f v.1.1 = r0 := by
          intro i ⟨v, hv⟩ hv_root
          have hcol_v : col v = i := (Finset.mem_filter.mp hv).2
          subst hcol_v
          have hv_eq : v = σ (col v) := congrArg Subtype.val hv_root
          change f v.1 = r0
          dsimp only [f]
          rw [dif_neg v.2, if_pos hv_eq]
        have hf_step_ne : ∀ (i : Fin d) (v : {x : V' // x ∈ S i}),
            v ≠ (Q i).1 → f v.1.1 = ((Q i).2 v).1.1 := by
          intro i ⟨v, hv⟩ hne
          have hcol_v : col v = i := (Finset.mem_filter.mp hv).2
          subst hcol_v
          have hne' : v ≠ σ (col v) := fun h => hne (Subtype.ext h)
          change f v.1 = ((Q (col v)).2 ⟨v, hv⟩).1.1
          dsimp only [f]
          rw [dif_neg v.2, if_neg hne']
        have hf_iter_sub : ∀ (i : Fin d) (t : ℕ) (v : {x : V' // x ∈ S i}),
            (((Q i).2^[t]) v = (Q i).1 → (f^[t + 1]) v.1.1 = r0) ∧
            ((∀ s ≤ t, ((Q i).2^[s]) v ≠ (Q i).1) → (f^[t]) v.1.1 = (((Q i).2^[t]) v).1.1) := by
          intro i t
          induction t with
          | zero =>
            intro v
            refine ⟨fun h0 => ?_, fun _ => rfl⟩
            simp only [Function.iterate_zero, id_eq] at h0
            simpa using hf_step_root i v h0
          | succ t ih =>
            intro v
            constructor
            · intro hhit
              by_cases hv_root : v = (Q i).1
              · rw [Function.iterate_succ_apply, hf_step_root i v hv_root,
                  forest_iterate_fix (by simp [f])]
              · rw [Function.iterate_succ_apply, hf_step_ne i v hv_root]
                exact (ih ((Q i).2 v)).1 (by rwa [← Function.iterate_succ_apply])
            · intro hno
              have hv_root : v ≠ (Q i).1 := hno 0 (Nat.zero_le _)
              rw [Function.iterate_succ_apply, hf_step_ne i v hv_root, Function.iterate_succ_apply]
              exact (ih ((Q i).2 v)).2 (fun s hs => by
                rw [← Function.iterate_succ_apply]; exact hno (s + 1) (Nat.succ_le_succ hs))
        have hf_rf : isRootedInForest {r0} f := by
          refine ⟨fun u hu => by rw [Finset.mem_singleton.mp hu]; simp [f], fun v => ?_⟩
          by_cases hv : v = r0
          · exact ⟨0, by simp [hv]⟩
          · let v' : V' := ⟨v, hv⟩
            let i := col v'
            have hvS : v' ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            obtain ⟨t, ht⟩ := (Finset.mem_filter.mp (hQ i)).2.1.2 ⟨v', hvS⟩
            exact ⟨t + 1, Finset.mem_singleton.mpr ((hf_iter_sub i t ⟨v', hvS⟩).1 (Finset.mem_singleton.mp ht))⟩
        have hf_ht : forestHasHeightLeOpt {r0} f (optSucc o) := by
          cases o with
          | none => trivial
          | some h =>
            intro v
            by_cases hv : v = r0
            · rw [hv, forest_iterate_fix (by simp [f])]; exact Finset.mem_singleton_self r0
            · let v' : V' := ⟨v, hv⟩
              let i := col v'
              have hvS : v' ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              have hht_i := (Finset.mem_filter.mp (hQ i)).2.2 ⟨v', hvS⟩
              exact Finset.mem_singleton.mpr ((hf_iter_sub i h ⟨v', hvS⟩).1 (Finset.mem_singleton.mp hht_i))
        have hf_good : (f, σ) ∈ OrderedGd := by
          simp only [OrderedGd, Gd, Good, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, and_true]
          exact ⟨⟨⟨hf_rf, hf_ht⟩, by rw [hf_ch, Finset.card_image_of_injective _ hσ_inj,
            Finset.card_univ, Fintype.card_fin]⟩, hσ_inj, hf_ch.symm⟩
        have hf_col : colOf (f, σ) = col := by
          funext v'
          let i := col v'
          have hvS : v' ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hspec := hcolOf_spec (f, σ) hf_good hf_rf v'
          have hQi := (Finset.mem_filter.mp (hQ i)).2.1
          set t0 := Nat.find (hQi.2 ⟨v', hvS⟩) with ht0_def
          have hhit_f : (f^[t0 + 1]) v'.1 = r0 :=
            (hf_iter_sub i t0 ⟨v', hvS⟩).1 (Finset.mem_singleton.mp (Nat.find_spec (hQi.2 ⟨v', hvS⟩)))
          have hno_before : ∀ s < t0, ((Q i).2^[s]) ⟨v', hvS⟩ ≠ (Q i).1 := fun s hs hEq =>
            Nat.find_min (hQi.2 ⟨v', hvS⟩) hs (Finset.mem_singleton.mpr hEq)
          have hf_at_t0 : (f^[t0]) v'.1 = (σ i).1 := by
            cases h_t0 : t0 with
            | zero =>
              have h0 : ((Q i).2^[0]) ⟨v', hvS⟩ = (Q i).1 :=
                Finset.mem_singleton.mp (by rw [← h_t0]; exact Nat.find_spec (hQi.2 ⟨v', hvS⟩))
              exact congrArg (fun x : {y : V' // y ∈ S i} => x.1.1) h0
            | succ t0' =>
              have hprev := (hf_iter_sub i t0' ⟨v', hvS⟩).2 (fun s hs => hno_before s (by omega))
              have hne_root : ((Q i).2^[t0']) ⟨v', hvS⟩ ≠ (Q i).1 := hno_before t0' (by omega)
              have hstep : f ((f^[t0']) v'.1) = (((Q i).2^[t0' + 1]) ⟨v', hvS⟩).1.1 := by
                rw [hprev, hf_step_ne i _ hne_root, Function.iterate_succ_apply']
              rw [Function.iterate_succ_apply', hstep]
              have hspec0 : ((Q i).2^[t0' + 1]) ⟨v', hvS⟩ = (Q i).1 :=
                Finset.mem_singleton.mp (by rw [← h_t0]; exact Nat.find_spec (hQi.2 ⟨v', hvS⟩))
              exact congrArg (fun x : {y : V' // y ∈ S i} => x.1.1) hspec0
          have ht_f_eq : Nat.find (hf_rf.2 v'.1) = t0 + 1 := by
            have hle : Nat.find (hf_rf.2 v'.1) ≤ t0 + 1 := Nat.find_min' (hf_rf.2 v'.1) (Finset.mem_singleton.mpr hhit_f)
            have hge : t0 + 1 ≤ Nat.find (hf_rf.2 v'.1) := by
              by_contra hlt; push Not at hlt
              set s := Nat.find (hf_rf.2 v'.1)
              have hs_r0 : (f^[s]) v'.1 = r0 := Finset.mem_singleton.mp (Nat.find_spec (hf_rf.2 v'.1))
              by_cases hs_lt : s < t0
              · have heq := (hf_iter_sub i s ⟨v', hvS⟩).2 (fun u hu => hno_before u (lt_of_le_of_lt hu hs_lt))
                rw [hs_r0] at heq
                exact ((((Q i).2^[s]) ⟨v', hvS⟩).1.2 heq.symm)
              · have hs_eq : s = t0 := by omega
                rw [hs_eq, hf_at_t0] at hs_r0
                exact (σ i).2 hs_r0
            omega
          rw [ht_f_eq, Nat.add_sub_cancel, hf_at_t0] at hspec
          exact hσ_inj (Subtype.ext hspec)
        refine ⟨(f, σ), Finset.mem_filter.mpr ⟨hf_good, hf_col⟩, ?_⟩
        funext i
        refine Prod.ext (Subtype.ext rfl) ?_
        funext v
        dsimp only
        by_cases hv : v = (Q i).1
        · rw [dif_pos (Subtype.ext (congrArg Subtype.val hv)), hv]
          exact (Finset.mem_filter.mp (hQ i)).2.1.1 (Q i).1 (Finset.mem_singleton_self _) |>.symm
        · have hne : v ≠ ⟨σ i, by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hf_col]
              exact hcolOf_child (f, σ) hf_good i⟩ := fun h => hv (Subtype.ext (congrArg Subtype.val h))
          rw [dif_neg hne]
          exact Subtype.ext (Subtype.ext (hf_step_ne i v hv))
    -- Partition `OrderedGd` by `ks ∈ KS` and then by `col` with fiber sizes `ks`.
    have hOrd_rhs : (OrderedGd.card : ℝ) =
        ∑ ks ∈ KS,
          ((Finset.univ.filter (fun col : V' → Fin d =>
            ∀ i : Fin d, (Finset.univ.filter (fun v : V' => col v = i)).card = ks i)).card : ℝ) *
            ∏ i : Fin d, ((ks i * treeCount (ks i) o : ℕ) : ℝ) := by
      have hnat : OrderedGd.card =
          ∑ ks ∈ KS,
            (Finset.univ.filter (fun col : V' → Fin d =>
              ∀ i : Fin d, (Finset.univ.filter (fun v : V' => col v = i)).card = ks i)).card *
              ∏ i : Fin d, (ks i * treeCount (ks i) o) := by
        let Cols (ks : Fin d → ℕ) :=
          Finset.univ.filter (fun col : V' → Fin d =>
            ∀ i : Fin d, (Finset.univ.filter (fun v : V' => col v = i)).card = ks i)
        have hstep1 : OrderedGd.card =
            ∑ ks ∈ KS, ∑ col ∈ Cols ks, (OrderedGd.filter (fun p => colOf p = col)).card := by
          rw [← Finset.sum_biUnion]
          · rw [← Finset.card_biUnion]
            · congr 1; ext p
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · intro hp
                let ks : Fin d → ℕ := fun i => (Finset.univ.filter (fun v : V' => colOf p v = i)).card
                have hks_mem : ks ∈ KS := by
                  simp only [KS, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
                  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
                  · exact Finset.card_pos.mpr ⟨p.2 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcolOf_child p hp i⟩⟩
                  · have hle : ks i ≤ Fintype.card V' := Finset.card_le_univ _
                    omega
                  · rw [← Finset.card_biUnion]
                    · have huniv : Finset.univ.biUnion (fun i : Fin d => Finset.univ.filter (fun v : V' => colOf p v = i)) = Finset.univ := by
                        ext v; simp
                      rw [huniv, Finset.card_univ, hV'_card]
                    · intro i _ j _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
                      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
                exact ⟨colOf p, ⟨ks, hks_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩, hp, rfl⟩
              · rintro ⟨_, _, hp, _⟩; exact hp
            · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          · intro ks₁ _ ks₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro col h1 h2
            exact hne (funext fun i => (Finset.mem_filter.mp h1).2 i |>.symm.trans ((Finset.mem_filter.mp h2).2 i))
        rw [hstep1]
        refine Finset.sum_congr rfl (fun ks hks => ?_)
        rw [Finset.sum_congr rfl (fun col hcol => hfib_col ks hks col (Finset.mem_filter.mp hcol).2),
          Finset.sum_const, smul_eq_mul]
      exact_mod_cast hnat
    -- Divide by `d! * (k - 1)!` and apply `card_colorings_mul_fact`.
    have hdfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hkfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
    have hterm : ∀ ks ∈ KS,
        ((Finset.univ.filter (fun col : V' → Fin d =>
            ∀ i : Fin d, (Finset.univ.filter (fun v : V' => col v = i)).card = ks i)).card : ℝ) *
          (∏ i : Fin d, ((ks i * treeCount (ks i) o : ℕ) : ℝ)) / ((k - 1).factorial : ℝ) =
        ∏ i : Fin d, ((treeCount (ks i) o : ℝ) / ((ks i - 1).factorial : ℝ)) := by
      intro ks hks
      have hks_sum : ∑ i : Fin d, ks i = Fintype.card V' := by
        rw [hV'_card]; exact (Finset.mem_filter.mp hks).2
      have hcol_fac := card_colorings_mul_fact d ks hks_sum
      rw [hV'_card] at hcol_fac
      have hcol_facR : ((Finset.univ.filter (fun col : V' → Fin d =>
            ∀ i : Fin d, (Finset.univ.filter (fun v : V' => col v = i)).card = ks i)).card : ℝ) *
          (∏ i : Fin d, ((ks i).factorial : ℝ)) = ((k - 1).factorial : ℝ) := by
        exact_mod_cast hcol_fac
      have hprod_pos : (0 : ℝ) < ∏ i : Fin d, ((ks i).factorial : ℝ) :=
        Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (ks i)))
      have hcol_eq : ((Finset.univ.filter (fun col : V' → Fin d =>
            ∀ i : Fin d, (Finset.univ.filter (fun v : V' => col v = i)).card = ks i)).card : ℝ) =
          ((k - 1).factorial : ℝ) / ∏ i : Fin d, ((ks i).factorial : ℝ) := by
        rw [eq_div_iff hprod_pos.ne']; exact hcol_facR
      rw [hcol_eq]
      have hsimp : ((k - 1).factorial : ℝ) / (∏ i : Fin d, ((ks i).factorial : ℝ)) *
          (∏ i : Fin d, ((ks i * treeCount (ks i) o : ℕ) : ℝ)) / ((k - 1).factorial : ℝ) =
          (∏ i : Fin d, ((ks i * treeCount (ks i) o : ℕ) : ℝ)) / (∏ i : Fin d, ((ks i).factorial : ℝ)) := by
        field_simp [hkfac_pos.ne', hprod_pos.ne']
      rw [hsimp, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hki1 : 1 ≤ ks i := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hks).1) i)).1
      have hfac_split : (ks i).factorial = ks i * (ks i - 1).factorial := by
        conv_lhs => rw [show ks i = (ks i - 1) + 1 by omega, Nat.factorial_succ]
        rw [show ks i - 1 + 1 = ks i by omega]
      rw [hfac_split]
      push_cast
      have hki_ne : (ks i : ℝ) ≠ 0 := (Nat.cast_pos.mpr hki1).ne'
      rw [mul_div_mul_left _ _ hki_ne]
    have hOrd_lhsR : (OrderedGd.card : ℝ) = (d.factorial : ℝ) * (Gd.card : ℝ) := by
      exact_mod_cast hOrd_lhs
    rw [eq_comm, one_div, inv_mul_eq_div, div_eq_iff hdfac_pos.ne']
    have hrew : (Gd.card : ℝ) / ((k - 1).factorial : ℝ) * (d.factorial : ℝ) =
        ((d.factorial : ℝ) * (Gd.card : ℝ)) / ((k - 1).factorial : ℝ) := by ring
    rw [hrew, ← hOrd_lhsR, hOrd_rhs, Finset.sum_div]
    exact (Finset.sum_congr rfl hterm).symm
  rw [← hGood_card, hpart_d, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl hd_eq

/-- Weighted 1-rooted tree probability `w_ν(k) * T(k, o) = e^{-ν k} ν^{k-1} / (k-1)! * T(k, o)`. -/
private noncomputable def stage3TreeWeight (ν : ℝ) (k : ℕ) (o : Option ℕ) : ℝ :=
  Real.exp (-ν * (k : ℝ)) * ν ^ (k - 1) / ((k - 1).factorial : ℝ) * (treeCount k o : ℝ)

private lemma stage3TreeWeight_nonneg {ν : ℝ} (hν : 0 < ν) (k : ℕ) (o : Option ℕ) :
    0 ≤ stage3TreeWeight ν k o := by
  unfold stage3TreeWeight; positivity

private lemma stage3TreeWeight_le_all {ν : ℝ} (hν : 0 < ν) (k h : ℕ) :
    stage3TreeWeight ν k (some h) ≤ stage3TreeWeight ν k none := by
  classical
  unfold stage3TreeWeight
  have hle : treeCount k (some h) ≤ treeCount k none := by
    unfold treeCount
    exact Finset.card_le_card (fun f hf => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨hf.1, trivial⟩)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)

private lemma stage3TreeWeight_recursion {ν : ℝ} (hν : 0 < ν) {k : ℕ} (hk : 1 ≤ k) (o : Option ℕ) :
    stage3TreeWeight ν k (optSucc o) =
      Real.exp (-ν) *
        ∑ d ∈ Finset.range k,
          (ν ^ d / (d.factorial : ℝ)) *
            ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (k - 1))).filter
                (fun ks => ∑ i : Fin d, ks i = k - 1),
              ∏ i : Fin d, stage3TreeWeight ν (ks i) o := by
  have hrec := treeCount_recursion hk o
  unfold stage3TreeWeight
  rw [show Real.exp (-ν * (k : ℝ)) * ν ^ (k - 1) / ((k - 1).factorial : ℝ) * (treeCount k (optSucc o) : ℝ) =
      Real.exp (-ν * (k : ℝ)) * ν ^ (k - 1) * ((treeCount k (optSucc o) : ℝ) / ((k - 1).factorial : ℝ)) by ring]
  rw [hrec, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [← mul_assoc, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ks hks => ?_)
  have hks_sum : ∑ i : Fin d, ks i = k - 1 := (Finset.mem_filter.mp hks).2
  have hks_pos : ∀ i : Fin d, 1 ≤ ks i := fun i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hks).1) i)).1
  have hexp_sum : Real.exp (-ν * (k : ℝ)) = Real.exp (-ν) * ∏ i : Fin d, Real.exp (-ν * (ks i : ℝ)) := by
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    congr 1
    have hk_eq : (k : ℝ) = 1 + ∑ i : Fin d, (ks i : ℝ) := by
      have : k = 1 + ∑ i : Fin d, ks i := by omega
      exact_mod_cast this
    rw [hk_eq]; ring
  have hpow_sum : ν ^ (k - 1) = ν ^ d * ∏ i : Fin d, ν ^ (ks i - 1) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    have : d + ∑ i : Fin d, (ks i - 1) = ∑ i : Fin d, ks i := by
      have h1 : ∑ i : Fin d, ks i = ∑ i : Fin d, ((ks i - 1) + 1) :=
        Finset.sum_congr rfl (fun i _ => (Nat.sub_add_cancel (hks_pos i)).symm)
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, add_comm]
    omega
  rw [hexp_sum, hpow_sum]
  have hprod : ∏ i : Fin d, (Real.exp (-ν * (ks i : ℝ)) * ν ^ (ks i - 1) / ((ks i - 1).factorial : ℝ) *
        (treeCount (ks i) o : ℝ)) =
      (∏ i : Fin d, Real.exp (-ν * (ks i : ℝ))) * (∏ i : Fin d, ν ^ (ks i - 1)) *
        (∏ i : Fin d, ((treeCount (ks i) o : ℝ) / ((ks i - 1).factorial : ℝ))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => by ring)
  rw [hprod]; ring

private lemma stage3_treeWeight_all_sum_le_one {ν : ℝ} (hν : 0 < ν) :
    ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, stage3TreeWeight ν k none ≤ 1
  | 0 => by simp
  | M + 1 => by
    have ih := stage3_treeWeight_all_sum_le_one hν M
    set A := ∑ k ∈ Finset.Icc 1 M, stage3TreeWeight ν k none
    have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun k _ => stage3TreeWeight_nonneg hν k none)
    have hsum_le : ∑ k ∈ Finset.Icc 1 (M + 1), stage3TreeWeight ν k none ≤
        Real.exp (-ν) * ∑ d ∈ Finset.range (M + 1), (ν ^ d / (d.factorial : ℝ)) * A ^ d := by
      have hrw : ∑ k ∈ Finset.Icc 1 (M + 1), stage3TreeWeight ν k none =
          Real.exp (-ν) * ∑ k ∈ Finset.Icc 1 (M + 1),
            ∑ d ∈ Finset.range k, (ν ^ d / (d.factorial : ℝ)) *
              ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (k - 1))).filter
                  (fun ks => ∑ i : Fin d, ks i = k - 1),
                ∏ i : Fin d, stage3TreeWeight ν (ks i) none := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        exact stage3TreeWeight_recursion hν (Finset.mem_Icc.mp hk).1 none
      rw [hrw]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      -- Swap sums: each `(k, d, ks)` with `1 ≤ k ≤ M + 1`, `d < k`, `∑ ks = k - 1` has `d ≤ M` and `ks i ∈ Icc 1 M`.
      have hinner : ∀ k ∈ Finset.Icc 1 (M + 1),
          ∑ d ∈ Finset.range k, (ν ^ d / (d.factorial : ℝ)) *
              ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (k - 1))).filter
                  (fun ks => ∑ i : Fin d, ks i = k - 1),
                ∏ i : Fin d, stage3TreeWeight ν (ks i) none ≤
          ∑ d ∈ Finset.range (M + 1), (ν ^ d / (d.factorial : ℝ)) *
              ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M)).filter
                  (fun ks => ∑ i : Fin d, ks i = k - 1),
                ∏ i : Fin d, stage3TreeWeight ν (ks i) none := by
        intro k hk
        have hkM : k ≤ M + 1 := (Finset.mem_Icc.mp hk).2
        refine le_trans (Finset.sum_le_sum (fun d _ => ?_))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkM) (fun d _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg (fun ks _ =>
              Finset.prod_nonneg (fun i _ => stage3TreeWeight_nonneg hν (ks i) none)))))
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ks _ _ =>
          Finset.prod_nonneg (fun i _ => stage3TreeWeight_nonneg hν (ks i) none))
        intro ks hks
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hks ⊢
        exact ⟨fun i => ⟨(hks.1 i).1, le_trans (hks.1 i).2 (by omega)⟩, hks.2⟩
      refine le_trans (Finset.sum_le_sum hinner) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun d _ => ?_)
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Finset.sum_biUnion]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr (fun k _ => Finset.filter_subset _ _))
            (fun ks _ _ => Finset.prod_nonneg (fun i _ => stage3TreeWeight_nonneg hν (ks i) none))) ?_
        rw [← prod_sum_piFinset (Finset.Icc 1 M) d (fun _ x => stage3TreeWeight ν x none)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, A, le_rfl]
      · intro k₁ hk₁ k₂ hk₂ hne
        rw [Function.onFun, Finset.disjoint_left]; intro ks h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        have h1' : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
        have h2' : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
        omega
    have hexp_le : ∑ d ∈ Finset.range (M + 1), (ν ^ d / (d.factorial : ℝ)) * A ^ d ≤ Real.exp (ν * A) := by
      have hterm : ∀ d, (ν ^ d / (d.factorial : ℝ)) * A ^ d = (ν * A) ^ d / (d.factorial : ℝ) := fun d => by
        rw [mul_pow]; ring
      simp_rw [hterm]
      exact Real.sum_le_exp_of_nonneg (mul_nonneg hν.le hA_nn) (M + 1)
    calc ∑ k ∈ Finset.Icc 1 (M + 1), stage3TreeWeight ν k none
        ≤ Real.exp (-ν) * Real.exp (ν * A) := le_trans hsum_le (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le)
      _ = Real.exp (-ν * (1 - A)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero

private lemma stage3_treeWeight_gt_sum_le_gwSurvProb {ν : ℝ} (hν : 0 < ν) :
    ∀ (h M : ℕ),
      ∑ k ∈ Finset.Icc 1 M, (stage3TreeWeight ν k none - stage3TreeWeight ν k (some h)) ≤
        gwSurvProb ν h
  | 0, M => by
    simp only [gwSurvProb]
    refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) (stage3_treeWeight_all_sum_le_one hν M)
    linarith [stage3TreeWeight_nonneg hν k (some 0)]
  | h + 1, 0 => by
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    exact (gwSurvProb_pos_and_le_one hν (h + 1)).1.le
  | h + 1, M + 1 => by
    have ih := stage3_treeWeight_gt_sum_le_gwSurvProb hν h M
    set A := ∑ k ∈ Finset.Icc 1 M, stage3TreeWeight ν k none
    set B := ∑ k ∈ Finset.Icc 1 M, stage3TreeWeight ν k (some h)
    have hA_le1 : A ≤ 1 := stage3_treeWeight_all_sum_le_one hν M
    have hB_nn : 0 ≤ B := Finset.sum_nonneg (fun k _ => stage3TreeWeight_nonneg hν k (some h))
    have hB_le_A : B ≤ A := Finset.sum_le_sum (fun k _ => stage3TreeWeight_le_all hν k h)
    have hAB_le : A - B ≤ gwSurvProb ν h := by
      have : A - B = ∑ k ∈ Finset.Icc 1 M, (stage3TreeWeight ν k none - stage3TreeWeight ν k (some h)) := by
        rw [Finset.sum_sub_distrib]
      rw [this]; exact ih
    have hdiff_nonneg : ∀ (d : ℕ) (ks : Fin d → ℕ),
        0 ≤ (∏ i : Fin d, stage3TreeWeight ν (ks i) none) -
            (∏ i : Fin d, stage3TreeWeight ν (ks i) (some h)) := by
      intro d ks
      have hle : ∏ i : Fin d, stage3TreeWeight ν (ks i) (some h) ≤
          ∏ i : Fin d, stage3TreeWeight ν (ks i) none := by
        have hgen : ∀ (s : Finset (Fin d)),
            ∏ i ∈ s, stage3TreeWeight ν (ks i) (some h) ≤
            ∏ i ∈ s, stage3TreeWeight ν (ks i) none := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (stage3TreeWeight_le_all hν (ks a) h) ih
              (Finset.prod_nonneg (fun i _ => stage3TreeWeight_nonneg hν (ks i) (some h)))
              (stage3TreeWeight_nonneg hν (ks a) none)
        exact hgen Finset.univ
      linarith
    have hsum_le : ∑ k ∈ Finset.Icc 1 (M + 1),
          (stage3TreeWeight ν k none - stage3TreeWeight ν k (some (h + 1))) ≤
        Real.exp (-ν) * ∑ d ∈ Finset.range (M + 1), (ν ^ d / (d.factorial : ℝ)) * (A ^ d - B ^ d) := by
      have hrw : ∑ k ∈ Finset.Icc 1 (M + 1),
            (stage3TreeWeight ν k none - stage3TreeWeight ν k (some (h + 1))) =
          Real.exp (-ν) * ∑ k ∈ Finset.Icc 1 (M + 1),
            ∑ d ∈ Finset.range k, (ν ^ d / (d.factorial : ℝ)) *
              ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (k - 1))).filter
                  (fun ks => ∑ i : Fin d, ks i = k - 1),
                ((∏ i : Fin d, stage3TreeWeight ν (ks i) none) -
                 (∏ i : Fin d, stage3TreeWeight ν (ks i) (some h))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have h1 := stage3TreeWeight_recursion hν (Finset.mem_Icc.mp hk).1 none
        have h2 := stage3TreeWeight_recursion hν (Finset.mem_Icc.mp hk).1 (some h)
        simp only [optSucc] at h1 h2
        rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hrw]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hinner : ∀ k ∈ Finset.Icc 1 (M + 1),
          ∑ d ∈ Finset.range k, (ν ^ d / (d.factorial : ℝ)) *
              ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 (k - 1))).filter
                  (fun ks => ∑ i : Fin d, ks i = k - 1),
                ((∏ i : Fin d, stage3TreeWeight ν (ks i) none) -
                 (∏ i : Fin d, stage3TreeWeight ν (ks i) (some h))) ≤
          ∑ d ∈ Finset.range (M + 1), (ν ^ d / (d.factorial : ℝ)) *
              ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 M)).filter
                  (fun ks => ∑ i : Fin d, ks i = k - 1),
                ((∏ i : Fin d, stage3TreeWeight ν (ks i) none) -
                 (∏ i : Fin d, stage3TreeWeight ν (ks i) (some h))) := by
        intro k hk
        have hkM : k ≤ M + 1 := (Finset.mem_Icc.mp hk).2
        refine le_trans (Finset.sum_le_sum (fun d _ => ?_))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkM) (fun d _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg (fun ks _ => hdiff_nonneg d ks))))
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ks _ _ => hdiff_nonneg d ks)
        intro ks hks
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hks ⊢
        exact ⟨fun i => ⟨(hks.1 i).1, le_trans (hks.1 i).2 (by omega)⟩, hks.2⟩
      refine le_trans (Finset.sum_le_sum hinner) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun d _ => ?_)
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Finset.sum_biUnion]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr (fun k _ => Finset.filter_subset _ _))
            (fun ks _ _ => hdiff_nonneg d ks)) ?_
        rw [Finset.sum_sub_distrib,
          ← prod_sum_piFinset (Finset.Icc 1 M) d (fun _ x => stage3TreeWeight ν x none),
          ← prod_sum_piFinset (Finset.Icc 1 M) d (fun _ x => stage3TreeWeight ν x (some h))]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, A, B, le_rfl]
      · intro k₁ hk₁ k₂ hk₂ hne
        rw [Function.onFun, Finset.disjoint_left]; intro ks h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        have h1' : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
        have h2' : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
        omega
    -- Bound the partial sum by `exp(ν A) - exp(ν B)` using `HasSum` for `exp`.
    have htsum_diff : ∑ d ∈ Finset.range (M + 1), (ν ^ d / (d.factorial : ℝ)) * (A ^ d - B ^ d) ≤
        Real.exp (ν * A) - Real.exp (ν * B) := by
      have hsA : HasSum (fun d : ℕ => (ν * A) ^ d / (d.factorial : ℝ)) (Real.exp (ν * A)) := by
        rw [Real.exp_eq_exp_ℝ]; simp [NormedSpace.expSeries_div_hasSum_exp]
      have hsB : HasSum (fun d : ℕ => (ν * B) ^ d / (d.factorial : ℝ)) (Real.exp (ν * B)) := by
        rw [Real.exp_eq_exp_ℝ]; simp [NormedSpace.expSeries_div_hasSum_exp]
      have hsSub := hsA.sub hsB
      have hterm : ∀ d, (ν ^ d / (d.factorial : ℝ)) * (A ^ d - B ^ d) =
          (ν * A) ^ d / (d.factorial : ℝ) - (ν * B) ^ d / (d.factorial : ℝ) := fun d => by
        rw [mul_pow, mul_pow]; ring
      simp_rw [hterm]
      exact sum_le_hasSum (Finset.range (M + 1)) (fun d _ => by
        have h1 : (ν * B) ^ d ≤ (ν * A) ^ d :=
          pow_le_pow_left₀ (mul_nonneg hν.le hB_nn) (mul_le_mul_of_nonneg_left hB_le_A hν.le) d
        have h2 : (ν * B) ^ d / (d.factorial : ℝ) ≤ (ν * A) ^ d / (d.factorial : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        linarith) hsSub
    calc ∑ k ∈ Finset.Icc 1 (M + 1), (stage3TreeWeight ν k none - stage3TreeWeight ν k (some (h + 1)))
        ≤ Real.exp (-ν) * (Real.exp (ν * A) - Real.exp (ν * B)) :=
          le_trans hsum_le (mul_le_mul_of_nonneg_left htsum_diff (Real.exp_pos _).le)
      _ = Real.exp (-ν * (1 - A)) * (1 - Real.exp (-ν * (A - B))) := by
          rw [mul_sub, mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1 <;> (congr 1; ring)
      _ ≤ 1 * (1 - Real.exp (-ν * (A - B))) := by
          apply mul_le_mul_of_nonneg_right
          · have hle0 : -ν * (1 - A) ≤ 0 := by nlinarith
            exact le_trans (Real.exp_le_exp.mpr hle0) (by rw [Real.exp_zero])
          · have : Real.exp (-ν * (A - B)) ≤ 1 := by
              rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
            linarith
      _ = 1 - Real.exp (-ν * (A - B)) := one_mul _
      _ ≤ 1 - Real.exp (-ν * gwSurvProb ν h) := by
          have : Real.exp (-ν * gwSurvProb ν h) ≤ Real.exp (-ν * (A - B)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          linarith
      _ = gwSurvProb ν (h + 1) := rfl

set_option maxHeartbeats 600000 in
/-- Stage-3 forest-height survival bound:
`1 - forestHeightLeProb r m' h ≤ 3.16 * (r² / m') / (exp(r h / m') - 1)`. -/
private lemma stage3_forestHeightLeProb_lower {r m' h : ℕ}
    (hr : 200 ≤ r) (hm'_r : 50 * r ≤ m') (hm'_10k : 10000 ≤ m')
    (hρ : (251 / 100 : ℝ) ≤ (r : ℝ) / Real.sqrt (m' : ℝ)) (hh : 1 ≤ h) :
    1 - forestHeightLeProb r m' h ≤
      (316 / 100 : ℝ) * ((r : ℝ) ^ 2 / (m' : ℝ)) / (Real.exp ((r : ℝ) * (h : ℝ) / (m' : ℝ)) - 1) := by
  classical
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ m' := by omega
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by positivity
  set ν : ℝ := 1 - (r : ℝ) / (m' : ℝ)
  have hν_pos : 0 < ν := by
    dsimp only [ν]
    have : (r : ℝ) / (m' : ℝ) ≤ 1 / 50 := by
      rw [div_le_iff₀ hm'_pos]; have : (50 : ℝ) * (r : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_r
      linarith
    linarith
  have hν_lt1 : ν < 1 := by dsimp only [ν]; linarith [div_pos hrR_pos hm'_pos]
  let R := canonR r m'
  have hR_card : R.card = r := card_canonR hr_le
  let allF := Finset.univ.filter (fun f : Fin m' → Fin m' => isRootedInForest R f)
  let goodF := allF.filter (fun f => forestHasHeightLe R f h)
  let badF := allF.filter (fun f => ¬ forestHasHeightLe R f h)
  have hallF_pos : 0 < allF.card := by
    have hcard := card_all_canonR r m' hr_pos hr_le
    change allF.card = _ at hcard
    rw [hcard]; split_ifs
    · exact Nat.zero_lt_one
    · exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hsub : 1 - forestHeightLeProb r m' h = (badF.card : ℝ) / (allF.card : ℝ) := by
    unfold forestHeightLeProb
    change 1 - (if allF.card = 0 then (0 : ℝ) else (goodF.card : ℝ) / (allF.card : ℝ)) = _
    rw [if_neg hallF_pos.ne']
    have hsplit : goodF.card + badF.card = allF.card := Finset.card_filter_add_card_filter_not _
    have hsplitR : (goodF.card : ℝ) + (badF.card : ℝ) = (allF.card : ℝ) := by exact_mod_cast hsplit
    have hall_ne : (allF.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hallF_pos).ne'
    field_simp [hall_ne]; linarith
  -- Union bound over roots `u ∈ R`: `badF ⊆ R.biUnion badFu`.
  let badFu (u : Fin m') : Finset (Fin m' → Fin m') :=
    allF.filter (fun f => ∃ v : Fin m', (f^[m']) v = u ∧ (f^[h]) v ∉ R)
  have hreach_m' : ∀ (f : Fin m' → Fin m') (hf : isRootedInForest R f) (v : Fin m'),
      (f^[m']) v ∈ R := by
    intro f hf v
    -- `Nat.find (hf.2 v) ≤ m'` since otherwise two of `0..m'` repeat, forming a cycle disjoint from `R`.
    by_contra hnot
    have hlt : ∀ t ≤ m', (f^[t]) v ∉ R := by
      intro t ht hmem
      have heq := forest_iterate_mem_of_le hf.1 hmem ht
      rw [heq] at hnot; exact hnot hmem
    have hnot_inj : ¬ Set.InjOn (fun t : Fin (m' + 1) => (f^[t.1]) v) (Set.univ : Set (Fin (m' + 1))) := by
      intro hinj
      have hle := Fintype.card_le_of_injective (fun t : Fin (m' + 1) => (f^[t.1]) v) (fun a b hab => hinj (Set.mem_univ a) (Set.mem_univ b) hab)
      simp at hle
    simp only [Set.InjOn, Set.mem_univ, forall_true_left, not_forall] at hnot_inj
    rcases hnot_inj with ⟨a, b, hab, hne⟩
    wlog hlt_ab : a.1 < b.1 generalizing a b
    · exact this b a hab.symm (Ne.symm hne) (by omega)
    let d := b.1 - a.1
    have hd_pos : 0 < d := by omega
    have hper : ∀ q : ℕ, (f^[a.1 + q * d]) v = (f^[a.1]) v := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, ← add_assoc, add_comm (a.1 + q * d) d, Function.iterate_add_apply, ih,
          ← Function.iterate_add_apply, add_comm d a.1, show a.1 + d = b.1 by omega, hab]
    obtain ⟨t, ht⟩ := hf.2 v
    have hmul : t ≤ a.1 + t * d := by nlinarith
    have heq := forest_iterate_mem_of_le hf.1 ht hmul
    rw [hper t] at heq
    exact hlt a.1 (by omega) (heq ▸ ht)
  have hbad_sub : badF ⊆ R.biUnion badFu := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfA, hnot⟩
    unfold forestHasHeightLe at hnot
    push Not at hnot
    rcases hnot with ⟨v, hv⟩
    have hfR : isRootedInForest R f := (Finset.mem_filter.mp hfA).2
    refine Finset.mem_biUnion.mpr ⟨(f^[m']) v, hreach_m' f hfR v,
      Finset.mem_filter.mpr ⟨hfA, v, rfl, hv⟩⟩
  -- For each `u ∈ R`, bound `(badFu u).card / allF.card ≤ 1.58 * gwSurvProb ν h`.
  have hFu_bound : ∀ u ∈ R,
      ((badFu u).card : ℝ) / (allF.card : ℝ) ≤ (158 / 100 : ℝ) * gwSurvProb ν h := by
    intro u hu
    -- Partition `badFu u` by `S := {v : Fin m' | (f^[m']) v = u}` (`u ∈ S`, `Disjoint S (R.erase u)`).
    let compOf (f : Fin m' → Fin m') : Finset (Fin m') :=
      Finset.univ.filter (fun v : Fin m' => (f^[m']) v = u)
    let Subsets (k : ℕ) : Finset (Finset (Fin m')) :=
      (Finset.powersetCard (k - 1) (Finset.univ \ R)).image (fun T => insert u T)
    have hcard_Subsets : ∀ k ∈ Finset.Icc 1 (m' - r + 1),
        (Subsets k).card = (m' - r).choose (k - 1) := by
      intro k hk
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, hR_card]
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 : u ∉ T₁ := fun h => by
          have := (Finset.mem_powersetCard.mp hT₁).1 h; simp [hu] at this
        have h2 : u ∉ T₂ := fun h => by
          have := (Finset.mem_powersetCard.mp hT₂).1 h; simp [hu] at this
        have := congrArg (fun S => S.erase u) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    have hfib_S : ∀ k ∈ Finset.Icc 1 (m' - r + 1), ∀ S ∈ Subsets k,
        ((badFu u).filter (fun f => compOf f = S)).card =
          (treeCount k none - treeCount k (some h)) *
            (Finset.univ.filter (fun g : Fin (m' - k) → Fin (m' - k) =>
              isRootedInForest (canonR (r - 1) (m' - k)) g)).card := by
      intro k hk S hS
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hu_notT : u ∉ T := fun h => by have := hTsub h; simp [hu] at this
      have hScard : (insert u T).card = k := by
        rw [Finset.card_insert_of_notMem hu_notT, hTcard]; omega
      have hS_inter_R : ∀ v ∈ insert u T, v ∈ R ↔ v = u := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvT
        · simp [hu]
        · have hvnotR : v ∉ R := (Finset.mem_sdiff.mp (hTsub hvT)).2
          have hvne : v ≠ u := fun h => hvnotR (h ▸ hu)
          simp [hvnotR, hvne]
      let W1 := {v : Fin m' // v ∈ insert u T}
      let W2 := {v : Fin m' // v ∉ insert u T}
      have hW1_card : Fintype.card W1 = k := by rw [Fintype.card_coe]; exact hScard
      have hW2_card : Fintype.card W2 = m' - k := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
      let u1 : W1 := ⟨u, Finset.mem_insert_self u T⟩
      let R2 : Finset W2 := Finset.univ.filter (fun v : W2 => v.1 ∈ R)
      have hR2_card : R2.card = r - 1 := by
        have hbij : R2.card = (R.erase u).card := by
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv
            have hvR : v.1 ∈ R := (Finset.mem_filter.mp hv).2
            have hvne : v.1 ≠ u := fun h => v.2 (by rw [h]; exact Finset.mem_insert_self u T)
            exact Finset.mem_erase.mpr ⟨hvne, hvR⟩
          · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
          · intro v hv
            rcases Finset.mem_erase.mp hv with ⟨hvne, hvR⟩
            have hvnotS : v ∉ insert u T := fun h => hvne ((hS_inter_R v h).mp hvR)
            exact ⟨⟨v, hvnotS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩, rfl⟩
        rw [hbij, Finset.card_erase_of_mem hu, hR_card]
      let Bad1 := Finset.univ.filter (fun g₁ : W1 → W1 =>
        isRootedInForest {u1} g₁ ∧ ¬ forestHasHeightLe {u1} g₁ h)
      let All2 := Finset.univ.filter (fun g₂ : W2 → W2 => isRootedInForest R2 g₂)
      have hBad1_card : Bad1.card = treeCount k none - treeCount k (some h) := by
        let All1 := Finset.univ.filter (fun g₁ : W1 → W1 => isRootedInForest {u1} g₁)
        let Good1 := All1.filter (fun g₁ => forestHasHeightLe {u1} g₁ h)
        have hBad1_eq : Bad1 = All1.filter (fun g₁ => ¬ forestHasHeightLe {u1} g₁ h) := by
          ext g₁; simp [Bad1, All1]
        have hadd : Good1.card + Bad1.card = All1.card := by
          rw [hBad1_eq]; exact Finset.card_filter_add_card_filter_not _
        have hAll1 : All1.card = treeCount k none := by
          rw [← card_rootedInForest_single_eq_treeCount u1 k hW1_card none]
          exact Finset.card_bij (fun g _ => g) (fun g hg => by simpa [All1, forestHasHeightLeOpt] using hg)
            (fun _ _ _ _ h => h) (fun g hg => ⟨g, by simpa [All1, forestHasHeightLeOpt] using hg, rfl⟩)
        have hGood1 : Good1.card = treeCount k (some h) := by
          rw [← card_rootedInForest_single_eq_treeCount u1 k hW1_card (some h)]
          refine Finset.card_bij (fun g _ => g) ?_ (fun _ _ _ _ h => h) ?_
          · intro g hg
            simp only [Good1, All1, Finset.mem_filter, Finset.mem_univ, true_and] at hg
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
          · intro g hg
            have hg' := (Finset.mem_filter.mp hg).2
            refine ⟨g, ?_, rfl⟩
            simp only [Good1, All1, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hg'
        omega
      have hAll2_card : All2.card =
          (Finset.univ.filter (fun g : Fin (m' - k) → Fin (m' - k) =>
            isRootedInForest (canonR (r - 1) (m' - k)) g)).card := by
        have heq := card_rootedInForest_eq_canon R2 (r - 1) (m' - k) hW2_card hR2_card none
        have h1 : All2.card = (Finset.univ.filter (fun f : W2 → W2 =>
            isRootedInForest R2 f ∧ forestHasHeightLeOpt R2 f none)).card :=
          Finset.card_bij (fun g _ => g) (fun g hg => by simpa [All2, forestHasHeightLeOpt] using hg)
            (fun _ _ _ _ h => h) (fun g hg => ⟨g, by simpa [All2, forestHasHeightLeOpt] using hg, rfl⟩)
        have h2 : (Finset.univ.filter (fun g : Fin (m' - k) → Fin (m' - k) =>
            isRootedInForest (canonR (r - 1) (m' - k)) g ∧ forestHasHeightLeOpt (canonR (r - 1) (m' - k)) g none)).card =
          (Finset.univ.filter (fun g : Fin (m' - k) → Fin (m' - k) =>
            isRootedInForest (canonR (r - 1) (m' - k)) g)).card :=
          Finset.card_bij (fun g _ => g) (fun g hg => by simpa [forestHasHeightLeOpt] using hg)
            (fun _ _ _ _ h => h) (fun g hg => ⟨g, by simpa [forestHasHeightLeOpt] using hg, rfl⟩)
        exact h1.trans (heq.trans h2)
      rw [← hBad1_card, ← hAll2_card, ← Finset.card_product]
      -- Bijection between `(badFu u).filter (compOf · = insert u T)` and `Bad1 ×ˢ All2`.
      refine Finset.card_bij
        (fun f hf =>
          let hfA := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
          let hfR := (Finset.mem_filter.mp hfA).2
          let hfS := (Finset.mem_filter.mp hf).2
          have hclosed : ∀ v : Fin m', (f^[m']) (f v) = (f^[m']) v := fun v => by
            rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
            exact hfR.1 _ (hreach_m' f hfR v)
          (fun v : W1 => ⟨f v.1, by
              have hv : v.1 ∈ compOf f := by rw [hfS]; exact v.2
              have hv' : (f^[m']) v.1 = u := (Finset.mem_filter.mp hv).2
              have hmem : f v.1 ∈ compOf f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hclosed v.1).trans hv'⟩
              rwa [hfS] at hmem⟩,
           fun v : W2 => ⟨f v.1, by
              have hv : v.1 ∉ compOf f := by rw [hfS]; exact v.2
              have hv' : (f^[m']) v.1 ≠ u := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              intro hmem
              have hmem' : f v.1 ∈ compOf f := by rwa [hfS]
              exact hv' ((hclosed v.1).symm.trans (Finset.mem_filter.mp hmem').2)⟩)) ?_ ?_ ?_
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfu, hfS⟩
        rcases Finset.mem_filter.mp hfu with ⟨hfA, v0, hv0_u, hv0_ht⟩
        have hfR : isRootedInForest R f := (Finset.mem_filter.mp hfA).2
        have hclosed : ∀ v : Fin m', (f^[m']) (f v) = (f^[m']) v := fun v => by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
          exact hfR.1 _ (hreach_m' f hfR v)
        have hiter1 : ∀ (t : ℕ) (v : W1),
            ((fun x : W1 => (⟨f x.1, by
              have hx : x.1 ∈ compOf f := by rw [hfS]; exact x.2
              have hx' : (f^[m']) x.1 = u := (Finset.mem_filter.mp hx).2
              have hmem : f x.1 ∈ compOf f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hclosed x.1).trans hx'⟩
              rwa [hfS] at hmem⟩ : W1))^[t] v).1 =
            (f^[t]) v.1 := by
          intro t; induction t with
          | zero => intro v; rfl
          | succ t ih => intro v; rw [Function.iterate_succ_apply, ih, ← Function.iterate_succ_apply]
        have hiter2 : ∀ (t : ℕ) (v : W2),
            ((fun x : W2 => (⟨f x.1, by
              have hx : x.1 ∉ compOf f := by rw [hfS]; exact x.2
              have hx' : (f^[m']) x.1 ≠ u := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              intro hmem
              have hmem' : f x.1 ∈ compOf f := by rwa [hfS]
              exact hx' ((hclosed x.1).symm.trans (Finset.mem_filter.mp hmem').2)⟩ : W2))^[t] v).1 =
            (f^[t]) v.1 := by
          intro t; induction t with
          | zero => intro v; rfl
          | succ t ih => intro v; rw [Function.iterate_succ_apply, ih, ← Function.iterate_succ_apply]
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨?_, ?_⟩, ?_⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩⟩
        · intro v hv; rw [Finset.mem_singleton.mp hv]; exact Subtype.ext (hfR.1 u hu)
        · intro v
          refine ⟨m', Finset.mem_singleton.mpr (Subtype.ext ?_)⟩
          rw [hiter1]
          have hv : v.1 ∈ compOf f := by rw [hfS]; exact v.2
          exact (Finset.mem_filter.mp hv).2
        · intro hle
          have hv0_mem : v0 ∈ insert u T := by
            rw [← hfS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_u⟩
          have h1 := Finset.mem_singleton.mp (hle ⟨v0, hv0_mem⟩)
          have h2 : (f^[h]) v0 = u := by rw [← hiter1 h ⟨v0, hv0_mem⟩]; exact congrArg Subtype.val h1
          exact hv0_ht (h2 ▸ hu)
        · intro v hv; exact Subtype.ext (hfR.1 v.1 (Finset.mem_filter.mp hv).2)
        · intro v
          refine ⟨m', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [hiter2]; exact hreach_m' f hfR v.1
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext v
        by_cases hv : v ∈ insert u T
        · exact congrArg Subtype.val (congr_fun h1 ⟨v, hv⟩)
        · exact congrArg Subtype.val (congr_fun h2 ⟨v, hv⟩)
      · rintro ⟨g₁, g₂⟩ hg
        rcases Finset.mem_product.mp hg with ⟨hg1, hg2⟩
        rcases (Finset.mem_filter.mp hg1).2 with ⟨hg1R, hg1_not⟩
        have hg2R : isRootedInForest R2 g₂ := (Finset.mem_filter.mp hg2).2
        let f : Fin m' → Fin m' := fun v =>
          if hv : v ∈ insert u T then (g₁ ⟨v, hv⟩).1 else (g₂ ⟨v, hv⟩).1
        have hf_iter1 : ∀ (t : ℕ) (v : W1), (f^[t]) v.1 = ((g₁^[t]) v).1 := by
          intro t; induction t with
          | zero => intro v; rfl
          | succ t ih =>
            intro v; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
              show f v.1 = (g₁ v).1 by exact dif_pos v.2, ih]
        have hf_iter2 : ∀ (t : ℕ) (v : W2), (f^[t]) v.1 = ((g₂^[t]) v).1 := by
          intro t; induction t with
          | zero => intro v; rfl
          | succ t ih =>
            intro v; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
              show f v.1 = (g₂ v).1 by exact dif_neg v.2, ih]
        have hfR : isRootedInForest R f := by
          refine ⟨fun v hv => ?_, fun v => ?_⟩
          · by_cases hvS : v ∈ insert u T
            · have hvu : v = u := (hS_inter_R v hvS).mp hv
              subst hvu
              simp only [f, dif_pos hvS]
              exact congrArg Subtype.val (hg1R.1 u1 (Finset.mem_singleton_self u1))
            · simp only [f, dif_neg hvS]
              exact congrArg Subtype.val (hg2R.1 ⟨v, hvS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
          · by_cases hvS : v ∈ insert u T
            · obtain ⟨t, ht⟩ := hg1R.2 ⟨v, hvS⟩
              refine ⟨t, ?_⟩
              rw [hf_iter1 t ⟨v, hvS⟩, Finset.mem_singleton.mp ht]; exact hu
            · obtain ⟨t, ht⟩ := hg2R.2 ⟨v, hvS⟩
              refine ⟨t, ?_⟩
              rw [hf_iter2 t ⟨v, hvS⟩]; exact (Finset.mem_filter.mp ht).2
        have hf_comp : compOf f = insert u T := by
          ext v; simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hfm
            by_contra hvS
            have h1 := hf_iter2 m' ⟨v, hvS⟩
            rw [hfm] at h1
            have := ((g₂^[m']) ⟨v, hvS⟩).2
            rw [← h1] at this
            exact this (Finset.mem_insert_self u T)
          · intro hvS
            have h1 := hf_iter1 m' ⟨v, hvS⟩
            have h2 := hreach_m' f hfR v
            rw [h1] at h2
            rw [h1]
            exact (hS_inter_R _ ((g₁^[m']) ⟨v, hvS⟩).2).mp h2
        refine ⟨f, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfR⟩, ?_⟩, hf_comp⟩
          unfold forestHasHeightLe at hg1_not; push Not at hg1_not
          rcases hg1_not with ⟨v, hv⟩
          refine ⟨v.1, ?_, ?_⟩
          · have : v.1 ∈ compOf f := by rw [hf_comp]; exact v.2
            exact (Finset.mem_filter.mp this).2
          · rw [hf_iter1 h v]
            intro hmem
            have heq := (hS_inter_R _ ((g₁^[h]) v).2).mp hmem
            exact hv (Finset.mem_singleton.mpr (Subtype.ext heq))
        · refine Prod.ext ?_ ?_
          · funext v; exact Subtype.ext (dif_pos v.2)
          · funext v; exact Subtype.ext (dif_neg v.2)
    -- Partition `badFu u` by `k ∈ Icc 1 (m' - r + 1)` and `S ∈ Subsets k`.
    have hbadFu_card : (badFu u).card =
        ∑ k ∈ Finset.Icc 1 (m' - r + 1),
          (m' - r).choose (k - 1) * (treeCount k none - treeCount k (some h)) *
            (Finset.univ.filter (fun g : Fin (m' - k) → Fin (m' - k) =>
              isRootedInForest (canonR (r - 1) (m' - k)) g)).card := by
      have hpart : (badFu u).card =
          ∑ k ∈ Finset.Icc 1 (m' - r + 1),
            ∑ S ∈ Subsets k, ((badFu u).filter (fun f => compOf f = S)).card := by
        rw [← Finset.sum_biUnion]
        · rw [← Finset.card_biUnion]
          · congr 1; ext f
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hf
              have hfR := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
              let S := compOf f
              have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, forest_iterate_fix (hfR.1 u hu) m'⟩
              have hdisj : S.erase u ⊆ Finset.univ \ R := by
                intro v hv
                rcases Finset.mem_erase.mp hv with ⟨hvne, hvS⟩
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvR => hvne ?_⟩
                have h1 := (Finset.mem_filter.mp hvS).2
                rw [forest_iterate_fix (hfR.1 v hvR) m'] at h1
                exact h1
              have hk_ge1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
              have hk_le : S.card ≤ m' - r + 1 := by
                have h1 : (S.erase u).card ≤ (Finset.univ \ R).card := Finset.card_le_card hdisj
                rw [Finset.card_erase_of_mem huS, Finset.card_sdiff, Finset.inter_univ,
                  Finset.card_univ, Fintype.card_fin, hR_card] at h1
                omega
              refine ⟨S, ⟨S.card, Finset.mem_Icc.mpr ⟨hk_ge1, hk_le⟩, Finset.mem_image.mpr ⟨S.erase u,
                Finset.mem_powersetCard.mpr ⟨hdisj, Finset.card_erase_of_mem huS⟩,
                Finset.insert_erase huS⟩⟩, hf, rfl⟩
            · rintro ⟨_, _, hf, _⟩; exact hf
          · intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro f h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        · intro k₁ hk₁ k₂ hk₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro S h1 h2
          rcases Finset.mem_image.mp h1 with ⟨T₁, hT₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨T₂, hT₂, hEq⟩
          have hu1 : u ∉ T₁ := fun h => by have := (Finset.mem_powersetCard.mp hT₁).1 h; simp [hu] at this
          have hu2 : u ∉ T₂ := fun h => by have := (Finset.mem_powersetCard.mp hT₂).1 h; simp [hu] at this
          have hc1 : (insert u T₁).card = k₁ := by
            rw [Finset.card_insert_of_notMem hu1, (Finset.mem_powersetCard.mp hT₁).2]
            have := (Finset.mem_Icc.mp hk₁).1; omega
          have hc2 : (insert u T₂).card = k₂ := by
            rw [Finset.card_insert_of_notMem hu2, (Finset.mem_powersetCard.mp hT₂).2]
            have := (Finset.mem_Icc.mp hk₂).1; omega
          rw [hEq] at hc2; exact hne (hc1.symm.trans hc2)
      rw [hpart]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.sum_congr rfl (fun S hS => hfib_S k hk S hS), Finset.sum_const,
        hcard_Subsets k hk, smul_eq_mul, mul_assoc]
    -- Convert to ℝ and apply `stage3G_eq_weight_mul_allCard` + `stage3_G_ratio_le`.
    have hG_m' := stage3G_eq_weight_mul_allCard hr_pos hr_le hν_pos
    have hG_m'_pos : 0 < stage3G r m' ν := by
      rw [hG_m']; exact mul_pos (by positivity) (Nat.cast_pos.mpr hallF_pos)
    have hterm_le : ∀ k ∈ Finset.Icc 1 (m' - r + 1),
        (((m' - r).choose (k - 1) * (treeCount k none - treeCount k (some h)) *
          (Finset.univ.filter (fun g : Fin (m' - k) → Fin (m' - k) =>
            isRootedInForest (canonR (r - 1) (m' - k)) g)).card : ℕ) : ℝ) / (allF.card : ℝ) ≤
        (158 / 100 : ℝ) * (stage3TreeWeight ν k none - stage3TreeWeight ν k (some h)) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkhi⟩
      have hℓ_lo : r - 1 ≤ m' - k := by omega
      have hℓ_hi : m' - k ≤ m' := Nat.sub_le m' k
      have hr'_pos : 1 ≤ r - 1 := by omega
      have hG_ℓ := stage3G_eq_weight_mul_allCard hr'_pos hℓ_lo hν_pos
      have hratio := stage3_G_ratio_le hr hm'_r hm'_10k hρ hℓ_lo hℓ_hi
      have hT_le : treeCount k (some h) ≤ treeCount k none := Finset.card_le_card (fun f hf => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; exact ⟨hf.1, trivial⟩)
      have hch_fac : (((m' - r).choose (k - 1) : ℕ) : ℝ) =
          ((m' - r).factorial : ℝ) / (((k - 1).factorial : ℝ) * (((m' - k) - (r - 1)).factorial : ℝ)) := by
        have h1 : k - 1 ≤ m' - r := by omega
        have h2 : (m' - r) - (k - 1) = (m' - k) - (r - 1) := by omega
        have hnat := Nat.choose_mul_factorial_mul_factorial h1
        rw [h2] at hnat
        have hR : (((m' - r).choose (k - 1) : ℕ) : ℝ) * (((k - 1).factorial : ℝ) * (((m' - k) - (r - 1)).factorial : ℝ)) =
            ((m' - r).factorial : ℝ) := by
          have hnat' : (m' - r).choose (k - 1) * ((k - 1).factorial * ((m' - k) - (r - 1)).factorial) =
              (m' - r).factorial := by linarith
          exact_mod_cast hnat'
        rw [eq_div_iff (by positivity)]; exact hR
      have hexact :
          (((m' - r).choose (k - 1) * (treeCount k none - treeCount k (some h)) *
            (Finset.univ.filter (fun g : Fin (m' - k) → Fin (m' - k) =>
              isRootedInForest (canonR (r - 1) (m' - k)) g)).card : ℕ) : ℝ) / (allF.card : ℝ) =
          (stage3G (r - 1) (m' - k) ν / stage3G r m' ν) *
            (stage3TreeWeight ν k none - stage3TreeWeight ν k (some h)) := by
        have hsub_R : ((treeCount k none - treeCount k (some h) : ℕ) : ℝ) =
            (treeCount k none : ℝ) - (treeCount k (some h) : ℝ) := Nat.cast_sub hT_le
        push_cast
        rw [hsub_R, hch_fac, hG_ℓ, hG_m']
        unfold stage3TreeWeight
        have hexp_eq : Real.exp (-ν * (m' : ℝ)) = Real.exp (-ν * (k : ℝ)) * Real.exp (-ν * ((m' - k : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1
          rw [Nat.cast_sub (by omega : k ≤ m')]; ring
        have hpow_eq : ν ^ (m' - r) = ν ^ (k - 1) * ν ^ ((m' - k) - (r - 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp_eq, hpow_eq]
        have hall_eq : (Finset.univ.filter (fun g : Fin m' → Fin m' => isRootedInForest (canonR r m') g)).card = allF.card := rfl
        rw [hall_eq]
        have hall_ne : (allF.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hallF_pos).ne'
        have hne1 : Real.exp (-ν * (k : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
        have hne2 : Real.exp (-ν * ((m' - k : ℕ) : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
        have hne3 : ν ^ (k - 1) ≠ 0 := (pow_pos hν_pos _).ne'
        have hne4 : ν ^ ((m' - k) - (r - 1)) ≠ 0 := (pow_pos hν_pos _).ne'
        have hne5 : (((k - 1).factorial : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        have hne6 : (((m' - r).factorial : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        have hne7 : ((((m' - k) - (r - 1)).factorial : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        field_simp [hall_ne, hne1, hne2, hne3, hne4, hne5, hne6, hne7]
      rw [hexact]
      have hdiff_nn : 0 ≤ stage3TreeWeight ν k none - stage3TreeWeight ν k (some h) := by
        linarith [stage3TreeWeight_le_all hν_pos k h]
      have hrat_le : stage3G (r - 1) (m' - k) ν / stage3G r m' ν ≤ 158 / 100 :=
        (div_le_iff₀ hG_m'_pos).mpr hratio
      exact mul_le_mul_of_nonneg_right hrat_le hdiff_nn
    rw [hbadFu_card, Nat.cast_sum, Finset.sum_div]
    calc ∑ k ∈ Finset.Icc 1 (m' - r + 1),
            (((m' - r).choose (k - 1) * (treeCount k none - treeCount k (some h)) *
              (Finset.univ.filter (fun g : Fin (m' - k) → Fin (m' - k) =>
                isRootedInForest (canonR (r - 1) (m' - k)) g)).card : ℕ) : ℝ) / (allF.card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 (m' - r + 1),
            (158 / 100 : ℝ) * (stage3TreeWeight ν k none - stage3TreeWeight ν k (some h)) :=
          Finset.sum_le_sum hterm_le
      _ = (158 / 100 : ℝ) * ∑ k ∈ Finset.Icc 1 (m' - r + 1),
            (stage3TreeWeight ν k none - stage3TreeWeight ν k (some h)) := by rw [← Finset.mul_sum]
      _ ≤ (158 / 100 : ℝ) * gwSurvProb ν h :=
          mul_le_mul_of_nonneg_left (stage3_treeWeight_gt_sum_le_gwSurvProb hν_pos h (m' - r + 1)) (by norm_num)
  -- Combine union bound over `u ∈ R` with `stage3_subcrit_surv_bound`.
  have hbad_le : (badF.card : ℝ) / (allF.card : ℝ) ≤ (158 / 100 : ℝ) * (r : ℝ) * gwSurvProb ν h := by
    have h1 : badF.card ≤ ∑ u ∈ R, (badFu u).card :=
      le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
    have h1R : (badF.card : ℝ) ≤ ∑ u ∈ R, ((badFu u).card : ℝ) := by exact_mod_cast h1
    calc (badF.card : ℝ) / (allF.card : ℝ)
        ≤ (∑ u ∈ R, ((badFu u).card : ℝ)) / (allF.card : ℝ) :=
          div_le_div_of_nonneg_right h1R (Nat.cast_nonneg _)
      _ = ∑ u ∈ R, ((badFu u).card : ℝ) / (allF.card : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ _u ∈ R, (158 / 100 : ℝ) * gwSurvProb ν h := Finset.sum_le_sum hFu_bound
      _ = (r : ℝ) * ((158 / 100 : ℝ) * gwSurvProb ν h) := by
          rw [Finset.sum_const, hR_card, nsmul_eq_mul]
      _ = (158 / 100 : ℝ) * (r : ℝ) * gwSurvProb ν h := by ring
  have hsurv := stage3_subcrit_surv_bound hν_pos hν_lt1 hh
  have h1mν : 1 - ν = (r : ℝ) / (m' : ℝ) := by dsimp only [ν]; ring
  rw [h1mν] at hsurv
  rw [hsub]
  calc (badF.card : ℝ) / (allF.card : ℝ)
      ≤ (158 / 100 : ℝ) * (r : ℝ) * gwSurvProb ν h := hbad_le
    _ ≤ (158 / 100 : ℝ) * (r : ℝ) *
          (2 * ((r : ℝ) / (m' : ℝ)) / (Real.exp ((r : ℝ) / (m' : ℝ) * (h : ℝ)) - 1)) :=
        mul_le_mul_of_nonneg_left hsurv (by positivity)
    _ = (316 / 100 : ℝ) * ((r : ℝ) ^ 2 / (m' : ℝ)) / (Real.exp ((r : ℝ) * (h : ℝ) / (m' : ℝ)) - 1) := by
        rw [div_mul_eq_mul_div]; ring

/-! ### Stage-3 `B`-Block Decomposition Lower Bound -/

/-- Exact identity linking `(r / m) * poisProb m (m - r) * forestHeightLeProb r m h` to the
count of `r`-rooted in-forests of height `≤ h` on `Fin m`. -/
private lemma stage3_goodForest_weight_eq {r m h : ℕ} (hr : 1 ≤ r) (hle : r ≤ m) :
    open Classical in
    ((r : ℝ) / (m : ℝ)) * poisProb (m : ℝ) (m - r) * forestHeightLeProb r m h =
      Real.exp (-(m : ℝ)) / ((m - r).factorial : ℝ) *
        ((Finset.univ.filter (fun f : Fin m → Fin m =>
          isRootedInForest (canonR r m) f ∧ forestHasHeightLe (canonR r m) f h)).card : ℝ) := by
  classical
  have hG := stage3G_eq_weight_mul_allCard hr hle zero_lt_one
  simp only [stage3G, one_mul, one_pow, mul_one, neg_mul] at hG
  let R := canonR r m
  let allF := Finset.univ.filter (fun f : Fin m → Fin m => isRootedInForest R f)
  let goodF := allF.filter (fun f => forestHasHeightLe R f h)
  have hallF_pos : 0 < allF.card := by
    have hcard := card_all_canonR r m hr hle
    change allF.card = _ at hcard
    rw [hcard]; split_ifs
    · exact Nat.zero_lt_one
    · exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hgood_eq : goodF = Finset.univ.filter (fun f : Fin m → Fin m =>
      isRootedInForest (canonR r m) f ∧ forestHasHeightLe (canonR r m) f h) := by
    ext f; simp [goodF, allF, R]
  have hfh : forestHeightLeProb r m h = (goodF.card : ℝ) / (allF.card : ℝ) := by
    unfold forestHeightLeProb
    change (if allF.card = 0 then (0 : ℝ) else (goodF.card : ℝ) / (allF.card : ℝ)) = _
    rw [if_neg hallF_pos.ne']
  rw [hG, hfh, ← hgood_eq]
  have hall_eq : (Finset.univ.filter (fun g : Fin m → Fin m => isRootedInForest (canonR r m) g)).card = allF.card := rfl
  rw [hall_eq]
  have hall_ne : (allF.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hallF_pos).ne'
  field_simp [hall_ne]

set_option maxHeartbeats 600000 in
/-- Stage-3 `B`-block decomposition lower bound: partitions the `k_s` roots into `B` balanced blocks
`r_j ∈ {⌊k_s / B⌋, ⌈k_s / B⌉}` and sums over balanced vertex-count tuples `m ∈ M_B`. -/
private lemma stage3_B_block_decomp_lower {B k_s n' h Δ : ℕ}
    (hB : 2 ≤ B) (hks1 : 1 ≤ k_s) (hks_le : k_s ≤ n') (hh : 1 ≤ h)
    (hΔ1 : 1 ≤ Δ) (hΔB : B - 1 ≤ Δ) (h2Δ_lt : 2 * Δ < n' / B)
    {F_lb : ℝ} (hFlb_nn : 0 ≤ F_lb)
    (hblock : ∀ (j : Fin B) (m_j : ℕ),
      let r_j := k_s / B + if j.1 < k_s % B then 1 else 0
      n' / B - 2 * Δ ≤ m_j → m_j ≤ n' / B + 2 * Δ →
      1 ≤ r_j ∧ r_j ≤ m_j ∧
      F_lb ≤ ((r_j : ℝ) / (m_j : ℝ)) * poisProb (m_j : ℝ) (m_j - r_j) * forestHeightLeProb r_j m_j h) :
    ((2 * Δ + 1 : ℕ) : ℝ) ^ (B - 1) / (4 * Real.sqrt (B : ℝ)) * F_lb ^ B ≤
      ((k_s : ℝ) / (n' : ℝ)) * poisProb (n' : ℝ) (n' - k_s) * forestHeightLeProb k_s n' h := by
  classical
  let r_j : Fin B → ℕ := fun j => k_s / B + if j.1 < k_s % B then 1 else 0
  have hr_sum : ∑ j : Fin B, r_j j = k_s := by
    simp only [r_j, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id]
    have hmod_le : k_s % B ≤ B := le_of_lt (Nat.mod_lt k_s (by omega))
    have hfilt : (Finset.univ.filter (fun j : Fin B => j.1 < k_s % B)).card = k_s % B :=
      card_canonR hmod_le
    rw [hfilt, Nat.div_add_mod]
  let m₀' : ℤ := (n' / B : ℕ)
  let M_B : Finset (Fin B → ℤ) :=
    (Fintype.piFinset (fun _ : Fin B => Finset.Icc (m₀' - 2 * Δ) (m₀' + 2 * Δ))).filter
      (fun m => ∑ j : Fin B, m j = (n' : ℤ))
  let M_B_nat : Finset (Fin B → ℕ) := M_B.image (fun m => fun j => (m j).toNat)
  have hMB_props : ∀ m ∈ M_B, ∀ j : Fin B,
      ((m j).toNat : ℤ) = m j ∧ n' / B - 2 * Δ ≤ (m j).toNat ∧ (m j).toNat ≤ n' / B + 2 * Δ := by
    intro m hm j
    have hj := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1) j)
    have hpos : 0 ≤ m j := by dsimp only [m₀'] at hj; omega
    have htoNat : ((m j).toNat : ℤ) = m j := Int.toNat_of_nonneg hpos
    refine ⟨htoNat, ?_, ?_⟩ <;> (dsimp only [m₀'] at hj; omega)
  have hMB_nat_card : M_B_nat.card = M_B.card := by
    refine Finset.card_image_of_injOn (fun m₁ hm₁ m₂ hm₂ heq => ?_)
    funext j
    have h1 := (hMB_props m₁ hm₁ j).1
    have h2 := (hMB_props m₂ hm₂ j).1
    have h3 : (m₁ j).toNat = (m₂ j).toNat := congr_fun heq j
    omega
  have hMB_nat_mem : ∀ m ∈ M_B_nat,
      (∑ j : Fin B, m j = n') ∧ ∀ j : Fin B, n' / B - 2 * Δ ≤ m j ∧ m j ≤ n' / B + 2 * Δ := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨mZ, hmZ, rfl⟩
    refine ⟨?_, fun j => ⟨(hMB_props mZ hmZ j).2.1, (hMB_props mZ hmZ j).2.2⟩⟩
    have hsumZ : ∑ j : Fin B, mZ j = (n' : ℤ) := (Finset.mem_filter.mp hmZ).2
    have hcast : (∑ j : Fin B, ((mZ j).toNat : ℤ)) = (n' : ℤ) := by
      rw [Finset.sum_congr rfl (fun j _ => (hMB_props mZ hmZ j).1)]; exact hsumZ
    exact_mod_cast hcast
  -- Partition `canonR k_s n'` into `B` disjoint blocks `R_j` of sizes `r_j j`.
  let cumR : ℕ → ℕ := fun t => ∑ i ∈ Finset.range t, (if hi : i < B then r_j ⟨i, hi⟩ else 0)
  have hcumR_succ : ∀ j : Fin B, cumR (j.1 + 1) = cumR j.1 + r_j j := fun j => by
    simp only [cumR, Finset.sum_range_succ, dif_pos j.2]
  have hcumR_mono : ∀ {a b : ℕ}, a ≤ b → cumR a ≤ cumR b := fun hab =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hcumR_B : cumR B = k_s := by
    rw [← hr_sum]
    symm
    calc ∑ j : Fin B, r_j j
        = ∑ j : Fin B, (if hi : j.1 < B then r_j ⟨j.1, hi⟩ else 0) :=
            Finset.sum_congr rfl (fun j _ => by simp [j.2])
      _ = ∑ i ∈ Finset.range B, (if hi : i < B then r_j ⟨i, hi⟩ else 0) :=
            Fin.sum_univ_eq_sum_range (fun i => if hi : i < B then r_j ⟨i, hi⟩ else 0) B
      _ = cumR B := rfl
  let R_blk (j : Fin B) : Finset (Fin n') :=
    Finset.univ.filter (fun v : Fin n' => cumR j.1 ≤ v.1 ∧ v.1 < cumR j.1 + r_j j)
  have hRblk_card : ∀ j : Fin B, (R_blk j).card = r_j j := by
    intro j
    have hle : cumR j.1 + r_j j ≤ n' := by
      have : cumR (j.1 + 1) ≤ cumR B := hcumR_mono j.2
      rw [hcumR_succ, hcumR_B] at this; omega
    have hbij : (R_blk j).card = (Finset.univ : Finset (Fin (r_j j))).card := by
      refine Finset.card_bij (fun v hv => ⟨v.1 - cumR j.1, by
        have := (Finset.mem_filter.mp hv).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        have hval : v₁.1 - cumR j.1 = v₂.1 - cumR j.1 := by simpa using congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro i _
        have hi_lt : i.1 < r_j j := i.2
        refine ⟨⟨cumR j.1 + i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
        exact Fin.ext (by simp)
    simpa using hbij
  have hRblk_disj : ∀ {i j : Fin B}, i ≠ j → Disjoint (R_blk i) (R_blk j) := by
    intro i j hne
    rw [Finset.disjoint_left]; intro v hvi hvj
    have hi := (Finset.mem_filter.mp hvi).2
    have hj := (Finset.mem_filter.mp hvj).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : cumR (i.1 + 1) ≤ cumR j.1 := hcumR_mono hlt
      rw [hcumR_succ] at this; omega
    · have : cumR (j.1 + 1) ≤ cumR i.1 := hcumR_mono hgt
      rw [hcumR_succ] at this; omega
  have hRblk_union : Finset.univ.biUnion R_blk = canonR k_s n' := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, R_blk, canonR, Finset.mem_filter]
    constructor
    · rintro ⟨j, _, hvhi⟩
      have : cumR (j.1 + 1) ≤ cumR B := hcumR_mono j.2
      rw [hcumR_succ, hcumR_B] at this; omega
    · intro hv
      have hex : ∃ t : ℕ, v.1 < cumR t := ⟨B, by rw [hcumR_B]; exact hv⟩
      set t := Nat.find hex
      have ht_pos : 1 ≤ t := by
        by_contra h0; push Not at h0
        have ht0 : t = 0 := by omega
        have hs : v.1 < cumR t := Nat.find_spec hex
        rw [ht0] at hs; simp [cumR] at hs
      have ht_le_B : t ≤ B := Nat.find_min' hex (by rw [hcumR_B]; exact hv)
      let j : Fin B := ⟨t - 1, by omega⟩
      have hj_lo : cumR j.1 ≤ v.1 := by
        have hnot := Nat.find_min hex (by omega : t - 1 < t)
        dsimp only [j]; omega
      have hj_hi : v.1 < cumR j.1 + r_j j := by
        have h1 : cumR (j.1 + 1) = cumR j.1 + r_j j := hcumR_succ j
        have h2 : j.1 + 1 = t := by simp [j]; omega
        rw [← h1, h2]; exact Nat.find_spec hex
      exact ⟨j, hj_lo, hj_hi⟩
  -- Core combinatorial inequality in `ℕ`: summing over `m ∈ M_B_nat` and colorings of `Fin n' \ R`.
  let R := canonR k_s n'
  have hmem_R : ∀ {j : Fin B} {v : Fin n'}, v ∈ R_blk j → v ∈ R := fun {j v} hv => by
    dsimp only [R]; rw [← hRblk_union]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv⟩
  let V_rem := {v : Fin n' // v ∉ R}
  have hVrem_card : Fintype.card V_rem = n' - k_s := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, card_canonR hks_le]
  let GoodAll := Finset.univ.filter (fun f : Fin n' → Fin n' =>
    isRootedInForest R f ∧ forestHasHeightLe R f h)
  let GoodBlock (r m : ℕ) := Finset.univ.filter (fun f : Fin m → Fin m =>
    isRootedInForest (canonR r m) f ∧ forestHasHeightLe (canonR r m) f h)
  have hnat_ineq :
      ∑ m ∈ M_B_nat,
        (Finset.univ.filter (fun col : V_rem → Fin B =>
          ∀ j : Fin B, (Finset.univ.filter (fun v => col v = j)).card = m j - r_j j)).card *
          ∏ j : Fin B, (GoodBlock (r_j j) (m j)).card ≤ GoodAll.card := by
    -- For each `f ∈ GoodAll`, `blockOf f v` is the unique block `j` containing `(f^[h]) v.1`.
    let blockOf (f : Fin n' → Fin n') (v : V_rem) : Fin B :=
      if hf : f ∈ GoodAll then
        have hmem : (f^[h]) v.1 ∈ Finset.univ.biUnion R_blk := by
          rw [hRblk_union]; exact (Finset.mem_filter.mp hf).2.2 v.1
        Classical.choose (Finset.mem_biUnion.mp hmem)
      else ⟨0, by omega⟩
    have hblockOf_spec : ∀ f (hf : f ∈ GoodAll) (v : V_rem),
        (f^[h]) v.1 ∈ R_blk (blockOf f v) := by
      intro f hf v
      simp only [blockOf, dif_pos hf]
      have hmem : (f^[h]) v.1 ∈ Finset.univ.biUnion R_blk := by
        rw [hRblk_union]; exact (Finset.mem_filter.mp hf).2.2 v.1
      exact (Classical.choose_spec (Finset.mem_biUnion.mp hmem)).2
    -- For fixed `m ∈ M_B_nat` and `col : V_rem → Fin B` with fiber sizes `m j - r_j j`,
    -- `∏ j, (GoodBlock (r_j j) (m j)).card ≤ (GoodAll.filter (blockOf · = col)).card`.
    have hfib_le : ∀ m ∈ M_B_nat, ∀ (col : V_rem → Fin B),
        (∀ j : Fin B, (Finset.univ.filter (fun v => col v = j)).card = m j - r_j j) →
        ∏ j : Fin B, (GoodBlock (r_j j) (m j)).card ≤
          (GoodAll.filter (fun f => blockOf f = col)).card := by
      intro m hm col hcol
      have hm_props := hMB_nat_mem m hm
      let V_j (j : Fin B) : Finset (Fin n') :=
        R_blk j ∪ (Finset.univ.filter (fun v : V_rem => col v = j)).image Subtype.val
      have hVj_disj : ∀ {i j : Fin B}, i ≠ j → Disjoint (V_j i) (V_j j) := by
        intro i j hne
        rw [Finset.disjoint_left]; intro v hvi hvj
        rcases Finset.mem_union.mp hvi with h1 | h1 <;> rcases Finset.mem_union.mp hvj with h2 | h2
        · exact Finset.disjoint_left.mp (hRblk_disj hne) h1 h2
        · rcases Finset.mem_image.mp h2 with ⟨w, _, rfl⟩
          exact w.2 (hmem_R h1)
        · rcases Finset.mem_image.mp h1 with ⟨w, _, rfl⟩
          exact w.2 (hmem_R h2)
        · rcases Finset.mem_image.mp h1 with ⟨w₁, hw₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨w₂, hw₂, heq⟩
          have hw : w₁ = w₂ := Subtype.ext heq.symm
          subst hw
          exact hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
      have hVj_card : ∀ j : Fin B, (V_j j).card = m j := by
        intro j
        have hdisj : Disjoint (R_blk j) ((Finset.univ.filter (fun v : V_rem => col v = j)).image Subtype.val) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          rcases Finset.mem_image.mp hv2 with ⟨w, _, rfl⟩
          exact w.2 (hmem_R hv1)
        rw [Finset.card_union_of_disjoint hdisj, hRblk_card j,
          Finset.card_image_of_injective _ Subtype.val_injective, hcol j]
        have hr_le_m : r_j j ≤ m j := (hblock j (m j) (hm_props.2 j).1 (hm_props.2 j).2).2.1
        omega
      let SubF (j : Fin B) := Finset.univ.filter (fun g : {v : Fin n' // v ∈ V_j j} → {v : Fin n' // v ∈ V_j j} =>
        let Rj : Finset {v : Fin n' // v ∈ V_j j} := Finset.univ.filter (fun v => v.1 ∈ R_blk j)
        isRootedInForest Rj g ∧ forestHasHeightLe Rj g h)
      have hSubF_card : ∀ j : Fin B, (SubF j).card = (GoodBlock (r_j j) (m j)).card := by
        intro j
        let Rj : Finset {v : Fin n' // v ∈ V_j j} := Finset.univ.filter (fun v => v.1 ∈ R_blk j)
        have hRj_card : Rj.card = r_j j := by
          rw [← hRblk_card j]
          refine Finset.card_bij (fun v _ => v.1) (fun v hv => (Finset.mem_filter.mp hv).2)
            (fun _ _ _ _ heq => Subtype.ext heq) (fun v hv =>
              ⟨⟨v, Finset.mem_union_left _ hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
        have hVj_fcard : Fintype.card {v : Fin n' // v ∈ V_j j} = m j := by
          rw [Fintype.card_coe]; exact hVj_card j
        have heq := card_rootedInForest_eq_canon Rj (r_j j) (m j) hVj_fcard hRj_card (some h)
        have h1 : (SubF j).card = (Finset.univ.filter (fun f : {v : Fin n' // v ∈ V_j j} → {v : Fin n' // v ∈ V_j j} =>
            isRootedInForest Rj f ∧ forestHasHeightLeOpt Rj f (some h))).card := by
          refine Finset.card_bij (fun g _ => g) ?_ (fun _ _ _ _ h => h) ?_
          · intro g hg
            have hg' := (Finset.mem_filter.mp hg).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩
          · intro g hg
            have hg' := (Finset.mem_filter.mp hg).2
            exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩, rfl⟩
        have h2 : (Finset.univ.filter (fun g : Fin (m j) → Fin (m j) =>
            isRootedInForest (canonR (r_j j) (m j)) g ∧ forestHasHeightLeOpt (canonR (r_j j) (m j)) g (some h))).card =
            (GoodBlock (r_j j) (m j)).card := by
          refine Finset.card_bij (fun g _ => g) ?_ (fun _ _ _ _ h => h) ?_
          · intro g hg
            have hg' := (Finset.mem_filter.mp hg).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩
          · intro g hg
            have hg' := (Finset.mem_filter.mp hg).2
            exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩, rfl⟩
        exact h1.trans (heq.trans h2)
      rw [← Finset.prod_congr rfl (fun j _ => hSubF_card j), ← Fintype.card_piFinset]
      -- Inject `Fintype.piFinset SubF` into `GoodAll.filter (blockOf · = col)`.
      have hcov : ∀ v : Fin n', ∃ j : Fin B, v ∈ V_j j := by
        intro v
        by_cases hv : v ∈ R
        · dsimp only [R] at hv; rw [← hRblk_union] at hv
          rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
          exact ⟨j, Finset.mem_union_left _ hvj⟩
        · exact ⟨col ⟨v, hv⟩, Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)⟩
      let glue (G : (j : Fin B) → ({v : Fin n' // v ∈ V_j j} → {v : Fin n' // v ∈ V_j j})) : Fin n' → Fin n' :=
        fun v =>
          let j := Classical.choose (hcov v)
          (G j ⟨v, Classical.choose_spec (hcov v)⟩).1
      have hglue_eq : ∀ G (j : Fin B) (v : {x : Fin n' // x ∈ V_j j}),
          glue G v.1 = (G j v).1 := by
        intro G j ⟨v, hv⟩
        dsimp only [glue]
        have hjeq : Classical.choose (hcov v) = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hVj_disj hne) (Classical.choose_spec (hcov v)) hv
        subst hjeq; rfl
      have hglue_iter : ∀ G (j : Fin B) (t : ℕ) (v : {x : Fin n' // x ∈ V_j j}),
          ((glue G)^[t]) v.1 = (((G j)^[t]) v).1 := by
        intro G j t
        induction t with
        | zero => intro v; rfl
        | succ t ih =>
          intro v; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hglue_eq G j v, ih]
      refine Finset.card_le_card_of_injOn glue ?_ ?_
      · intro G hG
        rw [Finset.mem_coe, Fintype.mem_piFinset] at hG
        rw [Finset.mem_coe, Finset.mem_filter]
        have hGA : glue G ∈ GoodAll := by
          simp only [GoodAll, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨fun v hv => ?_, fun v => ?_⟩, fun v => ?_⟩
          · dsimp only [R] at hv; rw [← hRblk_union] at hv
            rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
            have hGj := (Finset.mem_filter.mp (hG j)).2.1.1 ⟨v, Finset.mem_union_left _ hvj⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩)
            rw [hglue_eq G j ⟨v, Finset.mem_union_left _ hvj⟩]
            exact congrArg Subtype.val hGj
          · obtain ⟨j, hvj⟩ := hcov v
            obtain ⟨t, ht⟩ := (Finset.mem_filter.mp (hG j)).2.1.2 ⟨v, hvj⟩
            refine ⟨t, ?_⟩
            rw [hglue_iter G j t ⟨v, hvj⟩]
            exact hmem_R (Finset.mem_filter.mp ht).2
          · obtain ⟨j, hvj⟩ := hcov v
            have hht := (Finset.mem_filter.mp (hG j)).2.2 ⟨v, hvj⟩
            rw [hglue_iter G j h ⟨v, hvj⟩]
            exact hmem_R (Finset.mem_filter.mp hht).2
        refine ⟨hGA, ?_⟩
        funext v
        have hvj : v.1 ∈ V_j (col v) := Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        have h1 := hblockOf_spec (glue G) hGA v
        have h2 : ((glue G)^[h]) v.1 ∈ R_blk (col v) := by
          rw [hglue_iter G (col v) h ⟨v.1, hvj⟩]
          exact (Finset.mem_filter.mp ((Finset.mem_filter.mp (hG (col v))).2.2 ⟨v.1, hvj⟩)).2
        by_contra hne
        exact Finset.disjoint_left.mp (hRblk_disj hne) h1 h2
      · intro G₁ _ G₂ _ heq
        funext j v
        exact Subtype.ext (by rw [← hglue_eq G₁ j v, ← hglue_eq G₂ j v, heq])
    -- Sum `hfib_le` over `m ∈ M_B_nat` and `col` with fiber sizes `m j - r_j j`.
    let Cols (m : Fin B → ℕ) := Finset.univ.filter (fun col : V_rem → Fin B =>
      ∀ j : Fin B, (Finset.univ.filter (fun v => col v = j)).card = m j - r_j j)
    calc ∑ m ∈ M_B_nat, (Cols m).card * ∏ j : Fin B, (GoodBlock (r_j j) (m j)).card
        = ∑ m ∈ M_B_nat, ∑ _col ∈ Cols m, ∏ j : Fin B, (GoodBlock (r_j j) (m j)).card := by
            refine Finset.sum_congr rfl (fun m _ => by rw [Finset.sum_const, smul_eq_mul])
      _ ≤ ∑ m ∈ M_B_nat, ∑ col ∈ Cols m, (GoodAll.filter (fun f => blockOf f = col)).card := by
            refine Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun col hcol =>
              hfib_le m hm col (Finset.mem_filter.mp hcol).2))
      _ = (M_B_nat.biUnion Cols |>.biUnion (fun col => GoodAll.filter (fun f => blockOf f = col))).card := by
            rw [Finset.card_biUnion, Finset.sum_biUnion]
            · intro m₁ hm₁ m₂ hm₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro col h1 h2
              apply hne; funext j
              have e1 := (Finset.mem_filter.mp h1).2 j
              have e2 := (Finset.mem_filter.mp h2).2 j
              have hr1 : r_j j ≤ m₁ j := (hblock j (m₁ j) ((hMB_nat_mem m₁ hm₁).2 j).1 ((hMB_nat_mem m₁ hm₁).2 j).2).2.1
              have hr2 : r_j j ≤ m₂ j := (hblock j (m₂ j) ((hMB_nat_mem m₂ hm₂).2 j).1 ((hMB_nat_mem m₂ hm₂).2 j).2).2.1
              omega
            · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro f h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ GoodAll.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
  -- Convert `hnat_ineq` to ℝ and combine with `stage3_goodForest_weight_eq` and `stage3_B_block_card_lower`.
  have hsum_real :
      ∑ m ∈ M_B_nat, ∏ j : Fin B,
        (((r_j j : ℝ) / (m j : ℝ)) * poisProb (m j : ℝ) (m j - r_j j) * forestHeightLeProb (r_j j) (m j) h) ≤
      ((k_s : ℝ) / (n' : ℝ)) * poisProb (n' : ℝ) (n' - k_s) * forestHeightLeProb k_s n' h := by
    rw [stage3_goodForest_weight_eq hks1 hks_le]
    have hterm_eq : ∀ m ∈ M_B_nat,
        (∏ j : Fin B,
          (((r_j j : ℝ) / (m j : ℝ)) * poisProb (m j : ℝ) (m j - r_j j) * forestHeightLeProb (r_j j) (m j) h)) =
        Real.exp (-(n' : ℝ)) / ((n' - k_s).factorial : ℝ) *
          (((Finset.univ.filter (fun col : V_rem → Fin B =>
            ∀ j : Fin B, (Finset.univ.filter (fun v => col v = j)).card = m j - r_j j)).card *
            ∏ j : Fin B, (GoodBlock (r_j j) (m j)).card : ℕ) : ℝ) := by
      intro m hm
      have hm_props := hMB_nat_mem m hm
      have hprod_rw : ∀ j : Fin B,
          ((r_j j : ℝ) / (m j : ℝ)) * poisProb (m j : ℝ) (m j - r_j j) * forestHeightLeProb (r_j j) (m j) h =
          Real.exp (-(m j : ℝ)) / ((m j - r_j j).factorial : ℝ) * ((GoodBlock (r_j j) (m j)).card : ℝ) := by
        intro j
        have hb := hblock j (m j) (hm_props.2 j).1 (hm_props.2 j).2
        exact stage3_goodForest_weight_eq hb.1 hb.2.1
      rw [Finset.prod_congr rfl (fun j _ => hprod_rw j), Finset.prod_mul_distrib,
        Finset.prod_div_distrib, ← Real.exp_sum]
      have hexp : ∑ j : Fin B, -(m j : ℝ) = -(n' : ℝ) := by
        rw [Finset.sum_neg_distrib, ← Nat.cast_sum, hm_props.1]
      rw [hexp]
      have hsizes_sum : ∑ j : Fin B, (m j - r_j j) = Fintype.card V_rem := by
        rw [hVrem_card]
        have hadd : ∑ j : Fin B, (m j - r_j j) + ∑ j : Fin B, r_j j = ∑ j : Fin B, m j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel
            (hblock j (m j) (hm_props.2 j).1 (hm_props.2 j).2).2.1)
        rw [hr_sum, hm_props.1] at hadd; omega
      have hcol_fac := card_colorings_mul_fact B (fun j => m j - r_j j) hsizes_sum
      rw [hVrem_card] at hcol_fac
      have hcol_facR : ((Finset.univ.filter (fun col : V_rem → Fin B =>
            ∀ j : Fin B, (Finset.univ.filter (fun v => col v = j)).card = m j - r_j j)).card : ℝ) *
          (∏ j : Fin B, ((m j - r_j j).factorial : ℝ)) = ((n' - k_s).factorial : ℝ) := by
        exact_mod_cast hcol_fac
      have hprod_pos : (0 : ℝ) < ∏ j : Fin B, ((m j - r_j j).factorial : ℝ) :=
        Finset.prod_pos (fun j _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      have hfac_pos : (0 : ℝ) < ((n' - k_s).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      push_cast
      have hdiv : ((Finset.univ.filter (fun col : V_rem → Fin B =>
            ∀ j : Fin B, (Finset.univ.filter (fun v => col v = j)).card = m j - r_j j)).card : ℝ) /
          ((n' - k_s).factorial : ℝ) =
          1 / ∏ j : Fin B, ((m j - r_j j).factorial : ℝ) := by
        rw [div_eq_div_iff hfac_pos.ne' hprod_pos.ne', one_mul]; exact hcol_facR
      calc Real.exp (-(n' : ℝ)) / (∏ j : Fin B, ((m j - r_j j).factorial : ℝ)) *
            ∏ j : Fin B, ((GoodBlock (r_j j) (m j)).card : ℝ)
          = Real.exp (-(n' : ℝ)) * (1 / ∏ j : Fin B, ((m j - r_j j).factorial : ℝ)) *
              ∏ j : Fin B, ((GoodBlock (r_j j) (m j)).card : ℝ) := by ring
        _ = Real.exp (-(n' : ℝ)) *
              (((Finset.univ.filter (fun col : V_rem → Fin B =>
                ∀ j : Fin B, (Finset.univ.filter (fun v => col v = j)).card = m j - r_j j)).card : ℝ) /
              ((n' - k_s).factorial : ℝ)) *
              ∏ j : Fin B, ((GoodBlock (r_j j) (m j)).card : ℝ) := by rw [hdiv]
        _ = Real.exp (-(n' : ℝ)) / ((n' - k_s).factorial : ℝ) *
              (((Finset.univ.filter (fun col : V_rem → Fin B =>
                ∀ j : Fin B, (Finset.univ.filter (fun v => col v = j)).card = m j - r_j j)).card : ℝ) *
              ∏ j : Fin B, ((GoodBlock (r_j j) (m j)).card : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hnat_ineq
  have hcard_lb := stage3_B_block_card_lower B n' Δ hB hΔ1 hΔB
  have hterm_ge : ∀ m ∈ M_B_nat,
      F_lb ^ B ≤ ∏ j : Fin B,
        (((r_j j : ℝ) / (m j : ℝ)) * poisProb (m j : ℝ) (m j - r_j j) * forestHeightLeProb (r_j j) (m j) h) := by
    intro m hm
    have hm_props := hMB_nat_mem m hm
    calc F_lb ^ B = ∏ _j : Fin B, F_lb := by simp
      _ ≤ ∏ j : Fin B,
            (((r_j j : ℝ) / (m j : ℝ)) * poisProb (m j : ℝ) (m j - r_j j) * forestHeightLeProb (r_j j) (m j) h) := by
          gcongr with j _
          exact (hblock j (m j) (hm_props.2 j).1 (hm_props.2 j).2).2.2
  calc ((2 * Δ + 1 : ℕ) : ℝ) ^ (B - 1) / (4 * Real.sqrt (B : ℝ)) * F_lb ^ B
      ≤ (M_B.card : ℝ) * F_lb ^ B :=
        mul_le_mul_of_nonneg_right hcard_lb (pow_nonneg hFlb_nn B)
    _ = (M_B_nat.card : ℝ) * F_lb ^ B := by rw [hMB_nat_card]
    _ = ∑ _m ∈ M_B_nat, F_lb ^ B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ M_B_nat, ∏ j : Fin B,
          (((r_j j : ℝ) / (m j : ℝ)) * poisProb (m j : ℝ) (m j - r_j j) * forestHeightLeProb (r_j j) (m j) h) :=
        Finset.sum_le_sum hterm_ge
    _ ≤ ((k_s : ℝ) / (n' : ℝ)) * poisProb (n' : ℝ) (n' - k_s) * forestHeightLeProb k_s n' h := hsum_real

set_option maxHeartbeats 1600000 in
/-- Stage-3 small-`ε` concrete bound from `stage3_B_block_decomp_lower`, `stage3_forestHeightLeProb_lower`,
and `poisProb_lower`. -/
lemma stage3_small_eps_block_bound {ε x : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hx0 : 0 < x) (hx : x ≤ (ε / 200) ^ 7)
    {k_s n' h : ℕ} (hh : 1 ≤ h)
    (hks2_lo : (50 / 100 : ℝ) * ε / x ^ 2 ≤ (k_s : ℝ) ^ 2 / (n' : ℝ))
    (hks2_hi : (k_s : ℝ) ^ 2 / (n' : ℝ) ≤ (70 / 100 : ℝ) * ε / x ^ 2)
    (hkh_lo : (52 / 10 : ℝ) ≤ (k_s : ℝ) * (h : ℝ) / (n' : ℝ))
    (hks_B : 10000 ≤ k_s / Nat.floor ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ))))
    (hm0_100r : 100 * (k_s / Nat.floor ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ))) + 1) ≤
      n' / Nat.floor ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ))))
    (hΔB : Nat.floor ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ))) - 1 ≤
      Nat.floor ((4 / 100 : ℝ) * ((n' / Nat.floor ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ))) : ℕ) : ℝ))) :
    ((1 / (10 * (n' : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))) *
        Real.exp (-(69 / 100 : ℝ) * ε / x ^ 2) ≤
      ((k_s : ℝ) / (n' : ℝ)) * poisProb (n' : ℝ) (n' - k_s) * forestHeightLeProb k_s n' h := by
  set B : ℕ := Nat.floor ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)))
  set m₀' : ℕ := n' / B
  set Δ : ℕ := Nat.floor ((4 / 100 : ℝ) * (m₀' : ℝ))
  have hx2_le : x ^ 2 ≤ ε ^ 2 / (200 : ℝ) ^ 14 := by
    have h1 : x ≤ ε / (200 : ℝ) ^ 7 := by
      have he7 : ε ^ 7 ≤ ε := by
        calc ε ^ 7 ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
          _ = ε := pow_one _
      calc x ≤ (ε / 200) ^ 7 := hx
        _ = ε ^ 7 / (200 : ℝ) ^ 7 := div_pow _ _ _
        _ ≤ ε / (200 : ℝ) ^ 7 := div_le_div_of_nonneg_right he7 (by positivity)
    have h2 := pow_le_pow_left₀ hx0.le h1 2
    rw [div_pow] at h2
    simpa [show ((200 : ℝ) ^ 7) ^ 2 = (200 : ℝ) ^ 14 by ring] using h2
  have heps_x2_ge : (10 : ℝ) ^ 20 ≤ ε / x ^ 2 := by
    rw [le_div_iff₀ (pow_pos hx0 2)]
    have h1 : (10 : ℝ) ^ 20 * (ε ^ 2 / (200 : ℝ) ^ 14) ≤ ε := by
      have : (10 : ℝ) ^ 20 / (200 : ℝ) ^ 14 ≤ 1 := by norm_num
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [show (10 : ℝ) ^ 20 * (ε ^ 2 / (200 : ℝ) ^ 14) = ((10 : ℝ) ^ 20 / (200 : ℝ) ^ 14) * ε ^ 2 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hx2_le (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 20)]
  have hks2_n'_ge : (50 / 100 : ℝ) * (10 : ℝ) ^ 20 ≤ (k_s : ℝ) ^ 2 / (n' : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left heps_x2_ge (by norm_num : (0 : ℝ) ≤ 50 / 100)
    have h2 : (50 / 100 : ℝ) * (ε / x ^ 2) = (50 / 100 : ℝ) * ε / x ^ 2 := by ring
    linarith only [h1, h2, hks2_lo]
  have hB_real_lo : (10 : ℝ) ^ 15 ≤ (k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)) := by
    rw [show (k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)) = ((k_s : ℝ) ^ 2 / (n' : ℝ)) / (703 / 100) by ring]
    linarith
  have hB_ge_1000 : 1000 ≤ B := by
    apply Nat.le_floor; push_cast; linarith
  have hB_ge2 : 2 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB_le : (B : ℝ) ≤ (k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)) :=
    Nat.floor_le (by positivity)
  have hB_ge_sub : (k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)) - 1 ≤ (B : ℝ) :=
    le_of_lt (Nat.sub_one_lt_floor _)
  have hB_ge_999 : (999 / 1000 : ℝ) * ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ))) ≤ (B : ℝ) := by
    linarith
  have hB_ge_8 : (50 / 100 : ℝ) * ε / (8 * x ^ 2) ≤ (B : ℝ) := by
    have h1 : (k_s : ℝ) ^ 2 / (8 * (n' : ℝ)) ≤ (B : ℝ) := by
      have : (k_s : ℝ) ^ 2 / (8 * (n' : ℝ)) = (703 / 800 : ℝ) * ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ))) := by ring
      linarith
    have h2 : (50 / 100 : ℝ) * ε / (8 * x ^ 2) ≤ (k_s : ℝ) ^ 2 / (8 * (n' : ℝ)) := by
      rw [show (50 / 100 : ℝ) * ε / (8 * x ^ 2) = ((50 / 100 : ℝ) * ε / x ^ 2) / 8 by ring,
          show (k_s : ℝ) ^ 2 / (8 * (n' : ℝ)) = ((k_s : ℝ) ^ 2 / (n' : ℝ)) / 8 by ring]
      linarith
    linarith
  have hm0_ge : 1000000 ≤ m₀' := by omega
  have hm0_pos : (0 : ℝ) < (m₀' : ℝ) := by positivity
  have hn'_pos_nat : 1 ≤ n' := by
    have : B * m₀' ≤ n' := Nat.mul_div_le n' B
    nlinarith
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'_pos_nat
  have hks1 : 1 ≤ k_s := by
    have : B * (k_s / B) ≤ k_s := Nat.mul_div_le k_s B
    nlinarith
  have hks_le_n' : k_s ≤ n' := by
    have h1 : k_s < B * (k_s / B + 1) := by
      have := Nat.lt_div_mul_add (by omega : 0 < B) (a := k_s); linarith
    have h2 : B * m₀' ≤ n' := Nat.mul_div_le n' B
    nlinarith
  have hΔ1 : 1 ≤ Δ := by
    apply Nat.le_floor; push_cast
    have : (1000000 : ℝ) ≤ (m₀' : ℝ) := by exact_mod_cast hm0_ge
    linarith
  have hΔ_le : (Δ : ℝ) ≤ (4 / 100 : ℝ) * (m₀' : ℝ) := Nat.floor_le (by positivity)
  have h2Δ_lt : 2 * Δ < m₀' := by
    have h1 : (2 * Δ : ℝ) ≤ (8 / 100 : ℝ) * (m₀' : ℝ) := by push_cast; linarith
    have h2 : (2 * Δ : ℝ) < (m₀' : ℝ) := by linarith
    exact_mod_cast h2
  have h2Δ1_ge : (79 / 1000 : ℝ) * (m₀' : ℝ) ≤ ((2 * Δ + 1 : ℕ) : ℝ) := by
    have h1 : (4 / 100 : ℝ) * (m₀' : ℝ) - 1 < (Δ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (1000000 : ℝ) ≤ (m₀' : ℝ) := by exact_mod_cast hm0_ge
    push_cast; linarith
  have hm0_le_nB : (m₀' : ℝ) ≤ (n' : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ hB_pos]
    have : m₀' * B ≤ n' := by rw [mul_comm]; exact Nat.mul_div_le n' B
    exact_mod_cast this
  have hm0_ge_999 : (999 / 1000 : ℝ) * ((n' : ℝ) / (B : ℝ)) ≤ (m₀' : ℝ) := by
    have hlt : n' < B * m₀' + B := by
      have h := Nat.lt_div_mul_add (by omega : 0 < B) (a := n')
      rw [mul_comm] at h; exact h
    have hltR : (n' : ℝ) < (B : ℝ) * (m₀' : ℝ) + (B : ℝ) := by exact_mod_cast hlt
    have h1 : (n' : ℝ) / (B : ℝ) - 1 ≤ (m₀' : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hB_pos]; linarith
    have h2 : (1000000 : ℝ) ≤ (m₀' : ℝ) := by exact_mod_cast hm0_ge
    linarith
  have hks_B_ge : (10000 : ℝ) ≤ ((k_s / B : ℕ) : ℝ) := by exact_mod_cast hks_B
  have hks_div_B : (k_s : ℝ) / (B : ℝ) - 1 ≤ ((k_s / B : ℕ) : ℝ) := by
    have hlt : k_s < B * (k_s / B) + B := by
      have := Nat.lt_div_mul_add (by omega : 0 < B) (a := k_s); linarith
    have hltR : (k_s : ℝ) < (B : ℝ) * ((k_s / B : ℕ) : ℝ) + (B : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hB_pos]; linarith
  have hks_div_B_le : ((k_s / B : ℕ) : ℝ) ≤ (k_s : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ hB_pos]
    have : (k_s / B) * B ≤ k_s := by rw [mul_comm]; exact Nat.mul_div_le k_s B
    exact_mod_cast this
  have hksB_ge_10k : (10000 : ℝ) ≤ (k_s : ℝ) / (B : ℝ) := le_trans hks_B_ge hks_div_B_le
  -- Define uniform per-block lower bound `F_lb`.
  set F_lb : ℝ :=
    ((9999 / 10000 : ℝ) * (k_s : ℝ) / ((B : ℝ) * (108 / 100 : ℝ) * (m₀' : ℝ))) *
    ((999 / 1000 : ℝ) / ((27 / 10 : ℝ) * Real.sqrt (m₀' : ℝ))) *
    (79 / 100 : ℝ) *
    Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ)))
  have hFlb_nn : 0 ≤ F_lb := by positivity
  -- Verify `hblock` for every `j : Fin B` and `m_j ∈ [m₀' - 2 Δ, m₀' + 2 Δ]`.
  have hblock : ∀ (j : Fin B) (m_j : ℕ),
      let r_j := k_s / B + if j.1 < k_s % B then 1 else 0
      m₀' - 2 * Δ ≤ m_j → m_j ≤ m₀' + 2 * Δ →
      1 ≤ r_j ∧ r_j ≤ m_j ∧
      F_lb ≤ ((r_j : ℝ) / (m_j : ℝ)) * poisProb (m_j : ℝ) (m_j - r_j) * forestHeightLeProb r_j m_j h := by
    intro j m_j r_j hm_lo hm_hi
    have hrj_ge_10k : 10000 ≤ r_j := by dsimp only [r_j]; omega
    have hrj_ge200 : 200 ≤ r_j := by omega
    have hrj_pos : 1 ≤ r_j := by omega
    have hrj_le_succ : r_j ≤ k_s / B + 1 := by dsimp only [r_j]; split_ifs <;> omega
    have hrj_loR : (9999 / 10000 : ℝ) * ((k_s : ℝ) / (B : ℝ)) ≤ (r_j : ℝ) := by
      have h1 : ((k_s / B : ℕ) : ℝ) ≤ (r_j : ℝ) := by exact_mod_cast (show k_s / B ≤ r_j by dsimp only [r_j]; omega)
      linarith
    have hrj_hiR : (r_j : ℝ) ≤ (10001 / 10000 : ℝ) * ((k_s : ℝ) / (B : ℝ)) := by
      have h1 : (r_j : ℝ) ≤ ((k_s / B : ℕ) : ℝ) + 1 := by exact_mod_cast hrj_le_succ
      linarith
    have hmj_loR : (92 / 100 : ℝ) * (m₀' : ℝ) ≤ (m_j : ℝ) := by
      have h1 : (m₀' : ℝ) - 2 * (Δ : ℝ) ≤ (m_j : ℝ) := by
        have : m₀' ≤ m_j + 2 * Δ := by omega
        have : (m₀' : ℝ) ≤ (m_j : ℝ) + 2 * (Δ : ℝ) := by exact_mod_cast this
        linarith
      linarith
    have hmj_hiR : (m_j : ℝ) ≤ (108 / 100 : ℝ) * (m₀' : ℝ) := by
      have h1 : (m_j : ℝ) ≤ (m₀' : ℝ) + 2 * (Δ : ℝ) := by exact_mod_cast hm_hi
      linarith
    have hmj_pos : (0 : ℝ) < (m_j : ℝ) := by linarith
    have hmj_10k : 10000 ≤ m_j := by
      have : (10000 : ℝ) ≤ (m_j : ℝ) := by
        have : (1000000 : ℝ) ≤ (m₀' : ℝ) := by exact_mod_cast hm0_ge
        linarith
      exact_mod_cast this
    have hmj_50r : 50 * r_j ≤ m_j := by
      have h1 : 100 * r_j ≤ m₀' := by omega
      have h1R : (100 : ℝ) * (r_j : ℝ) ≤ (m₀' : ℝ) := by exact_mod_cast h1
      have h2R : (50 : ℝ) * (r_j : ℝ) ≤ (m_j : ℝ) := by linarith
      exact_mod_cast h2R
    have hrj_le_mj : r_j ≤ m_j := by omega
    -- Check `r_j / √m_j ≥ 251 / 100`.
    have hks2_Bn'_ge : (703 / 100 : ℝ) ≤ (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hB_pos hn'_pos)]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (703 / 100 : ℝ) * (n' : ℝ))).mp hB_le
      linarith
    have hks2_Bn'_le : (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ)) ≤ (704 / 100 : ℝ) := by
      rw [div_le_iff₀ (mul_pos hB_pos hn'_pos)]
      have h1 := mul_le_mul_of_nonneg_right hB_ge_999 (by positivity : (0 : ℝ) ≤ (703 / 100 : ℝ) * (n' : ℝ))
      have h2 : (999 / 1000 : ℝ) * ((k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ))) * ((703 / 100 : ℝ) * (n' : ℝ)) =
          (999 / 1000 : ℝ) * (k_s : ℝ) ^ 2 := by field_simp [hn'_pos.ne']
      rw [h2] at h1
      nlinarith
    have hρj : (251 / 100 : ℝ) ≤ (r_j : ℝ) / Real.sqrt (m_j : ℝ) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hmj_pos)]
      have hsq : ((251 / 100 : ℝ) * Real.sqrt (m_j : ℝ)) ^ 2 ≤ (r_j : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hmj_pos.le]
        have h1 : (m_j : ℝ) ≤ (108 / 100 : ℝ) * ((n' : ℝ) / (B : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hm0_le_nB (by norm_num : (0 : ℝ) ≤ 108 / 100)]
        have h2 : ((9999 / 10000 : ℝ) * ((k_s : ℝ) / (B : ℝ))) ^ 2 ≤ (r_j : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hrj_loR 2
        have h3 : (251 / 100 : ℝ) ^ 2 * ((108 / 100 : ℝ) * ((n' : ℝ) / (B : ℝ))) ≤
            ((9999 / 10000 : ℝ) * ((k_s : ℝ) / (B : ℝ))) ^ 2 := by
          have h4 : (703 / 100 : ℝ) * ((n' : ℝ) / (B : ℝ)) ≤ ((k_s : ℝ) / (B : ℝ)) ^ 2 := by
            rw [div_pow, le_div_iff₀ (pow_pos hB_pos 2)]
            have := (le_div_iff₀ (mul_pos hB_pos hn'_pos)).mp hks2_Bn'_ge
            have hrew : (703 / 100 : ℝ) * ((n' : ℝ) / (B : ℝ)) * (B : ℝ) ^ 2 =
                (703 / 100 : ℝ) * ((B : ℝ) * (n' : ℝ)) := by field_simp [hB_pos.ne']
            linarith
          rw [mul_pow]
          nlinarith [show (0 : ℝ) ≤ (n' : ℝ) / (B : ℝ) by positivity]
        nlinarith
      nlinarith [show 0 ≤ (r_j : ℝ) by positivity, show 0 ≤ (251 / 100 : ℝ) * Real.sqrt (m_j : ℝ) by positivity]
    -- Bound `forestHeightLeProb r_j m_j h ≥ 79 / 100` via `stage3_forestHeightLeProb_lower`.
    have hfh_ge : (79 / 100 : ℝ) ≤ forestHeightLeProb r_j m_j h := by
      have hsurv := stage3_forestHeightLeProb_lower hrj_ge200 hmj_50r hmj_10k hρj hh
      have hr2_m_le : (r_j : ℝ) ^ 2 / (m_j : ℝ) ≤ 77 / 10 := by
        rw [div_le_iff₀ hmj_pos]
        have h1 : (r_j : ℝ) ^ 2 ≤ ((10001 / 10000 : ℝ) * ((k_s : ℝ) / (B : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hrj_hiR 2
        have h2 : (919 / 1000 : ℝ) * ((n' : ℝ) / (B : ℝ)) ≤ (m_j : ℝ) := by
          have := mul_le_mul_of_nonneg_left hm0_ge_999 (by norm_num : (0 : ℝ) ≤ 92 / 100)
          linarith [show (92 / 100 : ℝ) * ((999 / 1000 : ℝ) * ((n' : ℝ) / (B : ℝ))) =
            (91908 / 100000 : ℝ) * ((n' : ℝ) / (B : ℝ)) by ring,
            show (0 : ℝ) ≤ (n' : ℝ) / (B : ℝ) by positivity]
        have h3 : ((k_s : ℝ) / (B : ℝ)) ^ 2 ≤ (704 / 100 : ℝ) * ((n' : ℝ) / (B : ℝ)) := by
          rw [div_pow, div_le_iff₀ (pow_pos hB_pos 2)]
          have := (div_le_iff₀ (mul_pos hB_pos hn'_pos)).mp hks2_Bn'_le
          have hrew : (704 / 100 : ℝ) * ((n' : ℝ) / (B : ℝ)) * (B : ℝ) ^ 2 =
              (704 / 100 : ℝ) * ((B : ℝ) * (n' : ℝ)) := by field_simp [hB_pos.ne']
          linarith
        rw [mul_pow] at h1
        nlinarith [show (0 : ℝ) ≤ (n' : ℝ) / (B : ℝ) by positivity]
      have hrh_m_ge : (48 / 10 : ℝ) ≤ (r_j : ℝ) * (h : ℝ) / (m_j : ℝ) := by
        rw [le_div_iff₀ hmj_pos]
        have h1 : (m_j : ℝ) ≤ (108 / 100 : ℝ) * ((n' : ℝ) / (B : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hm0_le_nB (by norm_num : (0 : ℝ) ≤ 108 / 100)]
        have h2 : (52 / 10 : ℝ) * ((n' : ℝ) / (B : ℝ)) ≤ ((k_s : ℝ) / (B : ℝ)) * (h : ℝ) := by
          have := (le_div_iff₀ hn'_pos).mp hkh_lo
          have hdiv := div_le_div_of_nonneg_right this hB_pos.le
          have hrew1 : (52 / 10 : ℝ) * (n' : ℝ) / (B : ℝ) = (52 / 10 : ℝ) * ((n' : ℝ) / (B : ℝ)) := by ring
          have hrew2 : (k_s : ℝ) * (h : ℝ) / (B : ℝ) = ((k_s : ℝ) / (B : ℝ)) * (h : ℝ) := by ring
          linarith
        have h3 : (9999 / 10000 : ℝ) * (((k_s : ℝ) / (B : ℝ)) * (h : ℝ)) ≤ (r_j : ℝ) * (h : ℝ) := by
          have := mul_le_mul_of_nonneg_right hrj_loR (Nat.cast_nonneg h)
          linarith
        nlinarith [show (0 : ℝ) ≤ (n' : ℝ) / (B : ℝ) by positivity]
      have hexp48 : (117 : ℝ) ≤ Real.exp ((r_j : ℝ) * (h : ℝ) / (m_j : ℝ)) - 1 := by
        have h1 : Real.exp (48 / 10 : ℝ) ≤ Real.exp ((r_j : ℝ) * (h : ℝ) / (m_j : ℝ)) :=
          Real.exp_le_exp.mpr hrh_m_ge
        have h2 : (118 : ℝ) ≤ Real.exp (48 / 10 : ℝ) := by
          have he5 : (2718 / 1000 : ℝ) ^ 5 ≤ Real.exp 5 := by
            rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 5
          have hm02 : (8 / 10 : ℝ) ≤ Real.exp (-(2 / 10 : ℝ)) := by
            linarith only [Real.add_one_le_exp (-(2 / 10 : ℝ))]
          have hmul : Real.exp 5 * Real.exp (-(2 / 10 : ℝ)) = Real.exp (48 / 10 : ℝ) := by
            rw [← Real.exp_add]; congr 1; norm_num
          have hprod := mul_le_mul he5 hm02 (by norm_num) (Real.exp_pos 5).le
          have hnum : (118 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 5 * (8 / 10 : ℝ) := by norm_num
          linarith only [hprod, hmul, hnum]
        linarith only [h1, h2]
      have hdiv_le : (316 / 100 : ℝ) * ((r_j : ℝ) ^ 2 / (m_j : ℝ)) /
          (Real.exp ((r_j : ℝ) * (h : ℝ) / (m_j : ℝ)) - 1) ≤ 21 / 100 := by
        rw [div_le_iff₀ (by linarith only [hexp48])]
        nlinarith only [hr2_m_le, hexp48]
      linarith only [hsurv, hdiv_le]
    -- Bound `poisProb (m_j) (m_j - r_j)` via `poisProb_lower`.
    have hq_ge1 : 1 ≤ m_j - r_j := by omega
    have hq_ge_090 : (90 / 100 : ℝ) * (m₀' : ℝ) ≤ ((m_j - r_j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hrj_le_mj]
      have h1 : 100 * r_j ≤ m₀' := by omega
      have h1R : (100 : ℝ) * (r_j : ℝ) ≤ (m₀' : ℝ) := by exact_mod_cast h1
      linarith
    have hq_pos : (0 : ℝ) < ((m_j - r_j : ℕ) : ℝ) := by linarith
    have hpois_ge : ((999 / 1000 : ℝ) / ((27 / 10 : ℝ) * Real.sqrt (m₀' : ℝ))) *
        Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ))) ≤
        poisProb (m_j : ℝ) (m_j - r_j) := by
      have hpl := poisProb_lower hmj_pos hq_ge1
      have hst_ge : (999 / 1000 : ℝ) ≤ Real.exp (-1 / (12 * ((m_j - r_j : ℕ) : ℝ))) := by
        have h1 : (900000 : ℝ) ≤ ((m_j - r_j : ℕ) : ℝ) := by
          have : (1000000 : ℝ) ≤ (m₀' : ℝ) := by exact_mod_cast hm0_ge
          linarith
        have h2 : -(1 / 1000 : ℝ) ≤ -1 / (12 * ((m_j - r_j : ℕ) : ℝ)) := by
          rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith
        linarith [Real.add_one_le_exp (-1 / (12 * ((m_j - r_j : ℕ) : ℝ)))]
      have hsq_le : Real.sqrt (2 * Real.pi * ((m_j - r_j : ℕ) : ℝ)) ≤ (27 / 10 : ℝ) * Real.sqrt (m₀' : ℝ) := by
        have h1 : 2 * Real.pi * ((m_j - r_j : ℕ) : ℝ) ≤ (27 / 10 : ℝ) ^ 2 * (m₀' : ℝ) := by
          have hq_le : ((m_j - r_j : ℕ) : ℝ) ≤ (m_j : ℝ) := by exact_mod_cast Nat.sub_le m_j r_j
          have hpi : Real.pi < 3.15 := Real.pi_lt_d2
          nlinarith only [hmj_hiR, hq_le, hpi, hm0_pos, hq_pos]
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (sq_nonneg (27 / 10 : ℝ)), Real.sqrt_sq (by norm_num)] at h2
        exact h2
      have hphi_le : (m_j : ℝ) * phi (((m_j - r_j : ℕ) : ℝ) / (m_j : ℝ)) ≤
          (56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ)) := by
        have hrat_le1 : ((m_j - r_j : ℕ) : ℝ) / (m_j : ℝ) ≤ 1 := by
          rw [div_le_one hmj_pos]; exact_mod_cast Nat.sub_le m_j r_j
        have hphi := phi_le_sq_div_two_mul_of_le_one (div_pos hq_pos hmj_pos) hrat_le1
        have hmul := mul_le_mul_of_nonneg_left hphi hmj_pos.le
        have hsimp : (m_j : ℝ) * ((((m_j - r_j : ℕ) : ℝ) / (m_j : ℝ) - 1) ^ 2 /
            (2 * (((m_j - r_j : ℕ) : ℝ) / (m_j : ℝ)))) =
            (r_j : ℝ) ^ 2 / (2 * ((m_j - r_j : ℕ) : ℝ)) := by
          have hsub : ((m_j - r_j : ℕ) : ℝ) / (m_j : ℝ) - 1 = -(r_j : ℝ) / (m_j : ℝ) := by
            rw [Nat.cast_sub hrj_le_mj]; field_simp [hmj_pos.ne']; ring
          rw [hsub]
          field_simp [hmj_pos.ne', hq_pos.ne']
        rw [hsimp] at hmul
        refine le_trans hmul ?_
        have hq_ge_nB : (899 / 1000 : ℝ) * ((n' : ℝ) / (B : ℝ)) ≤ ((m_j - r_j : ℕ) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hm0_ge_999 (by norm_num : (0 : ℝ) ≤ 90 / 100)
          have h2 : (90 / 100 : ℝ) * ((999 / 1000 : ℝ) * ((n' : ℝ) / (B : ℝ))) =
              (8991 / 10000 : ℝ) * ((n' : ℝ) / (B : ℝ)) := by ring
          have h3 : (0 : ℝ) ≤ (n' : ℝ) / (B : ℝ) := div_nonneg hn'_pos.le hB_pos.le
          linarith only [h1, h2, h3, hq_ge_090]
        have hr_sq : (r_j : ℝ) ^ 2 ≤ ((10001 / 10000 : ℝ) * ((k_s : ℝ) / (B : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hrj_hiR 2
        rw [div_le_iff₀ (by positivity)]
        have hrew : (56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ)) * (2 * ((m_j - r_j : ℕ) : ℝ)) =
            (56 / 100 : ℝ) * ((k_s : ℝ) / (B : ℝ)) ^ 2 * (2 * ((m_j - r_j : ℕ) : ℝ) / ((n' : ℝ) / (B : ℝ))) := by
          field_simp [hB_pos.ne', hn'_pos.ne']
        rw [hrew]
        have hrat : (2 * (899 / 1000 : ℝ)) ≤ 2 * ((m_j - r_j : ℕ) : ℝ) / ((n' : ℝ) / (B : ℝ)) := by
          rw [le_div_iff₀ (div_pos hn'_pos hB_pos)]; linarith only [hq_ge_nB]
        rw [mul_pow] at hr_sq
        nlinarith only [hr_sq, hrat, sq_nonneg ((k_s : ℝ) / (B : ℝ))]
      have hexp_ge : Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ))) ≤
          Real.exp (-(m_j : ℝ) * phi (((m_j - r_j : ℕ) : ℝ) / (m_j : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hneg : -(m_j : ℝ) * phi (((m_j - r_j : ℕ) : ℝ) / (m_j : ℝ)) =
            -((m_j : ℝ) * phi (((m_j - r_j : ℕ) : ℝ) / (m_j : ℝ))) := by ring
        have hneg2 : -(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ)) =
            -((56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ))) := by ring
        linarith only [hphi_le, hneg, hneg2]
      refine le_trans ?_ hpl
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hst_ge hexp_ge (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.sqrt_pos.mpr (by positivity)) hsq_le
    have hrm_ge : (9999 / 10000 : ℝ) * (k_s : ℝ) / ((B : ℝ) * (108 / 100 : ℝ) * (m₀' : ℝ)) ≤ (r_j : ℝ) / (m_j : ℝ) := by
      rw [show (9999 / 10000 : ℝ) * (k_s : ℝ) / ((B : ℝ) * (108 / 100 : ℝ) * (m₀' : ℝ)) =
          ((9999 / 10000 : ℝ) * ((k_s : ℝ) / (B : ℝ))) / ((108 / 100 : ℝ) * (m₀' : ℝ)) by ring]
      exact div_le_div₀ (by positivity) hrj_loR hmj_pos hmj_hiR
    refine ⟨hrj_pos, hrj_le_mj, ?_⟩
    dsimp only [F_lb]
    have h1 : ((9999 / 10000 : ℝ) * (k_s : ℝ) / ((B : ℝ) * (108 / 100 : ℝ) * (m₀' : ℝ))) *
        (((999 / 1000 : ℝ) / ((27 / 10 : ℝ) * Real.sqrt (m₀' : ℝ))) *
          Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ)))) ≤
        ((r_j : ℝ) / (m_j : ℝ)) * poisProb (m_j : ℝ) (m_j - r_j) :=
      mul_le_mul hrm_ge hpois_ge (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hfh_ge (by norm_num)
      (mul_nonneg (by positivity) (poisProb_nonneg hmj_pos.le _))
    linarith [show ((9999 / 10000 : ℝ) * (k_s : ℝ) / ((B : ℝ) * (108 / 100 : ℝ) * (m₀' : ℝ))) *
        ((999 / 1000 : ℝ) / ((27 / 10 : ℝ) * Real.sqrt (m₀' : ℝ))) * (79 / 100 : ℝ) *
        Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ))) =
      ((9999 / 10000 : ℝ) * (k_s : ℝ) / ((B : ℝ) * (108 / 100 : ℝ) * (m₀' : ℝ))) *
        (((999 / 1000 : ℝ) / ((27 / 10 : ℝ) * Real.sqrt (m₀' : ℝ))) *
          Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ)))) * (79 / 100 : ℝ) by ring]
  -- Apply `stage3_B_block_decomp_lower` and simplify the product of `B` blocks.
  have hdecomp := stage3_B_block_decomp_lower hB_ge2 hks1 hks_le_n' hh hΔ1 hΔB h2Δ_lt hFlb_nn hblock
  refine le_trans ?_ hdecomp
  -- Factor `F_lb ^ B` into per-block base `≥ exp(-2.90)` and Poisson exponent.
  set base : ℝ :=
    ((79 / 1000 : ℝ) * (9999 / 10000 : ℝ) * (999 / 1000 : ℝ) * (79 / 100 : ℝ) /
      ((108 / 100 : ℝ) * (27 / 10 : ℝ))) * ((k_s : ℝ) / ((B : ℝ) * Real.sqrt (m₀' : ℝ)))
  have hbase_ge : Real.exp (-(290 / 100 : ℝ)) ≤ base := by
    have hks_sq : (265 / 100 : ℝ) ≤ (k_s : ℝ) / ((B : ℝ) * Real.sqrt (m₀' : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : ((265 / 100 : ℝ) * ((B : ℝ) * Real.sqrt (m₀' : ℝ))) ^ 2 ≤ (k_s : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hm0_pos.le]
        have h1 : (B : ℝ) ^ 2 * (m₀' : ℝ) ≤ (B : ℝ) * (n' : ℝ) := by
          have := mul_le_mul_of_nonneg_left hm0_le_nB (pow_nonneg hB_pos.le 2)
          have hrew : (B : ℝ) ^ 2 * ((n' : ℝ) / (B : ℝ)) = (B : ℝ) * (n' : ℝ) := by field_simp [hB_pos.ne']
          linarith
        have h2 : (703 / 100 : ℝ) * ((B : ℝ) * (n' : ℝ)) ≤ (k_s : ℝ) ^ 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (703 / 100 : ℝ) * (n' : ℝ))).mp hB_le
          linarith
        nlinarith [show (0 : ℝ) ≤ (B : ℝ) * (n' : ℝ) by positivity]
      nlinarith [show 0 ≤ (k_s : ℝ) by positivity,
        show 0 ≤ (265 / 100 : ℝ) * ((B : ℝ) * Real.sqrt (m₀' : ℝ)) by positivity]
    have hbase_num : (56 / 1000 : ℝ) ≤ base := by
      dsimp only [base]
      have := mul_le_mul_of_nonneg_left hks_sq (by positivity : (0 : ℝ) ≤
        (79 / 1000 : ℝ) * (9999 / 10000 : ℝ) * (999 / 1000 : ℝ) * (79 / 100 : ℝ) / ((108 / 100 : ℝ) * (27 / 10 : ℝ)))
      linarith
    have hexp29 : Real.exp (-(290 / 100 : ℝ)) ≤ 56 / 1000 := by
      rw [Real.exp_neg]
      have h1 : (18 : ℝ) ≤ Real.exp (290 / 100 : ℝ) := by
        have he3 : (2718 / 1000 : ℝ) ^ 3 ≤ Real.exp 3 := by
          rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
        have hm01 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
        have hmul : Real.exp 3 * Real.exp (-(1 / 10 : ℝ)) = Real.exp (290 / 100 : ℝ) := by
          rw [← Real.exp_add]; congr 1; norm_num
        have hprod := mul_le_mul he3 hm01 (by norm_num) (Real.exp_pos 3).le
        have hnum : (18 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 * (9 / 10 : ℝ) := by norm_num
        linarith only [hprod, hmul, hnum]
      have h2 : (Real.exp (290 / 100 : ℝ))⁻¹ ≤ 1 / 18 := by
        rw [one_div]; exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h1
      linarith
    linarith
  have hpow_decomp :
      ((79 / 1000 : ℝ) * (m₀' : ℝ)) ^ (B - 1) * F_lb ^ B =
        (1 / ((79 / 1000 : ℝ) * (m₀' : ℝ))) * base ^ B *
          Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / (n' : ℝ)) := by
    have hB1 : B = (B - 1) + 1 := by omega
    have hsplit : ((79 / 1000 : ℝ) * (m₀' : ℝ)) ^ (B - 1) =
        ((79 / 1000 : ℝ) * (m₀' : ℝ)) ^ B / ((79 / 1000 : ℝ) * (m₀' : ℝ)) := by
      conv_rhs => rw [hB1, pow_succ]
      rw [mul_div_cancel_right₀ _ (by positivity)]
    rw [hsplit, div_mul_eq_mul_div, ← mul_pow]
    have hmul_in : (79 / 1000 : ℝ) * (m₀' : ℝ) * F_lb =
        base * Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ))) := by
      dsimp only [F_lb, base]
      have hsm0 : Real.sqrt (m₀' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0_pos).ne'
      field_simp [hm0_pos.ne', hB_pos.ne', hsm0]
    rw [hmul_in, mul_pow, ← Real.exp_nat_mul]
    have hexp_B : (B : ℕ) * (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / ((B : ℝ) * (n' : ℝ))) =
        -(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / (n' : ℝ) := by
      field_simp [hB_pos.ne']
    rw [hexp_B]; ring
  have hpref_ge : (1 / (10 * (n' : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2)) ≤
      (1 / (4 * Real.sqrt (B : ℝ))) * (1 / ((79 / 1000 : ℝ) * (m₀' : ℝ))) := by
    have h1 : Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2)) ≤ Real.sqrt (B : ℝ) :=
      Real.sqrt_le_sqrt hB_ge_8
    have h2 : Real.sqrt (B : ℝ) / (n' : ℝ) ≤ 1 / (Real.sqrt (B : ℝ) * (m₀' : ℝ)) := by
      rw [div_le_div_iff₀ hn'_pos (by positivity), one_mul]
      calc Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * (m₀' : ℝ))
          = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * (m₀' : ℝ) := by ring
        _ = (B : ℝ) * (m₀' : ℝ) := by rw [Real.mul_self_sqrt hB_pos.le]
        _ ≤ (n' : ℝ) := by
            have := (le_div_iff₀ hB_pos).mp hm0_le_nB; linarith
    have h3 : (1 / (4 * Real.sqrt (B : ℝ))) * (1 / ((79 / 1000 : ℝ) * (m₀' : ℝ))) =
        (1 / (4 * (79 / 1000 : ℝ))) * (1 / (Real.sqrt (B : ℝ) * (m₀' : ℝ))) := by ring
    rw [h3]
    calc (1 / (10 * (n' : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))
        = (1 / 10 : ℝ) * (Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2)) / (n' : ℝ)) := by ring
      _ ≤ (1 / 10 : ℝ) * (Real.sqrt (B : ℝ) / (n' : ℝ)) := by gcongr
      _ ≤ (1 / 10 : ℝ) * (1 / (Real.sqrt (B : ℝ) * (m₀' : ℝ))) := by gcongr
      _ ≤ (1 / (4 * (79 / 1000 : ℝ))) * (1 / (Real.sqrt (B : ℝ) * (m₀' : ℝ))) := by gcongr; norm_num
  have hexp_tot : Real.exp (-(69 / 100 : ℝ) * ε / x ^ 2) ≤
      base ^ B * Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / (n' : ℝ)) := by
    have h1 : (Real.exp (-(290 / 100 : ℝ))) ^ B ≤ base ^ B :=
      pow_le_pow_left₀ (Real.exp_pos _).le hbase_ge B
    rw [← Real.exp_nat_mul] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hB_ub : (B : ℝ) ≤ (k_s : ℝ) ^ 2 / (n' : ℝ) / (703 / 100 : ℝ) := by
      have : (k_s : ℝ) ^ 2 / ((703 / 100 : ℝ) * (n' : ℝ)) = (k_s : ℝ) ^ 2 / (n' : ℝ) / (703 / 100 : ℝ) := by ring
      linarith only [hB_le, this]
    have hrew1 : -(69 / 100 : ℝ) * ε / x ^ 2 = -(69 / 100 : ℝ) * (ε / x ^ 2) := by ring
    have hrew2 : -(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / (n' : ℝ) = -(56 / 100 : ℝ) * ((k_s : ℝ) ^ 2 / (n' : ℝ)) := by ring
    have hks2_hi' : (k_s : ℝ) ^ 2 / (n' : ℝ) ≤ (70 / 100 : ℝ) * (ε / x ^ 2) := by
      have : (70 / 100 : ℝ) * ε / x ^ 2 = (70 / 100 : ℝ) * (ε / x ^ 2) := by ring
      linarith only [hks2_hi, this]
    linarith only [hks2_hi', hB_ub, hrew1, hrew2]
  calc ((1 / (10 * (n' : ℝ))) * Real.sqrt ((50 / 100 : ℝ) * ε / (8 * x ^ 2))) *
          Real.exp (-(69 / 100 : ℝ) * ε / x ^ 2)
      ≤ ((1 / (4 * Real.sqrt (B : ℝ))) * (1 / ((79 / 1000 : ℝ) * (m₀' : ℝ)))) *
          (base ^ B * Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / (n' : ℝ))) :=
        mul_le_mul hpref_ge hexp_tot (Real.exp_pos _).le (by positivity)
    _ = (1 / (4 * Real.sqrt (B : ℝ))) *
          ((1 / ((79 / 1000 : ℝ) * (m₀' : ℝ))) * base ^ B *
            Real.exp (-(56 / 100 : ℝ) * (k_s : ℝ) ^ 2 / (n' : ℝ))) := by ring
    _ = (1 / (4 * Real.sqrt (B : ℝ))) * (((79 / 1000 : ℝ) * (m₀' : ℝ)) ^ (B - 1) * F_lb ^ B) := by
        rw [← hpow_decomp]
    _ = ((79 / 1000 : ℝ) * (m₀' : ℝ)) ^ (B - 1) / (4 * Real.sqrt (B : ℝ)) * F_lb ^ B := by ring
    _ ≤ ((2 * Δ + 1 : ℕ) : ℝ) ^ (B - 1) / (4 * Real.sqrt (B : ℝ)) * F_lb ^ B := by
        gcongr


end SzykulaAvgReset
