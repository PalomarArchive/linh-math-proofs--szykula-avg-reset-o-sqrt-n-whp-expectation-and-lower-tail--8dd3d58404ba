module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Lattice
public import Mathlib.Data.Real.Sqrt

@[expose] public section

/-!
# Optimal $O(\sqrt{n})$ W.H.P. and Expected Reset Threshold Upper Bounds and Lower-Tail Anti-Concentration for Uniformly Random Binary Automata

Source paper: Marek Szykuła, *"Synchronizing Automata: Open Problems"* (`arXiv:2608.24245`),
Section 2.6 ("Average Reset Threshold", Conjectures 2.6 Weak & Strong), following
Guillaume Chapuy and Guillem Perarnau, *"Short synchronizing words for random automata"*,
*ACM Trans. Algorithms* **21** (2025), `arXiv:2207.14108`.

## Notation Dictionary
- `BinaryDFA n`: a binary `n`-state complete deterministic finite semiautomaton
  `([n], {a, b}, δ_a, δ_b)` represented as `Bool → Fin n → Fin n` (`false` = `a`, `true` = `b`).
- `applyWord A w q`: left-to-right action `δ_w(q) = δ_{w_ℓ}(⋯ δ_{w₁}(q) ⋯)` of a word
  `w : List Bool` on a state `q : Fin n`.
- `IsResetWord A w`: `w` maps every state of `Fin n` to the same state (`|δ_w([n])| = 1`).
- `IsSynchronizing A`: `A` admits at least one reset word (`A ∈ S`).
- `resetThreshold A`: minimum length `rt(A)` of a reset word for `A` (`0` if `A ∉ S`).
- `syncAutomata n`: the finite set `S` of synchronizing binary `n`-state DFAs.
- `probSyncAndResetLe n t`: `P(A ∈ S ∧ rt(A) ≤ t)` under the uniform distribution on `BinaryDFA n`.
- `condExpResetThreshold n`: `E[rt(A) | A ∈ S]` under the uniform distribution on `BinaryDFA n`.
- `condProbResetLe n t`: `P(rt(A) ≤ t | A ∈ S)` under the uniform distribution on `BinaryDFA n`.
-/

namespace SzykulaAvgReset

/-- A binary `n`-state complete deterministic finite semiautomaton on state set `Fin n`
and binary alphabet `Bool` (`false` = `a`, `true` = `b`), represented by its transition
function `c ↦ δ_c : Fin n → Fin n`. -/
abbrev BinaryDFA (n : ℕ) := Bool → Fin n → Fin n

/-- The left-to-right action of a word `w : List Bool` on a state `q : Fin n` in `A`:
for `w = [w₁, …, w_ℓ]`, `applyWord A w q = δ_{w_ℓ}(⋯ δ_{w₁}(q) ⋯)`. -/
def applyWord {n : ℕ} (A : BinaryDFA n) (w : List Bool) (q : Fin n) : Fin n :=
  w.foldl (fun s c => A c s) q

/-- A word `w` is a reset (synchronizing) word for `A` if it maps every state of `Fin n`
to the same state (equivalently, `|δ_w(Fin n)| = 1`). -/
def IsResetWord {n : ℕ} (A : BinaryDFA n) (w : List Bool) : Prop :=
  ∃ target : Fin n, ∀ q : Fin n, applyWord A w q = target

/-- A binary DFA `A` is synchronizing if it admits at least one reset word. -/
def IsSynchronizing {n : ℕ} (A : BinaryDFA n) : Prop :=
  ∃ w : List Bool, IsResetWord A w

/-- The reset threshold `rt(A)` of a binary DFA `A`: the minimum length of a reset word
for `A` (taking the default value `0` if `A` is not synchronizing). -/
noncomputable def resetThreshold {n : ℕ} (A : BinaryDFA n) : ℕ :=
  sInf {k : ℕ | ∃ w : List Bool, w.length = k ∧ IsResetWord A w}

/-- The finite set `S` of all synchronizing binary `n`-state DFAs. -/
noncomputable def syncAutomata (n : ℕ) : Finset (BinaryDFA n) :=
  open Classical in
  Finset.univ.filter IsSynchronizing

/-- The probability `P(A ∈ S ∧ rt(A) ≤ t)` under the uniform distribution on `BinaryDFA n`. -/
noncomputable def probSyncAndResetLe (n : ℕ) (t : ℝ) : ℝ :=
  open Classical in
  ((Finset.univ.filter (fun A : BinaryDFA n =>
      IsSynchronizing A ∧ (resetThreshold A : ℝ) ≤ t)).card : ℝ) /
    (Fintype.card (BinaryDFA n) : ℝ)

/-- The conditional expectation `E[rt(A) | A ∈ S]` of the reset threshold of a uniformly
random binary `n`-state DFA conditioned on being synchronizing. -/
noncomputable def condExpResetThreshold (n : ℕ) : ℝ :=
  (∑ A ∈ syncAutomata n, (resetThreshold A : ℝ)) / ((syncAutomata n).card : ℝ)

/-- The conditional probability `P(rt(A) ≤ t | A ∈ S)` for a uniformly random binary
`n`-state DFA conditioned on being synchronizing. -/
noncomputable def condProbResetLe (n : ℕ) (t : ℝ) : ℝ :=
  open Classical in
  (((syncAutomata n).filter (fun A : BinaryDFA n =>
      (resetThreshold A : ℝ) ≤ t)).card : ℝ) /
    ((syncAutomata n).card : ℝ)

/-- Combined statement of Theorems A, B, and C for uniformly random binary `n`-state DFAs:
1. **Theorem A (Optimal $O(\sqrt{n})$ W.H.P. Upper Bound):** There exists an absolute
   constant $C_2 > 0$ and a constant $K > 0$ such that for all $n \ge 2$,
   $$\mathbb{P}(\mathcal{A} \in \mathcal{S} \land \operatorname{rt}(\mathcal{A}) \le C_2\sqrt{n})
     \ge 1 - K (\log n)^2 n^{-0.06}$$
   (where $-3/50 = -0.06$, which in particular implies $1 - O(n^{-0.055})$).
2. **Theorem B (Optimal $O(\sqrt{n})$ Conditional Expectation Upper Bound):** With the same
   absolute constant $C_2 > 0$,
   $$\mathbb{E}[\operatorname{rt}(\mathcal{A}) \mid \mathcal{A} \in \mathcal{S}]
     \le (C_2 + o(1))\sqrt{n}.$$
3. **Theorem C (Lower-Tail Anti-Concentration at Scale $\sqrt{n}$):** For every $c_1 > 0$,
   there exists $c > 0$ such that for all sufficiently large $n$,
   $$\mathbb{P}(\operatorname{rt}(\mathcal{A}) \le c_1\sqrt{n} \mid \mathcal{A} \in \mathcal{S})
     \ge c > 0$$
   (equivalently, $\liminf_{n \to \infty} \mathbb{P}(\operatorname{rt}(\mathcal{A}) \le c_1\sqrt{n} \mid \mathcal{A} \in \mathcal{S}) \ge c > 0$). -/
theorem main_target :
    (∃ C₂ : ℝ, 0 < C₂ ∧
      (∃ K : ℝ, 0 < K ∧
        ∀ n : ℕ, 2 ≤ n →
          1 - K * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 50) ≤
            probSyncAndResetLe n (C₂ * Real.sqrt (n : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          condExpResetThreshold n ≤ (C₂ + ε) * Real.sqrt (n : ℝ))) ∧
    (∀ c₁ : ℝ, 0 < c₁ →
      ∃ c : ℝ, 0 < c ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          c ≤ condProbResetLe n (c₁ * Real.sqrt (n : ℝ))) := by
  sorry

end SzykulaAvgReset
