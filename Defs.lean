module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Lattice
public import Mathlib.Data.Real.Sqrt

@[expose] public section

/-!
# Shared Definitions for Uniformly Random Binary Automata Reset Thresholds

Mirror of the custom definitions in `Challenge.lean` for shared use across `Solution.lean`
and helper modules.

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

end SzykulaAvgReset
