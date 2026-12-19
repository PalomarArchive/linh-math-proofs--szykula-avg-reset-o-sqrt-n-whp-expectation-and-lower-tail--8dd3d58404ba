# Review guide: Optimal O(sqrt(n)) Reset Thresholds, Moment Dichotomies, and Exact-Exponent Lower-Tail Anti-Concentration for Random Binary Automata

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25415274](https://doi.org/10.5281/zenodo.25415274)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 115 | `8cfecc1cc8f01b071ee4d9b8b9adbe917192cb038cbbf6536d23e44a951bdb02` |
| [`Defs.lean`](Defs.lean) | 88 | `213b23bae7ff79a2f939b6e98246ab560e16ad3ba9f0ffde2803dfb62582da87` |
| [`comparator.json`](comparator.json) | 12 | `eb259c7e8b7c33040251836a6deaa9acda882ae37073352d1434d2c6bf189ee6` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `SzykulaAvgReset.main_target`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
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
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `BinaryDFA` | Uniformly random binary n-state automaton A = ([n], {a, b}, delta_a, delta_b) |
| `applyWord` | Left-to-right word action delta_w(q) |
| `IsResetWord` | Reset (synchronizing) word w with |delta_w([n])| = 1 |
| `IsSynchronizing` | Synchronizing event A in S |
| `resetThreshold` | Reset threshold rt(A) |
| `syncAutomata` | Set S of synchronizing binary n-state automata |
| `probSyncAndResetLe` | Joint probability P(A in S and rt(A) <= t) |
| `condExpResetThreshold` | Conditional expectation E[rt(A) | A in S] |
| `condProbResetLe` | Conditional lower-tail probability P(rt(A) <= t | A in S) |
| `main_target` | Combined main statements of Theorems 1.1, 1.2, and 1.3 |
| `theorem_A_finite_n` | Theorem 1.1(a) base n >= 2^500 conditional tail P(A in S and rt(A) > C_2^asym sqrt(n)) <= 10^6 / n^4 |
| `theorem_A` | Theorem 1.1 uniform all-n >= 2 w.h.p. O(sqrt(n)) reset bound with C_2 = 2^1250 |
| `theorem_B` | Theorem 1.2 optimal O(sqrt(n)) conditional expectation upper bound E[rt(A) | A in S] <= (C_2 + o(1)) sqrt(n) |
| `theorem_C_small` | Theorem 1.3(b) asymptotically exact 2 pi^2 / c_1^2 small-scale lower-tail bound (existential N) |
| `theorem_C` | Theorem 1.3(a) lower-tail anti-concentration for all c_1 > 0 |
| `preimage_moment_bound` | Lemma 2.1 exact preimage moment bound E[|delta_u^-1(z)|^q] <= q! (l+1)^(2q) |
| `prob_not_G_cyc_Lmax` | Lemma 2.2(b) canonical simple-cycle concentration G_cyc(L_max) |
| `iterImage_exp_tail` | Theorem 3.2(a) universal inductive MLSI exponential tail for G(V, p) |
| `phase1_base_concentration` | Theorem 3.2(b) base specialization at n >= 2^500, fixed C_1 = 248,963, and polynomial 2/n^5 failure tail |
| `theorem5_3_resolvent_bound` | Theorem 5.3 chronological-Bernstein resolvent shift bound |
| `phase2_contraction` | Section 6 macro-block Phase 2 contraction to |S_end| <= delta_0 sqrt(n) / log_2 n |
| `outBoundary_submodular` | Lemma 7.1(a) exact submodularity of the out-boundary d^+ |
| `theorem7_1_pair_sync` | Theorem 7.2 O(n^-4) pair-synchronization within 18 log_2 n outside C_{<= 3} |
| `prop7_2_reach_small_closed` | Proposition 7.3 O(n^-4) reachability on S cap C_{<= 3} via Phi(s) = 1/(s+1) |
| `prop7_3_exact_cycle_height_lower_tail` | Proposition 7.7(b) exact (2 pi^2 + 0.85 epsilon)/x^2 cycle-height lower tail for delta_a |

- **Formalized scope:** The Lean formalization verifies main_target and all core engines across 29 sorry-free modules using only standard axioms: Theorem 1.1 base finite-n tail (theorem_A_finite_n: <= 10^6/n^4 for n >= 2^500) and all-n w.h.p. O(sqrt(n)) bound (theorem_A), Theorem 1.2 conditional expectation bound E[rt(A) | A in S] <= (C_2 + o(1)) sqrt(n) with C_2 = 2^1250 (theorem_B), and Theorem 1.3 exact 2 pi^2 / c_1^2 small-scale bound for sufficiently large n with existential N (theorem_C_small) and all-c_1 > 0 lower-tail anti-concentration (theorem_C), together with Lemmas 2.1-2.2, Lemma 3.1, Theorem 3.2(a) in full generality, the base specialization of Theorem 3.2(b) at n >= 2^500, fixed C_1 = 248,963, and polynomial 2/n^5 failure tail (phase1_base_concentration), Sections 4-6, Lemma 7.1, Theorem 7.2, Proposition 7.3, Lemma 7.5, Lemma 7.6(a), and the exact (2 pi^2 + 0.85 epsilon)/x^2 clause of Proposition 7.7(b) (prop7_3_exact_cycle_height_lower_tail).
- **Mechanization boundary:** Mechanized unconditionally in Lean (zero sorry, standard axioms only): main_target (Theorems A, B, and C of the target specification), theorem_A_finite_n, theorem_A, theorem_B (with C_2 = 2^1250), theorem_C_small (existential N), theorem_C, Theorem 3.2(a) in full generality and the base specialization of Theorem 3.2(b) at n >= 2^500, fixed C_1 = 248,963, and polynomial 2/n^5 failure tail (phase1_base_concentration), all Phases 1-3 engines, and the small-scale (c = 0) lower-tail engines (Lemma 7.5, Lemma 7.6(a), and the exact (2 pi^2 + 0.85 epsilon)/x^2 clause of Proposition 7.7(b) with explicit N_dec^(b)). Prose-proved refinements beyond the Lean target: general-C_1 stretched-exponential bounds of Theorem 3.2(b), stretched-exponential conditional tail upgrade (gamma in {0.01, 0.02}), Cerny-core lower barrier (Theorem 1.1(a), eq. (1.2)), Corollary 7.4 exact non-synchronizing expansion q_*/n + q_2/n^2 + O(n^-3), higher-L^p and stretched-exponential moment dichotomies in Theorem 1.2 (including the sharper C_2^asym = 2.5 x 10^5 expectation constant), Lemma 7.6(b) (stopped-OU feedback) and Proposition 7.7(a) yielding the global piecewise c(c_1) / all-n positivity dichotomy in Theorem 1.3(a),(c), the explicit N_1(c_1, epsilon) threshold in Theorem 1.3(b), and the x <= 10^-7 (exp(-23.78/x^2)) specialization of Proposition 7.7(b).
- **Statement divergences from source paper:** In Lean, theorem_A proves the uniform all-n bound with error O((log n)^2 n^(-0.06)) (using the base 10^6/n^4 conditional tail plus P(C_{<=3}) <= 2/n), theorem_B proves the conditional expectation (p = 1) upper bound (C_2 + o(1)) sqrt(n) with C_2 = 2^1250 (matching Challenge.lean) rather than Theorem 1.2's sharper C_2^asym = 2.5 x 10^5, phase1_base_concentration formalizes only the base specialization of Theorem 3.2(b) at n >= 2^500, fixed C_1 = 248,963, and polynomial 2/n^5 failure tail (rather than the general-C_1 stretched-exponential bounds of Theorem 3.2(b)), prop7_3_exact_cycle_height_lower_tail formalizes the exact (2 pi^2 + 0.85 epsilon)/x^2 clause of Proposition 7.7(b) with explicit N_dec^(b) (while the x <= 10^-7 exp(-23.78/x^2) specialization at the end of Proposition 7.7(b) is prose-only), theorem_C_small proves the exact 2 pi^2 / c_1^2 small-scale bound for all sufficiently large n (existential N rather than the explicit closed-form N_1(c_1, epsilon) of Theorem 1.3(b)), and theorem_C derives the all-c_1 > 0 bound from theorem_C_small by monotonicity of condProbResetLe. Beyond these mechanized targets, the Research Note additionally proves in prose the general-C_1 stretched-exponential bounds of Theorem 3.2(b), the stretched-exponential conditional tail exp(-0.80 n^0.02 ln n), the stretched-exponential Cerny-core lower barrier, the exact non-synchronizing expansion q_*/n + q_2/n^2 + O(n^-3) (Corollary 7.4), the two-sided L^p-norm and stretched-exponential moment dichotomies in Theorem 1.2, and Lemma 7.6(b) (stopped-OU Stage-2 feedback) + Proposition 7.7(a) yielding the explicit piecewise global non-asymptotic constant c(c_1) = exp(-24/c_1^2) for c_1 in (0, 10^-7] and exp(-270/min(c_1, 1)^2) for c_1 > 10^-7 and the exact all-n positivity dichotomy in Theorem 1.3(a),(c).

## 3. Proof architecture and module map

Three-phase non-periodic synchronization for the upper bounds: Phase 1 applies w_1 = a^m (b a^m)^{L'_1} at m = floor(n^(9/28)) with an integer-constant inductive MLSI for inhomogeneous random mappings; Phase 2 runs single-pool Blue/Red macro-blocks maintaining exact word law P_alpha^{otimes L_tot} via min-lex degree-pruned merges, B_0-excision Dobrushin mixing, chronological-Bernstein resolvent control, cancelled b-step RN coupling, and r = 7 monotone-lag exclusion; Phase 3 uses exact submodularity of d^+ for 18 log_2 n pair-synchronization outside C_{<= K} and Phi(s) = 1/(s+1) backward-BFS reachability on S cap C_{<= K}. For the lower tail, Phase 1 is replaced by a pure-a prefix analyzed via a three-stage Galton-Watson / sine-squared (and stopped-OU) / B-block Cayley forest bijection feeding directly into Phases 2-3.

Total Lean source: **30 modules** (**80,494 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BlueGraph.lean`](BlueGraph.lean) | 7272 | BlueGraph: Unified Preimage-Capped McDiarmid & Blue-Merge Subgraphs — `isBlueSafe` (L32), `bluePreimageSet` (L37), `isSimpleBlueMerge` (L45), `wordProbAlpha` (L60), `blueMergePairsForWord` (L65), `blueGraphEdges` (L71), +13 more |
| [`CayleyForest.lean`](CayleyForest.lean) | 1769 | CayleyForest: Generalized Cayley Rooted Forest Formula & Random-Mapping Decomposition — `hasHeightLe` (L34), `distLayer` (L38), `isRootedInForest` (L45), `forestHasHeightLe` (L49), `imageSet_replicate_false_subset_cyclic` (L60), `card_rootedInForest` (L688), +5 more |
| [`Challenge.lean`](Challenge.lean) | 115 | Optimal $O(\sqrt{n})$ W.H.P. and Expected Reset Threshold Upper Bounds and Lower-Tail Anti-Concentration for Uniformly Random Binary Automata — `BinaryDFA` (L39), `applyWord` (L43), `IsResetWord` (L48), `IsSynchronizing` (L52), `resetThreshold` (L57), `syncAutomata` (L61), +4 more |
| [`DFABasics.lean`](DFABasics.lean) | 539 | DFABasics: Deterministic DFA Infrastructure, `rt < n³` Bound & Uniform Law Bridge — `imageSet` (L27), `preimageSet` (L31), `IsClosedSet` (L35), `applyWord_append` (L44), `imageSet_append` (L48), `card_imageSet_le` (L53), +15 more |
| [`Defs.lean`](Defs.lean) | 88 | Shared Definitions for Uniformly Random Binary Automata Reset Thresholds — `BinaryDFA` (L42), `applyWord` (L46), `IsResetWord` (L51), `IsSynchronizing` (L55), `resetThreshold` (L60), `syncAutomata` (L64), +3 more |
| [`FinProb.lean`](FinProb.lean) | 2022 | FinProb: Elementary Finite-Space Probability & Concentration Toolkit — `FinProb` (L34), `prob` (L44), `expect` (L48), `variance` (L52), `uniform` (L56), `bernoulli` (L64), +43 more |
| [`LowerTailForest.lean`](LowerTailForest.lean) | 2279 | LowerTailForest: Proposition 7.3(2) Assembly & Theorem C Small-Scale Parameter Root — `prop7_3_exact_cycle_height_lower_tail` (L1522), `P_lb_b_pos` (L2026), `exists_theoremC_small_params` (L2194) |
| [`LowerTailStages.lean`](LowerTailStages.lean) | 7504 | LowerTailStages: Stage-1 Boost, Stage-2 Sine-Squared Tilt & Stage-3 Block-Forest Lower Bound — `eventEdec` (L35), `N_dec_b` (L40), `P_lb_b` (L45), `phi` (L52), `phi_one` (L54), `phi_nonneg` (L66), +23 more |
| [`MixingAndResolvent.lean`](MixingAndResolvent.lean) | 6434 | MixingAndResolvent: `B₀`-Excision Dobrushin Contraction & Chronological-Bernstein Resolvent — `eventGmix` (L3947), `theorem5_2_mixing_excision` (L3960), `blueObs` (L4756), `DeferredRevealSchedule` (L4764), `DeferredRevealSchedule.jointProb` (L4784), `eventGres` (L4795), +2 more |
| [`Parameters.lean`](Parameters.lean) | 1016 | Parameters: Explicit Base-Ledger Constants and Asymptotic Bounds — `N0` (L25), `C2_asym` (L28), `C2` (L31), `pRed` (L34), `thetaBlue` (L37), `betaStar` (L40), +62 more |
| [`Phase1Contraction.lean`](Phase1Contraction.lean) | 3512 | Phase1Contraction: Inhomogeneous Random-Mapping Contraction & Phase 1 Concentration — `inhomMapProb` (L32), `iterImage` (L36), `cyclicVertices` (L40), `expect_card_iterImage_le` (L1675), `card_iterImage_perturbation` (L1765), `mlsiProxy` (L1933), +7 more |
| [`Phase2Algorithm.lean`](Phase2Algorithm.lean) | 3245 | Phase2Algorithm: Macro-Block Exact-`ℙ_α` Law, Length, Cancelled `b`-Step RN & Word Events — `mergePairCount` (L35), `qMerge` (L46), `totalMergeProb` (L55), `lemma6_1_merge_rate` (L730), `macroBlockLen` (L990), `phase2TotalLen` (L994), +9 more |
| [`Phase2Analysis.lean`](Phase2Analysis.lean) | 2431 | Phase2Analysis: Proposition 6.4 Assembly, Epoch Azuma Concentration & Phase 2 Contraction — `phase2_contraction` (L2280) |
| [`Phase2Core.lean`](Phase2Core.lean) | 4183 | Phase2Core: Phase 2 State Machine, Deferred Reveal Schedule & Exact-`ℙ_α` Suffix Law — `two_le_N0` (L39), `alphaTilt_nonneg` (L43), `alphaTilt_le_one` (L44), `thetaBlue_nonneg` (L45), `thetaBlue_le_one` (L46), `epsRev_nonneg` (L47), +147 more |
| [`Phase2Prop64Defs.lean`](Phase2Prop64Defs.lean) | 696 | Phase2Prop64Defs: Shared Local Trajectory, Resampling & Rare-Hop Definitions for Proposition 6.4 — `localWordAndWinners` (L27), `localWord` (L37), `localWinners` (L43), `localWord_length` (L48), `localWordFn` (L62), `list_ofFn_localWordFn` (L68), +22 more |
| [`Phase2RN.lean`](Phase2RN.lean) | 3157 | Phase2RN: Exact-`ℙ_α` Local Word Law, Clean RN Coupling & `A` vs `Ã` Comparison — `localWord_law` (L195), `clean_rn_transfer` (L2393), `local_vs_tilde_diff` (L2679) |
| [`Phase2Step1.lean`](Phase2Step1.lean) | 640 | Phase2Step1: Proposition 6.4 Step 1 — Fixed-Word Failure Bound, Clean RN Transfer & `E[\|F_fresh^rem(t)\|] ≤ 0.58 s_m` — `step1_goodTildeBlock_prob_le` (L518), `step1_Ffresh_rem_expect_le` (L568) |
| [`Phase2Step1BadSets.lean`](Phase2Step1BadSets.lean) | 603 | Phase2Step1BadSets: Proposition 6.4 Step 1 — Bad-Tuple Expectations & Deterministic Domination — `badASet_expect_le` (L41), `badB1Set_expect_le` (L101), `badB2Set_expect_le` (L166), `badRepSet_expect_le` (L236), `badHighSet_expect_le` (L303), `rareHopEndStates_card_le_bad` (L369), +1 more |
| [`Phase2Step1Base.lean`](Phase2Step1Base.lean) | 2264 | Phase2Step1Base: Proposition 6.4 Step 1 — Parameter Ledger, Trajectory Decomposition & Tape Bijection — `log_two_gt_step1` (L25), `log_two_lt_step1` (L29), `log_le_tangent` (L33), `L_max_ge_1000` (L39), `L_max_le_poly` (L52), `K_pre_ge_one` (L68), +88 more |
| [`Phase2Step1Martingale.lean`](Phase2Step1Martingale.lean) | 613 | Phase2Step1Martingale: Proposition 6.4 Step 1 — Two-Sided Supermartingale & Tape Cardinality Bounds — `uniform_pi_predictable_prod_le_one` (L20), `supermartingale_upper_mgf_le_one` (L168), `supermartingale_lower_mgf_le_one` (L267), `freshBirthBlue_tape_bounds` (L398) |
| [`Phase2Step2.lean`](Phase2Step2.lean) | 1461 | Phase2Step2: Proposition 6.4 Step 2 — Fixed-Point Lineage Bound & Red-Only Reveal Budget — `step2_Abirth_Uold_expect_le` (L671), `step2_local_reveal_expect_le` (L1174) |
| [`Phase2Step2Base.lean`](Phase2Step2Base.lean) | 2205 | Phase2Step2Base: Proposition 6.4 Step 2 — Peeling, Suffix-Law & Pos-A/Pos-C Infrastructure — `expect_nonneg` (L24), `pi_uniform_expect_injective_marginal` (L29), `detRun_expect_le_inv` (L78), `detRun_expect_eq_inv` (L241), `wordDist_split_prefix` (L274), `wordDist_split_at` (L312), +16 more |
| [`Phase2Step2DomHit.lean`](Phase2Step2DomHit.lean) | 974 | Phase2Step2DomHit: Proposition 6.4 Step 2 — Hit-Step Birth Domination — `birth_subprob_domination_hit` (L849) |
| [`Phase2Step2DomNonHit.lean`](Phase2Step2DomNonHit.lean) | 2906 | Phase2Step2DomNonHit: Proposition 6.4 Step 2 — Non-Hit Birth Sub-Probability Domination — `birth_subprob_domination_nonHit_uncond` (L2832), `birth_subprob_domination_nonHit_cond` (L2869) |
| [`Phase2Step3.lean`](Phase2Step3.lean) | 1918 | Phase2Step3: Proposition 6.4 Step 3 — Starvation Expectation Bound (`E[Y_q] ≤ 0.58 B_macro`) — `step3_local_starvation_expect_le` (L1881) |
| [`Phase2Step3Base.lean`](Phase2Step3Base.lean) | 1181 | Phase2Step3Base: Proposition 6.4 Step 3 — Pad Survival & Monotone-Lag Covering Infrastructure — `survivesInBUKilled` (L28), `survivesInBUKilled_of_congr` (L34), `matMul_assoc_local` (L64), `matPow_succ_left_local` (L70), `rowSum_matMul_local` (L80), `wordDist_expect_cons` (L85), +31 more |
| [`Phase3PairSync.lean`](Phase3PairSync.lean) | 6730 | Phase3PairSync: Submodularity, `18 log₂ n` Pair-Sync & `O(n^{-4})` Reachability on `S ∩ C_{≤ 3}` — `hasClosedSetOfCard` (L34), `hasSmallClosedSet` (L38), `outNeighborhood` (L42), `outBoundary` (L46), `outBoundary_submodular` (L50), `isSmallTrap` (L120), +7 more |
| [`PreimageAndCycles.lean`](PreimageAndCycles.lean) | 4453 | PreimageAndCycles: Preimage Exponential Tail & Unified Canonical Simple-Cycle Lemma — `goodPreimageEvent` (L31), `preimage_moment_bound` (L423), `preimage_exp_tail` (L438), `prob_not_goodPreimageEvent` (L547), `prob_not_G_pre_Lmax` (L636), `prob_not_G_pre_Dpair` (L658), +8 more |
| [`Solution.lean`](Solution.lean) | 686 | Solution: Theorems A, B, and C for Uniformly Random Binary Automata — `theorem_A_finite_n` (L265), `theorem_A` (L369), `theorem_B` (L442), `theorem_C_small` (L500), `theorem_C` (L646), `main_target` (L671) |
| [`WalkConcentration.lean`](WalkConcentration.lean) | 7598 | WalkConcentration: Markov Operators, 2-Walk Means & Prefix-Capped Concentration — `matP` (L30), `matMB` (L35), `matQU` (L40), `matQUKilled` (L45), `matMul` (L50), `matPow` (L54), +27 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=30 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms SzykulaAvgReset.main_target'
```
