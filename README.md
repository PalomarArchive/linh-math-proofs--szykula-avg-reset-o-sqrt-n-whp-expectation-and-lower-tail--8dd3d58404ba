# Optimal O(sqrt(n)) Reset Thresholds, Moment Dichotomies, and Exact-Exponent Lower-Tail Anti-Concentration for Random Binary Automata

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25415274](https://doi.org/10.5281/zenodo.25415274)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/szykula-avg-reset-o-sqrt-n-whp-expectation-and-lower-tail/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/szykula-avg-reset-o-sqrt-n-whp-expectation-and-lower-tail/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25415274)

We resolve the complete upper-bound halves of Marek Szykula's weak and strong conjectures on the reset threshold rt(A) of a uniformly random binary n-state automaton A, removing the logarithmic factor from the O(sqrt(n) log n) bound of Chapuy and Perarnau and lowering the conditional expectation from O(n^(1+epsilon)) to O(sqrt(n)). On the synchronizing event S, for C_2^asym = 2.5 x 10^5, we prove P(A in S, rt(A) > C_2^asym sqrt(n)) <= exp(-0.80 n^0.02 ln n), paired with P(A not in S) = q_*/n + q_2/n^2 + O(n^-3) for explicit constants q_*, q_2, a stretched-exponential Cerny-core lower tail barrier, and two-sided L^p and stretched-exponential moment dichotomies. On the lower tail, we establish non-asymptotic anti-concentration liminf_{n->infty} P(rt(A) <= c_1 sqrt(n) | A in S) > 0 for every c_1 > 0, with asymptotically exact small-scale exponent 2 pi^2 / c_1^2. The proofs combine an inductive modified log-Sobolev inequality, exact-law macro-block contraction with excision Dobrushin mixing and chronological-Bernstein resolvent control, submodular O(log n) pair-synchronization, and a three-stage sine-squared branching tilt.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 30 Lean modules (80,494 lines total), including the 115-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (115 lines, SHA-256 `8cfecc1cc8f01b07…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `SzykulaAvgReset.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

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

**Scope:** The Lean formalization verifies main_target and all core engines across 29 sorry-free modules using only standard axioms: Theorem 1.1 base finite-n tail (theorem_A_finite_n: <= 10^6/n^4 for n >= 2^500) and all-n w.h.p. O(sqrt(n)) bound (theorem_A), Theorem 1.2 conditional expectation bound E[rt(A) | A in S] <= (C_2 + o(1)) sqrt(n) with C_2 = 2^1250 (theorem_B), and Theorem 1.3 exact 2 pi^2 / c_1^2 small-scale bound for sufficiently large n with existential N (theorem_C_small) and all-c_1 > 0 lower-tail anti-concentration (theorem_C), together with Lemmas 2.1-2.2, Lemma 3.1, Theorem 3.2(a) in full generality, the base specialization of Theorem 3.2(b) at n >= 2^500, fixed C_1 = 248,963, and polynomial 2/n^5 failure tail (phase1_base_concentration), Sections 4-6, Lemma 7.1, Theorem 7.2, Proposition 7.3, Lemma 7.5, Lemma 7.6(a), and the exact (2 pi^2 + 0.85 epsilon)/x^2 clause of Proposition 7.7(b) (prop7_3_exact_cycle_height_lower_tail).

**Mechanization boundary:** Mechanized unconditionally in Lean (zero sorry, standard axioms only): main_target (Theorems A, B, and C of the target specification), theorem_A_finite_n, theorem_A, theorem_B (with C_2 = 2^1250), theorem_C_small (existential N), theorem_C, Theorem 3.2(a) in full generality and the base specialization of Theorem 3.2(b) at n >= 2^500, fixed C_1 = 248,963, and polynomial 2/n^5 failure tail (phase1_base_concentration), all Phases 1-3 engines, and the small-scale (c = 0) lower-tail engines (Lemma 7.5, Lemma 7.6(a), and the exact (2 pi^2 + 0.85 epsilon)/x^2 clause of Proposition 7.7(b) with explicit N_dec^(b)). Prose-proved refinements beyond the Lean target: general-C_1 stretched-exponential bounds of Theorem 3.2(b), stretched-exponential conditional tail upgrade (gamma in {0.01, 0.02}), Cerny-core lower barrier (Theorem 1.1(a), eq. (1.2)), Corollary 7.4 exact non-synchronizing expansion q_*/n + q_2/n^2 + O(n^-3), higher-L^p and stretched-exponential moment dichotomies in Theorem 1.2 (including the sharper C_2^asym = 2.5 x 10^5 expectation constant), Lemma 7.6(b) (stopped-OU feedback) and Proposition 7.7(a) yielding the global piecewise c(c_1) / all-n positivity dichotomy in Theorem 1.3(a),(c), the explicit N_1(c_1, epsilon) threshold in Theorem 1.3(b), and the x <= 10^-7 (exp(-23.78/x^2)) specialization of Proposition 7.7(b).

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=30 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `8cfecc1cc8f01b07…`, `Defs.lean` `213b23bae7ff79a2…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/szykula-avg-reset-o-sqrt-n-whp-expectation-and-lower-tail
cd szykula-avg-reset-o-sqrt-n-whp-expectation-and-lower-tail
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms SzykulaAvgReset.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BlueGraph.lean`](BlueGraph.lean), [`CayleyForest.lean`](CayleyForest.lean), [`DFABasics.lean`](DFABasics.lean), [`FinProb.lean`](FinProb.lean), [`LowerTailForest.lean`](LowerTailForest.lean), [`LowerTailStages.lean`](LowerTailStages.lean), +21 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_szykula_avg_reset_o_sqrt_n_whp_expectation_and_lower_tail,
  author       = {Linh V. H. Le},
  title        = {Optimal O(sqrt(n)) Reset Thresholds, Moment Dichotomies, and Exact-Exponent Lower-Tail Anti-Concentration for Random Binary Automata},
  year         = {2026},
  doi          = {10.5281/zenodo.25415274},
  url          = {https://doi.org/10.5281/zenodo.25415274}
}
```
