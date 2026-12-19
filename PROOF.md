# Optimal O(sqrt(n)) Reset Thresholds, Moment Dichotomies, and Exact-Exponent Lower-Tail Anti-Concentration for Random Binary Automata

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/szykula-avg-reset-o-sqrt-n-whp-expectation-and-lower-tail>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We resolve the complete upper-bound halves of Marek Szyku{\l}a's weak and strong conjectures on the reset threshold $\rt(\calA)$ of a uniformly random binary $n$-state automaton $\calA$, removing the logarithmic factor from the $O(\sqrt{n}\log n)$ bound of Chapuy and Perarnau and lowering the conditional expectation from $O(n^{1+\varepsilon})$ to $O(\sqrt{n})$. On the synchronizing event $\calS$, for $C_2^{\mathrm{asym}} = 2.5\times 10^5$, we prove $\PP(\calA \in \calS,\; \rt(\calA) > C_2^{\mathrm{asym}}\sqrt{n}) \le \exp(-0.80\,n^{0.02}\ln n)$, paired with $\PP(\calA \notin \calS) = q_*/n + q_2/n^2 + O(n^{-3})$ for explicit constants $q_*, q_2$, a stretched-exponential \v{C}ern\'y-core lower tail barrier, and two-sided $L^p$ and stretched-exponential moment dichotomies. On the lower tail, we establish non-asymptotic anti-concentration $\liminf_{n\to\infty} \PP(\rt(\calA) \le c_1\sqrt{n} \mid \calA \in \calS) > 0$ for every $c_1 > 0$, with asymptotically exact small-scale exponent $2\pi^2/c_1^2$. The proofs combine an inductive modified log-Sobolev inequality, exact-law macro-block contraction with excision Dobrushin mixing and chronological-Bernstein resolvent control, submodular $O(\log n)$ pair-synchronization, and a three-stage sine-squared branching tilt.

\setcounter{tocdepth}{1}

## Introduction and Main Results

A deterministic finite automaton $\calA = ([n], \{a, b\}, \delta_a, \delta_b)$ on state set $[n] := \{1, \dots, n\}$ is *synchronizing* if some finite word $w \in \{a, b\}^*$ maps all $n$ states to a single state, and its *reset threshold* $\rt(\calA)$ is the length of a shortest such word. While the extremal worst-case question is governed by \v{C}ern\'y's conjecture $\rt(\calA) \le (n-1)^2$~\cite{Cerny1964} (where the best general upper bounds remain cubic~\cite{Szykula2018,Shitov2019}), the typical behavior of a uniformly random binary automaton is vastly faster. Berlinkov~\cite{Berlinkov2016} proved that a uniformly random binary $n$-state automaton is synchronizing with probability $1 - \Theta(1/n)$, and Nicaud~\cite{Nicaud2016} obtained a quasilinear high-probability upper bound $\rt(\calA) = O(n\log^3 n)$.

In a major advance, Chapuy and Perarnau~\cite[Theorem~1]{ChapuyPerarnau2025} established that $\rt(\calA) \le C\sqrt{n}\log n$ with probability $1 - \widetilde{O}(n^{-1/2})$ (via $w$-trees of length $(1+\varepsilon)\log_2 n$), while leaving the optimal logarithmic factor open and proving a lower bound of $n^{1/3-\varepsilon}$~\cite[Theorem~4]{ChapuyPerarnau2025}. Subsequently, Martinsson~\cite[Corollary~1.4]{Martinsson2023} improved the typical upper bound to $O_p(\sqrt{n\log n})$ (more precisely, $O(\varepsilon^{-1}\sqrt{n\log n})$ with probability $1 - \varepsilon$) via the word family $a^m(ba^m)^L$ and mean contraction for inhomogeneous random mappings, though relying on first-moment Markov contraction alone left both fixed-constant $O(\sqrt{n})$ high-probability bounds and the $O(\sqrt{n})$ conditional expectation open.

In *Synchronizing Automata: Open Problems*, Szyku{\l}a~\cite[Section~2.7]{Szykula2026} formulated two flagship probabilistic conjectures---Conjecture~16 (*Average reset threshold (weak)*) and Conjecture~17 (*Average reset threshold (strong)*)---asserting that a uniformly random binary $n$-state automaton has $\rt(\calA) = \Theta(\sqrt{n})$ with high probability and $\EE[\rt(\calA) \mid \calA \in \calS] = \Theta(\sqrt{n})$, respectively (supported by extensive computational experiments~\cite{SzykulaZyzik2022}). Because the failure probability in~\cite{ChapuyPerarnau2025} is $\widetilde{O}(n^{-1/2})$ (and Markov-only contraction in~\cite{Martinsson2023} yields only fixed-$\varepsilon$ probability), the best prior upper bound on the conditional expectation was $O(n^{1+\varepsilon})$, noted by Szyku{\l}a~\cite[Section~2.7]{Szykula2026} by combining Chapuy and Perarnau~\cite{ChapuyPerarnau2025} with the linear-algebraic method of Berlinkov and Szyku{\l}a~\cite{BerlinkovSzykula2016}.

In this note we prove the complete upper-bound halves of both Conjecture~16 and Conjecture~17 in Szyku{\l}a~\cite{Szykula2026}---removing the logarithmic factors from Chapuy--Perarnau~\cite{ChapuyPerarnau2025} and Martinsson~\cite{Martinsson2023}, establishing stretched-exponential conditional upper tails, exact second-order non-synchronizing asymptotics, and two-sided $L^p$ and stretched-exponential moment dichotomies---and we establish sharp lower-tail anti-concentration at scale $\sqrt{n}$ matching the single-letter Brownian-excursion small-height constant $2\pi^2$~\cite{Chung1976,AldousPitman1994}.

To fix notation, let $n \ge 2$ be an integer and let $\calA = ([n], \{a, b\}, \delta_a, \delta_b)$ be a uniformly random binary $n$-state automaton: the $2n$ transitions $\delta_c(q)$ ($q \in [n]$, $c \in \{a, b\}$) are independent and uniform on $[n]$. For a word $w = w_1\cdots w_\ell \in \{a, b\}^*$ and a subset $S \subseteq [n]$, we compose from left to right, writing $\delta_w(S) := \delta_{w_\ell}(\cdots \delta_{w_1}(S)\cdots)$, with $\delta_\varepsilon(S) := S$ for the empty word $\varepsilon$. Denote by $\calS$ the event that $\calA$ is synchronizing (there exists $w \in \{a, b\}^*$ with $|\delta_w([n])| = 1$), and for $\calA \in \calS$ let
\[
  \rt(\calA) \;:=\; \min\bigl\{|w| : w \in \{a, b\}^*,\; |\delta_w([n])| = 1\bigr\}.
\]
We write $\ln$ for the natural logarithm and $\log_2$ for the base-$2$ logarithm. All results below are completely self-contained and unconditional.

**Theorem (Upper tail and non-synchronizing asymptotics).** 
Resolving the upper-bound half of Conjecture~16 of Szyku{\l}a~\cite[Section~2.7]{Szykula2026}, set the explicit constants $C_2^{\mathrm{asym}} := 2.5\times 10^5$, $N_0 := 2^{500}$, and $C_2 := \max(C_2^{\mathrm{asym}}, N_0^{5/2}) = 2^{1250}$. Let $q_* \in (e^{-2}, 1)$ be the unique root in $(0, 1)$ of $q = e^{-2(1-q)}$ \textup{(}$q_* \approx 0.20318787$\textup{)}, and define
\[
  q_2 \;:=\; 2 - q_* + 3q_*^2 + \frac{q_*(1-q_*)}{(1-2q_*)^2} \;\approx\; 2.38010978.
\]

  
-  *Stretched-exponential conditional upper tail and \v{C*ern\'y-core lower barrier.} With the fixed constant $C_2^{\mathrm{asym}} = 2.5\times 10^5$,
  \begin{equation}
    \PP\bigl(\calA \in \calS \;\text{ and }\; \rt(\calA) > C_2^{\mathrm{asym}}\sqrt{n}\bigr) \;\le\;
    \begin{cases}
      10^6 / n^4, & \text{for all } n \ge 2^{500}, \\
      \exp(-0.80\,n^{0.01}\ln n), & \text{for all } n \ge 2^{850}, \\
      \exp(-0.80\,n^{0.02}\ln n), & \text{for all } n \ge 2^{2050}.
    \end{cases}
  \end{equation}
  In particular, $\PP(\rt(\calA) \le C_2^{\mathrm{asym}}\sqrt{n} \mid \calA \in \calS) \ge 1 - \exp(-\Omega(n^{0.02}\ln n))$ as $n \to \infty$. Conversely, for every fixed constant $C > 0$, as $n \to \infty$,
  \begin{equation}
    \PP\bigl(\rt(\calA) > C\sqrt{n} \;\big|\; \calA \in \calS\bigr) \;\ge\; \exp\Bigl(-(1+o(1))\sqrt{C}\,n^{1/4}\ln n\Bigr).
  \end{equation}
  
-  *Exact second-order non-synchronizing and unconditional reset asymptotics.* For every integer $n \ge 2$,
  \begin{equation}
    \PP(\calA \notin \calS) \;=\; \frac{q_*}{n} + \frac{q_2}{n^2} + O\!\left(\frac{1}{n^3}\right),
  \end{equation}
  and consequently, with $C_2 = 2^{1250}$,
  \begin{align*}
    \PP\bigl(\calA \in \calS \;\text{ and }\; \rt(\calA) \le C_2\sqrt{n}\bigr)
    &\;=\; 1 - \PP(\calA \notin \calS) - \exp\bigl(-\Omega(n^{0.02}\ln n)\bigr) \\
    &\;=\; 1 - \frac{q_*}{n} - \frac{q_2}{n^2} + O\!\left(\frac{1}{n^3}\right).
  \end{align*}

Combining the stretched-exponential conditional tail~(eq:thmA-upper) with the deterministic upper bound $\rt(\calA) < n^3$ on $\calS$ upgrades the conditional expectation bound of Szyku{\l}a's strong conjecture to a two-sided characterization of both $L^p$ norms and stretched-exponential moments.

**Theorem (Conditional expectation and moment dichotomies).** 
Resolving the upper-bound half of Conjecture~17 of Szyku{\l}a~\cite[Section~2.7]{Szykula2026}, let $C_2^{\mathrm{asym}} = 2.5\times 10^5$ and $C_2 = 2^{1250}$ be as in Theorem~(thm:A).

  
-  *$L^p$-norm dichotomy.* For every $n \ge 2^{2050}$ and every real $p \in [1, n^{0.02}/4]$,
  \begin{equation}
    \EE\bigl[\rt(\calA)^p \;\big|\; \calA \in \calS\bigr]^{1/p} \;\le\; C_2^{\mathrm{asym}}\sqrt{n} + \exp\bigl(-0.04\,n^{0.02}\ln n\bigr).
  \end{equation}
  In particular, for every fixed $p \ge 1$ \textup{(}including $p = 1$\textup{)},
  \[
    \EE\bigl[\rt(\calA) \;\big|\; \calA \in \calS\bigr] \;\le\; \EE\bigl[\rt(\calA)^p \;\big|\; \calA \in \calS\bigr]^{1/p} \;\le\; \bigl(C_2^{\mathrm{asym}} + o(1)\bigr)\sqrt{n} \;\le\; \bigl(C_2 + o(1)\bigr)\sqrt{n}.
  \]
  Conversely, for every sequence $p = p(n) = \omega(n^{1/4}\ln n)$,
  \[
    \EE\bigl[\rt(\calA)^p \;\big|\; \calA \in \calS\bigr]^{1/p} \;\ge\; (1 - o(1))\,e^{-2}\min\!\left(\frac{2p}{\ln n},\, 0.04\,n\right)^{\!2} \;=\; \omega(\sqrt{n}).
  \]
  
-  *Stretched-exponential moment dichotomy.* For every $\lambda > 0$ and every $\alpha \in (0, 0.008]$, every integer $n \ge 2^{2050}$ satisfying $\lambda n^{5\alpha/2} \le 0.75\,n^{0.02}\ln n$ obeys
  \[
    \EE\Bigl[\exp\bigl(\lambda(\rt(\calA)/\sqrt{n})^\alpha\bigr) \;\Big|\; \calA \in \calS\Bigr] \;\le\; \exp\bigl(\lambda(C_2^{\mathrm{asym}})^\alpha\bigr) + \exp\bigl(-0.04\,n^{0.02}\ln n\bigr),
  \]
  so $\sup_{n \ge 2}\EE[\exp(\lambda(\rt(\calA)/\sqrt{n})^\alpha) \mid \calA \in \calS] < \infty$ with $\limsup_{n\to\infty} \le \exp(\lambda(C_2^{\mathrm{asym}})^\alpha)$. Conversely, for every $\lambda > 0$ and every $\alpha > 2/3$,
  \[
    \lim_{n\to\infty}\EE\Bigl[\exp\bigl(\lambda(\rt(\calA)/\sqrt{n})^\alpha\bigr) \;\Big|\; \calA \in \calS\Bigr] \;=\; \infty.
  \]

On the lower tail, any literal fixed-constant lower bound $\PP(\rt(\calA) \ge c_1\sqrt{n}) \to 1$ fails: the probability of synchronizing within $c_1\sqrt{n}$ steps stays uniformly positive for every $c_1 > 0$, with small-scale decay rate matching the optimal single-letter Brownian excursion action $2\pi^2/c_1^2$.

**Theorem (Lower-tail anti-concentration and exact small-scale exponent).** 
Set $c_* := 10^{-7}$, $K_{\mathrm{tail}} := 270$, and $\delta_0 := 2.41\times 10^{-5}$. For every constant $c_1 > 0$, define
\[
  c(c_1) \;:=\;
  \begin{cases}
    \exp(-24/c_1^2), & c_1 \in (0, c_*], \\[4pt]
    \exp\bigl(-K_{\mathrm{tail}}/\min(c_1, 1)^2\bigr), & c_1 > c_*.
  \end{cases}
\]
For $c_1 \in (0, c_*]$, set $x := 0.996\,c_1$, let $y \in (0, x)$ be the unique root of $(19 + 10^5\ln(e/y))y = 0.004\,c_1$, and define
\[
  P_{\mathrm{lb}}(c_1) \;:=\; \left(\frac{\min(y,\, 2.5\times 10^{-4}x)}{x}\right)^{\!2}\exp\!\left(-\frac{23.78}{x^2}\right).
\]
For $c_1 > c_*$, set $c_{1,\mathrm{eff}} := \min(c_1, 1)$ and $x := 0.96\,c_{1,\mathrm{eff}}$, let $y \in (0, \delta_0)$ be the unique root of $(19 + 10^5\ln(e/y))y = 0.04\,c_{1,\mathrm{eff}}$, and define
\[
  P_{\mathrm{lb}}(c_1) \;:=\; \left(\frac{\min(y,\, 0.0017\,x)}{x}\right)^{\!2}\exp\!\left(-\frac{215}{x^2}\right).
\]
Put $N_1(c_1) := \max(2^{540}, \lceil 16/P_{\mathrm{lb}}(c_1)\rceil)$. Then:

  
-  *Non-asymptotic uniform lower bound.* For every integer $n \ge N_1(c_1)$,
  \[
    \PP\bigl(\rt(\calA) \le c_1\sqrt{n} \;\big|\; \calA \in \calS\bigr) \;\ge\; \PP\bigl(\calA \in \calS \;\text{ and }\; \rt(\calA) \le c_1\sqrt{n}\bigr) \;\ge\; c(c_1) \;>\; 0.
  \]
  In particular, $\liminf_{n\to\infty}\PP(\rt(\calA) \le c_1\sqrt{n} \mid \calA \in \calS) \ge c(c_1) > 0$.
  
-  *Asymptotically exact $2\pi^2/c_1^2$ small-scale bound.* For every $\varepsilon \in (0, 1]$ and every $c_1 \in (0, (\varepsilon/200)^7]$, set $x := (1 - \varepsilon/300)c_1$, define $y \in (0, x)$ by $(19 + 10^5\ln(e/y))y = (\varepsilon/300)c_1$, put $P_{\mathrm{lb}}^{(b)}(c_1, \varepsilon) := (\min(y, 1.25\times 10^{-4}\varepsilon x)/x)^2 \exp(-(2\pi^2 + 0.85\varepsilon)/x^2)$, and set $N_1(c_1, \varepsilon) := \lceil 16/P_{\mathrm{lb}}^{(b)}(c_1, \varepsilon)\rceil$. Then every integer $n \ge N_1(c_1, \varepsilon)$ satisfies
  \[
    \PP\bigl(\calA \in \calS \;\text{ and }\; \rt(\calA) \le c_1\sqrt{n}\bigr) \;\ge\; \exp\!\left(-\frac{2\pi^2 + \varepsilon}{c_1^2}\right),
  \]
  and hence $\liminf_{c_1\to 0^+} c_1^2\ln\bigl(\liminf_{n\to\infty}\PP(\rt(\calA) \le c_1\sqrt{n} \mid \calA \in \calS)\bigr) \ge -2\pi^2$.
  
-  *Exact all-$n$ positivity dichotomy.* If $2 \le n < 1/c_1^2$, then $\PP(\calA \in \calS \text{ and } \rt(\calA) \le c_1\sqrt{n}) = 0$ identically; conversely, for every integer $n \ge \max(2, \lceil 1/c_1^2\rceil)$,
  \[
    \PP\bigl(\calA \in \calS \;\text{ and }\; \rt(\calA) \le c_1\sqrt{n}\bigr) \;\ge\; \min\!\Bigl(c(c_1),\; N_1(c_1)^{-(N_1(c_1)-1)}\Bigr) \;>\; 0.
  \]
  In particular, a strictly positive lower bound holds for all $n \ge 2$ if and only if $c_1 \ge 1/\sqrt{2}$.

****Proof architecture..** **
The upper bounds of Theorems~(thm:A) and~(thm:B) are proved by constructing a three-phase synchronizing word $w = w_1 W w_3$ of length $O(\sqrt{n})$ without ever forming a periodic $w$-tree (which forced the $\log n$ factor in~\cite{ChapuyPerarnau2025}). In *Phase~1* (Section~(sec:phase1)), a non-adaptive word $w_1 = a^m(ba^m)^{L'_1}$ at balanced block length $m = \lfloor n^{9/28}\rfloor$ contracts $[n]$ to a small active set $S_0$ of size at most $\delta_0\sqrt{n}$ while revealing $\delta_b$ only on $V' = \delta_a^m([n])$. Concentration of $|V'|$ and $|S_0|$ is proved from scratch via an integer-constant inductive modified log-Sobolev inequality for inhomogeneous random mappings.

In *Phase~2* (Sections~(sec:blue)--(sec:phase2)), we randomly color vertices Blue ($B$, density $\theta = 3/4$) and Red ($R$, density $p = 1/4$), expose $G_{\mathrm{blue}} = (\delta_a, \chi, \delta_b|_B)$ completely, and run dyadic epochs of macro-blocks of length $L \le L_{\max}$. Each macro-block merges fresh Red states through short Blue-safe paths in a degree-pruned merge graph $H''_{d_m}$ while maintaining the exact non-adaptive word law $\PP_\alpha^{\otimes L_{\mathrm{tot}}}$ via a fallback distribution. To prevent the revealed Red set $U_{\mathrm{rev}}$ from poisoning future steps, we combine a preimage-tail and canonical simple-cycle engine (Section~(sec:preimage)), a decoupled $(s_1, s_2)$ excision $B_0$ giving $O(n^{-10})$ Dobrushin mixing and $B_0$-killed pad escape, and a chronological-Bernstein resolvent bound (Section~(sec:mixing)) with a cancelled $b$-step Radon--Nikodym coupling and monotone-lag echo exclusion (Section~(sec:phase2)), shrinking the active set to $|S_{\mathrm{end}}| \le \delta_0\sqrt{n}/\log_2 n$ in $O(\sqrt{n})$ total letters.

In *Phase~3* (Section~(sec:phase3)), exact submodularity of the out-boundary $d^+$ forces maximal small traps to be pairwise disjoint, yielding $18\log_2 n$ pair-synchronization outside small closed sets $\calC_{\le 3}$ and $\Phi(s) = (s+1)^{-1}$ backward-BFS reachability on $\calS \cap \calC_{\le 3}$. Re-instantiating Phases~2--3 at $K = \lfloor n^\gamma\rfloor$ ($\gamma \in \{0.01, 0.02\}$, where the pair-synchronization length becomes $4K + 18\log_2 n$) upgrades the conditional tail from $O(n^{-4})$ to $\exp(-0.80\,n^{0.02}\ln n)$, while unicyclic and $2$-root Cayley forest expansions give~(eq:thmA-nonsync) and disjoint $k$-state \v{C}ern\'y cores give all lower barriers in Theorems~(thm:A) and~(thm:B). Finally, Theorem~(thm:C) replaces Phase~1 with a pure-$a$ prefix $a^{\lfloor x\sqrt{n}\rfloor}$ whose small-cycle, bounded-height event $E_{\mathrm{dec}}(x, y)$ is lower-bounded via a three-stage Galton--Watson bijection (Section~(sec:phase3), Figure~(fig:architecture)) and then finished by the same Phases~2--3 in $(\min(c_1, 1) - x)\sqrt{n}$ letters.

\begin{figure}[t]
\centering
\begin{tikzpicture}[
  scale=0.88, transform shape,
  font=\footnotesize,
  >=Stealth,
  box/.style={draw, rounded corners=2pt, align=center, inner xsep=5pt, inner ysep=4pt, minimum height=26pt},
  paneltitle/.style={font=\footnotesize\bfseries, align=left},
  note/.style={font=\scriptsize, text=black!75, align=center}
]

\node[paneltitle, anchor=west] (titleA) at (0, 2.65) {(A) Phase~2 Macro-Block $q$ (exact law $\PP_\alpha^{\otimes L}$)};

\node[box, fill=blue!8, draw=blue!55!black, anchor=west, minimum width=2.25cm] (pad1) at (0.00, 1.72) {Pad Window 1\\$[1, t_{\mathrm{early}}]$};
\node[box, fill=blue!4, draw=blue!45!black, anchor=west, minimum width=2.25cm] (echo) at (2.75, 1.72) {Echo-Free Gap\\$(t_{\mathrm{early}}, t_{\mathrm{late}}]$};
\node[box, fill=blue!8, draw=blue!55!black, anchor=west, minimum width=2.25cm] (pad2) at (5.50, 1.72) {Pad Window 2\\$(t_{\mathrm{late}}, t_{\mathrm{pad}}]$};
\node[box, fill=teal!10, draw=teal!55!black, anchor=west, minimum width=1.65cm] (dnu) at (8.25, 1.72) {Buffer\\$D_\nu = 110$};
\node[box, fill=orange!12, draw=orange!65!black, anchor=east, minimum width=3.20cm] (act) at (13.60, 1.72) {$B_{\mathrm{macro}}$ Steps\\$H''_{d_m}$ Merge / Miss};

\draw[->] (pad1) -- (echo);
\draw[->] (echo) -- (pad2);
\draw[->] (pad2) -- (dnu);
\draw[->] (dnu) -- (act);

\draw[decorate, decoration={brace, amplitude=4pt, mirror}, thick, blue!50!black] (0.00, 1.06) -- (9.90, 1.06);
\node[note, anchor=north] at (4.95, 0.72) {Non-adaptive pad $w_{\mathrm{macro}}^{(q)}$ ($L_{\mathrm{macro}} = 9t_{\mathrm{early}} + 110$):\\$Z_q$-killed escape + $r=7$ monotone-lag exclusion};
\node[note, anchor=north east, text=orange!60!black, inner xsep=0pt] at (13.60, 0.72) {Cancelled $b$-step RN ($\Lambda < 1.055$)\\merge rate $\alpha M_k > 0.0083$};

\draw[black!25, dashed] (0, -0.30) -- (13.60, -0.30);

\node[paneltitle, anchor=west] (titleB) at (0, -0.72) {(B) Theorem~(thm:C) Three-Stage Bijection for $E_{\mathrm{dec}}(x, y)$};

\node[box, fill=violet!9, draw=violet!60!black, anchor=west, minimum width=3.45cm, minimum height=36pt] (st1) at (0.00, -1.85) {Stage~1: $[0, s_0]$\\$\GW(1 + a/s_0)$ Boost\\$k_0 \to k_{s_0}$};
\node[box, fill=green!9, draw=green!50!black, anchor=west, inner xsep=7pt, minimum width=4.90cm, minimum height=36pt] (st2) at (4.10, -1.85) {Stage~2: $(s_0, s]$\\Sine-Squared Tilt $\mu_j = C\sin^2\theta_j$\\($c=0$ small-$x$ / OU $c=190/x$)};
\node[box, fill=yellow!18, draw=orange!60!black, anchor=east, minimum width=3.95cm, minimum height=36pt] (st3) at (13.60, -1.85) {Stage~3: $(s, m]$\\$B$-Block Cayley Forest\\$F_2$ ($B \ge 2$, $\Height \le h$)};

\draw[->] (st1) -- (st2);
\draw[->] (st2) -- (st3);

\node[note, anchor=north] at (1.725, -2.62) {$[2/2]$-Pad\'e survival\\disjoint $k_0$-tree sum};
\node[note, anchor=north] at (6.55, -2.62) {Stage-2 KL action $\to 2\pi^2/x^2$\\as $x \to 0^+$};
\node[note, anchor=north] at (11.625, -2.62) {Parity-free $|\calM_B| \ge \frac{(2\Delta+1)^{B-1}}{4\sqrt{B}}$\\cancels powers of $n$ and $\sqrt{B}$};

\draw[decorate, decoration={brace, amplitude=4pt, mirror}, thick, green!45!black] (0.00, -3.86) -- (13.60, -3.86);
\node[note, anchor=north, text=green!40!black] at (6.80, -4.16) {Combined three-stage exponent $\le 215/x^2$ globally (and $\to 2\pi^2/x^2$ as $x \to 0^+$);\\then Phases~2--3 on $S_0 = C(\delta_a)$};
\end{tikzpicture}
\caption{Core mechanisms of the upper- and lower-tail constructions. Panel~(A): structure of a Phase~2 macro-block, pairing a two-window $Z_q$-killed non-adaptive pad with exact-law min-lex merges. Panel~(B): the three-stage functional-graph decomposition of $\delta_a$ for $E_{\mathrm{dec}}(x, y) = \{|C(\delta_a)| \le y\sqrt{n},\; \Height(\delta_a) \le \lfloor x\sqrt{n}\rfloor\}$ underlying Theorem~(thm:C).}
\end{figure}

## Preimage Tails and Canonical Simple Cycles

Throughout the base $n \ge N_0 = 2^{500}$ ledger, we use the polylogarithmic horizons and preimage caps
\begin{equation}
\begin{aligned}
  L_{\max} &\;:=\; \bigl\lceil 175\log_2 n \cdot \log_2\max(2, \log_2 n)\bigr\rceil, \qquad
  D_{\mathrm{pair}} \;:=\; \lceil 9\log_2 n\rceil, \\
  K_{\mathrm{pre}} &\;:=\; \bigl\lceil 2(L_{\max}+1)^2\bigl((L_{\max}+2)\ln 2 + 11\ln n\bigr)\bigr\rceil, \\
  K_{\mathrm{pair}} &\;:=\; \bigl\lceil 2(D_{\mathrm{pair}}+1)^2\bigl((D_{\mathrm{pair}}+2)\ln 2 + 13\ln n\bigr)\bigr\rceil.
\end{aligned}
\end{equation}
Here $L_{\max}$ scales as $\Theta(\log n\cdot\log\log n)$ to accommodate the Phase~2 macro-block length $L_{\mathrm{macro}} + B_{\mathrm{macro}}(1 + D_{\max})$, while $K_{\mathrm{pre}}$ and $K_{\mathrm{pair}}$ are chosen so that the union bound~(eq:Gpre-fail) in Lemma~(lem:preimage) is at most $n^{-10}$ and $n^{-12}$, respectively. Two structural obstructions recur throughout Phases~2 and~3: unusually large word preimages $\delta_w^{-1}(z)$, and unusually many fixed points or two-word collisions $\delta_{w_1}(y) = \delta_{w_2}(y)$. Both are controlled simultaneously over all words up to horizon $L_{\max}$ by the next two lemmas.

**Lemma (Preimage moments and tails).** 
For every word $u = u_1\cdots u_\ell \in \{a, b\}^\ell$ \textup{(}$\ell \ge 0$\textup{)}, every state $z \in [n]$, and every integer $q \ge 0$,
\begin{equation}
  \EE\Bigl[\bigl|\delta_u^{-1}(z)\bigr|^q\Bigr] \;\le\; q!\,(\ell + 1)^{2q},
\end{equation}
and consequently, for every $T > 0$,
\begin{equation}
  \PP\Bigl(\bigl|\delta_u^{-1}(z)\bigr| \ge T\Bigr) \;\le\; 2\exp\!\left(-\frac{T}{2(\ell+1)^2}\right).
\end{equation}
In particular, for any integers $D \ge 1$ and $K \ge 1$, the event
\[
  \calG_{\mathrm{pre}}(D, K) \;:=\; \Bigl\{\max_{z \in [n],\; 1 \le |w| \le D}\bigl|\delta_w^{-1}(z)\bigr| \le K\Bigr\}
\]
satisfies
\begin{equation}
  \PP\bigl(\calG_{\mathrm{pre}}(D, K)^c\bigr) \;\le\; 4n\,2^D\exp\!\left(-\frac{K}{2(D+1)^2}\right).
\end{equation}

**Proof.** 
We prove~(eq:preimage-moment) by induction on $q \ge 0$, the base case $q = 0$ being $1 \le 1$. Fix $q \ge 1$ and expand $|\delta_u^{-1}(z)|^q = \sum_{x_1, \dots, x_q \in [n]} \prod_{i=1}^q \ind[\delta_u(x_i) = z]$. For fixed $x_1, \dots, x_{q-1} \in [n]$, let $\calF_{q-1}$ be the $\sigma$-algebra generated by revealing the $u$-trajectories of $x_1, \dots, x_{q-1}$ step by step, and let $V_{q-1}$ be the union of $\{z\}$ and all vertices visited by those $q-1$ trajectories.

On the event $\{\delta_u(x_1) = \dots = \delta_u(x_{q-1}) = z\}$, each trajectory terminates at $z$ and contributes at most $\ell$ vertices distinct from $z$, so $|V_{q-1}| \le 1 + (q-1)\ell \le q\ell + 1$, and every transition revealed in $\calF_{q-1}$ has its source in $V_{q-1}$. For $x_q \in V_{q-1}$ we bound $\PP(\delta_u(x_q) = z \mid \calF_{q-1}) \le 1$.

For $x_q \in [n]\setminus V_{q-1}$, if $\delta_u(x_q) = z \in V_{q-1}$, let $t \in \{1, \dots, \ell\}$ be the first index with $x_{q,t} := \delta_{u_1\cdots u_t}(x_q) \in V_{q-1}$. Then $y := x_{q,t-1} \notin V_{q-1}$, so the transition key $(y, u_t)$ was neither revealed in $\calF_{q-1}$ nor traversed at any earlier step $t' < t$ of trajectory $q$ (otherwise $x_{q,t'} = \delta_{u_t}(y) \in V_{q-1}$, contradicting minimality of $t$). Hence $\delta_{u_t}(y) \sim \Unif([n])$ lands in $V_{q-1}$ with probability $|V_{q-1}|/n$. Summing over $t \in [\ell]$ and $x_q \in [n]$ gives
\[
  \sum_{x_q \in [n]} \PP\bigl(\delta_u(x_q) = z \mid \calF_{q-1}\bigr)
  \;\le\; |V_{q-1}| + (n - |V_{q-1}|)\frac{\ell |V_{q-1}|}{n}
  \;\le\; (\ell + 1)(q\ell + 1) \;\le\; q(\ell + 1)^2,
\]
which closes the induction for~(eq:preimage-moment).

Taking $\lambda := \frac{1}{2(\ell+1)^2}$ yields $\EE[e^{\lambda |\delta_u^{-1}(z)|}] = \sum_{q=0}^\infty \frac{\lambda^q}{q!}\EE[|\delta_u^{-1}(z)|^q] \le \sum_{q=0}^\infty 2^{-q} = 2$, so Markov's inequality gives~(eq:preimage-tail). A union bound over $z \in [n]$ and all $\sum_{j=1}^D 2^j < 2^{D+1}$ nonempty words of length at most $D$ yields~(eq:Gpre-fail). In particular, with~(eq:base-horizons) we have $\PP(\calG_{\mathrm{pre}}(L_{\max}, K_{\mathrm{pre}})^c) \le n^{-10}$ and $\PP(\calG_{\mathrm{pre}}(D_{\mathrm{pair}}, K_{\mathrm{pair}})^c) \le n^{-12}$ for every $n \ge 2$.

To bound fixed points and two-word collisions simultaneously over exponentially many words, one cannot count excess edges in the union of the *full* walks along $w_1$ and $w_2$: adding a new colliding start whose walk attaches along an existing stem can create zero net cycle excess ($\Delta = 0$, as occurs already on $8$-state automata). Extracting a canonical *simple cycle* $O(y)$ from each collision forces every new subgraph addition to raise the cycle rank by at least $1$.

**Lemma (Canonical simple cycles).** 
For any binary automaton on $[n]$ with labeled directed edges $(v, c, \delta_c(v))$ \textup{(}key $(v, c)$\textup{)}, define the cycle rank $M^*(H) := |E(H)| - |V(H)| + \cc(H)$ of a labeled multigraph $H$, where $\cc(H)$ counts its underlying undirected connected components. Fix distinct words $w_1 \ne w_2 \in \{a, b\}^{\le L}$ \textup{(}$L \ge 1$, allowing $w_2 = \varepsilon$\textup{)}, and set
\[
  S(w_1, w_2) \;:=\; \bigl\{y \in [n] : \delta_{w_1}(y) = \delta_{w_2}(y)\bigr\}.
\]
For each $y \in S(w_1, w_2)$, trace the walks $X = (x_0 \to \dots \to x_{|w_1|})$ along $w_1$ and $Y = (y_0 \to \dots \to y_{|w_2|})$ along $w_2$ starting from $x_0 = y_0 = y$, and associate a canonical simple cycle $O(y) \subseteq X \cup Y$:

  
- *Type~1a / 1b:* If $X$ \textup{(}else $Y$\textup{)} repeats a vertex, let $x_t = x_r$ \textup{(}$0 \le r < t$\textup{)} be the first repetition and set $O(y) := (x_r \to \dots \to x_t)$ \textup{(}a simple directed cycle, possibly a self-loop\textup{)}.
  
- *Type~2:* Otherwise both $X$ and $Y$ are simple paths. Then neither word is a prefix of the other \textup{(}if $w_2$ were a prefix of $w_1$, including $w_2 = \varepsilon$, then $x_{|w_1|} = y_{|w_2|} = x_{|w_2|}$ with $|w_2| < |w_1|$ would repeat a vertex on $X$\textup{)}. Hence $p := |\lcp(w_1, w_2)| < \min(|w_1|, |w_2|)$ and $(x_p, w_1[p+1]) \ne (x_p, w_2[p+1])$. Let $t_1 > p$ be the smallest index with $x_{t_1} \in \{y_{p+1}, \dots, y_{|w_2|}\}$, say $x_{t_1} = y_{t_2}$, and set $O(y) := (x_p \to \dots \to x_{t_1}) \cup (y_p \to \dots \to y_{t_2})$, which is a simple undirected cycle of length at least $2$ with distinct keys.

Set $G^*(w_1, w_2) := \bigcup_{y \in S(w_1, w_2)} O(y)$ and $c := \lceil n^{1/4}\rceil$. Then:

  
-  *Deterministic chord bounds.* Set $K(w_1, w_2) := \max_{s \in \{1, 2\},\, t < |w_s|,\, v \in [n]} |\delta_{w_s[1..t]}^{-1}(v)|$. Then
  \begin{equation}
  \begin{aligned}
    |S(w_1, w_2)| &\;\le\; 2L\,K(w_1, w_2)\,M^*\bigl(G^*(w_1, w_2)\bigr), \\
    |\Fix(\delta_{w_1})| &\;\le\; |w_1|\,M^*\bigl(G^*(w_1, \varepsilon)\bigr).
  \end{aligned}
  \end{equation}
  
-  *Simultaneous high-probability bound.* For any horizon $\widetilde{L} \ge 1$ obeying $96 c^2 \widetilde{L}^6 / n \le 1/2$, the event
  \[
    \calG_{\mathrm{cyc}}(\widetilde{L}) \;:=\; \bigl\{\forall\, w_1 \ne w_2 \in \{a, b\}^{\le \widetilde{L}} : M^*(G^*(w_1, w_2)) < c\bigr\}
  \]
  \textup{(}abbreviated $\calG_{\mathrm{cyc}} := \calG_{\mathrm{cyc}}(L_{\max})$\textup{)} satisfies
  \begin{equation}
    \PP\bigl(\calG_{\mathrm{cyc}}(\widetilde{L})^c\bigr) \;\le\; 2\cdot 4^{\widetilde{L}+1}\sum_{s_1=0}^c \frac{(3\widetilde{L}^2)^{s_1}}{s_1!}\left(\frac{96 c^2 \widetilde{L}^6}{n}\right)^{\!c - s_1}.
  \end{equation}
  In particular, $\PP(\calG_{\mathrm{cyc}}^c) = \exp(-\Omega(n^{1/4}\ln n)) \le n^{-10}$ for all $n \ge N_0 = 2^{500}$. Moreover, for any integer $\widetilde{K} \ge 1$, on $\calG_{\mathrm{cyc}}(\widetilde{L}) \cap \calG_{\mathrm{pre}}(\widetilde{L}, \widetilde{K})$ every nonempty word $u$ of length $\le \widetilde{L}$ satisfies $|\Fix(\delta_u)| \le |u|c$, the cyclic-endpoint set $C_{\mathrm{cyc}}(W) := \{\delta_W(x) : x \text{ repeats a vertex along } W\}$ satisfies $|C_{\mathrm{cyc}}(W)| \le \binom{|W|+1}{2}|W|c \le \widetilde{L}^3 c$, and every pair $w_1 \ne w_2 \in \{a, b\}^{\le \widetilde{L}}$ obeys $|S(w_1, w_2)| \le 2\widetilde{L}\widetilde{K}c$.

**Proof.** 
*Part~(lem:cycles:det*.) Choose a spanning forest $T^*$ of the underlying simple undirected graph of $G^* := G^*(w_1, w_2)$ (retaining at most one edge per unordered pair of vertices). Its chord set $C^* := E(G^*) \setminus T^*$ has size $|C^*| = M^*(G^*)$. Because $T^*$ contains no simple cycle, self-loop, or parallel edge pair, each canonical cycle $O(y)$ contains at least one chord $e(y) = (v, c', v') \in C^*$, traversed at some step $t(y) < |w_{s(y)}|$ of walk $s(y) \in \{1, 2\}$.

Then $\delta_{w_{s(y)}[1..t(y)]}(y) = v$, so each of the at most $2L|C^*|$ triples $(e, t, s)$ has fiber inside $\delta_{w_s[1..t]}^{-1}(v)$ of size at most $K(w_1, w_2)$, giving the first bound in~(eq:cycles-det). When $w_2 = \varepsilon$, every $O(y)$ has Type~1a ($s = 1$) and $y = \delta_{w_1}(y) = \delta_{w_1[t+1..|w_1|]}(v)$ is uniquely determined by $(e, t)$, making $y \mapsto (e, t)$ injective into $C^* \times \{0, \dots, |w_1|-1\}$ and proving the second bound.

*Part~(lem:cycles:prob*.) Fix distinct $w_1, w_2 \in \{a, b\}^{\le L}$ with $L \le \widetilde{L}$, and suppose $M^*(G^*(w_1, w_2)) \ge c$. Build $H_0 := \emptyset$ and iteratively adjoin a cycle $O = O(y_i) \not\subseteq H_{i-1}$ until the first step $s$ with $M^*(H_s) \ge c$. At step $i$, let $v_+, e_+$ be the numbers of new vertices and new labeled edges, and let $d := \cc(H_{i-1}) - \cc(H_i) \ge -1$.

If $O$ is vertex-disjoint from $H_{i-1}$, then $d = -1$ and $e_+ = v_+$, so the increment $\Delta_i := M^*(H_i) - M^*(H_{i-1})$ equals $1$. Otherwise $O \setminus E(H_{i-1})$ decomposes into $m_i \ge \max(1, d+1)$ internally vertex-disjoint arcs whose endpoints lie in $V(H_{i-1})$, giving $e_+ = v_+ + m_i$ and $\Delta_i = m_i - d \ge 1$ with $m_i \ge \Delta_i$. Since $M^*(H_{s-1}) \le c - 1$ and $\Delta_i \ge 1$ for all $i$, we have $s \le c$ and $|V(H_{i-1})| \le 2cL$ prior to every step $i \le s$.

Moving all $s_1$ steps whose cycle is vertex-disjoint from the accumulated graph to the front of the sequence leaves every step's tuple $(v_+, e_+, m_i, d, \Delta_i)$ unchanged, because each moved cycle is vertex-disjoint from all prior cycles. Each of the $s_1$ disjoint steps ($d = -1, \Delta = 1$) is either a Type~1 cycle (at most $L(L+1)$ choices of $(s, r, t)$, expected count at most $n^k n^{-k} = 1$) or a Type~2 cycle (at most $L^2$ length pairs $(\ell_1, \ell_2)$, expected count at most $n^{\ell_1+\ell_2} n^{-(\ell_1+\ell_2)} = 1$). Since these $s_1$ components are unordered and pairwise vertex-disjoint, their joint first-moment contribution is at most $(3L^2)^{s_1}/s_1!$.

Each of the $s_2$ subsequent touching steps ($d \ge 0$, $m_j \ge \Delta_j \ge 1$) has at most $3L^2$ type and index choices, at most $(2L)^{2m_j}(2cL)^{2m_j}$ choices for the boundary positions and attachment vertices of its $m_j$ arcs, at most $n^{v_+}$ choices for its interior vertices, and probability $n^{-(v_+ + m_j)}$ for its $v_+ + m_j$ distinct new keys, contributing at most $3L^2(16 c^2 L^4/n)^{m_j} \le (48 c^2 L^6/n)^{m_j}$.

Let $M := \sum_{j=1}^{s_2} m_j \ge \sum_{j=1}^{s_2} \Delta_j \ge c - s_1$. Summing over $M \ge c - s_1$ and all at most $2^M$ compositions $(m_1, \dots, m_{s_2})$ of $M$ (using $96 c^2 \widetilde{L}^6/n \le 1/2$ to sum the geometric tail by a factor of $2$), and union-bounding over at most $4^{\widetilde{L}+1}$ ordered pairs $(w_1, w_2)$, gives~(eq:Gcyc-fail). Splitting the sum at $s_1 \ge c/2$ versus $s_1 < c/2$ yields $\PP(\calG_{\mathrm{cyc}}^c) = \exp(-\Omega(n^{1/4}\ln n)) \le n^{-10}$ for $n \ge N_0$. Finally, if a state $x$ repeats a vertex along $W$ at indices $0 \le i < j \le |W|$, then $x_i \in \Fix(\delta_{W[i+1..j]})$ and $\delta_W(x) = \delta_{W[j+1..|W|]}(x_i)$, so summing~(eq:cycles-det) over $0 \le i < j \le |W|$ gives $|C_{\mathrm{cyc}}(W)| \le \binom{|W|+1}{2}|W|c$.

## Inhomogeneous Random-Mapping Contraction and Phase~1

To contract $[n]$ to size $\delta_0\sqrt{n}$ while keeping almost all $b$-transitions unrevealed, we apply the two-stage word family $w_1 = a^m(ba^m)^{L'_1}$ introduced by Martinsson~\cite{Martinsson2023}. Conditioned on $\delta_a$, the composed map $g(x) := \delta_a^m(\delta_b(x))$ on $V' := \delta_a^m([n])$ is an inhomogeneous random mapping $G(V', p)$ distributed according to the non-uniform preimage weights of $\delta_a^m$. Part~(lem:inhom-map:mean) of Lemma~(lem:inhom-map) below is due to Martinsson~\cite[Theorem~3.1 and Proposition~3.4]{Martinsson2023}; we include a self-contained proof with the explicit constants $3\sqrt{N} + 2N/(k+2)$ needed to close our inductive modified log-Sobolev inequality in Theorem~(thm:phase1)(thm:phase1:mlsi).

Given a finite set $V$ of size $N \ge 1$ and a probability vector $p = (p_v)_{v \in V}$, write $f \sim G(V, p)$ for the random map $f : V \to V$ with independent coordinates $\PP(f(x) = v) = p_v$. Let $C(f)$ denote the set of cyclic vertices of $f$.

**Lemma (Mean contraction and local perturbation).** 
Let $V$ be a finite set of size $N \ge 1$ and $p$ a probability vector on $V$.

  
-  For $f \sim G(V, p)$ and every integer $k \ge 0$,
  \begin{equation}
    \EE\bigl[|f^k(V)|\bigr] \;\le\; 3\sqrt{N} + \frac{2N}{k+2}.
  \end{equation}
  
-  For every integer $k \ge 1$, if $f, f' : V \to V$ agree outside a single vertex $x \in V$, then
  \[
    \bigl||f^k(V)| - |(f')^k(V)|\bigr| \;\le\; R_x(f),
  \]
  where $R_x(f) \in \{1, \dots, k\}$ depends only on $f|_{V\setminus\{x\}}$ and satisfies $\{R_x(f) \ge r\} \subseteq \{x \in f^{r-1}(V)\}$ for every $r \in \{1, \dots, k\}$.

**Proof.** 
*Part~(lem:inhom-map:mean*.) We bound cyclic and non-cyclic vertices separately. First, summing over all directed cycles yields $\EE[|C(f)|] = \sum_{\emptyset \ne S \subseteq V} |S|! \prod_{v \in S} p_v$. Fixing all coordinates except $p_x, p_y$ ($x \ne y$) with $p_x + p_y$ held constant writes this expectation as $A p_x p_y + B(p_x + p_y) + C'$ with $A \ge 2! = 2$ (from $S = \{x, y\}$), which is strictly concave along the segment and uniquely maximized at $p_x = p_y$. By compactness of the simplex, the maximum occurs at the uniform distribution $p_v = 1/N$, where
\begin{align*}
  \EE\bigl[|C(f)|\bigr]
  &\;=\; \sum_{j=1}^N \prod_{i=1}^{j-1}\left(1 - \frac{i}{N}\right)
  \;\le\; \sum_{j=1}^\infty e^{-(j-1)^2/(2N)} \\
  &\;\le\; 1 + \int_0^\infty e^{-u^2/(2N)}\,du
  \;=\; 1 + \sqrt{\frac{\pi N}{2}} \;<\; 3\sqrt{N}.
\end{align*}

Next, define $q_0 := 0$, $q_{k+1} := e^{-(1-q_k)}$, and $y_k := 1 - q_k$ (with convention $0^0 := 1$). For $v \in V$ and $S \subseteq V$, write $d_f(v \to S) := \min\{i \ge 0 : f^i(v) \in S\}$ (infinite if $S$ is never reached). We prove by induction on $k \ge 0$ that for a uniformly random $\ell$-subset $S \subseteq V$ ($1 \le \ell \le N$) independent of $f$,
\begin{equation}
  \PP\bigl(\nexists\, v \in V : d_f(v \to S) = k\bigr) \;\ge\; q_k^\ell.
\end{equation}
The base $k = 0$ is $0 \ge 0$, and for $k \ge 1$ the case $\ell = N$ holds trivially ($1 \ge q_k^N$). For $k \ge 1$ and $1 \le \ell < N$, set $S' := \{v \in V \setminus S : f(v) \in S\}$. Conditioned on $S$, we have $|S'| \sim \Bin(N - \ell, p(S))$ with $p(S) := \sum_{v \in S} p_v$, and conditioned further on $|S'|$, the set $S'$ is uniform among $|S'|$-subsets of $V \setminus S$.

If $p(S) < 1$, resampling $f$ on $S'$ from $p|_{V\setminus S}/(1 - p(S))$ produces $g \sim G(V \setminus S, \cdot)$ independent of $S'$ such that $d_f(v \to S) = k$ if and only if $d_g(v \to S') = k - 1$. By the induction hypothesis (and probability $1 = q_{k-1}^0$ on $\{|S'| = 0\}$), the conditional probability given $S$ is at least $\EE[q_{k-1}^{|S'|} \mid S] = (1 - p(S)y_{k-1})^{N-\ell}$, which also holds when $p(S) = 1$ (where $S' = V \setminus S$, giving $0 = 0^{N-\ell}$ for $k = 1$ and $1 \ge q_{k-1}^{N-\ell}$ for $k \ge 2$).

By convexity of $u \mapsto (1 - u y_{k-1})^{N-\ell}$ and $\EE[p(S)] = \ell/N$, averaging over $S$ gives at least $(1 - \frac{\ell}{N}y_{k-1})^{N-\ell}$. Since $h(y) := (N - \ell)\ln(1 - \frac{\ell y}{N}) + \ell y$ satisfies $h(0) = 0$ and $h'(y) = \frac{\ell^2(1-y)}{N - \ell y} \ge 0$ on $[0, 1]$, we obtain $(1 - \frac{\ell}{N}y_{k-1})^{N-\ell} \ge e^{-\ell y_{k-1}} = q_k^\ell$, completing the induction for~(eq:noncyc-ind).

Every $x \in f^k(V) \setminus C(f)$ has some $v \in V$ with $d_f(v \to \{x\}) = k$, so setting $\ell = 1$ in~(eq:noncyc-ind) gives $\EE[|f^k(V)\setminus C(f)|] \le N y_k$. Finally, $e^y(1 - y/2) \le 1 + y/2$ for $y \ge 0$ implies $y_{k+1} = 1 - e^{-y_k} \le y_k/(1 + y_k/2)$, whence $1/y_{k+1} \ge 1/y_k + 1/2$ and $y_k \le 2/(k+2)$, yielding~(eq:inhom-mean).

*Part~(lem:inhom-map:pert*.) Let $B_x$ be the set of vertices $v \in V$ for which there exists $j \in \{0, \dots, k-1\}$ with $f^j(v) = x$, and for $v \in B_x$ let $j(v) := \min\{j \ge 0 : f^j(v) = x\}$. Because $f$ and $f'$ agree off $x$, both $B_x$ and $j(v)$ depend only on $f|_{V\setminus\{x\}}$.

The index set $J_x := \{j(v) : v \in B_x\}$ contains $0 = j(x)$ and is downward-closed (if $0 \le s \le j(v)$, then $s = j(f^{j(v)-s}(v)) \in J_x$), so $J_x = \{0, 1, \dots, R_x(f) - 1\}$ for an integer $R_x(f) \in \{1, \dots, k\}$ obeying $\{R_x(f) \ge r\} = \{r - 1 \in J_x\} \subseteq \{x \in f^{r-1}(V)\}$. Moreover, $f^k(V \setminus B_x) = (f')^k(V \setminus B_x)$, while $f^k(B_x) = \{f^{k-j}(x) : j \in J_x\}$ and $(f')^k(B_x) = \{(f')^{k-j}(x) : j \in J_x\}$ each have cardinality at most $R_x(f)$, proving $\bigl||f^k(V)| - |(f')^k(V)|\bigr| \le R_x(f)$.

Because the worst-case single-coordinate perturbation $R_x(f)$ can be as large as $k$, plain McDiarmid's inequality loses a factor of $k$ in the variance proxy and fails to concentrate $|f^k(V)|$ at $k \asymp n^{1/4}$ or $m = \lfloor n^{9/28}\rfloor$. Instead, the self-bounding relation $\sum_{x \in V} R_x(f)^2 \le \sum_{r=1}^k 2r|f^{r-1}(V)|$ closes an inductive modified log-Sobolev inequality (MLSI) with explicit integer constants. For $w_1 = a^m(ba^m)^{L'_1}$ with $L'_1 \asymp C_1\sqrt{n}/m$, the MLSI requires $n^{1/4} \ll m \ll n^{1/3}$ to trade the Stage-1 exponent $n/m^3$ against the Stage-2 exponent $m^2/(C_1^3\sqrt{n})$; shifting $m$ above the equal-exponent point $n^{3/10}$ to $m = \lfloor n^{9/28}\rfloor$ boosts the Stage-2 exponent from $n^{1/10}/C_1^3$ to $n^{1/7}/C_1^3$ (absorbing large $C_1^3$) while keeping the Stage-1 exponent $n^{1/28} \gg n^{0.02}\ln n$.

**Theorem (Inductive MLSI and Phase~1 concentration).** 
\leavevmode

  
-  *Universal exponential tail for $G(V, p)$.* Let $f \sim G(V, p)$ \textup{(}$|V| = N \ge 1$\textup{)}, and define $Z_k := |f^k(V)|$, $\mu_k := \EE[Z_k]$, and $A_k := (k+1)N + 2(k+1)^2\sqrt{N}$. For every $k \ge 0$,
  \begin{equation}
    \psi_k(\lambda) \;:=\; \ln\EE\bigl[e^{\lambda(Z_k - \mu_k)}\bigr] \;\le\; 6\lambda^2 A_k \qquad \forall\, \lambda \in \left[0,\, \frac{1}{16(k+1)^2}\right],
  \end{equation}
  and consequently, for every $t > 0$,
  \begin{equation}
    \PP(Z_k - \mu_k \ge t) \;\le\; \exp\!\left(-\min\!\left(\frac{t^2}{24 A_k},\; \frac{t}{32(k+1)^2}\right)\right).
  \end{equation}
  
-  *Balanced Phase~1 concentration.* Set $m := \lfloor n^{9/28}\rfloor$. For any $C_1 = C_1(n) \ge 10$ with $180\,C_1 \le \sqrt{m}$, put $L'_1 := \lceil C_1\sqrt{n}/m\rceil$, $w_1 := a^m(b a^m)^{L'_1}$, $V' := \delta_a^m([n])$, and $S_1 := \delta_{w_1}([n])$. Then $|w_1| = m + L'_1(m+1) \le C_1\sqrt{n} + 2m + L'_1 + 1$, the map $\delta_b$ is evaluated during $w_1$ exclusively on $V'$ \textup{(}so $(\delta_b(v))_{v \in [n]\setminus V'}$ remain i.i.d.\ $\Unif([n])$ given $(\delta_a, \delta_b|_{V'})$\textup{)}, and for every $n \ge 2^{100}$,
  \begin{equation}
  \begin{aligned}
    \PP\!\left(|V'| > \frac{2.60\,n}{m}\right) &\;\le\; \exp\!\left(-\frac{n^{1/28}}{72}\right), \\
    \PP\!\left(|S_1| > \frac{6.0\sqrt{n}}{C_1} \;\middle|\; \delta_a\right) &\;\le\; \exp\!\left(-\frac{n^{1/7}}{108\,C_1^3}\right)
  \end{aligned}
  \end{equation}
  whenever $\delta_a$ satisfies $|V'| \le 2.60\,n/m$.

**Proof.** 
*Part~(thm:phase1:mlsi*.) We induct on $k \ge 0$; at $k = 0$ we have $Z_0 = N = \mu_0$ and $\psi_0 \equiv 0$. Fix $k \ge 1$ and $s > 0$. By tensorization (subadditivity) of the entropy functional $\Ent(g) := \EE[g\ln g] - \EE[g]\ln\EE[g]$ over the independent coordinates $(f(x))_{x \in V}$,
\[
  \Ent\bigl(e^{s Z_k}\bigr) \;\le\; \sum_{x \in V} \EE\bigl[\Ent_x(e^{s Z_k})\bigr].
\]
Conditioned on $f^{(-x)}$, let $Y := Z_k(f)$ and $Y' := Z_k(f^{(x)})$ be independent copies obtained by resampling $f(x)$. Averaging the variational bound $\Ent_x(e^{sY}) \le \EE_x[e^{sY}(sY - sY' - 1) + e^{sY'}]$ over $Y'$ and symmetrizing gives
\begin{align*}
  \Ent_x(e^{sY})
  &\;\le\; \frac{s}{2}\EE_{x, x'}\bigl[(Y - Y')(e^{sY} - e^{sY'})\bigr] \\
  &\;=\; s\,\EE_{x, x'}\bigl[(Y - Y')(e^{sY} - e^{sY'})\ind_{Y > Y'}\bigr]
  \;\le\; s^2\EE_{x, x'}\bigl[e^{sY}(Y - Y')_+^2\bigr].
\end{align*}
By Lemma~(lem:inhom-map)(lem:inhom-map:pert), since $R_x(f)^2 = \sum_{r=1}^k (2r - 1)\ind[R_x(f) \ge r] \le \sum_{r=1}^k 2r\,\ind[x \in f^{r-1}(V)]$, summing over $x \in V$ yields
\[
  \sum_{x \in V}\bigl(Z_k(f) - Z_k(f^{(x)})\bigr)_+^2 \;\le\; \sum_{x \in V} R_x(f)^2 \;\le\; \sum_{r=1}^k 2r\,Z_{r-1}(f) \;=:\; W_k,
\]
and therefore $\Ent(e^{s Z_k}) \le s^2\EE[e^{s Z_k} W_k]$. Applying Kullback--Leibler duality in the form $\EE[e^{s Z_k}(4 s^2 W_k)] \le \Ent(e^{s Z_k}) + \EE[e^{s Z_k}]\ln\EE[e^{4 s^2 W_k}]$, dividing by $4$, and subtracting $\frac{1}{4}\Ent(e^{s Z_k})$ gives
\[
  \frac{d}{ds}\left(\frac{\psi_k(s)}{s}\right) \;=\; \frac{\Ent(e^{s Z_k})}{s^2 \EE[e^{s Z_k}]} \;\le\; \frac{1}{3 s^2}\ln\EE\bigl[e^{4 s^2 W_k}\bigr].
\]

Now let $s \in (0, \frac{1}{16(k+1)^2}]$, and set $\lambda_r := 8 s^2 k r$ for $1 \le r \le k$. Writing $4 s^2 W_k = \frac{1}{k}\sum_{r=1}^k \lambda_r Z_{r-1}$, convexity of $\exp$ yields $\EE[e^{4 s^2 W_k}] \le \max_{1 \le r \le k} \EE[e^{\lambda_r Z_{r-1}}]$. Because $\lambda_r r^2 = 8 s^2 k r^3 < \frac{1}{32} < \frac{1}{16}$ and $\lambda_r^2 \le \frac{1}{4}s^2$, applying the induction hypothesis~(eq:mlsi-mgf) at $r - 1$ together with Lemma~(lem:inhom-map)(lem:inhom-map:mean) ($\mu_{r-1} \le 3\sqrt{N} + \frac{2N}{r+1}$) gives
\begin{align*}
  \frac{1}{3}\ln\EE\bigl[e^{\lambda_r Z_{r-1}}\bigr]
  &\;\le\; \frac{1}{3}\left[8 s^2 k r\left(3\sqrt{N} + \frac{2N}{r+1}\right) + 6\left(\frac{s^2}{4}\right)\bigl(r N + 2 r^2\sqrt{N}\bigr)\right] \\
  &\;\le\; \frac{17.5}{3} s^2 k N + 9 s^2 k^2\sqrt{N} \;\le\; 6 s^2 A_k.
\end{align*}
Integrating $\frac{d}{ds}(\psi_k(s)/s) \le 6 A_k$ from $0$ to $\lambda$ proves~(eq:mlsi-mgf). Applying Markov's inequality at $\lambda = \min(\frac{t}{12 A_k}, \frac{1}{16(k+1)^2})$ yields~(eq:mlsi-tail).

*Part~(thm:phase1:conc*.) Inducting on $0 \le j \le L'_1$, the intermediate sets $V_j := \delta_{(ba^m)^j}(V')$ satisfy $V_j \subseteq \delta_a^m([n]) = V'$, so $\delta_b$ is queried only on $V'$ (which depends solely on $\delta_a$). Applying~(eq:mlsi-tail) to $\delta_a$ at $k = m$ with $t_1 := 0.59\,n/m$---using $\mu_m \le 3\sqrt{n} + \frac{2n}{m+2} \le 2.01\,n/m$ and $A_m \le 1.02\,mn$ for $n \ge 2^{100}$---gives the first inequality in~(eq:phase1-bounds).

Conditioned on $\delta_a$ with $N' := |V'| \le 2.60\,n/m$, the map $g(x) := \delta_a^m(\delta_b(x))$ on $V'$ has exact law $G(V', (|\delta_a^{-m}(v)|/n)_{v \in V'})$ and $S_1 = g^{L'_1}(V')$. The hypothesis $180\,C_1 \le \sqrt{m}$ ensures $3\sqrt{N'} < 0.03\sqrt{n}/C_1$, so Lemma~(lem:inhom-map)(lem:inhom-map:mean) gives $\EE[|S_1| \mid \delta_a] \le 3\sqrt{N'} + \frac{2N'}{L'_1+2} \le 5.23\sqrt{n}/C_1$ and $A_{L'_1} \le 2.64\,C_1 n^{3/2}/m^2$. Applying~(eq:mlsi-tail) at $t_2 := 0.77\sqrt{n}/C_1$ yields the second bound in~(eq:phase1-bounds).

## Prefix-Capped Concentration and Blue-Merge Subgraphs

To drive contraction below $\delta_0\sqrt{n}$ without introducing logarithmic overheads, we separate the automaton into an exposed *Blue* transition pool and a deferred *Red* pool. Fix a Blue density parameter $\theta \in (0, 1]$ and set $\beta_* := 1 + \theta^2$ and $\alpha := \theta^2/\beta_*$. Generate the Blue-revealed configuration $G_{\mathrm{blue}} := (\delta_a, \chi, \delta_b|_B)$ from $2n$ mutually independent random slots
\[
  \xi_{(v, a)} := \delta_a(v) \sim \Unif([n]), \qquad
  \xi_{(v, b)} := \bigl(\chi_v, \delta_b(v)\bigr) \quad (v \in [n]),
\]
where $\chi_v = \ind[v \in B] \sim \Bern(\theta)$ and $\delta_b(v) \sim \Unif([n])$ are independent, and $R := [n] \setminus B$ is the Red set. A state $x \in [n]$ is *$w$-blue-safe* for a word $w \in \{a, b\}^t$ if every $b$-step along its $w$-trajectory departs from $B$ (when $\theta = 1$, $B = [n]$ and every state is $w$-blue-safe). Denote by $\delta_{w,\mathrm{blue}}^{-1}(z) := \{v \in [n] : v \text{ is } w\text{-blue-safe and } \delta_w(v) = z\} \subseteq \delta_w^{-1}(z)$ its blue-safe preimage.

For an unordered pair $\{x, y\} \in \binom{[n]}{2}$ and a word $u \in \{a, b\}^d$ ($d \ge 1$), let $I_{x,y,u} \in \{0, 1\}$ indicate that $x$ and $y$ are both $u$-blue-safe, $\delta_u(x) = \delta_u(y)$, and the $2d+1$ vertices $x_0, \dots, x_{d-1}, y_0, \dots, y_{d-1}, x_d$ along their two $u$-trajectories are pairwise distinct. Define the blue-merge edge sets, graph, and summary statistics
\begin{align*}
  E'_u &\;:=\; \bigl\{\{x, y\} : I_{x,y,u} = 1\bigr\}, &
  H'_d &\;:=\; \Bigl([n],\; \bigcup_{u \in \{a,b\}^d} E'_u\Bigr), &
  X_{x,y} &\;:=\; \sum_{u \in \{a,b\}^d} I_{x,y,u}, \\
  S_d &\;:=\; \sum_{\{x,y\}} X_{x,y}, &
  R_d &\;:=\; \sum_{\{x,y\}} \binom{X_{x,y}}{2}, &
  D_x &\;:=\; \sum_{y \ne x} X_{x,y},
\end{align*}
and $Q_d := \sum_{x=1}^n \deg_{H'_d}(x)^2 \le \sum_{x=1}^n D_x^2$. Denote by $\#_b(u)$ the number of occurrences of $b$ in a word $u \in \{a, b\}^d$, and let $\PP_\alpha(u) := (1-\alpha)^{d-\#_b(u)}\alpha^{\#_b(u)} = \theta^{2\#_b(u)}/\beta_*^d$ be the tilted word distribution on $\{a, b\}^d$. Here $\beta_* = 1 + \theta^2$ and $\alpha = \theta^2/\beta_*$ are chosen because each $b$-step of a blue-safe pair merge requires both trajectories to depart from $B$ (contributing factor $\theta^2$), so $\EE[|E'_u|] \propto \theta^{2\#_b(u)} = \beta_*^d\PP_\alpha(u)$; tilting the word law to $\alpha = \theta^2/(1+\theta^2)$ aligns $\PP_\alpha(u)$ proportionally with merge counts so that Phase~2's fallback distribution remains nonnegative.

**Lemma (Moments of the blue-merge graph).** 
Let $\theta \in (0, 1]$, $\beta_* = 1 + \theta^2$, and $d \ge 1$.

  
-  *First moment.* For $n \ge 2d + 1$, $\EE[S_d] = \frac{n}{2}\beta_*^d\prod_{j=1}^{2d}(1 - j/n)$; in particular, $\frac{5}{12}n\beta_*^d \le \EE[S_d] \le \frac{1}{2}n\beta_*^d$ whenever $d(2d+1) \le n/6$.
  
-  *Double-witness bound.* For all $x \ne y$ and distinct $u, v \in \{a, b\}^d$, $\EE[I_{x,y,u}I_{x,y,v}] \le \EE[I_{x,y,u}](\frac{1}{n} + \frac{6d^4}{n^2})$; hence $\EE[R_d] \le \frac{1}{4}\beta_*^d 2^d(1 + \frac{6d^4}{n}) \le \frac{1}{2}\beta_*^d 2^d$ whenever $6d^4 \le n$.
  
-  *Degree second moment.* For $n \ge 4$ and $6d^4 \le n$,
  \[
    \EE[Q_d] \;\le\; \EE\!\left[\sum_{x=1}^n D_x^2\right]
    \;\le\; \frac{2}{2 + \theta^2 - \theta}\,n\beta_*^{2d} + (2 + d^2)n\beta_*^d + (2 + 11d^4)\beta_*^d 2^d.
  \]
  At $\theta = 3/4$ \textup{(}$\beta_* = 25/16$\textup{)}, if $(2 + 11d^4)2^d \le 0.14\,n\beta_*^d$, then $\EE[\sum_{x=1}^n D_x^2] \le 4.27\,n\beta_*^{2d}$.

**Proof.** 
*Part~(lem:blue-moments:first*.) Selecting $(x_1, \dots, x_{d-1}, y_1, \dots, y_{d-1}, x_d)$ from $[n]\setminus\{x, y\}$ in $(n-2)\cdots(n-2d)$ ways specifies $2d$ distinct source vertices with independent transitions, each $a$-step contributing probability $n^{-2}$ and each $b$-step contributing $(\theta/n)^2$. Thus $\EE[I_{x,y,u}] = \frac{\theta^{2\#_b(u)}}{n}\prod_{j=2}^{2d}(1 - j/n)$. Summing over $\binom{n}{2}$ pairs and using $\sum_{u \in \{a,b\}^d} \theta^{2\#_b(u)} = \beta_*^d$ gives the identity; the lower bound follows from $\prod_{j=1}^{2d}(1 - j/n) \ge 1 - d(2d+1)/n \ge 5/6$.

*Parts~(lem:blue-moments:double* and~\ref{lem:blue-moments:deg2).} Both follow from a two-branch sequential reveal. Write $I_u := I_{x,y,u}$ and let $I_v$ denote the second merge indicator ($I_{x,y,v}$ in Part~(lem:blue-moments:double), or $I_{x,z,v}$ in Part~(lem:blue-moments:deg2)). Denote trajectory slices by $a_{i..j} := (a_i, \dots, a_j)$, and write $\tilde{x}_0, \dots, \tilde{x}_d$ and $\tilde{y}_0, \dots, \tilde{y}_d$ (respectively $z_0, \dots, z_d$) for the $v$-trajectories from $x$ and $y$ (respectively $z$).

Condition on $I_u = 1$, which fixes a set $A$ of $2d+1$ distinct vertices whose $2d$ revealed source slots are distinct (and satisfy $\xi_{(w,a)} \perp\!\!\!\perp \xi_{(w,b)}$). For any second word $v \in \{a, b\}^d$ with $\ell := |\lcp(u, v)|$, let $B_1$ and $B_2$ be the unrevealed prefixes of the two $v$-trajectories up to step $d - 1$, and define the avoidance events $E_i := \{B_i \cap A = \emptyset\}$ for $i \in \{1, 2\}$.

On $\{I_v = 1\}$, revealing $B_1$ and then $B_2$ cannot self-repeat or cross each other prior to hitting $A$, so every step before hitting $A$ is fresh. If $q_1$ bounds $\PP(E_1^c \cap \{I_v = 1\} \mid I_u = 1)$ and $q_2$ bounds $\PP(E_2^c \cap \{I_v = 1\} \mid I_u = 1, A, B_1)$, then on $E_i$ the final edge of $B_i$ is fresh and merges with probability at most $1/n$, giving
\begin{equation}
\begin{aligned}
  \PP\bigl((E_1^c \cup E_2^c) \cap \{I_v = 1\} \;\big|\; I_u = 1\bigr) &\;\le\; q_1 q_2 + \frac{q_1 + q_2}{n}, \\
  \PP(I_v = 1 \mid I_u = 1) &\;\le\; \frac{1}{n} + \frac{q_1}{n} + q_1 q_2,
\end{aligned}
\end{equation}
the second inequality coming from the partition $E_1 \sqcup (E_1^c \cap E_2) \sqcup (E_1^c \cap E_2^c)$.

For~(lem:blue-moments:double) ($x \ne y$, $u \ne v$), take $B_1 := \tilde{x}_{\ell+1..d-1}$ and $B_2 := \tilde{y}_{\ell+1..d-1}$ (empty if $\ell = d-1$). Each prefix takes at most $d-1$ fresh steps, each hitting $A$ with probability $(2d+1)/n$, so $q_1, q_2 \le (d-1)(2d+1)/n \le 2d^2/n$. By~(eq:two-branch), $\PP(I_{x,y,v} = 1 \mid I_{x,y,u} = 1) \le \frac{1}{n} + \frac{2d^2 + 4d^4}{n^2} \le \frac{1}{n} + \frac{6d^4}{n^2}$, and summing over $u \ne v$ and $\{x, y\}$ gives $\EE[R_d] \le \frac{1}{4}\beta_*^d 2^d(1 + 6d^4/n) \le \frac{1}{2}\beta_*^d 2^d$.

For~(lem:blue-moments:deg2), expand $\sum_{x=1}^n D_x^2 = 2 S_d + 4 R_d + \sum_{x,y,z\text{ distinct}}\sum_{u,v} I_{x,y,u}I_{x,z,v}$. Fix distinct $x, y, z$ and condition on $I_{x,y,u} = 1$. When $u = v$, only $B_1 = z_{0..d-1}$ is unrevealed and $I_{x,z,u} = 1$ forbids $B_1 \cap x_{0..d}$, so $B_1$ can meet $A$ only at $\{y_1, \dots, y_{d-1}\}$ at $t = 0$ (probability $(d-1)/(n-2)$) or at $\{y_0, \dots, y_{d-1}\}$ at $t \in [1, d-1]$ (at most $d(d-1)/n$); thus $q_1 \le d^2/n$ (for $6d^4 \le n$) and $\PP(I_{x,z,u} = 1 \mid I_{x,y,u} = 1) \le (1 + d^2)/n$, summing to at most $(1 + d^2)n\beta_*^d$.

When $u \ne v$, write $u = p c u'$ and $v = p \bar{c} v'$ with $|p| = \ell$, $c \ne \bar{c}$, and $k_0 := \#_b(p)$, $k_1 := \#_b(u')$, $k_2 := \#_b(v')$. Set $B_1 := z_{0..d-1}$ ($q_1 \le \frac{2d-1}{n-2} + \frac{(d-1)(2d+1)}{n} \le 3d^2/n$) and $B_2 := \tilde{x}_{\ell+1..d-1}$ ($q_2 \le 2d^2/n$). On $E_1 \cap E_2$, choosing $(\tilde{x}_{\ell+1..d-1}, z_{1..d-1}, \tilde{x}_d)$ in at most $n^{2d-1-\ell}$ ways consumes $2d - \ell$ fresh slots (the slot $\xi_{(x_\ell, \bar{c})}$ is fresh because $\bar{c} \ne c$ and all sources in $A$ are distinct), so the joint probability satisfies $\PP(\{I_{x,y,u} = 1\} \cap E_1 \cap E_2 \cap \{I_{x,z,v} = 1\}) \le \theta^{3k_0 + 2 + 2k_1 + 2k_2}/n^2$; summing over $(x, y, z)$ and $(p, c, u', v')$ yields
\[
  2\theta^2 n\sum_{\ell=0}^{d-1}(1+\theta^3)^\ell\beta_*^{2(d-1-\ell)}
  \;\le\; \frac{2\theta^2}{\beta_*^2 - (1+\theta^3)}\,n\beta_*^{2d}
  \;=\; \frac{2}{2 + \theta^2 - \theta}\,n\beta_*^{2d}.
\]
On $E_1^c \cup E_2^c$, the first bound in~(eq:two-branch) contributes at most $q_1 q_2 + (q_1 + q_2)/n \le 11d^4/n^2$, summing to at most $11d^4\beta_*^d 2^d$. Adding $2\EE[S_d] \le n\beta_*^d$ and $4\EE[R_d] \le 2\beta_*^d 2^d$ establishes the general inequality; at $\theta = 3/4$, $\frac{32}{29} + \sup_{d \ge 1}\frac{2+d^2}{(25/16)^d} + 0.14 < 1.11 + 3.02 + 0.14 = 4.27$.

To apply McDiarmid's inequality to statistics of $H'_d$ and tilted walks without incurring worst-case degree-$\Omega(n)$ perturbations, we truncate every trajectory indicator by a uniform prefix-preimage cap $K$ and recover the uncapped functionals on $\calG_{\mathrm{pre}}(D, K)$.

**Lemma (Prefix-capped bounded differences).** 
For integers $K \ge 1$ and $t \ge 1$, define for $x \in [n]$ and $w \in \{a, b\}^t$ the prefix-capped indicator
\[
  J_{x,w,\mathrm{blue}}^K \;:=\; \ind\Bigl[x \text{ is } w\text{-blue-safe and } \forall\, 1 \le j \le t,\; \bigl|\delta_{w[1..j],\mathrm{blue}}^{-1}(x_j)\bigr| \le K\Bigr].
\]
For $u \in \{a, b\}^d$, define $I_{x,y,u}^K := I_{x,y,u}J_{x,u,\mathrm{blue}}^K J_{y,u,\mathrm{blue}}^K$, let $F_d^K$ count unordered pairs $\{x, y\}$ admitting some $u \in \{a, b\}^d$ with $I_{x,y,u}^K = 1$, and set $E_u^{\prime K} := |\{\{x, y\} : I_{x,y,u}^K = 1\}|$, $D_x^K := \sum_{y \ne x}\sum_u I_{x,y,u}^K$, $Q_d^K := \sum_{x=1}^n (D_x^K)^2$, $f_t^K(x) := \sum_{w \in \{a,b\}^t}\PP_\alpha(w)J_{x,w,\mathrm{blue}}^K \in [0, 1]$, and $Z_{t,2}^K := \frac{1}{n}\sum_{x=1}^n f_t^K(x)^2$. Under any single-slot change $\xi_{(v, c)} \to \xi'_{(v, c)}$:

  
-  For each fixed $w \in \{a, b\}^t$, the set $S_{\mathrm{old}}(w)$ of starts $x \in [n]$ with $J_{x,w,\mathrm{blue}}^{K,\mathrm{old}} = 1$ that either traverse $(v, c)$ in the old configuration or lose $J^K = 1$ via a new prefix preimage exceeding $K$ has size $|S_{\mathrm{old}}(w)| \le (t + \binom{t+1}{2})K \le 2t^2 K$; symmetrically $|S_{\mathrm{new}}(w)| \le 2t^2 K$, and every $x \notin S_{\mathrm{old}}(w) \cup S_{\mathrm{new}}(w)$ with $J^K = 1$ keeps the exact same $w$-trajectory.
  
-  The capped functionals satisfy
  \[
    |\Delta F_d^K| \;\le\; d^2 2^d K^2, \qquad
    |\Delta E_u^{\prime K}| \;\le\; 2d^2 K^2, \qquad
    |\Delta Q_d^K| \;\le\; 4d^2 4^d K^3, \qquad
    |\Delta Z_{t,2}^K| \;\le\; \frac{4t^2 K}{n}.
  \]

**Proof.** 
*Part~(lem:prefix-cap:traj*.) An old-capped start $x$ can traverse $(v, c)$ at some step $r \in \{0, \dots, t-1\}$ with $w_{r+1} = c$ in at most $tK$ ways. If $x$ avoids $(v, c)$ in the old configuration, its trajectory $x_0, \dots, x_t$ is unchanged, so $J^K$ drops from $1$ to $0$ only if some prefix preimage $\delta_{w[1..j],\mathrm{blue}}^{-1}(x_j)$ ($1 \le j \le t$) gains a new trajectory that first uses $(v, c)$ at some step $r < j$ with $w_{r+1} = c$. Each pair $(r, j)$ fixes $x_j = \delta_{w[r+2..j]}^{\mathrm{new}}(\xi'_{(v,c)})$ uniquely (at most $\binom{t+1}{2}$ choices) and leaves at most $K$ old-capped starts $x$ reaching $x_j$, giving $|S_{\mathrm{old}}(w)| \le (t + \binom{t+1}{2})K = \frac{t(t+3)}{2}K \le 2t^2 K$. The same bound holds symmetrically for $S_{\mathrm{new}}(w)$.

*Part~(lem:prefix-cap:diff*.) For a fixed $u \in \{a, b\}^d$, a pair $\{x, y\}$ with $I_{x,y,u}^{K,\mathrm{old}} = 1$ and $I_{x,y,u}^{K,\mathrm{new}} = 0$ must have at least one endpoint in $S_{\mathrm{old}}(u)$ and both endpoints sharing the same $u$-image $x_d$, which has at most $K$ old-capped $u$-preimages. Weighting by $u$ having $u_{r+1} = c$ ($2^{d-1}$ words per step $r$) bounds the total lost (and symmetrically gained) triples $(\{x, y\}, u)$ by $\Lambda_d := (d + \binom{d+1}{2})2^{d-1}K^2 \le d^2 2^d K^2$.

Hence $|\Delta F_d^K| \le \Lambda_d$ and $|\Delta E_u^{\prime K}| \le 2d^2 K^2$. Since $D_x^K \le 2^d K$ deterministically, we obtain $\sum_{x=1}^n ((D_x^{\prime K})^2 - (D_x^K)^2) \le 2^{d+1}K \cdot 2\Lambda_d \le 4d^2 4^d K^3$. Finally, averaging $|S_{\mathrm{old}}(w)|, |S_{\mathrm{new}}(w)| \le 2t^2 K$ over $w \sim \PP_\alpha^{\otimes t}$ bounds $\sum_{x=1}^n (f_t^{\prime K}(x) - f_t^K(x))_+ \le 2t^2 K$ (and similarly for losses), so $a^2 - b^2 \le 2(a - b)_+$ on $[0, 1]$ yields $|\Delta Z_{t,2}^K| \le 4t^2 K/n$.

To use $H'_d$ inside Phase~2's exact-law coupling, we prune high-degree vertices ($> 500\beta_*^d$) to form $H''_d$---keeping the conditional probability of a second merge edge incident to a winning pair $O(1/r_m)$ for Theorem~(thm:rn-coupling)(thm:rn-coupling:rn)'s Radon--Nikodym cancellation---and partition $E(H''_d)$ by lexicographically minimal witness word $\tilde{E}''_u$ so each edge has a unique witness. For Phase~3's dense blue pair-synchronization (Part~(thm:blue-conc:dense)), we instead switch to $p_0 = n^{-0.15}$ and $d_1 = \lfloor 1.15\log_2 n\rfloor$, balancing $\beta_*^{d_1}/n \asymp n^{0.15} \gg 1$ (making almost all pairs blue-synchronizable) against preserving enough fresh Red vertices for deferred-$\delta_b$ shots.

**Theorem (Blue-merge concentration and dense pair-sync).** 
Let $n \ge N_0 = 2^{500}$, and let $K \ge 1$ be any preimage cap \textup{(}taking $K := K_{\mathrm{pair}}$ in the base $n \ge N_0$ ledger\textup{)} satisfying $\PP(\calG_{\mathrm{pre}}(D, K)^c) \le n^{-12}$ at the relevant horizon $D$.

  
-  *Single-pool blue-merge event $\calG_{\mathrm{blue*}(D)$ \textup{(}$\theta = 3/4, \beta_* = 25/16, \alpha = 9/25$\textup{)}.} For any $\delta_0 \in (0, 1/4]$, set $D_{\max}(\delta_0) := \lceil 2\log_{\beta_*}((\log_2 n)/\delta_0)\rceil + 35$ \textup{(}abbreviating $\calG_{\mathrm{blue}}(\delta_0) := \calG_{\mathrm{blue}}(D_{\max}(\delta_0))$\textup{)}. Whenever $1 \le D \le 0.30\log_2 n$, outside $\calG_{\mathrm{pre}}(D, K)^c$ and additional McDiarmid failure probability at most
  \[
    D\exp\!\left(-\frac{0.0009\,n\beta_*^{2D}}{D^4 4^D K^4}\right)
    + D\exp\!\left(-\frac{3.7^2 n\beta_*^{4D}}{16 D^4 16^D K^6}\right)
    + 2^{D+1}\exp\!\left(-\frac{0.0025\,n(9/16)^{2D}}{4 D^4 K^4}\right)
  \]
  \textup{(}which is $\le n^{-10}$ at $K = K_{\mathrm{pair}}$\textup{)}, the event $\calG_{\mathrm{blue}}(D)$ holds that simultaneously for all $1 \le d \le D$ and all $u \in \{a, b\}^d$,
  \begin{equation}
    |E(H'_d)| \;\ge\; 0.45\,n\beta_*^d, \qquad
    Q_d \;\le\; 8\,n\beta_*^{2d}, \qquad
    |E'_u| \;\le\; 0.55\,n\beta_*^d\,\PP_\alpha(u).
  \end{equation}
  On $\calG_{\mathrm{blue}}(D)$, deleting all vertices $v$ of degree exceeding $500\beta_*^d$ in $H'_d$ removes at most $Q_d/(500\beta_*^d) \le 0.016\,n\beta_*^d$ edges. The resulting degree-pruned subgraph $H''_d \subseteq H'_d$ satisfies $\max_v \deg_{H''_d}(v) \le 500\beta_*^d$, $|E(H''_d)| \ge 0.43\,n\beta_*^d$, and $\sum_v \deg_{H''_d}(v)^2 \le 8\,n\beta_*^{2d}$. Defining the canonical min-lex partition $E(H''_d) = \bigsqcup_{u \in \{a,b\}^d}\tilde{E}''_u$ by
  \[
    \tilde{E}''_u \;:=\; \bigl\{e \in E(H''_d) : \min_{\mathrm{lex}}\{w : I_{e,w} = 1\} = u\bigr\},
  \]
  we have $|\tilde{E}''_u| \le 0.55\,n\beta_*^d\,\PP_\alpha(u)$ for every $u \in \{a, b\}^d$.
  
-  *Direct two-color dense pair-sync.* Put $p_0 := n^{-0.15}$, $\theta := 1 - p_0$, and $d_1 := \lfloor 1.15\log_2 n\rfloor$, and define the $G_{\mathrm{blue}}$-measurable set of ordered pairs
  \[
    S_{d_1}^{\mathrm{ord}} \;:=\; \bigl\{(x, y) \in [n]^2 : x = y \text{ or } \exists\, u \in \{a, b\}^{d_1}\text{ blue-safe with } \delta_u(x) = \delta_u(y)\bigr\}.
  \]
  Then
  \[
    \PP\Bigl(\bigl|[n]^2 \setminus S_{d_1}^{\mathrm{ord}}\bigr| > 2n^{1.88} \;\text{ and }\; \calG_{\mathrm{pre}}(d_1, K)\Bigr)
    \;\le\; \exp\!\left(-\frac{n^{0.46}}{4 d_1^4 K^4}\right) \qquad \bigl(\le n^{-10} \text{ at } K = K_{\mathrm{pair}}\bigr).
  \]

**Proof.** 
On $\calG_{\mathrm{pre}}(d, K)$, the capped and uncapped indicators coincide ($I^K = I$), so $F_d^K = |E(H'_d)|$, $E_u^{\prime K} = |E'_u|$, and $Q_d^K = \sum_x D_x^2 \ge Q_d$, whereas $F_d^K \le |E(H'_d)|$ holds everywhere. Over the $2n$ independent slots $\xi_{(v,c)}$, one-sided McDiarmid's inequality gives $\PP(f - \EE f \ge s) \le \exp(-s^2/(n c^2))$ (and similarly for $\EE f - f$) whenever each single-slot change moves $f$ by at most $c$.

*Part~(thm:blue-conc:pool*.) For $1 \le d \le D \le 0.30\log_2 n$ and $n \ge N_0$, Lemma~(lem:blue-moments)(lem:blue-moments:first)--(lem:blue-moments:double) gives $\EE[S_d] \ge 0.499\,n\beta_*^d$ and $\EE[F_d^K] \ge \EE[S_d] - \EE[R_d] - n^2\PP(\calG_{\mathrm{pre}}(d, K)^c) \ge 0.48\,n\beta_*^d$, while Lemma~(lem:blue-moments)(lem:blue-moments:deg2) gives $\EE[Q_d^K] \le 4.3\,n\beta_*^{2d}$ and $\EE[E_u^{\prime K}] \le 0.50\,n\theta^{2\#_b(u)}$.

Applying McDiarmid's inequality with Lemma~(lem:prefix-cap)(lem:prefix-cap:diff) at $(s, c) = (0.03\,n\beta_*^d,\, d^2 2^d K^2)$ for $F_d^K$, $(3.7\,n\beta_*^{2d},\, 4d^2 4^d K^3)$ for $Q_d^K$, and $(0.05\,n\theta^{2\#_b(u)},\, 2d^2 K^2)$ for $E_u^{\prime K}$ (using $\theta^{2\#_b(u)} \ge (9/16)^D$), and union-bounding over $1 \le d \le D$ and $u \in \{a, b\}^d$, yields~(eq:Gblue-bounds) and the degree-pruning bounds.

*Part~(thm:blue-conc:dense*.) Deterministically, $|[n]^2 \setminus S_{d_1}^{\mathrm{ord}}| \le 2(\binom{n}{2} - F_{d_1}^K)$. At $\theta = 1 - p_0$, we have $\beta_* = 2(1 - p_0 + \frac{1}{2}p_0^2)$, $(2/\beta_*)^{d_1} \le 1 + 2d_1 p_0$, and $2^{d_1} > \frac{1}{2}n^{1.15}$. For each $\{x, y\} \in \binom{[n]}{2}$, Lemma~(lem:blue-moments)(lem:blue-moments:first) gives $\EE[X_{x,y}] = \frac{\beta_*^{d_1}}{n}\prod_{j=2}^{2d_1}(1 - j/n) \ge \frac{1}{3}n^{0.15}$, and Lemma~(lem:blue-moments)(lem:blue-moments:double) gives
\begin{align*}
  \frac{\EE[X_{x,y}^2]}{(\EE[X_{x,y}])^2}
  &\;\le\; \frac{1}{\EE[X_{x,y}]} + \left(\frac{2}{\beta_*}\right)^{\!d_1}\left(1 + \frac{6d_1^4}{n}\right)\prod_{j=2}^{2d_1}\left(1 - \frac{j}{n}\right)^{\!-1} \\
  &\;\le\; 1 + 3(d_1+1)n^{-0.15} + \frac{12d_1^4}{n} \;\le\; 1 + \frac{1}{2}n^{-0.12}.
\end{align*}
By Paley--Zygmund, $\PP(X_{x,y} = 0) \le 1 - (\EE[X_{x,y}])^2/\EE[X_{x,y}^2] \le \frac{1}{2}n^{-0.12}$, so $\EE[\binom{n}{2} - F_{d_1}^K] \le \frac{1}{2}n^{1.88}$. One-sided McDiarmid at $s = \frac{1}{2}n^{1.88}$ and $c = d_1^2 n^{1.15}K^2$ (Lemma~(lem:prefix-cap)(lem:prefix-cap:diff)) completes the proof.

## \texorpdfstring{$B_0$
{B0}-Excision Dobrushin Mixing and Chronological-Bernstein Resolvent}

In Phase~2, the algorithm queries $\delta_b(u)$ on a growing revealed Red set $U_{\mathrm{rev}} \subseteq R$. Controlling how much $U_{\mathrm{rev}}$ distorts subsequent random-word trajectories faces two distinct obstructions. First, the four-walk variance of the stationary collision norm is $\Omega(t^4/n^3)$ at logarithmic horizons $t = O(\log n\log\log n)$, which blocks plain Chebyshev concentration at the $O(n^{-4})$ or $O(n^{-10})$ scale; we overcome this without vertex excision by applying prefix-capped McDiarmid concentration in Lemma~(lem:walk-conc). Second, pointwise mixing and pad-escape bounds are broken by local traps: a Blue singleton sink (occurring with probability $\frac{3}{4n} + O(n^{-2})$) traps a walk killed on unrevealed Red $b$-steps with probability $1$ identically (forcing exact $\ell^\infty$ norm and spectral radius $1$), while avoiding vertex excision altogether at $O(n^{-4})$ failure would require escaping directly from neighborhoods of tree-excess $4$ or $5$ at prohibitively large depths. We resolve this pointwise barrier in Theorem~(thm:mixing) by excising the small set of vertices whose local forward neighborhood has tree-excess at least $3$ or meets a singleton sink, establishing uniform Dobrushin contraction outside the excised set via a decoupled two-stage leaf reveal, and then bounding the resolvent shift in Theorem~(thm:resolvent) via chronological Bernstein concentration on the deferred Red draws.

Fix the single-pool parameters $p := 1/4$, $\theta := 3/4$, $\beta_* := 25/16$, $\alpha := 9/25 = 0.36$, $1-\alpha = 0.64$, and $\gamma_\alpha := \alpha^2 + (1-\alpha)^2 = 337/625 = 0.5392$ (noting $(1-\gamma_\alpha)^{-1} = 625/288 < 2.1702$). Set $D_\nu := 110$, $s_1 := 26$, and in the base $n \ge N_0 = 2^{500}$ ledger define
\begin{equation}
\begin{aligned}
  s_2 &\;:=\; \lceil 2.25\ln\ln n\rceil + 41, &
  R_0 &\;:=\; s_1 + s_2, \\
  K_0 &\;:=\; \bigl\lceil 2(R_0+1)^2\bigl((R_0+2)\ln 2 + 13\ln n\bigr)\bigr\rceil, &
  h_2 &\;:=\; \lceil 1.13\log_2 n\rceil + 8, \\
  t_0 &\;:=\; s_2 + 1 + h_2, &
  t_* &\;:=\; R_0 + 1 + h_2, \\
  t_{\mathrm{early}} &\;:=\; 70(t_* + 1), &
  k_{\mathrm{mix}} &\;:=\; \lceil 0.80\ln\ln n\rceil + 19, \\
  t_1 &\;:=\; k_{\mathrm{mix}}t_*, &
  \tau &\;:=\; \frac{1000}{n}, \\
  M_{\mathrm{ben}} &\;:=\; \frac{1}{110{,}000\,n\ln n}, &
  K_Z &\;:=\; 6\cdot 2^{2R_0+2}K_0.
\end{aligned}
\end{equation}
In~(eq:mix-params), $h_2 = \lceil 1.13\log_2 n\rceil + 8$ ensures $n\gamma_\alpha^{h_2} \ll 1$ (since $1/\log_2(1/\gamma_\alpha) \approx 1.122$), $s_2 = \lceil 2.25\ln\ln n\rceil + 41$ ensures $(0.64)^{s_2+1}\tau < M_{\mathrm{ben}}$ (since $2.25\ln(1/0.64) > 1$), and Lemma~(lem:preimage) yields $\PP(\calG_{\mathrm{pre}}(R_0, K_0)^c) \le n^{-12}$.

Let $A_c(x, y) := \ind[\delta_c(x) = y]$ for $c \in \{a, b\}$, and for $S \subseteq [n]$ write $D_S := \diag(\ind_S)$. Define the $n \times n$ transition and sub-Markov matrices
\begin{align*}
  P_\alpha &\;:=\; (1-\alpha)A_a + \alpha A_b, &
  M_{B,\alpha} &\;:=\; (1-\alpha)A_a + \alpha D_B A_b, \\
  Q_U &\;:=\; (1-\alpha)A_a + \alpha D_{B\cup U} A_b, &
  Q_U^{(-Z)} &\;:=\; D_{[n]\setminus Z} Q_U D_{[n]\setminus Z}
\end{align*}
for $U \subseteq R$ and $Z \subseteq [n]$. Here $P_\alpha$ is the transition matrix of a single $\PP_\alpha$-step, while the sub-Markov matrices $M_{B,\alpha}$, $Q_U$, and $Q_U^{(-Z)}$ govern walks killed upon taking a $b$-step out of $R$, out of $R \setminus U$, and additionally upon visiting $Z$, respectively. Set the row distributions $\mu_r^T := \frac{1}{n}\ind^T P_\alpha^r$ and $\nu_d^T := \frac{1}{n}\ind^T M_{B,\alpha}^d$, the functionals $Z_{d,2} := \frac{1}{n}\sum_{x=1}^n (M_{B,\alpha}^d\ind)(x)^2$ and $R_2(h) := \frac{1}{n}\sum_{x=1}^n \|P_\alpha^h(x, \cdot)\|_2^2$, and the finite-horizon resolvents
\[
  \psi_{B,L'} \;:=\; \sum_{m=0}^{L'} M_{B,\alpha}^m\ind, \qquad
  \psi_{U,L'} \;:=\; \sum_{m=0}^{L'} Q_U^m\ind, \qquad
  \Delta\psi_{U,L'} \;:=\; \psi_{U,L'} - \psi_{B,L'} \;\ge\; 0.
\]

To decouple the stationary weight $\mu_{t_1}(v)$ from the fresh transition $\delta_b(v)$ in Theorem~(thm:resolvent), we delete the single edge $(v, b)$ via $P_\alpha^{(-v, b)} := P_\alpha - \alpha e_v e_{\delta_b(v)}^T$ and track the resulting deleted return mass $H_{t_1}$ by setting
\[
  \underline{\mu}_{t_1}(v) \;:=\; \frac{1}{n}\bigl(\ind^T (P_\alpha^{(-v, b)})^{t_1}\bigr)(v), \qquad
  H_{t_1} \;:=\; \sum_{v=1}^n \bigl(\mu_{t_1}(v) - \underline{\mu}_{t_1}(v)\bigr).
\]
To control the heavy-tail mass discarded above Bennett's truncation cap $M_{\mathrm{ben}}$ in Theorem~(thm:mixing) while keeping single-slot bounded differences small for McDiarmid in Lemma~(lem:walk-conc), define the $2$-Lipschitz ramp
\[
  g_\tau(u) \;:=\;
  \begin{cases}
    0, & 0 \le u \le \tau/2, \\
    2(u - \tau/2), & \tau/2 < u \le \tau, \\
    u, & u > \tau,
  \end{cases}
\]
and set $G_\tau(h) := \frac{1}{n}\sum_{x,y \in [n]} g_\tau(P_\alpha^h(x, y))$. Finally, for $x \in [n]$ and $r \ge 1$, let $\calG_x^{\mathrm{lab}}(r) = (V_r(x), E_r(x))$ be the depth-$r$ forward BFS labeled directed subgraph from $x$ (querying outgoing transitions of $V_{r-1}(x)$), with tree-excess $\tx(\calG_x^{\mathrm{lab}}(r)) := |E_r(x)| - |V_r(x)| + 1 \ge 0$.

**Lemma (Two-walk concentration and backward-$L^2$ bounds).** 
Set $K := K_{\mathrm{pre}}$ and let $1 \le L' \le L_{\max}$.

  
-  *Two-walk expectations.* For all integers $n \ge 2$, $r, h \ge 1$, and $d \ge 0$,
  \begin{align*}
    \EE\bigl[n\|\mu_r\|_2^2\bigr] &\;\le\; \frac{1 - \gamma_\alpha^{r+1}}{1 - \gamma_\alpha} + \frac{8(r+1)^4}{n}, &
    \EE\bigl[n R_2(h)\bigr] &\;\le\; n\gamma_\alpha^h + \frac{1 - \gamma_\alpha^h}{1 - \gamma_\alpha} + \frac{8 h^4}{n}, \\
    \EE[H_r] &\;\le\; \frac{r(r+1)}{2n}, &
    \EE\bigl[n\|\nu_d\|_2^2\bigr] &\;\le\; 2.58\,(0.91)^{2d} + \frac{8(d+1)^4}{n}.
  \end{align*}
  
-  *Concentration and telescoping.* For every $n \ge N_0 = 2^{500}$, outside $\calG_{\mathrm{pre}}(L_{\max}, K)^c$, each of the five events
  \begin{gather*}
  \begin{aligned}
    \calG_{L^2} &\;:=\; \Bigl\{\max_{0 \le r \le t_1} n\|\mu_r\|_2^2 \le 2.22\Bigr\}, &
    \calG_{G_\tau} &\;:=\; \bigl\{G_\tau(h_2) \le 0.0032\bigr\}, \\
    \calG_{\mathrm{red}} &\;:=\; \Bigl\{\min_{r \in \{h_2, t_1\}} \mu_r(R) \ge 0.247\Bigr\}, &
    \calG_{\mathrm{ret}} &\;:=\; \bigl\{H_{t_1} \le 0.002\bigr\},
  \end{aligned} \\[4pt]
    \calE_\nu \;:=\; \Bigl\{\forall\, 0 \le d < D_\nu : n\|\nu_d\|_2^2 \le 2.60\,(0.91)^{2d}\Bigr\} \in \sigma(G_{\mathrm{blue}})
  \end{gather*}
  fails with probability at most $n^{-10}$ \textup{(}total at most $5n^{-10}$\textup{)}. Moreover, for every $\varepsilon_{\mathrm{rev}} > 0$, on the intersection $\calE_\nu \cap \{\sum_{d=D_\nu}^{L_{\max}} Z_{d,2}^{1/2} \le 12.0\,(0.91)^{D_\nu}\}$, every subset $U \subseteq [n]$ with $|U| \le \varepsilon_{\mathrm{rev}}n$ obeys
  \begin{align}
    \frac{1}{n}\ind^T M_{B,\alpha}^d\ind_U &\;\le\; 1.62\,(0.91)^d\sqrt{\varepsilon_{\mathrm{rev}}} \qquad (0 \le d < D_\nu),  \\
    \sum_{d=0}^{L'}\frac{1}{n}\ind^T M_{B,\alpha}^d\ind_U &\;\le\; 18.0\sqrt{\varepsilon_{\mathrm{rev}}} + 12.0\,(0.91)^{D_\nu},  \\
    \max_{0 \le d \le L'}\frac{1}{n}\ind^T\bigl(Q_U^d - M_{B,\alpha}^d\bigr)\ind &\;\le\; \alpha\bigl(18.0\sqrt{\varepsilon_{\mathrm{rev}}} + 12.0\,(0.91)^{D_\nu}\bigr). 
  \end{align}

**Proof.** 
*Part~(lem:walk-conc:means*.) For $n\|\mu_r\|_2^2$ and $n\|\nu_d\|_2^2$, reveal two independent random walks $(X_1, W_1)$ and $(X_2, W_2)$ from i.i.d.\ uniform starts sequentially, letting $c_1, c_2$ count their respective vertex collisions with previously visited vertices. Coalescing at time $r$ requires $c_2 \ge 1$. On $\{c_1 = 0, c_2 = 1\}$, Walk~1 is a simple path, so Walk~2's unique collision must hit $X_1(j)$ at step $j$ (probability at most $1/n$) and then match the remaining letters $W_2[j+1..r] = W_1[j+1..r]$.

For $\mu_r$ this contributes weight $\gamma_\alpha^{r-j}$, summing over $0 \le j \le r$ to $(1 - \gamma_\alpha^{r+1})/(1-\gamma_\alpha)$. For $\nu_d$, the $2j$ distinct pre-merge vertices pay blue-safety factor $(1 - \alpha + \alpha\theta)^{2j} = (0.91)^{2j}$ while the $d - j$ shared post-merge steps pay $((1-\alpha)^2 + \alpha^2\theta)^{d-j} = (0.5068)^{d-j}$, summing to at most $(0.91)^{2d}/(1 - 0.5068/0.8281) < 2.58\,(0.91)^{2d}$. Meanwhile, $\PP(c_1 + c_2 \ge 2) \le 8(r+1)^4/n^2$.

For $n R_2(h)$, separate $W_1 = W_2$ (contributing $n\gamma_\alpha^h$) from $W_1 \ne W_2$, putting $k := |\lcp(W_1, W_2)| < h$. Reveal Walk~1 along $W_1$ from $X \sim \Unif([n])$ ($c_1$ collisions, labeled graph $G_1$), then reveal Walk~2 along $W_2[k+1..h]$ starting from $X^{(1)}(k)$ ($c_2$ collisions).

If $c_2 = 0$, every fresh edge permanently leaves $V(G_1)$, so merging at time $h$ forces Walk~2 to stay inside $E(G_1)$ and requires $X^{(1)}(k)$ to have out-degree $2$ in $G_1$. That is impossible when $c_1 = 0$ ($G_1$ is a path) and also when $c_1 = 1$: if Walk~1 exits its cycle at step $t'_2$ from its unique out-degree-$2$ vertex $z$ via letter $c_{\mathrm{exit}}$ (with the cycle-continuing letter denoted $c_{\mathrm{cyc}} \ne c_{\mathrm{exit}}$), reaching $X^{(1)}(h)$ inside $E(G_1)$ at step $h$ forces Walk~2 to take $(z, c_{\mathrm{exit}})$ at step $t'_2$, whereas $k = t'_2 - 1$ takes $c_{\mathrm{cyc}}$ at $t'_2$ and $k < t'_2 - 1$ takes $c_{\mathrm{exit}}$ at $k+1 < t'_2$. Thus $(c_1, c_2) = (0, 1)$ contributes at most $(1-\gamma_\alpha^h)/((1-\gamma_\alpha)n)$, and $c_1 + c_2 \ge 2$ contributes at most $8h^4/n^2$.

For $H_r$, let $I_{\mathrm{ret}}(x, w)$ indicate that there exists $0 \le j < r$ with $\delta_{w[1..j]}(x) = \delta_w(x)$ and $w_{j+1} = b$, so $H_r = \frac{1}{n}\sum_{x, w}\PP_\alpha(w)I_{\mathrm{ret}}(x, w)$. Any contributing pair $(x, w)$ creates a first vertex repetition at some step $j \in \{1, \dots, r\}$ (probability at most $j/n$), summing to $r(r+1)/(2n)$.

*Part~(lem:walk-conc:events*.) Define prefix-capped surrogates $P_h^K, \tilde{\mu}_h^K, G_\tau^K, H_h^K, \nu_d^K$ by multiplying every walk indicator by $J_{x,w,\mathrm{blue}}^K$ (with $\theta = 1$ for $P_\alpha$ and $\theta = 3/4$ for $M_{B,\alpha}$). Each surrogate is bounded above by its uncapped counterpart and agrees with it on $\calG_{\mathrm{pre}}(L_{\max}, K)$. By Lemma~(lem:prefix-cap)(lem:prefix-cap:traj), for each word $w$ of length $h$ every $x \notin S_{\mathrm{old}}(w) \cup S_{\mathrm{new}}(w)$ has unchanged contribution, yielding the single-slot bounded differences $\sum_x \|\Delta P_h^K(x, \cdot)\|_1 \le 4h^2 K$, $|\Delta(n\|\tilde{\mu}_h^K\|_2^2)|, |\Delta(n\|\nu_h^K\|_2^2)| \le 8h^2 K^2/n$, $|\Delta G_\tau^K(h)| \le 8h^2 K/n$, and $|\Delta H_h^K| \le 2h^2 K/n$.

Since $g_\tau(u) \le u^2/\tau$, Part~(lem:walk-conc:means) gives $\EE[G_\tau^K(h_2)] \le \EE[n R_2(h_2)]/(n\tau) < 2.20/1000 = 0.0022$. One-sided McDiarmid's inequality (with exponents at least $\frac{0.0004\,n}{64 t_1^4 K^4} - \ln(t_1+1)$, $\frac{10^{-6}n}{64 h_2^4 K^2}$, $\frac{10^{-6}n}{4 t_1^4 K^2}$, and $\frac{(0.02\cdot 0.91^{2D_\nu})^2 n}{64 D_\nu^4 K^4} - \ln D_\nu$), together with Hoeffding's inequality over $\chi$ conditioned on $\calG_{L^2}$ ($2\exp(-1.8\times 10^{-5}n/2.22)$ for $\mu_r(R)$), bounds each of the five failure probabilities by at most $n^{-10}$ for $n \ge N_0$.

Finally, Cauchy--Schwarz on $\calE_\nu$ yields $\frac{1}{n}\ind^T M_{B,\alpha}^d\ind_U \le \|\nu_d\|_2\sqrt{|U|} \le \sqrt{2.60}\,(0.91)^d\sqrt{\varepsilon_{\mathrm{rev}}} < 1.62\,(0.91)^d\sqrt{\varepsilon_{\mathrm{rev}}}$ for $0 \le d < D_\nu$, proving~(eq:nu-CS). For $d \ge D_\nu$, Cauchy--Schwarz gives $\frac{1}{n}\ind^T M_{B,\alpha}^d\ind_U \le \frac{1}{n}\ind^T M_{B,\alpha}^d\ind \le Z_{d,2}^{1/2}$; summing~(eq:nu-CS) over $0 \le d < D_\nu$ (using $1.62/(1-0.91) = 18.0$) and adding the tail gives~(eq:nu-sum). Expanding the telescoping identity $Q_U^d - M_{B,\alpha}^d = \sum_{j=0}^{d-1} M_{B,\alpha}^j(\alpha D_U A_b)Q_U^{d-1-j}$ and using $A_b Q_U^{d-1-j}\ind \le \ind$ gives~(eq:Q-minus-M).

To prove uniform mixing off $B_0$, we decouple the excision radius into $R_0 = s_1 + s_2$: the first $s_1$ steps deterministically escape any sink-free $\tx \le 2$ neighborhood into the tree-like set $S_\star$, and every vertex in $S_\star$ has $2^{s_2}$ depth-$s_2$ leaves whose fresh outgoing transitions concentrate the next $h_2$ steps around $\mu_{h_2}$ via Bennett's inequality.

**Theorem ($B_0$-excision mixing and pad escape).** 
Define the singleton-sink set $Z_{\mathrm{sink}} := \{v \in [n] : \delta_a(v) = \delta_b(v) = v\}$ and the excised set
\[
  B_0 \;:=\; \bigl\{x \in [n] : \tx(\calG_x^{\mathrm{lab}}(R_0)) \ge 3 \;\text{ or }\; Z_{\mathrm{sink}} \cap V_{R_0}(x) \ne \emptyset\bigr\}.
\]
There exists an event $\calG_{\mathrm{mix}}$ with $\PP(\calG_{\mathrm{mix}}^c) = O(n^{-10})$ \textup{(}and explicitly $\frac{L_{\max}+1}{3\times 10^{-6}}\PP(\calG_{\mathrm{mix}}^c) \le n^{-4.5}$ for all $n \ge N_0 = 2^{500}$\textup{)} on which:

  
-  $|B_0| \le K_Z$, every $x \in [n]\setminus B_0$ satisfies $\|P_\alpha^{t_*}(x, \cdot) - \mu_{h_2}\|_{\TV} \le 0.101$, and
  \begin{equation}
    (L_{\max} + 1)\|\mu_{t_1} - \mu_{t_1+1}\|_{\TV} \;\le\; 2\times 10^{-6}.
  \end{equation}
  
-  Simultaneously for every subset $U \subseteq R$ with $|U| \le 10^{-5}n$, the set $Z := B_0$ satisfies $|Z| \le K_Z$ and
  \begin{equation}
    \max_{x \in [n]\setminus Z}\Bigl(\bigl(Q_U^{(-Z)}\bigr)^{t_{\mathrm{early}}}\ind\Bigr)(x) \;\le\; 0.929^{70} \;<\; 0.0058.
  \end{equation}

**Proof.** 
We first bound $|B_0|$ via disjoint depth-$R_0$ balls and prove deterministic escape from $\tx \le 2$ neighborhoods outside $B_0$. Fix integers $r_{\mathrm{sink}}, r_{\mathrm{tx}} \ge 2$ (setting $r_{\mathrm{sink}} := 10$ and $r_{\mathrm{tx}} := 6$ in the base $n \ge N_0$ ledger). A union bound gives $\PP(|Z_{\mathrm{sink}}| \ge r_{\mathrm{sink}}) \le \binom{n}{r_{\mathrm{sink}}}n^{-2r_{\mathrm{sink}}} \le (r_{\mathrm{sink}}!\,n^{r_{\mathrm{sink}}})^{-1}$.

For any unordered $r_{\mathrm{tx}}$-set $\{x_1, \dots, x_{r_{\mathrm{tx}}}\} \subseteq [n]$, reveal $\calG_{x_1}^{\mathrm{lab}}(R_0), \dots, \calG_{x_{r_{\mathrm{tx}}}}^{\mathrm{lab}}(R_0)$ sequentially, aborting the depth-$R_0$ BFS from $x_i$ if it hits $W_{<i} := \bigcup_{j<i} V_{R_0}(x_j)$. Because $\calG_{x_j}^{\mathrm{lab}}(R_0)$ queries only outgoing edges of $V_{R_0-1}(x_j) \subseteq V_{R_0}(x_j)$, prior to aborting every queried transition out of $[n]\setminus W_{<i}$ (at most $2(2^{R_0}-1) < M_{R_0} := 2^{R_0+1}$ queries) is i.i.d.\ $\Unif([n])$ and creates a surplus edge inside the discovered set with probability at most $M_{R_0}/n$. Thus
\begin{multline*}
  \PP\Bigl(V_{R_0}(x_i) \cap W_{<i} = \emptyset \;\text{ and }\; \tx\bigl(\calG_{x_i}^{\mathrm{lab}}(R_0)\bigr) \ge 3
  \;\Big|\; \calG_{x_1}^{\mathrm{lab}}(R_0), \dots, \calG_{x_{i-1}}^{\mathrm{lab}}(R_0)\Bigr) \\
  \;\le\; \binom{M_{R_0}}{3}\left(\frac{M_{R_0}}{n}\right)^{\!3} \;\le\; \frac{M_{R_0}^6}{6 n^3}.
\end{multline*}
Summing over $\binom{n}{r_{\mathrm{tx}}} \le n^{r_{\mathrm{tx}}}/r_{\mathrm{tx}}!$ sets bounds the probability of the event $\calE_{\mathrm{tx}}^c$ that $r_{\mathrm{tx}}$ pairwise vertex-disjoint $\tx \ge 3$ depth-$R_0$ balls exist by $\frac{1}{r_{\mathrm{tx}}!}(2^{6(R_0+1)}/(6n^2))^{r_{\mathrm{tx}}}$. On $\{|Z_{\mathrm{sink}}| < r_{\mathrm{sink}}\} \cap \calE_{\mathrm{tx}} \cap \calG_{\mathrm{pre}}(R_0, K_0)$, selecting a maximal pairwise-disjoint family $\{V_{R_0}(x_i)\}_{i=1}^r$ ($r \le r_{\mathrm{tx}} - 1$) inside $\{x : \tx(\calG_x^{\mathrm{lab}}(R_0)) \ge 3\}$ forces every $\tx \ge 3$ depth-$R_0$ ball to intersect $\bigcup_{i=1}^r V_{R_0}(x_i)$ (at most $(r_{\mathrm{tx}}-1)2^{R_0+1}$ vertices, each having fewer than $2^{R_0+1}K_0$ depth-$\le R_0$ preimages). Therefore
\[
  |B_0| \;<\; \bigl((r_{\mathrm{tx}}-1)2^{2R_0+2} + (r_{\mathrm{sink}}-1)2^{R_0+1}\bigr)K_0,
\]
which is strictly less than $K_Z$ at $r_{\mathrm{tx}} = 6, r_{\mathrm{sink}} = 10$.

Now fix $x \in [n]\setminus B_0$. Write $G := \calG_x^{\mathrm{lab}}(R_0)$, let $T$ be its BFS spanning tree, and let $S_{\mathrm{sur}} := E(G)\setminus E(T)$ be its surplus edges ($|S_{\mathrm{sur}}| \le 2$), with source set $U_{\mathrm{sur}}$. Set $S_\star := \{y \in [n] : \tx(\calG_y^{\mathrm{lab}}(s_2)) = 0\}$ and let $V_{\mathrm{anc}} := \Anc_G(U_{\mathrm{sur}})$ be the set of vertices in $G$ that can reach $U_{\mathrm{sur}}$ inside $G$. Every $z \in V_{\mathrm{anc}}$ has $\dist_G(x, z) \le R_0 - 1$, and every $y \in V_{s_1}(x) \setminus V_{\mathrm{anc}}$ lies in $S_\star$ (its depth-$s_2$ neighborhood lies inside $G$ and contains no surplus edge); hence any length-$s_1$ walk from $x$ ending outside $S_\star$ must remain inside $V_{\mathrm{anc}}$.

If $x \in V_{\mathrm{anc}}$, then $T[V_{\mathrm{anc}}]$ spans $G[V_{\mathrm{anc}}]$. Letting $n_0, n_1, n_2$ count vertices of $V_{\mathrm{anc}}$ with out-degree $0, 1, 2$ in $G[V_{\mathrm{anc}}]$ and $S_{\mathrm{in}} := S_{\mathrm{sur}} \cap E(G[V_{\mathrm{anc}}])$, counting edges yields $n_1 + 2n_2 = (n_0 + n_1 + n_2) - 1 + |S_{\mathrm{in}}|$. Since every out-degree-$0$ vertex in $V_{\mathrm{anc}}$ must belong to $U_{\mathrm{sur}}$ and emit an edge in $S_{\mathrm{sur}}\setminus S_{\mathrm{in}}$, we have $n_0 \le |S_{\mathrm{sur}}\setminus S_{\mathrm{in}}|$, whence $n_2 \le |S_{\mathrm{sur}}| - 1 \le 1$.

If $n_2 = 0$, then $P_\alpha^{s_1}(x, [n]\setminus S_\star) \le (0.64)^{s_1}$. If $n_2 = 1$, the unique out-degree-$2$ vertex $v^* \in V_{\mathrm{anc}} \subseteq V_{R_0}(x)$ is not in $Z_{\mathrm{sink}}$, so at least one outgoing edge of $v^*$ leaves $v^*$. Consequently, $\Theta_k := \max_{u \in V_{\mathrm{anc}}} P_\alpha^k(u, V_{\mathrm{anc}})$ obeys
\[
  \Theta_k \;\le\; \max\bigl(0.64\,\Theta_{k-1} + 0.36\cdot 0.64\,\Theta_{k-2},\; 0.36\,\Theta_{k-1} + 0.64^2\Theta_{k-2},\; 0.64\,\Theta_{k-2}\bigr),
\]
whose largest characteristic root is $\rho := \frac{1}{2}(0.64 + \sqrt{0.64^2 + 4(0.36)(0.64)}) \approx 0.896888$. Therefore
\begin{equation}
  P_\alpha^{s_1}(x, [n]\setminus S_\star) \;\le\; \frac{1}{\rho}\rho^{s_1} \;=\; \rho^{25} \;<\; 0.066.
\end{equation}

We next reveal the outgoing transitions of the depth-$s_2$ leaf set to obtain Dobrushin contraction and $B_0$-killed pad escape. For any subset $V_{s_2} \subseteq [n]$ of cardinality $2^{s_2}$, set $\calF_{V_{s_2}} := \sigma(\{(\delta_a(z), \delta_b(z)) : z \notin V_{s_2}\})$, $K_{V_{s_2}} := (D_{[n]\setminus V_{s_2}}P_\alpha)^{h_2}$, and $\bar{\mu}_{V_{s_2}}(y) := \frac{1}{n}\sum_{v=1}^n K_{V_{s_2}}(v, y) \le \mu_{h_2}(y)$; both $K_{V_{s_2}}$ and $\bar{\mu}_{V_{s_2}}$ are strictly $\calF_{V_{s_2}}$-measurable.

On the $\calF_{V_{s_2}}$-measurable event $\{x \in S_\star,\; L_{s_2}(x) = V_{s_2}\}$ (where $L_{s_2}(x)$ is the depth-$s_2$ leaf set of the tree $\calG_x^{\mathrm{lab}}(s_2)$), the $2^{s_2+1}$ outgoing transitions $(\delta_c(u))_{u \in V_{s_2},\, c \in \{a,b\}}$ are i.i.d.\ $\Unif([n])$ independent of $\calF_{V_{s_2}}$. Each leaf-step weight $\widehat{w}(u, c) := P_\alpha^{s_2}(x, u)((1-\alpha)\ind_{c=a} + \alpha\ind_{c=b}) \le (0.64)^{s_2+1}$ obeys
\[
  \frac{\widehat{w}(u, c)\,\tau}{M_{\mathrm{ben}}} \;\le\; (0.64)^{42}\cdot 1.1\times 10^8\,(\ln n)^{1 - 2.25\ln(25/16)} \;<\; 0.80 \;<\; 1.
\]
Define the truncated lower kernel and discarded mass
\begin{align*}
  P_0^{t_0}(x, y) &\;:=\; \sum_{u \in V_{s_2},\, c \in \{a,b\}} \widehat{w}(u, c)\,K_{V_{s_2}}\bigl(\delta_c(u), y\bigr)\,\ind\bigl[\widehat{w}(u, c)\,K_{V_{s_2}}(\delta_c(u), y) \le M_{\mathrm{ben}}\bigr] \\
  &\;\le\; P_\alpha^{t_0}(x, y), \\
  q(x) &\;:=\; 1 - \sum_{y=1}^n P_0^{t_0}(x, y) \;\le\; D_2(x) + D_3(x),
\end{align*}
where $D_j(x) := \sum_{u \in V_{s_2}, c} \widehat{w}(u, c) f_{j, V_{s_2}}(\delta_c(u))$ for the $\calF_{V_{s_2}}$-measurable functions $f_{2, V_{s_2}}(v) := 1 - (K_{V_{s_2}}\ind)(v) \le \sum_{r=0}^{h_2-1}(P_\alpha^r\ind_{V_{s_2}})(v)$ and $f_{3, V_{s_2}}(v) := \sum_{y=1}^n g_\tau(K_{V_{s_2}}(v, y)) \in [0, 1]$ (using that $K_{V_{s_2}}(\delta_c(u), y) > M_{\mathrm{ben}}/\widehat{w}(u, c) > \tau$ implies $g_\tau(K_{V_{s_2}}) = K_{V_{s_2}}$).

Conditioned on $\calF_{V_{s_2}}$ on $\{x \in S_\star, L_{s_2}(x) = V_{s_2}\}$, we have $\EE[P_0^{t_0}(x, y) \mid \calF_{V_{s_2}}] \le \bar{\mu}_{V_{s_2}}(y)$ and conditional variance at most $M_{\mathrm{ben}}\bar{\mu}_{V_{s_2}}(y)$. Bennett's inequality at deviation $a := 0.015(\bar{\mu}_{V_{s_2}}(y) + 1/n)$ gives exponent at least $\frac{0.015^2}{2.01 M_{\mathrm{ben}} n} > 12.3\ln n$ (union over $n^2$ pairs $(x, y)$: $< n^{-10.3}$), and Hoeffding's inequality on $D_2(x), D_3(x)$ at deviation $0.0005$ gives exponent at least $\frac{5\times 10^{-7}}{\gamma_\alpha^{s_2+1}} > 12\ln n$.

Let $\calG_{\mathrm{mix}}$ be the intersection of these Bennett and Hoeffding events with $\calG_{\mathrm{pre}}(L_{\max}, K_{\mathrm{pre}})$, $\calG_{\mathrm{pre}}(R_0, K_0)$, $\calG_{L^2}$, $\calG_{G_\tau}$, $\calG_{\mathrm{red}}$, $\{|Z_{\mathrm{sink}}| < r_{\mathrm{sink}}\}$, and $\calE_{\mathrm{tx}}$. By Lemma~(lem:preimage), Lemma~(lem:walk-conc)(lem:walk-conc:events), and the disjoint-ball bound established above, we have $\PP(\calG_{\mathrm{mix}}^c) = O(n^{-10})$ and $(L_{\max}+1)\PP(\calG_{\mathrm{mix}}^c) \le 3\times 10^{-6} n^{-4.5}$ for all $n \ge N_0$.

On $\calG_{\mathrm{mix}}$, we have $\EE[D_2(x) \mid \calF_{V_{s_2}}] \le h_2\sqrt{2.22\cdot 2^{s_2}/n} \le 0.00025$ and $\EE[D_3(x) \mid \calF_{V_{s_2}}] \le G_\tau(h_2) \le 0.0032$ (since $0 \le K_{V_{s_2}} \le P_\alpha^{h_2}$ and $g_\tau$ is nondecreasing). Thus every $y \in S_\star$ obeys $q(y) < 0.0045$, $P_0^{t_0}(y, z) \le 1.015\,\bar{\mu}_{V_{s_2}}(z) + \frac{0.015}{n} \le 1.015\,\mu_{h_2}(z) + \frac{0.015}{n}$, and consequently $\|P_\alpha^{t_0}(y, \cdot) - \mu_{h_2}\|_{\TV} \le 0.0345$. Combining this with~(eq:escape-Sstar) gives $\|P_\alpha^{t_*}(x, \cdot) - \mu_{h_2}\|_{\TV} \le 0.0345 + 0.066 < 0.101$ for every $x \in [n]\setminus B_0$.

By the triangle inequality, any two distributions $\pi, \pi'$ on $[n]$ satisfy $\|\pi^T P_\alpha^{t_*} - \pi^{\prime T} P_\alpha^{t_*}\|_{\TV} \le 0.202\,\|\pi - \pi'\|_{\TV} + \pi(B_0) + \pi'(B_0)$. Iterating $k_{\mathrm{mix}}$ times from $\mu_0$ and $\mu_1$ and bounding $\mu_r(B_0) \le |B_0|K_{\mathrm{pre}}/n$ (using $2/(1-0.202) < 3$) yields $(L_{\max}+1)\|\mu_{t_1} - \mu_{t_1+1}\|_{\TV} \le (L_{\max}+1)(0.202^{k_{\mathrm{mix}}} + 3 K_Z K_{\mathrm{pre}}/n) \le 2\times 10^{-6}$, establishing~(eq:stat-drift) and completing Part~(thm:mixing:dob).

For Part~(thm:mixing:pad), fix any $U \subseteq R$ with $|U| \le 10^{-5}n$ and put $A := Q_U^{(-B_0)} \le Q_U \le P_\alpha$. On $\calG_{\mathrm{mix}}$, $\mu_{h_2}(B \cup U) \le 1 - 0.247 + \sqrt{2.22\times 10^{-5}} < 0.7578$, so every $y \in S_\star$ satisfies
\[
  P_\alpha^{t_0}(y, R \setminus U) \;>\; 1 - \bigl(0.0045 + 1.015\cdot 0.7578 + 0.015\bigr) \;>\; 0.2113.
\]
Any path from $y$ to $R\setminus U$ of length $t_0$ followed by letter $b$ is killed by $Q_U$ (or earlier by $B_0$), so $(A^{t_0+1}\ind)(y) \le 1 - 0.36(0.2113) < 0.92395$. Applying~(eq:escape-Sstar) gives $(A^{t_*+1}\ind)(x) \le 0.92395 + 0.066(1 - 0.92395) < 0.929$ for every $x \in [n]\setminus B_0$; iterating $70$ times yields~(eq:pad-escape).

The resolvent shift $\Delta\psi_{U,L'}$ measures the excess expected survival time before a $\PP_\alpha$-walk exits $B \cup U$ on a $b$-step caused by the revealed Red vertices $U$. In Theorem~(thm:resolvent), substituting the $(v, b)$-deleted weights $\underline{\mu}_{t_1}(v)$ into the resolvent identity and padding all chronologically revealed Red targets into a fixed-length i.i.d.\ uniform tape produces a single $L$-independent bound valid uniformly across every adaptive reveal set $U_{\mathrm{rev}}^{(t)}$.

**Theorem (Chronological-Bernstein resolvent bound).** 
Let $\mu := \mu_{t_1}$ and $S_2 := \|\mu_{t_1}\|_2^2$. Fix a deterministic horizon $L_{\mathrm{tot}} \ge 1$ and a deferred-decisions filtration $(\calF_t)_{t=0}^{L_{\mathrm{tot}}}$ with independent auxiliary randomness $\Omega$, $\sigma(G_{\mathrm{blue}}) \subseteq \calF_0$, an initial revealed set $U_0 \subseteq R$ measurable in $\sigma(G_{\mathrm{blue}}, \Omega)$, and each subsequent reveal batch $\Delta U^{(t)} \subseteq R \setminus U_{\mathrm{rev}}^{(t-1)}$ determined strictly before querying $(\delta_b(u))_{u \in \Delta U^{(t)}}$ \textup{(}where $U_{\mathrm{rev}}^{(t)} := U_0 \cup \bigcup_{s=1}^t \Delta U^{(s)}$\textup{)}. For any $\varepsilon_{\mathrm{rev}}$ satisfying $75(L_{\max}+1)^2(\ln n)/n \le \varepsilon_{\mathrm{rev}} \le 10^{-5}$, define the $L$-independent $\calF_t$-measurable event
\begin{align*}
  \calG_{\mathrm{res}}(t) &\;:=\;
  \Bigl\{\EE\bigl[(n S_2 - 2.22)_+ \mid \calF_t\bigr] \le 0.05\Bigr\}
  \cap \Bigl\{\EE\bigl[(0.247 - \mu(R))_+ \mid \calF_t\bigr] \le 0.004\Bigr\} \\
  &\qquad\cap \Bigl\{\EE\bigl[(H_{t_1} - 0.002)_+ \mid \calF_t\bigr] \le 0.002\Bigr\} \\
  &\qquad\cap \Bigl\{\EE\bigl[\bigl((L_{\max}+1)\|\mu_{t_1} - \mu_{t_1+1}\|_{\TV} - 2\times 10^{-6}\bigr)_+ \mid \calF_t\bigr] \le 3\times 10^{-6}\Bigr\} \\
  &\qquad\cap \Bigl\{|U_{\mathrm{rev}}^{(t)}| \le \varepsilon_{\mathrm{rev}}n \implies \frac{1}{n}\sum_{u \in U_{\mathrm{rev}}^{(t)}}\psi_{B, L_{\max}}\bigl(\delta_b(u)\bigr)^2 \le 144\,\varepsilon_{\mathrm{rev}}\Bigr\}.
\end{align*}
Then for every such $\varepsilon_{\mathrm{rev}}$ and all $n \ge N_0 = 2^{500}$:

  
-  $\PP(\calG_{\mathrm{res}}(t) \text{ holds for all } t \in [0, L_{\mathrm{tot}}]) \ge 1 - O(n^{-9})$ \textup{(}and explicitly $\ge 1 - 2n^{-4.5}$ for all $n \ge N_0$\textup{)}.
  
-  On $\calG_{\mathrm{res}}(t) \cap \{|U_{\mathrm{rev}}^{(t)}| \le \varepsilon_{\mathrm{rev}}n\}$, simultaneously for every $1 \le L \le L_{\max} - 1$,
  \begin{equation}
    \frac{1}{n}\ind^T\bigl(\psi_{U_{\mathrm{rev}}^{(t)}, L+1} - \psi_{B, L+1}\bigr) \;\le\; 78\sqrt{\varepsilon_{\mathrm{rev}}} + 10^{-4}.
  \end{equation}

**Proof.** 
*Part~(thm:resolvent:prob*.) For the first four conjuncts, apply Doob's maximal inequality to the nonnegative submartingales $\EE[X \mid \calF_t]$ using Lemma~(lem:walk-conc)(lem:walk-conc:events) (unconditional failure at most $2n^{-10}$ including $\calG_{\mathrm{pre}}^c$) and Theorem~(thm:mixing)(thm:mixing:dob): their joint failure probability across $t \in [0, L_{\mathrm{tot}}]$ is at most $40n^{-9} + 500n^{-10} + 1000n^{-10} + \frac{L_{\max}+1}{3\times 10^{-6}}\PP(\calG_{\mathrm{mix}}^c) = O(n^{-9})$ (at most $\frac{3}{2}n^{-4.5}$ for $n \ge N_0$).

For the fifth conjunct, we first bound $\mu_g := \frac{1}{n}\sum_{x=1}^n \psi_{B,L_{\max}}(x)^2$ in $\sigma(G_{\mathrm{blue}})$. We have $Z_{0,2} = 1$, and for $1 \le r \le L_{\max}$, splitting two $\PP_\alpha^{\otimes r}$ walks from $X \sim \Unif([n])$ by $k := |\lcp(W_1, W_2)|$ (collision probability at most $\sum_{j=1}^{2r} j/n \le 3r^2/n$, shared stem factor $(1-\alpha)^2 + \alpha^2\theta = 0.5068$, branching factor $2\alpha(1-\alpha)\theta = 0.3456$, independent pair factor $0.91^2 = 0.8281$) gives
\begin{align*}
  \EE[Z_{r,2}^{K_{\mathrm{pre}}}] \;\le\; \EE[Z_{r,2}]
  &\;\le\; 0.5068^r + 0.3456\sum_{k=0}^{r-1}0.5068^k(0.8281)^{r-1-k} + \frac{3r^2}{n} \\
  &\;\le\; 1.076\,(0.91)^{2r} + \frac{3r^2}{n}.
\end{align*}
Applying McDiarmid's inequality with Lemma~(lem:prefix-cap)(lem:prefix-cap:diff) ($|\Delta Z_{r,2}^{K_{\mathrm{pre}}}| \le 4r^2 K_{\mathrm{pre}}/n$) at deviation $n^{-1/4}$ and $L^2$-Minkowski, outside $\calG_{\mathrm{pre}}(L_{\max}, K_{\mathrm{pre}})^c$ and additional probability $(L_{\max}+1)\exp(-\sqrt{n}/(16 L_{\max}^4 K_{\mathrm{pre}}^2)) \le \frac{1}{2}n^{-10}$ we obtain both $\sum_{r=0}^{L_{\max}} Z_{r,2}^{1/2} < 11.6$ (so $\mu_g \le 11.6^2 < 135$) and $\sum_{r=D_\nu}^{L_{\max}} Z_{r,2}^{1/2} \le 12.0\,(0.91)^{D_\nu}$, supplying the tail hypothesis in Lemma~(lem:walk-conc)(lem:walk-conc:events).

Now order all revealed Red vertices chronologically as $u_1, \dots, u_{N_{\mathrm{tot}}}$ (breaking ties within $U_0$ and within each batch in increasing vertex order), and pad with independent auxiliary draws $(\xi_i) \stackrel{\mathrm{i.i.d.}}{\sim} \Unif([n])$ by setting $X_i := \delta_b(u_i)$ for $i \le N_{\mathrm{tot}}$ and $X_i := \xi_i$ for $N_{\mathrm{tot}} < i \le m_{\max} := \lfloor\varepsilon_{\mathrm{rev}}n\rfloor$. Because $(G_{\mathrm{blue}}, \Omega, X_1, \dots, X_{i-1})$ determines both $\{i \le N_{\mathrm{tot}}\}$ and $u_i \notin \{u_1, \dots, u_{i-1}\}$, we have $(X_1, \dots, X_{m_{\max}}) \mid (G_{\mathrm{blue}}, \Omega) \stackrel{\mathrm{i.i.d.}}{\sim} \Unif([n])$.

Set $g(x) := \psi_{B, L_{\max}}(x)^2 \in [0, M_g]$ with $M_g := (L_{\max}+1)^2$, and choose $\lambda := (30 M_g)^{-1}$. Using $e^u \le 1 + u + u^2$ on $[0, 1]$, on $\{\mu_g \le 135\}$ we have $\EE[e^{\lambda g(X_i)} \mid G_{\mathrm{blue}}, \Omega] \le 1 + \lambda\mu_g + \lambda^2 M_g\mu_g \le \exp(139.5/(30 M_g))$, so Markov's inequality yields
\[
  \PP\!\left(\frac{1}{n}\sum_{i=1}^{m_{\max}} g(X_i) > 144\,\varepsilon_{\mathrm{rev}} \;\middle|\; G_{\mathrm{blue}}, \Omega\right)
  \;\le\; \exp\!\left(-\frac{0.15\,\varepsilon_{\mathrm{rev}}n}{(L_{\max}+1)^2}\right) \;\le\; \frac{1}{2}n^{-10},
\]
since $0.15\cdot 75\ln n = 11.25\ln n > 10\ln n + \ln 2$. Because $g \ge 0$, the event $\{\frac{1}{n}\sum_{i=1}^{m_{\max}} g(X_i) \le 144\,\varepsilon_{\mathrm{rev}}\}$ implies the fifth conjunct simultaneously for all $t \in [0, L_{\mathrm{tot}}]$.

*Part~(thm:resolvent:bound*.) Fix $1 \le L \le L_{\max} - 1$, set $L' := L + 1 \le L_{\max}$, and write $U := U_{\mathrm{rev}}^{(t)}$. Entrywise monotonicity $0 \le M_{B,\alpha} \le Q_U$ gives $M_{B,\alpha}^{L'+1}\ind \le Q_U^{L'+1}\ind$, whence
\[
  (I - Q_U)\psi_{U,L'} \;=\; \ind - Q_U^{L'+1}\ind \;\le\; \ind - M_{B,\alpha}^{L'+1}\ind \;=\; (I - M_{B,\alpha})\psi_{B,L'}.
\]
Subtracting $(I - Q_U)\psi_{B,L'} = (I - M_{B,\alpha})\psi_{B,L'} - \alpha D_U A_b\psi_{B,L'}$ (since $Q_U - M_{B,\alpha} = \alpha D_U A_b$) yields $(I - Q_U)\Delta\psi_{U,L'} \le \alpha D_U A_b\psi_{B,L'}$. Left-multiplying by $\mu^T = \mu_{t_1}^T$ and substituting $I - Q_U = (I - P_\alpha) + \alpha D_{R\setminus U} A_b$ yields
\[
  \alpha\sum_{v \in R\setminus U}\mu(v)\Delta\psi_{U,L'}\bigl(\delta_b(v)\bigr)
  \;\le\; \alpha\sum_{u \in U}\mu(u)\psi_{B,L'}\bigl(\delta_b(u)\bigr) + (\mu_{t_1+1} - \mu_{t_1})^T\Delta\psi_{U,L'}.
\]
Take $\EE[\cdot \mid \calF_t]$ on $\calG_{\mathrm{res}}(t) \cap \{|U| \le \varepsilon_{\mathrm{rev}}n\}$. For each $v \in R\setminus U$, the variable $\delta_b(v) \sim \Unif([n])$ is independent of $(\calF_t, \underline{\mu}_{t_1}(v))$, and $\Delta\psi_{U,L'}$ is $\calF_t$-measurable, so $\EE[\underline{\mu}_{t_1}(v)\Delta\psi_{U,L'}(\delta_b(v)) \mid \calF_t] = \EE[\underline{\mu}_{t_1}(v) \mid \calF_t]\cdot\frac{1}{n}\ind^T\Delta\psi_{U,L'}$. By Cauchy--Schwarz, $\EE[n S_2 \mid \calF_t] \le 2.27$, and
\begin{align*}
  \sum_{v \in R\setminus U}\EE\bigl[\underline{\mu}_{t_1}(v) \mid \calF_t\bigr]
  &\;\ge\; \EE\bigl[\mu(R) - H_{t_1} - \mu(U) \mid \calF_t\bigr] \\
  &\;\ge\; 0.243 - 0.004 - \sqrt{2.27\times 10^{-5}} \;>\; 0.2342.
\end{align*}
Using $0 \le \psi_{B,L'} \le \psi_{B,L_{\max}}$, $0 \le \Delta\psi_{U,L'} \le L' + 1 \le L_{\max} + 1$, and $\EE[(L_{\max}+1)\|\mu_{t_1} - \mu_{t_1+1}\|_{\TV} \mid \calF_t] \le 5\times 10^{-6}$, we obtain
\[
  \frac{1}{n}\ind^T\Delta\psi_{U,L'}
  \;\le\; \frac{\sqrt{2.27}\cdot 12\sqrt{\varepsilon_{\mathrm{rev}}}}{0.2342} + \frac{5\times 10^{-6}}{0.36\cdot 0.2342}
  \;<\; 78\sqrt{\varepsilon_{\mathrm{rev}}} + 10^{-4},
\]
proving~(eq:resolvent-shift).

## Exact-Law Macro-Block Contraction (Phase~2)

Partitioning Red vertices into separate per-epoch sub-pools would inflate either the total word length to $\Theta(\sqrt{n}\log\log n)$ (a uniform density $p/M$ scales the pad escape length by $M = \Theta(\log\log n)$) or the horizon $L_{\max}$ to $\Theta((\log n)^{3/2})$ (a geometric density $p_m \propto 2^{-m/2}$ scales the final epoch's pad by $1/p_M = \Theta((\log n)^{1/2})$). We therefore operate a *single* Red pool across all $M$ dyadic epochs, grouping steps into macro-blocks of length $L \le L_{\max} - 1$. Each macro-block opens with a non-adaptive pad $w_{\mathrm{macro}}^{(q)}$ composed of two escape windows separated by an echo-free gap, each killing walks upon hitting a small excised witness set or taking a $b$-step outside $B$ and the previously revealed Red set; the second window is essential, because a trajectory with no fresh-Red hits that avoids the excised set can step on an already-revealed same-block Red vertex during Window~1---killing its Window-1 survival walk without creating a fresh birth---and then remain inside $B$ and the previously revealed Red set (outside the excised set) across Window~2, so that only Window~2 catches it. Across the $B_{\mathrm{macro}}$ adaptive steps that follow, the algorithm merges fresh Red pairs through the min-lex partition of $H''_{d_m}$ while compensating misses with a fallback law so that the generated word $W$ has exact marginal law $\PP_\alpha^{\otimes L_{\mathrm{tot}}}$, independent of $G_{\mathrm{blue}}$.

Fix the Phase~2 constants
\[
  C_0 := 0.06, \qquad c_r := 0.01, \qquad t_{\mathrm{late}} := 8\,t_{\mathrm{early}}, \qquad t_{\mathrm{pad}} := 9\,t_{\mathrm{early}}, \qquad L_{\mathrm{macro}} := t_{\mathrm{pad}} + D_\nu,
\]
and $B_{\mathrm{macro}} := \lceil 4.00\log_2 n\rceil$. Given an initial active set $S_0 \subseteq [n]$ with $|S_0| \le \delta_0\sqrt{n}$ ($\delta_0 \in (0, 1/4]$), we run $M$ dyadic epochs $m = 1, \dots, M$ ($M := \lceil\log_2\log_2 n\rceil$ in the base $n \ge N_0$ ledger) with thresholds $s_m := 2^{-m}\delta_0\sqrt{n}$ ($s_0 := \delta_0\sqrt{n}$), subsample sizes $r_m := \lceil c_r p s_m\rceil = \lceil s_m/400\rceil$, and merge depths $d_m := \lceil\log_{\beta_*}(C_0 n / r_m^2)\rceil \in [1, D_{\max}]$. Here $d_m$ keeps the expected number of merge edges per step at $\Theta(C_0)$ for a constant single-witness merge rate, while $B_{\mathrm{macro}} = \lceil 4.00\log_2 n\rceil$ balances the $\Omega(\log n)$ steps needed to amortize the $L_{\mathrm{macro}} = \Theta(\log n)$ pad to $O(1)$ per step against the $O(\log n)$ cap needed to keep the Radon--Nikodym factor $\Lambda^{0.405 B_{\mathrm{macro}}} < 2n^{0.125}$ polynomial; the trailing pad buffer $D_\nu = 110$ damps early first-visit fresh-Red births by $(0.91)^{109}$.

Epoch~$m$ executes $Q_m := \lceil 390 s_m / B_{\mathrm{macro}}\rceil$ macro-blocks $q = 1, \dots, Q_m$ of $B_{\mathrm{macro}}$ steps each ($T_m := Q_m B_{\mathrm{macro}} \ge 390 s_m$ steps total); for Macro-Block~$q$, write $t_{\mathrm{macro}} = t_{\mathrm{macro}}(q)$ for its start time, $U_{\mathrm{old}} := U_{\mathrm{rev}}^{(t_{\mathrm{macro}})}$ for the previously revealed Red set, and $W_q \in \{a, b\}^L$ for the concatenated length-$L$ word emitted during the block:

  
- At the start time $t_{\mathrm{macro}}(q)$ of Macro-Block~$q$, apply an independent non-adaptive pad $w_{\mathrm{macro}}^{(q)} \sim \PP_\alpha^{\otimes L_{\mathrm{macro}}}$.
  
- For each step $k \in \{1, \dots, B_{\mathrm{macro}}\}$, let $S_{k-1}$ be the current active set and $F_{k-1} := S_{k-1} \cap (R \setminus U_{\mathrm{rev}})$ the currently fresh Red active states. Call step~$k$ a *good step* if $G_{\mathrm{blue}} \in \calG_{\mathrm{blue}}(D_{\max})$, $|S_{k-1}| > s_m$, and $|F_{k-1}| \ge r_m$; call it a *starved step* if $|S_{k-1}| > s_m$ and $|F_{k-1}| < r_m$. Draw $c_k \sim \Bern(\alpha)$ ($b$ with probability $\alpha$) and apply $c_k$.
  
- On a good step with $c_k = b$, let $F'_{k-1} = \{v_1, \dots, v_{r_m}\}$ be the lexicographically first $r_m$ vertices of $F_{k-1}$, with fresh targets $Y'_k = (Y_1, \dots, Y_{r_m}) := (\delta_b(v_i))_{i=1}^{r_m} \stackrel{\mathrm{i.i.d.}}{\sim} \Unif([n])$, and let
  \[
    \calM_k(Y'_k) \;:=\; \bigl\{(i, j, u) : 1 \le i < j \le r_m,\; Y_i \ne Y_j,\; \{Y_i, Y_j\} \in \tilde{E}''_u\bigr\}
  \]
  in the pruned merge graph $H''_{d_m}$ of Theorem~(thm:blue-conc)(thm:blue-conc:pool). Put $q_k^{\mathrm{merge}}(u) := \PP(|\calM_k(Y'_k)| = 1 \text{ with word } u \mid \calF_{k-1})$ and $M_k := \sum_{u \in \{a,b\}^{d_m}} q_k^{\mathrm{merge}}(u)$. If $|\calM_k(Y'_k)| = 1$ with unique witness $(i^*, j^*, u^*)$, set $u_k^* := u^*$ and $M_{\mathrm{win}, k} := \{v_{i^*}, v_{j^*}\}$; otherwise sample $u_k^*$ independently from the fallback law
  \[
    q_k^{\mathrm{miss}}(u) \;:=\; \frac{\PP_\alpha(u) - q_k^{\mathrm{merge}}(u)}{1 - M_k}
  \]
  and set $M_{\mathrm{win}, k} := \emptyset$. On a non-good step or when $c_k = a$, sample $u_k^* \sim \PP_\alpha^{\otimes d_m}$ independently and set $M_{\mathrm{win}, k} := \emptyset$. Apply $u_k^*$.

Whenever $n \ge N_0 = 2^{500}$, $D_{\max}(\delta_0) \le 16\log_2\log_2 n$, and
\begin{equation}
  s_M \;\ge\; \max\bigl(4\times 10^7,\; 10^3(L_{\max}+1)K_Z,\; 10^5 B_{\mathrm{macro}}L_{\max}^3\bigr)
\end{equation}
(which holds both at $\delta_0 = 2.41\times 10^{-5}$ for all $n \ge 2^{500}$ and whenever $D_{\max}(\delta_0) \le 16\log_2\log_2 n$ with $n \ge 2^{540}$), we automatically have $r_m \ge r_M \ge 10^5$, $D_{\max}(\delta_0) \le 0.30\log_2 n$, and deterministic macro-block length $L := L_{\mathrm{macro}} + B_{\mathrm{macro}}(1 + d_m) \le L_{\max} - 1$.

**Lemma (Valid fallback and merge rate).** 
On $\calG_{\mathrm{blue}}(D_{\max})$, whenever $r_m \ge 4000$, every good step $k$ satisfies
\[
  q_k^{\mathrm{merge}}(u) \;\le\; \binom{r_m}{2}\frac{2|\tilde{E}''_u|}{n^2} \;\le\; M_{\mathrm{ub}}\,\PP_\alpha(u), \qquad M_{\mathrm{ub}} \;:=\; 0.55\,\beta_* C_0 \;=\; \frac{33}{640} \;<\; 0.052.
\]
Hence $M_k \le M_{\mathrm{ub}}$, $q_k^{\mathrm{miss}}$ is a valid probability distribution obeying $(1 - M_{\mathrm{ub}})\PP_\alpha(u) \le q_k^{\mathrm{miss}}(u) \le \frac{1}{1 - M_{\mathrm{ub}}}\PP_\alpha(u)$, and every good step merges a pair of active states with probability $\alpha M_k > 0.0083$.

**Proof.** 
By definition of $d_m$, $r_m^2\beta_*^{d_m}/n \le \beta_* C_0$, so Theorem~(thm:blue-conc)(thm:blue-conc:pool) yields
\[
  q_k^{\mathrm{merge}}(u) \;\le\; \binom{r_m}{2}\frac{2|\tilde{E}''_u|}{n^2} \;\le\; 0.55\frac{r_m^2\beta_*^{d_m}}{n}\PP_\alpha(u) \;\le\; M_{\mathrm{ub}}\PP_\alpha(u),
\]
giving $M_k \le M_{\mathrm{ub}}$ and the density bounds on $q_k^{\mathrm{miss}}$.

Because $E(H''_{d_m}) = \bigsqcup_u \tilde{E}''_u$ is a partition, $|\calM_k(Y'_k)|$ equals the edge count $N := |\{1 \le i < j \le r_m : \{Y_i, Y_j\} \in E(H''_{d_m})\}|$. Using $\ind[N = 1] \ge N - 2\binom{N}{2}$, $\EE[N] \ge 0.43\,C_0(r_m-1)/r_m$, and $2\EE[\binom{N}{2}] \le M_{\mathrm{ub}}^2 + 8\beta_*^2 C_0^2/r_m$ (from $\sum_v \deg_{H''_{d_m}}(v)^2 \le 8n\beta_*^{2d_m}$), we obtain $M_k = \PP(N = 1) > 0.0231$, and therefore $\alpha M_k > 0.36\cdot 0.0231 > 0.0083$.

Without modification, conditioning on a winning merge pair $\{Y_{i^*}, Y_{j^*}\} \in \tilde{E}''_u$ produces an un-resampled Hit likelihood ratio $d\PP_{\mathrm{alg}}/d\PP_{\mathrm{ind}}(u, y) = 1/\PP_\alpha(u) \ge \beta_*^{d_m}$ (and up to $(1/\alpha)^{d_m}$), which multiplies across $B_{\mathrm{macro}} = \Theta(\log n)$ steps into a super-polynomial factor $\ge \beta_*^{\Omega(d_m\log n)}$ rather than a polynomial bound. Resampling only the winning pairs $M_{\mathrm{win}}(q)$ back to $\Unif([n])$ eliminates that $1/\PP_\alpha(u)$ factor and cancels the first-order bias $+\rho_u$ identically between Hit and Miss steps, keeping the macro-block Radon--Nikodym derivative polynomial in $n$.

**Theorem (Exact word law and cancelled $b$-step RN coupling).** 
Set $\Lambda := \frac{1.0001}{1 - M_{\mathrm{ub}}} < 1.055$ and $\Lambda_2 := \frac{1}{(1 - M_{\mathrm{ub}})^2} < 1.112$.

  
-  *Exact word law and total length.* At every step $k$, $c_k u_k^* \mid \calF_{k-1} \sim \PP_\alpha^{\otimes(1+d_m)}$ identically; hence the concatenated Phase~2 word $W = W^{(1)}\cdots W^{(M)}$ has exact law $\PP_\alpha^{\otimes L_{\mathrm{tot}}}$ and is independent of $G_{\mathrm{blue}}$. Whenever $t_* + 1 \le 1.40\log_2 n$ \textup{(}which holds for all $n \ge N_0 = 2^{500}$\textup{)}, summing $L_m := Q_m(L_{\mathrm{macro}} + B_{\mathrm{macro}}(1+d_m))$ over any $M \ge 1$ epochs gives
  \begin{equation}
    L_{\mathrm{tot}} \;\le\; \bigl(A_{\mathrm{len}} + B_{\mathrm{len}}\ln(1/\delta_0)\bigr)\delta_0\sqrt{n} + M L_{\max}
    \;\le\; K_{\mathrm{len}}\,\delta_0\ln(e/\delta_0)\sqrt{n} + M L_{\max},
  \end{equation}
  where $A_{\mathrm{len}} := 97{,}500$, $B_{\mathrm{len}} := 1{,}760$, and $K_{\mathrm{len}} := 100{,}000$.
  
-  *Cancelled $b$-step-only clean Radon--Nikodym coupling.* For Macro-Block~$q$, set $M_{\mathrm{win}}(q) := \bigcup_{k=1}^{B_{\mathrm{macro}}} M_{\mathrm{win}, k}$ \textup{(}so $|M_{\mathrm{win}}(q)| \le 2 B_{\mathrm{macro}}$\textup{)}, resample $\tilde{\delta}_b(v) \stackrel{\mathrm{i.i.d.}}{\sim} \Unif([n])$ independently for $v \in M_{\mathrm{win}}(q)$, and set $\tilde{\delta}_b := \delta_b$ elsewhere. Let $\PP_{\mathrm{alg}}$ denote the joint law of $(W_q, \delta_b|_{R\setminus U_{\mathrm{old}}})$ given $\calF_{t_{\mathrm{macro}}}$, and let $\PP_{\mathrm{ind}}$ be the independent product law in which $W_q \sim \PP_\alpha^{\otimes L}$ is independent of $\tilde{\delta}_b|_{R\setminus U_{\mathrm{old}}}$. Define $\calW_b(q) := \{\#_b(c_1, \dots, c_{B_{\mathrm{macro}}}) \le 0.405\,B_{\mathrm{macro}}\}$. Then $\PP_{\mathrm{alg}}(\calW_b(q)^c \mid \calF_{t_{\mathrm{macro}}}) \le \exp(-0.00405\,B_{\mathrm{macro}}) < 0.0005$ for $n \ge N_0$, and whenever $r_m \ge 10^5$ the Radon--Nikodym derivative satisfies
  \begin{equation}
    \frac{d\PP_{\mathrm{alg}}}{d\PP_{\mathrm{ind}}} \;\le\; \Lambda^{0.405\,B_{\mathrm{macro}}} \;<\; 2\,n^{0.125} \qquad \text{on } \calW_b(q).
  \end{equation}

**Proof.** 
*Part~(thm:rn-coupling:law*.) By construction, $q_k^{\mathrm{merge}}(u) + (1 - M_k)q_k^{\mathrm{miss}}(u) = \PP_\alpha(u)$ on every good step with $c_k = b$, and $u_k^* \sim \PP_\alpha^{\otimes d_m}$ on all other steps, so $W \sim \PP_\alpha^{\otimes L_{\mathrm{tot}}}$ independently of $G_{\mathrm{blue}}$. Using $Q_m \le \frac{390 s_m}{B_{\mathrm{macro}}} + 1$, $L_{\mathrm{macro}} = 630(t_* + 1) + 110 \le 882\log_2 n + 110$, and $d_m = \lceil\log_{\beta_*}(C_0 n / r_m^2)\rceil \le \log_{\beta_*}(9600/\delta_0^2) + 2m\log_{\beta_*} 2 + 1$ (since $C_0\cdot 400^2 = 9600$), summing via $\sum_{m=1}^\infty 2^{-m} = 1$ and $\sum_{m=1}^\infty m 2^{-m} = 2$ yields~(eq:Ltot).

*Part~(thm:rn-coupling:rn*.) On any step $k$ that is non-good or has $c_k = a$, the algorithm samples $u_k^*$ independently of $\delta_b$, contributing factor $1$ to the likelihood ratio. On a good step $k$ with $c_k = b$, let $p_u := \binom{r_m}{2}\frac{2|\tilde{E}''_u|}{n^2} = \rho_u\PP_\alpha(u)$ with $\rho_u \le M_{\mathrm{ub}}$ (Lemma~(lem:merge-rate)).

Conditioned on a particular pair $\{Y_i, Y_j\} \in \tilde{E}''_u$, another edge of $H''_{d_m}$ appears among the $r_m$ targets with probability at most $M_{\mathrm{ub}}$ (from pairs disjoint from $\{i, j\}$) plus $\frac{2 r_m\cdot 500\beta_*^{d_m}}{n} \le \frac{1000\beta_* C_0}{r_m} =: \eta_0$ (from pairs sharing $i$ or $j$, using $\max_v \deg_{H''_{d_m}}(v) \le 500\beta_*^{d_m}$). For $r_m \ge 10^5$, $\eta_0 < 10^{-4}/M_{\mathrm{ub}}$, and therefore $q_k^{\mathrm{merge}}(u) \ge (1 - M_{\mathrm{ub}} - \eta_0)p_u$. Adding the Miss contribution (at most $n^{-r_m}\frac{\PP_\alpha(u) - q_k^{\mathrm{merge}}(u)}{1 - M_k}$) and the Hit contribution (at most $n^{-r_m}p_u$ after resampling the two winning targets in $M_{\mathrm{win}, k}$ back to uniform), the $+\rho_u$ terms cancel identically:
\[
  \frac{d\PP_{\mathrm{alg}}}{d\PP_{\mathrm{ind}}}(u, y \mid \calF_{k-1}, c_k = b)
  \;\le\; \frac{1 - (1 - M_{\mathrm{ub}} - \eta_0)\rho_u}{1 - M_{\mathrm{ub}}} + \rho_u
  \;=\; \frac{1 + \eta_0\rho_u}{1 - M_{\mathrm{ub}}} \;\le\; \Lambda.
\]
The tail of $\calW_b(q)^c$ follows from Hoeffding's inequality for $\Bin(B_{\mathrm{macro}}, 0.36)$ at deviation $0.045$, and multiplying the per-$b$-step bound $\Lambda$ over at most $0.405\,B_{\mathrm{macro}}$ steps gives~(eq:RN-bound).

To exclude long chains of replayed revelations inside a macro-block, we pair a minimal $r = 7$ monotone-lag word event (note that $r \le 6$ fails because $(7^7/6^6)0.64^6 > 1$) with two-sided concentration of the Red-endpoint fraction of blue-safe trajectories: because each self-source echo strictly decreases the time elapsed since a vertex's first reveal, any replay chain spanning the echo-free gap $(t_{\mathrm{early}}, t_{\mathrm{late}}]$ forces a non-increasing lag match of length $7 t_{\mathrm{early}}$.

**Lemma (Monotone-lag exclusion and Red-endpoint density).** 
\leavevmode

  
-  *Monotone-lag exclusion \textup{(*$r = 7$\textup{)}.} Let $\calW_{\mathrm{mon}}(q)$ be the event that no non-increasing sequence of integers $t_{\mathrm{early}} - 1 \ge \ell_1 \ge \dots \ge \ell_{7 t_{\mathrm{early}}} \ge 1$ satisfies $W_q[t_{\mathrm{early}} + i] = W_q[t_{\mathrm{early}} + i - \ell_i]$ for all $1 \le i \le 7 t_{\mathrm{early}}$. Then
  \[
    \PP_{\mathrm{alg}}\bigl(\calW_{\mathrm{mon}}(q)^c \;\big|\; \calF_{t_{\mathrm{macro}}}\bigr)
    \;\le\; \bigl((8^8/7^7)0.64^7\bigr)^{t_{\mathrm{early}}} \;<\; (0.90)^{t_{\mathrm{early}}} \;\le\; n^{-12}.
  \]
  
-  *Two-sided blue-safe Red-endpoint density.* Put $J_0 := \lceil 0.35\log_{4/3} n\rceil$, $D(w) := \{y \in [n] : y \text{ is } w\text{-blue-safe}\}$, and $D_R(w) := \{y \in D(w) : \delta_w(y) \in R\}$. Whenever $L_{\max}^3 c K_{\mathrm{pre}} \le 10^{-3}n^{0.65}$ \textup{(}with $c = \lceil n^{1/4}\rceil$\textup{)}, the $G_{\mathrm{blue}}$-measurable event
  \begin{align*}
    \calE_{D_R} &\;:=\; \Bigl\{\forall\, |w| \le L_{\max},\; \#_b(w) < J_0 : \\
    &\qquad\qquad |D(w)| \in [0.96, 1.04]\,n(3/4)^{\#_b(w)},\; \frac{|D_R(w)|}{|D(w)|} \in [0.90\,p, 1.05\,p]\Bigr\}
  \end{align*}
  holds outside $\calG_{\mathrm{cyc}}(L_{\max})^c \cup \calG_{\mathrm{pre}}(L_{\max}, K_{\mathrm{pre}})^c$ and additional probability at most $2^{L_{\max}+3}\exp\!\bigl(-\frac{2(0.0075\,n^{0.65})^2}{(L_{\max}+1)^2 n K_{\mathrm{pre}}}\bigr)$ \textup{(}$\le 2n^{-10}$ for $n \ge N_0$\textup{)}.

**Proof.** 
*Part~(lem:mon-dr:mon*.) By Theorem~(thm:rn-coupling)(thm:rn-coupling:law), $W_q \sim \PP_\alpha^{\otimes L}$ given $\calF_{t_{\mathrm{macro}}}$. For any fixed non-increasing sequence $(\ell_i)$, each letter $W_q[t_{\mathrm{early}} + i]$ matches an earlier letter independently with probability at most $\max(\alpha, 1-\alpha) = 0.64$, giving probability at most $0.64^{7 t_{\mathrm{early}}}$. By stars-and-bars there are $\binom{8 t_{\mathrm{early}} - 2}{t_{\mathrm{early}} - 2} \le \binom{8 t_{\mathrm{early}}}{t_{\mathrm{early}}}$ such sequences, and $1 = (\frac{1}{8} + \frac{7}{8})^{8 t_{\mathrm{early}}} \ge \binom{8 t_{\mathrm{early}}}{t_{\mathrm{early}}} 7^{7 t_{\mathrm{early}}}/8^{8 t_{\mathrm{early}}}$ bounds this count by $(8^8/7^7)^{t_{\mathrm{early}}}$, proving the claim.

*Part~(lem:mon-dr:dr*.) Condition on $(\delta_a, \delta_b) \in \calG_{\mathrm{cyc}}(L_{\max}) \cap \calG_{\mathrm{pre}}(L_{\max}, K_{\mathrm{pre}})$, and fix $w$ with $|w| \le L_{\max}$ and $\#_b(w) < J_0$ (so $n(3/4)^{\#_b(w)} > n^{0.65}$). By Lemma~(lem:cycles)(lem:cycles:prob), at most $|C_{\mathrm{cyc}}(w)|K_{\mathrm{pre}} \le L_{\max}^3 c K_{\mathrm{pre}} \le 10^{-3}n^{0.65}$ starts repeat a vertex along $w$; every other start $y$ visits $\#_b(w)$ distinct $b$-sources all distinct from $\delta_w(y)$, so $\EE_\chi[|D(w)| \mid \delta_a, \delta_b] = (1 \pm 10^{-3})n(3/4)^{\#_b(w)}$ and $\EE_\chi[|D_R(w)| \mid \delta_a, \delta_b] = (1 \pm 10^{-3})p n(3/4)^{\#_b(w)}$.

Flipping $\chi_v$ alters $|D(w)|$ and $|D_R(w)|$ by at most $c_v := \sum_{r=0}^{|w|} |\delta_{w[1..r]}^{-1}(v)|$, which satisfies $\sum_{v=1}^n c_v^2 \le (L_{\max}+1)^2 n K_{\mathrm{pre}}$ (since $\sum_v c_v = (|w|+1)n$ and $c_v \le (L_{\max}+1)K_{\mathrm{pre}}$). Applying two-sided McDiarmid's inequality over $\chi$ at deviation $0.03\,p n(3/4)^{\#_b(w)} \ge 0.0075\,n^{0.65}$ and union-bounding over all words of length $\le L_{\max}$ completes the proof.

To combine pad escape with the deferred-decisions filtration without exposing future Red transitions, the event $\calE_{\mathrm{pad}}(q)$ below quantifies over an $\calF_{t_{\mathrm{macro}}}$-measurable lexicographically first witness $Z_q$ rather than referencing $B_0$ directly: while $B_0$ depends on unrevealed Red transitions, $Q_{U_{\mathrm{old}}}^{(-Z)}$ is strictly $\calF_{t_{\mathrm{macro}}}$-measurable for every fixed $Z \subseteq [n]$, and Theorem~(thm:mixing)(thm:mixing:pad) guarantees that $Z = B_0$ is a valid witness on $\calG_{\mathrm{mix}}$.

**Proposition (Phase~2 reveal budget and starvation bound).** 
Assume $\delta_0 \in (0, 1/4]$ and $n \ge N_0 = 2^{500}$ satisfy $D_{\max} \le 0.30\log_2 n$, $L_{\mathrm{macro}} + B_{\mathrm{macro}}(1 + D_{\max}) \le L_{\max} - 1$, $t_* + 1 \le 1.40\log_2 n$, the floor~(eq:sM-floor), and the small-error bound $2000\,n^{0.125}(12 L_{\max}^6 K_{\mathrm{pre}}n^{-0.5} + 3 L_{\max} n^{-0.35}) \le 10^{-5}$ \textup{(}which holds automatically for all $n \ge N_0$\textup{)}. Fix any epoch $m \in \{1, \dots, M\}$ and macro-block $q \in \{1, \dots, Q_m\}$, and put $c := \lceil n^{1/4}\rceil$. Recall $U_{\mathrm{old}} = U_{\mathrm{rev}}^{(t_{\mathrm{macro}})}$ and set $\Delta U_q := U_{\mathrm{rev}}^{(t_{\mathrm{macro}}+L)} \setminus U_{\mathrm{old}}$, and define the $\calF_{t_{\mathrm{macro}}}$-measurable events
\begin{align*}
  \calE_{\mathrm{pad}}(q) &\;:=\; \Bigl\{\exists\, Z \subseteq [n] : |Z| \le K_Z,\; \max_{x \notin Z}\bigl((Q_{U_{\mathrm{old}}}^{(-Z)})^{t_{\mathrm{early}}}\ind\bigr)(x) \le 0.0058\Bigr\} \\
  &\;\supseteq\; \calG_{\mathrm{mix}} \cap \{|U_{\mathrm{old}}| \le 10^{-5}n\}, \\
  \calE_{\mathrm{pre}}(q) &\;:=\; \Bigl\{\max_{v \in [n],\; |u| \le L}\bigl|\delta_{u, B\cup U_{\mathrm{old}}}^{-1}(v)\bigr| \le K_{\mathrm{pre}}\Bigr\} \;\supseteq\; \calG_{\mathrm{pre}}(L_{\max}, K_{\mathrm{pre}}), \\
  \calE_{\mathrm{coll}}(q) &\;:=\; \Bigl\{\max_{w_1 \ne w_2 \in \{a,b\}^{\le L}}\bigl|S_{B\cup U_{\mathrm{old}}}(w_1, w_2)\bigr| \le 2 L_{\max}K_{\mathrm{pre}}c\Bigr\} \\
  &\;\supseteq\; \calG_{\mathrm{cyc}}(L_{\max}) \cap \calG_{\mathrm{pre}}(L_{\max}, K_{\mathrm{pre}}),
\end{align*}
where $S_{B\cup U_{\mathrm{old}}}(w_1, w_2)$ denotes the set of states $y \in [n]$ surviving $w_1$ and $w_2$ in $B \cup U_{\mathrm{old}}$ to equal endpoints, and $Z_q \in \calF_{t_{\mathrm{macro}}}$ denotes the lexicographically first witness $Z$ on $\calE_{\mathrm{pad}}(q)$. Set
\begin{align*}
  \calE_q &\;:=\; \calG_{\mathrm{blue}}(D_{\max}) \cap \calG_{\mathrm{res}}(t_{\mathrm{macro}}) \cap \calE_\nu \cap \Bigl\{\sum_{r=D_\nu}^{L_{\max}} Z_{r,2}^{1/2} \le 12.0\,(0.91)^{D_\nu}\Bigr\} \\
  &\qquad \cap \calE_{\mathrm{pad}}(q) \cap \calE_{\mathrm{pre}}(q) \cap \calE_{\mathrm{coll}}(q) \cap \calE_{D_R} \cap \bigl\{|S(t_{\mathrm{macro}})| \le 2 s_m,\; |U_{\mathrm{old}}| \le \varepsilon_{\mathrm{rev}}n\bigr\}.
\end{align*}
For $\varepsilon_{\mathrm{rev}} := 7.40\times 10^{-6}$ \textup{(}and $\delta_0 \le 2.41\times 10^{-5}$\textup{)} and all $n \ge N_0$:

  
-  *Red-only reveal budget.* The expected reveal count satisfies
  \[
    \EE_{\mathrm{alg}}\bigl[|\Delta U_q|\ind_{\calE_q} \;\big|\; \calF_{t_{\mathrm{macro}}}\bigr] \;\le\; 0.286\,L s_m.
  \]
  By Azuma--Hoeffding across Epoch~$m$ \textup{(}since $|\Delta U_q| \le 2 L s_m$\textup{)}, $\sum_{q=1}^{Q_m}|\Delta U_q|\ind_{\calE_q} \le 0.295\,L_m s_m$ outside probability $\exp(-2(0.0045)^2 Q_m) \le n^{-10}$, summing over any $M \ge 1$ epochs to
  \begin{equation}
    \sum_{m=1}^M \sum_{q=1}^{Q_m} |\Delta U_q|\ind_{\calE_q} \;\le\; \bigl(9500 + 175\ln(1/\delta_0)\bigr)\delta_0^2 n + 0.295\,M\delta_0\sqrt{n}\,L_{\max}.
  \end{equation}
  
-  *Starvation bound.* The number $Y_q \in [0, B_{\mathrm{macro}}]$ of starved steps in Macro-Block~$q$ obeys $\EE_{\mathrm{alg}}[Y_q \ind_{\calE_q} \mid \calF_{t_{\mathrm{macro}}}] \le 0.58\,B_{\mathrm{macro}}$.

**Proof.** 
Condition on $\calF_{t_{\mathrm{macro}}} \in \calE_q$, shifting time locally so Macro-Block~$q$ reads $W_q[1..L]$ with $\calF_t := \calF_{t_{\mathrm{macro}}+t}$ ($0 \le t \le L$) and $S(0) := S(t_{\mathrm{macro}})$ ($|S(0)| \le 2 s_m$). For $t \in [1, L]$, let $F_{\mathrm{fresh}}(t) := S(t-1) \cap (R\setminus U_{\mathrm{rev}}^{(t_{\mathrm{macro}}+t-1)}) \in \calF_{t-1}$ and define
\begin{align*}
  N_{\mathrm{first}}^{\mathrm{alg}}(t) &\;:=\; \bigl\{v \in F_{\mathrm{fresh}}(t) : \exists\, x_0 \in S(0) \text{ with } \delta_{W_q[1..t-1]}(x_0) = v \\
  &\qquad\qquad \text{and } \forall\, s < t,\; W_q[s]=b \Rightarrow \delta_{W_q[1..s-1]}(x_0) \notin F_{\mathrm{fresh}}(s)\bigr\} \;\in\; \calF_{t-1}.
\end{align*}
Because each $x_0 \in S(0)$ has at most one first fresh-Red $b$-step and $\delta$ is deterministic, $\sum_{t=1}^L \ind[W_q[t] = b]\,|N_{\mathrm{first}}^{\mathrm{alg}}(t)| \le |S(0)| \le 2 s_m$ deterministically. Let $A_{\mathrm{fresh}}(\tau) \in \calF_\tau$ (respectively, $A_{\mathrm{birth}\to U_{\mathrm{old}}}(\tau) \in \calF_\tau$) denote the set of states in $S(\tau)$ born from some $v^* \in F_{\mathrm{fresh}}(t^*)$ at a $b$-step $t^* \in [1, \tau]$ whose suffix along $W_q[t^*+1..\tau]$ stays in $B$ (respectively, stays in $B\cup U_{\mathrm{old}}$ and hits $U_{\mathrm{old}}$ on a $b$-step).

Set $F_{\mathrm{fresh}}^{\mathrm{rem}}(t) := F_{\mathrm{fresh}}(t) \setminus (N_{\mathrm{first}}^{\mathrm{alg}}(t) \cup A_{\mathrm{birth}\to U_{\mathrm{old}}}(t-1)) \in \calF_{t-1}$. Write $\tilde{S}$, $\tilde{U}_{\mathrm{rev}}$, $\Delta\tilde{U}$, $\tilde{A}_{\mathrm{fresh}}$, and $\tilde{A}_{\mathrm{birth}\to U_{\mathrm{old}}}$ for the analogous sets under the resampled coupling $(\delta_a, \tilde{\delta}_b)$ of Theorem~(thm:rn-coupling)(thm:rn-coupling:rn). Since $M_{\mathrm{win}}(q)$ is revealed strictly after $L_{\mathrm{macro}}$, we have $\delta = \tilde{\delta}$ identically on $[0, L_{\mathrm{macro}}]$, while across $[0, L]$ we have $|S(t)\triangle\tilde{S}(t)| \le 4 B_{\mathrm{macro}}L$ and at most $5 B_{\mathrm{macro}}L^3 < 10^{-4}s_m$ states (by~(eq:sM-floor)) touch $M_{\mathrm{win}}(q)$ or shifted reveal times.

We first control $\Delta\tilde{U}$-coincidences and $F_{\mathrm{fresh}}^{\mathrm{rem}}$ via a chronological coin-tape renewal under $\PP_{\mathrm{ind}}$. Fix a word $w_q \in \{a, b\}^L$ and reveal the fresh targets $Y_i := \tilde{\delta}_b(v_i) \stackrel{\mathrm{i.i.d.}}{\sim} \Unif([n])$ chronologically ($1 \le i \le N \le 2 L s_m$, reveal times $t_i$). A *$\Delta\tilde{U*$-hop} $(u^*, s^*) \to (v^*, t^*)$ ($1 \le s^* < t^* \le L$, $w_q[s^*] = w_q[t^*] = b$, $u^* \in \Delta\tilde{U}(s^*)$) occurs when $v^* = \tilde{\delta}_{w_q[s^*+1..t^*-1], B\cup U_{\mathrm{old}}}(Y_{u^*}) \in \Delta\tilde{U}(t^*-1)$.

Let $t_a := \tilde{t}_{\mathrm{rev}}(v^*) < t^*$ be the first reveal time of $v^*$ and $\sigma'$ its canonical revealing source at time $s'_a < t_a$ (either $x(0) \in S(0)$ at $s'_a = 0$, or the last $R\setminus U_{\mathrm{old}}$ hit before $t_a$). Call the hop *rare* unless $\sigma' = u^*$ and $w_1 := w_q[s'_a+1..t_a-1]$ coincides with $w_2 := w_q[s^*+1..t^*-1]$ (a *self-source echo*).

Under $\PP_{\mathrm{ind}}$, since $s_m \le \delta_0\sqrt{n}$, the expected count of hops with $\sigma' \ne u^*$ is at most $8\delta_0 L^6 K_{\mathrm{pre}}n^{-0.5}s_m$, and by $\calE_{\mathrm{coll}}(q)$ the expected count of hops with $\sigma' = u^*$ and $w_1 \ne w_2$ is at most $4 L^6 K_{\mathrm{pre}}n^{-0.75}s_m$. Crucially, *no self-source echo can ever follow a fresh birth* ($s^* = \tilde{t}_{\mathrm{rev}}(u^*) \ge 1$), because $s'_a \ge s^*$ gives $|w_1| = t_a - s'_a - 1 < t^* - s^* - 1 = |w_2|$.

Consequently, every $v \in \tilde{S}(t-1)\cap(R\setminus\tilde{U}_{\mathrm{rev}}^{(t-1)})$ at a $b$-step $w_q[t] = b$ either comes from $S(0)$ without a prior fresh-Red step, experienced a rare hop, or belongs to $(\tilde{A}_{\mathrm{fresh}}(t-1)\cap R) \cup \tilde{A}_{\mathrm{birth}\to U_{\mathrm{old}}}(t-1)$. Set $W_i := w_q[t_i+1..\tau]$ and
\begin{align*}
  N_D(\tau) &\;:=\; \sum_{t_i < \tau,\; \#_b(W_i) < J_0}\ind[Y_i \in D(W_i)], \\
  N_{D,\mathrm{high}}(\tau) &\;:=\; \sum_{t_i < \tau,\; \#_b(W_i) \ge J_0}\ind[Y_i \in D(W_i)], \\
  R_{\mathrm{raw}}(\tau) &\;:=\; \sum_{t_i < \tau,\; \#_b(W_i) < J_0}\ind[Y_i \in D_R(W_i)], \\
  P_{\mathrm{rep}}(\tau) &\;:=\; \sum_{i < j : t_j < \tau}\ind\bigl[Y_i \in D(W_i),\; Y_j \in D(W_j),\; \delta_{W_i}(Y_i) = \delta_{W_j}(Y_j)\bigr].
\end{align*}
Under $\PP_{\mathrm{ind}}$, we have $\EE_{\mathrm{ind}}[P_{\mathrm{rep}}] \le 2\delta_0 L^2 K_{\mathrm{pre}}n^{-0.5}s_m$ and $\EE_{\mathrm{ind}}[N_{D,\mathrm{high}}] \le 3 L n^{-0.35}s_m$. Moreover, $N_D(t-1) - P_{\mathrm{rep}}(t-1) \le |\tilde{A}_{\mathrm{fresh}}(t-1)| \le 2 s_m$, and on $\calE_{D_R}$ each conditional Red-endpoint probability $q_i := |D_R(W_i)|/|D(W_i)|$ lies in $[0.90\,p, 1.05\,p]$, so $R_{\mathrm{raw}}$ is stochastically sandwiched between $\Bin(N_D, 0.90\,p)$ and $\Bin(N_D, 1.05\,p)$ along the chronological coin tape.

Transferring to $\PP_{\mathrm{alg}}$ via Theorem~(thm:rn-coupling)(thm:rn-coupling:rn) (factor $2n^{0.125}$ on $\calW_b(q)$ plus $\PP_{\mathrm{alg}}(\calW_b(q)^c) < 0.0005$) yields $|F_{\mathrm{fresh}}^{\mathrm{rem}}(t)| \le 0.57 s_m$ and at most $0.001 s_m$ rare hops for all $t \in [1, L]$ outside $\PP_{\mathrm{alg}}$-failure probability at most $0.004$; hence $\EE_{\mathrm{alg}}[|F_{\mathrm{fresh}}^{\mathrm{rem}}(t)| \mid \calF_{t_{\mathrm{macro}}}] \le 0.58 s_m$.

*Proof of~(prop:phase2-core:reveal*.) We establish joint sub-probability domination across birth positions to close the fixed-point reveal budget. Define the local step checkpoints $\tau_j := L_{\mathrm{macro}} + j(1 + d_m)$ for $0 \le j \le B_{\mathrm{macro}}$, and for any birth time $t^* \in (\tau_{j-1}, \tau_j]$ inside step~$j$ define its intra-step offset $r := t^* - \tau_{j-1} - 1 \in \{0, 1, \dots, d_m\}$ and the step events $\mathrm{Hit}_j := \{|\calM_j(Y'_j)| = 1\}$ and $\mathrm{Miss}_j := \{|\calM_j(Y'_j)| \ne 1\}$.

Let $\calE(Y, w)$ be any $\calF_{t_{\mathrm{macro}}}$-measurable indicator on $[n] \times \{a, b\}^{\tau - t^*}$. By Theorem~(thm:rn-coupling)(thm:rn-coupling:law), future letters $W_q[\tau_j+1..\tau]$ after step~$j$ have exact law $\PP_\alpha^{\otimes(\tau-\tau_j)}$ independent of $\calF_{\tau_j}$. We classify every birth position $(t^*, v \in F_{\mathrm{fresh}}(t^*))$ into three cases.

In *Position~A* ($t^* \le L_{\mathrm{macro}}$, non-good step, or $c_j = a$), the target and future suffix are exactly independent with factor $1 \le \Lambda_2$. In *Position~B* (good step $j$, $r = 0$, $c_j = b$), states $v \notin F'_{j-1}$ have factor $1$, states $v \in M_{\mathrm{win}, j}$ total at most $2 B_{\mathrm{macro}} < 10^{-4}s_m$, and for $v_i \in F'_{j-1}\setminus M_{\mathrm{win}, j}$, splitting into $\mathrm{Miss}_j$ and $\mathrm{Hit}_j \cap \{i \notin \{i^*, j^*\}\}$ gives
\[
  \PP\bigl(Y_i = y,\; v_i \notin M_{\mathrm{win}, j},\; u_j^* = u \;\big|\; \calF_{\tau_{j-1}}, c_j = b\bigr)
  \;\le\; \frac{1}{n}\left(\frac{1}{1 - M_{\mathrm{ub}}} + M_{\mathrm{ub}}\right)\PP_\alpha(u) \;\le\; \frac{\Lambda_2}{n}\PP_\alpha(u).
\]
In *Position~C* (good step $j$, $c_j = b$, interior offset $r \in [1, d_m]$), the target $\delta_b(v) \sim \Unif([n])$ is independent of $(\calF_{t^*-1}, u_j^*)$; on $\mathrm{Miss}_j$, Lemma~(lem:merge-rate) gives conditional suffix ratios
\[
  \frac{q_j^{\mathrm{miss}}(u_{\mathrm{pre}} b u_{\mathrm{suf}})}{q_j^{\mathrm{miss}}(u_{\mathrm{pre}})} \;\le\; \Lambda_2\alpha\,\PP_\alpha(u_{\mathrm{suf}}), \qquad
  \frac{q_j^{\mathrm{miss}}(u_{\mathrm{pre}} b u_{\mathrm{suf}})}{q_j^{\mathrm{miss}}(u_{\mathrm{pre}} b)} \;\le\; \Lambda_2\,\PP_\alpha(u_{\mathrm{suf}}),
\]
while on $\mathrm{Hit}_j$, bounding $|F_{\mathrm{fresh}}(t^*)| \le 2 s_m$ contributes at most $2\alpha^2 M_{\mathrm{ub}} s_m\,\EE_{Y, w_{\mathrm{suf}}}[\calE]$.

Applying~(eq:Q-minus-M) from Lemma~(lem:walk-conc)(lem:walk-conc:events) on $N_{\mathrm{first}}^{\mathrm{alg}}$ and the resolvent bound~(eq:resolvent-shift) from Theorem~(thm:resolvent)(thm:resolvent:bound) ($\Delta\psi := 78\sqrt{\varepsilon_{\mathrm{rev}}} + 10^{-4} < 0.213$ at $\varepsilon_{\mathrm{rev}} = 7.40\times 10^{-6}$) on $F_{\mathrm{fresh}}^{\mathrm{rem}} \cup A_{\mathrm{birth}\to U_{\mathrm{old}}}$, the quantity $a_{\max} := \max_{0 \le \tau \le L}\EE_{\mathrm{alg}}[|A_{\mathrm{birth}\to U_{\mathrm{old}}}(\tau)| \mid \calF_{t_{\mathrm{macro}}}]$ obeys
\begin{align*}
  a_{\max} &\;\le\; 10^{-4}s_m + 2\Lambda_2\alpha\bigl(18.0\sqrt{\varepsilon_{\mathrm{rev}}} + 12.0\,(0.91)^{110}\bigr)s_m \\
  &\qquad + \alpha\Delta\psi\bigl((0.58\Lambda_2 + 2\alpha M_{\mathrm{ub}})s_m + \Lambda_2 a_{\max}\bigr),
\end{align*}
which solves to $a_{\max} < 0.1003 s_m$. Evaluating the same domination at $\calE \equiv 1$ gives
\[
  \EE_{\mathrm{alg}}\bigl[|\Delta U_q| \;\big|\; \calF_{t_{\mathrm{macro}}}\bigr]
  \;\le\; 2 s_m + \bigl(\Lambda_2\alpha(0.58 + 0.1003) + 2\alpha^2 M_{\mathrm{ub}}\bigr)L s_m \;<\; 0.286\,L s_m.
\]
Azuma--Hoeffding over the $Q_m$ macro-blocks of Epoch~$m$ and summation over $m \ge 1$ via $\sum_{m=1}^\infty 4^{-m} = 1/3$ and $\sum_{m=1}^\infty m 4^{-m} = 4/9$ yield~(eq:total-reveal).

*Proof of~(prop:phase2-core:starve*.) We track trajectories avoiding the non-absorbing witness set $Z_q$ across the two pad windows. Let $N_{\mathrm{surv},1}^{\dagger}$ and $N_{\mathrm{surv},2}^{\dagger}$ count starts in $S(0)\setminus Z_q$ and $S(t_{\mathrm{late}})\setminus Z_q$ surviving $[1, t_{\mathrm{early}}]$ and $(t_{\mathrm{late}}, t_{\mathrm{pad}}]$, respectively, under $Q_{U_{\mathrm{old}}}^{(-Z_q)}$. By $\calE_{\mathrm{pad}}(q)$ and $|S(0)|, |S(t_{\mathrm{late}})| \le 2 s_m$, $\EE_{\mathrm{alg}}[N_{\mathrm{surv},1}^{\dagger} + N_{\mathrm{surv},2}^{\dagger} \mid \calF_{t_{\mathrm{macro}}}] \le 4(0.0058)s_m$.

At any step checkpoint $\tau = \tau_{k-1} \ge L_{\mathrm{macro}}$, we split births from $N_{\mathrm{first}}^{\mathrm{alg}}(t^*)$ contributing to $|A_{\mathrm{fresh}}(\tau) \cap U_{\mathrm{old}}|$ at $t_{\mathrm{pad}} = L_{\mathrm{macro}} - D_\nu$. Births with $t^* \le t_{\mathrm{pad}}$ must survive the independent suffix $W_q[t^*+1..\tau]$ of length $d := \tau - t^* \ge D_\nu = 110$. Because $M_{B,\alpha}$ is sub-Markov, $\frac{1}{n}\ind^T M_{B,\alpha}^d\ind$ is nonincreasing in $d$, so Cauchy--Schwarz and $\calE_\nu$ at $d = 109$ yield
\[
  \frac{1}{n}\ind^T M_{B,\alpha}^d\ind_{U_{\mathrm{old}}}
  \;\le\; \frac{1}{n}\ind^T M_{B,\alpha}^{109}\ind
  \;\le\; \sqrt{2.60}\,(0.91)^{109} \;<\; 6\times 10^{-5},
\]
contributing at most $2\sqrt{2.60}\,(0.91)^{109}s_m < 1.2\times 10^{-4}s_m$.

Meanwhile, births with $t^* > t_{\mathrm{pad}}$ originate from starts surviving $[1, t_{\mathrm{pad}}]$ without fresh Red steps (expectation at most $(4(0.0058) + 0.002)s_m$). Together with Lemma~(lem:walk-conc)(lem:walk-conc:events) on the remaining births, this gives $\EE_{\mathrm{alg}}[|A_{\mathrm{fresh}}(\tau)\cap U_{\mathrm{old}}| \mid \calF_{t_{\mathrm{macro}}}] < 0.0144 s_m$.

Let $H_q(\tau) \subseteq \tilde{S}(\tau)$ be the set of states having a witness trajectory that visits $Z_q$ at some time in $[0, \tau]$. Deterministically, $|H_q(\tau)| \le (\tau + 1)|Z_q| \le (L+1)K_Z < 10^{-3}s_m$ by~(eq:sM-floor), and every state $z \in \tilde{S}(\tau)\setminus H_q(\tau)$ avoids $Z_q$ throughout $[0, \tau]$.

On $\calW_{\mathrm{mon}}(q)$ without rare hops, the age $\age(v, t) := t - \tilde{t}_{\mathrm{rev}}(v)$ strictly decreases along every self-source echo, so no trajectory without fresh-Red hits can experience a first same-block $\Delta\tilde{U}$ hit at time $t'_1 \le t_{\mathrm{early}}$ and a last same-block $\Delta\tilde{U}$ hit at time $t'_r > t_{\mathrm{late}}$ without inducing a monotone-lag match across $(t_{\mathrm{early}}, t_{\mathrm{late}}]$ of length $7 t_{\mathrm{early}}$. Hence every $z \in \tilde{S}(\tau)\setminus H_q(\tau)$ either belongs to $\tilde{A}_{\mathrm{fresh}}(\tau) \cup \tilde{A}_{\mathrm{birth}\to U_{\mathrm{old}}}(\tau)$ or is counted by $N_{\mathrm{surv},1}^{\dagger} + N_{\mathrm{surv},2}^{\dagger}$.

Applying Markov's inequality to the three nonnegative random variables $N_{\mathrm{surv},1}^{\dagger} + N_{\mathrm{surv},2}^{\dagger}$, $|A_{\mathrm{birth}\to U_{\mathrm{old}}}(\tau)|$, and $|A_{\mathrm{fresh}}(\tau)\cap U_{\mathrm{old}}|$ at thresholds $0.20\,s_m$, $0.41\,s_m$, and $0.070\,s_m$ shows that outside probability
\[
  \frac{4(0.0058) + 10^{-4}}{0.20} + \frac{0.1003}{0.41} + \frac{0.0144}{0.070} + 0.01 \;<\; 0.577 \;<\; 0.58,
\]
whenever $|S_{k-1}| > s_m$ we have $|\tilde{A}_{\mathrm{fresh}}(\tau)| \ge 0.37 s_m$, hence $R_{\mathrm{raw}} \ge 0.074 s_m$, and therefore $|F_{k-1}| \ge (0.074 - 0.070 - 0.001)s_m = 0.003 s_m > r_m$. Averaging over $k \in \{1, \dots, B_{\mathrm{macro}}\}$ proves Part~(prop:phase2-core:starve).

## Pair-Synchronization, Second-Order Non-Synchronization, and Lower-Tail Bijection

For an integer $k \ge 1$, let $\calC_k$ denote the event that $\calA$ possesses a closed $k$-set $T \subseteq [n]$ (meaning $|T| = k$ and $\delta_a(T)\cup\delta_b(T) \subseteq T$), and set $\calC_{\le K} := \bigcup_{k=1}^K \calC_k$. Direct union bounds give $\PP(\calC_1) \le 1/n$, $\PP(\calC_2 \cup \calC_3) < 9/n^2$ for $n \ge 122$, and $\PP(\calC_{\le 3}) \le 2/n$ for $n \ge 15$. For $U \subseteq [n]$, write $N^+(U) := \delta_a(U) \cup \delta_b(U)$ and $d^+(U) := |N^+(U)\setminus U|$.

Deferred-$\delta_b$ pair-synchronization in Theorem~(thm:pair-sync) must route trajectories inside the edge-deleted graph $G^{(-u, b)}$ (obtained by removing edge $(u, b)$) before revealing $\delta_b(u)$. Naive forward BFS in $G^{(-u, b)}$ stalls if $u$ belongs to a small trap $U$ with $d^+(U) = 1$: exact submodularity of $d^+$ forces all inclusion-maximal traps of size at most $K$ to be pairwise disjoint (keeping the total trapped vertex set $V_{\mathrm{trap}}(K)$ of size $O(K\log n)$), while requiring $s_{\min} \ge 11$ ensures $\lceil s_t/10\rceil - 1 \ge 1$ so deleting $(u, b)$ cannot halt growth.

**Lemma (Submodularity of $d^+$ and disjoint traps).** 
\leavevmode

  
-  For all $X, Y \subseteq [n]$, $d^+(X \cup Y) + d^+(X \cap Y) \le d^+(X) + d^+(Y)$.
  
-  Fix integers $1 \le K < s_{\min}/2$ with $s_{\min} \ge 11$. Assume that $\calA \notin \calC_{\le K}$ \textup{(}so $d^+(U) \ge 1$ whenever $1 \le |U| \le K$\textup{)}, that $d^+(U) \ge 2$ whenever $K + 1 \le |U| < s_{\min}$, and that $d^+(U) \ge \lceil |U|/10\rceil$ whenever $s_{\min} \le |U| \le 0.05\,n$. Then the inclusion-maximal elements $M_1, \dots, M_r$ of the trap family
  \[
    \calU_{\mathrm{trap}}(K) \;:=\; \bigl\{U \subseteq [n] : 1 \le |U| \le K,\; d^+(U) \le 1\bigr\}
  \]
  are pairwise disjoint \textup{(}so $V_{\mathrm{trap}}(K) := \bigcup_{U \in \calU_{\mathrm{trap}}(K)} U = \bigsqcup_{i=1}^r M_i$ satisfies $|V_{\mathrm{trap}}(K)| \le K r$\textup{)}. Moreover, for every $u \in [n]\setminus V_{\mathrm{trap}}(K)$ and every start $w \in [n]$, the depth-$t$ forward BFS sets $S_t$ from $w$ in the graph $G^{(-u, b)}$ obtained by deleting edge $(u, b)$ have sizes $s_t := |S_t|$ obeying $s_{t+1} \ge s_t + 1$ for $1 \le s_t < s_{\min}$ and $s_{t+1} \ge s_t + \lceil s_t/10\rceil - 1 \ge s_t + 1$ for $s_{\min} \le s_t \le 0.05\,n$.

**Proof.** 
*Part~(lem:submod:sub*.) Write $d^+(U) = \sum_{v \in [n]} I_v(U)$ where $I_v(U) := \ind[v \in N^+(U)\setminus U]$. For $v \in X \cap Y$, both sides equal $0$; for $v \in X\setminus Y$, $I_v(X\cup Y) = I_v(X) = 0$ and $I_v(X\cap Y) \le I_v(Y)$ (and symmetrically for $v \in Y\setminus X$); for $v \notin X\cup Y$, $N^+(X\cup Y) = N^+(X) \cup N^+(Y)$ and $N^+(X\cap Y) \subseteq N^+(X) \cap N^+(Y)$ give $I_v(X\cup Y) + I_v(X\cap Y) \le I_v(X) + I_v(Y)$.

*Part~(lem:submod:traps*.) If two distinct maximal traps $M_i, M_j \in \calU_{\mathrm{trap}}(K)$ intersected, then $1 \le |M_i \cap M_j| \le K$ would give $d^+(M_i \cap M_j) \ge 1$, so Part~(lem:submod:sub) would yield $d^+(M_i \cup M_j) \le 1 + 1 - 1 = 1$. Since $|M_i \cup M_j| \le 2K - 1 < s_{\min}$ and $d^+(U) \ge 2$ on $[K+1, s_{\min}-1]$, this forces $|M_i \cup M_j| \le K$ and hence $M_i \cup M_j \in \calU_{\mathrm{trap}}(K)$, contradicting maximality.

For the BFS growth in $G^{(-u, b)}$, deleting $(u, b)$ decreases $|N^+(S_t)\setminus S_t|$ by at most $1$, and only when $u \in S_t$. If $1 \le s_t \le K$ and $u \in S_t$, then $u \notin V_{\mathrm{trap}}(K)$ implies $S_t \notin \calU_{\mathrm{trap}}(K)$ and thus $d^+(S_t) \ge 2$, giving $s_{t+1} \ge s_t + 1$. For $K < s_t < s_{\min}$ we directly have $d^+(S_t) \ge 2$, and for $s_{\min} \le s_t \le 0.05\,n$ we have $d^+(S_t) \ge \lceil s_t/10\rceil \ge 2$ (as $s_{\min} \ge 11$).

We now assemble the two-color deferred-$\delta_b$ pair-synchronization argument: Lemma~(lem:submod)(lem:submod:traps) confines all small traps to a tiny set $V_{\mathrm{trap}}$, single-edge-deleted forward BFS routes outside $V_{\mathrm{trap}}$ into the dense blue pair-synchronization core $V_{\mathrm{good}}$, and $300$ independent fresh Red shots land inside $S_{\mathrm{dense}}$ with failure probability $o(n^{-6})$.

**Theorem (Pair-synchronization outside $\calC_{\le 3}$).** 
Let $\calE_{\mathrm{pair}}$ be the event that every pair of states $x, y \in [n]$ admits a word $w \in \{a, b\}^{\le 18\log_2 n}$ with $\delta_w(x) = \delta_w(y)$. Then $\PP(\calE_{\mathrm{pair}}^c \setminus \calC_{\le 3}) = O(n^{-4})$, and explicitly $\PP(\calE_{\mathrm{pair}}^c \setminus \calC_{\le 3}) \le 6\times 10^5/n^4 < 10^6/n^4$ for all $n \ge N_0 = 2^{500}$.

**Proof.** 
Independently assign each $v \in [n]$ to $R$ with probability $p_0 := n^{-0.15}$ and to $B$ with probability $\theta := 1 - p_0$, and set $d_1 := \lfloor 1.15\log_2 n\rfloor$.

First, we construct the dense blue pair-sync core. Set $S_{\mathrm{dense}} := S_{d_1}^{\mathrm{ord}}$, and for $z \in [n]$ write $N_{S_{\mathrm{dense}}}(z) := \{y \in [n] : (z, y) \in S_{\mathrm{dense}}\}$. By Theorem~(thm:blue-conc)(thm:blue-conc:dense), $|[n]^2\setminus S_{\mathrm{dense}}| \le 2 n^{1.88}$ outside probability $n^{-10}$ and $\calG_{\mathrm{pre}}(D_{\mathrm{pair}}, K_{\mathrm{pair}})^c$. By Markov's inequality, $V_{\mathrm{good}} := \{z \in [n] : |[n]\setminus N_{S_{\mathrm{dense}}}(z)| \le 50 n^{0.88}\}$ obeys $|V_{\mathrm{good}}| \ge 0.96\,n$, and both $S_{\mathrm{dense}}$ and $V_{\mathrm{good}}$ are $G_{\mathrm{blue}}$-measurable.

Next, we establish global expansion and bound the trap set $V_{\mathrm{trap}}$. Outside $\calC_{\le 3}$ and failure probability at most $5.1\times 10^5 n^{-4}$ ($n \ge 2^{100}$), the expansion event $\calE_{\mathrm{exp}}$ holds: no $4$-set is closed (failure at most $2731 n^{-4}$), every $5 \le |U| \le 19$ has $d^+(U) \ge 2$ (at most $5.04\times 10^5 n^{-4}$), and every $20 \le |U| \le 0.05\,n$ has $d^+(U) \ge \lceil |U|/10\rceil$ (at most $n^{-17}$, event $\calE_{\mathrm{exp}, 20}$).

Applying Lemma~(lem:submod)(lem:submod:traps) at $(K, s_{\min}) = (4, 20)$, the maximal elements of $\calU_{\mathrm{trap}}(4)$ are pairwise disjoint with independent outgoing edges. Since $\PP(d^+(\{v\}) \le 1) = (3n-2)/n^2$ and $\sum_{s=2}^4\binom{n}{s}(n-s)((s+1)/n)^{2s} < 41/n$, we have $\sum_{1 \le |U| \le 4}\PP(d^+(U) \le 1) < 3 + 41/n < 4$, so the probability of at least $r_0 := \lceil 10\ln n\rceil$ disjoint maximal traps is at most $4^{r_0}/r_0! \le n^{-10}$. Hence $V_{\mathrm{trap}} := V_{\mathrm{trap}}(4)$ satisfies $|V_{\mathrm{trap}}| \le 40\ln n$ outside probability $n^{-10}$.

Finally, we synchronize an arbitrary pair $x \ne y \in [n]$ using deferred $\delta_b|_R$ exposure. On $\calE_{\mathrm{exp}}$, forward BFS from $W_0 := \{x, y\}$ reaches $|W_{t^*}| \ge 0.05\,n$ at a first step $t^* \le 7.4\log_2 n$, with fresh boundary $L^* := W_{t^*}\setminus W_{t^*-1}$ of size $|L^*| \ge \max(0.05\,n - |W_{t^*-1}|, |W_{t^*-1}|/10) \ge 0.05\,n/11 > 0.0045\,n$ and zero outgoing edges of $L^*$ revealed.

On the event that $\{x, y\}$ does not synchronize within $t^*$ steps, assign to each $u \in L^*$ a length-$t^*$ word $w_u$ mapping $\{x, y\}$ to $\{u, v_u\}$ ($v_u \ne u$). The edges $u \to v_u$ form a loopless out-degree-$\le 1$ digraph on $L^*$, which is $3$-colorable, yielding a $\sigma(\delta_a, \delta_b)$-measurable independent set $I_0 \subseteq L^*$ of size $|I_0| \ge |L^*|/3 \ge 0.0015\,n$ with $I_0 \cap \{v_u : u \in I_0\} = \emptyset$. Because $I_0$ is independent of $\chi$, Chernoff's bound gives $|I| \ge 0.0003\,n^{0.85}$ for $I := I_0 \cap R$ outside probability $e^{-\Omega(n^{0.85})}$.

By Lemma~(lem:submod)(lem:submod:traps), for every $u \in I\setminus V_{\mathrm{trap}}$, forward BFS in $G^{(-u, b)}$ from $\delta_b(v_u)$ reaches size $1070$ in $64$ steps and size $0.05\,n > |[n]\setminus V_{\mathrm{good}}|$ in at most $64 + \lceil\log_{1.099}(0.05\,n/1070)\rceil \le 8\log_2 n$ steps, producing a path $p_u$ of length at most $8\log_2 n$ from $\delta_b(v_u)$ to some $z_u^* \in V_{\mathrm{good}}$ avoiding $(u, b)$.

Sampling an auxiliary uniform $300$-subset $J \subseteq I$, the probability that $J \cap V_{\mathrm{trap}} = \emptyset$ and the $300$ paths $(p_u)_{u \in J}$ mutually avoid $\{(u', b) : u' \in J\}$ is at least $1/2$. Therefore the strictly $(W_{t^*}, J, G^{(-J)})$-measurable event $B_{\mathrm{good}}(J)$---that such paths exist in the partial graph $G^{(-J)}$ obtained by deleting $\{(\delta_b(u)) : u \in J\}$ from $(\calA, \chi)$---holds with probability at least $1/2$ conditioned on the good global events.

Conditioned on $(W_{t^*}, J, G^{(-J)})$, the targets $(\delta_b(u))_{u \in J}$ are i.i.d.\ $\Unif([n])$. Denote by $\calG_{\mathrm{pre}}^{(-J)}(D_{\mathrm{pair}}, K_{\mathrm{pair}})$ the $G^{(-J)}$-measurable event (containing $\calG_{\mathrm{pre}}(D_{\mathrm{pair}}, K_{\mathrm{pair}})$) that every word of length at most $D_{\mathrm{pair}}$ has preimage size at most $K_{\mathrm{pair}}$ in $G^{(-J)}$. On $B_{\mathrm{good}}(J) \cap \calG_{\mathrm{pre}}^{(-J)}(D_{\mathrm{pair}}, K_{\mathrm{pair}})$, each $u \in J$ has at most $50 K_{\mathrm{pair}} n^{0.88} + 8\cdot 300 K_{\mathrm{pair}}\log_2 n \le 51 K_{\mathrm{pair}} n^{0.88}$ target values that fail to map under $p_u$ into $N_{S_{\mathrm{dense}}}(z_u^*)$ without touching $J$.

Any other target synchronizes $\{x, y\}$ via $w_u b p_u u'$ in length at most $(7.4 + 8 + 1.15)\log_2 n + 1 \le 18\log_2 n$, so $(x, y)$ fails to synchronize within $18\log_2 n$ steps with probability at most $2(51 K_{\mathrm{pair}} n^{-0.12})^{300} \ll n^{-6.05}$. Union-bounding over $\binom{n}{2}$ pairs yields $\PP(\calE_{\mathrm{pair}}^c \setminus \calC_{\le 3}) \le 6\times 10^5/n^4$.

On $\calS \cap \calC_{\le 3}$, forward pair-synchronization cannot rely on $\calC_{\le 3}^c$, so Proposition~(prop:reach) instead reverses direction and runs backward BFS from the unique minimal closed set $T$. Evaluating the Lyapunov potential $\Phi(s) = (s+1)^{-1}$ yields an exact closed-form contraction factor strictly below $3/4$ on supercritical binomial layers conditioned on survival, driving rapid reachability without any non-asymptotic branching approximation.

**Proposition (Reachability on $\calS\cap\calC_{\le 3}$).** 
On $\calS \cap \calC_{\le 3}$, the automaton $\calA$ possesses a unique minimal nonempty closed set $T \subseteq [n]$ with $1 \le |T| \le 3$, and the event $\calE_{\mathrm{reach}}$ that every $x \in [n]$ satisfies $\dist(x \to T) \le 18\log_2 n$ whenever $\calA \in \calS \cap \calC_{\le 3}$ obeys $\PP(\calS \cap \calC_{\le 3} \cap \calE_{\mathrm{reach}}^c) = O(n^{-4})$ \textup{(}and explicitly $\le n^{-4}$ for all $n \ge N_0 = 2^{500}$\textup{)}.

**Proof.** 
On $\calS$, the intersection $T$ of all nonempty closed sets is nonempty, closed, unique, minimal ($1 \le |T| \le 3$ on $\calC_{\le 3}$), and globally reachable (the event $\calR_T$ that every $x \in [n]$ has finite distance to $T$ holds). Fix a set $T$ of size $1 \le |T| \le 3$, write $F_T := \{\delta_a(T) \cup \delta_b(T) \subseteq T\}$ (so $\sum_{|T| \le 3}\PP(F_T) \le 2/n$), and run backward BFS from $B_0^- = L_0^- := T$.

At depth $d$, set $U_d := [n]\setminus B_d^-$, $L_{d+1}^- := \{v \in U_d : \{\delta_a(v), \delta_b(v)\} \cap L_d^- \ne \emptyset\}$, and $B_{d+1}^- := B_d^- \sqcup L_{d+1}^-$, with sizes $m_d := |B_d^-|$, $s_d := |L_d^-|$, and $u_d := |U_d|$. Conditioned on the BFS filtration $\calH_d$, each vertex of $U_d$ fails to enter $L_d^-$ independently with probability $q_d := (u_d/(u_d + s_d))^2$, so $s_{d+1} \mid \calH_d \sim \Bin(u_d, p_d)$ where $p_d := 1 - q_d$.

*Early supercritical growth.* While $m_d < 0.05\,n$ (so $u_d > 0.95\,n$), we have $\mu := u_d p_d \ge 1.8525\,s_d$. Set $\Phi(s) := (s+1)^{-1}$. For $Y \sim \Bin(u_d, p_d)$, the exact binomial identity
\[
  \EE\!\left[\frac{\ind_{Y \ge 1}}{Y + 1}\right]
  \;=\; \frac{1 - (1 - p_d)^{u_d+1}}{(u_d+1)p_d} - (1 - p_d)^{u_d}
  \;=\; \frac{1 - (1 + \mu)(1 - p_d)^{u_d}}{(u_d + 1)p_d}
  \;<\; \frac{1 - (1 + \mu)e^{-2s_d}}{\mu}
\]
(using $(1 - p_d)^{u_d} = (1 + s_d/u_d)^{-2u_d} > e^{-2s_d}$ and the fact that $(1 - e^{-2s})/\mu - e^{-2s}$ decreases strictly in $\mu$) gives
\[
  (s + 1)\EE\bigl[\Phi(Y)\ind_{Y \ge 1}\bigr]
  \;<\; \frac{s + 1}{1.8525\,s}\bigl(1 - (1 + 1.8525\,s)e^{-2s}\bigr) \;<\; \frac{3}{4}
\]
for every integer $s \ge 1$ and every $n \ge 2$ (evaluating to $< 0.663$, $< 0.740$, and $< 4/5.5575 < 0.720$ at $s = 1$, $s = 2$, and $s \ge 3$, respectively). Setting $K'_0 := \lceil 100\ln n\rceil$ and $t'_1 := \lceil 7.5\log_2 n\rceil$ ($7.5\log_2(4/3) > 3.11$), Markov's inequality yields $\PP(1 \le s_j < K'_0 \text{ for all } j \le t'_1 \mid F_T) \le \frac{K'_0}{2}(3/4)^{t'_1} = o(n^{-3})$. Once $s_{d_0} \ge K'_0$, Chernoff's bound gives $\PP(s_{d+1} < 1.5\,s_d \mid \calH_d) \le n^{-3.35}$, so $m_{d_1} \ge 0.05\,n$ (with $s_{d_1} > 0.013\,n$) is reached in at most $\lceil 1.8\log_2 n\rceil$ further steps outside probability $o(n^{-3})$.

*Macroscopic sweep and endgame.* While $x_d := u_d/n > 0.05$, Hoeffding's inequality ($u_{d+1} \le u_d q_d + 0.001\,n$ outside probability $e^{-2\times 10^{-6}n}$) drives $u_{d_2} \le 0.05\,n$ in at most $31$ steps: while $y_d := s_d/n < 0.4\,x_d$ we have $y_{d+1} \ge 1.14\,y_d$ (at most $26$ steps), and $y_d \ge 0.4\,x_d$ is absorbing with $x_{d+1} \le 0.54\,x_d$ (at most $5$ steps).

Finally, on $\calR_T \cap \calE_{\mathrm{exp}, 20}$, every $U_t$ satisfies $U_t \sqcup (N^+(U_t)\setminus U_t) \subseteq U_{t-1}$, which collapses $u_t$ to $0$ in at most $7.28\log_2 n + 19$ steps. Summing all three stages gives total depth $< 17\log_2 n < 18\log_2 n$ for $n \ge N_0$, and multiplying the conditional failure $o(n^{-3})$ by $\sum_{|T| \le 3}\PP(F_T) \le 2/n$ yields $\PP(\calS \cap \calC_{\le 3} \cap \calE_{\mathrm{reach}}^c) \le n^{-4}$.

**Corollary (Second-order non-synchronizing asymptotic).** 
With $q_* \in (e^{-2}, 1)$ satisfying $q_* = e^{-2(1-q_*)}$ and $q_2 = 2 - q_* + 3q_*^2 + \frac{q_*(1-q_*)}{(1-2q_*)^2}$ as in Theorem~(thm:A), every integer $n \ge 2$ satisfies
\[
  \PP(\calA \notin \calS) \;=\; \frac{q_*}{n} + \frac{q_2}{n^2} + O\!\left(\frac{1}{n^3}\right).
\]

**Proof.** 
We partition $\{\calA \notin \calS\}$ into four disjoint regimes according to $|Z_{\mathrm{sink}}|$ and $\calC_2$, absorbing finitely many small $n$ into $O(n^{-3})$, and set $B_\infty^-(T) := \{x \in [n] : \dist(x \to T) < \infty\}$ (with $B_\infty^-(1) := B_\infty^-(\{1\})$).

First, suppose $|Z_{\mathrm{sink}}| \ge 2$. Every such automaton is non-synchronizing. By Bonferroni's inequalities, $\PP(|Z_{\mathrm{sink}}| \ge 2) = \binom{n}{2}n^{-4} + O(n^{-3}) = \frac{1}{2n^2} + O(n^{-3})$.

Second, suppose $|Z_{\mathrm{sink}}| = 1$ and $\calA \notin \calS$. By symmetry this equals $n\,\PP(Z_{\mathrm{sink}} = \{1\},\; 1 \le |B_\infty^-(1)| \le n-1)$. For $m_0 := \lfloor 0.05\,n\rfloor < |B_\infty^-(1)| \le n-1$, the supercritical-growth and macroscopic-sweep stages of Proposition~(prop:reach) reach $u_{d_2} \le 0.05\,n$ outside probability $o(n^{-3})$, leaving a sink-free nonempty closed set $[n]\setminus B_\infty^-(1) \subseteq U_{d_2}$ of size $2 \le k \le 0.05\,n$ with probability at most $\sum_{k=2}^{\lfloor 0.05n\rfloor}\binom{n-1}{k}(k/n)^{2k} = O(n^{-2})$, contributing $n\cdot n^{-2}\cdot O(n^{-2}) = O(n^{-3})$.

For $1 \le m \le m_0$ and an $m$-subset $M \ni 1$, we have $\PP(Z_{\mathrm{sink}} = \{1\},\; B_\infty^-(1) = M) = n^{-2}\,p_{\mathrm{reach}}(m, n)\,((1 - m/n)^2 - n^{-2})^{n-m}$, where $p_{\mathrm{reach}}(m, n)$ is the probability that every state in $M\setminus\{1\}$ reaches $1$ inside $M$ (with $p_{\mathrm{reach}}(1, n) = 1$). For $m \ge 2$, stratify $p_{\mathrm{reach}}(m, n)$ by the number $k \ge m - 1$ of transitions from $M\setminus\{1\}$ landing inside $M$. At $k = m - 1$, these are the $2^{m-1}m^{m-2}$ edge-labeled spanning in-arborescences $(T, c)$ rooted at $1$ (pairwise disjoint, each of probability $n^{-(m-1)}(1 - m/n)^{m-1}$).

At $k = m$, pairing a spanning in-arborescence $(T, c)$ with an extra edge $(v, \bar{c}_v) \to w \in M$ ($v \in M\setminus\{1\}$) generates each reaching $m$-edge configuration *twice* if $w \notin \desc_T(v) := \{u \in M : u \text{ reaches } v \text{ in } T\}$ (removing either outgoing edge of $v$ leaves a spanning in-arborescence) and *once* if $w \in \desc_T(v)$. Hence the number of reaching $m$-edge configurations is $N_{\mathrm{reach}}^{(1)}(m) = 2^{m-2}(m(m-1)m^{m-2} + D_m)$, where $D_m := \sum_T \sum_{v \in M\setminus\{1\}}|\desc_T(v)| = \sum_T \sum_{w \in M\setminus\{1\}}\depth_T(w)$ (each occurring with probability $n^{-m}(1 - m/n)^{m-2}$). Finally, $k \ge m + 1$ contributes at most $2^{m-1}m^{m-2}n^{-(m-1)}\binom{m-1}{2}(m/n)^2$.

Let $T(z) := \sum_{m=1}^\infty \frac{m^{m-1}}{m!}z^m = z e^{T(z)}$ be the Cayley tree generating function, so at $z_0 := 2 e^{-2}$ we have $T(z_0) = 2 q_*$ and $z_0 T'(z_0) = \frac{2q_*}{1 - 2q_*}$. Root-subtree decomposition yields $F(z) := \sum_{m=1}^\infty \frac{m D_m}{m!}z^m = z e^{T(z)}(z T'(z) + F(z))$, hence $F(z) = \frac{T(z)^2}{(1 - T(z))^2}$.

Setting $a_m := \frac{2^{m-1}m^{m-2}}{(m-1)!}e^{-2m} < (0.74)^m$, for $1 \le m \le \lfloor n^{1/3}\rfloor$ expanding $\binom{n-1}{m-1}((1 - m/n)^2 - n^{-2})^{n-m}p_{\mathrm{reach}}(m, n)$ cancels all $m^2/n$ terms identically ($-\frac{m(m-1)}{2} + (m^2 - 1) - \frac{m(m-1)}{2} = m - 1$), leaving $a_m(1 + \frac{m-1}{n} + \frac{D_m}{2 m^{m-2}n} + O(m^4/n^2))$, while the tail $m > n^{1/3}$ is $O(0.85^{n^{1/3}})$. Summing via $\sum_{m=1}^\infty a_m = q_*$, $\sum_{m=1}^\infty m a_m = \frac{q_*}{1-2q_*}$, and $\sum_{m=1}^\infty \frac{a_m D_m}{2 m^{m-2}} = \frac{1}{4}F(z_0) = \frac{q_*^2}{(1-2q_*)^2}$ gives
\[
  \PP\bigl(|Z_{\mathrm{sink}}| = 1,\; \calA \notin \calS\bigr) \;=\; \frac{q_*}{n} + \frac{1}{n^2}\left(\frac{q_*(1-q_*)}{(1-2q_*)^2} - q_*\right) + O\!\left(\frac{1}{n^3}\right).
\]

Third, suppose $|Z_{\mathrm{sink}}| = 0$, $\calC_2$ holds, and $\calA \notin \calS$. On $\{|Z_{\mathrm{sink}}| = 0\}$, distinct closed $2$-sets are disjoint (overlap probability $O(n^{-4})$). Among the $3 \times 3 = 9$ sink-free closed actions on $T = \{u, v\}$, the $3$ bijective actions force $\calA \notin \calS$, contributing $\binom{n}{2}\frac{3}{n^4}(1 - O(1/n)) = \frac{3}{2n^2} + O(n^{-3})$.

The remaining $6$ actions include a constant letter that synchronizes $T$, so $\calA \notin \calS$ holds if and only if $|B_\infty^-(T)| < n$ (otherwise routing states into closed $T$ one by one synchronizes $\calA$). By the $2$-rooted Cayley forest enumeration ($2 m^{m-3}\cdot 2^{m-2}$ edge-labeled in-forests on $m$ vertices rooted at $T$, summing to $\sum_{m=2}^\infty \frac{2 m^{m-3}}{(m-2)!}z_0^m = T(z_0)^2 = 4q_*^2$) and Proposition~(prop:reach), this event has conditional probability $q_*^2 + O(1/n)$, contributing $\binom{n}{2}\frac{6}{n^4}(q_*^2 + O(1/n)) = \frac{3q_*^2}{n^2} + O(n^{-3})$.

Finally, suppose $|Z_{\mathrm{sink}}| = 0$, $\calC_2^c$ holds, and $\calA \notin \calS$. This event is contained in $\calC_3 \cup (\calE_{\mathrm{pair}}^c \setminus \calC_{\le 3})$, whose probability is at most $\binom{n}{3}(3/n)^6 + O(n^{-4}) = O(n^{-3})$ by Theorem~(thm:pair-sync). Summing these four disjoint regimes yields $\frac{q_*}{n} + \frac{q_2}{n^2} + O(n^{-3})$.

We now turn to the lower-tail construction for Theorem~(thm:C). By Aldous and Pitman~\cite{AldousPitman1994}, the mapping-walk of a uniform random mapping $\delta_a$ rescales to a reflecting Brownian bridge, whose small-cycle regime $|C(\delta_a)| = o(\sqrt{n})$ reduces to a single Brownian excursion with breadth-first layer sizes governed by the excursion local time (critical branching profile). Writing the rescaled unit-mass layer-size profile as $g = f^2$ ($\int_0^x g = \int_0^x f^2 = 1$) with Dirichlet boundary conditions $f(0) = f(x) = 0$ turns the branching large-deviation action on $[0, x]$ into $\frac{1}{2}\int_0^x (g')^2/g = 2\int_0^x (f')^2 \ge 2\pi^2/x^2$ by Wirtinger's inequality, uniquely minimized by $f(u) \propto \sin(\pi u/x)$ (matching the Brownian-excursion small-height constant $2\pi^2$ of Chung~\cite{Chung1976}), which directly motivates the sine-squared profile $\mu_j = C\sin^2\theta_j$ in Lemma~(lem:stage2-ou). By contrast, each step of the alternating map $\delta_{ab}$ consumes two letters, halving the step horizon to $T = x/2$ (quadrupling the action) while doubling the compound-Poisson offspring variance to $\sigma^2 = 2$ (halving it), for a net action of $2\pi^2/(2(x/2)^2) = 4\pi^2/x^2$.

Converting this scaling picture into a sharp, non-asymptotic lower bound runs into two obstructions. First, naive unconditioned Galton--Watson forest-height products fail dramatically as a lower bound: at $(r, m, h) = (2, 10, 1)$ with $\nu = 1 - r/m = 0.8$, the exact labeled forest probability is $\PP_{2,10}(\Height \le 1) = 2^8/(2\cdot 10^7) = 1.28\times 10^{-5} \ll \PP_{\GW(\Pois(0.8))}(\Height \le 1)^2 \approx 0.414338$, a $32{,}370\times$ violation. Second, for any state-independent ($c = 0$) Stage-2 tilted martingale over $T = x_2\sqrt{n}$ steps of mass $M_2 n := \sum_{j=0}^{T-1}\mu_j$, Cauchy--Schwarz yields $\Var(M_T) = \sum_{j=1}^T \mu_j^{-1} \ge T^2/(M_2 n + \mu_T - \mu_0) = (1 - o(1))x_2^2/M_2$; at $x = O(1)$, keeping $\Var(M_T) \ll 1$ therefore forces a short Stage-2 duration $x_2 \ll \sqrt{M_2}$, inflating the KL action proportional to $1/x_2^2$. We overcome both barriers by combining a Pad\'e-tightened supercritical Stage~1 (Lemma~(lem:stage1-gw)), a unified sine-squared Stage~2 with optional stopped Ornstein--Uhlenbeck (OU) mean-reversion feedback (Lemma~(lem:stage2-ou)), and a parity-free $B$-block Cayley forest Stage~3 (Proposition~(prop:lower-tail)).

Stage~1 applies a brief supercritical $\GW(1 + a/s_0)$ boost to lift tiny initial cycle counts $k_0 \le y\sqrt{n}$ to macroscopic layer size $k_{s_0} = \Theta(s_0)$, preventing Stage~2's variance sum $A = \sum_{j=1}^T \mu_j^{-1}$ from exploding near $\theta_0 = 0$.

**Lemma (Stage-1 supercritical $\GW(\lambda)$ boost).** 
Let $a \ge 1$, $s_0 \ge \max(1000, \lceil 200(a^2+1)\rceil)$, and $\lambda := 1 + a/s_0 \in (1, 1.0025]$. Let $W = (W_t)_{t=0}^{s_0} \sim \GW(\Pois(\cdot))$ with $W_0 = 1$ and total mass $S_{s_0} := \sum_{t=0}^{s_0-1} W_t$, and set $f_a := (e^a - 1)/a$ and $s_a := (e^a - 1)(1 - e^{-a})/a^2$.

  
-  *Pointwise Radon--Nikodym bound.* Along any trajectory $w = (w_0, \dots, w_{s_0})$ with $w_0 = 1$,
  \[
    \frac{d\PP_{\GW(1)}}{d\PP_{\GW(\lambda)}}(w) \;=\; \lambda^{1 - w_{s_0}}e^{(\lambda - 1 - \ln\lambda)S_{s_0}} \;\ge\; \lambda^{-w_{s_0}} \;\ge\; e^{-(a/s_0)w_{s_0}}.
  \]
  
-  *Single-tree survival and window bound.* The event $E_1 := \{0.123 f_a s_0 \le W_{s_0} \le 3.24 f_a s_0,\; S_{s_0} \le 18.36 s_a s_0^2\}$ satisfies
  \[
    \PP_{\GW(1), W_0 = 1}(E_1) \;\ge\; \frac{0.067\,a}{s_0}e^{-3.24(e^a - 1)}.
  \]
  
-  *Disjoint $k_0$-tree sum.* For every integer $k_0$ with $1 \le k_0 \le 0.05\,s_0$, a $\GW(\Pois(1))$ forest $(Z_t)$ starting at $Z_0 = k_0$ obeys
  \begin{multline*}
    \PP_{\GW(1), Z_0 = k_0}\!\left(0.123 f_a s_0 \le Z_{s_0} \le 3.24 f_a s_0,\; \sum_{t=0}^{s_0-1} Z_t \le (18.36 s_a + 0.20)s_0^2\right) \\
    \;\ge\; 0.44\,k_0\,\PP_{\GW(1), W_0 = 1}(E_1).
  \end{multline*}

**Proof.** 
*Part~(lem:stage1-gw:rn*.) Multiplying $\frac{e^{-w_t}w_t^{w_{t+1}}/w_{t+1}!}{e^{-\lambda w_t}(\lambda w_t)^{w_{t+1}}/w_{t+1}!} = e^{(\lambda-1)w_t}\lambda^{-w_{t+1}}$ over $0 \le t < s_0$ and using $\lambda - 1 - \ln\lambda \ge 0$ and $\ln\lambda \le a/s_0$ gives the identity and lower bounds.

*Part~(lem:stage1-gw:single*.) For $u > 0$, differentiating $\ln(1 - \frac{u}{2} + \frac{u^2}{12}) - \ln(1 + \frac{u}{2} + \frac{u^2}{12}) + u$ gives $\frac{u^4/144}{1 - u^2/12 + u^4/144} > 0$, proving the $[2/2]$-Pad\'e sandwich $\frac{1}{u} + \frac{1}{2} \le \frac{1}{1 - e^{-u}} \le \frac{1}{u} + \frac{1}{2} + \frac{u}{12}$. For $p_t(\lambda) := \PP_{\GW(\lambda)}(W_t > 0)$, the recursion $p_{t+1}(\lambda) = 1 - e^{-\lambda p_t(\lambda)}$ therefore satisfies $\frac{1}{\lambda p_t} + \frac{1}{2} \le \frac{1}{p_{t+1}} \le \frac{1}{\lambda p_t} + 0.584$, which iterates to
\[
  \frac{\lambda - 1}{0.588(\lambda - \lambda^{-s_0})} \;\le\; p_{s_0}(\lambda) \;\le\; \frac{2(\lambda - 1)}{\lambda(1 - \lambda^{-s_0})}.
\]
From $\Var_\lambda(W_{s_0}) = \lambda^{s_0}\frac{\lambda^{s_0}-1}{\lambda-1}$ and $\mu_{\mathrm{cond}} := \lambda^{s_0}/p_{s_0}(\lambda) \in [0.495 f_a s_0, 0.589 f_a s_0]$, we obtain $\EE_\lambda[W_{s_0}^2 \mid W_{s_0} > 0]/\mu_{\mathrm{cond}}^2 \le \frac{2(\lambda-1)}{\lambda(1-\lambda^{-s_0})} + \frac{2}{\lambda} \le 2.02$.

Applying Paley--Zygmund at $\kappa = 1/4$ (probability $> 0.2784$) and subtracting Markov's bounds at $5.5$ on $W_{s_0}$ and $18$ on $S_{s_0}$, the inner event $E'_1 := \{\frac{1}{4}\mu_{\mathrm{cond}} \le W_{s_0} \le 5.5\mu_{\mathrm{cond}},\; S_{s_0} \le 18\,\EE_\lambda[S_{s_0} \mid W_{s_0} > 0]\} \subseteq E_1$ obeys $\PP_{\GW(\lambda)}(E'_1) \ge 0.040\,p_{s_0}(\lambda)$ and $\frac{a}{s_0}W_{s_0} \le 5.5\cdot 0.588(\lambda^{s_0+1}-1) < 3.24(e^a - 1)$ on $E'_1$. Applying Part~(lem:stage1-gw:rn) proves Part~(lem:stage1-gw:single).

*Part~(lem:stage1-gw:multi*.) For $k_0$ independent $\GW(\Pois(1))$ trees $T_1, \dots, T_{k_0}$, consider the pairwise-disjoint events $F_i$ that $T_i \in E_1$, $W_{s_0}^{(j)} = 0$ for all $j \ne i$, and $\sum_{j \ne i} S_{s_0}^{(j)} \le 4 k_0 s_0$ ($1 \le i \le k_0$). By Lemma~(lem:inhom-map)(lem:inhom-map:mean) ($p_{s_0}(1) \le 2/(s_0+2)$), $(1 - p_{s_0}(1))^{k_0-1} > 0.89$, and since $\EE[S_{s_0}^{(j)} \mid W_{s_0}^{(j)} = 0] \le 2 s_0$, Markov's inequality gives $\PP(\sum_{j \ne i} S_{s_0}^{(j)} \le 4 k_0 s_0 \mid W_{s_0}^{(j)} = 0 \text{ for all } j \ne i) \ge 1/2$. Summing $\PP(F_i)$ over $1 \le i \le k_0$ yields the bound.

To defeat the Cauchy--Schwarz variance wall of a plain ($c = 0$) Stage-2 tilt in the global regime, Lemma~(lem:stage2-ou) sets a state-dependent mean-reversion rate $\gamma_j = c/\mu_{j+1}$ that balances the per-step Poisson variance $1/\mu_{j+1}$ and keeps $\Var(\hat{M}_j) \lesssim 1/(2c)$ uniformly across all layers. Reverting to the unbiased transition $\Pois(Z_j)$ at the stopping time $\tau = \inf\{j \ge 0 : Z_j < m_0\mu_j\}$ prevents the relative-entropy penalty $\varphi(1 + \gamma_j(1 - M_j)/M_j)$ from blowing up near $M_j = 0$, while contributing zero post-$\tau$ relative entropy.

**Lemma (Sine-squared Stage-2 tilt and stopped-OU feedback).** 
Set $\varphi(v) := v\ln v - v + 1$ for $v > 0$, noting $\varphi(u^2) \le 2(1 + (u-1)_+/3)(u-1)^2$ and the identity $\varphi(ab) = b\varphi(a) + a\varphi(b) + (a-1)(b-1)$. Fix a sine-squared profile $\mu_j := C\sin^2\theta_j$ \textup{(}$0 \le j \le T$\textup{)} where $\theta_j := \theta_0 + j\omega$, $0 < \theta_0 \le \pi/2$, $\theta_0 < \theta_T < \pi$, and $Z_0 = \mu_0 \in \ZZ_{\ge 1}$. Put
\begin{align*}
  M_2 n &\;:=\; \sum_{j=0}^{T-1}\mu_j \;=\; C\!\left(\frac{T}{2} - \frac{\sin(2\theta_T - \omega) - \sin(2\theta_0 - \omega)}{4\sin\omega}\right), \\
  D_{\mathrm{KL}}^{\mathrm{base}} &\;:=\; \sum_{j=0}^{T-1}\mu_j\varphi\!\left(\frac{\mu_{j+1}}{\mu_j}\right) \;\le\; 2\!\left(1 + \frac{\omega}{3\sin\theta_0}\right)\!C\omega^2\!\left(\frac{T}{2} + \frac{\sin(2\theta_T) - \sin(2\theta_0)}{4\sin\omega}\right), \\
  A &\;:=\; \sum_{j=1}^T \mu_j^{-1} \;\le\; \frac{\cot\theta_0 - \cot\theta_T}{C\omega} + \frac{\csc^2\theta_T}{C}.
\end{align*}

Given either $c = 0$ \textup{(}with $\tau := \infty$\textup{)} or $1 \le c \le 0.01\min_{0 \le j \le T}\mu_j$ together with $0 < m_0 < m_1 < 1$ and stopping time $\tau := \inf\{j \ge 0 : Z_j < m_0\mu_j\}$, define $\gamma_j := c/\mu_{j+1} \in [0, 0.01]$ and $M_j := Z_j/\mu_j$. Let $\widetilde{\PP}$ be the proposal law with $Z_{j+1} \mid \calF_j \sim \Pois(\mu_{j+1}((1-\gamma_j)M_j + \gamma_j))$ for $j < \tau$ and $\Pois(Z_j)$ for $j \ge \tau$, coupled identically up to $\tau$ with the unstopped chain $\hat{Z}_{j+1} \mid \calF_j \sim \Pois(\mu_{j+1}((1-\gamma_j)\hat{M}_j + \gamma_j))$ \textup{(}$\hat{D}_j := \hat{M}_j - 1$, $\EE_{\hat{\PP}}[\hat{M}_j] = 1$\textup{)}, and write $\hat{N}_2 := \sum_{j=0}^{T-1}\hat{Z}_j$.

  
-  *Plain tilt \textup{(*$c = 0$\textup{)}.} We have $D_{\mathrm{KL}}(\widetilde{\PP}\|\PP_{\GW(1)}) \le D_{\mathrm{KL}}^{\mathrm{base}}$, $\Var(M_T) = A$, and
  \[
    \SD\!\left(\sum_{j=0}^{T-1} Z_j\right) \;\le\; M_2 n\sqrt{\frac{\cot\theta_0}{C\omega}} + \sqrt{\frac{C}{\omega}}\left(\frac{0.60}{\omega} + 1\right) + \sqrt{C}\left(\frac{2}{\omega} + 1\right).
  \]
  
-  *Stopped-OU feedback \textup{(*$1 \le c \le 0.01\min\mu_j$ and $\omega \le 0.002\sin\theta_T$\textup{)}.}
  

    
- $V_{j+1} := \Var_{\hat{\PP}}(\hat{M}_{j+1}) = (1-\gamma_j)^2 V_j + \mu_{j+1}^{-1}$, whence $V_j \le V_{\max} := \min(A,\, \frac{1.01}{2c})$.
    
- $\hat{\PP}(\hat{M}_j < m_1) \le e^{-\frac{c}{2}(1-m_1)^2}$ for all $j \le T$, and $p_\tau := \hat{\PP}(\tau \le T) \le (1 + 1.011(c + \sqrt{c/2})A)e^{-\sqrt{2c}(1-m_0)}$.
    
- $\Var_{\hat{\PP}}(\hat{N}_2) \le \frac{1.01 M_2 n C^2}{c^2}(1 + \frac{c}{2C})$.
    
- The relative entropy satisfies
    \begin{align*}
      D_{\mathrm{KL}}\bigl(\widetilde{\PP}\,\|\,\PP_{\GW(1)}\bigr)
      &\;\le\; D_{\mathrm{KL}}^{\mathrm{base}} + \left(\frac{1.021\,c}{4 m_1} + 0.51\,c^2\frac{(1-m_0)^2}{m_0}e^{-\frac{c}{2}(1-m_1)^2}\right)A \\
      &\qquad + c\left(2\ln\frac{1}{\sin\theta_0} + 2.02\,\ind_{\theta_T > \pi/2}\ln\frac{1}{\sin\theta_T}\right)\sqrt{V_{\max} p_\tau}.
    \end{align*}
  

**Proof.** 
The trigonometric sum for $M_2 n$ is exact; the upper bound on $D_{\mathrm{KL}}^{\mathrm{base}}$ follows from $\varphi(\sin^2\theta_{j+1}/\sin^2\theta_j) \le 2(1 + \frac{\omega}{3\sin\theta_0})\frac{(\sin\theta_{j+1}-\sin\theta_j)^2}{\sin^2\theta_j}$ and $4\sin^2(\omega/2) \le \omega^2$; and the bound on $A$ follows by integral comparison of $\csc^2\theta$ on either side of $\pi/2$.

*Part~(lem:stage2-ou:plain*.) At $c = 0$, $M_j$ is a martingale with $\EE[M_j] = 1$, $\Var(M_j) = \sum_{i=1}^j \mu_i^{-1}$, and step-by-step Poisson KL $\EE[Z_j]\varphi(\mu_{j+1}/\mu_j) = \mu_j\varphi(\mu_{j+1}/\mu_j)$. Applying Minkowski's inequality to $\sum_{j=0}^{T-1}\mu_j(M_j - 1)$ and splitting the integral of $\sin^{3/2}\theta\sqrt{-\cos\theta}$ on $[\pi/2, \pi]$ via $\int_0^1 (1-u^2)^{1/4}u^{1/2}\,du \le \int_0^1 (1 - u^2/4)u^{1/2}\,du = 25/42 < 0.60$ yields the standard deviation bound.

*Part~(lem:stage2-ou:ou*.) (i) Computing $\Var_{\hat{\PP}}(\hat{M}_{j+1})$ from the conditional mean and variance of $\hat{Z}_{j+1}$ gives $V_{j+1} = (1-\gamma_j)^2 V_j + \mu_{j+1}^{-1} \le (1 - 2\gamma_j + \gamma_j^2)V_j + \gamma_j/c$, whence induction gives $V_j \le \frac{1}{c(2 - 0.01)} < \frac{1.01}{2c}$ and trivially $V_j \le A$.

(ii) For any $\lambda \in (0, 2\mu_{j+1})$, the inequality $e^{-s} - 1 \le -s + s^2/2$ at $s := \lambda/\mu_{j+1}$ gives
\[
  \EE_{\hat{\PP}}\bigl[e^{-\lambda\hat{D}_{j+1}} \;\big|\; \calF_j\bigr]
  \;\le\; e^{\lambda^2/(2\mu_{j+1})}\bigl(e^{-\lambda\hat{D}_j}\bigr)^{\rho_j}, \qquad \rho_j := (1 - \gamma_j)\!\left(1 - \frac{\lambda}{2\mu_{j+1}}\right) \in (0, 1-\gamma_j].
\]
By Jensen's inequality, $L_j(\lambda) := \ln\EE_{\hat{\PP}}[e^{-\lambda\hat{D}_j}]$ obeys $L_{j+1}(\lambda) \le (1-\gamma_j)L_j(\lambda) + \frac{\lambda^2}{2\mu_{j+1}}$, so $L_j(\lambda) \le \lambda^2/(2c)$ for all $j$; setting $\lambda = c(1 - m_1)$ yields $\hat{\PP}(\hat{M}_j < m_1) \le e^{-\frac{c}{2}(1-m_1)^2}$. For the stopping probability $p_\tau$, set $\lambda := \sqrt{2c}$ and note that by Young's inequality $e^{\gamma_j}\rho_j \le e^{\gamma_j}(1-\gamma_j) \le 1$, so $e^{-\lambda\hat{D}_j} - \sum_{i=0}^{j-1}\eta_i$ is a supermartingale with drift increments $\eta_i \le 1.011(c + \sqrt{c/2})\mu_{i+1}^{-1}$; Optional Stopping at $\tau \wedge T$ gives $p_\tau \le (1 + 1.011(c + \sqrt{c/2})A)e^{-\sqrt{2c}(1-m_0)}$.

(iii) Setting $P_{i,i} := 1$ and $P_{i,j} := \prod_{k=i+1}^j (1 - c/\mu_k)$ for $j > i$, iterating the conditional mean $\EE_{\hat{\PP}}[\hat{M}_{k} - 1 \mid \calF_{k-1}] = (1 - c/\mu_k)(\hat{M}_{k-1} - 1)$ gives $\EE_{\hat{\PP}}[\hat{M}_j - 1 \mid \calF_i] = P_{i,j}(\hat{M}_i - 1)$ for all $j > i$. Hence $\Cov_{\hat{\PP}}(\hat{Z}_i, \hat{Z}_j) = \mu_i\mu_j P_{i,j} V_i$, and expanding $\Var_{\hat{\PP}}(\hat{N}_2)$ yields
\[
  \Var_{\hat{\PP}}(\hat{N}_2) \;=\; \sum_{i=0}^{T-1}\mu_i V_i\left(\mu_i + 2\sum_{j=i+1}^{T-1}\mu_j P_{i,j}\right).
\]
Because $\mu_j \le C$ and $P_{i,j-1} - P_{i,j} = (c/\mu_j)P_{i,j-1} \ge (c/\mu_j)P_{i,j}$, multiplying by $\mu_j^2/c$ gives $\mu_j P_{i,j} \le (C^2/c)(P_{i,j-1} - P_{i,j})$. Telescoping over $j > i$ yields $\sum_{j=i+1}^{T-1}\mu_j P_{i,j} \le (C^2/c)(P_{i,i} - P_{i,T-1}) \le C^2/c$. Substituting $V_i \le 1.01/(2c)$ from~(i) and $\mu_i \le C$ then gives
\[
  \Var_{\hat{\PP}}(\hat{N}_2)
  \;\le\; \sum_{i=0}^{T-1}\mu_i\frac{1.01}{2c}\left(C + \frac{2C^2}{c}\right)
  \;=\; \frac{1.01 M_2 n C^2}{c^2}\left(1 + \frac{c}{2C}\right).
\]

(iv) On $\{j < \tau\}$, write the ratio of Poisson means as $a b$ with $a := u_j = \mu_{j+1}/\mu_j$ and $b := 1 + \gamma_j\frac{1 - \hat{M}_j}{\hat{M}_j} \ge 1 - \gamma_j$, and apply $\varphi(ab) = b\varphi(a) + a\varphi(b) + (a-1)(b-1)$. The $b\varphi(a)$ term contributes at most $D_{\mathrm{KL}}^{\mathrm{base}}$, while the $a\varphi(b)$ term splits on $\{\hat{M}_j \ge m_1\}$ versus $\{m_0 \le \hat{M}_j < m_1\}$ using $\varphi(1+z) \le z^2/2$ ($z \ge 0$) and $\varphi(1+z) \le \frac{z^2}{2(1+z)}$ ($z < 0$).

For the cross term $(a-1)(b-1) = (u_j - 1)\gamma_j\frac{1-\hat{M}_j}{\hat{M}_j}$, we use $|\EE_{\hat{\PP}}[(1-\hat{M}_j)\ind_{j<\tau}]| = |\EE_{\hat{\PP}}[(1-\hat{M}_j)\ind_{j\ge\tau}]| \le \sqrt{V_{\max} p_\tau}$ together with $\sum_{j=0}^{T-1}\frac{|\mu_{j+1}-\mu_j|}{\mu_{j+1}} \le 2\ln\frac{1}{\sin\theta_0} + 2.02\,\ind_{\theta_T > \pi/2}\ln\frac{1}{\sin\theta_T}$. Summing over $0 \le j < T$ proves (iv).

**Proposition (Cycle--height lower tail for $\delta_a$).** 
For reals $0 < y \le x \le 0.96$, set $m := \lfloor x\sqrt{n}\rfloor$, write $\Height(\delta_a) := \max_{v \in [n]} d_{\delta_a}(v \to C(\delta_a))$ for the maximum tree height above $C(\delta_a)$, and define the $\sigma(\delta_a)$-measurable event
\[
  E_{\mathrm{dec}}(x, y) \;:=\; \bigl\{|C(\delta_a)| \le y\sqrt{n},\; \Height(\delta_a) \le m\bigr\}.
\]

  
-  *Global bound \textup{(*$0 < y \le x \le 0.96$\textup{)}.} With $y_{\mathrm{eff}} := \min(y, 0.0017\,x)$ and $N_{\mathrm{dec}}^{(a)}(x, y) := \lceil 10^{18}/(x^6 y_{\mathrm{eff}}^2)\rceil$, every integer $n \ge N_{\mathrm{dec}}^{(a)}(x, y)$ satisfies
  \[
    \PP\bigl(E_{\mathrm{dec}}(x, y)\bigr) \;\ge\; \left(\frac{y_{\mathrm{eff}}}{x}\right)^{\!2}\exp\!\left(-\frac{215}{x^2}\right).
  \]
  
-  *Exact $2\pi^2/x^2$ and $(0, 10^{-7*]$ bounds.} For every $\varepsilon \in (0, 1]$ and $0 < y \le x \le (\varepsilon/200)^7$, with $y_{\mathrm{eff}}(\varepsilon) := \min(y, 1.25\times 10^{-4}\varepsilon x)$ and $N_{\mathrm{dec}}^{(b)}(x, y, \varepsilon) := \lceil 10^{16}/(\varepsilon^{12} x^6 y_{\mathrm{eff}}(\varepsilon)^2)\rceil$, every $n \ge N_{\mathrm{dec}}^{(b)}(x, y, \varepsilon)$ satisfies
  \[
    \PP\bigl(E_{\mathrm{dec}}(x, y)\bigr) \;\ge\; \left(\frac{y_{\mathrm{eff}}(\varepsilon)}{x}\right)^{\!2}\exp\!\left(-\frac{2\pi^2 + 0.85\varepsilon}{x^2}\right).
  \]
  Moreover, for all $0 < y \le x \le 10^{-7}$ and $n \ge N_{\mathrm{dec}}^{(b)}(x, y, 0.25)$ \textup{(}$y_{\mathrm{eff}} := \min(y, 2.5\times 10^{-4}x)$\textup{)}, $\PP(E_{\mathrm{dec}}(x, y)) \ge (y_{\mathrm{eff}}/x)^2\exp(-23.78/x^2)$.

**Proof.** 
Stratify $[n]$ by $L_0 := C(\delta_a)$ ($|L_0| = k_0 \ge 1$) and layers $L_t := \{v \in [n] : d_{\delta_a}(v, L_0) = t\}$ ($|L_t| = k_t$, $1 \le t \le s$, $M_{\le s} := \sum_{t=0}^{s-1} k_t < n$, $n' := n - M_{\le s} \ge k_s \ge 1$). The induced subgraph on $[n]\setminus\bigcup_{t=0}^{s-1} L_t$ is a uniform $k_s$-rooted labeled forest $F_2$ on $n'$ vertices ($k_s (n')^{n'-k_s-1}$ such forests by Cayley's formula), giving the exact identity (with $h := m - s$)
\begin{equation}
\begin{aligned}
  &\PP\bigl(|L_0| = k_0, \dots, |L_s| = k_s,\; \Height(\delta_a) \le m\bigr) \\
  &\qquad=\; \frac{n!\,e^n}{n^n}\,\PP_{\GW(1), Z_0 = k_0}(Z_1 = k_1, \dots, Z_s = k_s) \\
  &\qquad\qquad\times \frac{k_s}{n'}\,\PP\bigl(\Pois(n') = n' - k_s\bigr)\,\PP_{k_s, n'}\bigl(\Height(F_2) \le h\bigr).
\end{aligned}
\end{equation}
By Stirling's formula, $\PP(\Pois(\lambda) = q) \in [e^{-1/(12q)}, 1]\frac{e^{-\lambda\varphi(q/\lambda)}}{\sqrt{2\pi q}}$ with $\frac{(u-1)^2}{2\max(1, u)} \le \varphi(u) \le \frac{(u-1)^2}{2\min(1, u)}$.

*Conditional forest-height bound.* For a single block with $r \ge 200$, $m' \ge \max(50r, 10^4)$, $\rho := r/\sqrt{m'} \ge 2.51$, $\nu := 1 - r/m'$, and $r' := r - 1$, let $G_r^\nu(m') := \PP_\nu(\sum_{i=1}^r N(T_i) = m') = \frac{r}{m'}\PP(\Pois(\nu m') = m' - r) \ge \frac{e^{-1/12}r}{\sqrt{2\pi}(m')^{3/2}}$ under $\GW(\Pois(\nu))^{\otimes r}$. Comparing $G_{r'}^\nu(\ell)$ to $G_r^\nu(m')$ via Stirling yields $\sup_{\ell \ge r'} G_{r'}^\nu(\ell)/G_r^\nu(m') \le 1.58$: for $\ell \ge m'/2$, writing $u = \ell/m' = 1 - t$ gives $\ln(u^{-3/2}e^{-(\rho t - 0.01)^2/(2(1-t))}) \le 1.5251\,t - 1.65005\,t^2 < 0.3525$ (ratio $< 1.58$); for $2r' \le \ell < m'/2$, the ratio is at most $\sqrt{2}e^{1/12}(3/(0.20\,e\rho^2))^{3/2} < 1.261$; and for $r' \le \ell < 2r'$, $e^{-0.09 r} \ll G_r^\nu(m')$.

Conditioning on a single tree exceeding height $h$ and iterating the survival recursion $s_{t+1} = 1 - e^{-\nu s_t} \le \frac{\nu s_t}{1 + \nu s_t/2}$ gives
\begin{equation}
  \PP_{r, m'}\bigl(\Height > h\bigr) \;\le\; 1.58\,r s_h \;\le\; \frac{3.16\,r^2/m'}{e^{rh/m'} - 1}.
\end{equation}

*Three-stage lower bound and parity-free $B$-block Stage~3.* We evaluate~(eq:exact-bijection) in three stages. In *Stage~1*, apply Lemma~(lem:stage1-gw)(lem:stage1-gw:multi) at $s_0 := \lfloor\beta_0 x\sqrt{n}\rfloor$, summing over $k_0 \in [\lceil\frac{1}{2}y_{\mathrm{eff}}\sqrt{n}\rceil, \lfloor y_{\mathrm{eff}}\sqrt{n}\rfloor]$ ($\sum k_0 \ge \frac{1}{6}y_{\mathrm{eff}}^2 n$, Stage-1 mass $M_1 := \sum_{t=0}^{s_0-1} k_t$).

In *Stage~2*, conditioned on $(k_{s_0}, M_1)$, run $T := s - s_0$ steps via Lemma~(lem:stage2-ou) and the KL--Jensen bound $\PP_{\GW(1)}(E_{\mathrm{good}}) \ge p_g e^{-(D_{\mathrm{KL}} + e^{-1})/p_g}$ on $E_{\mathrm{good}} := \{|Z_s - \mu_s| \le \delta_z\mu_s,\; |N_2 - M_2 n| \le \delta_N\eta_n n\}$ with $p_g := 1 - p_{\mathrm{fail}}$ and $\eta_n n := n - M_1 - M_2 n$.

In *Stage~3*, we split $L_s$ into $B := \lfloor k_s^2/(7.03\,n')\rfloor$ blocks: doing so keeps the exponential exponent $r_j h/m_j \approx k_s h/n'$ in~(eq:block-height) invariant while shrinking the prefactor ratio $r_j^2/m_j$ by a factor of $B$ down to roughly $7.03$, just above the $2.51^2$ Stirling threshold. In all regimes of Parts~(prop:lower-tail:global) and~(prop:lower-tail:exact) below, $k_s^2/(7.03\,n') > 2.48$, so $B \ge 2$ globally.

Partition $L_s$ into $B$ fixed blocks of sizes $r_j \in \{\lfloor k_s/B\rfloor, \lceil k_s/B\rceil\}$, set $m'_0 := \lfloor n'/B\rfloor$, $e_B := n' - B m'_0 < B$, and $\Delta := \lfloor 0.04\,m'_0\rfloor \ge B - 1 \ge 1$, and lower-bound the $F_2$-factor by summing $\prod_{j=1}^B \frac{r_j}{m_j}\PP(\Pois(m_j) = m_j - r_j)\PP_{r_j, m_j}(\Height \le h)$ over the balanced simplex slice $\calM_B := \{\vec{m} \in \ZZ^B : \sum_{j=1}^B m_j = n',\; \max_j |m_j - m'_0| \le 2\Delta\}$.

To lower-bound $|\calM_B|$ uniformly for every $B \ge 2$, set $b_2 := \lfloor(B-1)/2\rfloor$, draw independent uniform variables $U'_1, \dots, U'_{b_2}$ and $V'_1, \dots, V'_{b_2}$ (plus an extra $T'$ when $B$ is even) on $\{-\Delta, \dots, \Delta\}$, put $X' := \sum_{j=1}^{b_2} U'_j$ and $Y' := \sum_{j=1}^{b_2} V'_j$, and set $m_j := m'_0 + U'_j$ and $m_{b_2+j} := m'_0 - V'_j$ ($1 \le j \le b_2$), with $m_{B-1} := m'_0 + e_B + T'$ when $B$ is even, and $m_B := n' - \sum_{j<B} m_j$. This maps $\{|X' - Y'| \le \Delta\}$ injectively into $\calM_B$.

When $b_2 = 0$ ($B = 2$), $\PP(|X' - Y'| \le \Delta) = 1 > \frac{1}{4\sqrt{2}}$. When $b_2 \ge 1$, cover the interval $[-\lfloor L_B/2\rfloor,\, -\lfloor L_B/2\rfloor + L_B - 1]$ (with $K_B := \lceil 3\sqrt{b_2}\rceil \le 4\sqrt{b_2}$ and $L_B := K_B(\Delta+1)$) by $K_B$ intervals $I_\iota$ of size $\Delta + 1$; by Cauchy--Schwarz and Chebyshev's inequality,
\begin{align*}
  \PP(|X' - Y'| \le \Delta)
  &\;\ge\; \sum_{\iota=1}^{K_B}\PP(X' \in I_\iota)^2 \\
  &\;\ge\; \frac{1}{K_B}\left(1 - \frac{4 b_2\Delta(\Delta+1)/3}{L_B^2}\right)^{\!2}
  \;>\; \frac{(23/27)^2}{4\sqrt{b_2}} \;>\; \frac{1}{4\sqrt{B}},
\end{align*}
so $|\calM_B| \ge \frac{1}{4\sqrt{B}}(2\Delta + 1)^{B-1} > \frac{1}{4\sqrt{B}}(2\Delta)^{B-1}$ for all $B \ge 2$. Since $k_s/\sqrt{B n'} \ge \sqrt{7.03}$, applying~(eq:block-height) to each block cancels all powers of $n$ and $\sqrt{B}$ into the common prefactor $y_{\mathrm{eff}}^2\frac{k_s n}{x(n')^{3/2}}$.

*Part~(prop:lower-tail:global*.) Set $\beta_0 := 0.035$, $\sigma_2 := 0.252$, $T := \lfloor\sigma_2 x\sqrt{n}\rfloor$, $\theta_1 := 0.64\pi$, $\eta := 0.35$, $a := 1.3$, $c := 190/x$, $m_0 := 0.30$, $m_1 := 0.68$, $\delta_z := 0.15$, and $\delta_N := 0.18$, and write $I_{\sin/\cos}(\theta_0) := \frac{\theta_1 - \theta_0}{2} \mp \frac{\sin(2\theta_1) - \sin(2\theta_0)}{4}$. Given $(k_{s_0}, M_1)$, we have $M_1/n < 0.0241$ and $M_2 := (1-\eta)(1 - M_1/n) \in [0.634, 0.65]$. The continuous function $F(\theta_0) := \frac{k_{s_0}}{\sin^2\theta_0}\sum_{j=0}^{T-1}\sin^2(\theta_0 + j\frac{\theta_1-\theta_0}{T})$ obeys $\lim_{\theta_0 \to 0^+} F(\theta_0) = +\infty$ and
\[
  \frac{F(0.25)}{n} \;\le\; 1.005\cdot 3.24 f_a\beta_0\sigma_2 (0.96)^2\frac{I_{\sin}(0.25)}{(\theta_1 - 0.25)\sin^2(0.25)} \;<\; 0.602 \;<\; 0.634 \;\le\; M_2,
\]
so the Intermediate Value Theorem selects $\theta_0 \in (0, 0.25)$ (with $\omega := (\theta_1 - \theta_0)/T$, $C := k_{s_0}/\sin^2\theta_0$, and $\min_{0 \le j \le T}\mu_j = k_{s_0}$ since $\sin\theta_1 > \sin 0.25 > \sin\theta_0$) satisfying $F(\theta_0) = M_2 n$.

On $[0, 0.25]$, the bound $\theta_1\sin^2\theta_0 \le \theta_1\sin^2(0.25) < 0.124 < I_{\sin}(0.25) \le I_{\sin}(\theta_0)$ implies $\frac{d}{d\theta_0}(\frac{\theta_1-\theta_0}{I_{\sin}(\theta_0)}) < 0$, so $h_{\mathrm{KL}}(\theta_0) := (\theta_1 - \theta_0)\cdot\frac{\theta_1 - \theta_0}{I_{\sin}(\theta_0)}\cdot I_{\cos}(\theta_0) \le h_{\mathrm{KL}}(0)$. Evaluating Lemma~(lem:stage2-ou)(lem:stage2-ou:ou) and Stage~3 uniformly on $\theta_0 \in (0, 0.25)$ and $x \le 0.96$ (where $k_s^2/(7.03\,n') > 2.48$, giving $B \ge 2$) yields $p_{\mathrm{fail}} < 0.21$, per-block height-failure probability $\max_{1 \le j \le B}\PP_{r_j, m_j}(\Height > h) < 0.63$, and total negative exponent multiplied by $x^2$ at most $212.2 < 215$ for all $n \ge N_{\mathrm{dec}}^{(a)}(x, y)$.

*Part~(prop:lower-tail:exact*.) Set $c := 0$, $\delta := \varepsilon/160$, $\beta_0 := \varepsilon/400$, $\delta_z := \varepsilon/160$, $\delta_N := \varepsilon/80$, $a := \frac{3}{2}\ln(1/x)$, $T := \lfloor(1-\delta)(m - s_0)\rfloor$, $\omega := \pi/(m - s_0)$, and $J_{\sin/\cos} := \frac{1}{\pi}I_{\sin/\cos}(\theta_0)$ (with $\theta_1 := \theta_0 + T\omega$).

Given $(k_{s_0}, M_1)$ (with $\gamma_{\mathrm{rem}} := 1 - M_1/n \ge 1 - 10^{-12}\varepsilon^5$), define $\eta := (1 + \frac{5.5 J_{\sin}}{\delta\sin^2\theta_1})^{-1}$ as a function of $\theta_0$; the Intermediate Value Theorem then selects $\theta_0 \in (0, 0.01\delta)$ and $C := k_{s_0}/\sin^2\theta_0$ solving $C\frac{m-s_0}{n}J_{\sin} = (1-\eta)\gamma_{\mathrm{rem}}$.

Since $x \le (\varepsilon/200)^7$ and $J_{\cos} < J_{\sin}$ ($J_{\sin} - J_{\cos} = \frac{\sin(2\theta_0) + \sin(2(\pi-\theta_1))}{2\pi} > 0$), Lemma~(lem:stage2-ou)(lem:stage2-ou:plain) yields $p_{\mathrm{fail}} < 10^{-5}\varepsilon$, Stage-2 KL multiplied by $x^2$ at most $2\pi^2 + 0.15\varepsilon$, Poisson exponent multiplied by $x^2$ less than $0.36\varepsilon$, and $B$-block exponent multiplied by $x^2$ less than $0.30\varepsilon$, summing to less than $2\pi^2 + 0.85\varepsilon$. Evaluating the same inequalities (retaining $J_{\cos}/J_{\sin} < 0.922$) at $(\delta, \beta_0, \delta_z, \delta_N) = (0.04, 0.005, 0.003, 0.14)$ for $x \le 10^{-7}$ gives $p_{\mathrm{fail}} < 0.026$ and total exponent $< 23.78/x^2$.

## Proofs of Theorems~(thm:A
, \ref{thm:B), and~(thm:C)}

**Proof (Proof of Theorem~(thm:A)).** 
Set $\varepsilon_{\mathrm{rev}} := 7.40\times 10^{-6}$, $\delta_0 := 2.41\times 10^{-5}$, and $C_1 := \lceil 6.0/\delta_0\rceil = 248{,}963$.

*Base $n \ge N_0 = 2^{500*$ ledger and all-$n$ unconditional bound.} For $n \ge N_0$ (where $D_{\max}(\delta_0) \le 13\log_2\log_2 n$), Phase~1 (Theorem~(thm:phase1)(thm:phase1:conc)) yields an active set $S_0$ of size $|S_0| \le \delta_0\sqrt{n}$ and initial revealed set $U_0 = V' \cap R$ of size $|U_0| \le 3 n^{19/28} \le 0.01\varepsilon_{\mathrm{rev}}n$ in at most $248{,}963\sqrt{n} + 3 n^{9/28}$ letters, outside failure probability $2 n^{-5}$.

In Phase~2 (Section~(sec:phase2)), intersect the nine good global events: the three preimage events $\calG_{\mathrm{pre}}(L_{\max}, K_{\mathrm{pre}})$, $\calG_{\mathrm{pre}}(D_{\mathrm{pair}}, K_{\mathrm{pair}})$, and $\calG_{\mathrm{pre}}(R_0, K_0)$, together with $\calG_{\mathrm{cyc}}$, $\calG_{\mathrm{blue}}(\delta_0)$, $\calE_\nu$, $\calG_{\mathrm{mix}}$, $\bigcap_{t=0}^{L_{\mathrm{tot}}} \calG_{\mathrm{res}}(t)$, and $\calE_{D_R}$. By Lemmas~(lem:preimage), (lem:cycles), (lem:walk-conc), and~(lem:mon-dr) and Theorems~(thm:blue-conc), (thm:mixing), and~(thm:resolvent), their union of complements has probability at most $3 n^{-4.5}$.

By Proposition~(prop:phase2-core)(prop:phase2-core:reveal), the Azuma--Hoeffding reveal bounds keep $|U_{\mathrm{rev}}| < (0.01 + 0.90 + 0.01)\varepsilon_{\mathrm{rev}}n < \varepsilon_{\mathrm{rev}}n$ across all $M = \lceil\log_2\log_2 n\rceil$ epochs. By Proposition~(prop:phase2-core)(prop:phase2-core:starve) and Azuma--Hoeffding, each epoch has $\sum_{q=1}^{Q_m} Y_q \le 0.63\,T_m$, leaving more than $144 s_m$ good steps, each merging a pair with probability $> 0.0083$ (Lemma~(lem:merge-rate)). Chernoff's bound gives at least $s_m$ merges per epoch outside probability $O(n^{-9})$, reducing the active set to $|S_{\mathrm{end}}| \le s_M \le \delta_0\sqrt{n}/\log_2 n$ in $L_{\mathrm{tot}} \le 3\sqrt{n}$ letters (Theorem~(thm:rn-coupling)(thm:rn-coupling:law)).

In Phase~3, on $\calS \cap \calC_{\le 3}^c$, Theorem~(thm:pair-sync) merges $S_{\mathrm{end}}$ iteratively pair by pair in at most $|S_{\mathrm{end}}|\cdot 18\log_2 n \le 18\delta_0\sqrt{n}$ letters outside failure probability $6\times 10^5/n^4$. On $\calS \cap \calC_{\le 3}$, Proposition~(prop:reach) routes the elements of $S_{\mathrm{end}}$ one by one into the unique minimal closed set $T$ ($|T| \le 3$) in at most $18\delta_0\sqrt{n}$ letters outside probability $n^{-4}$, and since $\calA \in \calS$ the restriction $\calA|_T$ resets $T$ in at most $6$ letters.

The total word length is strictly less than $2.5\times 10^5\sqrt{n} = C_2^{\mathrm{asym}}\sqrt{n}$, and the combined failure probability is at most $10^6/n^4$. For $2 \le n < N_0$, greedy pair-BFS on the $\binom{n}{2}$ unordered state pairs gives $\rt(\calA) \le (n-1)\binom{n}{2} < n^3 \le C_2\sqrt{n}$ deterministically on $\calS$.

*Stretched-exponential upgrade \textup{(*$\gamma \in \{0.01, 0.02\}$\textup{)}.} To lift the conditional tail from polynomial to stretched-exponential without increasing the $O(\sqrt{n})$ word budget, we balance the closed-set cutoff $K = \lfloor n^\gamma\rfloor$ against $M = \lceil 2\gamma\log_2 n\rceil$ dyadic Phase~2 epochs: running $M$ epochs shrinks $|S_{\mathrm{end}}|$ to $O(\delta_0 n^{1/2 - 2\gamma})$ so that Phase~3's $O(K + \log n)$ pair-synchronization still totals $o(\sqrt{n})$ letters, while scaling all rare-event multiplicities to $\Theta(n^\gamma)$ upgrades every failure probability to $\exp(-\Omega(n^\gamma\ln n))$.

Specifically, for $n \ge 2^{850}$ ($\gamma = 0.01$) or $n \ge 2^{2050}$ ($\gamma = 0.02$), keep $\theta$, $\beta_*$, $\alpha$, $s_1$, $h_2$, $D_\nu$, $C_0$, $c_r$, $B_{\mathrm{macro}}$, $\varepsilon_{\mathrm{rev}}$, $\delta_0$, and $C_1$ unchanged and re-instantiate Sections~(sec:preimage)--(sec:phase3) with
\begin{align*}
  K &\;:=\; \lfloor n^\gamma\rfloor, &
  M &\;:=\; \lceil 2\gamma\log_2 n\rceil, \\
  s_2 &\;:=\; \lceil\gamma\log_{\beta_*} n + 2.25\ln\ln n\rceil + 41, &
  D_{\max} &\;:=\; \lceil\log_{\beta_*}(C_0 n/r_M^2)\rceil, \\
  D_{\mathrm{pair}} &\;:=\; 2K + \lceil 9\log_2 n\rceil, &
  L_{\max} &\;:=\; L_{\mathrm{macro}} + B_{\mathrm{macro}}(1 + D_{\max}) + 1, \\
  M_{\mathrm{ben}} &\;:=\; (22{,}000\,n^{1+\gamma}\ln n)^{-1}, &
  r_{\mathrm{sink}} &\;:=\; \lceil 2 n^\gamma\rceil, \\
  r_{\mathrm{tx}} &\;:=\; \lceil 1.5 n^\gamma\rceil, &
  s_{\min} &\;:=\; 2K + 20, \\
  r_0 &\;:=\; \lceil n^\gamma\ln n\rceil, &
  m_J &\;:=\; \lceil 40 n^\gamma\rceil,
\end{align*}
together with $k_{\mathrm{mix}} := \lceil\ln((L_{\max}+1)/10^{-6})/\ln(1/0.202)\rceil$, $K'_0 := \lceil 60 n^\gamma\ln n\rceil$, and $t'_1 := \lceil 6 n^\gamma\log_2 n\rceil$, choosing preimage caps $K_{\mathrm{pre}}, K_0, K_{\mathrm{pair}}$ via Lemma~(lem:preimage) at exponent $(2n^\gamma + 2)\ln n$, and setting
\[
  K_Z \;:=\; \bigl((r_{\mathrm{tx}}-1)2^{2R_0+2} + (r_{\mathrm{sink}}-1)2^{R_0+1}\bigr)K_0 \;=\; \widetilde{O}\bigl(n^{5.11\gamma}\bigr).
\]

With these parameters we have $s_M \ge \frac{1}{2}\delta_0 n^{1/2-2\gamma}$, $r_M \ge 10^5$, $D_{\max} \le 0.16\log_2 n$, $t_* + 1 \le 1.40\log_2 n$, and $L_{\max} = O((\log n)^2)$. Applying Theorem~(thm:blue-conc)(thm:blue-conc:pool)--(thm:blue-conc:dense) at preimage cap $K_{\mathrm{pre}}$ (since $D_{\max}, d_1 \le L_{\max}$) and the deferred-$\delta_b|_R$ argument of Theorem~(thm:pair-sync) on $\calG_{\mathrm{pre}}^{(-J)}(D_{\mathrm{pair}}, K_{\mathrm{pair}})$, every event and Doob bound in Sections~(sec:preimage)--(sec:phase2) fails with probability at most $\exp(-1.5\,n^\gamma\ln n)$, while $t_* + 1 \le 1.40\log_2 n$ preserves $L_{\mathrm{tot}} \le 3\sqrt{n}$ and $|U_{\mathrm{rev}}| < \varepsilon_{\mathrm{rev}}n$.

In Phase~3, outside $\calC_{\le K}$, the expansion conditions $d^+(U) \ge 2$ on $K+1 \le |U| < s_{\min}$ (failure at most $\sum_{s=K+1}^{2K+19}\binom{n}{s}(n-s)((s+1)/n)^{2s} \le \exp(-0.85\,n^\gamma\ln n)$) and $d^+(U) \ge \lceil |U|/10\rceil$ on $[s_{\min}, 0.05\,n]$ ($\le \exp(-1.7\,n^\gamma\ln n)$) activate Lemma~(lem:submod)(lem:submod:traps). Since $\sum_{1 \le |U| \le K}\PP(d^+(U) \le 1) \le 3 - \frac{2}{n} + \sum_{s=2}^K\binom{n}{s}(n-s)((s+1)/n)^{2s} < 4$, we obtain $|V_{\mathrm{trap}}(K)| \le K r_0$ outside probability $4^{r_0}/r_0! \le \exp(-2n^\gamma\ln n)$ and avoiding paths of length $|p_u| \le 2K + 8\log_2 n < D_{\mathrm{pair}}$.

Hence any pair $(x, y)$ exceeds sync length $4K + 18\log_2 n$ with probability at most
\[
  2\bigl(51 K_{\mathrm{pair}} n^{-0.12}\bigr)^{m_J} \;\le\; n^{-2}\exp\bigl(-1.5\,n^\gamma\ln n\bigr).
\]
On $\calS \cap \calC_{\le K}$ (noting $\sum_{1 \le |T| \le K}\PP(F_T) \le 2/n$), Proposition~(prop:reach) reaches $T$ in at most $t'_1 + 9.2\log_2 n + 2K + 60$ steps outside probability $\exp(-1.7\,n^\gamma\ln n)$ and resets $\calA|_T$ in fewer than $K^3$ letters. Total length remains at most $(248{,}963 + 3 + o(1))\sqrt{n} < C_2^{\mathrm{asym}}\sqrt{n}$, and the at most $30$ failure probabilities sum to at most $30\exp(-0.85\,n^\gamma\ln n) \le \exp(-0.80\,n^\gamma\ln n)$, proving~(eq:thmA-upper). Combining~(eq:thmA-upper) with Corollary~(cor:nonsync) proves Part~(thm:A:nonsync).

*Disjoint $k$-state \v{C*ern\'y-core lower bound.} For any integer $k \ge 2$, define the \v{C}ern\'y automaton $\Cerny_k$ on $\ZZ_k := \{0, \dots, k-1\}$ by $\delta_a^{\Cerny_k}(i) := (i+1)\bmod k$, $\delta_b^{\Cerny_k}(i) := i$ for $i < k-1$, and $\delta_b^{\Cerny_k}(k-1) := 0$. The word $b(a^{k-1}b)^{k-2}$ of length $(k-1)^2$ resets $\Cerny_k$.

Conversely, for any word $w \in \{a, b\}^*$ and start $i \in \ZZ_k$, let $A(w) := \#_a(w)$, let $E(w, i)$ count $b$-steps transitioning $k-1 \to 0$, and put $q(w, i) := \delta_w^{\Cerny_k}(i) \in \{0, \dots, k-1\}$. Inducting on $|w|$ gives three invariants: $q(w, i) \equiv i + A(w) + E(w, i) \pmod k$, $(k-1)E(w, i) + q(w, i) \le A(w) + i$, and $A(w) + E(w, i) \le |w|$. If $\delta_w^{\Cerny_k}(\ZZ_k) = \{q\}$, choosing $i \equiv q - A(w) + 1 \pmod k$ forces $E(w, i) \equiv -1 \pmod k$, hence $E(w, i) \ge k - 1$, $A(w) \ge (k-1)(k-2)$, and $|w| \ge (k-1)^2$, proving $\rt(\Cerny_k) = (k-1)^2$. Because $k-1$ is the unique state with $\delta_b^{\Cerny_k}(v) \ne v$ and $\delta_a^{\Cerny_k}$ orders $\ZZ_k$ uniquely, $|\Aut(\Cerny_k)| = 1$.

For any integer $k \in [\lceil 100\ln n\rceil, \lfloor 0.04\,n\rfloor]$ and each of the $n!/(n-k)!$ ordered $k$-tuples $\vec{t} = (t_0, \dots, t_{k-1})$ of distinct states in $[n]$ (with $T := \{t_0, \dots, t_{k-1}\}$), define the embedding event
\[
  E_{\Cerny}(\vec{t}) \;:=\; \bigl\{\forall\, i \in \ZZ_k,\; c \in \{a, b\} : \delta_c(t_i) = t_{\delta_c^{\Cerny_k}(i)}\bigr\} \cap \bigl\{B_\infty^-(T) = [n]\bigr\}.
\]
These events are pairwise disjoint across $\vec{t}$ (since $T$ is the unique minimal nonempty closed set and $|\Aut(\Cerny_k)| = 1$), and each implies $\calA \in \calS$ with $\rt(\calA) \ge \rt(\Cerny_k) = (k-1)^2$. Running the Chernoff supercritical-growth and macroscopic-sweep stages of Proposition~(prop:reach) from $m_0 = s_0 = k$ and bounding nonempty closed subsets of $U_{d_2}$ by $\sum_{j=1}^{\lfloor 0.05n\rfloor}\binom{n}{j}(j/n)^{2j} = O(1/n)$ shows $\PP(B_\infty^-(T) = [n]) = 1 - O(1/n) \ge 1/2$ uniformly over $k \in [\lceil 100\ln n\rceil, \lfloor 0.04\,n\rfloor]$, yielding
\begin{equation}
  \PP\bigl(\calA \in \calS \;\text{ and }\; \rt(\calA) \ge (k-1)^2\bigr) \;\ge\; \frac{1}{2}\frac{n!}{(n-k)!}\,n^{-2k}.
\end{equation}
Evaluating~(eq:cerny-core) at $k := \lfloor\sqrt{C\sqrt{n}}\rfloor + 2 = (1 + o(1))\sqrt{C}\,n^{1/4}$ ensures $(k-1)^2 > C\sqrt{n}$ strictly for all sufficiently large $n$ and gives~(eq:thmA-lower).

**Proof (Proof of Theorem~(thm:B)).** 
On $\calS$, $\rt(\calA) < n^3$ deterministically, and for $n \ge N_0 = 2^{500}$ we have $\PP(\calS) \ge 1 - \frac{2}{n} - \frac{10^6}{n^4} > \frac{1}{2}$ by Theorem~(thm:pair-sync).

*Part~(thm:B:Lp*.) For $n \ge 2^{2050}$ and $1 \le p \le \frac{1}{4}n^{0.02}$ (so $3p \le 0.75\,n^{0.02}$), splitting $\calS$ at $\rt(\calA) \le C_2^{\mathrm{asym}}\sqrt{n}$ and applying~(eq:thmA-upper) gives
\begin{align*}
  \EE\bigl[\rt(\calA)^p \;\big|\; \calA \in \calS\bigr]
  &\;\le\; \bigl(C_2^{\mathrm{asym}}\sqrt{n}\bigr)^p + 2 n^{3p}\exp\bigl(-0.80\,n^{0.02}\ln n\bigr) \\
  &\;\le\; \bigl(C_2^{\mathrm{asym}}\sqrt{n}\bigr)^p + \exp\bigl(-0.04\,n^{0.02}\ln n\bigr).
\end{align*}
Since $(X^p + Y)^{1/p} \le X + Y$ for $p \ge 1, X \ge 1, Y \ge 0$, taking $p$-th roots yields~(eq:thmB-Lp) (and Jensen's inequality gives $p = 1$). Conversely, for any sequence $p = p(n) = \omega(n^{1/4}\ln n)$, set $k := \min(\lfloor 0.04\,n\rfloor, \lceil 2p/\ln n\rceil)$. Applying~(eq:cerny-core) with $\frac{n!}{(n-k)!}n^{-2k} \ge (0.96/n)^k$ gives
\begin{align*}
  \EE\bigl[\rt(\calA)^p \;\big|\; \calA \in \calS\bigr]^{1/p}
  &\;\ge\; \left(\frac{1}{2}\left(\frac{0.96}{n}\right)^{\!k}\right)^{\!1/p}(k-1)^2 \\
  &\;\ge\; (1 - o(1))\,e^{-2}\min\!\left(\frac{2p}{\ln n},\, 0.04\,n\right)^{\!2} \;=\; \omega(\sqrt{n}).
\end{align*}

*Part~(thm:B:se*.) For $\lambda > 0$ and $\alpha \in (0, 0.008]$ (so $5\alpha/2 \le 0.02$), splitting $\calS$ at $C_2^{\mathrm{asym}}\sqrt{n}$ and using $\rt(\calA)/\sqrt{n} < n^{5/2}$ on $\calS$ gives, whenever $n \ge 2^{2050}$ and $\lambda n^{5\alpha/2} \le 0.75\,n^{0.02}\ln n$ (which holds for all $n \ge \max(2^{2050}, \lceil e^{4\lambda/3}\rceil)$),
\[
  \EE\Bigl[\exp\bigl(\lambda(\rt(\calA)/\sqrt{n})^\alpha\bigr) \;\Big|\; \calA \in \calS\Bigr]
  \;\le\; \exp\bigl(\lambda(C_2^{\mathrm{asym}})^\alpha\bigr) + 2\exp\bigl(\lambda n^{5\alpha/2} - 0.80\,n^{0.02}\ln n\bigr),
\]
yielding the stated upper bound (and finiteness of $\sup_{n \ge 2}$ since each $n \ge 2$ has finitely many $n$-state automata). Conversely, the $n!$ distinct relabelings of $\Cerny_n$ ($\rt(\Cerny_n) = (n-1)^2$, $|\Aut(\Cerny_n)| = 1$) satisfy $\PP(\calA \cong \Cerny_n) = n!/n^{2n} = \exp(-(1+o(1))n\ln n)$, so whenever $\alpha > 2/3$,
\begin{align*}
  \EE\Bigl[\exp\bigl(\lambda(\rt(\calA)/\sqrt{n})^\alpha\bigr) \;\Big|\; \calA \in \calS\Bigr]
  &\;\ge\; \frac{n!}{n^{2n}}\exp\!\left(\lambda\left(\frac{(n-1)^2}{\sqrt{n}}\right)^{\!\alpha}\right) \\
  &\;=\; \exp\Bigl(\lambda(1-o(1))n^{3\alpha/2} - (1+o(1))n\ln n\Bigr),
\end{align*}
which diverges to $\infty$ as $n \to \infty$.

**Proof (Proof of Theorem~(thm:C)).** 
*Parts~(thm:C:global* and~\ref{thm:C:exact).} For every $c_1 > 0$ (and $\varepsilon \in (0, 1]$ in Part~(thm:C:exact)) and every $n \ge N_1$, we have $n \ge \max(N_0, N_{\mathrm{dec}})$, $0 < y < \min(x, \delta_0)$, $D_{\max}(y) \le 16\log_2\log_2 n$, the floor~(eq:sM-floor), and $y\sqrt{n} \gg M L_{\max}$. By Proposition~(prop:lower-tail), $\PP(E_{\mathrm{dec}}(x, y)) \ge P_{\mathrm{lb}}$.

On the $\sigma(\delta_a)$-measurable event $E_{\mathrm{dec}}(x, y)$, applying the pure-$a$ prefix $w_1 := a^{\lfloor x\sqrt{n}\rfloor}$ leaves active set $S_0 = C(\delta_a)$ of size $|S_0| \le y\sqrt{n}$ with zero revealed Red vertices ($U_0 = \emptyset$). Running Phases~2 and~3 with initial density parameter $y$ (using Theorem~(thm:rn-coupling)(thm:rn-coupling:law), Proposition~(prop:phase2-core), and Theorem~(thm:pair-sync)) consumes at most $(19 + 10^5\ln(e/y))y\sqrt{n} \le (\min(c_1, 1) - x)\sqrt{n} \le (c_1 - x)\sqrt{n}$ letters and fails unconditionally (including $\calC_{\le 3}$) with probability at most $\frac{2}{n} + 3 n^{-4.5} + \frac{10^6}{n^4} < \frac{3}{n} < \frac{1}{2}P_{\mathrm{lb}}$. Therefore
\[
  \PP\bigl(\calA \in \calS \;\text{ and }\; \rt(\calA) \le c_1\sqrt{n}\bigr) \;\ge\; \frac{1}{2}P_{\mathrm{lb}}.
\]
Direct evaluation shows $\frac{1}{2}P_{\mathrm{lb}} \ge \exp(-24/c_1^2)$ on $(0, c_*]$ ($\frac{23.78}{0.996^2} + 0.001 < 24$), $\frac{1}{2}P_{\mathrm{lb}} \ge \exp(-270/\min(c_1, 1)^2)$ for $c_1 > c_*$ ($\max_{c_1 > c_*}\min(c_1, 1)^2\ln(2/P_{\mathrm{lb}}) < 269.3 < 270$), and $\frac{1}{2}P_{\mathrm{lb}}^{(b)}(c_1, \varepsilon) \ge \exp(-(2\pi^2 + \varepsilon)/c_1^2)$ in Part~(thm:C:exact) ($(1 - \varepsilon/300)^{-2}(2\pi^2 + 0.85\varepsilon) + 0.001\varepsilon < 2\pi^2 + \varepsilon$).

*Part~(thm:C:alln*.) Because $|\delta_\varepsilon([n])| = n \ge 2$, every synchronizing automaton has $\rt(\calA) \ge 1$, giving probability $0$ whenever $2 \le n < 1/c_1^2$. Conversely, for $n \in [\max(2, \lceil 1/c_1^2\rceil), N_1(c_1))$, the event $\{\delta_a \text{ is constant}\}$ implies $\calA \in \calS$ and $\rt(\calA) = 1 \le c_1\sqrt{n}$ with probability $n\cdot n^{-n} = n^{-(n-1)} \ge N_1(c_1)^{-(N_1(c_1)-1)} > 0$. Combining this with Part~(thm:C:global) completes the proof.

## Verification and Acknowledgments

The language models Gemini 4 Carbon, Claude Opus 5.5, and Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25415274>.

## References

- **[AldousPitman1994]** D.~J.~Aldous and J.~Pitman,
*Brownian bridge asymptotics for random mappings*,
Random Structures Algorithms **5** (1994), no.~4, 487--512,
[doi:10.1002/rsa.3240050402](https://doi.org/10.1002/rsa.3240050402).

- **[Berlinkov2016]** M.~V.~Berlinkov,
*On the probability of being synchronizable*,
in: Algorithms and Discrete Applied Mathematics (CALDAM 2016),
Lecture Notes in Comput. Sci., vol.~9602, Springer, 2016, pp.~73--84,
[doi:10.1007/978-3-319-29221-2\_7](https://doi.org/10.1007/978-3-319-29221-2_7).

- **[BerlinkovSzykula2016]** M.~V.~Berlinkov and M.~Szyku{\l}a,
*Algebraic synchronization criterion and computing reset words*,
Inform. Sci. **369** (2016), 718--730,
[doi:10.1016/j.ins.2016.07.049](https://doi.org/10.1016/j.ins.2016.07.049).

- **[Cerny1964]** J.~\v{C}ern\'y,
*Pozn\'amka k homog\'ennym experimentom s kone\v{c*n\'ymi automatmi},
Mat.-Fyz. \v{C}asopis Sloven. Akad. Vied **14** (1964), no.~3, 208--216.

- **[ChapuyPerarnau2025]** G.~Chapuy and G.~Perarnau,
*Short synchronizing words for random automata*,
ACM Trans. Algorithms **21** (2025), no.~4, Art.~41, 1--55,
[doi:10.1145/3736722](https://doi.org/10.1145/3736722),
[arXiv:2207.14108](https://arxiv.org/abs/2207.14108).

- **[Chung1976]** K.~L.~Chung,
*Excursions in Brownian motion*,
Ark. Mat. **14** (1976), no.~1--2, 155--177,
[doi:10.1007/BF02385832](https://doi.org/10.1007/BF02385832).

- **[Martinsson2023]** A.~Martinsson,
*Synchronizing random automata through repeated `a' inputs*,
[arXiv:2306.09040](https://arxiv.org/abs/2306.09040) (2023).

- **[Nicaud2016]** C.~Nicaud,
*Fast synchronization of random automata*,
in: Approximation, Randomization, and Combinatorial Optimization (APPROX/RANDOM 2016),
LIPIcs, vol.~60, Schloss Dagstuhl, 2016, pp.~43:1--43:12,
[doi:10.4230/LIPIcs.APPROX-RANDOM.2016.43](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2016.43).

- **[Shitov2019]** Y.~Shitov,
*An improvement to a recent upper bound for synchronizing words of finite automata*,
J. Autom. Lang. Comb. **24** (2019), no.~2--4, 367--373,
[doi:10.25596/jalc-2019-367](https://doi.org/10.25596/jalc-2019-367).

- **[Szykula2018]** M.~Szyku{\l}a,
*Improving the upper bound on the length of the shortest reset word*,
in: 35th Symposium on Theoretical Aspects of Computer Science (STACS 2018),
LIPIcs, vol.~96, Schloss Dagstuhl, 2018, pp.~56:1--56:13,
[doi:10.4230/LIPIcs.STACS.2018.56](https://doi.org/10.4230/LIPIcs.STACS.2018.56).

- **[Szykula2026]** M.~Szyku{\l}a,
*Synchronizing automata: open problems*,
Electron. Proc. Theor. Comput. Sci. **451** (2026), 33--47,
[doi:10.4204/EPTCS.451.3](https://doi.org/10.4204/EPTCS.451.3);
revised preprint [arXiv:2608.24245](https://arxiv.org/abs/2608.24245).

- **[SzykulaZyzik2022]** M.~Szyku{\l}a and A.~Zyzik,
*An improved algorithm for finding the shortest synchronizing words*,
in: 30th Annual European Symposium on Algorithms (ESA 2022),
LIPIcs, vol.~244, Schloss Dagstuhl, 2022, pp.~85:1--85:15,
[doi:10.4230/LIPIcs.ESA.2022.85](https://doi.org/10.4230/LIPIcs.ESA.2022.85).
