# The Sharp Unconditional Adelic Operator-Capacity Gap

**Author:** Yifan Cao  
**AI Attribution:** Mathematical research, proof development, adversarial auditing, and Lean 4 formalization were conducted with substantial assistance from **Neon** and **6.3 Astra**.

Self-contained mathematical preprints, a shared Lean 4 formalization (`SharpOperatorGap`: 16 modules, 64,653 lines, 589 public theorems/lemmas), and an exact rational interval certificate establishing the sharp unconditional adelic operator-capacity gap for full tuples $M \in \mathrm{M}_D(K)^m$ over arbitrary number fields $K$:

$$
DB(M) = 0 \iff M \text{ satisfies } \mathrm{(F)},
\qquad
\neg\mathrm{(F)} \implies DB(M) \ge \frac{\log 2}{2}.
$$

## Papers

To keep the flagship results sharply focused, completely machine-verified, and cleanly separated from secondary refinements and infinite-dimensional free-probability arguments, the work is organized into three self-contained manuscripts under `paper/`:

1. **Main Paper (Lean-verified end-to-end):** [`paper/sharp-adelic-operator-capacity-gap.pdf`](paper/sharp-adelic-operator-capacity-gap.pdf) ([LaTeX](paper/sharp-adelic-operator-capacity-gap.tex))
   - **Theorem A (Sharp gap):** For every full tuple $M \in \mathrm{M}_D(K)^m$ ($D \ge 1$), $DB(M) = 0 \iff \mathrm{(F)}$ and $\neg\mathrm{(F)} \implies DB(M) \ge \frac{1}{2}\log 2$, attained in every dimension $D \ge 1$ over every number field $K$ by $(I_D, E_{11})$.
   - **Corollary 1.3 (Sharp integer operator-capacity dichotomy):** Strengthening the dimension-independent lower bound $\operatorname{cap}(\eta_M) \ge 1$ of Mai and Speicher (2024, `arXiv:2406.15922`), every full integer tuple $M \in \mathrm{M}_D(\mathbb{Z})^m$ satisfies $\operatorname{cap}(\eta_M) \in \{1\} \cup [2, \infty)$, with $\operatorname{cap}(\eta_M) \ge 2$ outside $\mathrm{(F)}$ and $\operatorname{cap}(\eta_M) = n^2$ ($n \in \mathbb{Z}_{\ge 1}$) under $\mathrm{(F)}$ (with an explicit remark clarifying why this yields a qualitative separation threshold for $\mathrm{(F)}$ rather than an asymptotic GGOW singularity-testing speedup).
   - **Theorem B (Strictly-full gap & exact $D = 2$ minimum):** $DB(M) \ge \frac{D}{2}\log(1 + 1/D)$ for all $D \ge 2$, and exact minimum $\log 2$ for $D = 2$.
   - **Theorem C (Exact singular-pencil minimum):** Every full tuple with $\det(\sum_i z_i M_i) \equiv 0$ has $D \ge 3$ and $DB(M) \ge \frac{3}{2}\log 2$, sharp at the $3 \times 3$ skew-symmetric triple padded with coordinate blocks.
   - **Theorem D (Pairwise Newton-vertex bounds):** $|c_\alpha c_\beta| \le 2^{-\|\alpha-\beta\|_1/2} H^d$ and $|c_\alpha|^2 + |c_\beta|^2 \le H^d$ for distinct Newton vertices $\alpha \ne \beta$.
   - Arbitrary-field descent of $\mathrm{(F)}$, base-field invariance of fullness and $DB$, direct-sum additivity, and bad-prime reduction over $\mathbb{Q}$.

2. **Companion Paper I (Partially Lean-verified + Exact Rational Certificate + Analytic Proofs):** [`paper/strictly-full-minima-and-newton-polytopes.pdf`](paper/strictly-full-minima-and-newton-polytopes.pdf) ([LaTeX](paper/strictly-full-minima-and-newton-polytopes.tex))
   - **Exact nuclear minimum & unconditional logarithmic growth (Lean-verified):** $DB_*(M) \ge \log(D+1)$ (sharp at $M_{\mathrm{simp}}^{(D)}$) and $DB_K(M) \ge \max\{\frac{1}{2}\log(D+1),\; \frac{1}{2}\log(k+1),\; \log(D+1) - \frac{D}{2}\log(1 + k/D)\}$, establishing $\frac{1}{2}\log(D+1) \le \mu_{\mathrm{sf}}(D) \le g(D)$ and $\mu_{\mathrm{sf}}(D) = \Theta(\log D)$ unconditionally via nuclear Gale duality and a log-Tikhonov regularized entropy bridge directly over $K$.
   - **Uniform-rank exact minimum ($r_i \equiv k$, $D = k(m_{\mathrm{nz}} - 1)$):** $DB_K(M) \ge k\,g(m_{\mathrm{nz}} - 1)$ (lower bound Lean-verified; sharp witnesses over $\mathbb{Q}$ for $m_{\mathrm{nz}} \ge 3$ and cyclotomic fields for $m_{\mathrm{nz}} = 2$, plus odd-$k$ $\mathbb{Q}$-gap, proved analytically).
   - **Exact $R = D + 1$, $R = D + 2$, & $D = 3, 4$ minima:** $g(D) := \log(D+1) - \frac{D}{2}\log(1 + 1/D)$ is exact for $R = D + 1$ in all $D \ge 2$ (Lean-verified); $DB_K(M) \ge g(D)$ holds for all mixed-rank tuples with $R = D + 2$ (paper + exact rational check), while the exact rank-$1$ $R = D + 2$ minimum is $W_{D-1} > g(D)$ ($D \ge 3$, attained by $M_{\mathrm{star}}^{(D)}$, proved analytically); and $\mu_{\mathrm{sf}}(3) = g(3) = \frac{1}{2}\log(27/4)$ (Lean-verified) and $\mu_{\mathrm{sf}}(4) = g(4) = \log(16/5)$ (paper + exact rational interval certificate `scripts/verify_dim4_bounds.py`).
   - **Uniform two-filtration bound ($D \ge 3$, Lean-verified):** $DB(M) \ge L_3 := \frac{1}{2}\log\frac{71 + 17\sqrt{17}}{32} \approx 0.741841 > \log 2$ via generalized Bruhat bases and Ky Fan minor bounds.
   - **All-vertices Newton-polytope inequalities & $3 \times 3$ obstruction (Lean-verified except generic-rank Zariski step):** $|c_\alpha|^2 \le q_\alpha$ for $\le 2$ partial slices; unconditional $\sum_{\alpha \in \operatorname{Vert}} |c_\alpha|^2 \le H^d$ for $d \le 2$ (all $m$), $d = 3, m \le 3$, $d = 3$ squarefree (all $m$), and generic prescribed ranks (remaining open regimes: general non-squarefree non-generic $d = 3, m \ge 4$ and all $d \ge 4$); exact $3 \times 3$ obstruction $|c_{111}|^2 = 4 > 2 = q_{111}$ ($H^3 = 8$).
   - Exact balanced families (odd skew cycles, golden-ratio triple, loop-augmented odd skew cycles).

3. **Companion Paper II (Finite-Dimensional Cores Lean-verified; $L(\mathbb{F}_m)$ Proofs Analytical):** [`paper/free-lift-deficits-singular-pencils.pdf`](paper/free-lift-deficits-singular-pencils.pdf) ([LaTeX](paper/free-lift-deficits-singular-pencils.tex))
   - **Free-lift Fuglede–Kadison deficit $\Delta_{\mathrm{free}}(B) = (\operatorname{tr} \otimes \tau)(-\log(T^* T))$ in $L(\mathbb{F}_m)$:** Corank-sensitive universal positive gap $\Delta_{\mathrm{free}}(B) \ge (1 - \log 2)\frac{D r}{D - r}$ for doubly balanced tuples whose commuting specializations all have rank at most $D - r$ ($1 \le r < D$; automatically forcing $2r < D$ and $m \ge \frac{D}{D - 2r}$, specializing at $r = 1$ to $(1 - \log 2)\frac{D}{D - 1}$ for identically singular pencils); sharp bound $\Delta_{\mathrm{free}}(B) \ge 3\log 2$ for all odd-dimensional skew-symmetric tuples (via Bethe-tree regularized stationarity and rank-2 projection majorization) and all $3 \times 3$ balanced full singular tuples (via unitary skew-reduction); exact deficit $\delta_N = \log N - 2(N - 1)\log(1 - 1/N) \ge 3\log 2$ for an odd-dimensional ($D = N + 1$, $N$ even) balanced singular family via Ben Aribi (2023); and the $(N, 1)$ counterexample showing failure of an unconditional free-lift gap on general non-$\mathrm{(F)}$ balanced tuples.

## Lean 4 Repository Layout & Rational Certificate

- `lean/SharpOperatorGap.lean` — Root Lean 4 library importing all 16 modules (`64,653` lines, `589` public theorems/lemmas, Lean 4 v4.36.0 + Mathlib v4.36.0):
  - `lean/SharpOperatorGap/RealInequalities.lean` (246 lines)
  - `lean/SharpOperatorGap/Algebraic.lean` (1,823 lines)
  - `lean/SharpOperatorGap/NonArchMetric.lean` (1,402 lines)
  - `lean/SharpOperatorGap/ArchMetric.lean` (1,993 lines)
  - `lean/SharpOperatorGap/AdelicBundle.lean` (1,799 lines)
  - `lean/SharpOperatorGap/SlopeProof.lean` (1,545 lines)
  - `lean/SharpOperatorGap/MainTheorem.lean` (2,127 lines)
  - `lean/SharpOperatorGap/WitnessesAndBonus.lean` (2,235 lines)
  - `lean/SharpOperatorGap/LocalNormalForm.lean` (4,300 lines)
  - `lean/SharpOperatorGap/ExactFamilies.lean` (7,124 lines)
  - `lean/SharpOperatorGap/TheoremD.lean` (7,052 lines)
  - `lean/SharpOperatorGap/TheoremC.lean` (9,420 lines)
  - `lean/SharpOperatorGap/Dim3AndTwoFiltration.lean` (8,481 lines)
  - `lean/SharpOperatorGap/Dim3ExactMin.lean` (6,437 lines)
  - `lean/SharpOperatorGap/NuclearGaleDuality.lean` (4,777 lines)
  - `lean/SharpOperatorGap/StrictlyFullAsymptotics.lean` (3,892 lines)
- `lean/VerifyAxioms.lean` — `#print axioms` verification harness for all 89 exported flagship theorems across all 16 modules.
- `lean/AuditAllAxioms.lean` — Kernel-exhaustive `Lean.collectAxioms` audit over all 3,719 compiled `thmInfo` declarations in `SharpOperatorGap`.
- `scripts/verify_dim4_bounds.py` — Pure Python stdlib (`fractions.Fraction`) exact rational interval certificate for the small-star $R = D + 2$ bounds ($2 \le L \le 7$) and the four multidimensional scalar inequalities proving $\mu_{\mathrm{sf}}(4) = g(4) = \log(16/5)$ (3,309 2D boxes + 66,473 3D boxes).

## Reproduction Commands

### Lean 4 verification

```bash
cd lean
taskset -c 0-3 lake build SharpOperatorGap
taskset -c 0-3 lake env lean VerifyAxioms.lean
taskset -c 0-3 lake env lean AuditAllAxioms.lean
```

All 589 public `theorem`/`lemma` declarations (and all 3,719 `thmInfo` entries in `SharpOperatorGap` in the compiled environment) compile with zero errors, zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`, depending exclusively on subsets of `[propext, Classical.choice, Quot.sound]`.

### Exact rational interval certificate ($R = D + 2$ small stars & $\mu_{\mathrm{sf}}(4) = g(4)$)

```bash
python3 scripts/verify_dim4_bounds.py
```

### LaTeX compilation

```bash
cd paper
for f in sharp-adelic-operator-capacity-gap strictly-full-minima-and-newton-polytopes free-lift-deficits-singular-pencils; do
  pdflatex -interaction=nonstopmode "${f}.tex"
  pdflatex -interaction=nonstopmode "${f}.tex"
done
```

## Verification Scope Boundary

- **Main Paper (`sharp-adelic-operator-capacity-gap.tex`):** Every numbered theorem, corollary, and proposition (Theorems A, B, C, D, Corollary 1.3, descent of $\mathrm{(F)}$, base-field invariance, bad-prime reduction over $\mathbb{Q}$ for integer input, and sharp witnesses) is kernel-verified in Lean 4; only two minor auxiliary remarks remain paper-only (explicit $D \ge 4$ padded-witness packaging from Lean-verified `skew3_DB_eq` + `DB_directSum_eq`, and the generic matrix-variable counterexample).
- **Companion Paper I (`strictly-full-minima-and-newton-polytopes.tex`):**
  - *Kernel-verified in Lean 4:* exact nuclear minimum $DB_*(M) \ge \log(D+1)$, unified logarithmic growth $\max\{\frac{1}{2}\log(D+1), \frac{1}{2}\log(k+1), \log(D+1) - \frac{D}{2}\log(1 + k/D)\} \le DB_K(M)$ ($\mu_{\mathrm{sf}}(D) = \Theta(\log D)$), uniform-rank lower bound $k\,g(m_{\mathrm{nz}}-1)$, minimal rank sum $R = D + 1$, two-filtration $L_3$, exact $D = 3$ minimum $g(3)$, all-vertices bounds for $\le 2$ partial slices / $d \le 2$ / $d = 3$ squarefree / $d = m = 3$, the $3 \times 3$ obstruction, and exact balanced families.
  - *Paper-proved with exact rational interval certificate (`scripts/verify_dim4_bounds.py`):* mixed-rank $R = D + 2$ bound $DB_K(M) \ge g(D)$ and exact $D = 4$ unconditional minimum $\mu_{\mathrm{sf}}(4) = g(4) = \log(16/5)$.
  - *Paper-proved analytically:* uniform-rank sharp witnesses & odd-$k$ $\mathbb{Q}$-gap, exact rank-$1$ $R = D + 2$ minimum $W_{D-1}$, Zariski-genericity support step for generic prescribed ranks, and symbolic determinant formula for loop cycles.
- **Companion Paper II (`free-lift-deficits-singular-pencils.tex`):** All finite-dimensional algebraic, corank-$r$ moment, corank-obstruction ($2r < D$), tangent-log, real-variable $\delta_N \ge 3\log 2$, even-multiplicity, rank-2 projection majorization entropy, and $3 \times 3$ unitary skew-reduction theorems are kernel-verified in Lean 4, while the infinite-dimensional free-group von Neumann algebra $L(\mathbb{F}_m)$ arguments (reduced-word tracial moments, Bethe-tree regularized stationarity and $t \downarrow 0$ limit, odd skew-cycle signed monomial Jensen integral, Schur-complement evaluation via Ben Aribi 2023, and unit-circle Jensen integral) are proved analytically in the paper.

## Acknowledgments

This project was conducted through a human–AI collaborative research workflow in which the author (**Yifan Cao**) provided high-level research instructions, problem selection, architectural and editorial decisions, critical review steering, and final oversight, while the AI systems **Neon** and **6.3 Astra** carried out the detailed technical execution:

- **Author's role (Yifan Cao):** Formulated the overarching research objectives and high-level instructions; directed parallel proof-discovery, counterexample-search, and adversarial-audit tracks; decided to push beyond preliminary weaker gaps to sharp thresholds and asymptotic growth $\mu_{\mathrm{sf}}(D) = \Theta(\log D)$; structured the work into three focused manuscripts with a single clean proof route per theorem and explicit verification-scope boundaries; incorporated external critical review feedback (including the corank-$r$ free-lift extension and open-regime refinements); and reviewed and approved the final manuscripts and public release.
- **Mathematical research and proof discovery (6.3 Astra & Neon):** Discovered and developed the Harder–Narasimhan adelic slope proofs (Theorems A and B), pairwise and all-vertices Newton-polytope bounds and the $3 \times 3$ obstruction (Theorem D and companion refinements), the Sidon-graded circulation and finite-field Coja-Oghlan pinning permutation-lift proof of the exact singular-pencil minimum $\frac{3}{2}\log 2$ (Theorem C), nuclear Gale duality and the log-Tikhonov regularized entropy bridge ($\mu_{\mathrm{sf}}(D) = \Theta(\log D)$ directly over $K$), uniform-rank and excess-two ($W_{D-1}$ and mixed-rank) minima, the $D = 3$ and $D = 4$ exact minima, and the free-lift corank-$r$ gap, $2r < D$ obstruction, Bethe-tree stationarity, rank-$2$ skew-projection majorization, and unitary skew-reduction arguments.
- **Numerical exploration, adversarial auditing, and rational certification (6.3 Astra & Neon):** Conducted systematic numerical counterexample searches ($23{,}736$ strictly full constructions across $D \in \{4,5,6,8,12\}$), independently audited all proofs (including identifying and repairing an intermediate full-space Bruhat degree-jump flaw in the $D = 4$ proof via quotient/image metrics, and auditing the Bethe-tree and finite-field permutation-lift arguments), and authored the standalone exact rational interval certificate (`scripts/verify_dim4_bounds.py`).
- **Lean 4 formalization and manuscript preparation (Neon, with cross-checks by 6.3 Astra):** Designed, authored, debugged, and kernel-verified the entire 16-module, 64,653-line `SharpOperatorGap` Lean 4.36.0 / Mathlib v4.36.0 library (589 public theorems/lemmas, 89 flagship `#print axioms` checks, 3,719 audited `thmInfo` entries with zero `sorry` and standard axioms only), and drafted and typeset the three LaTeX manuscripts and repository documentation under the author's guidance.

## License

This repository is released under the [Apache License 2.0](LICENSE).
