# The Sharp Unconditional Adelic Operator-Capacity Gap

Self-contained mathematical manuscript and Lean 4 formalization establishing the sharp unconditional adelic operator-capacity gap for full tuples $M \in \mathrm{M}_D(K)^m$ over arbitrary number fields $K$:

$$
DB(M) = 0 \iff M \text{ satisfies } \mathrm{(F)},
\qquad
\neg\mathrm{(F)} \implies DB(M) \ge \frac{\log 2}{2},
$$

together with sharp arithmetic, geometric, determinantal, and free-probability refinements:
- **Theorem A (Sharp gap):** For every full tuple $M \in \mathrm{M}_D(K)^m$ ($D \ge 1$), $DB(M) = 0 \iff \mathrm{(F)}$ and $\neg\mathrm{(F)} \implies DB(M) \ge \frac{1}{2}\log 2$, attained in every dimension $D \ge 1$ over every number field $K$ by $(I_D, E_{11})$.
- **Corollary (Sharp integer operator-capacity dichotomy):** Strengthening the dimension-independent lower bound $\operatorname{cap}(\eta_M) \ge 1$ of Mai and Speicher (2024, `arXiv:2406.15922`), every full integer tuple $M \in \mathrm{M}_D(\mathbb{Z})^m$ satisfies $\operatorname{cap}(\eta_M) \ge e^{2DB(M_\mathbb{Q})} \ge 1$, with $\operatorname{cap}(\eta_M) \ge 2$ when $M_\mathbb{Q}$ fails $\mathrm{(F)}$ (sharp at $(I_D, E_{11})$) and $\operatorname{cap}(\eta_M) = n^2$ ($n \in \mathbb{Z}_{\ge 1}$) under $\mathrm{(F)}$; hence $\operatorname{cap}(\eta_M) \in \{1\} \cup [2, \infty)$ unconditionally.
- **Theorem B (Strictly-full gap):** Every strictly full tuple of dimension $D \ge 2$ satisfies $DB(M) \ge \frac{D}{2}\log(1 + 1/D) \ge \log(3/2) > \frac{1}{2}\log 2$.
- **Theorem B' (Minimal rank sum $R = D + 1$ and exact strictly-full minima in $D = 2, 3$):** For minimal rank sum $\sum_i \operatorname{rk}(M_i) = D + 1$ ($D \ge 2$), the exact strictly-full minimum is $g(D) := \log(D+1) - \frac{D}{2}\log(1 + 1/D)$, attained over every $K$ by the simplex witness $(E_{11}, \dots, E_{DD}, J_D)$. In dimensions $D = 2$ and $D = 3$, $g(2) = \log 2$ and $g(3) = \frac{1}{2}\log(27/4)$ are the exact unconditional minima over *all* strictly full tuples over every number field $K$.
- **Theorem B'' (Uniform two-filtration bound for $D \ge 3$):** Every strictly full tuple of dimension $D \ge 3$ over any number field $K$ satisfies $DB(M) \ge L_3 := \frac{1}{2}\log\frac{71 + 17\sqrt{17}}{32} \approx 0.741841 > \log 2$.
- **Theorem C (Exact singular-pencil minimum):** Every full tuple with $\det(\sum_i z_i M_i) \equiv 0$ has $D \ge 3$ and $DB(M) \ge \frac{3}{2}\log 2$, attained in every $D \ge 3$ over every $K$ by the $3 \times 3$ skew-symmetric triple padded with coordinate blocks.
- **Theorems D and D' (Pairwise and all-vertices Newton-polytope bounds):** For any complex tuple $B_1, \dots, B_m \in \mathrm{M}_d(\mathbb{C})$ with $P(z) = \det(\sum_i z_i B_i) = \sum_\alpha c_\alpha z^\alpha$, $Q_B(z) = \det(\sum_i z_i B_i^* B_i) = \sum_\alpha q_\alpha z^\alpha$, and $H = \frac{1}{d}\sum_i \|B_i\|_F^2$, every pair of distinct Newton vertices $\alpha \ne \beta$ satisfies $|c_\alpha c_\beta| \le 2^{-\|\alpha-\beta\|_1/2} H^d$ and $|c_\alpha|^2 + |c_\beta|^2 \le H^d$. Moreover, $|c_\alpha|^2 \le q_\alpha$ holds for every vertex $\alpha$ with at most two partial slices ($0 < \alpha_i < \operatorname{rk} B_i$), $\sum_{\alpha \in \operatorname{Vert}(\operatorname{Newt}(P))} |c_\alpha|^2 \le H^d$ holds unconditionally for $d \le 2$ (all $m$), $d = 3$ with $m \le 3$, and $d = 3$ squarefree pencils (all $m$), while an explicit $3 \times 3$ obstruction gives $|c_{111}|^2 = 4 > 2 = q_{111}$ ($H^3 = 8$).
- **Theorem E (Free-lift deficit for balanced identically singular pencils):** For any doubly balanced complex tuple $B \in \mathrm{M}_D(\mathbb{C})^m$ ($D \ge 2$) with $\det(\sum_i z_i B_i) \equiv 0$, the dimension-scaled free-lift deficit $\Delta_{\mathrm{free}}(B) = (\operatorname{tr} \otimes \tau)(-\log(T^* T))$ satisfies $\Delta_{\mathrm{free}}(B) \ge (1 - \log 2)\frac{D}{D - 1} > 1 - \log 2$. Via Bethe-tree regularized stationarity and rank-2 projection majorization, every odd-dimensional skew-symmetric tuple with $\sum_i \|B_i\|_F^2 = D$ and every $3 \times 3$ balanced full singular tuple satisfies the sharp lower bound $\Delta_{\mathrm{free}}(B) \ge 3\log 2$.

## Repository Layout

- `paper/sharp-adelic-operator-capacity-gap.tex` — Complete self-contained LaTeX manuscript (`amsart`, 11pt).
- `paper/sharp-adelic-operator-capacity-gap.pdf` — Compiled PDF.
- `lean/SharpOperatorGap.lean` — Root Lean 4 library importing all 14 modules (`54,486` lines across 14 modules, `482` public theorems/lemmas, Lean 4 v4.36.0 + Mathlib v4.36.0):
  - `lean/SharpOperatorGap/RealInequalities.lean` (246 lines)
  - `lean/SharpOperatorGap/Algebraic.lean` (1,823 lines)
  - `lean/SharpOperatorGap/NonArchMetric.lean` (1,402 lines)
  - `lean/SharpOperatorGap/ArchMetric.lean` (1,993 lines)
  - `lean/SharpOperatorGap/AdelicBundle.lean` (1,799 lines)
  - `lean/SharpOperatorGap/SlopeProof.lean` (1,545 lines)
  - `lean/SharpOperatorGap/MainTheorem.lean` (2,127 lines)
  - `lean/SharpOperatorGap/WitnessesAndBonus.lean` (2,235 lines)
  - `lean/SharpOperatorGap/LocalNormalForm.lean` (4,300 lines)
  - `lean/SharpOperatorGap/ExactFamilies.lean` (7,002 lines)
  - `lean/SharpOperatorGap/TheoremD.lean` (7,052 lines)
  - `lean/SharpOperatorGap/TheoremC.lean` (9,420 lines)
  - `lean/SharpOperatorGap/Dim3AndTwoFiltration.lean` (7,105 lines)
  - `lean/SharpOperatorGap/Dim3ExactMin.lean` (6,437 lines)
- `lean/VerifyAxioms.lean` — `#print axioms` verification harness for all 76 exported flagship theorems across all 14 modules.

## Reproduction Commands

### Lean 4 verification

```bash
cd lean
taskset -c 0-3 lake build SharpOperatorGap
taskset -c 0-3 lake env lean VerifyAxioms.lean
```

All 482 public `theorem`/`lemma` declarations across all 14 modules in `SharpOperatorGap` compile with zero errors, zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`, depending exclusively on subsets of `[propext, Classical.choice, Quot.sound]`.

### LaTeX compilation

```bash
cd paper
pdflatex -interaction=nonstopmode sharp-adelic-operator-capacity-gap.tex
pdflatex -interaction=nonstopmode sharp-adelic-operator-capacity-gap.tex
```

## Verification Scope Boundary

- **Machine-verified in Lean 4:** Theorems A, B, B', B'', C (general lower bound, exact $3 \times 3$ skew witness, and direct-sum additivity), D, and D'(1)–(2)(a)–(c),(3); the sharp integer operator-capacity dichotomy (strengthening Mai–Speicher 2024); arbitrary-field descent of $\mathrm{(F)}$, base-field invariance of fullness and $DB$, direct-sum additivity, and bad-prime reduction over $\mathbb{Q}$ (for integer input via `bad_prime_reduction_rat`); exact witnesses and families ($(I_D, E_{11})$, simplex witnesses $M_{\mathrm{simp}}^{(D)}$, $3 \times 3$ skew triple, odd skew cycles, golden triple, loop-cycle strict fullness / $q_w=1$ / exact height, and the $3 \times 3$ Gram obstruction); the scalar height formula and inequality of the free-lift counterexample; and all finite-dimensional moment, tangent-log, real-variable $\delta_N \ge 3\log 2$, even-multiplicity, rank-2 projection majorization entropy, and $3 \times 3$ unitary skew-reduction theorems underlying Theorem E.
- **Proved in the paper (not formalized in Lean 4):** The infinite-dimensional free-group von Neumann algebra $L(\mathbb{F}_m)$ arguments in Theorem E and the free-lift counterexample (reduced-word moment evaluations, Bethe-tree cavity/regularized-stationarity identity and $t \downarrow 0$ limit, signed monomial unitary Jensen evaluation for odd skew cycles, Schur-complement evaluation of the large skew-block family via Ben Aribi 2023, and the unit-circle Jensen integral), together with four minor paper-only items (the Zariski-genericity capped-simplex support step of Theorem D'(2)(d), the explicit all-dimensional padded-witness packaging of Theorem C, the symbolic determinant polynomial formula for loop cycles, and the generic matrix-variable counterexample).
