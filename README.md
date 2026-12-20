# The Sharp Unconditional Adelic Operator-Capacity Gap

Self-contained mathematical manuscript and Lean 4 formalization establishing the sharp unconditional adelic operator-capacity gap over arbitrary number fields $K$:

$$
DB(M) = 0 \iff M \text{ satisfies } \mathrm{(F)},
\qquad
\neg\mathrm{(F)} \implies DB(M) \ge \frac{\log 2}{2},
$$

together with dimension-dependent and structural refinements:
- **Theorem A (Sharp gap):** $DB(M) = 0 \iff \mathrm{(F)}$ and $\neg\mathrm{(F)} \implies DB(M) \ge \frac{1}{2}\log 2$, attained in every dimension $D \ge 1$ over every number field $K$ by $(I_D, E_{11})$.
- **Theorem B (Strictly-full gap):** Every strictly full tuple of dimension $D \ge 2$ satisfies $DB(M) \ge \frac{D}{2}\log(1 + 1/D) \ge \log(3/2) > \frac{1}{2}\log 2$.
- **Theorem B' (Exact $2 \times 2$ strictly-full minimum):** Every strictly full $2 \times 2$ tuple over any number field $K$ satisfies $DB(M) \ge \log 2$, attained over every $K$ by $(E_{11}, E_{22}, \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr))$.
- **Theorem C (Exact singular-pencil minimum):** Every full tuple with $\det(\sum_i z_i M_i) \equiv 0$ has $D \ge 3$ and $DB(M) \ge \frac{3}{2}\log 2$, attained in every $D \ge 3$ over every $K$ by the $3 \times 3$ skew-symmetric triple padded with coordinate blocks.
- **Theorem D (Pairwise Newton-vertex bounds):** For any complex tuple $B_1, \dots, B_m \in \mathrm{M}_d(\mathbb{C})$ with $P(z) = \det(\sum_i z_i B_i) = \sum_\alpha c_\alpha z^\alpha$ and $H = \frac{1}{d}\sum_i \|B_i\|_F^2$, every pair of distinct Newton vertices $\alpha \ne \beta$ satisfies $|c_\alpha c_\beta| \le 2^{-\|\alpha-\beta\|_1/2} H^d$ and $|c_\alpha|^2 + |c_\beta|^2 \le H^d$.

## Repository Layout

- `paper/sharp-adelic-operator-capacity-gap.tex` — Complete self-contained LaTeX manuscript (`amsart`, 11pt).
- `paper/sharp-adelic-operator-capacity-gap.pdf` — Compiled 36-page PDF.
- `lean/SharpOperatorGap.lean` — Root Lean 4 library importing all 8 modules (`13,138` lines across 8 modules, Lean 4 v4.36.0 + Mathlib v4.36.0):
  - `lean/SharpOperatorGap/RealInequalities.lean` (246 lines)
  - `lean/SharpOperatorGap/Algebraic.lean` (1,823 lines)
  - `lean/SharpOperatorGap/NonArchMetric.lean` (1,402 lines)
  - `lean/SharpOperatorGap/ArchMetric.lean` (1,993 lines)
  - `lean/SharpOperatorGap/AdelicBundle.lean` (1,799 lines)
  - `lean/SharpOperatorGap/SlopeProof.lean` (1,545 lines)
  - `lean/SharpOperatorGap/MainTheorem.lean` (2,095 lines)
  - `lean/SharpOperatorGap/WitnessesAndBonus.lean` (2,235 lines)
- `lean/VerifyAxioms.lean` — `#print axioms` verification harness for all 24 exported flagship theorems.

## Reproduction Commands

### Lean 4 verification

```bash
cd lean
taskset -c 0-3 lake build SharpOperatorGap
taskset -c 0-3 lake env lean VerifyAxioms.lean
```

All 230 public `theorem`/`lemma` declarations in `SharpOperatorGap` compile with zero errors, zero `sorry`, zero custom `axiom`, and zero `native_decide`, depending exclusively on subsets of `[propext, Classical.choice, Quot.sound]`.

### LaTeX compilation

```bash
cd paper
pdflatex -interaction=nonstopmode sharp-adelic-operator-capacity-gap.tex
pdflatex -interaction=nonstopmode sharp-adelic-operator-capacity-gap.tex
```

## Verification Scope Boundary

- **Machine-verified in Lean 4:** Theorems A, B, and B' over arbitrary number fields $K$ and arbitrary finite index sets $\iota$; arbitrary-field descent of $\mathrm{(F)}$; unconditional positivity, absolute summability, nonnegativity, $\mathrm{GL}_D(K) \times \mathrm{GL}_D(K)$-invariance, and block upper-triangular superadditivity; exact sharpness witnesses $DB(I_D, E_{11}) = \frac{1}{2}\log 2$, $DB(E_{11}, E_{22}, \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)) = \log 2$, and $DB(\mathrm{skew3}) = \frac{3}{2}\log 2$ over every $K$; the scalar height formula and inequality of the free-lift counterexample; and the core binary-subset, Sidon, bipartite forest-leaf, and girth-$\ge 6$ circulation lemmas.
- **Proved in the paper (not formalized end-to-end in Lean 4):** Base-field invariance of fullness and $DB$, direct-sum upper bound, the analytic binary-pencil / torus Jensen bridge of Theorem D, the permutation-lift and completion steps of Approach 2, the full end-to-end proof of Theorem C, bad-prime reduction over $\mathbb{Q}$, additional exact families (odd skew cycles and single-monomial pencils), and the free-Haar unitary Fuglede–Kadison determinant evaluation.
