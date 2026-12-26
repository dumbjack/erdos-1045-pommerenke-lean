# Pommerenke's Upper Bound for Erdős Problem 1045 in Lean 4

Formalized in Lean 4 by **Gemini Neon**.

- **Author / Maintainer**: Hong Haomiao (洪浩淼) ([@dumbjack](https://github.com/dumbjack), `281856524+dumbjack@users.noreply.github.com`)
- **AI Formalization**: Gemini Neon
- **Source Statement**: [`FormalConjectures/ErdosProblems/1045.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1045.lean) from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
- **Original Literature**:
  - Ch. Pommerenke, *On metric properties of complex polynomials*, Michigan Math. J. **8** (1961), 97–115.
  - P. Erdős, F. Herzog, and G. Piranian, *Metric properties of polynomials*, J. Analyse Math. **6** (1958), 125–148.

## Statement

For a finite configuration $z : \operatorname{Fin} n \to \mathbb{C}$, define the ordered pairwise distance product
$$\Delta(z) = \prod_{i \in \operatorname{Fin} n} \prod_{j \neq i} \|z_i - z_j\|$$
and let
$$M(n) = \sup \left\{ \Delta(z) \;\middle|\; z : \operatorname{Fin} n \to \mathbb{C},\; \forall i, j,\; \|z_i - z_j\| \le 2 \right\}.$$

The formalized theorem (`Erdos1045.erdos_1045.variants.pommerenke`) proves Pommerenke's upper bound with explicit constant $C = 4$:
$$\exists C : \mathbb{R},\quad \forall n : \mathbb{N},\; 1 \le n \implies M(n) \le C^n \cdot n^n.$$

## Proof Overview

The proof in `Solution.lean` (588 lines, 0 `sorry`) proceeds in four self-contained steps:

1. **Euler's Log-Cosine Integral & Angular Projection**: Using $\int_0^{2\pi} \log |\cos(\theta - \varphi)|\, d\theta = -2\pi \log 2$, for any nonzero $w \in \mathbb{C}$,
   $$\frac{1}{2\pi} \int_0^{2\pi} \log\bigl|2\,\operatorname{Re}(e^{-i\theta} w)\bigr|\, d\theta = \log \|w\|.$$
   Summing over all ordered pairs $i \neq j$ for a configuration $z_1, \dots, z_n \in \mathbb{C}$ of diameter $\le 2$ expresses $\log \Delta(z)$ as the angular average of $\log \prod_{i \neq j} |2(x_i(\theta) - x_j(\theta))|$, where $x_i(\theta) = \operatorname{Re}(e^{-i\theta} z_i)$ has real diameter $\le 2$.
2. **Hadamard's Determinant Inequality**: For any $n \times n$ real matrix $A$ with $|A_{ij}| \le 1$, applying the eigenvalue decomposition of the positive semidefinite matrix $A^\top A$ and the AM-GM inequality yields $(\det A)^2 \le n^n$.
3. **Chebyshev–Vandermonde Bound on $[-1, 1]$**: Shifting and centering $x_1(\theta), \dots, x_n(\theta)$ into $[-1, 1]$ gives points $t_1, \dots, t_n \in [-1, 1]$ with $|t_i - t_j| = |x_i - x_j|$. Evaluating the Chebyshev polynomials $T_0, \dots, T_{n-1}$ at $t_1, \dots, t_n$ gives a matrix $A = V(t) C$ with $|A_{ik}| \le 1$ and upper-triangular change-of-basis matrix $C$ having $\det C = \prod_{k=0}^{n-1} 2^{\max(k-1, 0)}$, whence
   $$\prod_{i \neq j} |2(t_i - t_j)| = 4^{n-1} (\det A)^2 \le 4^n n^n.$$
4. **Conclusion**: Averaging over $\theta \in [0, 2\pi]$ gives $\Delta(z) \le 4^n n^n$ for every diameter-$\le 2$ configuration $z$, and `csSup_le` yields $M(n) \le 4^n n^n$.

## Verification

- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings in `Solution`, 0 `sorry` (~3.1s)
- **Axioms**: `Erdos1045.erdos_1045.variants.pommerenke` depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Statement Equivalence**: `set_option pp.all true` diff between `Challenge` and `Solution` for `Erdos1045.Δ`, `Erdos1045.M`, and `Erdos1045.erdos_1045.variants.pommerenke` is **0 diff**.

## License

Apache-2.0
