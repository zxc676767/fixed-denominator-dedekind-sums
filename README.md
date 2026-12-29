# Fixed-Denominator Dedekind Sums: Limit Laws, First Moment, and Lean 4 Formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25764505.svg)](https://doi.org/10.5281/zenodo.25764505)
[![License: Apache-2.0](https://img.shields.io/badge/Code%20%26%20Lean-Apache--2.0-blue.svg)](LICENSE)
[![License: CC BY 4.0](https://img.shields.io/badge/Manuscripts-CC%20BY%204.0-lightgrey.svg)](manuscripts/LICENSE)

This repository contains two companion articles on the distribution and moment asymptotics of classical Dedekind sums and continued-fraction partial quotients at a prescribed denominator, together with a complete, axiom-audited Lean 4 formalization of the all-modulus limit laws and their applications, as well as exact finite verification scripts.

## Manuscripts

1. **[A Cauchy law for Dedekind sums at a fixed denominator](manuscripts/fixed-denominator-dedekind-sums.pdf)** ([LaTeX source](manuscripts/fixed-denominator-dedekind-sums.tex))
   - **Theorem 1.1 (Fixed-denominator limit laws):** For an integer denominator $q \ge 2$ and $a$ drawn uniformly from the reduced residues $`\mathcal{U}_q = \{1 \le a \lt q : \gcd(a,q)=1\}`$, along *every* sequence of integers $q \to \infty$:
     - $2\pi s(a,q)/\log q$ converges in distribution to a standard Cauchy variable;
     - large partial quotients $b_j / \log q$ marked by position parity $(-1)^{j-1}$ converge jointly to independent Poisson processes of intensity $\frac{6}{\pi^2} \frac{dy}{y^2}$ per parity;
     - the exceedance count $`C_q(x) = \#\{j : b_j \gt x\log q\}`$ converges in distribution and in all factorial moments to $\mathrm{Pois}(12/(\pi^2 x))$, and the maximal partial quotient $M(a/q) = \max_j b_j$ satisfies $\mathbb{P}_q(M(a/q) \le x\log q) \to e^{-12/(\pi^2 x)}$.
   - **Corollary 1.2 (Universal sublogarithmic partial quotients):** There exists a single threshold sequence $T(q) \to \infty$ with $T(q)/\log q \to 0$ such that $`\#\{a \in \mathcal{U}_q : M(a/q) \le T(q)\} \ge \varphi(q)/(1+\log q)`$ for *every* integer $q \ge 2$ (in particular, at least $q^{1-\varepsilon}$ reduced numerators for all sufficiently large $q$).
   - **Corollary 5.1 (Midpoint lattice quadrature):** Exact finite error identity, Cauchy error limit law, and asymptotic sample median absolute error $m_q \sim \frac{d\log q}{2\pi q}$ for rank-one midpoint lattice rules on a product payoff.
   - **Appendix A:** Self-contained finite-group proof of all-modulus $\ell^2$-flattening and high-dimension spectral contraction for the short-translation walk on $\mathrm{SL}_2(\mathbb{Z}/q\mathbb{Z})$.

2. **[The first absolute moment and large values of Dedekind sums at a fixed denominator](manuscripts/dedekind-first-moment.pdf)** ([LaTeX source](manuscripts/dedekind-first-moment.tex))
   - **Theorem 1.1 (First absolute moment):** Proves the Girstmair–Schoißengeier conjecture $\mathbb{E}_N|12s(a,N)| \sim \frac{6}{\pi^2}\log^2 N$ along every sequence $N \to \infty$, and establishes that the deficit below the leading term has exact order $\Theta(\log N \log\log N)$:

     ```math
     \left(\frac{12}{\pi^2} - o(1)\right)\log N \log\log N \le \frac{6}{\pi^2}\log^2 N - \mathbb{E}_N|12s(a,N)| \le C \log N \log\log N.
     ```

   - **Theorem 5.1 (Power-threshold tail expansion):** Uniform two-term asymptotic expansion with power-saving remainder for $\mathbb{P}_N(Z \ge t)$ across $N^\delta \le t \le N^{1-\delta}$ for $`Z \in \{M, \sum_i b_i, |12s(a,N)|\}`$, implying

     ```math
     \#\{a \in \mathcal{U}_N : |12s(a,N)| \gt N^\alpha\} \sim \frac{12(1-\alpha)}{\pi^2}\,\frac{\varphi(N)\log N}{N^\alpha} \qquad (0 \lt \alpha \lt 1).
     ```

## Repository Structure

| Path | Description |
| :--- | :--- |
| `manuscripts/` | Final LaTeX sources (`.tex`) and compiled PDFs (`.pdf`) for both papers |
| `lean/Dedekind/` | 316 Lean 4 modules formalizing continued fractions, Barkan–Hickerson–Knuth identities, Gauss cylinder mixing, all-modulus $\mathrm{SL}_2(\mathbb{Z}/q\mathbb{Z})$ flattening, limit laws, sublogarithmic thresholds, and quadrature medians |
| `lean/Dedekind.lean` | Root library import |
| `lean/CheckMain.lean` | Type-exact check of the unrestricted headline theorem `Dedekind.AllModulus.fixed_denominator_limit_laws` |
| `lean/CheckPaper.lean` | Verification and kernel axiom check for the ten main paper declarations (Theorem 1.1, Corollary 1.2, Corollary 5.1) |
| `lean/CheckPaperSemantics.lean` | Independent restatement of all paper claims directly from standard `mathlib4` primitives |
| `lean/Audit.lean` | Kernel `#print axioms` audit across 311 named theorems and lemmas |
| `code/verify.py` | Exact rational and integer verification of sawtooth sums, BHK identities, midpoint errors, short-vector collisions ($2 \le N \le 192$), and local Euler factors $H_{p,e}(z)$ |
| `code/typical_scale.py` | Seeded Monte Carlo check for prime-power denominators $q = 7^m$ |

## Building and Verifying the Lean 4 Formalization

The formalization uses **Lean 4.24.0** (`leanprover/lean4:v4.24.0`) with `mathlib4` pinned in `lean/lake-manifest.json`. With [`elan`](https://github.com/leanprover/elan) installed, run:

```sh
cd lean
lake exe cache get
lake build
lake env lean CheckMain.lean
lake env lean CheckPaper.lean
lake env lean CheckPaperSemantics.lean
lake env lean Audit.lean
```

Every verified theorem is free of `sorry` and custom axioms, depending solely on the standard Lean kernel axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Running the Finite Python Checks

Requires Python 3.9+ (standard library only):

```sh
python code/verify.py
python code/typical_scale.py --draws 12000 32 128 512
```

## License

- **Lean 4 formalization and verification code (`lean/`, `code/`):** Licensed under the [Apache License 2.0](LICENSE).
- **Manuscripts (`manuscripts/`):** Licensed under the [Creative Commons Attribution 4.0 International (CC BY 4.0)](manuscripts/LICENSE) license.

## Citation and Archiving

- **Zenodo Archival DOI (all versions):** [10.5281/zenodo.25764505](https://doi.org/10.5281/zenodo.25764505)
- **Zenodo Version `v1.0.1` DOI:** [10.5281/zenodo.25764506](https://doi.org/10.5281/zenodo.25764506) ([record page](https://zenodo.org/records/25764506))
- **Initial public GitHub release:** December 10, 2026 (commit `965e447`).

Citation and Zenodo archiving metadata are provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json). Release archives, compiled PDFs, arXiv source packages, and SHA-256 checksums are attached to the [GitHub Releases](https://github.com/zxc676767/fixed-denominator-dedekind-sums/releases).
