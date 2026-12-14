# Erdős Problem #1180 / JSP-000985 (Clean-Room Lean 4 Formalization)

- **Repository:** [`bigdegenenergy/jsp-000985-lean`](https://github.com/bigdegenenergy/jsp-000985-lean) (`JSP985.lean`, clean-room Lean 4 + Mathlib `v4.33.1`)
- **Problem posed:** P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory* (1980)
- **Mathematical resolution:** I. E. Shparlinski (*Arch. Math.* **78**, 2002); A. A. Glibichuk (*Mat. Zametki* **79**, 2006); A. A. Glibichuk and S. V. Konyagin (*CRM Proc. Lecture Notes* **43**, 2007, [`arXiv:math/0702729`](https://arxiv.org/abs/math/0702729))
- **Category:** Clean-room formalization & proof (external repository)
- **BibTeX:** [CITATION.bib](CITATION.bib)

## Main Theorem (`JSP985.lean`)

`JSP985.erdos_1180`: for every $\varepsilon > 0$, there exists $C \in \mathbb{N}$ such that for every prime $p$ and every residue $a \in \mathbb{Z}/p\mathbb{Z}$, $a$ is a sum of at most $C$ modular inverses $n^{-1} \bmod p$ with $1 \le n \le p^\varepsilon$ and $\gcd(n, p) = 1$.
