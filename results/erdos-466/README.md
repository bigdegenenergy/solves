# Erdős Problem #466 / JSP-000378 (Clean-Room Lean 4 Formalization)

- **Repository:** [`bigdegenenergy/jsp-000378-lean`](https://github.com/bigdegenenergy/jsp-000378-lean) (`JSP378.lean`, clean-room standalone Lean 4 + Mathlib)
- **Prize submission:** [`TheJustinSunPrize/awards#5724`](https://github.com/TheJustinSunPrize/awards/pull/5724)
- **Problem posed:** P. Erdős and R. L. Graham (*Erdős 1972 / Erdős–Graham 1980*)
- **Mathematical resolution:** R. L. Graham (`N(X, 1/10) > (log X)/10`) and A. Sárközy (*Studia Sci. Math. Hungar.*, 1976)
- **Category:** Clean-room formalization & proof (external repository)
- **BibTeX:** [CITATION.bib](CITATION.bib)

## Main Theorems (`JSP378.lean`)

- `JSP378.erdos_466`: `∃ δ : ℝ, 0 < δ ∧ Filter.Tendsto (fun X ↦ N X δ) Filter.atTop Filter.atTop`
- `JSP378.erdos_466_graham`: quantitative Graham lower bound for `1 ≤ X`
