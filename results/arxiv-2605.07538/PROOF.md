# Proof Summary: Sheared Fourier Symbol Commutator Estimates

[Overview](README.md) · [Lean proof](../../proofs/arxiv-2605.07538.lean) · [Verification](VERIFY.md) · [BibTeX](CITATION.bib)

Formalizes and proves Proposition 3.2 of Rui Li, Fei Wang, Lingda Xu, and Zeren Zhang ([`arXiv:2605.07538`](https://arxiv.org/abs/2605.07538)) against `OMA.S_arxiv_2605_07538.main`.

## Mathematical Statement

Define the sheared 3D Laplacian symbol and its logarithmic time derivative at frequency $(k, \eta, l) \in \mathbb{Z} \times \mathbb{R} \times \mathbb{Z}$ and time $t \in \mathbb{R}$ by

$$S(t, k, \eta, l) = k^2 + (\eta - kt)^2 + l^2, \qquad R(t, k, \eta, l) = \frac{\partial_t S(t, k, \eta, l)}{S(t, k, \eta, l)}.$$

Whenever $S(t, k, \eta, l) > 0$ and $k' \neq 0$, writing $a = \sqrt{S(t, k, \eta, l)}$, $b = \sqrt{S(t, k', \eta', l')}$, and $d = \sqrt{S(t, k - k', \eta - \eta', l - l')}$, the three explicit uniform commutator bounds hold:

1. $\lvert a^{-1} - b^{-1} \rvert \le d \, a^{-1} b^{-1}$,
2. $\lvert a - b \rvert \le d$,
3. $\lvert R(t, k, \eta, l) - R(t, k', \eta', l') \rvert \le 8 \, d \, \lvert k' \rvert^{-1}$.

## Proof Architecture (`proofs/arxiv-2605.07538.lean`)

1. **Symbolic derivative:** Computes `deriv (fun u => symbol u k η l) t = -2 * k * (η - k * t)` explicitly via `HasDerivAt`.
2. **Euclidean vector reduction (`core`):** Reduces to positive real Euclidean norms $a = \|(x, y, z)\|$, $b = \|(x', y', z')\|$, and $d = \|(x - x', y - y', z - z')\|$. Cauchy–Schwarz yields $|a - b| \le d$ and hence $|a^{-1} - b^{-1}| \le d a^{-1} b^{-1}$.
3. **Rate commutator identity:** Expresses $\frac{-2xy}{a^2} - \frac{-2x'y'}{b^2} = \frac{N}{a^2 b^2}$ with $G = ab(d^2 - (a - b)^2)$, bounds $N^2 \le 4 a^2 b^2 G$ via a symmetric quadratic norm identity (`hE`, `hF`, `cs2`), and applies the algebraic lemma `key` ($b(d^2 - (a - b)^2) \le 4ad^2$) together with $|k'| \le b$ to obtain the factor-$8$ bound.
