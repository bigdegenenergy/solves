# Proof Summary: Walk Representation of $1/k$-Eulerian Polynomials

[Overview](README.md) · [Lean proof](../../proofs/arxiv-2501.12055.lean) · [Verification](VERIFY.md) · [BibTeX](CITATION.bib)

Formalizes and proves the inductive walk-weight identity for $1/k$-Eulerian polynomials over $\mathbb{Z}[X]$ ([`arXiv:2501.12055`](https://arxiv.org/abs/2501.12055)) against `OMA.S_arxiv_2501_12055.main`.

## Mathematical Statement

Let `advance k order f = (1 + k * order * X) * f + k * X * (1 - X) * derivative f` in $\mathbb{Z}[X]$, and define `eulerian k n` recursively by `eulerian k 0 = 1` and `eulerian k (n + 1) = advance k n (eulerian k n)`. Let `walks k n` generate the combinatorial state walks of length $n$ starting at `(false, 0, 0)` with transitions `extensions k` and vertex polynomial weights `(if v.second then X else 1) * X ^ v.pairs * (1 + X) ^ v.singles`.

Then for all $k > 0$ and $n \in \mathbb{N}$:

1. Every walk in `walks k n` ends at vertex degree `2 * pairs + singles + (if second then 1 else 0) = n`.
2. `eulerian k (n + 1)` equals the sum of `p.endpoint.weight` over all `p ∈ walks k n`.

## Proof Architecture (`proofs/arxiv-2501.12055.lean`)

- `extend_degree`: verifies by case split on `v.second` and the three edge families (`choices`) that each single step increments `Vertex.degree` by `1`.
- `extend_sum`: evaluates the polynomial derivative terms for `advance k (p.endpoint.degree + 1) p.endpoint.weight` and matches them to the weighted sum of `extensions k p`.
- `sum_step` & `OMA.solution`: uses additivity of `advance` (`advance_plus`) and induction on $n$ to establish both invariants simultaneously.
