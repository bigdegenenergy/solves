# Proof Summary: Central Binomial $p$-Lucas Property and Truncation Degree

[Overview](README.md) · [Lean proof](../../proofs/arxiv-2504.09429.lean) · [Verification](VERIFY.md) · [BibTeX](CITATION.bib)

Formalizes and proves the supporting congruence and degree facts in Section 2.1.3 and Corollary 2.1.5 of Caruso, Fürnsinn, and Vargas-Montoya ([`arXiv:2504.09429`](https://arxiv.org/abs/2504.09429)) against `OMA.S_arxiv_2504_09429.main`. (As noted in the upstream statement header, these are the paper's supporting $p$-Lucas facts rather than its open conjectures.)

## Mathematical Statement

For every prime $p$:

1. For $0 \le u < p$ and $v \in \mathbb{N}$, $\binom{2(u+pv)}{u+pv} \equiv \binom{2u}{u}\binom{2v}{v} \pmod p$.
2. Squaring gives the $p$-Lucas congruence for $a_n = \binom{2n}{n}^2$: $a_{u+pv} \equiv a_u a_v \pmod p$.
3. For $p/2 \le n < p$, $p \mid \binom{2n}{n}$.
4. For $p > 2$, the $\mathbb{F}_p[x]$ truncation $A_p(x) = \sum_{n < p} \binom{2n}{n}^2 x^n$ satisfies $\deg A_p = (p - 1)/2$.

## Proof Summary (`proofs/arxiv-2504.09429.lean`)

Uses `hp.dvd_choose` for divisibility in $p/2 \le n < p$, applies Mathlib's Lucas theorem (`Choose.choose_modEq_choose_mod_mul_choose_div_nat`) with a case split on $2u < p$ vs $p \le 2u$ for the central binomial congruence, and proves `natDegree = (p - 1)/2` by showing vanishing for $n > (p - 1)/2$ and non-vanishing at $(p - 1)/2$ via `hp.dvd_factorial`.
