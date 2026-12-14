# Proof Summary: Parity of $\mathrm{AGL}_1(p)$ and $\mathrm{PGL}_2(p)$

[Overview](README.md) · [Lean proof](../../proofs/arxiv-2607.06434.lean) · [Verification](VERIFY.md) · [BibTeX](CITATION.bib)

Formalizes and proves Lemmas 3.4 and 3.5 of Antonio Beltrán and Fernando Viudez ([`arXiv:2607.06434`](https://arxiv.org/abs/2607.06434)) in Lean 4 against `OMA.S_arxiv_2607_06434.main`.

## Mathematical Statement

Let $p$ be an odd prime (`p ≠ 2`).

1. **Affine group parity (Lemma 3.4):** For every unit $a \in \mathbb{F}_p^\times$ and $b \in \mathbb{F}_p$, the affine permutation $x \mapsto ax + b$ of $\mathbb{F}_p$ (`affinePerm a b`) is even — i.e., lies in `alternatingGroup (ZMod p)` — if and only if $a$ is a square in $\mathbb{F}_p^\times$. Consequently, $\mathrm{AGL}_1(p) \cap A_p \cong C_p \rtimes C_{(p-1)/2}$.
2. **Projective general linear group parity (Lemma 3.5):** Under the natural Möbius action of $\mathrm{GL}_2(\mathbb{F}_p)$ on the projective line $\mathbb{P}^1(\mathbb{F}_p) = \mathbb{F}_p \cup \{\infty\}$ (`OnePoint (ZMod p)`), the image of $\mathrm{PGL}_2(p)$ is not contained in `alternatingGroup (OnePoint (ZMod p))`.

## Proof Architecture (`proofs/arxiv-2607.06434.lean`)

1. **Translation factor has sign $+1$:** `affinePerm_decomp` factors $x \mapsto ax + b$ as the translation $x \mapsto x + b$ followed by the scaling $x \mapsto ax$. Since translations have order dividing $p$ (`affinePerm_one_pow`) and $p$ is odd, `sign_affinePerm_one` forces `sign (affinePerm 1 b) = 1`.
2. **Generator is a $(p-1)$-cycle:** Taking a cyclic generator $g$ of $\mathbb{F}_p^\times$ (`IsCyclic.exists_generator`), `generator_ne_one` establishes $g \neq 1$ (since $p \neq 2$ implies $-1 \neq 1$). Thus `affinePerm g 0` acts as a single cycle of even length $p - 1$ on $\mathbb{F}_p^\times$, so its sign is $(-1)^{p-2} = -1$ (`sign_affinePerm_generator`). Writing $a = g^i$ yields even sign iff $i$ is even iff $a$ is a square (`OMA.solution`).
3. **Obstruction for $\mathrm{PGL}_2(p)$:** `diagGLHom` embeds $\mathbb{F}_p^\times$ into $\mathrm{GL}_2(\mathbb{F}_p)$ via $\mathrm{diag}(g, 1)$, fixing $\infty$ and multiplying finite points by $g$. For a generator $g$, this produces a $(p-1)$-cycle in $\mathrm{Sym}(\mathbb{P}^1(\mathbb{F}_p))$ of sign $-1$, so the range of `MulAction.toPermHom` is not contained in `alternatingGroup (OnePoint (ZMod p))` (`not_pgl_le_alternating`).
