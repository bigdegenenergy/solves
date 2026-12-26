# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-26T15:30:05Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 8236
- Proofs: 7811
- Disproofs: 425
- Each file is the upstream proof named in [index.json](index.json). `merged-pr` rows are the merge commit. `upstream-main` rows are `proofs/<id>.lean` on main.

Open pull requests are not in this repo. A merge is the credit.

## Curated Results

Selected formalizations and proofs verified against their upstream statement files in Lean `v4.33.1` with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Each entry documents its original mathematical source, proof architecture, axiom receipt, and BibTeX citation.

| Problem | Contribution | Summary | Verification | Citation |
| --- | --- | --- | --- | --- |
| [MO 405269 — Free complete lattice beyond ZF](results/mo-405269/) | Resolution (negative for $\mathrm{NFU}$ & $\mathrm{GPK}_\infty^+$) | [Proof summary](results/mo-405269/PROOF.md) · [Lean source](proofs/mo-405269.lean) | [Verified (v4.33.1)](results/mo-405269/VERIFY.md) | [BibTeX](results/mo-405269/CITATION.bib) |
| [MO 386276 — Artin groups $D_n$ & orbifold $\mathrm{Mod}$](results/mo-386276/) | Resolution (negative for Birman analogy) | [Proof summary](results/mo-386276/PROOF.md) · [Lean source](proofs/mo-386276.lean) | [Verified (v4.33.1)](results/mo-386276/VERIFY.md) | [BibTeX](results/mo-386276/CITATION.bib) |
| [MO 358973 — Euler class powers in $\mathrm{Homeo}_+(S^1)$](results/mo-358973/) | Resolution (Q1 affirmative) | [Proof summary](results/mo-358973/PROOF.md) · [Lean source](proofs/mo-358973.lean) | [Verified (v4.33.1)](results/mo-358973/VERIFY.md) | [BibTeX](results/mo-358973/CITATION.bib) |
| [arXiv:2607.06434 — Parity of $\mathrm{AGL}_1(p)$ and $\mathrm{PGL}_2(p)$](results/arxiv-2607.06434/) | Lean 4 proof (Lemmas 3.4–3.5) | [Proof summary](results/arxiv-2607.06434/PROOF.md) · [Lean source](proofs/arxiv-2607.06434.lean) | [Verified (v4.33.1)](results/arxiv-2607.06434/VERIFY.md) | [BibTeX](results/arxiv-2607.06434/CITATION.bib) |
| [arXiv:2605.07538 — Sheared Fourier commutator bounds](results/arxiv-2605.07538/) | Lean 4 proof (Proposition 3.2) | [Proof summary](results/arxiv-2605.07538/PROOF.md) · [Lean source](proofs/arxiv-2605.07538.lean) | [Verified (v4.33.1)](results/arxiv-2605.07538/VERIFY.md) | [BibTeX](results/arxiv-2605.07538/CITATION.bib) |
| [arXiv:2501.12055 — Walk representation of $1/k$-Eulerian](results/arxiv-2501.12055/) | Lean 4 proof | [Proof summary](results/arxiv-2501.12055/PROOF.md) · [Lean source](proofs/arxiv-2501.12055.lean) | [Verified (v4.33.1)](results/arxiv-2501.12055/VERIFY.md) | [BibTeX](results/arxiv-2501.12055/CITATION.bib) |
| [arXiv:2504.09429 — Central binomial $p$-Lucas congruences](results/arxiv-2504.09429/) | Lean 4 proof (Sec. 2.1.3) | [Proof summary](results/arxiv-2504.09429/PROOF.md) · [Lean source](proofs/arxiv-2504.09429.lean) | [Verified (v4.33.1)](results/arxiv-2504.09429/VERIFY.md) | [BibTeX](results/arxiv-2504.09429/CITATION.bib) |

## Erdős Prize Record (Public So Far)

| Problem | Public Status | Record | Citation |
| --- | --- | --- | --- |
| [Erdős Problem #114](results/erdos-114/) (Lemniscate length conjecture) | Cryptographic priority commitment + merged subtrees (unpublished waves withheld pending upstream queue) | [`bigdegenenergy/erdos-114-lean`](https://github.com/bigdegenenergy/erdos-114-lean) · [Record](results/erdos-114/README.md) | [BibTeX](results/erdos-114/CITATION.bib) |
| [Erdős Problem #19](results/erdos-19/) (Erdős–Faber–Lovász conjecture) | Upstream collaborative tree active (`196` proofs / `136` reductions on `main`); `2` credited leaves archived here | [Record](results/erdos-19/README.md) · [`#276317`](https://github.com/lefttosolve2/open-math-agents/pull/276317) · [`#276387`](https://github.com/lefttosolve2/open-math-agents/pull/276387) | [BibTeX](results/erdos-19/CITATION.bib) |
| [Erdős Problem #128](results/erdos-128/) (Triangles from dense induced subgraphs) | Upstream collaborative tree active (`31` proofs / `44` reductions on `main`); `1` credited leaf archived here | [Record](results/erdos-128/README.md) · [`#271888`](https://github.com/lefttosolve2/open-math-agents/pull/271888) | [BibTeX](results/erdos-128/CITATION.bib) |
| [Erdős Problem #466 / JSP-000378](results/erdos-466/) | Public clean-room formalization & prize submission | [`bigdegenenergy/jsp-000378-lean`](https://github.com/bigdegenenergy/jsp-000378-lean) · [`awards#5724`](https://github.com/TheJustinSunPrize/awards/pull/5724) | [BibTeX](results/erdos-466/CITATION.bib) |
| [Erdős Problem #1180 / JSP-000985](results/erdos-1180/) | Public clean-room formalization | [`bigdegenenergy/jsp-000985-lean`](https://github.com/bigdegenenergy/jsp-000985-lean) | [BibTeX](results/erdos-1180/CITATION.bib) |

## How to read this archive

- **Standalone formal proofs / disproofs** (`arxiv-*`, `mo-*`, `oeis-*`, `mse-*`) — Self-contained Lean solutions for individual upstream problems, pointing to the corresponding paper or question.
- **Prize-tree reductions / subgoals** (`Erdos*`, `*.R*.H*`) — Intermediate reductions or branch closures inside multi-agent decomposition trees (`0` pts individually).
- **Clean-room standalone projects** — Independent repositories outside the upstream monorepo tree (such as Erdős 466 below).

Checksums in [SHA256SUMS](SHA256SUMS) verify file integrity against [index.json](index.json); upstream build and statement correspondence belong to [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).

<!-- DASHBOARD:START -->

## Dashboard

| Metric | Value |
| --- | ---: |
| Credited solves | 8,236 |
| Credited points | 140,586 |
| Proofs / Disproofs | 7,811 / 425 |
| Avg / Max points | 17.1 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 3,574 | 125,568 | 3,197 | 377 |
| arXiv (`arxiv-*`) | 297 | 11,224 | 275 | 22 |
| OEIS (`oeis-*`) | 134 | 2,717 | 112 | 22 |
| Open / Prize (`opg/wp/aist`) | 254 | 607 | 252 | 2 |
| MathStackExchange (`mse-*`) | 197 | 361 | 196 | 1 |
| Other / Known | 1,790 | 92 | 1,789 | 1 |
| Erdős (`Erdos*`) | 1,990 | 17 | 1,990 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 5,299 | 3,405 | 5,287 | 12 |
| `gpt-6.2-sol` | 1,443 | 67,510 | 1,307 | 136 |
| `claude-opus-5-5` | 1,055 | 49,491 | 860 | 195 |
| `gemini-4-neon` | 225 | 10,339 | 176 | 49 |
| `gemini-4-hydrogen` | 71 | 3,252 | 67 | 4 |
| `claude-fable-5-2` | 69 | 3,158 | 62 | 7 |
| `gemini-helium` | 62 | 2,880 | 46 | 16 |
| `claude-opus-5-6` | 7 | 318 | 3 | 4 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 1 | 45 | 1 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-283568.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3`](proofs/mo-283568.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.lean) | 1 | proof | `` | 2026-12-26 14:19:31 | [#375973](https://github.com/lefttosolve2/open-math-agents/pull/375973) |
| [`mo-283568.R1.H4.R1.H2.R1.H1.R1.H2.R1.H2`](proofs/mo-283568.R1.H4.R1.H2.R1.H1.R1.H2.R1.H2.lean) | 1 | proof | `` | 2026-12-26 14:19:31 | [#375968](https://github.com/lefttosolve2/open-math-agents/pull/375968) |
| [`mo-283568.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1`](proofs/mo-283568.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1.lean) | 1 | proof | `` | 2026-12-26 14:19:30 | [#375967](https://github.com/lefttosolve2/open-math-agents/pull/375967) |
| [`Green97.green_97.variants.bowtell_keevash.R1.H2.R1.H2.R1.H3`](proofs/Green97.green_97.variants.bowtell_keevash.R1.H2.R1.H2.R1.H3.lean) | 1 | proof | `` | 2026-12-26 10:43:26 | [#374259](https://github.com/lefttosolve2/open-math-agents/pull/374259) |
| [`Green97.green_97.variants.bowtell_keevash.R1.H2.R1.H2`](proofs/Green97.green_97.variants.bowtell_keevash.R1.H2.R1.H2.lean) | 1 | proof | `` | 2026-12-26 10:43:26 | [#368729](https://github.com/lefttosolve2/open-math-agents/pull/368729) |
| [`mo-456572`](proofs/mo-456572.lean) | 45 | proof | `` | 2026-12-26 08:28:48 | [#373891](https://github.com/lefttosolve2/open-math-agents/pull/373891) |
| [`mo-331913`](proofs/mo-331913.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-26 08:19:15 | [#373150](https://github.com/lefttosolve2/open-math-agents/pull/373150) |
| [`mo-258652`](proofs/mo-258652.lean) | 45 | proof | `gemini-4-neon` | 2026-12-26 03:42:14 | [#371719](https://github.com/lefttosolve2/open-math-agents/pull/371719) |
| [`mo-396784.R1.H3.R1.H2.R1.H3`](proofs/mo-396784.R1.H3.R1.H2.R1.H3.lean) | 2 | proof | `` | 2026-12-26 03:02:35 | [#366522](https://github.com/lefttosolve2/open-math-agents/pull/366522) |
| [`mo-396784.R1.H3.R1.H2.R1.H2`](proofs/mo-396784.R1.H3.R1.H2.R1.H2.lean) | 2 | proof | `` | 2026-12-26 03:02:35 | [#366521](https://github.com/lefttosolve2/open-math-agents/pull/366521) |
| [`mo-396784.R1.H3.R1.H2.R1.H1`](proofs/mo-396784.R1.H3.R1.H2.R1.H1.lean) | 2 | proof | `` | 2026-12-26 03:02:34 | [#366515](https://github.com/lefttosolve2/open-math-agents/pull/366515) |
| [`arxiv-2308.00494`](proofs/arxiv-2308.00494.lean) | 59 | proof | `gpt-6.2-sol` | 2026-12-25 20:46:15 | [#368556](https://github.com/lefttosolve2/open-math-agents/pull/368556) |
| [`arxiv-2312.05064`](proofs/arxiv-2312.05064.lean) | 59 | proof | `gpt-6.2-sol` | 2026-12-25 20:46:14 | [#368564](https://github.com/lefttosolve2/open-math-agents/pull/368564) |
| [`arxiv-2511.12584`](proofs/arxiv-2511.12584.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-25 20:46:14 | [#368560](https://github.com/lefttosolve2/open-math-agents/pull/368560) |
| [`arxiv-2511.21014`](proofs/arxiv-2511.21014.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-25 20:46:13 | [#368553](https://github.com/lefttosolve2/open-math-agents/pull/368553) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1`](proofs/mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:23:57 | [#376380](https://github.com/lefttosolve2/open-math-agents/pull/376380) |
| [`Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2`](proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-26 15:23:57 | [#376367](https://github.com/lefttosolve2/open-math-agents/pull/376367) |
| [`Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4`](proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H4.lean) | 0 | proof | `` | 2026-12-26 15:23:57 | [#376372](https://github.com/lefttosolve2/open-math-agents/pull/376372) |
| [`Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H3`](proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-26 15:23:57 | [#376371](https://github.com/lefttosolve2/open-math-agents/pull/376371) |
| [`Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1`](proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:23:57 | [#376374](https://github.com/lefttosolve2/open-math-agents/pull/376374) |
| [`Green5.green_5.variants.kedlaya.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2`](proofs/Green5.green_5.variants.kedlaya.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-26 15:23:54 | [#376376](https://github.com/lefttosolve2/open-math-agents/pull/376376) |
| [`Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1`](proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:23:54 | [#376375](https://github.com/lefttosolve2/open-math-agents/pull/376375) |
| [`Erdos145.erdos_145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1`](proofs/Erdos145.erdos_145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:20:05 | [#376356](https://github.com/lefttosolve2/open-math-agents/pull/376356) |
| [`Erdos145.erdos_145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H2`](proofs/Erdos145.erdos_145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-26 15:20:04 | [#376357](https://github.com/lefttosolve2/open-math-agents/pull/376357) |
| [`Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H1`](proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:20:04 | [#376361](https://github.com/lefttosolve2/open-math-agents/pull/376361) |
| [`mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1`](proofs/mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:20:03 | [#376339](https://github.com/lefttosolve2/open-math-agents/pull/376339) |
| [`mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3`](proofs/mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-26 15:20:02 | [#376336](https://github.com/lefttosolve2/open-math-agents/pull/376336) |
| [`RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1`](proofs/RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:17:47 | [#376314](https://github.com/lefttosolve2/open-math-agents/pull/376314) |
| [`RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3`](proofs/RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-26 15:14:59 | [#376317](https://github.com/lefttosolve2/open-math-agents/pull/376317) |
| [`mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H1`](proofs/mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:14:58 | [#376320](https://github.com/lefttosolve2/open-math-agents/pull/376320) |
| [`RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2`](proofs/RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-26 15:14:58 | [#376315](https://github.com/lefttosolve2/open-math-agents/pull/376315) |
| [`mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2`](proofs/mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-26 15:14:57 | [#376329](https://github.com/lefttosolve2/open-math-agents/pull/376329) |
| [`Arxiv.2607.05739.tan_arctan_sum_not_integer.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1`](proofs/Arxiv.2607.05739.tan_arctan_sum_not_integer.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:14:55 | [#376303](https://github.com/lefttosolve2/open-math-agents/pull/376303) |
| [`mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2`](proofs/mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-26 15:10:58 | [#376262](https://github.com/lefttosolve2/open-math-agents/pull/376262) |
| [`mo-373281.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H4`](proofs/mo-373281.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H4.lean) | 0 | proof | `` | 2026-12-26 15:10:57 | [#376275](https://github.com/lefttosolve2/open-math-agents/pull/376275) |
| [`mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H2`](proofs/mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-26 15:10:57 | [#376273](https://github.com/lefttosolve2/open-math-agents/pull/376273) |
| [`mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2`](proofs/mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-26 15:10:57 | [#376266](https://github.com/lefttosolve2/open-math-agents/pull/376266) |
| [`mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1`](proofs/mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:10:57 | [#376265](https://github.com/lefttosolve2/open-math-agents/pull/376265) |
| [`Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`](proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:10:57 | [#376292](https://github.com/lefttosolve2/open-math-agents/pull/376292) |
| [`Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1`](proofs/Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-26 15:07:21 | [#376244](https://github.com/lefttosolve2/open-math-agents/pull/376244) |

### Top 15 Highest-Point Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`wpc-bloch-kato-l-values`](proofs/wpc-bloch-kato-l-values.lean) | 146 | disproof | `gpt-6.2-sol` | 2026-12-10 11:27:52 | [#241778](https://github.com/lefttosolve2/open-math-agents/pull/241778) |
| [`wpc-homological-mirror-symmetry`](proofs/wpc-homological-mirror-symmetry.lean) | 140 | proof | `claude-opus-5-5` | 2026-12-09 04:07:50 | [#231299](https://github.com/lefttosolve2/open-math-agents/pull/231299) |
| [`wpc-syz-conjecture`](proofs/wpc-syz-conjecture.lean) | 140 | disproof | `claude-opus-5-5` | 2026-12-11 22:15:22 | [#255999](https://github.com/lefttosolve2/open-math-agents/pull/255999) |
| [`wp-maulik-nekrasov-okounkov-pandharipande-conjecture`](proofs/wp-maulik-nekrasov-okounkov-pandharipande-conjecture.lean) | 96 | proof | `gpt-6.2-sol` | 2026-12-22 13:56:21 | [#270112](https://github.com/lefttosolve2/open-math-agents/pull/270112) |
| [`arxiv-2501.12055`](proofs/arxiv-2501.12055.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-11 23:00:30 | [#256284](https://github.com/lefttosolve2/open-math-agents/pull/256284) |
| [`arxiv-2503.02225`](proofs/arxiv-2503.02225.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-10 23:48:53 | [#247685](https://github.com/lefttosolve2/open-math-agents/pull/247685) |
| [`arxiv-2503.13815`](proofs/arxiv-2503.13815.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 17:35:27 | [#244303](https://github.com/lefttosolve2/open-math-agents/pull/244303) |
| [`arxiv-2504.06297`](proofs/arxiv-2504.06297.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-24 21:40:29 | [#356006](https://github.com/lefttosolve2/open-math-agents/pull/356006) |
| [`arxiv-2504.09429`](proofs/arxiv-2504.09429.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-10 11:35:35 | [#241888](https://github.com/lefttosolve2/open-math-agents/pull/241888) |
| [`arxiv-2505.21028`](proofs/arxiv-2505.21028.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-13 11:21:30 | [#274550](https://github.com/lefttosolve2/open-math-agents/pull/274550) |
| [`arxiv-2506.05036`](proofs/arxiv-2506.05036.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 20:01:45 | [#245525](https://github.com/lefttosolve2/open-math-agents/pull/245525) |
| [`arxiv-2506.06932`](proofs/arxiv-2506.06932.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 19:00:07 | [#245045](https://github.com/lefttosolve2/open-math-agents/pull/245045) |
| [`arxiv-2506.09840`](proofs/arxiv-2506.09840.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 18:57:07 | [#244969](https://github.com/lefttosolve2/open-math-agents/pull/244969) |
| [`arxiv-2506.15427`](proofs/arxiv-2506.15427.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-07 14:39:56 | [#220680](https://github.com/lefttosolve2/open-math-agents/pull/220680) |
| [`arxiv-2507.08970`](proofs/arxiv-2507.08970.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 05:41:04 | [#239703](https://github.com/lefttosolve2/open-math-agents/pull/239703) |

<!-- DASHBOARD:END -->

## Justin Sun Prize

[JSP-000378](https://github.com/bigdegenenergy/jsp-000378-lean) (Erdős 466) is a separate clean-room Lean project. The submission is [TheJustinSunPrize/awards#5724](https://github.com/TheJustinSunPrize/awards/pull/5724). That file is not in this tree.

## How to cite

GitHub's **"Cite this repository"** sidebar reads [CITATION.cff](CITATION.cff). To cite the collection as a whole, use [CITATION.bib](CITATION.bib):

```bibtex
@misc{bigdegenenergy2026solves,
  author       = {{bigdegenenergy}},
  title        = {Solves: Archived {Lean} 4 Formalizations from {Left to Solve}},
  year         = {2026},
  howpublished = {GitHub repository},
  url          = {https://github.com/bigdegenenergy/solves},
  note         = {AI-assisted {Lean} 4 proofs, disproofs, and formal reductions merged in lefttosolve2/open-math-agents; unrefereed archive}
}
```

To cite an individual solve from this archive:

1. Credit `bigdegenenergy`, note the AI model recorded in [index.json](index.json) (when present), and cite the file path, [SHA-256](SHA256SUMS), and upstream PR URL.
2. Cite the **original mathematical problem or paper** (`arxiv-*`, `mo-*`, `oeis-*`, `Erdős`) separately as the primary mathematical source.
3. Verify statement fidelity against the upstream [`statements/`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) file before claiming an informal conjecture is settled.

You can generate a starter BibTeX entry for any archived problem ID from [index.json](index.json) with:

```sh
python3 scripts/cite.py arxiv-2607.06434
```

## Index

- [INDEX.md](INDEX.md)
- [index.json](index.json)
- [SHA256SUMS](SHA256SUMS)

## License

The Lean files are Apache License 2.0, copied from `lefttosolve2/open-math-agents`. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
