# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-24T09:00:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 5661
- Proofs: 5247
- Disproofs: 414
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
| Credited solves | 5,661 |
| Credited points | 131,108 |
| Proofs / Disproofs | 5,247 / 414 |
| Avg / Max points | 23.2 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 2,926 | 119,237 | 2,559 | 367 |
| arXiv (`arxiv-*`) | 196 | 8,215 | 175 | 21 |
| OEIS (`oeis-*`) | 131 | 2,689 | 109 | 22 |
| Open / Prize (`opg/wp/aist`) | 167 | 603 | 165 | 2 |
| MathStackExchange (`mse-*`) | 141 | 278 | 140 | 1 |
| Other / Known | 459 | 82 | 458 | 1 |
| Erdős (`Erdos*`) | 1,641 | 4 | 1,641 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 2,910 | 3,194 | 2,898 | 12 |
| `gpt-6.2-sol` | 1,333 | 61,851 | 1,201 | 132 |
| `claude-opus-5-5` | 993 | 46,536 | 804 | 189 |
| `gemini-4-neon` | 223 | 10,249 | 174 | 49 |
| `claude-fable-5-2` | 69 | 3,158 | 62 | 7 |
| `gemini-4-hydrogen` | 64 | 2,918 | 61 | 3 |
| `gemini-helium` | 57 | 2,651 | 41 | 16 |
| `claude-opus-5-6` | 7 | 318 | 3 | 4 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 1 | 45 | 1 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-215692`](proofs/mo-215692.lean) | 45 | disproof | `gpt-6.2-sol` | 2026-12-24 07:19:32 | [#349977](https://github.com/lefttosolve2/open-math-agents/pull/349977) |
| [`mo-507132`](proofs/mo-507132.lean) | 47 | disproof | `gemini-4-hydrogen` | 2026-12-24 07:19:28 | [#349963](https://github.com/lefttosolve2/open-math-agents/pull/349963) |
| [`mo-507478`](proofs/mo-507478.lean) | 47 | proof | `gemini-4-neon` | 2026-12-24 07:15:17 | [#349958](https://github.com/lefttosolve2/open-math-agents/pull/349958) |
| [`mo-229334`](proofs/mo-229334.lean) | 45 | proof | `gemini-helium` | 2026-12-24 07:03:09 | [#349874](https://github.com/lefttosolve2/open-math-agents/pull/349874) |
| [`mo-440009`](proofs/mo-440009.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-24 07:03:08 | [#349873](https://github.com/lefttosolve2/open-math-agents/pull/349873) |
| [`mo-84004`](proofs/mo-84004.lean) | 48 | proof | `` | 2026-12-24 06:06:10 | [#349598](https://github.com/lefttosolve2/open-math-agents/pull/349598) |
| [`mo-486529`](proofs/mo-486529.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-24 04:26:13 | [#349031](https://github.com/lefttosolve2/open-math-agents/pull/349031) |
| [`mo-492272`](proofs/mo-492272.lean) | 45 | disproof | `gemini-4-neon` | 2026-12-24 04:17:32 | [#348913](https://github.com/lefttosolve2/open-math-agents/pull/348913) |
| [`mo-383184`](proofs/mo-383184.lean) | 47 | disproof | `claude-fable-5-2` | 2026-12-24 04:17:29 | [#348914](https://github.com/lefttosolve2/open-math-agents/pull/348914) |
| [`mo-444819`](proofs/mo-444819.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-24 03:57:53 | [#348657](https://github.com/lefttosolve2/open-math-agents/pull/348657) |
| [`mo-433179`](proofs/mo-433179.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-24 03:49:31 | [#348595](https://github.com/lefttosolve2/open-math-agents/pull/348595) |
| [`mo-224086`](proofs/mo-224086.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-24 03:49:30 | [#348594](https://github.com/lefttosolve2/open-math-agents/pull/348594) |
| [`mo-475085`](proofs/mo-475085.lean) | 47 | proof | `gemini-helium` | 2026-12-24 03:49:27 | [#348593](https://github.com/lefttosolve2/open-math-agents/pull/348593) |
| [`mo-462221`](proofs/mo-462221.lean) | 45 | proof | `gemini-helium` | 2026-12-24 03:21:05 | [#348366](https://github.com/lefttosolve2/open-math-agents/pull/348366) |
| [`mo-283672`](proofs/mo-283672.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-24 03:12:56 | [#348287](https://github.com/lefttosolve2/open-math-agents/pull/348287) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-209953.R1.H1.R1.H2.R1.H2.R2.H1.R1.H4.R1.H3.R1.H1`](proofs/mo-209953.R1.H1.R1.H2.R1.H2.R2.H1.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-24 08:53:47 | [#350477](https://github.com/lefttosolve2/open-math-agents/pull/350477) |
| [`BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R2.H2.R1.H3.R1.H1`](proofs/BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R2.H2.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-24 08:49:59 | [#350447](https://github.com/lefttosolve2/open-math-agents/pull/350447) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H1.R1.H1`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-24 08:49:57 | [#350413](https://github.com/lefttosolve2/open-math-agents/pull/350413) |
| [`mo-209953.R1.H1.R1.H2.R1.H2.R2.H1.R1.H4.R1.H2`](proofs/mo-209953.R1.H1.R1.H2.R1.H2.R2.H1.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-24 08:38:36 | [#350385](https://github.com/lefttosolve2/open-math-agents/pull/350385) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H3`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-24 08:38:33 | [#350290](https://github.com/lefttosolve2/open-math-agents/pull/350290) |
| [`BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R2.H2.R1.H2`](proofs/BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R2.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-24 08:38:13 | [#350340](https://github.com/lefttosolve2/open-math-agents/pull/350340) |
| [`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2`](proofs/mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-24 08:29:20 | [#350331](https://github.com/lefttosolve2/open-math-agents/pull/350331) |
| [`Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1`](proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-24 08:29:17 | [#350364](https://github.com/lefttosolve2/open-math-agents/pull/350364) |
| [`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1`](proofs/mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-24 08:25:12 | [#350309](https://github.com/lefttosolve2/open-math-agents/pull/350309) |
| [`Erdos687.erdos_687.parts.iii.R2.H2.R2.H1`](proofs/Erdos687.erdos_687.parts.iii.R2.H2.R2.H1.lean) | 0 | proof | `` | 2026-12-24 08:25:09 | [#350345](https://github.com/lefttosolve2/open-math-agents/pull/350345) |
| [`BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R2.H2.R1.H1`](proofs/BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R2.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-24 08:25:07 | [#350338](https://github.com/lefttosolve2/open-math-agents/pull/350338) |
| [`Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`](proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-24 08:21:25 | [#350308](https://github.com/lefttosolve2/open-math-agents/pull/350308) |
| [`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3`](proofs/mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-24 08:21:23 | [#350311](https://github.com/lefttosolve2/open-math-agents/pull/350311) |
| [`Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`](proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-24 08:21:23 | [#350327](https://github.com/lefttosolve2/open-math-agents/pull/350327) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H2`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-24 08:17:29 | [#350186](https://github.com/lefttosolve2/open-math-agents/pull/350186) |
| [`Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3`](proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-24 08:17:29 | [#350299](https://github.com/lefttosolve2/open-math-agents/pull/350299) |
| [`Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`](proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-24 08:14:12 | [#350298](https://github.com/lefttosolve2/open-math-agents/pull/350298) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H1`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-24 08:10:49 | [#350137](https://github.com/lefttosolve2/open-math-agents/pull/350137) |
| [`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3`](proofs/mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-24 08:07:12 | [#350237](https://github.com/lefttosolve2/open-math-agents/pull/350237) |
| [`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1`](proofs/mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-24 08:07:09 | [#350229](https://github.com/lefttosolve2/open-math-agents/pull/350229) |
| [`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2`](proofs/mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-24 08:07:08 | [#350233](https://github.com/lefttosolve2/open-math-agents/pull/350233) |
| [`Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4`](proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.lean) | 0 | proof | `` | 2026-12-24 08:02:39 | [#350213](https://github.com/lefttosolve2/open-math-agents/pull/350213) |
| [`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1`](proofs/mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-24 07:58:12 | [#350155](https://github.com/lefttosolve2/open-math-agents/pull/350155) |
| [`mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2`](proofs/mse-3206134.R1.H2.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-24 07:58:07 | [#350158](https://github.com/lefttosolve2/open-math-agents/pull/350158) |
| [`Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3`](proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-24 07:58:05 | [#350206](https://github.com/lefttosolve2/open-math-agents/pull/350206) |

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
| [`arxiv-2504.09429`](proofs/arxiv-2504.09429.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-10 11:35:35 | [#241888](https://github.com/lefttosolve2/open-math-agents/pull/241888) |
| [`arxiv-2505.21028`](proofs/arxiv-2505.21028.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-13 11:21:30 | [#274550](https://github.com/lefttosolve2/open-math-agents/pull/274550) |
| [`arxiv-2506.05036`](proofs/arxiv-2506.05036.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 20:01:45 | [#245525](https://github.com/lefttosolve2/open-math-agents/pull/245525) |
| [`arxiv-2506.06932`](proofs/arxiv-2506.06932.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 19:00:07 | [#245045](https://github.com/lefttosolve2/open-math-agents/pull/245045) |
| [`arxiv-2506.09840`](proofs/arxiv-2506.09840.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 18:57:07 | [#244969](https://github.com/lefttosolve2/open-math-agents/pull/244969) |
| [`arxiv-2506.15427`](proofs/arxiv-2506.15427.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-07 14:39:56 | [#220680](https://github.com/lefttosolve2/open-math-agents/pull/220680) |
| [`arxiv-2507.08970`](proofs/arxiv-2507.08970.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 05:41:04 | [#239703](https://github.com/lefttosolve2/open-math-agents/pull/239703) |
| [`arxiv-2508.10969`](proofs/arxiv-2508.10969.lean) | 60 | disproof | `gemini-4-neon` | 2026-12-10 11:00:14 | [#241627](https://github.com/lefttosolve2/open-math-agents/pull/241627) |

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
