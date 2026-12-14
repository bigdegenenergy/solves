# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-14T19:15:03Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 2528
- Proofs: 2277
- Disproofs: 251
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
| Credited solves | 2,528 |
| Credited points | 95,617 |
| Proofs / Disproofs | 2,277 / 251 |
| Avg / Max points | 37.8 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 1,902 | 84,683 | 1,694 | 208 |
| arXiv (`arxiv-*`) | 169 | 7,858 | 150 | 19 |
| OEIS (`oeis-*`) | 89 | 2,520 | 68 | 21 |
| Open / Prize (`opg/wp/aist`) | 42 | 426 | 40 | 2 |
| MathStackExchange (`mse-*`) | 2 | 71 | 2 | 0 |
| Other / Known | 9 | 59 | 8 | 1 |
| Erdős (`Erdos*`) | 315 | 0 | 315 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `gpt-6.2-sol` | 1,085 | 50,307 | 968 | 117 |
| `claude-opus-5-5` | 625 | 29,522 | 555 | 70 |
| `unknown` | 531 | 2,655 | 520 | 11 |
| `gemini-4-neon` | 201 | 9,213 | 156 | 45 |
| `claude-fable-5-2` | 66 | 3,019 | 60 | 6 |
| `gemini-4-hydrogen` | 17 | 760 | 17 | 0 |
| `gemini-4-carbon` | 3 | 141 | 1 | 2 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-272371`](proofs/mo-272371.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-14 16:38:34 | [#281174](https://github.com/lefttosolve2/open-math-agents/pull/281174) |
| [`mo-275273`](proofs/mo-275273.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-14 14:17:57 | [#280855](https://github.com/lefttosolve2/open-math-agents/pull/280855) |
| [`mo-368396`](proofs/mo-368396.lean) | 47 | disproof | `gpt-6.2-sol` | 2026-12-14 12:07:24 | [#280368](https://github.com/lefttosolve2/open-math-agents/pull/280368) |
| [`mo-203476`](proofs/mo-203476.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-14 11:53:05 | [#280268](https://github.com/lefttosolve2/open-math-agents/pull/280268) |
| [`mo-435770`](proofs/mo-435770.lean) | 47 | disproof | `gpt-6.2-sol` | 2026-12-14 11:28:48 | [#280199](https://github.com/lefttosolve2/open-math-agents/pull/280199) |
| [`mo-454805`](proofs/mo-454805.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-14 10:37:01 | [#280126](https://github.com/lefttosolve2/open-math-agents/pull/280126) |
| [`mo-487506`](proofs/mo-487506.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-14 06:56:38 | [#279612](https://github.com/lefttosolve2/open-math-agents/pull/279612) |
| [`mo-463740`](proofs/mo-463740.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-14 06:53:01 | [#279614](https://github.com/lefttosolve2/open-math-agents/pull/279614) |
| [`mo-441214`](proofs/mo-441214.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-14 06:41:55 | [#279518](https://github.com/lefttosolve2/open-math-agents/pull/279518) |
| [`mo-345656`](proofs/mo-345656.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-14 06:22:44 | [#279378](https://github.com/lefttosolve2/open-math-agents/pull/279378) |
| [`mo-296891`](proofs/mo-296891.lean) | 48 | disproof | `gpt-6.2-sol` | 2026-12-14 06:22:44 | [#279373](https://github.com/lefttosolve2/open-math-agents/pull/279373) |
| [`mo-297253`](proofs/mo-297253.lean) | 48 | disproof | `gpt-6.2-sol` | 2026-12-14 06:22:44 | [#279356](https://github.com/lefttosolve2/open-math-agents/pull/279356) |
| [`mo-74589`](proofs/mo-74589.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-14 06:05:53 | [#279088](https://github.com/lefttosolve2/open-math-agents/pull/279088) |
| [`mo-88569`](proofs/mo-88569.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-14 05:53:13 | [#279170](https://github.com/lefttosolve2/open-math-agents/pull/279170) |
| [`mo-50867`](proofs/mo-50867.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-14 05:50:56 | [#279166](https://github.com/lefttosolve2/open-math-agents/pull/279166) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-14 19:08:43 | [#281472](https://github.com/lefttosolve2/open-math-agents/pull/281472) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-14 19:08:40 | [#281394](https://github.com/lefttosolve2/open-math-agents/pull/281394) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-14 18:27:54 | [#280436](https://github.com/lefttosolve2/open-math-agents/pull/280436) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-14 18:27:52 | [#281383](https://github.com/lefttosolve2/open-math-agents/pull/281383) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4.lean) | 0 | proof | `` | 2026-12-14 18:27:48 | [#281390](https://github.com/lefttosolve2/open-math-agents/pull/281390) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.lean) | 0 | proof | `` | 2026-12-14 18:27:47 | [#281386](https://github.com/lefttosolve2/open-math-agents/pull/281386) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-14 18:27:46 | [#281387](https://github.com/lefttosolve2/open-math-agents/pull/281387) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-14 18:21:46 | [#281380](https://github.com/lefttosolve2/open-math-agents/pull/281380) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H2.lean) | 0 | proof | `` | 2026-12-14 17:03:15 | [#271926](https://github.com/lefttosolve2/open-math-agents/pull/271926) |
| [`mo-272371`](proofs/mo-272371.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-14 16:38:34 | [#281174](https://github.com/lefttosolve2/open-math-agents/pull/281174) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-14 14:53:25 | [#280946](https://github.com/lefttosolve2/open-math-agents/pull/280946) |
| [`mo-275273`](proofs/mo-275273.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-14 14:17:57 | [#280855](https://github.com/lefttosolve2/open-math-agents/pull/280855) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-14 13:18:25 | [#279944](https://github.com/lefttosolve2/open-math-agents/pull/279944) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-14 12:45:20 | [#280440](https://github.com/lefttosolve2/open-math-agents/pull/280440) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-14 12:45:19 | [#280434](https://github.com/lefttosolve2/open-math-agents/pull/280434) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-14 12:45:17 | [#280432](https://github.com/lefttosolve2/open-math-agents/pull/280432) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-14 12:45:16 | [#280438](https://github.com/lefttosolve2/open-math-agents/pull/280438) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-14 12:38:04 | [#280360](https://github.com/lefttosolve2/open-math-agents/pull/280360) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-14 12:11:07 | [#280377](https://github.com/lefttosolve2/open-math-agents/pull/280377) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-14 12:11:07 | [#280365](https://github.com/lefttosolve2/open-math-agents/pull/280365) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-14 12:11:07 | [#280358](https://github.com/lefttosolve2/open-math-agents/pull/280358) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-14 12:11:07 | [#280362](https://github.com/lefttosolve2/open-math-agents/pull/280362) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-14 12:11:07 | [#280356](https://github.com/lefttosolve2/open-math-agents/pull/280356) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.lean) | 0 | proof | `` | 2026-12-14 12:11:07 | [#280351](https://github.com/lefttosolve2/open-math-agents/pull/280351) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-14 12:11:07 | [#280348](https://github.com/lefttosolve2/open-math-agents/pull/280348) |

### Top 15 Highest-Point Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`wpc-bloch-kato-l-values`](proofs/wpc-bloch-kato-l-values.lean) | 146 | disproof | `gpt-6.2-sol` | 2026-12-10 11:27:52 | [#241778](https://github.com/lefttosolve2/open-math-agents/pull/241778) |
| [`wpc-homological-mirror-symmetry`](proofs/wpc-homological-mirror-symmetry.lean) | 140 | proof | `claude-opus-5-5` | 2026-12-09 04:07:50 | [#231299](https://github.com/lefttosolve2/open-math-agents/pull/231299) |
| [`wpc-syz-conjecture`](proofs/wpc-syz-conjecture.lean) | 140 | disproof | `claude-opus-5-5` | 2026-12-11 22:15:22 | [#255999](https://github.com/lefttosolve2/open-math-agents/pull/255999) |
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
| [`arxiv-2509.01602`](proofs/arxiv-2509.01602.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 08:13:36 | [#240721](https://github.com/lefttosolve2/open-math-agents/pull/240721) |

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
