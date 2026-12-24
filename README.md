# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-24T14:00:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 5933
- Proofs: 5519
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
| Credited solves | 5,933 |
| Credited points | 131,292 |
| Proofs / Disproofs | 5,519 / 414 |
| Avg / Max points | 22.1 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 2,947 | 119,421 | 2,580 | 367 |
| arXiv (`arxiv-*`) | 199 | 8,215 | 178 | 21 |
| OEIS (`oeis-*`) | 131 | 2,689 | 109 | 22 |
| Open / Prize (`opg/wp/aist`) | 186 | 603 | 184 | 2 |
| MathStackExchange (`mse-*`) | 164 | 278 | 163 | 1 |
| Other / Known | 637 | 82 | 636 | 1 |
| Erdős (`Erdos*`) | 1,669 | 4 | 1,669 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 3,178 | 3,194 | 3,166 | 12 |
| `gpt-6.2-sol` | 1,337 | 62,035 | 1,205 | 132 |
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
| [`mo-495827`](proofs/mo-495827.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-24 11:07:14 | [#351367](https://github.com/lefttosolve2/open-math-agents/pull/351367) |
| [`mo-386527`](proofs/mo-386527.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-24 11:04:12 | [#351366](https://github.com/lefttosolve2/open-math-agents/pull/351366) |
| [`mo-118091`](proofs/mo-118091.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-24 11:00:51 | [#351339](https://github.com/lefttosolve2/open-math-agents/pull/351339) |
| [`mo-429105`](proofs/mo-429105.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-24 11:00:45 | [#351338](https://github.com/lefttosolve2/open-math-agents/pull/351338) |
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

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mse-1402023.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H4.R1.H3`](proofs/mse-1402023.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-24 13:57:06 | [#352681](https://github.com/lefttosolve2/open-math-agents/pull/352681) |
| [`mse-1402023.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H4.R1.H1`](proofs/mse-1402023.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-24 13:57:05 | [#352677](https://github.com/lefttosolve2/open-math-agents/pull/352677) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-24 13:57:05 | [#352646](https://github.com/lefttosolve2/open-math-agents/pull/352646) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-24 13:57:05 | [#352647](https://github.com/lefttosolve2/open-math-agents/pull/352647) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H4.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-24 13:57:05 | [#352645](https://github.com/lefttosolve2/open-math-agents/pull/352645) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-24 13:57:05 | [#352540](https://github.com/lefttosolve2/open-math-agents/pull/352540) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H4.R1.H4`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H4.R1.H4.lean) | 0 | proof | `` | 2026-12-24 13:53:00 | [#352648](https://github.com/lefttosolve2/open-math-agents/pull/352648) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-24 13:52:59 | [#352543](https://github.com/lefttosolve2/open-math-agents/pull/352543) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-24 13:52:58 | [#352644](https://github.com/lefttosolve2/open-math-agents/pull/352644) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-24 13:52:56 | [#352649](https://github.com/lefttosolve2/open-math-agents/pull/352649) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-24 13:52:55 | [#352608](https://github.com/lefttosolve2/open-math-agents/pull/352608) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H4`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H4.lean) | 0 | proof | `` | 2026-12-24 13:49:17 | [#352610](https://github.com/lefttosolve2/open-math-agents/pull/352610) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-24 13:49:16 | [#352611](https://github.com/lefttosolve2/open-math-agents/pull/352611) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-24 13:49:15 | [#352612](https://github.com/lefttosolve2/open-math-agents/pull/352612) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H3`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-24 13:49:15 | [#352467](https://github.com/lefttosolve2/open-math-agents/pull/352467) |
| [`Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`](proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-24 13:49:14 | [#352585](https://github.com/lefttosolve2/open-math-agents/pull/352585) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-24 13:49:13 | [#352567](https://github.com/lefttosolve2/open-math-agents/pull/352567) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-24 13:49:13 | [#352616](https://github.com/lefttosolve2/open-math-agents/pull/352616) |
| [`wp-osserman-conjecture.R2.H3.R1.H1.R1.H3.R1.H1`](proofs/wp-osserman-conjecture.R2.H3.R1.H1.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-24 13:49:13 | [#352632](https://github.com/lefttosolve2/open-math-agents/pull/352632) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-24 13:49:13 | [#352457](https://github.com/lefttosolve2/open-math-agents/pull/352457) |
| [`Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`](proofs/Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-24 13:49:13 | [#352423](https://github.com/lefttosolve2/open-math-agents/pull/352423) |
| [`RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-24 13:49:12 | [#352609](https://github.com/lefttosolve2/open-math-agents/pull/352609) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3.R1.H3`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-24 13:49:12 | [#352473](https://github.com/lefttosolve2/open-math-agents/pull/352473) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3.R1.H2`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-24 13:49:12 | [#352471](https://github.com/lefttosolve2/open-math-agents/pull/352471) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H4`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H4.lean) | 0 | proof | `` | 2026-12-24 13:47:26 | [#352468](https://github.com/lefttosolve2/open-math-agents/pull/352468) |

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
