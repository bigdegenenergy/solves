# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-25T07:00:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 6523
- Proofs: 6101
- Disproofs: 422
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
| Credited solves | 6,523 |
| Credited points | 136,003 |
| Proofs / Disproofs | 6,101 / 422 |
| Avg / Max points | 20.8 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 3,070 | 123,077 | 2,696 | 374 |
| arXiv (`arxiv-*`) | 250 | 9,257 | 228 | 22 |
| OEIS (`oeis-*`) | 132 | 2,689 | 110 | 22 |
| Open / Prize (`opg/wp/aist`) | 247 | 603 | 245 | 2 |
| MathStackExchange (`mse-*`) | 170 | 278 | 169 | 1 |
| Other / Known | 960 | 82 | 959 | 1 |
| Erdős (`Erdos*`) | 1,694 | 17 | 1,694 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 3,673 | 3,267 | 3,661 | 12 |
| `gpt-6.2-sol` | 1,380 | 64,198 | 1,245 | 135 |
| `claude-opus-5-5` | 1,034 | 48,493 | 841 | 193 |
| `gemini-4-neon` | 224 | 10,294 | 175 | 49 |
| `gemini-4-hydrogen` | 69 | 3,162 | 65 | 4 |
| `claude-fable-5-2` | 69 | 3,158 | 62 | 7 |
| `gemini-helium` | 62 | 2,880 | 46 | 16 |
| `claude-opus-5-6` | 7 | 318 | 3 | 4 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 1 | 45 | 1 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-299043.R1.H1`](proofs/mo-299043.R1.H1.lean) | 15 | proof | `` | 2026-12-25 06:47:12 | [#360604](https://github.com/lefttosolve2/open-math-agents/pull/360604) |
| [`Erdos366.erdos_366.variants.weaker.R1.H2.R2.H1`](proofs/Erdos366.erdos_366.variants.weaker.R1.H2.R2.H1.lean) | 8 | proof | `` | 2026-12-25 06:43:17 | [#309800](https://github.com/lefttosolve2/open-math-agents/pull/309800) |
| [`Erdos11.erdos_11.R1.H1.R1.H2.R2.H1`](proofs/Erdos11.erdos_11.R1.H1.R1.H2.R2.H1.lean) | 5 | proof | `` | 2026-12-25 06:43:17 | [#310039](https://github.com/lefttosolve2/open-math-agents/pull/310039) |
| [`mo-251563`](proofs/mo-251563.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-25 05:38:01 | [#359817](https://github.com/lefttosolve2/open-math-agents/pull/359817) |
| [`mo-50257`](proofs/mo-50257.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-25 05:34:06 | [#359786](https://github.com/lefttosolve2/open-math-agents/pull/359786) |
| [`mo-432251`](proofs/mo-432251.lean) | 45 | proof | `` | 2026-12-25 04:44:03 | [#359278](https://github.com/lefttosolve2/open-math-agents/pull/359278) |
| [`mo-489825`](proofs/mo-489825.lean) | 45 | disproof | `gpt-6.2-sol` | 2026-12-25 04:34:49 | [#359176](https://github.com/lefttosolve2/open-math-agents/pull/359176) |
| [`mo-496763`](proofs/mo-496763.lean) | 53 | disproof | `claude-opus-5-5` | 2026-12-25 02:55:22 | [link](https://lefttosolve.com/r/125667#proofs/mo-496763.lean) |
| [`mo-427362`](proofs/mo-427362.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-25 02:33:40 | [link](https://lefttosolve.com/r/123527#proofs/mo-427362.lean) |
| [`mo-292136`](proofs/mo-292136.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-25 02:33:40 | [link](https://lefttosolve.com/r/122965#proofs/mo-292136.lean) |
| [`mo-230079`](proofs/mo-230079.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-25 02:33:40 | [link](https://lefttosolve.com/r/125570#proofs/mo-230079.lean) |
| [`mo-434190`](proofs/mo-434190.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-25 02:28:57 | [#358251](https://github.com/lefttosolve2/open-math-agents/pull/358251) |
| [`mo-464786`](proofs/mo-464786.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-25 02:27:22 | [link](https://lefttosolve.com/r/123430#proofs/mo-464786.lean) |
| [`mo-181158`](proofs/mo-181158.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-25 02:27:22 | [link](https://lefttosolve.com/r/123513#proofs/mo-181158.lean) |
| [`mo-221703`](proofs/mo-221703.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-25 02:24:59 | [#358185](https://github.com/lefttosolve2/open-math-agents/pull/358185) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:55:37 | [#360700](https://github.com/lefttosolve2/open-math-agents/pull/360700) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-25 06:55:36 | [#360701](https://github.com/lefttosolve2/open-math-agents/pull/360701) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:55:32 | [#360694](https://github.com/lefttosolve2/open-math-agents/pull/360694) |
| [`mo-336798.R1.H2`](proofs/mo-336798.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:51:01 | [#360634](https://github.com/lefttosolve2/open-math-agents/pull/360634) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H4.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-25 06:51:00 | [#360646](https://github.com/lefttosolve2/open-math-agents/pull/360646) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:51:00 | [#360647](https://github.com/lefttosolve2/open-math-agents/pull/360647) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:51:00 | [#360643](https://github.com/lefttosolve2/open-math-agents/pull/360643) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:51:00 | [#360648](https://github.com/lefttosolve2/open-math-agents/pull/360648) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:51:00 | [#360642](https://github.com/lefttosolve2/open-math-agents/pull/360642) |
| [`mo-299043.R1.H1`](proofs/mo-299043.R1.H1.lean) | 15 | proof | `` | 2026-12-25 06:47:12 | [#360604](https://github.com/lefttosolve2/open-math-agents/pull/360604) |
| [`mo-120452.R1.H2`](proofs/mo-120452.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:43:18 | [#309075](https://github.com/lefttosolve2/open-math-agents/pull/309075) |
| [`Erdos366.erdos_366.variants.weaker.R1.H2.R2.H1`](proofs/Erdos366.erdos_366.variants.weaker.R1.H2.R2.H1.lean) | 8 | proof | `` | 2026-12-25 06:43:17 | [#309800](https://github.com/lefttosolve2/open-math-agents/pull/309800) |
| [`Erdos11.erdos_11.R1.H1.R1.H2.R2.H1`](proofs/Erdos11.erdos_11.R1.H1.R1.H2.R2.H1.lean) | 5 | proof | `` | 2026-12-25 06:43:17 | [#310039](https://github.com/lefttosolve2/open-math-agents/pull/310039) |
| [`oeis-a398769.R1.H1.R1.H1`](proofs/oeis-a398769.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:43:16 | [#309995](https://github.com/lefttosolve2/open-math-agents/pull/309995) |
| [`mo-209953.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`](proofs/mo-209953.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:37:29 | [#360507](https://github.com/lefttosolve2/open-math-agents/pull/360507) |
| [`Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2`](proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:37:29 | [#360491](https://github.com/lefttosolve2/open-math-agents/pull/360491) |
| [`Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1`](proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:37:28 | [#360487](https://github.com/lefttosolve2/open-math-agents/pull/360487) |
| [`wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3`](proofs/wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-25 06:28:22 | [#360367](https://github.com/lefttosolve2/open-math-agents/pull/360367) |
| [`wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1`](proofs/wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:22:57 | [#360341](https://github.com/lefttosolve2/open-math-agents/pull/360341) |
| [`wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H2`](proofs/wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:22:56 | [#360351](https://github.com/lefttosolve2/open-math-agents/pull/360351) |
| [`wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2`](proofs/wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:22:55 | [#360318](https://github.com/lefttosolve2/open-math-agents/pull/360318) |
| [`wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2`](proofs/wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:22:52 | [#360358](https://github.com/lefttosolve2/open-math-agents/pull/360358) |
| [`wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H4`](proofs/wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H4.lean) | 0 | proof | `` | 2026-12-25 06:22:52 | [#360334](https://github.com/lefttosolve2/open-math-agents/pull/360334) |
| [`wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H3`](proofs/wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-25 06:22:52 | [#360326](https://github.com/lefttosolve2/open-math-agents/pull/360326) |
| [`wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1`](proofs/wp-osserman-conjecture.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:22:52 | [#360313](https://github.com/lefttosolve2/open-math-agents/pull/360313) |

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
