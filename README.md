# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-25T06:15:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 6490
- Proofs: 6068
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
| Credited solves | 6,490 |
| Credited points | 135,975 |
| Proofs / Disproofs | 6,068 / 422 |
| Avg / Max points | 21.0 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 3,064 | 123,062 | 2,690 | 374 |
| arXiv (`arxiv-*`) | 250 | 9,257 | 228 | 22 |
| OEIS (`oeis-*`) | 131 | 2,689 | 109 | 22 |
| Open / Prize (`opg/wp/aist`) | 237 | 603 | 235 | 2 |
| MathStackExchange (`mse-*`) | 170 | 278 | 169 | 1 |
| Other / Known | 947 | 82 | 946 | 1 |
| Erdős (`Erdos*`) | 1,691 | 4 | 1,691 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 3,640 | 3,239 | 3,628 | 12 |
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
| [`mo-480266`](proofs/mo-480266.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-25 02:08:03 | [#358076](https://github.com/lefttosolve2/open-math-agents/pull/358076) |
| [`mo-225260`](proofs/mo-225260.lean) | 45 | disproof | `gpt-6.2-sol` | 2026-12-25 01:02:45 | [#357497](https://github.com/lefttosolve2/open-math-agents/pull/357497) |
| [`mo-382879`](proofs/mo-382879.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-25 00:58:42 | [#357476](https://github.com/lefttosolve2/open-math-agents/pull/357476) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-283568.R1.H3`](proofs/mo-283568.R1.H3.lean) | 0 | proof | `` | 2026-12-25 06:06:37 | [#360086](https://github.com/lefttosolve2/open-math-agents/pull/360086) |
| [`mo-294500.R1.H3`](proofs/mo-294500.R1.H3.lean) | 0 | proof | `` | 2026-12-25 06:06:36 | [#360109](https://github.com/lefttosolve2/open-math-agents/pull/360109) |
| [`mo-294500.R1.H2`](proofs/mo-294500.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:06:35 | [#360105](https://github.com/lefttosolve2/open-math-agents/pull/360105) |
| [`mo-295430.R1.H1`](proofs/mo-295430.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:06:35 | [#360113](https://github.com/lefttosolve2/open-math-agents/pull/360113) |
| [`mo-265431.R1.H3`](proofs/mo-265431.R1.H3.lean) | 0 | proof | `` | 2026-12-25 06:06:33 | [#360081](https://github.com/lefttosolve2/open-math-agents/pull/360081) |
| [`mo-289562.R1.H3`](proofs/mo-289562.R1.H3.lean) | 0 | proof | `` | 2026-12-25 06:06:33 | [#360096](https://github.com/lefttosolve2/open-math-agents/pull/360096) |
| [`mo-283568.R1.H1`](proofs/mo-283568.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:06:32 | [#360083](https://github.com/lefttosolve2/open-math-agents/pull/360083) |
| [`mo-289562.R1.H1`](proofs/mo-289562.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:06:32 | [#360090](https://github.com/lefttosolve2/open-math-agents/pull/360090) |
| [`mo-294500.R1.H1`](proofs/mo-294500.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:06:32 | [#360101](https://github.com/lefttosolve2/open-math-agents/pull/360101) |
| [`mo-265431.R1.H2`](proofs/mo-265431.R1.H2.lean) | 0 | proof | `` | 2026-12-25 06:06:31 | [#360078](https://github.com/lefttosolve2/open-math-agents/pull/360078) |
| [`mo-265431.R1.H1`](proofs/mo-265431.R1.H1.lean) | 0 | proof | `` | 2026-12-25 06:02:09 | [#360075](https://github.com/lefttosolve2/open-math-agents/pull/360075) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-25 05:58:33 | [#360009](https://github.com/lefttosolve2/open-math-agents/pull/360009) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-25 05:58:32 | [#359998](https://github.com/lefttosolve2/open-math-agents/pull/359998) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-25 05:58:31 | [#360008](https://github.com/lefttosolve2/open-math-agents/pull/360008) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-25 05:58:30 | [#359997](https://github.com/lefttosolve2/open-math-agents/pull/359997) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-25 05:58:30 | [#360003](https://github.com/lefttosolve2/open-math-agents/pull/360003) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-25 05:58:28 | [#360010](https://github.com/lefttosolve2/open-math-agents/pull/360010) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-25 05:58:27 | [#360000](https://github.com/lefttosolve2/open-math-agents/pull/360000) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-25 05:53:52 | [#359994](https://github.com/lefttosolve2/open-math-agents/pull/359994) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H3.R1.H4.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H3.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-25 05:53:52 | [#359991](https://github.com/lefttosolve2/open-math-agents/pull/359991) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-25 05:53:51 | [#359993](https://github.com/lefttosolve2/open-math-agents/pull/359993) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-25 05:53:49 | [#359989](https://github.com/lefttosolve2/open-math-agents/pull/359989) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-25 05:53:48 | [#359988](https://github.com/lefttosolve2/open-math-agents/pull/359988) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-25 05:53:48 | [#359990](https://github.com/lefttosolve2/open-math-agents/pull/359990) |
| [`Erdos145.erdos_145.R3.H2.R1.H3.R1.H1`](proofs/Erdos145.erdos_145.R3.H2.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-25 05:48:45 | [#359923](https://github.com/lefttosolve2/open-math-agents/pull/359923) |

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
