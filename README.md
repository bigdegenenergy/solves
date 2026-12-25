# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-25T11:45:03Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 6763
- Proofs: 6338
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
| Credited solves | 6,763 |
| Credited points | 137,722 |
| Proofs / Disproofs | 6,338 / 425 |
| Avg / Max points | 20.4 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 3,185 | 124,222 | 2,808 | 377 |
| arXiv (`arxiv-*`) | 258 | 9,714 | 236 | 22 |
| OEIS (`oeis-*`) | 134 | 2,717 | 112 | 22 |
| Open / Prize (`opg/wp/aist`) | 250 | 603 | 248 | 2 |
| MathStackExchange (`mse-*`) | 172 | 361 | 171 | 1 |
| Other / Known | 1,061 | 88 | 1,060 | 1 |
| Erdős (`Erdos*`) | 1,703 | 17 | 1,703 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 3,879 | 3,335 | 3,867 | 12 |
| `gpt-6.2-sol` | 1,403 | 65,350 | 1,267 | 136 |
| `claude-opus-5-5` | 1,044 | 48,947 | 849 | 195 |
| `gemini-4-neon` | 224 | 10,294 | 175 | 49 |
| `gemini-4-hydrogen` | 70 | 3,207 | 66 | 4 |
| `claude-fable-5-2` | 69 | 3,158 | 62 | 7 |
| `gemini-helium` | 62 | 2,880 | 46 | 16 |
| `claude-opus-5-6` | 7 | 318 | 3 | 4 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 1 | 45 | 1 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-61901`](proofs/mo-61901.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-25 11:41:40 | [#363187](https://github.com/lefttosolve2/open-math-agents/pull/363187) |
| [`mo-359913`](proofs/mo-359913.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-25 11:41:40 | [#363186](https://github.com/lefttosolve2/open-math-agents/pull/363186) |
| [`mo-404791`](proofs/mo-404791.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-25 11:41:35 | [#363185](https://github.com/lefttosolve2/open-math-agents/pull/363185) |
| [`mo-79565`](proofs/mo-79565.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363117](https://github.com/lefttosolve2/open-math-agents/pull/363117) |
| [`mo-403931`](proofs/mo-403931.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363115](https://github.com/lefttosolve2/open-math-agents/pull/363115) |
| [`mo-39700`](proofs/mo-39700.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-25 11:37:34 | [#363121](https://github.com/lefttosolve2/open-math-agents/pull/363121) |
| [`mo-321163`](proofs/mo-321163.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363119](https://github.com/lefttosolve2/open-math-agents/pull/363119) |
| [`mo-168645`](proofs/mo-168645.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363114](https://github.com/lefttosolve2/open-math-agents/pull/363114) |
| [`arxiv-2303.03823`](proofs/arxiv-2303.03823.lean) | 59 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363116](https://github.com/lefttosolve2/open-math-agents/pull/363116) |
| [`arxiv-2010.13162`](proofs/arxiv-2010.13162.lean) | 57 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363125](https://github.com/lefttosolve2/open-math-agents/pull/363125) |
| [`arxiv-2104.07119`](proofs/arxiv-2104.07119.lean) | 57 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:33 | [#363113](https://github.com/lefttosolve2/open-math-agents/pull/363113) |
| [`arxiv-2010.11135`](proofs/arxiv-2010.11135.lean) | 57 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:33 | [#363120](https://github.com/lefttosolve2/open-math-agents/pull/363120) |
| [`arxiv-2105.04695`](proofs/arxiv-2105.04695.lean) | 57 | proof | `claude-opus-5-5` | 2026-12-25 11:25:48 | [#363029](https://github.com/lefttosolve2/open-math-agents/pull/363029) |
| [`mo-371129`](proofs/mo-371129.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-25 11:25:47 | [#363030](https://github.com/lefttosolve2/open-math-agents/pull/363030) |
| [`mo-99352`](proofs/mo-99352.lean) | 53 | proof | `gpt-6.2-sol` | 2026-12-25 11:25:46 | [#363032](https://github.com/lefttosolve2/open-math-agents/pull/363032) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-61901`](proofs/mo-61901.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-25 11:41:40 | [#363187](https://github.com/lefttosolve2/open-math-agents/pull/363187) |
| [`mo-359913`](proofs/mo-359913.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-25 11:41:40 | [#363186](https://github.com/lefttosolve2/open-math-agents/pull/363186) |
| [`mo-379489.R1.H3.R1.H1`](proofs/mo-379489.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-25 11:41:38 | [#363181](https://github.com/lefttosolve2/open-math-agents/pull/363181) |
| [`mo-404791`](proofs/mo-404791.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-25 11:41:35 | [#363185](https://github.com/lefttosolve2/open-math-agents/pull/363185) |
| [`mo-79565`](proofs/mo-79565.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363117](https://github.com/lefttosolve2/open-math-agents/pull/363117) |
| [`mo-403931`](proofs/mo-403931.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363115](https://github.com/lefttosolve2/open-math-agents/pull/363115) |
| [`mo-39700`](proofs/mo-39700.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-25 11:37:34 | [#363121](https://github.com/lefttosolve2/open-math-agents/pull/363121) |
| [`mo-396018.R1.H1`](proofs/mo-396018.R1.H1.lean) | 0 | proof | `` | 2026-12-25 11:37:34 | [#363170](https://github.com/lefttosolve2/open-math-agents/pull/363170) |
| [`mo-321163`](proofs/mo-321163.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363119](https://github.com/lefttosolve2/open-math-agents/pull/363119) |
| [`mo-168645`](proofs/mo-168645.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363114](https://github.com/lefttosolve2/open-math-agents/pull/363114) |
| [`arxiv-2303.03823`](proofs/arxiv-2303.03823.lean) | 59 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363116](https://github.com/lefttosolve2/open-math-agents/pull/363116) |
| [`arxiv-2010.13162`](proofs/arxiv-2010.13162.lean) | 57 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:34 | [#363125](https://github.com/lefttosolve2/open-math-agents/pull/363125) |
| [`arxiv-2104.07119`](proofs/arxiv-2104.07119.lean) | 57 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:33 | [#363113](https://github.com/lefttosolve2/open-math-agents/pull/363113) |
| [`arxiv-2010.11135`](proofs/arxiv-2010.11135.lean) | 57 | proof | `gpt-6.2-sol` | 2026-12-25 11:37:33 | [#363120](https://github.com/lefttosolve2/open-math-agents/pull/363120) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3.R1.H4.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-25 11:29:32 | [#363079](https://github.com/lefttosolve2/open-math-agents/pull/363079) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H1.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-25 11:29:32 | [#363066](https://github.com/lefttosolve2/open-math-agents/pull/363066) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-25 11:29:32 | [#363088](https://github.com/lefttosolve2/open-math-agents/pull/363088) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-25 11:29:32 | [#363090](https://github.com/lefttosolve2/open-math-agents/pull/363090) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.lean) | 0 | proof | `` | 2026-12-25 11:29:32 | [#363085](https://github.com/lefttosolve2/open-math-agents/pull/363085) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-25 11:29:31 | [#363086](https://github.com/lefttosolve2/open-math-agents/pull/363086) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-25 11:29:31 | [#363073](https://github.com/lefttosolve2/open-math-agents/pull/363073) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-25 11:29:31 | [#363077](https://github.com/lefttosolve2/open-math-agents/pull/363077) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.lean) | 0 | proof | `` | 2026-12-25 11:29:31 | [#363075](https://github.com/lefttosolve2/open-math-agents/pull/363075) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-25 11:29:30 | [#363082](https://github.com/lefttosolve2/open-math-agents/pull/363082) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-25 11:29:30 | [#363078](https://github.com/lefttosolve2/open-math-agents/pull/363078) |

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
