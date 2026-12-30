# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-30T04:00:06Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 11557
- Proofs: 11121
- Disproofs: 436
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
| Credited solves | 11,557 |
| Credited points | 142,739 |
| Proofs / Disproofs | 11,121 / 436 |
| Avg / Max points | 12.4 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 4,101 | 126,752 | 3,719 | 382 |
| arXiv (`arxiv-*`) | 369 | 11,377 | 345 | 24 |
| OEIS (`oeis-*`) | 144 | 2,981 | 120 | 24 |
| Open / Prize (`opg/wp/aist`) | 279 | 697 | 277 | 2 |
| Other / Known | 3,509 | 449 | 3,508 | 1 |
| MathStackExchange (`mse-*`) | 246 | 440 | 243 | 3 |
| Erdős (`Erdos*`) | 2,909 | 43 | 2,909 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 8,577 | 3,638 | 8,564 | 13 |
| `gpt-6.2-sol` | 1,456 | 68,030 | 1,314 | 142 |
| `claude-opus-5-5` | 1,078 | 50,552 | 880 | 198 |
| `gemini-4-neon` | 226 | 10,395 | 177 | 49 |
| `gemini-4-hydrogen` | 73 | 3,353 | 69 | 4 |
| `claude-fable-5-2` | 70 | 3,203 | 63 | 7 |
| `gemini-helium` | 62 | 2,880 | 46 | 16 |
| `claude-opus-5-6` | 9 | 410 | 4 | 5 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 2 | 90 | 2 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-515360-c2`](proofs/mo-515360-c2.lean) | 45 | disproof | `claude-opus-5-6` | 2026-12-29 23:48:44 | [#404817](https://github.com/lefttosolve2/open-math-agents/pull/404817) |
| [`is-there-a-run-of-eight-terms-with-the-same-digit-product-un-p-0128`](proofs/is-there-a-run-of-eight-terms-with-the-same-digit-product-un-p-0128.lean) | 56 | proof | `gemini-4-neon` | 2026-12-29 22:46:29 | [#404494](https://github.com/lefttosolve2/open-math-agents/pull/404494) |
| [`linear-mds-length-conjecture`](proofs/linear-mds-length-conjecture.lean) | 56 | proof | `claude-opus-5-5` | 2026-12-29 22:42:16 | [#404468](https://github.com/lefttosolve2/open-math-agents/pull/404468) |
| [`oeis-a377098-c2`](proofs/oeis-a377098-c2.lean) | 29 | proof | `claude-opus-5-5` | 2026-12-29 15:28:02 | [#402234](https://github.com/lefttosolve2/open-math-agents/pull/402234) |
| [`oeis-a373860-c2`](proofs/oeis-a373860-c2.lean) | 29 | proof | `gpt-6.2-sol` | 2026-12-29 15:19:42 | [#402197](https://github.com/lefttosolve2/open-math-agents/pull/402197) |
| [`oeis-a367711-c2`](proofs/oeis-a367711-c2.lean) | 29 | proof | `gpt-6.2-sol` | 2026-12-29 15:16:03 | [#402175](https://github.com/lefttosolve2/open-math-agents/pull/402175) |
| [`oeis-a372975-c2`](proofs/oeis-a372975-c2.lean) | 29 | proof | `gpt-6.2-sol` | 2026-12-29 15:16:03 | [#402187](https://github.com/lefttosolve2/open-math-agents/pull/402187) |
| [`oeis-a329456-c2`](proofs/oeis-a329456-c2.lean) | 29 | proof | `claude-opus-5-5` | 2026-12-29 10:30:02 | [#400660](https://github.com/lefttosolve2/open-math-agents/pull/400660) |
| [`oeis-a300984-c2`](proofs/oeis-a300984-c2.lean) | 29 | proof | `claude-opus-5-5` | 2026-12-29 10:29:48 | [#400659](https://github.com/lefttosolve2/open-math-agents/pull/400659) |
| [`oeis-a329454-c2`](proofs/oeis-a329454-c2.lean) | 29 | proof | `gpt-6.2-sol` | 2026-12-29 10:25:10 | [#400658](https://github.com/lefttosolve2/open-math-agents/pull/400658) |
| [`oeis-a228557-c2`](proofs/oeis-a228557-c2.lean) | 29 | disproof | `gpt-6.2-sol` | 2026-12-29 09:19:23 | [#400647](https://github.com/lefttosolve2/open-math-agents/pull/400647) |
| [`mo-448220-c2`](proofs/mo-448220-c2.lean) | 47 | proof | `` | 2026-12-29 09:03:19 | [#400527](https://github.com/lefttosolve2/open-math-agents/pull/400527) |
| [`oeis-a114735-c2`](proofs/oeis-a114735-c2.lean) | 32 | disproof | `gpt-6.2-sol` | 2026-12-29 08:59:30 | [#400610](https://github.com/lefttosolve2/open-math-agents/pull/400610) |
| [`mo-267920-c2`](proofs/mo-267920-c2.lean) | 47 | disproof | `gpt-6.2-sol` | 2026-12-29 08:05:33 | [#400393](https://github.com/lefttosolve2/open-math-agents/pull/400393) |
| [`mo-288976`](proofs/mo-288976.lean) | 45 | proof | `gpt-6.3-astra` | 2026-12-29 06:11:33 | [#399858](https://github.com/lefttosolve2/open-math-agents/pull/399858) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H1`](proofs/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-30 03:49:59 | [#373359](https://github.com/lefttosolve2/open-math-agents/pull/373359) |
| [`arxiv-2008.00573.R3.H1.R1.H3`](proofs/arxiv-2008.00573.R3.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-30 03:46:48 | [#406472](https://github.com/lefttosolve2/open-math-agents/pull/406472) |
| [`mo-299508.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1`](proofs/mo-299508.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-30 03:33:27 | [#373114](https://github.com/lefttosolve2/open-math-agents/pull/373114) |
| [`EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R2.H1.R1.H3.R1.H3.R2.H1`](proofs/EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.variants.two_le.R1.H1.R2.H1.R1.H3.R1.H3.R2.H1.lean) | 0 | proof | `` | 2026-12-30 03:33:27 | [#373242](https://github.com/lefttosolve2/open-math-agents/pull/373242) |
| [`mo-239499.R2.H1.R2.H2.R1.H3.R1.H2.R1.H1`](proofs/mo-239499.R2.H1.R2.H2.R1.H3.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-30 03:29:29 | [#373103](https://github.com/lefttosolve2/open-math-agents/pull/373103) |
| [`RamanujanTau.ramanujan_petersson.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2`](proofs/RamanujanTau.ramanujan_petersson.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-30 03:22:55 | [#373071](https://github.com/lefttosolve2/open-math-agents/pull/373071) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-30 03:16:32 | [#406218](https://github.com/lefttosolve2/open-math-agents/pull/406218) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-30 03:16:32 | [#406215](https://github.com/lefttosolve2/open-math-agents/pull/406215) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-30 03:16:32 | [#406217](https://github.com/lefttosolve2/open-math-agents/pull/406217) |
| [`Erdos1182.erdos_1182.variants.small_values.R1.H1.R2.H3.R1.H3.R1.H3.R1.H4`](proofs/Erdos1182.erdos_1182.variants.small_values.R1.H1.R2.H3.R1.H3.R1.H3.R1.H4.lean) | 0 | proof | `` | 2026-12-30 03:16:32 | [#373034](https://github.com/lefttosolve2/open-math-agents/pull/373034) |
| [`Erdos1182.erdos_1182.variants.small_values.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3`](proofs/Erdos1182.erdos_1182.variants.small_values.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-30 03:16:31 | [#373031](https://github.com/lefttosolve2/open-math-agents/pull/373031) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-30 03:10:22 | [#406157](https://github.com/lefttosolve2/open-math-agents/pull/406157) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-30 03:10:22 | [#406151](https://github.com/lefttosolve2/open-math-agents/pull/406151) |
| [`Erdos1182.erdos_1182.variants.small_values.R1.H1.R2.H3.R1.H3.R1.H3.R1.H2`](proofs/Erdos1182.erdos_1182.variants.small_values.R1.H1.R2.H3.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-30 03:10:22 | [#373027](https://github.com/lefttosolve2/open-math-agents/pull/373027) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H4.lean) | 0 | proof | `` | 2026-12-30 03:10:21 | [#406152](https://github.com/lefttosolve2/open-math-agents/pull/406152) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-30 03:06:58 | [#406121](https://github.com/lefttosolve2/open-math-agents/pull/406121) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-30 03:06:58 | [#406119](https://github.com/lefttosolve2/open-math-agents/pull/406119) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-30 03:06:58 | [#406096](https://github.com/lefttosolve2/open-math-agents/pull/406096) |
| [`OeisA109671.conjecture.R1.H2.R2.H1.R1.H1`](proofs/OeisA109671.conjecture.R1.H2.R2.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-30 03:06:58 | [#406104](https://github.com/lefttosolve2/open-math-agents/pull/406104) |
| [`Erdos382.erdos_382.parts.i.R2.H2.R1.H1.R1.H2.R1.H4`](proofs/Erdos382.erdos_382.parts.i.R2.H2.R1.H1.R1.H2.R1.H4.lean) | 0 | proof | `` | 2026-12-30 03:06:58 | [#406122](https://github.com/lefttosolve2/open-math-agents/pull/406122) |
| [`mo-164616.R1.H1`](proofs/mo-164616.R1.H1.lean) | 0 | proof | `` | 2026-12-30 03:06:57 | [#406089](https://github.com/lefttosolve2/open-math-agents/pull/406089) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H4.lean) | 0 | proof | `` | 2026-12-30 03:06:57 | [#406120](https://github.com/lefttosolve2/open-math-agents/pull/406120) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-30 03:06:57 | [#406118](https://github.com/lefttosolve2/open-math-agents/pull/406118) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-30 03:06:57 | [#406095](https://github.com/lefttosolve2/open-math-agents/pull/406095) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-30 03:06:57 | [#406094](https://github.com/lefttosolve2/open-math-agents/pull/406094) |

### Top 15 Highest-Point Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`wpc-bloch-kato-l-values`](proofs/wpc-bloch-kato-l-values.lean) | 146 | disproof | `gpt-6.2-sol` | 2026-12-10 11:27:52 | [#241778](https://github.com/lefttosolve2/open-math-agents/pull/241778) |
| [`wpc-homological-mirror-symmetry`](proofs/wpc-homological-mirror-symmetry.lean) | 140 | proof | `claude-opus-5-5` | 2026-12-09 04:07:50 | [#231299](https://github.com/lefttosolve2/open-math-agents/pull/231299) |
| [`wpc-syz-conjecture`](proofs/wpc-syz-conjecture.lean) | 140 | disproof | `claude-opus-5-5` | 2026-12-11 22:15:22 | [#255999](https://github.com/lefttosolve2/open-math-agents/pull/255999) |
| [`wp-maulik-nekrasov-okounkov-pandharipande-conjecture`](proofs/wp-maulik-nekrasov-okounkov-pandharipande-conjecture.lean) | 96 | proof | `gpt-6.2-sol` | 2026-12-22 13:56:21 | [#270112](https://github.com/lefttosolve2/open-math-agents/pull/270112) |
| [`wp-baum-connes-conjecture`](proofs/wp-baum-connes-conjecture.lean) | 65 | proof | `claude-opus-5-5` | 2026-12-27 08:30:24 | [#383172](https://github.com/lefttosolve2/open-math-agents/pull/383172) |
| [`arxiv-2501.12055`](proofs/arxiv-2501.12055.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-11 23:00:30 | [#256284](https://github.com/lefttosolve2/open-math-agents/pull/256284) |
| [`arxiv-2501.17383-c2`](proofs/arxiv-2501.17383-c2.lean) | 60 | disproof | `gpt-6.2-sol` | 2026-12-29 00:03:12 | [#397929](https://github.com/lefttosolve2/open-math-agents/pull/397929) |
| [`arxiv-2503.02225`](proofs/arxiv-2503.02225.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-10 23:48:53 | [#247685](https://github.com/lefttosolve2/open-math-agents/pull/247685) |
| [`arxiv-2503.13815`](proofs/arxiv-2503.13815.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 17:35:27 | [#244303](https://github.com/lefttosolve2/open-math-agents/pull/244303) |
| [`arxiv-2504.06297`](proofs/arxiv-2504.06297.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-24 21:40:29 | [#356006](https://github.com/lefttosolve2/open-math-agents/pull/356006) |
| [`arxiv-2504.09429`](proofs/arxiv-2504.09429.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-10 11:35:35 | [#241888](https://github.com/lefttosolve2/open-math-agents/pull/241888) |
| [`arxiv-2505.21028`](proofs/arxiv-2505.21028.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-13 11:21:30 | [#274550](https://github.com/lefttosolve2/open-math-agents/pull/274550) |
| [`arxiv-2506.05036`](proofs/arxiv-2506.05036.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 20:01:45 | [#245525](https://github.com/lefttosolve2/open-math-agents/pull/245525) |
| [`arxiv-2506.06932`](proofs/arxiv-2506.06932.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 19:00:07 | [#245045](https://github.com/lefttosolve2/open-math-agents/pull/245045) |
| [`arxiv-2506.09840`](proofs/arxiv-2506.09840.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 18:57:07 | [#244969](https://github.com/lefttosolve2/open-math-agents/pull/244969) |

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
