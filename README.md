# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2027-01-02T04:00:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 14340
- Proofs: 13855
- Disproofs: 485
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
| Credited solves | 14,340 |
| Credited points | 157,054 |
| Proofs / Disproofs | 13,855 / 485 |
| Avg / Max points | 11.0 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 4,418 | 136,391 | 4,005 | 413 |
| arXiv (`arxiv-*`) | 387 | 12,180 | 357 | 30 |
| OEIS (`oeis-*`) | 269 | 6,106 | 235 | 34 |
| Other / Known | 5,780 | 982 | 5,777 | 3 |
| Open / Prize (`opg/wp/aist`) | 302 | 703 | 300 | 2 |
| MathStackExchange (`mse-*`) | 251 | 592 | 248 | 3 |
| Erdős (`Erdos*`) | 2,933 | 100 | 2,933 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 11,019 | 4,685 | 11,002 | 17 |
| `gpt-6.2-sol` | 1,488 | 69,102 | 1,342 | 146 |
| `claude-opus-5-5` | 1,370 | 61,983 | 1,136 | 234 |
| `gemini-4-neon` | 229 | 10,547 | 180 | 49 |
| `gemini-4-hydrogen` | 76 | 3,470 | 71 | 5 |
| `claude-fable-5-2` | 72 | 3,293 | 65 | 7 |
| `gemini-helium` | 70 | 3,257 | 50 | 20 |
| `claude-opus-5-6` | 10 | 439 | 5 | 5 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 2 | 90 | 2 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`oeis-a227054-c3`](proofs/oeis-a227054-c3.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 03:54:29 | [#434545](https://github.com/lefttosolve2/open-math-agents/pull/434545) |
| [`arxiv-2601.00727-c2`](proofs/arxiv-2601.00727-c2.lean) | 60 | proof | `claude-opus-5-5` | 2027-01-02 03:51:23 | [#434527](https://github.com/lefttosolve2/open-math-agents/pull/434527) |
| [`mo-31560-c3`](proofs/mo-31560-c3.lean) | 45 | disproof | `claude-opus-5-5` | 2027-01-02 03:51:22 | [#434525](https://github.com/lefttosolve2/open-math-agents/pull/434525) |
| [`oeis-a380971-c3`](proofs/oeis-a380971-c3.lean) | 29 | proof | `gpt-6.2-sol` | 2027-01-02 03:51:22 | [#434515](https://github.com/lefttosolve2/open-math-agents/pull/434515) |
| [`oeis-a377117-c3`](proofs/oeis-a377117-c3.lean) | 23 | proof | `claude-opus-5-5` | 2027-01-02 03:51:22 | [#434526](https://github.com/lefttosolve2/open-math-agents/pull/434526) |
| [`oeis-a072779-c3`](proofs/oeis-a072779-c3.lean) | 32 | proof | `gpt-6.2-sol` | 2027-01-02 03:51:22 | [#434529](https://github.com/lefttosolve2/open-math-agents/pull/434529) |
| [`oeis-a279859-c2`](proofs/oeis-a279859-c2.lean) | 29 | proof | `claude-opus-5-6` | 2027-01-02 03:51:22 | [#434542](https://github.com/lefttosolve2/open-math-agents/pull/434542) |
| [`oeis-a288307-c3`](proofs/oeis-a288307-c3.lean) | 23 | proof | `claude-opus-5-5` | 2027-01-02 03:51:21 | [#434530](https://github.com/lefttosolve2/open-math-agents/pull/434530) |
| [`mo-438749-c3`](proofs/mo-438749-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:51:21 | [#434544](https://github.com/lefttosolve2/open-math-agents/pull/434544) |
| [`mo-376481-c3`](proofs/mo-376481-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:48:07 | [#434500](https://github.com/lefttosolve2/open-math-agents/pull/434500) |
| [`oeis-a052130-c3`](proofs/oeis-a052130-c3.lean) | 38 | proof | `claude-opus-5-5` | 2027-01-02 03:48:05 | [#434498](https://github.com/lefttosolve2/open-math-agents/pull/434498) |
| [`mo-436603-c3`](proofs/mo-436603-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:48:05 | [#434499](https://github.com/lefttosolve2/open-math-agents/pull/434499) |
| [`mo-361276-c3`](proofs/mo-361276-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:39:24 | [#434474](https://github.com/lefttosolve2/open-math-agents/pull/434474) |
| [`mo-356675-c3`](proofs/mo-356675-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:13:19 | [#434302](https://github.com/lefttosolve2/open-math-agents/pull/434302) |
| [`mo-273758-c3`](proofs/mo-273758-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:13:19 | [#434303](https://github.com/lefttosolve2/open-math-agents/pull/434303) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`oeis-a227054-c3`](proofs/oeis-a227054-c3.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 03:54:29 | [#434545](https://github.com/lefttosolve2/open-math-agents/pull/434545) |
| [`arxiv-2601.00727-c2`](proofs/arxiv-2601.00727-c2.lean) | 60 | proof | `claude-opus-5-5` | 2027-01-02 03:51:23 | [#434527](https://github.com/lefttosolve2/open-math-agents/pull/434527) |
| [`mo-31560-c3`](proofs/mo-31560-c3.lean) | 45 | disproof | `claude-opus-5-5` | 2027-01-02 03:51:22 | [#434525](https://github.com/lefttosolve2/open-math-agents/pull/434525) |
| [`oeis-a380971-c3`](proofs/oeis-a380971-c3.lean) | 29 | proof | `gpt-6.2-sol` | 2027-01-02 03:51:22 | [#434515](https://github.com/lefttosolve2/open-math-agents/pull/434515) |
| [`oeis-a377117-c3`](proofs/oeis-a377117-c3.lean) | 23 | proof | `claude-opus-5-5` | 2027-01-02 03:51:22 | [#434526](https://github.com/lefttosolve2/open-math-agents/pull/434526) |
| [`oeis-a072779-c3`](proofs/oeis-a072779-c3.lean) | 32 | proof | `gpt-6.2-sol` | 2027-01-02 03:51:22 | [#434529](https://github.com/lefttosolve2/open-math-agents/pull/434529) |
| [`oeis-a279859-c2`](proofs/oeis-a279859-c2.lean) | 29 | proof | `claude-opus-5-6` | 2027-01-02 03:51:22 | [#434542](https://github.com/lefttosolve2/open-math-agents/pull/434542) |
| [`oeis-a288307-c3`](proofs/oeis-a288307-c3.lean) | 23 | proof | `claude-opus-5-5` | 2027-01-02 03:51:21 | [#434530](https://github.com/lefttosolve2/open-math-agents/pull/434530) |
| [`mo-438749-c3`](proofs/mo-438749-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:51:21 | [#434544](https://github.com/lefttosolve2/open-math-agents/pull/434544) |
| [`mo-376481-c3`](proofs/mo-376481-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:48:07 | [#434500](https://github.com/lefttosolve2/open-math-agents/pull/434500) |
| [`arxiv-2504.16678.R1.H3.R1.H4.R1.H1`](proofs/arxiv-2504.16678.R1.H3.R1.H4.R1.H1.lean) | 0 | proof | `` | 2027-01-02 03:48:06 | [#342528](https://github.com/lefttosolve2/open-math-agents/pull/342528) |
| [`oeis-a052130-c3`](proofs/oeis-a052130-c3.lean) | 38 | proof | `claude-opus-5-5` | 2027-01-02 03:48:05 | [#434498](https://github.com/lefttosolve2/open-math-agents/pull/434498) |
| [`mo-436603-c3`](proofs/mo-436603-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:48:05 | [#434499](https://github.com/lefttosolve2/open-math-agents/pull/434499) |
| [`Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H2`](proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R2.H1.R1.H2.lean) | 0 | proof | `` | 2027-01-02 03:48:01 | [#342521](https://github.com/lefttosolve2/open-math-agents/pull/342521) |
| [`mo-361276-c3`](proofs/mo-361276-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:39:24 | [#434474](https://github.com/lefttosolve2/open-math-agents/pull/434474) |
| [`mo-356675-c3`](proofs/mo-356675-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:13:19 | [#434302](https://github.com/lefttosolve2/open-math-agents/pull/434302) |
| [`mo-273758-c3`](proofs/mo-273758-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:13:19 | [#434303](https://github.com/lefttosolve2/open-math-agents/pull/434303) |
| [`mo-315990-c3`](proofs/mo-315990-c3.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 03:06:51 | [#434179](https://github.com/lefttosolve2/open-math-agents/pull/434179) |
| [`mo-331760-c3`](proofs/mo-331760-c3.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 03:06:50 | [#434176](https://github.com/lefttosolve2/open-math-agents/pull/434176) |
| [`mo-487944-c2`](proofs/mo-487944-c2.lean) | 45 | proof | `gpt-6.2-sol` | 2027-01-02 03:00:25 | [#434148](https://github.com/lefttosolve2/open-math-agents/pull/434148) |
| [`mo-203822-c3`](proofs/mo-203822-c3.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 03:00:25 | [#434147](https://github.com/lefttosolve2/open-math-agents/pull/434147) |
| [`mo-492357-c3`](proofs/mo-492357-c3.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 03:00:24 | [#434175](https://github.com/lefttosolve2/open-math-agents/pull/434175) |
| [`mo-87099-c3`](proofs/mo-87099-c3.lean) | 48 | proof | `claude-opus-5-5` | 2027-01-02 03:00:24 | [#434150](https://github.com/lefttosolve2/open-math-agents/pull/434150) |
| [`mo-223661-c3`](proofs/mo-223661-c3.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 03:00:24 | [#434146](https://github.com/lefttosolve2/open-math-agents/pull/434146) |
| [`mo-103200-c3`](proofs/mo-103200-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 03:00:24 | [#434145](https://github.com/lefttosolve2/open-math-agents/pull/434145) |

### Top 15 Highest-Point Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`wpc-bloch-kato-l-values`](proofs/wpc-bloch-kato-l-values.lean) | 146 | disproof | `gpt-6.2-sol` | 2026-12-10 11:27:52 | [#241778](https://github.com/lefttosolve2/open-math-agents/pull/241778) |
| [`wpc-homological-mirror-symmetry`](proofs/wpc-homological-mirror-symmetry.lean) | 140 | proof | `claude-opus-5-5` | 2026-12-09 04:07:50 | [#231299](https://github.com/lefttosolve2/open-math-agents/pull/231299) |
| [`wpc-syz-conjecture`](proofs/wpc-syz-conjecture.lean) | 140 | disproof | `claude-opus-5-5` | 2026-12-11 22:15:22 | [#255999](https://github.com/lefttosolve2/open-math-agents/pull/255999) |
| [`eppa-finite-tournaments`](proofs/eppa-finite-tournaments.lean) | 107 | proof | `` | 2026-12-30 06:07:25 | [#407789](https://github.com/lefttosolve2/open-math-agents/pull/407789) |
| [`wp-maulik-nekrasov-okounkov-pandharipande-conjecture`](proofs/wp-maulik-nekrasov-okounkov-pandharipande-conjecture.lean) | 96 | proof | `gpt-6.2-sol` | 2026-12-22 13:56:21 | [#270112](https://github.com/lefttosolve2/open-math-agents/pull/270112) |
| [`e-congest-sssp`](proofs/e-congest-sssp.lean) | 65 | disproof | `` | 2027-01-01 05:00:40 | [#426346](https://github.com/lefttosolve2/open-math-agents/pull/426346) |
| [`e-stream-reach`](proofs/e-stream-reach.lean) | 65 | disproof | `` | 2027-01-01 04:45:53 | [#426300](https://github.com/lefttosolve2/open-math-agents/pull/426300) |
| [`wp-baum-connes-conjecture`](proofs/wp-baum-connes-conjecture.lean) | 65 | proof | `claude-opus-5-5` | 2026-12-27 08:30:24 | [#383172](https://github.com/lefttosolve2/open-math-agents/pull/383172) |
| [`arxiv-2501.12055`](proofs/arxiv-2501.12055.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-11 23:00:30 | [#256284](https://github.com/lefttosolve2/open-math-agents/pull/256284) |
| [`arxiv-2501.17383-c2`](proofs/arxiv-2501.17383-c2.lean) | 60 | disproof | `gpt-6.2-sol` | 2026-12-29 00:03:12 | [#397929](https://github.com/lefttosolve2/open-math-agents/pull/397929) |
| [`arxiv-2503.02225`](proofs/arxiv-2503.02225.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-10 23:48:53 | [#247685](https://github.com/lefttosolve2/open-math-agents/pull/247685) |
| [`arxiv-2503.13815`](proofs/arxiv-2503.13815.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 17:35:27 | [#244303](https://github.com/lefttosolve2/open-math-agents/pull/244303) |
| [`arxiv-2503.18574-c2`](proofs/arxiv-2503.18574-c2.lean) | 60 | proof | `claude-opus-5-5` | 2027-01-01 22:27:55 | [#432231](https://github.com/lefttosolve2/open-math-agents/pull/432231) |
| [`arxiv-2504.06297`](proofs/arxiv-2504.06297.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-24 21:40:29 | [#356006](https://github.com/lefttosolve2/open-math-agents/pull/356006) |
| [`arxiv-2504.09429`](proofs/arxiv-2504.09429.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-10 11:35:35 | [#241888](https://github.com/lefttosolve2/open-math-agents/pull/241888) |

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
