# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-23T20:45:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 4869
- Proofs: 4470
- Disproofs: 399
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
| Credited solves | 4,869 |
| Credited points | 129,262 |
| Proofs / Disproofs | 4,470 / 399 |
| Avg / Max points | 26.5 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 2,759 | 117,416 | 2,407 | 352 |
| arXiv (`arxiv-*`) | 196 | 8,215 | 175 | 21 |
| OEIS (`oeis-*`) | 127 | 2,689 | 105 | 22 |
| Open / Prize (`opg/wp/aist`) | 68 | 578 | 66 | 2 |
| MathStackExchange (`mse-*`) | 26 | 278 | 25 | 1 |
| Other / Known | 176 | 82 | 175 | 1 |
| Erdős (`Erdos*`) | 1,517 | 4 | 1,517 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 2,156 | 3,121 | 2,144 | 12 |
| `gpt-6.2-sol` | 1,324 | 61,437 | 1,194 | 130 |
| `claude-opus-5-5` | 985 | 46,162 | 800 | 185 |
| `gemini-4-neon` | 221 | 10,157 | 173 | 48 |
| `claude-fable-5-2` | 68 | 3,111 | 62 | 6 |
| `gemini-4-hydrogen` | 59 | 2,683 | 58 | 1 |
| `gemini-helium` | 46 | 2,135 | 33 | 13 |
| `claude-opus-5-6` | 5 | 223 | 3 | 2 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 1 | 45 | 1 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-384617`](proofs/mo-384617.lean) | 45 | disproof | `gemini-4-hydrogen` | 2026-12-23 18:12:28 | [#344135](https://github.com/lefttosolve2/open-math-agents/pull/344135) |
| [`mo-143126`](proofs/mo-143126.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-23 14:54:40 | [#343210](https://github.com/lefttosolve2/open-math-agents/pull/343210) |
| [`mo-51906`](proofs/mo-51906.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-23 14:28:47 | [#342544](https://github.com/lefttosolve2/open-math-agents/pull/342544) |
| [`mo-484138`](proofs/mo-484138.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-23 14:28:47 | [#342550](https://github.com/lefttosolve2/open-math-agents/pull/342550) |
| [`mo-267820`](proofs/mo-267820.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-23 13:48:28 | [#342723](https://github.com/lefttosolve2/open-math-agents/pull/342723) |
| [`mo-477553`](proofs/mo-477553.lean) | 48 | proof | `gemini-4-neon` | 2026-12-23 13:40:39 | [#342545](https://github.com/lefttosolve2/open-math-agents/pull/342545) |
| [`mo-397661`](proofs/mo-397661.lean) | 45 | proof | `gemini-helium` | 2026-12-23 13:35:28 | [#342574](https://github.com/lefttosolve2/open-math-agents/pull/342574) |
| [`mo-515429`](proofs/mo-515429.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-23 13:35:24 | [#342549](https://github.com/lefttosolve2/open-math-agents/pull/342549) |
| [`mo-418979`](proofs/mo-418979.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-23 13:31:37 | [#342552](https://github.com/lefttosolve2/open-math-agents/pull/342552) |
| [`mo-56728`](proofs/mo-56728.lean) | 48 | proof | `gpt-6.2-sol` | 2026-12-23 13:19:45 | [#342428](https://github.com/lefttosolve2/open-math-agents/pull/342428) |
| [`mo-77612`](proofs/mo-77612.lean) | 45 | proof | `gemini-4-hydrogen` | 2026-12-23 09:49:13 | [#340683](https://github.com/lefttosolve2/open-math-agents/pull/340683) |
| [`mo-430042`](proofs/mo-430042.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-23 09:45:51 | [#340591](https://github.com/lefttosolve2/open-math-agents/pull/340591) |
| [`mo-323327`](proofs/mo-323327.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-23 09:45:48 | [#340588](https://github.com/lefttosolve2/open-math-agents/pull/340588) |
| [`mo-177921`](proofs/mo-177921.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-23 09:45:48 | [#340680](https://github.com/lefttosolve2/open-math-agents/pull/340680) |
| [`mo-338103`](proofs/mo-338103.lean) | 45 | proof | `gemini-helium` | 2026-12-23 09:45:47 | [#340589](https://github.com/lefttosolve2/open-math-agents/pull/340589) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-23 20:40:52 | [#344785](https://github.com/lefttosolve2/open-math-agents/pull/344785) |
| [`Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1`](proofs/Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:40:52 | [#344750](https://github.com/lefttosolve2/open-math-agents/pull/344750) |
| [`mo-516513.R2.H1.R3.H2`](proofs/mo-516513.R2.H1.R3.H2.lean) | 0 | proof | `` | 2026-12-23 20:40:50 | [#344854](https://github.com/lefttosolve2/open-math-agents/pull/344854) |
| [`mo-509986.R1.H2.R1.H1.R1.H3.R1.H1`](proofs/mo-509986.R1.H2.R1.H1.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:40:49 | [#344877](https://github.com/lefttosolve2/open-math-agents/pull/344877) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:40:49 | [#344768](https://github.com/lefttosolve2/open-math-agents/pull/344768) |
| [`mo-509986.R1.H2.R1.H1.R1.H3.R1.H3`](proofs/mo-509986.R1.H2.R1.H1.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-23 20:40:48 | [#344885](https://github.com/lefttosolve2/open-math-agents/pull/344885) |
| [`Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H2`](proofs/Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-23 20:40:48 | [#344868](https://github.com/lefttosolve2/open-math-agents/pull/344868) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H3`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-23 20:37:13 | [#344760](https://github.com/lefttosolve2/open-math-agents/pull/344760) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-23 20:37:11 | [#344772](https://github.com/lefttosolve2/open-math-agents/pull/344772) |
| [`mo-490792.R3.H1`](proofs/mo-490792.R3.H1.lean) | 0 | proof | `` | 2026-12-23 20:37:09 | [#344823](https://github.com/lefttosolve2/open-math-agents/pull/344823) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H4.lean) | 0 | proof | `` | 2026-12-23 20:37:09 | [#344765](https://github.com/lefttosolve2/open-math-agents/pull/344765) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 20:37:09 | [#344757](https://github.com/lefttosolve2/open-math-agents/pull/344757) |
| [`Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1`](proofs/Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:37:09 | [#344755](https://github.com/lefttosolve2/open-math-agents/pull/344755) |
| [`arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1`](proofs/arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:37:08 | [#344793](https://github.com/lefttosolve2/open-math-agents/pull/344793) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:37:08 | [#344780](https://github.com/lefttosolve2/open-math-agents/pull/344780) |
| [`Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H1.R1.H2`](proofs/Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 20:33:30 | [#344699](https://github.com/lefttosolve2/open-math-agents/pull/344699) |
| [`Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H1`](proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:33:29 | [#344722](https://github.com/lefttosolve2/open-math-agents/pull/344722) |
| [`Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H1.R1.H1`](proofs/Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:33:28 | [#344694](https://github.com/lefttosolve2/open-math-agents/pull/344694) |
| [`mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1`](proofs/mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:33:27 | [#344730](https://github.com/lefttosolve2/open-math-agents/pull/344730) |
| [`Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H1.R1.H3`](proofs/Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-23 20:33:26 | [#344705](https://github.com/lefttosolve2/open-math-agents/pull/344705) |
| [`mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2`](proofs/mse-1464339.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-23 20:33:25 | [#344732](https://github.com/lefttosolve2/open-math-agents/pull/344732) |
| [`mo-509986.R1.H2.R1.H1.R1.H1`](proofs/mo-509986.R1.H2.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-23 20:16:43 | [#344679](https://github.com/lefttosolve2/open-math-agents/pull/344679) |
| [`Erdos402.erdos_402.R2.H2.R2.H1`](proofs/Erdos402.erdos_402.R2.H2.R2.H1.lean) | 0 | proof | `` | 2026-12-23 20:16:41 | [#344665](https://github.com/lefttosolve2/open-math-agents/pull/344665) |
| [`Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H2`](proofs/Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 20:16:41 | [#344675](https://github.com/lefttosolve2/open-math-agents/pull/344675) |
| [`Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H2`](proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 19:54:32 | [#344601](https://github.com/lefttosolve2/open-math-agents/pull/344601) |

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
