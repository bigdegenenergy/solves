# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-21T08:45:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 3523
- Proofs: 3205
- Disproofs: 318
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
| Credited solves | 3,523 |
| Credited points | 112,310 |
| Proofs / Disproofs | 3,205 / 318 |
| Avg / Max points | 31.9 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 2,310 | 100,702 | 2,038 | 272 |
| arXiv (`arxiv-*`) | 176 | 8,148 | 156 | 20 |
| OEIS (`oeis-*`) | 112 | 2,660 | 90 | 22 |
| Open / Prize (`opg/wp/aist`) | 49 | 482 | 47 | 2 |
| MathStackExchange (`mse-*`) | 9 | 237 | 8 | 1 |
| Other / Known | 41 | 79 | 40 | 1 |
| Erdős (`Erdos*`) | 826 | 2 | 826 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 1,176 | 3,033 | 1,164 | 12 |
| `gpt-6.2-sol` | 1,167 | 54,115 | 1,047 | 120 |
| `claude-opus-5-5` | 869 | 40,896 | 738 | 131 |
| `gemini-4-neon` | 211 | 9,691 | 164 | 47 |
| `claude-fable-5-2` | 68 | 3,111 | 62 | 6 |
| `gemini-4-hydrogen` | 29 | 1,323 | 29 | 0 |
| `gemini-4-carbon` | 3 | 141 | 1 | 2 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-396440`](proofs/mo-396440.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:16:03 | [#318471](https://github.com/lefttosolve2/open-math-agents/pull/318471) |
| [`mo-379742`](proofs/mo-379742.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 07:09:02 | [#318412](https://github.com/lefttosolve2/open-math-agents/pull/318412) |
| [`mo-46346`](proofs/mo-46346.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:09:01 | [#318465](https://github.com/lefttosolve2/open-math-agents/pull/318465) |
| [`mo-314295`](proofs/mo-314295.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:09:01 | [#318407](https://github.com/lefttosolve2/open-math-agents/pull/318407) |
| [`mo-286864`](proofs/mo-286864.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:09:00 | [#318403](https://github.com/lefttosolve2/open-math-agents/pull/318403) |
| [`mo-275739`](proofs/mo-275739.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:08:58 | [#318406](https://github.com/lefttosolve2/open-math-agents/pull/318406) |
| [`mo-295318`](proofs/mo-295318.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-21 06:59:26 | [#318405](https://github.com/lefttosolve2/open-math-agents/pull/318405) |
| [`mo-319082`](proofs/mo-319082.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 06:31:52 | [#318224](https://github.com/lefttosolve2/open-math-agents/pull/318224) |
| [`mo-298826`](proofs/mo-298826.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 06:20:41 | [#318145](https://github.com/lefttosolve2/open-math-agents/pull/318145) |
| [`mo-285374`](proofs/mo-285374.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 06:13:56 | [#318110](https://github.com/lefttosolve2/open-math-agents/pull/318110) |
| [`mo-215054`](proofs/mo-215054.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 06:13:56 | [#318088](https://github.com/lefttosolve2/open-math-agents/pull/318088) |
| [`mo-133154`](proofs/mo-133154.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-21 05:32:38 | [#317857](https://github.com/lefttosolve2/open-math-agents/pull/317857) |
| [`mo-58945`](proofs/mo-58945.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-21 05:32:36 | [#317843](https://github.com/lefttosolve2/open-math-agents/pull/317843) |
| [`mo-196437`](proofs/mo-196437.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 05:32:21 | [#317859](https://github.com/lefttosolve2/open-math-agents/pull/317859) |
| [`mo-334783`](proofs/mo-334783.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-21 05:28:04 | [#317885](https://github.com/lefttosolve2/open-math-agents/pull/317885) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-21 08:38:50 | [#318943](https://github.com/lefttosolve2/open-math-agents/pull/318943) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-21 08:33:17 | [#318959](https://github.com/lefttosolve2/open-math-agents/pull/318959) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H4`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H4.lean) | 0 | proof | `` | 2026-12-21 08:32:48 | [#318945](https://github.com/lefttosolve2/open-math-agents/pull/318945) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-21 08:28:33 | [#318926](https://github.com/lefttosolve2/open-math-agents/pull/318926) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-21 08:28:32 | [#318932](https://github.com/lefttosolve2/open-math-agents/pull/318932) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-21 08:28:32 | [#318929](https://github.com/lefttosolve2/open-math-agents/pull/318929) |
| [`Erdos687.erdos_687.variants.fgkmt.R2.H4`](proofs/Erdos687.erdos_687.variants.fgkmt.R2.H4.lean) | 0 | proof | `` | 2026-12-21 07:28:24 | [#318596](https://github.com/lefttosolve2/open-math-agents/pull/318596) |
| [`Erdos687.erdos_687.variants.fgkmt.R2.H2`](proofs/Erdos687.erdos_687.variants.fgkmt.R2.H2.lean) | 0 | proof | `` | 2026-12-21 07:28:24 | [#318570](https://github.com/lefttosolve2/open-math-agents/pull/318570) |
| [`Erdos687.erdos_687.variants.fgkmt.R2.H1`](proofs/Erdos687.erdos_687.variants.fgkmt.R2.H1.lean) | 0 | proof | `` | 2026-12-21 07:24:25 | [#318555](https://github.com/lefttosolve2/open-math-agents/pull/318555) |
| [`mo-396440`](proofs/mo-396440.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:16:03 | [#318471](https://github.com/lefttosolve2/open-math-agents/pull/318471) |
| [`mo-379742`](proofs/mo-379742.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 07:09:02 | [#318412](https://github.com/lefttosolve2/open-math-agents/pull/318412) |
| [`mo-46346`](proofs/mo-46346.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:09:01 | [#318465](https://github.com/lefttosolve2/open-math-agents/pull/318465) |
| [`mo-314295`](proofs/mo-314295.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:09:01 | [#318407](https://github.com/lefttosolve2/open-math-agents/pull/318407) |
| [`mo-286864`](proofs/mo-286864.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:09:00 | [#318403](https://github.com/lefttosolve2/open-math-agents/pull/318403) |
| [`mo-275739`](proofs/mo-275739.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-21 07:08:58 | [#318406](https://github.com/lefttosolve2/open-math-agents/pull/318406) |
| [`mo-295318`](proofs/mo-295318.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-21 06:59:26 | [#318405](https://github.com/lefttosolve2/open-math-agents/pull/318405) |
| [`mo-319082`](proofs/mo-319082.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 06:31:52 | [#318224](https://github.com/lefttosolve2/open-math-agents/pull/318224) |
| [`mo-298826`](proofs/mo-298826.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 06:20:41 | [#318145](https://github.com/lefttosolve2/open-math-agents/pull/318145) |
| [`mo-285374`](proofs/mo-285374.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 06:13:56 | [#318110](https://github.com/lefttosolve2/open-math-agents/pull/318110) |
| [`mo-215054`](proofs/mo-215054.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-21 06:13:56 | [#318088](https://github.com/lefttosolve2/open-math-agents/pull/318088) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-21 06:05:50 | [#318043](https://github.com/lefttosolve2/open-math-agents/pull/318043) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-21 06:05:49 | [#318048](https://github.com/lefttosolve2/open-math-agents/pull/318048) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-21 06:05:49 | [#318055](https://github.com/lefttosolve2/open-math-agents/pull/318055) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-21 06:05:46 | [#318047](https://github.com/lefttosolve2/open-math-agents/pull/318047) |
| [`mo-133154`](proofs/mo-133154.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-21 05:32:38 | [#317857](https://github.com/lefttosolve2/open-math-agents/pull/317857) |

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
