# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-24T03:00:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 5296
- Proofs: 4888
- Disproofs: 408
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
| Credited solves | 5,296 |
| Credited points | 130,274 |
| Proofs / Disproofs | 4,888 / 408 |
| Avg / Max points | 24.6 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 2,871 | 118,403 | 2,510 | 361 |
| arXiv (`arxiv-*`) | 196 | 8,215 | 175 | 21 |
| OEIS (`oeis-*`) | 131 | 2,689 | 109 | 22 |
| Open / Prize (`opg/wp/aist`) | 124 | 603 | 122 | 2 |
| MathStackExchange (`mse-*`) | 82 | 278 | 81 | 1 |
| Other / Known | 334 | 82 | 333 | 1 |
| Erdős (`Erdos*`) | 1,558 | 4 | 1,558 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 2,562 | 3,146 | 2,550 | 12 |
| `gpt-6.2-sol` | 1,327 | 61,577 | 1,197 | 130 |
| `claude-opus-5-5` | 991 | 46,442 | 803 | 188 |
| `gemini-4-neon` | 221 | 10,157 | 173 | 48 |
| `claude-fable-5-2` | 68 | 3,111 | 62 | 6 |
| `gemini-4-hydrogen` | 62 | 2,824 | 60 | 2 |
| `gemini-helium` | 53 | 2,466 | 37 | 16 |
| `claude-opus-5-6` | 7 | 318 | 3 | 4 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 1 | 45 | 1 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-488016`](proofs/mo-488016.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-24 02:56:21 | [#348048](https://github.com/lefttosolve2/open-math-agents/pull/348048) |
| [`mo-461117`](proofs/mo-461117.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-24 02:56:21 | [#348105](https://github.com/lefttosolve2/open-math-agents/pull/348105) |
| [`mo-173668`](proofs/mo-173668.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-24 02:23:38 | [#347922](https://github.com/lefttosolve2/open-math-agents/pull/347922) |
| [`mo-284465`](proofs/mo-284465.lean) | 47 | disproof | `gemini-4-hydrogen` | 2026-12-24 02:23:36 | [#347923](https://github.com/lefttosolve2/open-math-agents/pull/347923) |
| [`mo-404206`](proofs/mo-404206.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-24 01:45:20 | [#347742](https://github.com/lefttosolve2/open-math-agents/pull/347742) |
| [`mo-153957`](proofs/mo-153957.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-24 01:45:19 | [#347741](https://github.com/lefttosolve2/open-math-agents/pull/347741) |
| [`mo-333226`](proofs/mo-333226.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-24 01:37:56 | [#347697](https://github.com/lefttosolve2/open-math-agents/pull/347697) |
| [`mo-310934`](proofs/mo-310934.lean) | 47 | proof | `gemini-helium` | 2026-12-24 00:43:26 | [#347404](https://github.com/lefttosolve2/open-math-agents/pull/347404) |
| [`mo-186013`](proofs/mo-186013.lean) | 48 | proof | `gemini-helium` | 2026-12-24 00:28:17 | [#347271](https://github.com/lefttosolve2/open-math-agents/pull/347271) |
| [`mo-182255`](proofs/mo-182255.lean) | 47 | disproof | `gemini-helium` | 2026-12-24 00:24:17 | [#347233](https://github.com/lefttosolve2/open-math-agents/pull/347233) |
| [`mo-369529`](proofs/mo-369529.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-24 00:16:34 | [#347045](https://github.com/lefttosolve2/open-math-agents/pull/347045) |
| [`mo-190954`](proofs/mo-190954.lean) | 47 | disproof | `claude-opus-5-6` | 2026-12-23 23:58:43 | [#336050](https://github.com/lefttosolve2/open-math-agents/pull/336050) |
| [`mo-196134`](proofs/mo-196134.lean) | 48 | disproof | `claude-opus-5-6` | 2026-12-23 23:58:43 | [#335571](https://github.com/lefttosolve2/open-math-agents/pull/335571) |
| [`opg-caccetta-haggkvist-conjecture.R2.H2.R1.H2.R1.H1`](proofs/opg-caccetta-haggkvist-conjecture.R2.H2.R1.H2.R1.H1.lean) | 14 | proof | `` | 2026-12-23 23:55:13 | [#334502](https://github.com/lefttosolve2/open-math-agents/pull/334502) |
| [`mo-69381`](proofs/mo-69381.lean) | 47 | disproof | `gemini-helium` | 2026-12-23 23:55:13 | [#330698](https://github.com/lefttosolve2/open-math-agents/pull/330698) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4`](proofs/Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H4.lean) | 0 | proof | `` | 2026-12-24 02:56:24 | [#348084](https://github.com/lefttosolve2/open-math-agents/pull/348084) |
| [`DensityHypothesis.guth_maynard_zero_density.R2.H2.R2.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1`](proofs/DensityHypothesis.guth_maynard_zero_density.R2.H2.R2.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-24 02:56:24 | [#348073](https://github.com/lefttosolve2/open-math-agents/pull/348073) |
| [`mo-488016`](proofs/mo-488016.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-24 02:56:21 | [#348048](https://github.com/lefttosolve2/open-math-agents/pull/348048) |
| [`mo-461117`](proofs/mo-461117.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-24 02:56:21 | [#348105](https://github.com/lefttosolve2/open-math-agents/pull/348105) |
| [`Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1`](proofs/Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-24 02:56:21 | [#348077](https://github.com/lefttosolve2/open-math-agents/pull/348077) |
| [`Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3`](proofs/Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-24 02:56:21 | [#348076](https://github.com/lefttosolve2/open-math-agents/pull/348076) |
| [`Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4`](proofs/Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H4.lean) | 0 | proof | `` | 2026-12-24 02:56:20 | [#348079](https://github.com/lefttosolve2/open-math-agents/pull/348079) |
| [`Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3`](proofs/Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-24 02:56:20 | [#348078](https://github.com/lefttosolve2/open-math-agents/pull/348078) |
| [`Green14.W_3_16.R2.H3.R3.H4.R1.H3`](proofs/Green14.W_3_16.R2.H3.R3.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-24 02:51:49 | [#348052](https://github.com/lefttosolve2/open-math-agents/pull/348052) |
| [`mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`](proofs/mse-1595838.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-24 02:51:48 | [#348036](https://github.com/lefttosolve2/open-math-agents/pull/348036) |
| [`Green14.W_3_16.R2.H3.R3.H4.R1.H1`](proofs/Green14.W_3_16.R2.H3.R3.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-24 02:51:48 | [#348047](https://github.com/lefttosolve2/open-math-agents/pull/348047) |
| [`Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2`](proofs/Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-24 02:47:08 | [#348018](https://github.com/lefttosolve2/open-math-agents/pull/348018) |
| [`Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1`](proofs/Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-24 02:47:07 | [#348013](https://github.com/lefttosolve2/open-math-agents/pull/348013) |
| [`Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2`](proofs/Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-24 02:47:06 | [#348014](https://github.com/lefttosolve2/open-math-agents/pull/348014) |
| [`Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3`](proofs/Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-24 02:47:05 | [#348004](https://github.com/lefttosolve2/open-math-agents/pull/348004) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H4`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H4.lean) | 0 | proof | `` | 2026-12-24 02:47:03 | [#348023](https://github.com/lefttosolve2/open-math-agents/pull/348023) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H2`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-24 02:47:03 | [#348022](https://github.com/lefttosolve2/open-math-agents/pull/348022) |
| [`Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H1`](proofs/Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-24 02:47:03 | [#348015](https://github.com/lefttosolve2/open-math-agents/pull/348015) |
| [`mo-497162.R1.H1`](proofs/mo-497162.R1.H1.lean) | 0 | proof | `` | 2026-12-24 02:42:33 | [#347994](https://github.com/lefttosolve2/open-math-agents/pull/347994) |
| [`Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3`](proofs/Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-24 02:42:32 | [#347999](https://github.com/lefttosolve2/open-math-agents/pull/347999) |
| [`mse-1159159.R1.H1`](proofs/mse-1159159.R1.H1.lean) | 0 | proof | `` | 2026-12-24 02:42:31 | [#347995](https://github.com/lefttosolve2/open-math-agents/pull/347995) |
| [`Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1`](proofs/Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-24 02:42:28 | [#348001](https://github.com/lefttosolve2/open-math-agents/pull/348001) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.lean) | 0 | proof | `` | 2026-12-24 02:42:28 | [#347987](https://github.com/lefttosolve2/open-math-agents/pull/347987) |
| [`Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4`](proofs/Green14.W_3_16.R1.H1.R2.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.lean) | 0 | proof | `` | 2026-12-24 02:42:28 | [#348000](https://github.com/lefttosolve2/open-math-agents/pull/348000) |
| [`Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H3`](proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-24 02:31:22 | [#347977](https://github.com/lefttosolve2/open-math-agents/pull/347977) |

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
