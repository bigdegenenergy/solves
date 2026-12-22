# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-22T21:30:03Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 4045
- Proofs: 3660
- Disproofs: 385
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
| Credited solves | 4,045 |
| Credited points | 122,726 |
| Proofs / Disproofs | 3,660 / 385 |
| Avg / Max points | 30.3 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 2,540 | 111,009 | 2,201 | 339 |
| arXiv (`arxiv-*`) | 178 | 8,158 | 158 | 20 |
| OEIS (`oeis-*`) | 112 | 2,660 | 90 | 22 |
| Open / Prize (`opg/wp/aist`) | 50 | 578 | 48 | 2 |
| MathStackExchange (`mse-*`) | 9 | 237 | 8 | 1 |
| Other / Known | 43 | 82 | 42 | 1 |
| Erdős (`Erdos*`) | 1,113 | 2 | 1,113 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 1,474 | 3,107 | 1,462 | 12 |
| `gpt-6.2-sol` | 1,242 | 57,656 | 1,117 | 125 |
| `claude-opus-5-5` | 976 | 45,747 | 793 | 183 |
| `gemini-4-neon` | 215 | 9,876 | 168 | 47 |
| `claude-fable-5-2` | 68 | 3,111 | 62 | 6 |
| `gemini-4-hydrogen` | 43 | 1,964 | 43 | 0 |
| `gemini-helium` | 24 | 1,124 | 14 | 10 |
| `gemini-4-carbon` | 3 | 141 | 1 | 2 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-177441`](proofs/mo-177441.lean) | 45 | proof | `gemini-4-hydrogen` | 2026-12-22 21:15:03 | [#331421](https://github.com/lefttosolve2/open-math-agents/pull/331421) |
| [`mo-364941`](proofs/mo-364941.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-22 21:15:02 | [#331406](https://github.com/lefttosolve2/open-math-agents/pull/331406) |
| [`mo-196088`](proofs/mo-196088.lean) | 48 | disproof | `gpt-6.2-sol` | 2026-12-22 21:11:16 | [#331350](https://github.com/lefttosolve2/open-math-agents/pull/331350) |
| [`mo-424684`](proofs/mo-424684.lean) | 45 | proof | `gemini-4-neon` | 2026-12-22 21:11:15 | [#331343](https://github.com/lefttosolve2/open-math-agents/pull/331343) |
| [`mo-474505`](proofs/mo-474505.lean) | 47 | disproof | `gemini-helium` | 2026-12-22 21:07:44 | [#331300](https://github.com/lefttosolve2/open-math-agents/pull/331300) |
| [`mo-378654`](proofs/mo-378654.lean) | 45 | disproof | `gemini-helium` | 2026-12-22 20:47:42 | [#331060](https://github.com/lefttosolve2/open-math-agents/pull/331060) |
| [`mo-139806`](proofs/mo-139806.lean) | 47 | disproof | `gemini-helium` | 2026-12-22 20:47:42 | [#331043](https://github.com/lefttosolve2/open-math-agents/pull/331043) |
| [`mo-397638`](proofs/mo-397638.lean) | 45 | disproof | `gpt-6.2-sol` | 2026-12-22 20:31:56 | [#330951](https://github.com/lefttosolve2/open-math-agents/pull/330951) |
| [`mo-261461`](proofs/mo-261461.lean) | 47 | disproof | `gemini-helium` | 2026-12-22 20:31:56 | [#330924](https://github.com/lefttosolve2/open-math-agents/pull/330924) |
| [`mo-240323`](proofs/mo-240323.lean) | 47 | proof | `gemini-helium` | 2026-12-22 20:24:21 | [#330817](https://github.com/lefttosolve2/open-math-agents/pull/330817) |
| [`mo-370198`](proofs/mo-370198.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-22 20:24:17 | [#330811](https://github.com/lefttosolve2/open-math-agents/pull/330811) |
| [`mo-450856`](proofs/mo-450856.lean) | 45 | disproof | `gpt-6.2-sol` | 2026-12-22 20:20:11 | [#330770](https://github.com/lefttosolve2/open-math-agents/pull/330770) |
| [`mo-381910`](proofs/mo-381910.lean) | 45 | proof | `gemini-4-hydrogen` | 2026-12-22 20:20:10 | [#330775](https://github.com/lefttosolve2/open-math-agents/pull/330775) |
| [`mo-70757`](proofs/mo-70757.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-22 20:20:07 | [#330774](https://github.com/lefttosolve2/open-math-agents/pull/330774) |
| [`mo-154628`](proofs/mo-154628.lean) | 45 | proof | `gemini-4-hydrogen` | 2026-12-22 20:20:07 | [#330757](https://github.com/lefttosolve2/open-math-agents/pull/330757) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:23:30 | [#331468](https://github.com/lefttosolve2/open-math-agents/pull/331468) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-22 21:23:30 | [#331474](https://github.com/lefttosolve2/open-math-agents/pull/331474) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:23:29 | [#331473](https://github.com/lefttosolve2/open-math-agents/pull/331473) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:23:29 | [#331467](https://github.com/lefttosolve2/open-math-agents/pull/331467) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:23:29 | [#331469](https://github.com/lefttosolve2/open-math-agents/pull/331469) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H4.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-22 21:23:29 | [#331475](https://github.com/lefttosolve2/open-math-agents/pull/331475) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:23:28 | [#331471](https://github.com/lefttosolve2/open-math-agents/pull/331471) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:23:28 | [#331472](https://github.com/lefttosolve2/open-math-agents/pull/331472) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H4.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:23:28 | [#331465](https://github.com/lefttosolve2/open-math-agents/pull/331465) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:23:28 | [#331466](https://github.com/lefttosolve2/open-math-agents/pull/331466) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:23:28 | [#331463](https://github.com/lefttosolve2/open-math-agents/pull/331463) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:23:28 | [#331462](https://github.com/lefttosolve2/open-math-agents/pull/331462) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:22:54 | [#331456](https://github.com/lefttosolve2/open-math-agents/pull/331456) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:18:51 | [#331447](https://github.com/lefttosolve2/open-math-agents/pull/331447) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:18:50 | [#331430](https://github.com/lefttosolve2/open-math-agents/pull/331430) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:18:50 | [#331434](https://github.com/lefttosolve2/open-math-agents/pull/331434) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:18:50 | [#331446](https://github.com/lefttosolve2/open-math-agents/pull/331446) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-22 21:18:50 | [#331464](https://github.com/lefttosolve2/open-math-agents/pull/331464) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:18:50 | [#331459](https://github.com/lefttosolve2/open-math-agents/pull/331459) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:18:49 | [#331438](https://github.com/lefttosolve2/open-math-agents/pull/331438) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:18:49 | [#331432](https://github.com/lefttosolve2/open-math-agents/pull/331432) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:18:49 | [#331431](https://github.com/lefttosolve2/open-math-agents/pull/331431) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:18:49 | [#331437](https://github.com/lefttosolve2/open-math-agents/pull/331437) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-22 21:18:49 | [#331455](https://github.com/lefttosolve2/open-math-agents/pull/331455) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H4.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-22 21:18:48 | [#331433](https://github.com/lefttosolve2/open-math-agents/pull/331433) |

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
