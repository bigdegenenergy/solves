# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-22T21:00:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 3993
- Proofs: 3610
- Disproofs: 383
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
| Credited solves | 3,993 |
| Credited points | 122,494 |
| Proofs / Disproofs | 3,610 / 383 |
| Avg / Max points | 30.7 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 2,535 | 110,777 | 2,198 | 337 |
| arXiv (`arxiv-*`) | 178 | 8,158 | 158 | 20 |
| OEIS (`oeis-*`) | 112 | 2,660 | 90 | 22 |
| Open / Prize (`opg/wp/aist`) | 50 | 578 | 48 | 2 |
| MathStackExchange (`mse-*`) | 9 | 237 | 8 | 1 |
| Other / Known | 43 | 82 | 42 | 1 |
| Erdős (`Erdos*`) | 1,066 | 2 | 1,066 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 1,427 | 3,107 | 1,415 | 12 |
| `gpt-6.2-sol` | 1,241 | 57,608 | 1,117 | 124 |
| `claude-opus-5-5` | 976 | 45,747 | 793 | 183 |
| `gemini-4-neon` | 214 | 9,831 | 167 | 47 |
| `claude-fable-5-2` | 68 | 3,111 | 62 | 6 |
| `gemini-4-hydrogen` | 41 | 1,872 | 41 | 0 |
| `gemini-helium` | 23 | 1,077 | 14 | 9 |
| `gemini-4-carbon` | 3 | 141 | 1 | 2 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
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
| [`mo-269876`](proofs/mo-269876.lean) | 47 | proof | `gemini-helium` | 2026-12-22 20:20:06 | [#330794](https://github.com/lefttosolve2/open-math-agents/pull/330794) |
| [`mo-501997`](proofs/mo-501997.lean) | 45 | proof | `gemini-helium` | 2026-12-22 20:19:35 | [#330755](https://github.com/lefttosolve2/open-math-agents/pull/330755) |
| [`mo-226380`](proofs/mo-226380.lean) | 47 | disproof | `gemini-helium` | 2026-12-22 20:16:05 | [#330719](https://github.com/lefttosolve2/open-math-agents/pull/330719) |
| [`mo-182939`](proofs/mo-182939.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-22 20:16:04 | [#330720](https://github.com/lefttosolve2/open-math-agents/pull/330720) |
| [`mo-345357`](proofs/mo-345357.lean) | 45 | disproof | `gemini-helium` | 2026-12-22 20:04:20 | [#330524](https://github.com/lefttosolve2/open-math-agents/pull/330524) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:24 | [#331171](https://github.com/lefttosolve2/open-math-agents/pull/331171) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:24 | [#331168](https://github.com/lefttosolve2/open-math-agents/pull/331168) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:24 | [#331192](https://github.com/lefttosolve2/open-math-agents/pull/331192) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:24 | [#331195](https://github.com/lefttosolve2/open-math-agents/pull/331195) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331191](https://github.com/lefttosolve2/open-math-agents/pull/331191) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331197](https://github.com/lefttosolve2/open-math-agents/pull/331197) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331156](https://github.com/lefttosolve2/open-math-agents/pull/331156) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H4.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331166](https://github.com/lefttosolve2/open-math-agents/pull/331166) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H4.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331170](https://github.com/lefttosolve2/open-math-agents/pull/331170) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331162](https://github.com/lefttosolve2/open-math-agents/pull/331162) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331164](https://github.com/lefttosolve2/open-math-agents/pull/331164) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331163](https://github.com/lefttosolve2/open-math-agents/pull/331163) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331161](https://github.com/lefttosolve2/open-math-agents/pull/331161) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331185](https://github.com/lefttosolve2/open-math-agents/pull/331185) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331198](https://github.com/lefttosolve2/open-math-agents/pull/331198) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331189](https://github.com/lefttosolve2/open-math-agents/pull/331189) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331193](https://github.com/lefttosolve2/open-math-agents/pull/331193) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331183](https://github.com/lefttosolve2/open-math-agents/pull/331183) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:23 | [#331159](https://github.com/lefttosolve2/open-math-agents/pull/331159) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H4.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:22 | [#331165](https://github.com/lefttosolve2/open-math-agents/pull/331165) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:22 | [#331154](https://github.com/lefttosolve2/open-math-agents/pull/331154) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-22 20:54:22 | [#331190](https://github.com/lefttosolve2/open-math-agents/pull/331190) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:22 | [#331186](https://github.com/lefttosolve2/open-math-agents/pull/331186) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:22 | [#331172](https://github.com/lefttosolve2/open-math-agents/pull/331172) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-22 20:54:22 | [#331160](https://github.com/lefttosolve2/open-math-agents/pull/331160) |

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
