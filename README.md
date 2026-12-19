# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-19T22:45:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 3066
- Proofs: 2784
- Disproofs: 282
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
| Credited solves | 3,066 |
| Credited points | 103,882 |
| Proofs / Disproofs | 2,784 / 282 |
| Avg / Max points | 33.9 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 2,109 | 92,564 | 1,873 | 236 |
| arXiv (`arxiv-*`) | 173 | 8,092 | 153 | 20 |
| OEIS (`oeis-*`) | 90 | 2,539 | 68 | 22 |
| Open / Prize (`opg/wp/aist`) | 42 | 426 | 40 | 2 |
| MathStackExchange (`mse-*`) | 6 | 202 | 5 | 1 |
| Other / Known | 11 | 59 | 10 | 1 |
| Erdős (`Erdos*`) | 635 | 0 | 635 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `gpt-6.2-sol` | 1,142 | 52,950 | 1,023 | 119 |
| `unknown` | 894 | 2,742 | 883 | 11 |
| `claude-opus-5-5` | 726 | 34,250 | 629 | 97 |
| `gemini-4-neon` | 210 | 9,644 | 163 | 47 |
| `claude-fable-5-2` | 66 | 3,019 | 60 | 6 |
| `gemini-4-hydrogen` | 25 | 1,136 | 25 | 0 |
| `gemini-4-carbon` | 3 | 141 | 1 | 2 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-198314`](proofs/mo-198314.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-19 22:36:03 | [#307534](https://github.com/lefttosolve2/open-math-agents/pull/307534) |
| [`mo-164903`](proofs/mo-164903.lean) | 48 | disproof | `claude-opus-5-5` | 2026-12-19 22:05:42 | [#307457](https://github.com/lefttosolve2/open-math-agents/pull/307457) |
| [`mo-511854`](proofs/mo-511854.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-19 21:26:16 | [#307364](https://github.com/lefttosolve2/open-math-agents/pull/307364) |
| [`mo-426437`](proofs/mo-426437.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-19 21:21:00 | [#307339](https://github.com/lefttosolve2/open-math-agents/pull/307339) |
| [`mo-426476`](proofs/mo-426476.lean) | 32 | proof | `claude-opus-5-5` | 2026-12-19 19:11:10 | [#307292](https://github.com/lefttosolve2/open-math-agents/pull/307292) |
| [`mo-413074`](proofs/mo-413074.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-19 19:11:10 | [#307212](https://github.com/lefttosolve2/open-math-agents/pull/307212) |
| [`mo-403999`](proofs/mo-403999.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-19 19:11:10 | [#307183](https://github.com/lefttosolve2/open-math-agents/pull/307183) |
| [`mo-426091`](proofs/mo-426091.lean) | 48 | disproof | `claude-opus-5-5` | 2026-12-19 18:54:38 | [#307211](https://github.com/lefttosolve2/open-math-agents/pull/307211) |
| [`mo-303779`](proofs/mo-303779.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-19 14:53:19 | [#306802](https://github.com/lefttosolve2/open-math-agents/pull/306802) |
| [`mo-386051`](proofs/mo-386051.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-19 09:44:23 | [#306354](https://github.com/lefttosolve2/open-math-agents/pull/306354) |
| [`mo-408708`](proofs/mo-408708.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-19 09:06:06 | [#306291](https://github.com/lefttosolve2/open-math-agents/pull/306291) |
| [`mo-347189`](proofs/mo-347189.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-19 09:06:06 | [#306237](https://github.com/lefttosolve2/open-math-agents/pull/306237) |
| [`mo-310397`](proofs/mo-310397.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-19 09:06:06 | [#306284](https://github.com/lefttosolve2/open-math-agents/pull/306284) |
| [`arxiv-2204.10300`](proofs/arxiv-2204.10300.lean) | 57 | proof | `claude-opus-5-5` | 2026-12-19 09:06:06 | [#306304](https://github.com/lefttosolve2/open-math-agents/pull/306304) |
| [`arxiv-2302.10044`](proofs/arxiv-2302.10044.lean) | 59 | proof | `claude-opus-5-5` | 2026-12-19 08:44:54 | [#304134](https://github.com/lefttosolve2/open-math-agents/pull/304134) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-19 22:40:18 | [#307547](https://github.com/lefttosolve2/open-math-agents/pull/307547) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-19 22:40:18 | [#307553](https://github.com/lefttosolve2/open-math-agents/pull/307553) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-19 22:40:18 | [#307548](https://github.com/lefttosolve2/open-math-agents/pull/307548) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-19 22:40:18 | [#307555](https://github.com/lefttosolve2/open-math-agents/pull/307555) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-19 22:40:18 | [#307554](https://github.com/lefttosolve2/open-math-agents/pull/307554) |
| [`mo-198314`](proofs/mo-198314.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-19 22:36:03 | [#307534](https://github.com/lefttosolve2/open-math-agents/pull/307534) |
| [`Erdos19.erdos_19.R3.H1`](proofs/Erdos19.erdos_19.R3.H1.lean) | 0 | proof | `` | 2026-12-19 22:31:16 | [#307526](https://github.com/lefttosolve2/open-math-agents/pull/307526) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-19 22:31:16 | [#307498](https://github.com/lefttosolve2/open-math-agents/pull/307498) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-19 22:31:16 | [#307497](https://github.com/lefttosolve2/open-math-agents/pull/307497) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-19 22:31:16 | [#307499](https://github.com/lefttosolve2/open-math-agents/pull/307499) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-19 22:30:56 | [#307496](https://github.com/lefttosolve2/open-math-agents/pull/307496) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-19 22:12:34 | [#307470](https://github.com/lefttosolve2/open-math-agents/pull/307470) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-19 22:12:34 | [#307468](https://github.com/lefttosolve2/open-math-agents/pull/307468) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-19 22:12:34 | [#307466](https://github.com/lefttosolve2/open-math-agents/pull/307466) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-19 22:10:39 | [#307471](https://github.com/lefttosolve2/open-math-agents/pull/307471) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-19 22:09:02 | [#307463](https://github.com/lefttosolve2/open-math-agents/pull/307463) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-19 22:08:59 | [#307472](https://github.com/lefttosolve2/open-math-agents/pull/307472) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-19 22:08:59 | [#307465](https://github.com/lefttosolve2/open-math-agents/pull/307465) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-19 22:08:45 | [#307464](https://github.com/lefttosolve2/open-math-agents/pull/307464) |
| [`mo-164903`](proofs/mo-164903.lean) | 48 | disproof | `claude-opus-5-5` | 2026-12-19 22:05:42 | [#307457](https://github.com/lefttosolve2/open-math-agents/pull/307457) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-19 22:05:42 | [#307392](https://github.com/lefttosolve2/open-math-agents/pull/307392) |
| [`mo-364707.R1.H1`](proofs/mo-364707.R1.H1.lean) | 0 | proof | `` | 2026-12-19 21:58:03 | [#307436](https://github.com/lefttosolve2/open-math-agents/pull/307436) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-19 21:33:51 | [#307391](https://github.com/lefttosolve2/open-math-agents/pull/307391) |
| [`mo-511854`](proofs/mo-511854.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-19 21:26:16 | [#307364](https://github.com/lefttosolve2/open-math-agents/pull/307364) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-19 21:26:16 | [#303982](https://github.com/lefttosolve2/open-math-agents/pull/303982) |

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
