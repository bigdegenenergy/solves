# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-17T01:00:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 2679
- Proofs: 2419
- Disproofs: 260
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
| Credited solves | 2,679 |
| Credited points | 98,498 |
| Proofs / Disproofs | 2,419 / 260 |
| Avg / Max points | 36.8 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 1,963 | 87,433 | 1,747 | 216 |
| arXiv (`arxiv-*`) | 169 | 7,858 | 150 | 19 |
| OEIS (`oeis-*`) | 89 | 2,520 | 68 | 21 |
| Open / Prize (`opg/wp/aist`) | 42 | 426 | 40 | 2 |
| MathStackExchange (`mse-*`) | 6 | 202 | 5 | 1 |
| Other / Known | 9 | 59 | 8 | 1 |
| Erdős (`Erdos*`) | 401 | 0 | 401 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `gpt-6.2-sol` | 1,123 | 52,057 | 1,004 | 119 |
| `claude-opus-5-5` | 638 | 30,084 | 563 | 75 |
| `unknown` | 620 | 2,711 | 609 | 11 |
| `gemini-4-neon` | 206 | 9,444 | 159 | 47 |
| `claude-fable-5-2` | 66 | 3,019 | 60 | 6 |
| `gemini-4-hydrogen` | 23 | 1,042 | 23 | 0 |
| `gemini-4-carbon` | 3 | 141 | 1 | 2 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-362524`](proofs/mo-362524.lean) | 45 | disproof | `claude-opus-5-5` | 2026-12-16 13:40:03 | [#293103](https://github.com/lefttosolve2/open-math-agents/pull/293103) |
| [`mo-68330`](proofs/mo-68330.lean) | 50 | disproof | `claude-opus-5-5` | 2026-12-16 10:19:03 | [#292755](https://github.com/lefttosolve2/open-math-agents/pull/292755) |
| [`mo-448123`](proofs/mo-448123.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-16 10:15:49 | [#292766](https://github.com/lefttosolve2/open-math-agents/pull/292766) |
| [`mo-322657`](proofs/mo-322657.lean) | 50 | proof | `claude-opus-5-5` | 2026-12-16 09:34:10 | [#292426](https://github.com/lefttosolve2/open-math-agents/pull/292426) |
| [`mo-199185`](proofs/mo-199185.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-16 09:34:08 | [#292447](https://github.com/lefttosolve2/open-math-agents/pull/292447) |
| [`mo-155179`](proofs/mo-155179.lean) | 48 | proof | `` | 2026-12-16 08:17:47 | [#292103](https://github.com/lefttosolve2/open-math-agents/pull/292103) |
| [`mo-289321`](proofs/mo-289321.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-16 07:38:53 | [#292065](https://github.com/lefttosolve2/open-math-agents/pull/292065) |
| [`mo-148622`](proofs/mo-148622.lean) | 50 | proof | `gpt-6.2-sol` | 2026-12-16 07:34:25 | [#292032](https://github.com/lefttosolve2/open-math-agents/pull/292032) |
| [`mo-107497`](proofs/mo-107497.lean) | 47 | proof | `gemini-4-hydrogen` | 2026-12-16 07:34:21 | [#292033](https://github.com/lefttosolve2/open-math-agents/pull/292033) |
| [`mo-56833`](proofs/mo-56833.lean) | 50 | disproof | `claude-opus-5-5` | 2026-12-16 07:12:26 | [#291904](https://github.com/lefttosolve2/open-math-agents/pull/291904) |
| [`mo-60205`](proofs/mo-60205.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-16 06:24:40 | [#291487](https://github.com/lefttosolve2/open-math-agents/pull/291487) |
| [`mo-265408`](proofs/mo-265408.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-16 06:24:40 | [#291435](https://github.com/lefttosolve2/open-math-agents/pull/291435) |
| [`mo-295199`](proofs/mo-295199.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-16 05:48:01 | [#291155](https://github.com/lefttosolve2/open-math-agents/pull/291155) |
| [`mo-127218`](proofs/mo-127218.lean) | 47 | proof | `gemini-4-neon` | 2026-12-16 05:32:26 | [#290083](https://github.com/lefttosolve2/open-math-agents/pull/290083) |
| [`mo-407382`](proofs/mo-407382.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-16 05:32:21 | [#291046](https://github.com/lefttosolve2/open-math-agents/pull/291046) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-17 00:48:40 | [#293844](https://github.com/lefttosolve2/open-math-agents/pull/293844) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-17 00:39:46 | [#293811](https://github.com/lefttosolve2/open-math-agents/pull/293811) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-17 00:38:50 | [#293842](https://github.com/lefttosolve2/open-math-agents/pull/293842) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-16 23:45:53 | [#293869](https://github.com/lefttosolve2/open-math-agents/pull/293869) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-16 23:45:49 | [#293867](https://github.com/lefttosolve2/open-math-agents/pull/293867) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-16 23:45:48 | [#293868](https://github.com/lefttosolve2/open-math-agents/pull/293868) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-16 23:27:48 | [#293625](https://github.com/lefttosolve2/open-math-agents/pull/293625) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-16 23:27:47 | [#293627](https://github.com/lefttosolve2/open-math-agents/pull/293627) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-16 23:27:45 | [#293623](https://github.com/lefttosolve2/open-math-agents/pull/293623) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-16 23:20:08 | [#293756](https://github.com/lefttosolve2/open-math-agents/pull/293756) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-16 23:20:08 | [#293754](https://github.com/lefttosolve2/open-math-agents/pull/293754) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-16 23:20:08 | [#293752](https://github.com/lefttosolve2/open-math-agents/pull/293752) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-16 23:20:08 | [#293753](https://github.com/lefttosolve2/open-math-agents/pull/293753) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-16 23:20:06 | [#293810](https://github.com/lefttosolve2/open-math-agents/pull/293810) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-16 23:20:05 | [#293762](https://github.com/lefttosolve2/open-math-agents/pull/293762) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H4`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H4.lean) | 0 | proof | `` | 2026-12-16 23:20:05 | [#293757](https://github.com/lefttosolve2/open-math-agents/pull/293757) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-16 23:17:24 | [#293760](https://github.com/lefttosolve2/open-math-agents/pull/293760) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-16 23:09:16 | [#293629](https://github.com/lefttosolve2/open-math-agents/pull/293629) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-16 23:09:12 | [#293621](https://github.com/lefttosolve2/open-math-agents/pull/293621) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-16 23:09:11 | [#293624](https://github.com/lefttosolve2/open-math-agents/pull/293624) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H3.lean) | 0 | proof | `` | 2026-12-16 23:09:11 | [#293628](https://github.com/lefttosolve2/open-math-agents/pull/293628) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-16 22:59:32 | [#293513](https://github.com/lefttosolve2/open-math-agents/pull/293513) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-16 22:59:32 | [#293510](https://github.com/lefttosolve2/open-math-agents/pull/293510) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-16 21:53:01 | [#293308](https://github.com/lefttosolve2/open-math-agents/pull/293308) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.lean) | 0 | proof | `` | 2026-12-16 21:52:59 | [#293318](https://github.com/lefttosolve2/open-math-agents/pull/293318) |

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
