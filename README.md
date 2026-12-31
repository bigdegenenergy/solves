# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-31T22:15:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 14107
- Proofs: 13655
- Disproofs: 452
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
| Credited solves | 14,107 |
| Credited points | 148,314 |
| Proofs / Disproofs | 13,655 / 452 |
| Avg / Max points | 10.5 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 4,274 | 130,310 | 3,880 | 394 |
| arXiv (`arxiv-*`) | 374 | 11,565 | 348 | 26 |
| OEIS (`oeis-*`) | 208 | 4,398 | 182 | 26 |
| Other / Known | 5,772 | 791 | 5,771 | 1 |
| Open / Prize (`opg/wp/aist`) | 301 | 697 | 299 | 2 |
| MathStackExchange (`mse-*`) | 249 | 510 | 246 | 3 |
| Erdős (`Erdos*`) | 2,929 | 43 | 2,929 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 10,990 | 4,318 | 10,976 | 14 |
| `gpt-6.2-sol` | 1,474 | 68,616 | 1,331 | 143 |
| `claude-opus-5-5` | 1,184 | 54,274 | 976 | 208 |
| `gemini-4-neon` | 228 | 10,490 | 179 | 49 |
| `gemini-4-hydrogen` | 75 | 3,423 | 71 | 4 |
| `claude-fable-5-2` | 71 | 3,248 | 64 | 7 |
| `gemini-helium` | 70 | 3,257 | 50 | 20 |
| `claude-opus-5-6` | 9 | 410 | 4 | 5 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 2 | 90 | 2 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-359592-c2`](proofs/mo-359592-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 21:33:15 | [#423461](https://github.com/lefttosolve2/open-math-agents/pull/423461) |
| [`mo-129392-c2`](proofs/mo-129392-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 21:03:02 | [#423312](https://github.com/lefttosolve2/open-math-agents/pull/423312) |
| [`mo-270707-c2`](proofs/mo-270707-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 20:36:42 | [#423183](https://github.com/lefttosolve2/open-math-agents/pull/423183) |
| [`mo-244620-c2`](proofs/mo-244620-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 20:36:42 | [#423185](https://github.com/lefttosolve2/open-math-agents/pull/423185) |
| [`mo-384689-c2`](proofs/mo-384689-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 19:47:51 | [#422988](https://github.com/lefttosolve2/open-math-agents/pull/422988) |
| [`mo-286132-c2`](proofs/mo-286132-c2.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-31 19:44:39 | [#422974](https://github.com/lefttosolve2/open-math-agents/pull/422974) |
| [`mo-159999-c2`](proofs/mo-159999-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 19:14:04 | [#422779](https://github.com/lefttosolve2/open-math-agents/pull/422779) |
| [`mo-283228.R1.H2.R1.H2.R1.H2`](proofs/mo-283228.R1.H2.R1.H2.R1.H2.lean) | 5 | proof | `` | 2026-12-31 19:01:17 | [#422667](https://github.com/lefttosolve2/open-math-agents/pull/422667) |
| [`mo-283228.R1.H2.R1.H2.R1.H1`](proofs/mo-283228.R1.H2.R1.H2.R1.H1.lean) | 5 | proof | `` | 2026-12-31 18:54:23 | [#422663](https://github.com/lefttosolve2/open-math-agents/pull/422663) |
| [`mo-197950`](proofs/mo-197950.lean) | 45 | proof | `claude-fable-5-2` | 2026-12-31 18:49:45 | [#422654](https://github.com/lefttosolve2/open-math-agents/pull/422654) |
| [`oeis-a246919-c2`](proofs/oeis-a246919-c2.lean) | 24 | proof | `claude-opus-5-5` | 2026-12-31 18:47:27 | [#422643](https://github.com/lefttosolve2/open-math-agents/pull/422643) |
| [`oeis-a359859-c2`](proofs/oeis-a359859-c2.lean) | 30 | proof | `gpt-6.2-sol` | 2026-12-31 18:43:53 | [#422640](https://github.com/lefttosolve2/open-math-agents/pull/422640) |
| [`oeis-a206332-c2`](proofs/oeis-a206332-c2.lean) | 23 | proof | `claude-opus-5-5` | 2026-12-31 18:43:53 | [#422636](https://github.com/lefttosolve2/open-math-agents/pull/422636) |
| [`oeis-a395454-c2`](proofs/oeis-a395454-c2.lean) | 29 | proof | `claude-opus-5-5` | 2026-12-31 18:33:47 | [#422592](https://github.com/lefttosolve2/open-math-agents/pull/422592) |
| [`mo-283228.R1.H1`](proofs/mo-283228.R1.H1.lean) | 23 | proof | `` | 2026-12-31 18:33:47 | [#422596](https://github.com/lefttosolve2/open-math-agents/pull/422596) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-359592-c2`](proofs/mo-359592-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 21:33:15 | [#423461](https://github.com/lefttosolve2/open-math-agents/pull/423461) |
| [`mo-129392-c2`](proofs/mo-129392-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 21:03:02 | [#423312](https://github.com/lefttosolve2/open-math-agents/pull/423312) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H2.R1.H1`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-31 20:50:02 | [#423188](https://github.com/lefttosolve2/open-math-agents/pull/423188) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H2.R1.H3`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-31 20:46:47 | [#423190](https://github.com/lefttosolve2/open-math-agents/pull/423190) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H2.R1.H4`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H2.R1.H4.lean) | 0 | proof | `` | 2026-12-31 20:43:33 | [#423192](https://github.com/lefttosolve2/open-math-agents/pull/423192) |
| [`mo-270707-c2`](proofs/mo-270707-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 20:36:42 | [#423183](https://github.com/lefttosolve2/open-math-agents/pull/423183) |
| [`mo-244620-c2`](proofs/mo-244620-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 20:36:42 | [#423185](https://github.com/lefttosolve2/open-math-agents/pull/423185) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H4`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H4.lean) | 0 | proof | `` | 2026-12-31 20:30:10 | [#423126](https://github.com/lefttosolve2/open-math-agents/pull/423126) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H4.R1.H2`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-31 20:30:10 | [#423131](https://github.com/lefttosolve2/open-math-agents/pull/423131) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H4.R1.H1`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-31 20:30:09 | [#423130](https://github.com/lefttosolve2/open-math-agents/pull/423130) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H1`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-31 20:26:41 | [#423124](https://github.com/lefttosolve2/open-math-agents/pull/423124) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-31 20:26:39 | [#423113](https://github.com/lefttosolve2/open-math-agents/pull/423113) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.lean) | 0 | proof | `` | 2026-12-31 20:26:39 | [#423118](https://github.com/lefttosolve2/open-math-agents/pull/423118) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-31 20:26:39 | [#423114](https://github.com/lefttosolve2/open-math-agents/pull/423114) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-31 20:26:39 | [#423117](https://github.com/lefttosolve2/open-math-agents/pull/423117) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H3`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H3.R1.H3.lean) | 0 | proof | `` | 2026-12-31 20:26:39 | [#423125](https://github.com/lefttosolve2/open-math-agents/pull/423125) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H2.lean) | 0 | proof | `` | 2026-12-31 20:12:48 | [#423051](https://github.com/lefttosolve2/open-math-agents/pull/423051) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H1`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H4.R1.H1.lean) | 0 | proof | `` | 2026-12-31 20:12:48 | [#423047](https://github.com/lefttosolve2/open-math-agents/pull/423047) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-31 19:57:53 | [#422997](https://github.com/lefttosolve2/open-math-agents/pull/422997) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-31 19:57:52 | [#423000](https://github.com/lefttosolve2/open-math-agents/pull/423000) |
| [`mo-384689-c2`](proofs/mo-384689-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 19:47:51 | [#422988](https://github.com/lefttosolve2/open-math-agents/pull/422988) |
| [`mo-286132-c2`](proofs/mo-286132-c2.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-31 19:44:39 | [#422974](https://github.com/lefttosolve2/open-math-agents/pull/422974) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-31 19:41:30 | [#422926](https://github.com/lefttosolve2/open-math-agents/pull/422926) |
| [`mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1`](proofs/mo-196319.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-31 19:41:28 | [#422925](https://github.com/lefttosolve2/open-math-agents/pull/422925) |
| [`mo-159999-c2`](proofs/mo-159999-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 19:14:04 | [#422779](https://github.com/lefttosolve2/open-math-agents/pull/422779) |

### Top 15 Highest-Point Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`wpc-bloch-kato-l-values`](proofs/wpc-bloch-kato-l-values.lean) | 146 | disproof | `gpt-6.2-sol` | 2026-12-10 11:27:52 | [#241778](https://github.com/lefttosolve2/open-math-agents/pull/241778) |
| [`wpc-homological-mirror-symmetry`](proofs/wpc-homological-mirror-symmetry.lean) | 140 | proof | `claude-opus-5-5` | 2026-12-09 04:07:50 | [#231299](https://github.com/lefttosolve2/open-math-agents/pull/231299) |
| [`wpc-syz-conjecture`](proofs/wpc-syz-conjecture.lean) | 140 | disproof | `claude-opus-5-5` | 2026-12-11 22:15:22 | [#255999](https://github.com/lefttosolve2/open-math-agents/pull/255999) |
| [`eppa-finite-tournaments`](proofs/eppa-finite-tournaments.lean) | 107 | proof | `` | 2026-12-30 06:07:25 | [#407789](https://github.com/lefttosolve2/open-math-agents/pull/407789) |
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
