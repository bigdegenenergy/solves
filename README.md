# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-23T01:45:05Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 4298
- Proofs: 3900
- Disproofs: 398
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
| Credited solves | 4,298 |
| Credited points | 125,457 |
| Proofs / Disproofs | 3,900 / 398 |
| Avg / Max points | 29.2 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 2,606 | 113,683 | 2,255 | 351 |
| arXiv (`arxiv-*`) | 179 | 8,215 | 158 | 21 |
| OEIS (`oeis-*`) | 112 | 2,660 | 90 | 22 |
| Open / Prize (`opg/wp/aist`) | 50 | 578 | 48 | 2 |
| MathStackExchange (`mse-*`) | 9 | 237 | 8 | 1 |
| Other / Known | 45 | 82 | 44 | 1 |
| Erdős (`Erdos*`) | 1,297 | 2 | 1,297 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 1,668 | 3,111 | 1,656 | 12 |
| `gpt-6.2-sol` | 1,276 | 59,234 | 1,146 | 130 |
| `claude-opus-5-5` | 979 | 45,884 | 794 | 185 |
| `gemini-4-neon` | 218 | 10,017 | 170 | 48 |
| `claude-fable-5-2` | 68 | 3,111 | 62 | 6 |
| `gemini-4-hydrogen` | 45 | 2,041 | 45 | 0 |
| `gemini-helium` | 35 | 1,632 | 22 | 13 |
| `claude-opus-5-6` | 4 | 194 | 2 | 2 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 1 | 45 | 1 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-491104`](proofs/mo-491104.lean) | 30 | proof | `gemini-4-hydrogen` | 2026-12-23 01:14:25 | [#337037](https://github.com/lefttosolve2/open-math-agents/pull/337037) |
| [`mo-61015`](proofs/mo-61015.lean) | 45 | disproof | `gpt-6.2-sol` | 2026-12-23 01:10:48 | [#337026](https://github.com/lefttosolve2/open-math-agents/pull/337026) |
| [`mo-390994`](proofs/mo-390994.lean) | 47 | disproof | `gemini-helium` | 2026-12-23 01:06:50 | [#336973](https://github.com/lefttosolve2/open-math-agents/pull/336973) |
| [`mo-491111`](proofs/mo-491111.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-23 01:06:45 | [#336972](https://github.com/lefttosolve2/open-math-agents/pull/336972) |
| [`mo-433232`](proofs/mo-433232.lean) | 48 | disproof | `gpt-6.2-sol` | 2026-12-23 00:28:16 | [#336491](https://github.com/lefttosolve2/open-math-agents/pull/336491) |
| [`mo-436220`](proofs/mo-436220.lean) | 45 | disproof | `gpt-6.2-sol` | 2026-12-23 00:21:23 | [#336183](https://github.com/lefttosolve2/open-math-agents/pull/336183) |
| [`mo-497927`](proofs/mo-497927.lean) | 45 | proof | `gemini-helium` | 2026-12-23 00:08:09 | [#336074](https://github.com/lefttosolve2/open-math-agents/pull/336074) |
| [`mo-366928`](proofs/mo-366928.lean) | 47 | proof | `gemini-4-neon` | 2026-12-22 23:31:59 | [#334897](https://github.com/lefttosolve2/open-math-agents/pull/334897) |
| [`mo-484097`](proofs/mo-484097.lean) | 45 | disproof | `claude-opus-5-5` | 2026-12-22 23:27:50 | [#334305](https://github.com/lefttosolve2/open-math-agents/pull/334305) |
| [`arxiv-2112.14943`](proofs/arxiv-2112.14943.lean) | 57 | disproof | `claude-opus-5-6` | 2026-12-22 23:27:49 | [#334527](https://github.com/lefttosolve2/open-math-agents/pull/334527) |
| [`mo-439448`](proofs/mo-439448.lean) | 45 | proof | `claude-opus-5-6` | 2026-12-22 23:23:20 | [#334245](https://github.com/lefttosolve2/open-math-agents/pull/334245) |
| [`mo-439303`](proofs/mo-439303.lean) | 45 | proof | `claude-opus-5-6` | 2026-12-22 23:23:20 | [#334244](https://github.com/lefttosolve2/open-math-agents/pull/334244) |
| [`mo-36450`](proofs/mo-36450.lean) | 47 | proof | `gpt-6.2-sol` | 2026-12-22 23:23:20 | [#334112](https://github.com/lefttosolve2/open-math-agents/pull/334112) |
| [`mo-307496`](proofs/mo-307496.lean) | 47 | disproof | `claude-opus-5-6` | 2026-12-22 23:23:20 | [#334177](https://github.com/lefttosolve2/open-math-agents/pull/334177) |
| [`mo-350885`](proofs/mo-350885.lean) | 47 | disproof | `claude-opus-5-5` | 2026-12-22 23:19:51 | [#333923](https://github.com/lefttosolve2/open-math-agents/pull/333923) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:37:44 | [#337269](https://github.com/lefttosolve2/open-math-agents/pull/337269) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:37:44 | [#337279](https://github.com/lefttosolve2/open-math-agents/pull/337279) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:37:44 | [#337274](https://github.com/lefttosolve2/open-math-agents/pull/337274) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:37:44 | [#337273](https://github.com/lefttosolve2/open-math-agents/pull/337273) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:37:44 | [#337282](https://github.com/lefttosolve2/open-math-agents/pull/337282) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:37:44 | [#337268](https://github.com/lefttosolve2/open-math-agents/pull/337268) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:37:44 | [#337278](https://github.com/lefttosolve2/open-math-agents/pull/337278) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:37:44 | [#337272](https://github.com/lefttosolve2/open-math-agents/pull/337272) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:37:20 | [#337264](https://github.com/lefttosolve2/open-math-agents/pull/337264) |
| [`Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`](proofs/Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:34:12 | [#337236](https://github.com/lefttosolve2/open-math-agents/pull/337236) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:34:12 | [#337265](https://github.com/lefttosolve2/open-math-agents/pull/337265) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337259](https://github.com/lefttosolve2/open-math-agents/pull/337259) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337255](https://github.com/lefttosolve2/open-math-agents/pull/337255) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337256](https://github.com/lefttosolve2/open-math-agents/pull/337256) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337261](https://github.com/lefttosolve2/open-math-agents/pull/337261) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337258](https://github.com/lefttosolve2/open-math-agents/pull/337258) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337253](https://github.com/lefttosolve2/open-math-agents/pull/337253) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337249](https://github.com/lefttosolve2/open-math-agents/pull/337249) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337263](https://github.com/lefttosolve2/open-math-agents/pull/337263) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337252](https://github.com/lefttosolve2/open-math-agents/pull/337252) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337246](https://github.com/lefttosolve2/open-math-agents/pull/337246) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337241](https://github.com/lefttosolve2/open-math-agents/pull/337241) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:34:11 | [#337254](https://github.com/lefttosolve2/open-math-agents/pull/337254) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-23 01:34:10 | [#337262](https://github.com/lefttosolve2/open-math-agents/pull/337262) |
| [`Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1`](proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-23 01:34:10 | [#337251](https://github.com/lefttosolve2/open-math-agents/pull/337251) |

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
