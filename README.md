# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-31T10:15:05Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 13998
- Proofs: 13552
- Disproofs: 446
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
| Credited solves | 13,998 |
| Credited points | 145,965 |
| Proofs / Disproofs | 13,552 / 446 |
| Avg / Max points | 10.4 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 4,191 | 128,468 | 3,802 | 389 |
| arXiv (`arxiv-*`) | 373 | 11,506 | 348 | 25 |
| OEIS (`oeis-*`) | 195 | 4,069 | 169 | 26 |
| Open / Prize (`opg/wp/aist`) | 301 | 697 | 299 | 2 |
| Other / Known | 5,760 | 672 | 5,759 | 1 |
| MathStackExchange (`mse-*`) | 249 | 510 | 246 | 3 |
| Erdős (`Erdos*`) | 2,929 | 43 | 2,929 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 10,933 | 4,122 | 10,919 | 14 |
| `gpt-6.2-sol` | 1,468 | 68,352 | 1,325 | 143 |
| `claude-opus-5-5` | 1,148 | 52,855 | 942 | 206 |
| `gemini-4-neon` | 227 | 10,442 | 178 | 49 |
| `gemini-4-hydrogen` | 75 | 3,423 | 71 | 4 |
| `claude-fable-5-2` | 70 | 3,203 | 63 | 7 |
| `gemini-helium` | 62 | 2,880 | 46 | 16 |
| `claude-opus-5-6` | 9 | 410 | 4 | 5 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 2 | 90 | 2 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-72801-c2`](proofs/mo-72801-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 09:32:36 | [#420492](https://github.com/lefttosolve2/open-math-agents/pull/420492) |
| [`mo-92112-c2`](proofs/mo-92112-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:43:25 | [#420376](https://github.com/lefttosolve2/open-math-agents/pull/420376) |
| [`mo-160530-c2`](proofs/mo-160530-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:28:43 | [#420330](https://github.com/lefttosolve2/open-math-agents/pull/420330) |
| [`mo-66478-c2`](proofs/mo-66478-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420312](https://github.com/lefttosolve2/open-math-agents/pull/420312) |
| [`mo-365299-c2`](proofs/mo-365299-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420321](https://github.com/lefttosolve2/open-math-agents/pull/420321) |
| [`mo-356417-c2`](proofs/mo-356417-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420310](https://github.com/lefttosolve2/open-math-agents/pull/420310) |
| [`mo-285782-c2`](proofs/mo-285782-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420308](https://github.com/lefttosolve2/open-math-agents/pull/420308) |
| [`mo-263535-c2`](proofs/mo-263535-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420320](https://github.com/lefttosolve2/open-math-agents/pull/420320) |
| [`mo-187396-c2`](proofs/mo-187396-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420315](https://github.com/lefttosolve2/open-math-agents/pull/420315) |
| [`mo-117562-c2`](proofs/mo-117562-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420327](https://github.com/lefttosolve2/open-math-agents/pull/420327) |
| [`arxiv-2506.21383-c2`](proofs/arxiv-2506.21383-c2.lean) | 60 | disproof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420314](https://github.com/lefttosolve2/open-math-agents/pull/420314) |
| [`mo-98330-c2`](proofs/mo-98330-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:02 | [#420311](https://github.com/lefttosolve2/open-math-agents/pull/420311) |
| [`mo-379135-c2`](proofs/mo-379135-c2.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-31 08:25:02 | [#420316](https://github.com/lefttosolve2/open-math-agents/pull/420316) |
| [`mo-277808-c2`](proofs/mo-277808-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 08:25:02 | [#420328](https://github.com/lefttosolve2/open-math-agents/pull/420328) |
| [`oeis-a282655-c2`](proofs/oeis-a282655-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 06:26:59 | [#419970](https://github.com/lefttosolve2/open-math-agents/pull/419970) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`hadwiger-s-conjecture-for-t-7-p-0114.R1.H2.R1.H2`](proofs/hadwiger-s-conjecture-for-t-7-p-0114.R1.H2.R1.H2.lean) | 0 | proof | `` | 2026-12-31 10:07:00 | [#420583](https://github.com/lefttosolve2/open-math-agents/pull/420583) |
| [`segment-number-three-nontrivial-knots.R1.H1.R1.H2`](proofs/segment-number-three-nontrivial-knots.R1.H1.R1.H2.lean) | 0 | proof | `` | 2026-12-31 09:50:40 | [#420550](https://github.com/lefttosolve2/open-math-agents/pull/420550) |
| [`hadwiger-s-conjecture-for-t-7-p-0114.R1.H2.R1.H3`](proofs/hadwiger-s-conjecture-for-t-7-p-0114.R1.H2.R1.H3.lean) | 0 | proof | `` | 2026-12-31 09:50:34 | [#420547](https://github.com/lefttosolve2/open-math-agents/pull/420547) |
| [`mo-72801-c2`](proofs/mo-72801-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 09:32:36 | [#420492](https://github.com/lefttosolve2/open-math-agents/pull/420492) |
| [`mo-391321.R1.H2`](proofs/mo-391321.R1.H2.lean) | 0 | proof | `` | 2026-12-31 09:26:05 | [#420479](https://github.com/lefttosolve2/open-math-agents/pull/420479) |
| [`mo-402428.R1.H1`](proofs/mo-402428.R1.H1.lean) | 0 | proof | `` | 2026-12-31 09:16:06 | [#420442](https://github.com/lefttosolve2/open-math-agents/pull/420442) |
| [`segment-number-three-nontrivial-knots.R1.H2`](proofs/segment-number-three-nontrivial-knots.R1.H2.lean) | 0 | proof | `` | 2026-12-31 09:12:53 | [#420445](https://github.com/lefttosolve2/open-math-agents/pull/420445) |
| [`segment-number-three-nontrivial-knots.R1.H1.R1.H3.R1.H1`](proofs/segment-number-three-nontrivial-knots.R1.H1.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-31 08:43:26 | [#420359](https://github.com/lefttosolve2/open-math-agents/pull/420359) |
| [`mo-92112-c2`](proofs/mo-92112-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:43:25 | [#420376](https://github.com/lefttosolve2/open-math-agents/pull/420376) |
| [`mo-160530-c2`](proofs/mo-160530-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:28:43 | [#420330](https://github.com/lefttosolve2/open-math-agents/pull/420330) |
| [`WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H3.R1.H1`](proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-31 08:25:06 | [#311254](https://github.com/lefttosolve2/open-math-agents/pull/311254) |
| [`mo-66478-c2`](proofs/mo-66478-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420312](https://github.com/lefttosolve2/open-math-agents/pull/420312) |
| [`mo-365299-c2`](proofs/mo-365299-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420321](https://github.com/lefttosolve2/open-math-agents/pull/420321) |
| [`mo-356417-c2`](proofs/mo-356417-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420310](https://github.com/lefttosolve2/open-math-agents/pull/420310) |
| [`mo-285782-c2`](proofs/mo-285782-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420308](https://github.com/lefttosolve2/open-math-agents/pull/420308) |
| [`mo-263535-c2`](proofs/mo-263535-c2.lean) | 45 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420320](https://github.com/lefttosolve2/open-math-agents/pull/420320) |
| [`mo-187396-c2`](proofs/mo-187396-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420315](https://github.com/lefttosolve2/open-math-agents/pull/420315) |
| [`mo-117562-c2`](proofs/mo-117562-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420327](https://github.com/lefttosolve2/open-math-agents/pull/420327) |
| [`arxiv-2506.21383-c2`](proofs/arxiv-2506.21383-c2.lean) | 60 | disproof | `claude-opus-5-5` | 2026-12-31 08:25:03 | [#420314](https://github.com/lefttosolve2/open-math-agents/pull/420314) |
| [`mo-98330-c2`](proofs/mo-98330-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 08:25:02 | [#420311](https://github.com/lefttosolve2/open-math-agents/pull/420311) |
| [`mo-379135-c2`](proofs/mo-379135-c2.lean) | 45 | proof | `gpt-6.2-sol` | 2026-12-31 08:25:02 | [#420316](https://github.com/lefttosolve2/open-math-agents/pull/420316) |
| [`mo-277808-c2`](proofs/mo-277808-c2.lean) | 47 | proof | `claude-opus-5-5` | 2026-12-31 08:25:02 | [#420328](https://github.com/lefttosolve2/open-math-agents/pull/420328) |
| [`oeis-a282655-c2`](proofs/oeis-a282655-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 06:26:59 | [#419970](https://github.com/lefttosolve2/open-math-agents/pull/419970) |
| [`oeis-a282654-c2`](proofs/oeis-a282654-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 06:26:59 | [#419972](https://github.com/lefttosolve2/open-math-agents/pull/419972) |
| [`oeis-a282653-c2`](proofs/oeis-a282653-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 06:23:35 | [#419969](https://github.com/lefttosolve2/open-math-agents/pull/419969) |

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
