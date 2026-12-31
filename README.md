# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2026-12-31T04:45:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 13915
- Proofs: 13474
- Disproofs: 441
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
| Credited solves | 13,915 |
| Credited points | 143,938 |
| Proofs / Disproofs | 13,474 / 441 |
| Avg / Max points | 10.3 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 4,162 | 127,197 | 3,777 | 385 |
| arXiv (`arxiv-*`) | 372 | 11,446 | 348 | 24 |
| OEIS (`oeis-*`) | 162 | 3,373 | 136 | 26 |
| Open / Prize (`opg/wp/aist`) | 301 | 697 | 299 | 2 |
| Other / Known | 5,748 | 672 | 5,747 | 1 |
| MathStackExchange (`mse-*`) | 249 | 510 | 246 | 3 |
| Erdős (`Erdos*`) | 2,921 | 43 | 2,921 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 10,911 | 4,122 | 10,897 | 14 |
| `gpt-6.2-sol` | 1,463 | 68,201 | 1,320 | 143 |
| `claude-opus-5-5` | 1,092 | 50,979 | 891 | 201 |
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
| [`oeis-a071281-c2`](proofs/oeis-a071281-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 02:31:13 | [#419127](https://github.com/lefttosolve2/open-math-agents/pull/419127) |
| [`oeis-a071283-c2`](proofs/oeis-a071283-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 02:31:12 | [#419139](https://github.com/lefttosolve2/open-math-agents/pull/419139) |
| [`mo-147431-c2`](proofs/mo-147431-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 02:31:12 | [#419137](https://github.com/lefttosolve2/open-math-agents/pull/419137) |
| [`oeis-a071287-c2`](proofs/oeis-a071287-c2.lean) | 20 | proof | `gpt-6.2-sol` | 2026-12-31 02:28:05 | [#419129](https://github.com/lefttosolve2/open-math-agents/pull/419129) |
| [`oeis-a071285-c2`](proofs/oeis-a071285-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 02:28:05 | [#419123](https://github.com/lefttosolve2/open-math-agents/pull/419123) |
| [`oeis-a373163-c2`](proofs/oeis-a373163-c2.lean) | 29 | disproof | `claude-opus-5-5` | 2026-12-31 02:28:01 | [#419122](https://github.com/lefttosolve2/open-math-agents/pull/419122) |
| [`mo-81816-c2`](proofs/mo-81816-c2.lean) | 47 | disproof | `gpt-6.2-sol` | 2026-12-31 02:28:01 | [#419121](https://github.com/lefttosolve2/open-math-agents/pull/419121) |
| [`oeis-a059837-c2`](proofs/oeis-a059837-c2.lean) | 24 | proof | `claude-opus-5-5` | 2026-12-31 02:25:35 | [#419109](https://github.com/lefttosolve2/open-math-agents/pull/419109) |
| [`oeis-a282916-c2`](proofs/oeis-a282916-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 02:05:39 | [#418973](https://github.com/lefttosolve2/open-math-agents/pull/418973) |
| [`oeis-a282915-c2`](proofs/oeis-a282915-c2.lean) | 20 | proof | `gpt-6.2-sol` | 2026-12-31 02:05:39 | [#418972](https://github.com/lefttosolve2/open-math-agents/pull/418972) |
| [`mo-509920-c2`](proofs/mo-509920-c2.lean) | 31 | proof | `claude-opus-5-5` | 2026-12-31 02:02:34 | [#418959](https://github.com/lefttosolve2/open-math-agents/pull/418959) |
| [`oeis-a210377-c2`](proofs/oeis-a210377-c2.lean) | 24 | proof | `gpt-6.2-sol` | 2026-12-31 01:53:18 | [#418752](https://github.com/lefttosolve2/open-math-agents/pull/418752) |
| [`oeis-a210376-c2`](proofs/oeis-a210376-c2.lean) | 24 | proof | `gpt-6.2-sol` | 2026-12-31 01:53:17 | [#418753](https://github.com/lefttosolve2/open-math-agents/pull/418753) |
| [`mo-514660.R1.H4`](proofs/mo-514660.R1.H4.lean) | 11 | proof | `` | 2026-12-31 00:48:11 | [#418117](https://github.com/lefttosolve2/open-math-agents/pull/418117) |
| [`mo-514660.R1.H3`](proofs/mo-514660.R1.H3.lean) | 11 | proof | `` | 2026-12-30 23:48:35 | [#417713](https://github.com/lefttosolve2/open-math-agents/pull/417713) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-515349.R1.H1.R1.H1`](proofs/mo-515349.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-31 03:20:27 | [#419371](https://github.com/lefttosolve2/open-math-agents/pull/419371) |
| [`oeis-a071281-c2`](proofs/oeis-a071281-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 02:31:13 | [#419127](https://github.com/lefttosolve2/open-math-agents/pull/419127) |
| [`oeis-a071283-c2`](proofs/oeis-a071283-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 02:31:12 | [#419139](https://github.com/lefttosolve2/open-math-agents/pull/419139) |
| [`mo-147431-c2`](proofs/mo-147431-c2.lean) | 48 | proof | `claude-opus-5-5` | 2026-12-31 02:31:12 | [#419137](https://github.com/lefttosolve2/open-math-agents/pull/419137) |
| [`oeis-a071287-c2`](proofs/oeis-a071287-c2.lean) | 20 | proof | `gpt-6.2-sol` | 2026-12-31 02:28:05 | [#419129](https://github.com/lefttosolve2/open-math-agents/pull/419129) |
| [`oeis-a071285-c2`](proofs/oeis-a071285-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 02:28:05 | [#419123](https://github.com/lefttosolve2/open-math-agents/pull/419123) |
| [`oeis-a373163-c2`](proofs/oeis-a373163-c2.lean) | 29 | disproof | `claude-opus-5-5` | 2026-12-31 02:28:01 | [#419122](https://github.com/lefttosolve2/open-math-agents/pull/419122) |
| [`mo-81816-c2`](proofs/mo-81816-c2.lean) | 47 | disproof | `gpt-6.2-sol` | 2026-12-31 02:28:01 | [#419121](https://github.com/lefttosolve2/open-math-agents/pull/419121) |
| [`oeis-a059837-c2`](proofs/oeis-a059837-c2.lean) | 24 | proof | `claude-opus-5-5` | 2026-12-31 02:25:35 | [#419109](https://github.com/lefttosolve2/open-math-agents/pull/419109) |
| [`oeis-a282916-c2`](proofs/oeis-a282916-c2.lean) | 20 | proof | `claude-opus-5-5` | 2026-12-31 02:05:39 | [#418973](https://github.com/lefttosolve2/open-math-agents/pull/418973) |
| [`oeis-a282915-c2`](proofs/oeis-a282915-c2.lean) | 20 | proof | `gpt-6.2-sol` | 2026-12-31 02:05:39 | [#418972](https://github.com/lefttosolve2/open-math-agents/pull/418972) |
| [`mo-509920-c2`](proofs/mo-509920-c2.lean) | 31 | proof | `claude-opus-5-5` | 2026-12-31 02:02:34 | [#418959](https://github.com/lefttosolve2/open-math-agents/pull/418959) |
| [`oeis-a210377-c2`](proofs/oeis-a210377-c2.lean) | 24 | proof | `gpt-6.2-sol` | 2026-12-31 01:53:18 | [#418752](https://github.com/lefttosolve2/open-math-agents/pull/418752) |
| [`oeis-a210376-c2`](proofs/oeis-a210376-c2.lean) | 24 | proof | `gpt-6.2-sol` | 2026-12-31 01:53:17 | [#418753](https://github.com/lefttosolve2/open-math-agents/pull/418753) |
| [`mo-514660.R1.H4`](proofs/mo-514660.R1.H4.lean) | 11 | proof | `` | 2026-12-31 00:48:11 | [#418117](https://github.com/lefttosolve2/open-math-agents/pull/418117) |
| [`mo-514660.R1.H3`](proofs/mo-514660.R1.H3.lean) | 11 | proof | `` | 2026-12-30 23:48:35 | [#417713](https://github.com/lefttosolve2/open-math-agents/pull/417713) |
| [`mo-421790.R1.H2`](proofs/mo-421790.R1.H2.lean) | 0 | proof | `` | 2026-12-30 22:34:20 | [#417089](https://github.com/lefttosolve2/open-math-agents/pull/417089) |
| [`mo-297958-c2`](proofs/mo-297958-c2.lean) | 48 | disproof | `claude-opus-5-5` | 2026-12-30 22:01:34 | [#416807](https://github.com/lefttosolve2/open-math-agents/pull/416807) |
| [`helium-hartree-fock-ground-state-unique.R1.H2.R1.H3`](proofs/helium-hartree-fock-ground-state-unique.R1.H2.R1.H3.lean) | 10 | proof | `` | 2026-12-30 21:24:17 | [#416454](https://github.com/lefttosolve2/open-math-agents/pull/416454) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.lean) | 1 | proof | `` | 2026-12-30 21:24:17 | [#414964](https://github.com/lefttosolve2/open-math-agents/pull/414964) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.lean) | 0 | proof | `` | 2026-12-30 21:21:06 | [#412448](https://github.com/lefttosolve2/open-math-agents/pull/412448) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-30 21:21:03 | [#416398](https://github.com/lefttosolve2/open-math-agents/pull/416398) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-30 21:21:02 | [#416399](https://github.com/lefttosolve2/open-math-agents/pull/416399) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.lean) | 0 | proof | `` | 2026-12-30 21:21:02 | [#416397](https://github.com/lefttosolve2/open-math-agents/pull/416397) |
| [`RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H4.R1.H3.R1.H1`](proofs/RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.R1.H1.R1.H4.R1.H3.R1.H1.lean) | 0 | proof | `` | 2026-12-30 21:21:02 | [#416396](https://github.com/lefttosolve2/open-math-agents/pull/416396) |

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
