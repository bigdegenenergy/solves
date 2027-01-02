# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2027-01-02T06:45:04Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 14512
- Proofs: 14018
- Disproofs: 494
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
| Credited solves | 14,512 |
| Credited points | 164,456 |
| Proofs / Disproofs | 14,018 / 494 |
| Avg / Max points | 11.3 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 4,554 | 142,530 | 4,135 | 419 |
| arXiv (`arxiv-*`) | 391 | 12,409 | 360 | 31 |
| OEIS (`oeis-*`) | 286 | 6,594 | 251 | 35 |
| MathStackExchange (`mse-*`) | 264 | 1,079 | 260 | 4 |
| Other / Known | 5,782 | 1,041 | 5,779 | 3 |
| Open / Prize (`opg/wp/aist`) | 302 | 703 | 300 | 2 |
| Erdős (`Erdos*`) | 2,933 | 100 | 2,933 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 11,027 | 4,836 | 11,010 | 17 |
| `claude-opus-5-5` | 1,515 | 68,393 | 1,272 | 243 |
| `gpt-6.2-sol` | 1,502 | 69,735 | 1,356 | 146 |
| `gemini-4-neon` | 229 | 10,547 | 180 | 49 |
| `gemini-4-hydrogen` | 78 | 3,574 | 73 | 5 |
| `claude-fable-5-2` | 72 | 3,293 | 65 | 7 |
| `gemini-helium` | 70 | 3,257 | 50 | 20 |
| `claude-opus-5-6` | 13 | 543 | 8 | 5 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 2 | 90 | 2 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-368321-c3`](proofs/mo-368321-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 06:36:28 | [#435801](https://github.com/lefttosolve2/open-math-agents/pull/435801) |
| [`mo-312770-c3`](proofs/mo-312770-c3.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 06:36:28 | [#435810](https://github.com/lefttosolve2/open-math-agents/pull/435810) |
| [`mo-490973-c2`](proofs/mo-490973-c2.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 06:36:28 | [#435780](https://github.com/lefttosolve2/open-math-agents/pull/435780) |
| [`mo-260502-c3`](proofs/mo-260502-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 06:36:28 | [#435797](https://github.com/lefttosolve2/open-math-agents/pull/435797) |
| [`mo-261176-c2`](proofs/mo-261176-c2.lean) | 48 | disproof | `claude-opus-5-5` | 2027-01-02 06:36:27 | [#435813](https://github.com/lefttosolve2/open-math-agents/pull/435813) |
| [`mo-85570-c2`](proofs/mo-85570-c2.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 06:36:27 | [#435779](https://github.com/lefttosolve2/open-math-agents/pull/435779) |
| [`mo-404347-c2`](proofs/mo-404347-c2.lean) | 45 | proof | `gpt-6.2-sol` | 2027-01-02 06:36:26 | [#435794](https://github.com/lefttosolve2/open-math-agents/pull/435794) |
| [`oeis-a379817-c2`](proofs/oeis-a379817-c2.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 06:33:16 | [#435731](https://github.com/lefttosolve2/open-math-agents/pull/435731) |
| [`oeis-a179180-c2`](proofs/oeis-a179180-c2.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 06:33:15 | [#435728](https://github.com/lefttosolve2/open-math-agents/pull/435728) |
| [`oeis-a076092-c2`](proofs/oeis-a076092-c2.lean) | 32 | proof | `claude-opus-5-5` | 2027-01-02 06:29:54 | [#435695](https://github.com/lefttosolve2/open-math-agents/pull/435695) |
| [`mo-430934-c2`](proofs/mo-430934-c2.lean) | 45 | proof | `` | 2027-01-02 06:29:54 | [#435667](https://github.com/lefttosolve2/open-math-agents/pull/435667) |
| [`oeis-a142240-c2`](proofs/oeis-a142240-c2.lean) | 32 | proof | `gpt-6.2-sol` | 2027-01-02 06:29:54 | [#435698](https://github.com/lefttosolve2/open-math-agents/pull/435698) |
| [`oeis-a227183-c3`](proofs/oeis-a227183-c3.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 06:29:53 | [#435671](https://github.com/lefttosolve2/open-math-agents/pull/435671) |
| [`mo-425806-c3`](proofs/mo-425806-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 06:29:53 | [#435670](https://github.com/lefttosolve2/open-math-agents/pull/435670) |
| [`mo-507295-c2`](proofs/mo-507295-c2.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 06:29:53 | [#435694](https://github.com/lefttosolve2/open-math-agents/pull/435694) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`mo-368321-c3`](proofs/mo-368321-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 06:36:28 | [#435801](https://github.com/lefttosolve2/open-math-agents/pull/435801) |
| [`mo-312770-c3`](proofs/mo-312770-c3.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 06:36:28 | [#435810](https://github.com/lefttosolve2/open-math-agents/pull/435810) |
| [`mo-490973-c2`](proofs/mo-490973-c2.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 06:36:28 | [#435780](https://github.com/lefttosolve2/open-math-agents/pull/435780) |
| [`mo-260502-c3`](proofs/mo-260502-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 06:36:28 | [#435797](https://github.com/lefttosolve2/open-math-agents/pull/435797) |
| [`mo-261176-c2`](proofs/mo-261176-c2.lean) | 48 | disproof | `claude-opus-5-5` | 2027-01-02 06:36:27 | [#435813](https://github.com/lefttosolve2/open-math-agents/pull/435813) |
| [`mo-85570-c2`](proofs/mo-85570-c2.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 06:36:27 | [#435779](https://github.com/lefttosolve2/open-math-agents/pull/435779) |
| [`mo-404347-c2`](proofs/mo-404347-c2.lean) | 45 | proof | `gpt-6.2-sol` | 2027-01-02 06:36:26 | [#435794](https://github.com/lefttosolve2/open-math-agents/pull/435794) |
| [`oeis-a379817-c2`](proofs/oeis-a379817-c2.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 06:33:16 | [#435731](https://github.com/lefttosolve2/open-math-agents/pull/435731) |
| [`oeis-a179180-c2`](proofs/oeis-a179180-c2.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 06:33:15 | [#435728](https://github.com/lefttosolve2/open-math-agents/pull/435728) |
| [`oeis-a076092-c2`](proofs/oeis-a076092-c2.lean) | 32 | proof | `claude-opus-5-5` | 2027-01-02 06:29:54 | [#435695](https://github.com/lefttosolve2/open-math-agents/pull/435695) |
| [`mo-430934-c2`](proofs/mo-430934-c2.lean) | 45 | proof | `` | 2027-01-02 06:29:54 | [#435667](https://github.com/lefttosolve2/open-math-agents/pull/435667) |
| [`oeis-a142240-c2`](proofs/oeis-a142240-c2.lean) | 32 | proof | `gpt-6.2-sol` | 2027-01-02 06:29:54 | [#435698](https://github.com/lefttosolve2/open-math-agents/pull/435698) |
| [`oeis-a227183-c3`](proofs/oeis-a227183-c3.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 06:29:53 | [#435671](https://github.com/lefttosolve2/open-math-agents/pull/435671) |
| [`mo-425806-c3`](proofs/mo-425806-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 06:29:53 | [#435670](https://github.com/lefttosolve2/open-math-agents/pull/435670) |
| [`mo-507295-c2`](proofs/mo-507295-c2.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 06:29:53 | [#435694](https://github.com/lefttosolve2/open-math-agents/pull/435694) |
| [`oeis-a006415-c2`](proofs/oeis-a006415-c2.lean) | 33 | proof | `claude-opus-5-5` | 2027-01-02 06:29:53 | [#435700](https://github.com/lefttosolve2/open-math-agents/pull/435700) |
| [`mse-903936-c2`](proofs/mse-903936-c2.lean) | 42 | proof | `gpt-6.2-sol` | 2027-01-02 06:29:53 | [#435682](https://github.com/lefttosolve2/open-math-agents/pull/435682) |
| [`mse-4781908-c2`](proofs/mse-4781908-c2.lean) | 28 | proof | `claude-opus-5-5` | 2027-01-02 06:29:53 | [#435686](https://github.com/lefttosolve2/open-math-agents/pull/435686) |
| [`mse-4238053-c2`](proofs/mse-4238053-c2.lean) | 41 | proof | `claude-opus-5-5` | 2027-01-02 06:29:52 | [#435669](https://github.com/lefttosolve2/open-math-agents/pull/435669) |
| [`mo-320744-c2`](proofs/mo-320744-c2.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 06:29:52 | [#435676](https://github.com/lefttosolve2/open-math-agents/pull/435676) |
| [`mo-103650-c2`](proofs/mo-103650-c2.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 06:29:52 | [#435692](https://github.com/lefttosolve2/open-math-agents/pull/435692) |
| [`mse-4325531-c2`](proofs/mse-4325531-c2.lean) | 36 | proof | `claude-opus-5-5` | 2027-01-02 06:29:52 | [#435689](https://github.com/lefttosolve2/open-math-agents/pull/435689) |
| [`mo-273262-c2`](proofs/mo-273262-c2.lean) | 47 | proof | `` | 2027-01-02 06:29:52 | [#435663](https://github.com/lefttosolve2/open-math-agents/pull/435663) |
| [`mse-3142145-c2`](proofs/mse-3142145-c2.lean) | 28 | proof | `claude-opus-5-5` | 2027-01-02 06:29:52 | [#435664](https://github.com/lefttosolve2/open-math-agents/pull/435664) |
| [`mo-449226-c2`](proofs/mo-449226-c2.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 06:29:52 | [#435673](https://github.com/lefttosolve2/open-math-agents/pull/435673) |

### Top 15 Highest-Point Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`wpc-bloch-kato-l-values`](proofs/wpc-bloch-kato-l-values.lean) | 146 | disproof | `gpt-6.2-sol` | 2026-12-10 11:27:52 | [#241778](https://github.com/lefttosolve2/open-math-agents/pull/241778) |
| [`wpc-homological-mirror-symmetry`](proofs/wpc-homological-mirror-symmetry.lean) | 140 | proof | `claude-opus-5-5` | 2026-12-09 04:07:50 | [#231299](https://github.com/lefttosolve2/open-math-agents/pull/231299) |
| [`wpc-syz-conjecture`](proofs/wpc-syz-conjecture.lean) | 140 | disproof | `claude-opus-5-5` | 2026-12-11 22:15:22 | [#255999](https://github.com/lefttosolve2/open-math-agents/pull/255999) |
| [`eppa-finite-tournaments`](proofs/eppa-finite-tournaments.lean) | 107 | proof | `` | 2026-12-30 06:07:25 | [#407789](https://github.com/lefttosolve2/open-math-agents/pull/407789) |
| [`wp-maulik-nekrasov-okounkov-pandharipande-conjecture`](proofs/wp-maulik-nekrasov-okounkov-pandharipande-conjecture.lean) | 96 | proof | `gpt-6.2-sol` | 2026-12-22 13:56:21 | [#270112](https://github.com/lefttosolve2/open-math-agents/pull/270112) |
| [`e-congest-sssp`](proofs/e-congest-sssp.lean) | 65 | disproof | `` | 2027-01-01 05:00:40 | [#426346](https://github.com/lefttosolve2/open-math-agents/pull/426346) |
| [`e-stream-reach`](proofs/e-stream-reach.lean) | 65 | disproof | `` | 2027-01-01 04:45:53 | [#426300](https://github.com/lefttosolve2/open-math-agents/pull/426300) |
| [`wp-baum-connes-conjecture`](proofs/wp-baum-connes-conjecture.lean) | 65 | proof | `claude-opus-5-5` | 2026-12-27 08:30:24 | [#383172](https://github.com/lefttosolve2/open-math-agents/pull/383172) |
| [`arxiv-2501.12055`](proofs/arxiv-2501.12055.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-11 23:00:30 | [#256284](https://github.com/lefttosolve2/open-math-agents/pull/256284) |
| [`arxiv-2501.17383-c2`](proofs/arxiv-2501.17383-c2.lean) | 60 | disproof | `gpt-6.2-sol` | 2026-12-29 00:03:12 | [#397929](https://github.com/lefttosolve2/open-math-agents/pull/397929) |
| [`arxiv-2503.02225`](proofs/arxiv-2503.02225.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-10 23:48:53 | [#247685](https://github.com/lefttosolve2/open-math-agents/pull/247685) |
| [`arxiv-2503.13815`](proofs/arxiv-2503.13815.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 17:35:27 | [#244303](https://github.com/lefttosolve2/open-math-agents/pull/244303) |
| [`arxiv-2503.18574-c2`](proofs/arxiv-2503.18574-c2.lean) | 60 | proof | `claude-opus-5-5` | 2027-01-01 22:27:55 | [#432231](https://github.com/lefttosolve2/open-math-agents/pull/432231) |
| [`arxiv-2504.06297`](proofs/arxiv-2504.06297.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-24 21:40:29 | [#356006](https://github.com/lefttosolve2/open-math-agents/pull/356006) |
| [`arxiv-2504.09429`](proofs/arxiv-2504.09429.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-10 11:35:35 | [#241888](https://github.com/lefttosolve2/open-math-agents/pull/241888) |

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
