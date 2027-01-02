# Solves

Public archive of Lean 4 formal proofs, disproofs, and prize-tree reductions credited to [`bigdegenenergy`](https://github.com/bigdegenenergy) on [Left to Solve](https://lefttosolve.com).

The solver of record is the GitHub account that authored the merged pull request. This repo archives those files with checksums and metadata; it does not replace upstream credit. Proofs were drafted with AI assistance (recorded per entry in [index.json](index.json)) and checked in Lean 4 against upstream problem statements.

Machine verification establishes validity against the named [`OMAStatements`](https://github.com/lefttosolve2/open-math-agents/tree/main/statements) target only — it establishes neither peer review nor historical priority, nor that every upstream formal statement captures all intended hypotheses from the informal literature (readers should inspect the corresponding upstream statement file before citing a result as resolving an open mathematical problem, especially for formal disproofs).

- Source: `https://lefttosolve.com/api/solved` at `2027-01-02T14:30:05Z`
- Upstream: `https://github.com/lefttosolve2/open-math-agents`
- Problems: 14690
- Proofs: 14188
- Disproofs: 502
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
| Credited solves | 14,690 |
| Credited points | 171,911 |
| Proofs / Disproofs | 14,188 / 502 |
| Avg / Max points | 11.7 / 146 |

### By Problem Family

| Family | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| MathOverflow (`mo-*`) | 4,666 | 147,601 | 4,245 | 421 |
| arXiv (`arxiv-*`) | 405 | 13,211 | 371 | 34 |
| OEIS (`oeis-*`) | 333 | 8,014 | 295 | 38 |
| MathStackExchange (`mse-*`) | 268 | 1,241 | 264 | 4 |
| Other / Known | 5,782 | 1,041 | 5,779 | 3 |
| Open / Prize (`opg/wp/aist`) | 302 | 703 | 300 | 2 |
| Erdős (`Erdos*`) | 2,934 | 100 | 2,934 | 0 |

### By Model

| Model | Solves | Points | Proofs | Disproofs |
| --- | ---: | ---: | ---: | ---: |
| `unknown` | 11,049 | 5,683 | 11,031 | 18 |
| `claude-opus-5-5` | 1,656 | 74,228 | 1,407 | 249 |
| `gpt-6.2-sol` | 1,513 | 70,289 | 1,366 | 147 |
| `gemini-4-neon` | 229 | 10,547 | 180 | 49 |
| `gemini-4-hydrogen` | 78 | 3,574 | 73 | 5 |
| `claude-fable-5-2` | 73 | 3,340 | 66 | 7 |
| `gemini-helium` | 70 | 3,257 | 50 | 20 |
| `claude-opus-5-6` | 16 | 715 | 11 | 5 |
| `gemini-4-carbon` | 4 | 188 | 2 | 2 |
| `gpt-6.3-astra` | 2 | 90 | 2 | 0 |

### Latest 15 Standalone Solves (>0 pts)

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`oeis-a034950-c2`](proofs/oeis-a034950-c2.lean) | 33 | proof | `claude-opus-5-5` | 2027-01-02 14:23:00 | [#438302](https://github.com/lefttosolve2/open-math-agents/pull/438302) |
| [`oeis-a008865-c2`](proofs/oeis-a008865-c2.lean) | 27 | proof | `claude-opus-5-5` | 2027-01-02 14:22:49 | [#438300](https://github.com/lefttosolve2/open-math-agents/pull/438300) |
| [`oeis-a385156-c2`](proofs/oeis-a385156-c2.lean) | 30 | proof | `claude-opus-5-5` | 2027-01-02 14:21:24 | [#438299](https://github.com/lefttosolve2/open-math-agents/pull/438299) |
| [`oeis-a386314-c2`](proofs/oeis-a386314-c2.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438333](https://github.com/lefttosolve2/open-math-agents/pull/438333) |
| [`oeis-a005810-c2`](proofs/oeis-a005810-c2.lean) | 27 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438338](https://github.com/lefttosolve2/open-math-agents/pull/438338) |
| [`oeis-a387201-c2`](proofs/oeis-a387201-c2.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438335](https://github.com/lefttosolve2/open-math-agents/pull/438335) |
| [`mo-321900-c3`](proofs/mo-321900-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438313](https://github.com/lefttosolve2/open-math-agents/pull/438313) |
| [`mo-445087-c3`](proofs/mo-445087-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438314](https://github.com/lefttosolve2/open-math-agents/pull/438314) |
| [`oeis-a022292-c2`](proofs/oeis-a022292-c2.lean) | 33 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438308](https://github.com/lefttosolve2/open-math-agents/pull/438308) |
| [`oeis-a046057-c2`](proofs/oeis-a046057-c2.lean) | 53 | proof | `claude-opus-5-5` | 2027-01-02 14:07:55 | [#438306](https://github.com/lefttosolve2/open-math-agents/pull/438306) |
| [`arxiv-2106.03782-c2`](proofs/arxiv-2106.03782-c2.lean) | 57 | proof | `gpt-6.2-sol` | 2027-01-02 14:07:55 | [#438320](https://github.com/lefttosolve2/open-math-agents/pull/438320) |
| [`mo-237098-c2`](proofs/mo-237098-c2.lean) | 47 | proof | `gpt-6.2-sol` | 2027-01-02 14:07:54 | [#438315](https://github.com/lefttosolve2/open-math-agents/pull/438315) |
| [`oeis-a007508-c2`](proofs/oeis-a007508-c2.lean) | 57 | proof | `claude-opus-5-5` | 2027-01-02 13:53:12 | [#438268](https://github.com/lefttosolve2/open-math-agents/pull/438268) |
| [`mo-507706-c2`](proofs/mo-507706-c2.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 13:53:11 | [#438263](https://github.com/lefttosolve2/open-math-agents/pull/438263) |
| [`arxiv-2006.08171-c2`](proofs/arxiv-2006.08171-c2.lean) | 57 | proof | `claude-opus-5-5` | 2027-01-02 13:53:11 | [#438267](https://github.com/lefttosolve2/open-math-agents/pull/438267) |

### Latest 25 Credited Solves

| Problem | Pts | Polarity | Model | Merged | PR |
| --- | ---: | --- | --- | --- | --- |
| [`oeis-a034950-c2`](proofs/oeis-a034950-c2.lean) | 33 | proof | `claude-opus-5-5` | 2027-01-02 14:23:00 | [#438302](https://github.com/lefttosolve2/open-math-agents/pull/438302) |
| [`oeis-a008865-c2`](proofs/oeis-a008865-c2.lean) | 27 | proof | `claude-opus-5-5` | 2027-01-02 14:22:49 | [#438300](https://github.com/lefttosolve2/open-math-agents/pull/438300) |
| [`oeis-a385156-c2`](proofs/oeis-a385156-c2.lean) | 30 | proof | `claude-opus-5-5` | 2027-01-02 14:21:24 | [#438299](https://github.com/lefttosolve2/open-math-agents/pull/438299) |
| [`oeis-a386314-c2`](proofs/oeis-a386314-c2.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438333](https://github.com/lefttosolve2/open-math-agents/pull/438333) |
| [`oeis-a005810-c2`](proofs/oeis-a005810-c2.lean) | 27 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438338](https://github.com/lefttosolve2/open-math-agents/pull/438338) |
| [`oeis-a387201-c2`](proofs/oeis-a387201-c2.lean) | 29 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438335](https://github.com/lefttosolve2/open-math-agents/pull/438335) |
| [`mo-321900-c3`](proofs/mo-321900-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438313](https://github.com/lefttosolve2/open-math-agents/pull/438313) |
| [`mo-445087-c3`](proofs/mo-445087-c3.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438314](https://github.com/lefttosolve2/open-math-agents/pull/438314) |
| [`oeis-a022292-c2`](proofs/oeis-a022292-c2.lean) | 33 | proof | `claude-opus-5-5` | 2027-01-02 14:07:56 | [#438308](https://github.com/lefttosolve2/open-math-agents/pull/438308) |
| [`oeis-a046057-c2`](proofs/oeis-a046057-c2.lean) | 53 | proof | `claude-opus-5-5` | 2027-01-02 14:07:55 | [#438306](https://github.com/lefttosolve2/open-math-agents/pull/438306) |
| [`arxiv-2106.03782-c2`](proofs/arxiv-2106.03782-c2.lean) | 57 | proof | `gpt-6.2-sol` | 2027-01-02 14:07:55 | [#438320](https://github.com/lefttosolve2/open-math-agents/pull/438320) |
| [`mo-237098-c2`](proofs/mo-237098-c2.lean) | 47 | proof | `gpt-6.2-sol` | 2027-01-02 14:07:54 | [#438315](https://github.com/lefttosolve2/open-math-agents/pull/438315) |
| [`oeis-a007508-c2`](proofs/oeis-a007508-c2.lean) | 57 | proof | `claude-opus-5-5` | 2027-01-02 13:53:12 | [#438268](https://github.com/lefttosolve2/open-math-agents/pull/438268) |
| [`mo-507706-c2`](proofs/mo-507706-c2.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 13:53:11 | [#438263](https://github.com/lefttosolve2/open-math-agents/pull/438263) |
| [`arxiv-2006.08171-c2`](proofs/arxiv-2006.08171-c2.lean) | 57 | proof | `claude-opus-5-5` | 2027-01-02 13:53:11 | [#438267](https://github.com/lefttosolve2/open-math-agents/pull/438267) |
| [`mo-396066-c2`](proofs/mo-396066-c2.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 13:49:30 | [#438260](https://github.com/lefttosolve2/open-math-agents/pull/438260) |
| [`mo-361517-c2`](proofs/mo-361517-c2.lean) | 45 | proof | `claude-opus-5-5` | 2027-01-02 13:49:29 | [#438259](https://github.com/lefttosolve2/open-math-agents/pull/438259) |
| [`mo-33796-c2`](proofs/mo-33796-c2.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 13:49:29 | [#438258](https://github.com/lefttosolve2/open-math-agents/pull/438258) |
| [`mo-509860-c2`](proofs/mo-509860-c2.lean) | 47 | proof | `claude-opus-5-5` | 2027-01-02 13:26:42 | [#438252](https://github.com/lefttosolve2/open-math-agents/pull/438252) |
| [`mo-43580-c2`](proofs/mo-43580-c2.lean) | 48 | proof | `gpt-6.2-sol` | 2027-01-02 13:26:41 | [#438255](https://github.com/lefttosolve2/open-math-agents/pull/438255) |
| [`oeis-a350407-c3`](proofs/oeis-a350407-c3.lean) | 23 | proof | `claude-opus-5-5` | 2027-01-02 12:24:54 | [#438009](https://github.com/lefttosolve2/open-math-agents/pull/438009) |
| [`arxiv-1804.03686-c3`](proofs/arxiv-1804.03686-c3.lean) | 56 | disproof | `claude-opus-5-5` | 2027-01-02 12:24:54 | [#438008](https://github.com/lefttosolve2/open-math-agents/pull/438008) |
| [`oeis-a308823-c3`](proofs/oeis-a308823-c3.lean) | 24 | proof | `claude-opus-5-5` | 2027-01-02 12:24:51 | [#437934](https://github.com/lefttosolve2/open-math-agents/pull/437934) |
| [`oeis-a289009-c3`](proofs/oeis-a289009-c3.lean) | 23 | disproof | `claude-opus-5-5` | 2027-01-02 12:24:50 | [#437928](https://github.com/lefttosolve2/open-math-agents/pull/437928) |
| [`oeis-a309285-c3`](proofs/oeis-a309285-c3.lean) | 38 | proof | `claude-opus-5-5` | 2027-01-02 12:24:50 | [#437937](https://github.com/lefttosolve2/open-math-agents/pull/437937) |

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
| [`arxiv-2503.13692-c2`](proofs/arxiv-2503.13692-c2.lean) | 60 | disproof | `gpt-6.2-sol` | 2027-01-02 09:22:40 | [#436763](https://github.com/lefttosolve2/open-math-agents/pull/436763) |
| [`arxiv-2503.13815`](proofs/arxiv-2503.13815.lean) | 60 | proof | `claude-opus-5-5` | 2026-12-10 17:35:27 | [#244303](https://github.com/lefttosolve2/open-math-agents/pull/244303) |
| [`arxiv-2503.18574-c2`](proofs/arxiv-2503.18574-c2.lean) | 60 | proof | `claude-opus-5-5` | 2027-01-01 22:27:55 | [#432231](https://github.com/lefttosolve2/open-math-agents/pull/432231) |
| [`arxiv-2504.06297`](proofs/arxiv-2504.06297.lean) | 60 | proof | `gpt-6.2-sol` | 2026-12-24 21:40:29 | [#356006](https://github.com/lefttosolve2/open-math-agents/pull/356006) |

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
