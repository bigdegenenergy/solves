# Verification Record: `arxiv-2504.09429`

[Overview](README.md) · [Proof summary](PROOF.md) · [Lean source](../../proofs/arxiv-2504.09429.lean)

## Scope and Limitations

- Verifies `OMA.solution : type_of% @OMA.S_arxiv_2504_09429.main` against the upstream statement file in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).
- Machine verification establishes formal validity relative to the Lean statement and Mathlib; it is not formal mathematical peer review.

## Observed Check Results

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Archived proof SHA-256:** `ba3ea7cb2f8c8cf63fc9fa6f944f237d1a498af66c691fd84f165b78a9d6c053` (`proofs/arxiv-2504.09429.lean`, `2,587` bytes)
- **Upstream statement SHA-256:** `b9d208813b3105ef676ca19de359eb3ec7fabb9565a1ac2b83818e47edbe1727` (`statements/arxiv-2504.09429.lean`)
- **Compiler exit status:** `0`
- **Axiom check (`#print axioms OMA.solution`):**

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
