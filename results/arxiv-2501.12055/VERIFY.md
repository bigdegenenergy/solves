# Verification Record: `arxiv-2501.12055`

[Overview](README.md) · [Proof summary](PROOF.md) · [Lean source](../../proofs/arxiv-2501.12055.lean)

## Scope and Limitations

- Verifies `OMA.solution : type_of% @OMA.S_arxiv_2501_12055.main` against the upstream statement file in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).
- Machine verification establishes formal validity relative to the Lean statement and Mathlib; it is not formal mathematical peer review.

## Observed Check Results

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Archived proof SHA-256:** `5103fec32b0e993bcf34d5d0a5cacc935567c055e81c6a4910e85ed64087a6cd` (`proofs/arxiv-2501.12055.lean`, `2,590` bytes)
- **Upstream statement SHA-256:** `15572839be55f6a26b26b5d4f6b4617b04b7d84ab59af016c92c69b2b5b03b62` (`statements/arxiv-2501.12055.lean`)
- **Compiler exit status:** `0`
- **Axiom check (`#print axioms OMA.solution`):**

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
