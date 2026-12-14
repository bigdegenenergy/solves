# Verification Record: `arxiv-2605.07538`

[Overview](README.md) · [Proof summary](PROOF.md) · [Lean source](../../proofs/arxiv-2605.07538.lean)

## Scope and Limitations

- Verifies `OMA.solution : type_of% @OMA.S_arxiv_2605_07538.main` against the upstream statement file in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).
- Machine verification establishes formal validity relative to the Lean statement and Mathlib; it is not formal mathematical peer review.

## Observed Check Results

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Archived proof SHA-256:** `2db43cec974a46ec2624544ec6928b0ea309f086c5c8032aff6b0facd01509f6` (`proofs/arxiv-2605.07538.lean`, `7,296` bytes)
- **Upstream statement SHA-256:** `006aac3e132efcc17346ebd323ac1a3729bf86fc9c54d6d64b56573f1ab53d5c` (`statements/arxiv-2605.07538.lean`)
- **Compiler exit status:** `0`
- **Axiom check (`#print axioms OMA.solution`):**

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
