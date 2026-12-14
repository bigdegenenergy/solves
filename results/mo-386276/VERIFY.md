# Verification Record: `mo-386276`

[Overview](README.md) · [Proof summary](PROOF.md) · [Lean source](../../proofs/mo-386276.lean)

## Scope and Limitations

- Verifies `OMA.solution : type_of% @OMA.S_mo_386276.main` against the upstream statement file in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).
- Machine verification establishes formal validity relative to the Lean statement and Mathlib; it is not formal mathematical peer review.

## Observed Check Results

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Archived proof SHA-256:** `65550c747c919c1234b52c311cfe8a66b2adc357a749c0a4fe05e1b4f36a698e` (`proofs/mo-386276.lean`, `151,014` bytes)
- **Upstream statement SHA-256:** `9948ff58aa867b4050f50182607138088ef0434e3855f7548d879ffafe53e727` (`statements/mo-386276.lean`)
- **Compiler exit status:** `0`
- **Axiom check (`#print axioms OMA.solution`):**

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
