# Verification Record: `mo-358973`

[Overview](README.md) · [Proof summary](PROOF.md) · [Lean source](../../proofs/mo-358973.lean)

## Scope and Limitations

- Verifies `OMA.solution : type_of% @OMA.S_mo_358973.main` against the upstream statement file in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).
- Machine verification establishes formal validity relative to `HomeoPlusS1` and Mathlib's `groupCohomology`; it is not formal mathematical peer review.

## Observed Check Results

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Archived proof SHA-256:** `c8c6dbaec037122fe6036333e67bf37670147618b0dc3f38ad2e59596320f0a2` (`proofs/mo-358973.lean`, `133,981` bytes)
- **Upstream statement SHA-256:** `501832f777e4118b3eff157263cebb5dd419562769e10abbc81667c020e3dc9b` (`statements/mo-358973.lean`)
- **Compiler exit status:** `0`
- **Axiom check (`#print axioms OMA.solution`):**

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
