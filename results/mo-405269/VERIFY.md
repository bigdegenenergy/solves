# Verification Record: `mo-405269`

[Overview](README.md) · [Proof summary](PROOF.md) · [Lean source](../../proofs/mo-405269.lean)

## Scope and Limitations

- Verifies `OMA.solution : type_of% @OMA.S_mo_405269.main` against the upstream statement file in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).
- Machine verification establishes formal validity relative to the Lean formalizations `IsNFUModel`, `IsGPKInftyPlusModel`, and `HasFreeCompleteLattice3`; it does not replace mathematical peer review of the axiomatic encodings in `statements/mo-405269.lean`.

## Observed Check Results

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Archived proof SHA-256:** `3486fc1fcc4995b8ce8a1316f6936650fad3f3b5b3e8bf80bc32a405b9dcaacc` (`proofs/mo-405269.lean`, `518,170` bytes)
- **Upstream statement SHA-256:** `f97d9ce164b92e147b1ab533275c2003403f4ef3bb858b9354196e93b58d3c4f` (`statements/mo-405269.lean`)
- **Compiler exit status:** `0`
- **Axiom check (`#print axioms OMA.solution`):**

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
