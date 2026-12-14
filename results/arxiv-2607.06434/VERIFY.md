# Verification Record: `arxiv-2607.06434`

[Overview](README.md) · [Proof summary](PROOF.md) · [Lean source](../../proofs/arxiv-2607.06434.lean)

## Scope and Limitations

- This record verifies formal type-checking and axiom cleanliness of `OMA.solution : type_of% @OMA.S_arxiv_2607_06434.main` against the upstream statement file in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).
- Machine verification establishes formal validity relative to the Lean statement and Mathlib; it is not formal mathematical peer review.

## Observed Check Results

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Archived proof SHA-256:** `43dac80cbb65b4ab46959435c04da160e3ec4d859920e04d955ca7f485f4afad` (`proofs/arxiv-2607.06434.lean`, `9,649` bytes)
- **Upstream statement SHA-256:** `4ff32b23a640c737dd448eaa9b43774d97c4bfe272e55dd3186c05e985b947e9` (`statements/arxiv-2607.06434.lean`)
- **Compiler exit status:** `0` (verified in Lean `v4.33.1` against the upstream statement)
- **Axiom check (`#print axioms OMA.solution`):**

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx` or custom axioms appear in the proof term.
