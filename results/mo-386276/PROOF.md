# Proof Summary: Artin Groups of Type $D_n$ vs. Orbifold Mapping Class Groups

[Overview](README.md) · [Lean proof](../../proofs/mo-386276.lean) · [Verification](VERIFY.md) · [BibTeX](CITATION.bib)

Formalizes and proves a resolution of [MathOverflow 386276](https://mathoverflow.net/questions/386276) against `OMA.S_mo_386276.main`.

## Mathematical Statement

Let $n \ge 3$ and let $L = [D^2 / (\mathbb{Z}/2\mathbb{Z})]$ be the closed unit disk orbifold with one order-2 cone point at $0$, equipped with $n$ distinct non-cone interior marked points `p : Fin n → ℂ` (`IsValidMarkedPoints p`). Let `OrbifoldMod p` be the orbifold mapping class group $\mathrm{Mod}^{\mathrm{orb}}(L, p)$ (equivariant homeomorphisms fixing $\partial D^2$ pointwise, modulo equivariant isotopy fixing $\partial D^2$ and $p$).

`OMA.S_mo_386276.main` establishes both parts:

1. **Failure of the Birman analogy for $\mathrm{Mod}^{\mathrm{orb}}(L, p)$:** For all $n \ge 3$, valid marked point sets $p$, and finite-index subgroups $H \le \mathrm{Mod}^{\mathrm{orb}}(L, p)$, there is no group isomorphism $A(D_n) \simeq^* H$.
2. **Allcock's orbifold braid realization:** In Allcock's orbifold braid group `OrbifoldBraidGroup n` $= A(B_n) / \langle\!\langle t^2 \rangle\!\rangle$, the square of the cone-twist generator satisfies $t^2 \neq 1$, and there exists a normal index-2 subgroup $H$ isomorphic to $A(D_n)$.

## Proof Architecture (`proofs/mo-386276.lean`)

1. **Algebraic braid/Artin machinery (Parts 1–2):** Establishes the universal property `artinLift` for `ArtinGroup M` and proves Allcock's index-2 normal realization $A(D_n) \trianglelefteq A(B_n) / \langle\!\langle t^2 \rangle\!\rangle$ (`part2_allcock`).
2. **Winding-number obstructions on $\mathrm{Mod}^{\mathrm{orb}}(L, p)$ (Parts 3–7):** Constructs $\pi_1(\mathbb{C} \setminus \{0\})$ winding homomorphisms (`windHom`), Alexander contraction for equivariant disk homeomorphisms, explicit radial twists (`loop1`, `loop2`), and conjugation (`exists_nonconstant_norm_conj`) reducing arbitrary configurations to ones with distinct radial norms.
3. **Finite-index subgroup obstruction (`part1_all`):** Uses these independent winding homomorphisms to rule out an isomorphism between $A(D_n)$ (whose abelianization has rank $1$) and any finite-index subgroup of `OrbifoldMod p`.
