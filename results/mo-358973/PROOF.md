# Proof Summary: Nonvanishing Powers of the Euler Class for a Finitely Generated Torsion-Free Subgroup of $\mathrm{Homeo}_+(S^1)$

[Overview](README.md) · [Lean proof](../../proofs/mo-358973.lean) · [Verification](VERIFY.md) · [BibTeX](CITATION.bib)

Formalizes and proves Question 1 of Sam Nariman's [MathOverflow 358973](https://mathoverflow.net/questions/358973) against `OMA.S_mo_358973.main`. (Question 2, concerning the open-ended threshold in $H^{2k}(\mathrm{Tor}_g^1; \mathbb{Q})$, is out of scope of `OMA.S_mo_358973.main`.)

## Mathematical Statement

Let `HomeoPlusS1` denote the subgroup of `Homeomorph (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))` consisting of homeomorphisms admitting a strictly increasing lift $F : \mathbb{R} \simeq_t \mathbb{R}$ satisfying $F(x + 1) = F(x) + 1$. Using the canonical normalized section lifting each $g \in \mathrm{Homeo}_+(S^1)$ to $\tilde{g}$ with $\tilde{g}(0) \in [0, 1)$, the Euler class $\chi \in H^2(G; \mathbb{Z})$ of any subgroup $G \le \mathrm{Homeo}_+(S^1)$ is represented by $c(g_0, g_1) = \lfloor \tilde{g}_0(\tilde{g}_1(0)) \rfloor \in \mathbb{Z}$, and `eulerClassPow G k` is its $k$-fold Alexander–Whitney cup power $\chi^k \in H^{2k}(G; \mathbb{Z})$.

`OMA.S_mo_358973.main` asserts: there exists a subgroup `G : Subgroup HomeoPlusS1` such that:

1. $G$ is finitely generated (`G.FG`),
2. $G$ is torsion-free (`∀ g ∈ G, 0 < n → g ^ n = 1 → g = 1`),
3. For every $k \in \mathbb{N}$, $\chi^k \neq 0$ in $H^{2k}(G; \mathbb{Z})$.

## Proof Architecture (`proofs/mo-358973.lean`)

1. **2-generated left-ordered group (Section 1):** Constructs the wreath/semidirect group $G_0 = \Gamma_{\mathbb{Z}} \rtimes \mathbb{Z}$ with twisted coordinate multiplication (`GammaZ`) and quotient parity homomorphism $\Phi : G_0 \to \mathbb{Z}/2\mathbb{Z}$.
2. **Faithful interval realization (Section 2):** Exhibits a faithful order-preserving action of $K_0 = \ker \Phi$ on $[0, 1/2]$.
3. **Circle embedding & cocycle computation (Section 3):** Constructs an injective homomorphism `rho : G0 →* HomeoPlusS1` whose pulled-back Euler 2-cocycle evaluates to $(g_1, g_2) \mapsto \Phi(g_1)\Phi(g_2) \bmod 2$ (`rho_range_FG`, `rho_range_torsionFree`).
4. **Nonvanishing of all cup powers (Section 4):** Pairs `eulerClassPow rho.range k` against an explicit $\mathbb{F}_2$-cubical fundamental cycle to establish $\chi^k \neq 0$ for every $k \in \mathbb{N}$.
