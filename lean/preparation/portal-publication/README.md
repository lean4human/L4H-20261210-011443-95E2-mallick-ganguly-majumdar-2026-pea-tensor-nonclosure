# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tensor-product closure of non-local partially entanglement annihilating channels

## Original statement

    For every pair of integers $d,r$ with $1\le r<d$, let $E,F$ be two non-local $r$-partially entanglement annihilating channels on the matrices of $\mathbb C^d\otimes\mathbb C^d$. Must their tensor product, with the two first parties grouped together and the two second parties grouped together, be non-local $r$-partially entanglement annihilating on the matrices of $\mathbb C^{d^2}\otimes\mathbb C^{d^2}$?

## Source or original work

    Bivas Mallick, Nirman Ganguly, and A. S. Majumdar, On the characterization of partially entanglement breaking and annihilating channels, J. Math. Phys. 67, 082201 (2026), DOI 10.1063/5.0274921, arXiv:2411.19315v2. §VI (Conclusions), printed and PDF p. 16, first paragraph, sentence beginning “We have also shown that”.

## Definitions and assumptions

    Let $M_d(\mathbb C)$ be the algebra of $d\times d$ complex matrices. A channel on $M_d(\mathbb C)\otimes M_d(\mathbb C)$ is a completely positive, trace-preserving complex-linear endomorphism. Complete positivity means that tensoring with the identity map on any finite matrix algebra preserves positive semidefiniteness. The channel is non-local if it cannot be written as the tensor product of two channels on $M_d(\mathbb C)$. It is $r$-partially entanglement annihilating if every positive semidefinite trace-one input has an output of Schmidt number at most $r$. This bound means that the output is a finite convex combination of projectors onto unit vectors of Schmidt rank at most $r$. For copies $B_1B_2$ and $B'_1B'_2$, the tensor-product channel uses the split $B_1B'_1\mid B_2B'_2$. Its input can be any density matrix on the resulting bipartite space, and the output is tested against the same $r$.
