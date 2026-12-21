# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp three-time guessing probability and min-entropy from NSIT violation

## Original statement

    Under the stated qubit assumptions, A, B and D, and positive $v$, every string probability is at most $P^*(v)=(1+\sqrt{1-4v})^2/8$, and the min-entropy is at least $3-2\log_2(1+\sqrt{1-4v})$. For every $v\in(0,1/4]$, a valid model attains both bounds.

## Source or original work

    Francesco Carli, Dario Melegari, Paolo Solinas, Three-Time Predictability and Quantum Random Number Generators, arXiv:2612.31219v1 (December 18, 2026). Page 12, Appendix A subsection 4, proof of Theorem IV.1 stated on page 7.

## Definitions and assumptions

    A qubit initially has a real three-dimensional Bloch vector of norm at most one. Its first rotation is a real orthogonal three-by-three matrix of determinant one. The last measurement after the second rotation is described by a unit readout vector, a real bias and a nonnegative visibility with sum of absolute bias and visibility at most one. The first two measurements are ideal projective measurements in the z direction. All outcomes are binary, with Bool true representing the positive sign. The state is uncorrelated with other systems and induction is implemented by the sequential Born-rule probabilities.
