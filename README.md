# Sharp three-time guessing probability and min-entropy from NSIT violation

## Original statement

Under the stated qubit assumptions, A, B and D, and positive $v$, every string probability is at most $P^*(v)=(1+\sqrt{1-4v})^2/8$, and the min-entropy is at least $3-2\log_2(1+\sqrt{1-4v})$. For every $v\in(0,1/4]$, a valid model attains both bounds.

## Source or original work

Francesco Carli, Dario Melegari, Paolo Solinas, Three-Time Predictability and Quantum Random Number Generators, arXiv:2612.31219v1 (December 18, 2026). Page 12, Appendix A subsection 4, proof of Theorem IV.1 stated on page 7.

## Definitions and assumptions

A qubit initially has a real three-dimensional Bloch vector of norm at most one. Its first rotation is a real orthogonal three-by-three matrix of determinant one. The last measurement after the second rotation is described by a unit readout vector, a real bias and a nonnegative visibility with sum of absolute bias and visibility at most one. The first two measurements are ideal projective measurements in the z direction. All outcomes are binary, with Bool true representing the positive sign. The state is uncorrelated with other systems and induction is implemented by the sequential Born-rule probabilities.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix A. Proof and saturation of the three-time min-entropy bound

https://arxiv.org/pdf/2612.31219v1

Paper 6b298be0003f8976b915f552 / 5 / three-time-bound-appendix

SHA-256: 2f7be92622ad8f72ddd62ba5bd707d07142ae897d0eb6dd69e9c339e865243e0

Page 12, Appendix A subsection 4, proof of Theorem IV.1 stated on page 7

Hence
