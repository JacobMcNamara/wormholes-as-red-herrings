# Outline of the proof

[Contents](../README.md) · [Theorem 1.1](../README.md#theorem-11) · [Index by section of the paper](../Wormholes/README.md#index-by-section-of-the-paper)

How can a partition function on **closed** Euclidean manifolds determine
even the charged states of a QFT? If all the sources are neutral under
a symmetry, every state they prepare is invariant. Yet on
$B\sqcup\overline B$ the thermofield double state
$\lvert\mathrm{TFD}_\beta\rangle=\lvert C_B(\beta/2)\rangle$
of (5.13) pairs each charge on $B$ with its conjugate on $\overline B$.
The distinction between a single component and a disjoint union is
essential to the proof.

## From the partition function to Hilbert spaces

The diagram on [p. 10 of the paper](https://arxiv.org/pdf/2607.01322v1#page=12)
begins with a bordism category and $\zeta$. The
[formal statement](Statement.md) begins one step earlier, with the
sheaf $\mathcal X$ of local source data, its topologies and geometry,
$\zeta$ and Axioms 4.1–4.5. From these the proof
[constructs the bordism category and the cylinders](Bordisms.md)
and establishes the continuity needed for the cylinder argument.

For two Euclidean $\mathcal X$-manifolds $M,N$ with boundary $B$,
gluing $N$ to the reflection of $M$ gives a closed manifold.
Its partition function gives the inner product in the
[universal construction](BabyUniverse.md#the-universal-construction) of §5,

$$
 \langle M\mid N\rangle=\zeta(M^\dagger\circ N).
$$

Reflection positivity allows us to divide out the null space and
complete, obtaining the universal Hilbert space $\mathcal H_B$.
In any QFT with partition function $\zeta$ this space identifies
with the closed span of prepared states. It can be a proper subspace
of the full Hilbert space $\widetilde{\mathcal H}_B$.

## The baby universe category

Allow an arbitrary additional boundary $\overline A$. On
$\mathcal H_{B\sqcup\overline A}$ a bordism can act by composition
at $B$, leaving $\overline A$ untouched. Together with the commuting
action at $\overline A$, this gives the regular representation of §7.
Taking the
[double commutant](BabyUniverse.md#the-regular-representation-and-the-double-commutant)
of the left action and then the
[W*-Cauchy completion](BabyUniverse.md#completion-and-sectors)
gives the baby universe category $\mathcal C_{\rm BU}$.

In this category $\mathcal H_B$ is the space of morphisms from the
tensor unit $\varnothing$ to $B$, as in (8.16). Replacing the tensor
unit by an arbitrary simple object $\mu$ gives the $\mu$-sector
Hilbert space $\mathcal H_B^\mu$. Disjoint union induces
[fusion](BabyUniverse.md#fusion-and-rigidity). The proof that the
category is rigidly generated makes reconstruction possible.

## How the three assertions follow

**[(a) Existence](Reconstruction.md#existence).** The proof determines
the positive integers $d_\mu$ before constructing any QFT. The full
Hilbert space in (9.10) is

$$
 \widetilde{\mathcal H}_B
 =\bigoplus_\mu\mathcal H_B^\mu\otimes\mathbb C^{d_\mu}.
$$

To make this assignment into a fiber functor one must choose the
unitaries of (9.11) compatibly with the tensor product, unit and
symmetry. Lean proves the required existence for $\mathcal C_{\rm BU}$.
Restriction to bordisms gives a unitary functorial QFT with partition
function $\zeta$.

**[(b) Unitary isomorphism](Reconstruction.md#unitary-isomorphism).**
Given any two such QFTs, the proof constructs the comparison directly.
A character of a commutative Banach algebra supplies the matrix
coefficients of the isomorphism. Multiplicativity gives compatibility
with tensor products, and the cylinder identities give unitarity.

**[(c) Invariant states](Reconstruction.md#invariant-states).** Every
unitary symmetry under which the sources are neutral fixes the prepared
states. In (9.10), $g\in G$ acts by $1\otimes g_\mu$ on each
summand. For the converse one must show that $\mathbb C^{d_\mu}$
has no nonzero invariant vector for $\mu\ne\varnothing$. Lean proves
this using Schur orthogonality, positivity of the moments and the
vanishing of the first moment in these sectors.

On a disjoint union, [equation (9.19)](https://arxiv.org/pdf/2607.01322v1#page=83)
takes invariants under the **diagonal** action of $G$,

$$
 \mathcal H_{B_1\sqcup B_2}
 \simeq
 \bigl(\widetilde{\mathcal H}_{B_1}\otimes
       \widetilde{\mathcal H}_{B_2}\bigr)^G .
$$

A charge on one component can pair with its conjugate on the other to
form an invariant state. This is how the universal Hilbert spaces for
disjoint unions retain information about charged states on a single
component.

## Reading further

* [Statement and hypotheses](Statement.md) compares the precise theorem with §§3–4 and Appendix A.
* [Bordisms and cylinders](Bordisms.md) explains gluing, time translations and continuity.
* [The baby universe category](BabyUniverse.md) follows §§5, 7–8 and the estimates in Appendix B.
* [Reconstruction](Reconstruction.md) gives the argument for each part of Theorem 1.1 and the universal property of Appendix C.

The [index](../Wormholes/README.md) leads directly to Lean statements
and proofs. [Checking the proof](../verification/README.md) can be read
separately. The [note on Tau Ceti](TauCeti.md) describes the use of this
dependency in the [eight libraries](../Examples/README.md) and in the proof.

[Contents](../README.md) · [Statement and hypotheses →](Statement.md)
