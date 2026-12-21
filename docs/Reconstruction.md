# Reconstruction

[← The baby universe category](BabyUniverse.md) · [Contents](../README.md#mathematical-account) · [Lean index](../Wormholes/README.md#reconstruction) · [From the paper to Lean →](../Wormholes/README.md)

The [baby universe category](BabyUniverse.md) has a simple tensor
unit and is rigidly generated. In §9 the paper applies Doplicher–Roberts
reconstruction (Theorems [9.2](https://arxiv.org/pdf/2607.01322v1#page=78),
[9.4](https://arxiv.org/pdf/2607.01322v1#page=80) and
[9.6](https://arxiv.org/pdf/2607.01322v1#page=83)) to obtain Theorems
9.3, 9.5 and 9.7, respectively. Lean proves the required conclusions for
this particular category. Neither the general theorem nor the
2-categorical equivalence (9.1) is an input.

| Theorem 1.1 | Paper | What the formal proof does |
| --- | --- | --- |
| [(a) Existence](#existence) | Theorem 9.3 | Construct a fiber functor on $\mathcal C_{\rm BU}$ and restrict it to bordisms. |
| [(b) Unitary isomorphism](#unitary-isomorphism) | Theorem 9.5 | Construct a unitary monoidal natural isomorphism directly between any two QFTs with partition function $\zeta$. |
| [(c) Invariant states](#invariant-states) | Theorem 9.7 | Identify the invariant subspace in any such QFT, including on disconnected boundaries. |

There is a change of order in (c). The paper obtains Theorem 9.7
from the representation category in Theorem 9.6. Lean first proves
(c) and uses it in the [proof of the equivalence with the
representation category](#the-representation-category). The
[universal property](#the-universal-property) of Appendix C explains
the correspondence between QFTs and fiber functors. Readers following
only (a)–(c) can go from [disconnected spatial manifolds](#disconnected-spatial-manifolds)
to the [conclusion for the original data](#the-conclusion-for-the-original-data).

## Existence

[Theorem 9.3](https://arxiv.org/pdf/2607.01322v1#page=78) · [Statement of (a)](../Wormholes/SourceConclusion.lean#L129-L135) · [Construction](../Wormholes/BordismFiber.lean#L56-L64) · [Value on closed manifolds](../Wormholes/SourceHigherReconstruction.lean#L140-L144)

### Dimensions and tensorators

Choose [one representative per isomorphism class](../Wormholes/SectorRepresentatives.lean#L61-L76)
of simple objects $\mu$. Before constructing a QFT, Lean proves
that each $d_\mu$ is a positive integer, using
[positivity and antisymmetrization](../Wormholes/SectorDimension.lean#L43-L65)
as in (9.7)–(9.8). The [rank calculation given a QFT](../Wormholes/IntegralSectorDimensions.lean#L115)
is a separate comparison.

For odd $\mu$ the [permutation action](../Wormholes/ProjectorPermutation.lean#L118-L134)
on its tensor powers is multiplied by the sign character. This gives
the symmetry of the bosonization in (9.7). [`dimension_integral`](../Wormholes/BUCategoricalDimension.lean)
proves integrality of $d_X$ for finite-dimensional objects.
[`extendedSector_dimension`](../Wormholes/BUFiberDimension.lean)
computes the dimension on a simple object.
[`extendedSectorEquiv`](../Wormholes/BUFiberSimple.lean) gives the unitary
identification $\mathcal Z(\mu)\simeq\mathbb C^{d_\mu}$ in (9.9).
[`extendedMap_normal`](../Wormholes/BUExtendedNormal.lean) proves normality
for the functor of (9.10),

$$
 \widetilde{\mathcal H}_B=\mathcal Z(B)
   =\bigoplus_\mu\mathcal H_B^\mu\otimes\mathbb C^{d_\mu}.
$$

The grading is the fermion parity of each $\mu$-sector.
The choice required in (9.11) is a coherent family of unitaries

$$
 \phi_{\mu\nu}^{\mathcal Z}:
 \mathbb C^{d_\mu}\otimes\mathbb C^{d_\nu}\longrightarrow
 \bigoplus_\rho\mathcal V_{\mu\nu}^\rho\otimes\mathbb C^{d_\rho}.
$$

The [finite resolution of the product](BabyUniverse.md#fusion-and-rigidity)
gives [the dimension identity](../Wormholes/FusionDimension.lean#L62-L76)
$d_\mu d_\nu=\sum_\rho N_{\mu\nu}^\rho d_\rho$.
Thus a [unitary for each pair](../Wormholes/IntegralSectorDimensions.lean#L90-L104)
exists. The same choices must satisfy both unit laws, graded symmetry
and associativity, even if there are infinitely many sectors.
In bases of the fusion Hilbert spaces these are polynomial equations
in the real and imaginary parts of the matrix entries of the tensorators.

For each finite collection of equations, [insertions of tensor
factors](../Wormholes/FiniteTensoratorCoherence.lean#L148-L163)
give a real linear functional on polynomials. It takes $1$ to $1$,
is nonnegative on squares and vanishes on polynomial multiples of
the chosen equations. Hence $-1$ [cannot be a sum of squares](../Wormholes/PositiveMoments.lean#L16-L25)
modulo the ideal of **all** the equations. Any such identity would
involve only finitely many of them.

The [Gram equations](../Wormholes/EntryGram.lean#L64-L71),
[written as polynomials](../Wormholes/TensorPolynomials.lean#L71-L77),
give the [coordinate bounds](../Wormholes/TensorPoints.lean#L37-L49) needed to
[obtain a common real zero](../Wormholes/BoundedRealPoint.lean#L35-L49)
by a total cone and a character of the coordinate ring. This
[criterion](../Wormholes/TensorCertificates.lean#L35-L40) gives
the [simultaneous choice](../Wormholes/TensoratorExistence.lean#L58-L87)
in (9.11).

[`sectorEquiv`](../Wormholes/BUSectorEquiv.lean) identifies
$\mathcal H_B^\mu$ with the space used in (9.10). The map
`normalizedSectorMap` divides the corresponding ket by the
Hilbert–Schmidt norm of the minimal projector representing $\mu$.
[`extendedTensorator`](../Wormholes/BUExtendedPair.lean) and
[`exists_extendedCoherence`](../Wormholes/BUExtendedCoherence.lean#L97)
give the coherent graded tensor structure on the W*-Cauchy completion.

### Restriction to bordisms

The [restriction](../Wormholes/BUFiberRestriction.lean#L62) of this
fiber functor as in (9.4) gives the QFT on the spaces of (9.10).
[`fiberOp_strong`](../Wormholes/FiberStrong.lean#L60) proves the
strong limit of the cylinder operators required in (4.8).
[`closed_value`](../Wormholes/SourceHigherReconstruction.lean#L140-L144)
recovers $\zeta(M)$ for every closed $\mathcal X$-manifold $M$
under the identification $\widetilde{\mathcal H}_\varnothing\simeq\mathbb C$.

[`via_baby_universe`](../Wormholes/CategoricalReconstruction.lean#L57-L62)
passes this constructed QFT to [`ofTheory`](../Wormholes/BordismTheorem.lean#L107-L112).
Only the `existence` line of `ofTheory` uses that argument. The other two
lines invoke results for arbitrary QFTs with the given partition function.

## Unitary isomorphism

[Theorem 9.5](https://arxiv.org/pdf/2607.01322v1#page=80) · [Statement of (b)](../Wormholes/SourceConclusion.lean#L136-L143) · [Proof](../Wormholes/SliceReconstruction.lean#L61-L98)

Fix two QFTs with partition function $\zeta$. The
[unitary monoidal natural isomorphism](../Wormholes/UnitaryComparison.lean#L34-L44)
must preserve the identification at $\varnothing$, the bordism operators,
the action of unitary isomorphisms of spatial manifolds, the grading
and the tensor product.

Matching the vectors $\widehat M(1)$ for corresponding $M$ already
determines a [unique natural family of unitaries between their closed spans](../Wormholes/PreparedEquivalence.lean#L184-L197).
Part (b) asks for an isomorphism on the **full** Hilbert spaces,
compatible with tensor products. Any two such isomorphisms agree
on the closed spans but can differ elsewhere by a symmetry.
The uniqueness in [Appendix C](#the-universal-property) concerns
extensions making the diagram (C.3) commute.

First consider the Banach space of uniformly bounded natural families
between the two theories, without imposing compatibility with tensor
products. This space is [nonzero](../Wormholes/NaturalBanach.lean#L92-L101).
Choosing unitaries on the simple objects separately and normalizing
at $\varnothing$ gives a [unitary intertwiner of the bordism
operators](../Wormholes/SectorTests.lean#L27-L33).

For $x\in\widetilde{\mathcal H}_A^{(1)}$ and
$y\in\widetilde{\mathcal H}_A^{(2)}$, [`slice_inner`](../Wormholes/SliceOperator.lean)
takes a partial matrix coefficient of a bounded natural family $T$,

$$
 \langle w\mid (S_{x,y}T)_B z\rangle =
 \langle y\otimes w\mid T_{A\sqcup B}(x\otimes z)\rangle.
$$

The operators $S_{x,y}$ [commute](../Wormholes/SliceCharacter.lean#L48-L85).
Terms with opposite parity vanish. A character $\chi$ of the
[norm-closed unital algebra they generate](../Wormholes/JointCharacter.lean#L21-L43)
supplies the matrix coefficients

$$
 \langle y\mid g_A x\rangle=\chi(S_{x,y}).
$$

[Contractivity](../Wormholes/SliceReconstruction.lean#L47-L59) makes
each $g_A$ a contraction. Multiplicativity of $\chi$ gives compatibility
with the tensor product. The [cylinder identities](../Wormholes/MonoidalContraction.lean)
then give unitarity. In this way
[`iso_of_sliceCharacter`](../Wormholes/SliceReconstruction.lean#L63-L90)
produces the comparison without first choosing identifications of
both theories with the one constructed in (a).

[`sectorUnitariesOf` and `directSumUnitary_sectorUnitariesOf`](../Wormholes/RecoverSectorUnitaries.lean)
recover the unitaries $g_\mu$ and their action on (9.10).
[TensoratorCoefficients](../Wormholes/TensoratorCoefficients.lean)
relates the tensor equation to (9.12). `fiberRealization` compares
the restriction in (9.4) with every QFT with partition function $\zeta$.

In [`uniqueness`](../Wormholes/SourceConclusion.lean#L136-L143), the equation following `∃ g : 𝒵₁.Iso 𝒵₂` says that $g$ [intertwines](../Wormholes/QFTComparison.lean#L64-L67)
$`\widehat{\mathcal T}_B\colon\widetilde{\mathcal H}_B\to \widetilde{\mathcal H}_{\overline B}`$ of (4.11). The QFT determines
this antiunitary by [contraction of the cylinder state](../Wormholes/CylinderAntiunitary.lean)
or equivalently by (5.13) at any one $\beta\gt 0$.

## Invariant states

[Theorem 9.7 and (9.19)](https://arxiv.org/pdf/2607.01322v1#page=83) · [Equality of subspaces](../Wormholes/SourceConclusion.lean#L99-L106) · [Proof for every spatial manifold](../Wormholes/InvariantStates.lean#L78-L101)

### The group and the two inclusions

Fix any QFT with partition function $\zeta$. Its group $G$ consists
of the unitary monoidal natural automorphisms. A family of unitaries
preserving $1$ at $\varnothing$ and tensor products and intertwining
all $\mathcal X$-bordism operators comes from
[exactly one element](../Wormholes/BordismConsequences.lean#L64-L96) of $G$.
This is maximality among symmetries under which all sources in
$\mathcal X$ are neutral. Compatibility with spatial unitary
isomorphisms, fermion parity and $\widehat{\mathcal T}$ follows.

The [topology](../Wormholes/SymmetryGroup.lean#L137-L156) on $G$ is
that of strong operator convergence of the unitaries and their inverses
on each $\widetilde{\mathcal H}_B$. Compactness follows from compactness of the cylinder operators and (4.8).
[`FullGroup`](../Wormholes/BordismConsequences.lean#L155-L172)
includes the Hausdorff property and joint continuity of the action.
There is no Lie group or countability hypothesis.

Naturality and preservation of the unit give
$\widehat U_B(g)\widehat M(1)=\widehat M(1)$ for every
$M\colon\varnothing\to B$. Hence $G$ fixes the closed span.

For the converse, represent each simple object $\mu$ by a minimal
projector on a spatial manifold. The image of this projector in the QFT
is the [fiber](../Wormholes/SectorUnitaries.lean#L30-L35) $\mathcal Z(\mu)$
of [dimension](../Wormholes/IntegralSectorDimensions.lean#L119-L124) $d_\mu$.
The [reduction to simple objects](../Wormholes/RepresentativeFixed.lean#L116-L130)
identifies the remaining assertion with
$\mathcal Z(\mu)^G=0$ for every $\mu\ne\varnothing$.

Apply the argument of (b) with both QFTs the same.
The [spectrum](../Wormholes/SliceSpectrum.lean#L101-L138) of $S_{x,x}$
consists of the matrix coefficients
$\langle x\mid\widehat U_B(g)x\rangle$ as $g$ runs through $G$.
Thus $x$ is invariant precisely when the spectrum is the singleton
$\lbrace\lVert x\rVert^2\rbrace$. By the
[sector criterion](../Wormholes/SliceSpectrum.lean#L140-L149)
it suffices to exclude this singleton for every nonzero vector in
the fiber of a simple object $\mu\ne\varnothing$.

Let $P_B$ be the orthogonal projector onto the closed span of prepared
states on $B$. The projectors form a [bounded natural family](../Wormholes/PreparedProjector.lean#L33-L52).
Apply a product of slices to this family and evaluate the result at
$\varnothing$ to obtain a moment. The [first moment](../Wormholes/SliceDetection.lean#L79-L92)
of $S_{x,x}$ is $\langle x\mid P_B x\rangle$. It vanishes for
$x$ in the fiber of a simple object other than $\varnothing$.

Take $x\in\mathcal Z(\mu)$ and $y\in\mathcal Z(\nu)$ for the chosen
representatives. By [Schur orthogonality](../Wormholes/SchurMoment.lean#L203-L214)
the moment of $S_{\widehat{\mathcal T}x,\widehat{\mathcal T}x}S_{y,y}$
vanishes if $\mu\ne\nu$. For $\mu=\nu$ it is
$\lvert\langle x\mid y\rangle\rvert^2/d_\mu$. This gives the
[positivity](../Wormholes/SectorPairs.lean#L60-L91) used in the
[spectral argument](../SpectralMoments/README.md). Together with
vanishing of the first moment it
[excludes the singleton spectrum](../Wormholes/InvariantStates.lean#L78-L96)
for a nonzero vector in the fiber of any $\mu\ne\varnothing$.
This proves the [reverse inclusion](../Wormholes/BoundaryInvariance.lean#L43-L52).

### Reading the equality in Lean

In [`Invariants`](../Wormholes/SourceConclusion.lean#L102), the assertion after `FullGroup 𝒵` is

```lean
∀ B : geometry.Boundaries,
  (Submodule.span ℂ (Set.range (geometry.prepared hζ 𝒵 B))).topologicalClosure =
    fixedSubspace (𝒵.action B)
```

| Expression | Meaning |
| --- | --- |
| [`𝒵.Aut`](../Wormholes/QFTComparison.lean#L30) | The group $G$ of unitary monoidal natural automorphisms of the QFT. [`FullGroup`](../Wormholes/BordismConsequences.lean#L157) includes compactness, the Hausdorff property, joint continuity of the action and maximality. |
| [`geometry.prepared hζ 𝒵 B`](../Wormholes/SourceConclusion.lean#L80) | $M\mapsto\widehat M(1)$ for a Euclidean $\mathcal X$-manifold $M$ with boundary $B$. [`𝒵.evolution.one`](../Wormholes/EuclideanEvolution.lean#L89) denotes $1\in\mathbb C$ under (4.9). |
| `Set.range`, `Submodule.span ℂ`, `topologicalClosure` | Take all these vectors, their complex span, then its norm closure. [`preparedUnitary`](../Wormholes/PreparedEquivalence.lean#L43) identifies $\mathcal H_B$ with this subspace, as in §5.3. |
| [`fixedSubspace (𝒵.action B)`](../Wormholes/InvariantSubspace.lean#L27) | $\widetilde{\mathcal H}_B^G$. |

The argument $M$ has type `geometry.Preparation B`. The map `geometry.prepare`
passes to the $\mathcal X$-isomorphism class relative to the boundary.
[`range_prepared`](../Wormholes/SourceConclusion.lean#L86) proves that
taking all bordisms $\varnothing\to B$ gives exactly the same set of states.

[`Reconstruction.invariants_on`](../Wormholes/BordismConsequences.lean#L174-L195)
passes from bordisms to all representatives.
[`invariants_of_reconstruction`](../Wormholes/SourceConclusion.lean#L108-L114)
applies this result to the preparations defined from $\mathcal X$.

### Disconnected spatial manifolds

Apply (c) to $B_1\sqcup B_2$.
[`preparedUnitary`](../Wormholes/PreparedEquivalence.lean#L42-L55)
identifies its universal Hilbert space with the closed span of the
prepared states. [`prepared_eq_fixed`](../Wormholes/InvariantStates.lean#L95-L101)
identifies that span with the invariant subspace. To express the action
on the tensor product, regard $g\in G$ as an isomorphism of the QFT
with itself. Under the tensor product identification (4.9),

$$
 \widehat U_{B_1\sqcup B_2}(g)
 = \widehat U_{B_1}(g)\otimes\widehat U_{B_2}(g).
$$

Apply [`iso_tensor`](../Wormholes/QFTComparison.lean#L34-L38)
to [`𝒵.autIso g`](../Wormholes/QFTSymmetryComparison.lean#L50-L54)
to obtain this equality on pure tensors. These [determine the bounded
operators](../Wormholes/HilbertPair.lean#L64-L75). Iteration gives
(9.19) for a finite disjoint union, with the **same** $g$ on every
factor,

$$
 \mathcal H_{\bigsqcup_i B_i}
 \simeq \left(\bigotimes_i\widetilde{\mathcal H}_{B_i}\right)^G .
$$

Taking invariants in each factor separately can give a smaller
space. The [thermofield double](Statement.md#unitary-isomorphisms-and-conjugation)
on $B\sqcup\overline B$ illustrates how one-sided charges can occur.

The [corollary `fixed_hypersurface`](../Wormholes/SourceUnsplit.lean#L66-L86)
expresses (c) with a [single boundary identification](../Wormholes/SourceWholeBoundary.lean#L70-L83) for the whole
hypersurface. It compares this description with the one using
connected components.

## The representation category

[Theorem 9.6](https://arxiv.org/pdf/2607.01322v1#page=83) · [Statement and proof for the baby universe category](../Wormholes/CategoricalTannaka.lean#L91-L116)

Restriction and extension give a [topological group isomorphism](../Wormholes/TannakaSymmetry.lean)
from $G$ to $\mathop{\mathrm{Aut}}\nolimits^{\otimes,\dagger}(\mathcal Z)$
for the completed fiber functor $\mathcal Z$, as in (9.13).

The canonical map $\mathbb Z_2^F\to G$ sends the generator of the
group in (9.15) to the [central element](../Wormholes/BordismConsequences.lean#L133-L134)
$(-1)^F\in G$. On $\widetilde{\mathcal H}_B$ this element acts by
$(-1)^{\widehat{F}_B}$. In particular, it is trivial if all states are even.

In [`tannaka`](../Wormholes/CategoricalTannaka.lean)
the target $\mathrm{sRep}(G)$ of (9.18) consists of all continuous
unitary representations at the indicated Hilbert universe. The
action of $(-1)^F$ gives the grading, so every intertwiner is even.
`exists_tannaka` also constructs a QFT with this conclusion from
the original data. [`TannakaConcrete`](../Wormholes/TannakaConcrete.lean)
gives fullness, faithfulness and essential surjectivity.
[`repEquivalence`](../Wormholes/TannakaEquivalence.lean) and
[`sector_iff_irreducible`](../Wormholes/TannakaSectors.lean)
identify the normal $\dagger$-equivalence and the simple sectors.

**How (c) enters.** Given an intertwiner
$f\colon\widetilde{\mathcal H}_A\to\widetilde{\mathcal H}_B$, the
[operator](../Wormholes/TensorAmplification.lean) $f\otimes 1$
preserves the [spaces of invariant states](../Wormholes/TannakaKet.lean)
on adjoining $\overline V$. Part (c) identifies these spaces with the
images of the completed [Hilbert–Schmidt morphism spaces](../Wormholes/TannakaKet.lean#L31-L41)
under the ket isometries for every $V$. This realizes $f$ as a
[unique morphism of the double commutant](../Wormholes/TannakaMultiplier.lean).

The [matrix coefficients of the boundary representations](../Wormholes/TannakaCoefficients.lean)
separate points of $G$. Their span is a unital self-adjoint algebra,
[uniformly dense](../SuperHilbert/CoefficientSystem.lean#L62-L83)
in $C(G)$ by Stone–Weierstrass. In any continuous unitary
representation the images of intertwiners from the boundary
representations therefore [have dense span](../SuperHilbert/CoefficientDensity.lean#L67-L95),
by [Haar averaging](../SuperHilbert/UnitaryAverage.lean).
[Testing compressions](../WStar/Fullness.lean) gives a
[fullness criterion](../WStar/HilbertFullness.lean) on the completion.
The [action](../Wormholes/TannakaExtension.lean) on a normal extension
is [continuous](../WStar/HilbertActionContinuous.lean).

[Orthogonal intertwiners](../SuperHilbert/OrthogonalIntertwiners.lean)
and [equivariant splitting](../WStar/HilbertSymmetryRealization.lean)
give [all representations](../Wormholes/TannakaConcrete.lean).
[Bounded intertwiners](../SuperHilbert/UnitaryRep.lean) carry a
[concrete predual](../WStar/UnitaryRepPresentation.lean). The
[comparison with a fiber functor](../Wormholes/BUFiberDouble.lean)
extends from bordisms to the double commutant.
[Gram matrices](../Wormholes/BUFiberIncoming.lean) determine the
[global unitary](../Wormholes/BUFiberComparison.lean). The
[normal equivalence](../Wormholes/TannakaEquivalence.lean) in both
directions gives the [sector classification](../Wormholes/TannakaSectors.lean)
by [Schur's lemma](../SuperHilbert/UnitaryRepSchur.lean).

The proof transports the monoidal category along this equivalence.
[`TannakaTensor`](../Wormholes/TannakaTensor.lean) identifies the action
of $G$ on the image. [`RepresentationConcrete`](../Wormholes/RepresentationConcrete.lean)
uses the unitary counit to extend the comparison to every
representation. [`RepresentationTensor`](../Wormholes/RepresentationTensor.lean)
and [`SuperRepEquivalence`](../Wormholes/SuperRepEquivalence.lean) give
the symmetric $W^*$-tensor equivalence
$\mathcal C_{\rm BU}\simeq\mathrm{sRep}(G)$, normal in both directions,
with separately normal tensor product. The tensor unit is the
trivial complex line. The tensorator identifies the completed Hilbert
tensor product with diagonal $G$-action, the usual unitors and
associator, and symmetry $v\otimes w\mapsto(-1)^{|v||w|}w\otimes v$
on homogeneous vectors.

For the [monoidal transport](../Wormholes/TannakaTransport.lean),
see the [action on the fiber functor](../Wormholes/TannakaAction.lean),
[parity](../Wormholes/TannakaParity.lean) and the
[diagonal action on pure tensors](../Wormholes/TannakaDiagonal.lean).
On all representations see [transport of vectors](../Wormholes/RepresentationTransport.lean),
[graded exchange](../Wormholes/RepresentationProduct.lean)
and the [unit and associator formulas](../Wormholes/RepresentationCoherence.lean).

## The universal property

[Appendix C](https://arxiv.org/pdf/2607.01322v1#page=116) · [Statement](../Wormholes/BordismBabyUniverseLaws.lean#L60-L82) · [Proposition C.2](../Wormholes/BUBordismUniversal.lean#L75)

Let $\mathcal Z$ be a $\mathcal D$-valued unitary QFT with partition
function $\zeta$. Proposition C.2 says that $\mathcal Z$ factors through
the [canonical QFT](../Wormholes/BUBordismUniversal.lean) with values in
$\mathcal C_{\rm BU}$. The functor
$\mathcal C_{\rm BU}\to\mathcal D$ in (9.6) and (C.3) is normal,
faithful and symmetric monoidal. It is unique up to a unique unitary
monoidal natural isomorphism making the diagram commute.

**Hypotheses on the target.** Definition C.1 takes $\mathcal D$ to be
a rigidly generated symmetric W*-tensor category. The proof in Lean
uses a specified predual, separate normality of the tensor product
and W*-Cauchy completeness at the sum universe. In
[`TensorProductData`](../Wormholes/BUQFTTensor.lean) the tensor product
respects the dagger, a closed manifold $M$ acts by $\zeta(M)$ and
$\mathcal Z(\varnothing)\ne0$. The last condition follows from
simplicity of the tensor unit in Definition C.1.
[`UnitarySymmetricMonoidal`](../Wormholes/BUQFTCoherent.lean) gives the
coherence conditions. [`Nondegenerate.strong`](../Wormholes/BUCylinderStrongLimit.lean)
derives the $\sigma$-strong limit in (C.2) from $\sigma$-weak
convergence using the self-adjoint semigroup law. The proof needs
neither rigid generation of the target nor a trace on it. These
hypotheses impose no further conditions on $\mathcal X$ or $\zeta$.

### The norm equality in Proposition C.2

Extend $\mathcal Z$ [linearly to finite sums of bordisms](../Wormholes/BUQFTFormal.lean).
The first step is to show that it preserves the operator norm (7.11).
Here the proof differs from the replica moments argument (C.4)–(C.5).

* For an endomorphism $\mathcal O$, apply $\mathcal Z$ to
  [ket bordisms](../Wormholes/BUQFTKet.lean). The
  [contraction identity](../Wormholes/BUQFTContract.lean) and the
  [C*-tensor estimates](../WStar/CStarTensor.lean) give the
  [bound by the Hilbert–Schmidt norm](../Wormholes/BUQFTMoment.lean#L73).
  Apply this bound to successive squares
  $\mathcal O^\dagger\circ\mathcal O$. The C*-identity squares
  the operator norm at each step, whereas the Hilbert–Schmidt norm
  of the square is at most the product of the two norms.
  [Iterating](../Wormholes/BUQFTBound.lean#L71-L95) gives
  $`\|\mathcal Z(\mathcal O)\|\leq\|\mathcal O\|`$.
  Applying the result to $\mathcal O^\dagger\circ\mathcal O$ gives the
  same bound for arbitrary source and target.
* For the reverse inequality, [left composition on kets](../Wormholes/BUQFTIsometry.lean#L48-L62)
  acts in $\mathcal D$ by $\mathcal Z(\mathcal O)$ on the first tensor
  factor and the identity on the second. The ket norm formula bounds
  each such regular action by $`\|\mathcal Z(\mathcal O)\|`$.
  [Taking the supremum](../Wormholes/BUQFTIsometry.lean#L69-L98)
  gives equality.

### Extension to the double commutant

Lemma C.3 needs only a non-degenerate linear dagger functor on
$\mathcal C_{\rm BU}^{\rm pre}$ bounded for the regular operator
norm. Since this norm is bounded by the Hilbert–Schmidt norm, the
functor [descends through the null space and extends](../Wormholes/BUBordismDaggerFunctor.lean)
to $\mathcal C_{\rm BU}^{\rm HS}$,
[preserving products and adjoints](../Wormholes/BUHSProducts.lean).

The paper passes to the compact ideal and uses atomicity. Lean works
directly with the cylinders. For $T:A\to B$ in the double commutant,
$T\circ C_A(\beta)$ is Hilbert–Schmidt for $\beta\gt 0$. Its image
is uniformly bounded for sufficiently small $\beta$. Take a
$\sigma$-weak [limit point](../Wormholes/BUVonNeumannExtensionLimit.lean#L60-L77)
as $\beta\downarrow0$. Its composite with the image of any
Hilbert–Schmidt morphism $x:V\to A$ is the image of $T\circ x$.
By (C.2) this [determines the limit point uniquely](../Wormholes/BUVonNeumannExtensionLimit.lean#L90-L107).
The [resulting action](../Wormholes/BUVonNeumannLinearMap.lean)
gives a [linear dagger functor](../Wormholes/BUVonNeumannExtension.lean)
on the [double commutant](../Wormholes/BUDoubleDagger.lean).

To prove [normality](../Wormholes/BUVonNeumannNormality.lean), test
the extension by precomposing with the images of the cylinders.
These tests [separate morphisms](../WStar/NormalTest.lean) by (C.2).
Each composite factors through
[evaluation on a fixed ket](../Wormholes/BUDoubleCoefficient.lean),
so the [Hilbert space criterion](../WStar/NormalHilbert.lean) applies.
[Naturality on bordisms](../Wormholes/BUVonNeumannNaturality.lean)
likewise extends [uniquely to the double commutant](../Wormholes/BUVonNeumannUniversalProperty.lean).

### Extension to the W*-Cauchy completion

Every object of $\mathcal C_{\rm BU}$ is the image of a projector
on a sum of spatial manifolds. The [generating family](../Wormholes/BUGeneratingEmbedding.lean)
therefore gives the [normal extension](../Wormholes/BUWStarExtension.lean#L97-L109)
by taking sums and splitting projectors in $\mathcal D$.
The norm equality gives [faithfulness](../Wormholes/BUQFTFaithful.lean)
first on Hilbert–Schmidt morphisms, then on the double commutant
by its action on kets, and finally on the completion by taking
matrix entries.

The [tensorator](../Wormholes/BUTensoratorFromBordisms.lean) is
already specified on spatial manifolds. Its naturality on pairs of
bordisms suffices. Indeed, [normal linear maps agreeing on bordisms](../Wormholes/BUDensityOfBordisms.lean)
agree on Hilbert–Schmidt morphisms and hence on $T\circ C_A(\beta)$.
Letting $\beta\downarrow0$ gives equality on $T$. Apply this argument
[in each variable](../WStar/TensoratorDensity.lean). The tensorator
then extends to the completion, where
[coherence can be checked on generators](../WStar/TensoratorCoherence.lean).
This gives the [symmetric monoidal extension](../Wormholes/BUQFTCompletion.lean)
and the [universal property](../Wormholes/BUQFTUniversal.lean).

<details>
<summary><strong>Preduals, sums and the monoidal structure in Lean</strong></summary>

* [Duality](../WStar/Duality.lean), [preduals](../WStar/Presentation.lean)
  and [norms on morphism spaces](../WStar/HomNorm.lean) enter the definition
  of a [normal functor](../WStar/NormalFunctor.lean). The
  [fully faithful embedding](../WStar/FullEmbedding.lean) transports
  the C*-structure. The [induced predual](../Wormholes/BUPresentation.lean)
  makes the [double commutant a W*-category](../Wormholes/BUDoubleCStar.lean).
  The [test on a full image](../WStar/NormalRestriction.lean) gives
  [normality with these preduals](../Wormholes/BUVonNeumannNormalFunctor.lean).
* [Weak-star convergence of partial sums](../WStar/NormalSum.lean),
  [finite matrix products](../WStar/MatrixProduct.lean) and
  [iterated squaring](../WStar/Squaring.lean) give bounds on
  [finite rectangular submatrices](../WStar/SumBound.lean).
  [Maps of sums](../WStar/SumMap.lean) preserve
  [composition and normality](../WStar/SumFunctor.lean).
  [Generating resolutions](../WStar/Generation.lean) give
  [lifts](../WStar/CauchyLift.lean) and [maps on retracts](../WStar/CauchyMap.lean),
  hence the [extension criterion](../WStar/CauchyExtension.lean).
  The [action on arbitrary lifts](../WStar/ExtensionLift.lean) yields
  [uniqueness over a restriction](../WStar/ExtensionComparison.lean) and
  [unitary comparison](../WStar/UnitaryExtension.lean).
* For the [canonical functor](../Wormholes/BUCanonicalFunctor.lean)
  see [disjoint union](../Wormholes/BUCanonicalFunctorProducts.lean)
  and the [action of unitary isomorphisms](../Wormholes/BUQFTBoundary.lean).
  Together they give the [canonical monoidal functor](../Wormholes/BUCanonicalMonoidalFunctor.lean).
  [Naturality for cylinders](../Wormholes/BUQFTTransfer.lean) determines the
  action on boundary isomorphisms. [Coherence](../Wormholes/BUQFTTransferCoherence.lean)
  and [braiding](../Wormholes/BUQFTBraided.lean) on the generating objects
  extend to [the tensor product on the completion](../Wormholes/BUCategoryTensor.lean).
  The general results use [separate normality](../WStar/TensorNormal.lean),
  [density](../WStar/NormalDensity.lean) and [generation](../WStar/TensorGenerators.lean)
  to extend [tensorators](../WStar/Tensorator.lean) and
  [monoidal comparisons](../WStar/MonoidalComparison.lean).
  See the [extension theorem](../WStar/TensoratorExtension.lean).
* For ordinary Hilbert spaces see [the predual](../WStar/HilbertPresentation.lean),
  [the strong convergence criterion](../WStar/HilbertLimit.lean) and
  [the completion theorem](../WStar/HilbertCompletion.lean).
  The [functor on bordisms](../Wormholes/BUQFTBordismFunctor.lean)
  gives the [normal action](../Wormholes/BUQFTHilbertNormal.lean) on the original state spaces.
  [Faithfulness](../WStar/ExtensionFaithful.lean) and
  [extension to the completion](../Wormholes/BUQFTHilbertExtension.lean)
  give the [application to a QFT](../Wormholes/BUQFTHilbert.lean).

</details>

## The conclusion for the original data

The [last step](../Wormholes/SourceConclusion.lean#L169-L177)
assembles the three assertions, the [construction and the further
conclusions](Statement.md#reading-the-lean-statement) on the bordisms
built from $\mathcal X$. The result is the implication in
[`Wormholes.Source.theorem_1_1`](../Wormholes/SourceTheorem.lean#L62-L67).
Generalizations to nonmultiplicative partition functions, fermionic
sources or the replacement of time translations by firmness are
outside this statement.

[← The baby universe category](BabyUniverse.md) · [Contents](../README.md#mathematical-account) · [Lean index](../Wormholes/README.md#reconstruction) · [From the paper to Lean →](../Wormholes/README.md)
