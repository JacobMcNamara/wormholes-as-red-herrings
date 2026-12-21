# The baby universe category

[← Bordisms and cylinders](Bordisms.md) · [Contents](../README.md#mathematical-account) · [Lean index](../Wormholes/README.md#the-baby-universe-category) · [Reconstruction →](Reconstruction.md)

We now have [a unitary bordism category, cylinders and a partition
function](Bordisms.md#the-categorical-theorem). Section 5 constructs
the universal Hilbert spaces $\mathcal H_B$. The problem is to recover
the full Hilbert spaces $\widetilde{\mathcal H}_B$, including states
outside the closed span of those prepared by manifolds with boundary $B$.

The key idea of §§7–8 is to retain the action of each bordism in the
presence of **every** additional boundary. The
[regular representation and the double commutant](#the-regular-representation-and-the-double-commutant)
lead to the [sectors](#completion-and-sectors) of the baby universe
category. [Fusion and rigidity](#fusion-and-rigidity) then make the
sector Hilbert spaces available for reconstruction. The main change
in the order of the proof concerns [atomicity and the trace](#atomicity).

To follow the argument for Theorem 1.1, read through [completion and
sectors](#completion-and-sectors), then turn to [fusion and rigidity](#fusion-and-rigidity).
The [trace on the completion](#the-trace-on-the-completion) and
[overlap formula](#the-overlap-formula) give the comparison with
§§7.3–7.4 and the criterion for Hilbert-space factorization. In
particular, the proof of Theorem 1.1 does not assume factorization.

## The universal construction

In (5.2)–(5.3) take the formal span of the $M:\varnothing\to B$
with inner product $\zeta(M^\dagger\circ M')$, divide by the null
space and complete. This gives the universal Hilbert space
$\mathcal H_B$. Gluing a bordism $N:B\to B'$ defines
$\widehat N|M\rangle=|N\circ M\rangle$ as in (5.4).
[Disjoint union](../Wormholes/BUDisjointTransport.lean) gives the
isometry (5.12). Surjectivity is precisely the question of
Hilbert-space factorization.

For a QFT with partition function $\zeta$, the inner product of
$\widehat M(1)$ and $\widehat{M'}(1)$ has precisely the same value.
Hence [the map on generators](../Wormholes/EuclideanEvolution.lean#L93-L118)
$\lvert M\rangle\mapsto\widehat M(1)$ extends to an isometry
$\mathcal H_B\to\widetilde{\mathcal H}_B$. Its
[image](../Wormholes/PreparedEquivalence.lean#L39-L57) is the left hand
side of Theorem 1.1(c). No QFT is used to construct $\mathcal H_B$.

The [trace inequality](../Wormholes/TracePairingData.lean) of
[Proposition B.1](https://arxiv.org/pdf/2607.01322v1#page=110)
gives the operator norm bound (5.5) and
[bounded bilinear composition](../Wormholes/Composition.lean#L48-L76) on
the Hilbert completions. This is the sense in which Lean uses the
tensor product in Corollary B.2. The estimate by itself gives no
bounded linear map on the completed Hilbert tensor product.

For $s,t\gt 0$ the [overlap of cylinder kets](../Wormholes/Cylinders.lean#L44-L47) is

$$
 \langle C_B(s)\mid C_B(t)\rangle=\zeta(S^1_{s+t}\times B).
$$

[Continuity of the thermal partition function](Bordisms.md#continuity-for-positive-time)
therefore gives [norm continuity of the kets](../Wormholes/Cylinders.lean#L49-L66).
Bounded bilinear composition gives [operator norm continuity of the
left action](../Wormholes/Cylinders.lean#L68-L71) at positive times.
The cutting law puts each bordism ket in the range of a cylinder of
some positive length. The [criterion for Euclidean semigroups](../EuclideanSemigroup/README.md#strong-convergence-at-zero)
now gives the [strong limit at zero](../Wormholes/Cylinders.lean#L73-L91)
and hence an approximate identity.
See the [other estimates of Appendix B](#analytic-properties-of-the-universal-construction)
below for separability and the comparison of thermal traces.

## The regular representation and the double commutant

Start with the pre-baby universe category
$\mathcal C_{\rm BU}^{\rm pre}$ of (7.2)–(7.3).
On finite sums of bordisms $A\to B$ the inner product is

$$
 \langle\mathcal O_1\mid\mathcal O_2\rangle
  = \mathop{\mathrm{tr}}(\mathcal O_1^\dagger\circ\mathcal O_2),
$$

where $`\mathop{\mathrm{tr}}(N)=\zeta(\mathop{\mathrm{tr}}\nolimits_{\rm Bord}N)`$
on bordisms. By (7.4)–(7.6) the completion after quotienting by null vectors
is $`\mathcal H_{B\sqcup\overline A}`$. Lean writes [`bordisms.HSHom partitionFunction A B`](../Wormholes/TracePairingData.lean#L111)
for this space in the presentation by bordisms $A\to B$.
[`trace_bound`](../Wormholes/TracePairingData.lean) bounds composition and
[`regularL_null_iff`](../Wormholes/DoubleCommutant.lean) identifies the
null morphisms with the kernel of the regular representation (7.15).

For $\mathcal O:B_1\to B_2$ the [operator norm](../Wormholes/VonNeumannNorm.lean)
of (7.11) takes the supremum over **all** $A$ in
$\mathcal H_{B_i\sqcup\overline A}$. `inBicommutant_iff` identifies
the double commutant $\mathcal C_{\rm BU}^{\rm vN}$ of
[Definition 7.2](https://arxiv.org/pdf/2607.01322v1#page=59) and (7.20)–(7.24)
with uniformly bounded families commuting with right composition.
[`inBicommutant_iff_bounded_mem_closure_finiteCoordinates`](../Wormholes/StrongDensity.lean)
characterizes the corresponding simultaneous strong closure.
[`inCommutant_iff_modularR_inBicommutant`](../Wormholes/Modular.lean)
implements the exchange of commutants by the antiunitary
$|N\rangle\mapsto|N^\dagger\rangle$ of (7.14), as in (7.19).
The action on the ket of [one positive-length cylinder](../Wormholes/BUOneCylinder.lean)
at $B_1$ already determines a morphism. The proof uses the simultaneous
representation directly. It needs no comparison with a separately
constructed algebra of Colafranceschi, Dong, Marolf and Wang [62].

## Atomicity

In [§7.3.1](https://arxiv.org/pdf/2607.01322v1#page=62) the bound
$\mathop{\mathrm{tr}}(P)\geq 1$ for a nonzero projector, (7.35), gives
atomicity. Lean first proves a bound on projectors represented by
vectors in the Hilbert space of morphisms. This allows the argument
to proceed before the trace has been extended to all positive
endomorphisms.

1. Under each nonzero projector of the double commutant there is
   a [nonzero Hilbert–Schmidt projector](../Wormholes/MinimalProjector.lean#L77-L90).
   The proof uses [repeated squaring](../Wormholes/MinimalProjector.lean#L35-L73)
   of a normalized self-adjoint element.
2. The [squared Hilbert–Schmidt norm](../Wormholes/ProjectorTraceInequality.lean)
   of a nonzero such projector is at least one. Removing a nonzero
   subprojector decreases the squared norm by at least one. This gives
   a [minimal projector](../Wormholes/MinimalProjector.lean#L92-L107).
3. A [maximal orthogonal family](../Wormholes/MaximalProjectors.lean)
   of minimal projectors under the original projector has that projector
   as its [join](../Wormholes/Atomicity.lean#L22-L44). Otherwise the
   complement in its range would contain another minimal projector.

## Completion and sectors

To form $\mathcal C_{\rm BU}$ in (7.48)–(7.49), Lean takes images of
projectors on formal Hilbert sums. [`completionEquivalence`](../Wormholes/BUImageSums.lean)
compares this order with sums of images of projectors.
[`homDual`](../Wormholes/BUPredual.lean),
[`isCauchyComplete`](../Wormholes/BUCompletion.lean) and
[`atomic`](../Wormholes/BUAtomic.lean) give the preduals, Cauchy
completeness and the resolution into simple objects.

By [Definition 7.5](https://arxiv.org/pdf/2607.01322v1#page=68) a
$\mu$-sector is a simple object in $\mathcal C_{\rm BU}$. Every simple
object of the completion is
[unitarily isomorphic to the image of a minimal projector on one spatial manifold](../Wormholes/BUSectorDetection.lean#L141-L148).
Choose [one such image per isomorphism class](../Wormholes/SectorRepresentatives.lean#L61-L76).
[`sector_classification`](../Wormholes/BUSectorIndex.lean#L49-L65)
gives a unique index for each simple object. The unitary isomorphism
itself need not be unique.

With $\mu$ running over these representatives, the [decomposition](../Wormholes/BUResolution.lean#L32-L56)
and the $\mu$-sector [Hilbert space](../Wormholes/BUYonedaSimple.lean#L75-L80)
of (7.55)–(7.56) are

$$
 \begin{gathered}
 B\simeq\bigoplus_\mu\mathcal H_B^\mu\otimes\mu,\cr
 \mathcal H_B^\mu=\langle\negthinspace\langle\mu\mid B\rangle\negthinspace\rangle
 \simeq\mathop{\mathrm{Hom}}(\mu,B).
 \end{gathered}
$$

The [inner product](../Wormholes/BUSectorHilbert.lean#L86-L90) is
characterized by $f^\dagger\circ g=\langle f\mid g\rangle\thinspace\mathrm{id}_\mu$.

[`blockEquiv`](../Wormholes/BUBlockDecomposition.lean) identifies morphisms
with uniformly bounded families of operators on these multiplicity
spaces. [`boundaryEndBlocks`](../Wormholes/BUBoundaryEnd.lean) gives the
$\ell^\infty$ direct sum of type I factors in (7.57), over the
sectors that occur. [Zero multiplicities](../Wormholes/BUEndBlocks.lean)
are allowed.

For $\mu$ represented by a minimal projector $P_\mu$, take $d_\mu$
to be the [squared norm of its ket](../Wormholes/IntrinsicDimension.lean#L23-L32).
This number is [independent of the representative](../Wormholes/IntrinsicDimension.lean#L73-L89).

### The trace on the completion

Given a resolution into simple objects, sum the diagonal coefficients
of a positive endomorphism over the simple summands, weighted by
their dimensions. The sum can be infinite.

[`positiveTrace_cyclic` and `positiveTrace_eq_zero_iff`](../Wormholes/BUPositiveTrace.lean),
[`positiveTrace_sum_nonneg`](../Wormholes/BUTraceSum.lean)
and [`positiveTrace_semifinite`](../Wormholes/BUSemifinite.lean)
prove traciality, faithfulness, normal additivity and semifiniteness.
[`one_le_trace_projector`](../Wormholes/BUProjectorTrace.lean) gives the
bound $\mathop{\mathrm{tr}}(P)\ge 1$ for a nonzero projector (7.35).
[`regularEquiv`](../Wormholes/BURegularHS.lean) identifies `HSHom` with
the Hilbert–Schmidt morphisms between manifold objects, with the
norm of (7.36).

[`positiveTrace_cylinder`](../Wormholes/BUTraceRegular.lean) gives
$\mathop{\mathrm{tr}}(C_B(\beta))=\zeta(S^1_\beta\times B)$ in $\mathcal C_{\rm BU}$
before constructing a fiber functor.
[`thermal_limit`](../Wormholes/BUTraceThermal.lean) identifies the
$\beta\downarrow0$ limit with the categorical dimension
$d_B=\mathop{\mathrm{tr}}(\mathrm{id}_B)$, (7.62).

For the identification in (7.36) the proof starts with the
[regular representation](../Wormholes/BURegularEmbedding.lean) and
the [vectors representing sector projections](../Wormholes/BUSectorKet.lean).
It [restricts to a copy of each sector](../Wormholes/BURegularSupport.lean),
[computes](../Wormholes/BURegularNormSq.lean) $\mathop{\mathrm{tr}}(f^\dagger f)$
and [sums the resulting expansion](../Wormholes/BURegularSeries.lean).
The [trace at an approximate identity](../Wormholes/BUTraceIdentity.lean)
gives the thermal limit above.

### The overlap formula

To obtain (7.58) compose [`overlapEquiv`](../Wormholes/BUOverlap.lean)
with the ket identification (7.29) and identify the second factor
as below.

$$
 \bigoplus_\mu\mathcal H_B^\mu\otimes
     \mathcal H_{\overline A}^{\overline\mu}
 \simeq \mathcal H_{B\sqcup\overline A}.
$$

For $x:\mu\to B$ and $y:A\to\mu$, [`pairHalfERBridges`](../Wormholes/BUOverlap.lean)
sends $x\otimes y$ to $|x\circ y\rangle/\sqrt{d_\mu}$. The factor of $d_\mu$
in the [inner product before normalization](../Wormholes/BUBridge.lean) comes from the squared norm of the ket of
$P_\mu$. `pairHalfERBridges_inner` gives the tensor
product inner product and `pairHalfERBridges_dense` gives density.
[`sectorDaggerConjugate`](../Wormholes/BUSectorDaggerConjugate.lean) identifies
$\mathop{\mathrm{Hom}}(A,\mu)$ with $\mathcal H_{\overline A}^{\overline\mu}$
using the adjoint of the conjugate.
[`twoSidedDecomposition_unique`](../Wormholes/BUBarOverlap.lean)
shows that the formula on pure tensors determines the unitary.

**The Hartle–Hawking object.** The simple tensor unit $\varnothing$
gives $\mathcal H_B^\varnothing=\mathcal H_B$ in (7.59).
The image of disjoint union is the $\mu=\varnothing$ summand of (7.58).
For §5.2, [`factorization_iff_single_sector` and `factorization_iff_unitSector_equivalence`](../Wormholes/BUFactorization.lean)
show that (5.12) is onto for all pairs exactly when $\varnothing$ is
the only simple object up to isomorphism, equivalently when
$\mathcal H\mapsto\mathcal H\otimes\varnothing$ from Hilbert spaces
to $\mathcal C_{\rm BU}$ is an equivalence.

The [bordism class](../Wormholes/BUBordismDegree.lean) of a
sector in the [group of §3.3](../Wormholes/BUBordismGroup.lean)
is well defined, as in (7.60). The classes
[add under fusion and change sign under conjugation](../Wormholes/BUBordismFusion.lean).
If $[B]\ne 0$, then $\mathcal H_B=0$. If ER = EPR holds,
$B$ must in this case be a zero object in $\mathcal C_{\rm BU}$.
By the [thermal criterion](../Wormholes/BUBordismThermal.lean)
this is equivalent to $\zeta(S^1_\beta\times B)=0$ for one, hence
every, $\beta\gt 0$. In a QFT it is [equivalent](../Wormholes/BUBordismStates.lean)
to $`\widetilde{\mathcal H}_B=0`$.
Thus a nonzero bordism class **with nonzero thermal partition function**
obstructs ER = EPR.

## Fusion and rigidity

**Fusion.** The commuting actions on different boundary components
in (8.5)–(8.7) give disjoint union on the completion.
[`tensorAction`](../Wormholes/BUCategoryTensor.lean),
[`tensorUnit_simple`](../Wormholes/BUSimpleTensorUnit.lean) and
[`positiveTrace_tensor`](../Wormholes/BUTraceTensor.lean) give separate
normality, simplicity of the tensor unit and multiplicativity of
the trace (8.10). For simple objects $\mu,\nu$,
[`fusionSpace_finite` and `fusionSpace_finite_support`](../Wormholes/BUFusionFinite.lean)
prove finiteness in (8.11)–(8.12),

$$
 \begin{gathered}
 \mu\sqcup\nu\simeq\bigoplus_\rho\mathcal V_{\mu\nu}^\rho\otimes\rho,\cr
 \mathcal V_{\mu\nu}^\rho=\langle\negthinspace\langle\rho\mid\mu\sqcup\nu\rangle\negthinspace\rangle
 \simeq\mathop{\mathrm{Hom}}(\rho,\mu\sqcup\nu).
 \end{gathered}
$$

For the construction of the fiber functor, Lean works directly
with a [finite resolution of the product of two simple objects](../Wormholes/FusionDimension.lean#L56-L76).
The number of occurrences of $\rho$ is the fusion coefficient
$N_{\mu\nu}^\rho=\dim\mathcal V_{\mu\nu}^\rho$.
[`fusionSpace_finrank`](../Wormholes/BUFusionFinite.lean#L59-L81)
identifies this multiplicity with the dimension in the completed category.

[Orthogonality](../Wormholes/BUFusionGram.lean) and [density](../Wormholes/BUFusionTotal.lean) prove the
[fusion decomposition](../Wormholes/BUFusionDecomposition.lean). For distributing
[triple tensor products](../Wormholes/OrthogonalHilbertTriples.lean) over
[orthogonal sums](../Wormholes/OrthogonalHilbertDistribute.lean), see also
[triple tensors](../Wormholes/HilbertObjectTriples.lean) and
[distributivity](../Wormholes/HilbertObjectDistribute.lean) for Hilbert spaces as objects
of $\mathrm{Hilb}$. Apply this to [a disjoint union](../Wormholes/BUFusionBoundary.lean)
to obtain (8.14) and the [three-boundary Hilbert space](../Wormholes/BUThreeBoundary.lean)
of §8.3.

[`threeBoundaryDecomposition_pure`](../Wormholes/BUThreeBoundary.lean)
checks (8.15) on pure tensors. With any number of boundaries, the
universal Hilbert space in (8.16) is the morphism space from
$\varnothing$ to their fusion.

**Rigidity.** An object $X$ has finite categorical dimension exactly
when it is a [finite sum of simple objects](../Wormholes/BUFiniteDecomposition.lean),
equivalently when its [identity is Hilbert–Schmidt](../Wormholes/BUHilbertSchmidt.lean),
equivalently when it [has a dual](../Wormholes/BUDualizable.lean).
For a manifold object or the image of a projector on it, the
[cylinder criterion](../Wormholes/BUCylinderCriterion.lean) is norm
convergence of the cylinder ket as $\beta\downarrow0$. For the
image of a projector the ket is [compressed at both ends](../Wormholes/BUCompressedCylinder.lean#L49-L63).
[The limits](../Wormholes/BUCanonicalCylinder.lean) supply the evaluation
and coevaluation of (8.9). For [a general finite-dimensional object](../Wormholes/BUFiniteCylinder.lean)
take finite sums using the decomposition into simple objects. No
geometric cylinders on formal objects are assumed.
[`rigid_generation`](../Wormholes/BURigidGeneration.lean#L55-L69)
gives a resolution of every object into simple objects with duals.

The [finite objects generate](../Wormholes/BUFiniteGeneration.lean) the completion.
Every complex-linear dagger functor on the finite part is
[automatically normal](../Wormholes/BUFiniteNormal.lean) by finite dimensionality of the
morphism spaces. See [normal extension](../Wormholes/BUFiniteCompletion.lean) to the
completion for a W*-Cauchy complete target, and
[the symmetric monoidal version](../Wormholes/BUBordismFinite.lean) with separately
normal tensor product compatible with the dagger. For sums indexed in
universe `s`, [both extensions from the finite part](../Wormholes/BUBordismFinite.lean#L79-L98)
require the target to admit sums in `max (w+1) u v i s`. This is `s`
when it already accommodates the indicated boundary and bordism data.
Compare [the extension from bordisms in Appendix C](Reconstruction.md#the-universal-property).

The general lemmas
for [full W*-subcategories](../WStar/FullSubcategory.lean) give the
[tensorator](../WStar/FullTensorator.lean),
[braided extension](../WStar/FullExtension.lean) and
[uniqueness](../WStar/FullComparison.lean).

### The two pivotal structures

In $\mathcal C_{\rm BU}^{\mathrm{f.d.}}$ take
$\overline X$ for the dual of $X$. There are two [pivotal structures](../Wormholes/BUPivotalStructures.lean)
$j_X:X\to\overline{\overline X}$. For both, use (8.9) to write

$$
 (1_{\overline X}\sqcup j_X)\circ a=\mathrm{coev}_{\overline X}.
$$

For [`daggerPivotal`](../Wormholes/BUPivotalStructures.lean) take
$`a=\mathrm{ev}_X^\dagger`$ and for `symmetricPivotal` take
$`a=s_{X,\overline X}\circ\mathrm{coev}_X`$. Both maps have target
$\overline X\sqcup X$. The first comparison gives the positive
trace, the second the [super-trace](../Wormholes/BUFiniteSupertrace.lean).
[`symmetricPivotal_factor`](../Wormholes/BUPivotalCoherence.lean)
and [monoidality](../Wormholes/BUPivotalIsos.lean) give

$$
 j_{\rm sym}(X)=j_\dagger(X)\circ\theta_X .
$$

The [twist on the completion](../Wormholes/BUCompletedTwistBoundary.lean)
restricts to $\theta_B$. For a manifold object $B$ the
[comparison with the Hermitian structure](../Wormholes/BUPivotalHermitianStructure.lean)
identifies the symmetric comparison with the action of
$(\rho_{\overline B}^\vee)^{-1}\circ\rho_B$ and the geometric
identification with its composite with $\theta_B$. With the Pin⁺
convention the latter is the identity. The comparison on the
completed category makes sense even for objects without duals.

The [laws of the baby universe category](../Wormholes/BordismBabyUniverseLaws.lean)
refer to this same category throughout. We now have a rigidly generated
symmetric W*-tensor category with simple tensor unit. The next step
is to [construct a fiber functor](Reconstruction.md#existence).
The remaining sections give the analytic results and the details of
the Yoneda equivalence for reference.

## Analytic properties of the universal construction

### Continuity for families of bordisms

In [Proposition B.4](https://arxiv.org/pdf/2607.01322v1#page=112),
consider $M_x\colon\varnothing\to A$. The
[formal statement for preparations](../Wormholes/BordismFamilies.lean#L30-L34)
assumes continuity of the **closed bordism**
$M_x^\dagger\circ M_y$ in $(x,y)$. Axiom 4.4 then gives continuity of
the inner products, hence norm continuity of $\lvert M_x\rangle$.

For $N_x\colon A\to B$, the corresponding hypothesis is continuity of
$\mathop{\mathrm{tr}}\nolimits_{\rm Bord}(N_x^\dagger\circ N_y)$.
It gives norm continuity of the [universal kets](../Wormholes/BordismFamilies.lean#L38-L46)
and, in Proposition B.5, operator norm continuity of the
[morphisms of the baby universe category](../Wormholes/BordismFamilies.lean#L51-L56).
For any QFT, the [bound](../Wormholes/BordismFamilies.lean#L70-L84)

$$
 \lVert\widehat N-\widehat N'\rVert
 \leq \bigl\lVert\lvert N\rangle-\lvert N'\rangle\bigr\rVert
$$

in terms of **universal** kets gives operator norm continuity as
well. For Theorem 1.1, the particular continuity result needed for
cylinders is [proved geometrically](Bordisms.md#continuity-for-positive-time).

### Separability and the action of isomorphisms

**Proposition B.6.** [`CollarSeparability`](../Wormholes/CollarSeparability.lean)
and [`BordismSeparability`](../Wormholes/BordismSeparability.lean)
use a different proof. Every $|M\rangle$ lies in the range of a
cylinder of length $1/(n+1)$ for some $n$. These operators are
compact. The closed span of countably many such ranges is separable.
In a QFT a single positive-length cylinder is compact, self-adjoint
and injective, so has dense separable range. The proof for
$\mathcal H_B$ needs only `ScalarAxioms` and the cylinders with
`cut`. It avoids counting diffeomorphism classes and uses neither
separability of $\mathcal X(M)$ nor thermal continuity.
`algebraicTraceFolds` uses the indiscrete topology on closed bordisms
to prove gluing identities. `ScalarAxioms.kernel` uses the discrete
topology to form the Gram matrix.

**Definition B.7 and Proposition B.8.** The formula
$\widehat u|M\rangle=|u\circ M\rangle$ uses a [change of boundary
identification](../Wormholes/GeometricAction.lean). For the assertion of unitarity Lean takes $u$ to be
a unitary isomorphism $u:A\to B$.
[`postUnitary`](../Wormholes/BoundaryOperators.lean) acts on
$\mathcal H_{A\sqcup\overline X}$ for each $X$, with target
$\mathcal H_{B\sqcup\overline X}$. Taking $X=\varnothing$ gives
[the action](../Wormholes/BUDisjointTransport.lean) on $\mathcal H_A$.
For a family $u_x$ [strong continuity](../Wormholes/BoundaryContinuity.lean)
for every $X$ is equivalent to continuity of
$\langle u_x\circ C_A(s)\mid u_y\circ C_A(s)\rangle$ in $(x,y)$
for one fixed $s\gt 0$. This also gives strong continuity in every
QFT, by density of the range of a cylinder. Theorem 1.1 does not
require a topology on the groupoid of unitary isomorphisms.

### Cylinder operators and the thermal trace

**B.9–B.11.** [Cylinders](../Wormholes/Cylinders.lean) give an
approximate identity for both regular actions. The strong limit
of $u\circ C_A(\beta)$ on states recovers the action of $u$.
[`UniversalHamiltonian`](../Wormholes/UniversalHamiltonian.lean)
and [`Hamiltonian`](../EuclideanSemigroup/Hamiltonian.lean) construct
a densely defined self-adjoint Hamiltonian $\widehat H_B$ bounded below,
using the diagonal domain from [Tau Ceti](TauCeti.md).
[`HeatOperator`](../EuclideanSemigroup/HeatOperator.lean) identifies
$e^{-\beta\widehat H_B}$ and proves uniqueness from the operator at $\beta=1$.

**B.12 and (5.16).** On $\mathcal H_B$ the
[thermal trace](../Wormholes/BordismThermalTrace.lean) satisfies
$\mathop{\mathrm{tr}}(e^{-\beta\widehat H_B})\le \zeta(S^1_\beta\times B)$.
Lean [defines the trace](../Wormholes/UniversalThermalTrace.lean#L43-L52)
without a choice of basis and proves that the diagonal sum in any
orthonormal basis has this value.
[`universalTrace_gap`](../Wormholes/UniversalThermalBound.lean) identifies
the difference with the squared norm of the component of
$|C_B(\beta/2)\rangle$ orthogonal to the image of
$\mathcal H_B\otimes\mathcal H_{\overline B}$.
By [cyclicity of a single cylinder state](../Wormholes/BUCylinderFactorization.lean),
equality at one $\beta\gt 0$ is equivalent to surjectivity for this
pair, hence to equality for all $\beta\gt 0$.
[`UniversalNuclear`](../Wormholes/UniversalNuclear.lean) identifies
the sum with the nuclear trace.

**Trace in a QFT.** [`BordismOperatorTrace`](../Wormholes/BordismOperatorTrace.lean)
proves nuclearity of every $\widehat N$, including for unequal source
and target, using a positive cylinder and [`HilbertSum.Nuclear`](../HilbertSum/Nuclear.lean).
For $N\colon B\to B$ the ordinary trace of $\widehat N$ on
$`\widetilde{\mathcal H}_B`$
equals $`\zeta(\mathop{\mathrm{tr}}\nolimits_{\rm Bord}N)`$. Gluing without
$`\theta_B`$ gives the super-trace
$`\mathop{\mathrm{tr}}((-1)^{\widehat F_B}\widehat N)`$.
The diagonal sums hold in every orthonormal basis. In particular the
QFT thermal trace equals $`\zeta(S^1_\beta\times B)`$ even when (5.16) is strict.

## The W*-categorical Yoneda lemma

For (7.52), [`BUYonedaEquivalence`](../Wormholes/BUYonedaEquivalence.lean)
and [`BUYonedaWStar`](../Wormholes/BUYonedaWStar.lean) treat Hilbert
presheaves on the completed category.
[`yonedaEquivalence` and `yoneda`](../Wormholes/CategoricalYoneda.lean)
use just the original spatial manifolds and the morphisms of
$\mathcal C_{\rm BU}^{\rm vN}$. The presheaves are normal complex-linear
$\dagger$-functors on the opposite category with values in Hilbert
spaces. Morphisms are uniformly bounded natural transformations.
The equivalence and its inverse are linear, isometric, normal and
preserve adjoints, with unitary unit and counit. Point evaluations
are normal. This uses [`BUYonedaDoubleWStar`](../Wormholes/BUYonedaDoubleWStar.lean)
and the [normal extension theorem](../WStar/README.md#presheaves-on-generators).
In the [universes of the categorical theorem](Bordisms.md#universes-in-the-categorical-theorem),
for presheaves of size `y` the sum universe is `max (w+1) u v i y`.

The [Hilbert space-valued inner product](../Wormholes/BUYoneda.lean)
$`\langle\!\langle A\mid B\rangle\!\rangle=\mathcal H_{B\sqcup\overline A}`$
is the categorical wavefunction overlap. Lean uses the adjoint to
work with the [opposite category](../WStar/OppositeCategory.lean).
See the [elementary tensors](../Wormholes/BUYonedaPairs.lean), the
[value on a simple object](../Wormholes/BUYonedaSimple.lean), the
[actions](../Wormholes/BUYonedaAction.lean) and their [composition laws](../Wormholes/BUYonedaLaws.lean).
The [functor](../Wormholes/BUYonedaFunctor.lean) uses
[commuting actions](../WStar/HilbertPairing.lean),
[matrix coefficients for normality](../WStar/HilbertMatrixTest.lean)
and [automatic normality](../WStar/FiniteNormal.lean).

* [Automatic boundedness](../WStar/BoundedTransformation.lean) and the
  [W*-Yoneda argument](../WStar/HilbertYoneda.lean) use
  [components at simple objects](../Wormholes/BUYonedaTransform.lean) and
  [matrix coefficients](../Wormholes/BUYonedaCoefficients.lean). This gives
  [full faithfulness](../Wormholes/BUYonedaFull.lean) and the correspondence between
  [unitary isomorphisms](../Wormholes/BUYonedaUnitary.lean).
* [Normality](../Wormholes/BUYonedaNormal.lean) gives a
  [Hilbert space-valued presheaf](../WStar/HilbertPresheaf.lean).
  [Density](../Wormholes/BUYonedaTotal.lean) and
  [realization of multiplicities](../Wormholes/BUYonedaRealize.lean) give
  [representability](../Wormholes/BUYonedaRepresent.lean). See the
  [specialization to spatial manifolds](../Wormholes/BUYonedaBoundary.lean) and the
  [unitary equivalence](../Wormholes/BUYonedaEquivalence.lean) using
  [unitary preimages](../WStar/UnitaryPreimage.lean).
  The [uniform norm](../Wormholes/BUYonedaNorm.lean) and
  [lifted predual](../WStar/LiftedPresentation.lean) give the
  [W*-category](../Wormholes/BUYonedaWStar.lean) and normality in both directions.
* [Restriction](../WStar/HilbertRestriction.lean) to the spatial
  manifolds gives [representability on the double commutant](../Wormholes/BUYonedaDouble.lean).
  [Uniformly bounded transformations](../WStar/BoundedPresheaf.lean)
  [extend](../WStar/BoundedExtension.lean) by [diagonal sums](../WStar/Diagonal.lean)
  and compression. The [restricted Yoneda functor](../WStar/RestrictedYoneda.lean)
  is a [unitary equivalence](../WStar/RestrictedEquivalence.lean)
  preserving the [uniform norm](../WStar/RestrictedNorm.lean).
  Its [W*-category structure](../WStar/RestrictedPresentation.lean)
  uses the [normal embedding of the spatial manifolds](../Wormholes/BUYonedaDoubleNormal.lean).
  [Evaluation](../Wormholes/BUYonedaDoubleWStar.lean) detects normality.
  [`yoneda`](../Wormholes/CategoricalYoneda.lean) states the result for the given bordism category.

[← Bordisms and cylinders](Bordisms.md) · [Contents](../README.md#mathematical-account) · [Lean index](../Wormholes/README.md#the-baby-universe-category) · [Reconstruction →](Reconstruction.md)
