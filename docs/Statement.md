# Statement and hypotheses

[← Outline](README.md) · [Contents](../README.md#mathematical-account) · [Lean index](../Wormholes/README.md#theorem-11) · [Bordisms and cylinders →](Bordisms.md)

[Theorem 1.1](https://arxiv.org/pdf/2607.01322v1#page=7) starts with a
Euclidean partition function on closed $\mathcal X$-manifolds.
In [Lean](../Wormholes/SourceTheorem.lean#L62-L67) the geometry of
$\mathcal X$ is specified explicitly. The proof constructs the bordism
category and the cylinders from it. In particular, one need not first
construct a QFT to formulate the hypotheses.

For the comparison with v1, see especially the
[Pin⁺ convention](#the-pin-convention), the
[two continuity assumptions](#continuity-of-descent-and-of-time-translations)
and the [comparison with Definition 4.6](#definition-46).

## Data and hypotheses

Fix a dimension $d$ and the following data. The first column gives
the five explicit arguments of `Wormholes.Source.theorem_1_1`.
Lean infers $d$ from `X`.

| Argument | Mathematical meaning |
| --- | --- |
| [`X`](../Wormholes/SourceHigherSheaf.lean#L38-L46) | The [sheaf of local source data](#the-sheaf-of-local-source-data) $\mathcal X$ of §3.1 on smooth $d$-manifolds and local diffeomorphisms. |
| [`topologies`](../Wormholes/SourceHigherTopology.lean#L127-L131) | Topologies on structures and identifications, separability of $\mathcal X(M)$ for compact $M$ without boundary and [continuity of descent](#continuity-of-descent-and-of-time-translations). |
| [`geometry`](../Wormholes/SourceHigherReconstruction.lean#L51-L65) | [Conjugation and Hermitian structures](#hermitian-structures-and-unitary-isomorphisms), [naturality of the twist on every bordism](#boundary-identifications-and-naturality-of-the-twist) and [local time translations](#local-time-translations) with their [continuity near zero](#continuity-of-descent-and-of-time-translations). |
| [`ζ`](../Wormholes/SourceHigherTopology.lean#L52-L56) | A complex-valued function on pairs $(M,x)$ with $M$ closed and $x\in\mathcal X(M)$. |
| [`hζ`](../Wormholes/SourceHigherAxioms.lean#L53-L78) | A proof that $\zeta$ satisfies [Axioms 4.1–4.5](#axioms-for-the-partition-function). |

## The three assertions

All three refer to the **same** $\mathcal X$-bordisms and partition
function. In [`Conclusion`](../Wormholes/SourceConclusion.lean#L118-L167)
the assertions read as follows.

**(a) [`existence`](../Wormholes/SourceConclusion.lean#L129-L135).**
There exists a [unitary functorial QFT](#definition-46) on this class
of $d$-manifolds. For each closed $\mathcal X$-manifold $M$, its
operator $\widehat M$ acts on
$\widetilde{\mathcal H}_\varnothing\simeq\mathbb C$ by multiplication
by $\zeta(M)$. [Proof of (a)](Reconstruction.md#existence)

**(b) [`uniqueness`](../Wormholes/SourceConclusion.lean#L136-L143).**
Any two unitary functorial QFTs with this partition function are
unitarily isomorphic. The isomorphism intertwines the bordism operators,
the action of unitary isomorphisms of spatial manifolds, fermion parity
and the antiunitaries of (4.11). It preserves the unit and the tensor
product. It need not be unique. [Proof of (b)](Reconstruction.md#unitary-isomorphism)

**(c) [`invariance`](../Wormholes/SourceConclusion.lean#L144-L146).**
For **any** such QFT let $G$ be the compact Hausdorff group implementing
the maximal unitary symmetry under which all sources in $\mathcal X$ are
neutral. For every spatial manifold $B$,

$$
 \overline{\mathrm{span}}_{\mathbb C}
 \bigl\lbrace\widehat M(1)\mid M\colon\varnothing\to B\bigr\rbrace
 =\widetilde{\mathcal H}_B^G .
$$

Here $M$ ranges over all Euclidean $\mathcal X$-manifolds with
boundary $B$, including the choice of boundary identification.
The [equality](../Wormholes/SourceConclusion.lean#L99-L106) holds also
for $B=\varnothing$ and for disconnected $B$. On a disjoint union
the same $g\in G$ acts on every component, as in (9.19). [Proof of (c)](Reconstruction.md#invariant-states)

**Scope.** Definition 4.6 concerns compact QFTs in the sense of
[§4.2](https://arxiv.org/pdf/2607.01322v1#page=35).
Fermionic states are allowed. The restriction on sources in §3.2.1
excludes fermionic sources. The extension in §10.2 lies outside the
theorem. The choice of geometry is a hypothesis. The theorem does
not classify admissible structures or supply them for an arbitrary
sheaf.

## The sheaf of local source data

We take $\mathcal X$ in §3.1 to be a sheaf of anima on the site of
smooth $d$-manifolds and local diffeomorphisms.
The points of $\mathcal X(M)$ are the $\mathcal X$-structures on $M$.
Equivalences between them are **gauge equivalences**. Equivalences
between gauge equivalences, and recursively in higher degrees, are
**higher gauge equivalences**. This terminology requires no presentation
in terms of a gauge group.

By the sheaf condition, giving an $\mathcal X$-structure on $M$ amounts
to giving one on each member of an open cover together with **transition
data**. These consist of gauge equivalences on double overlaps, higher
gauge equivalences on triple overlaps comparing the composite of two
gauge equivalences with the third, and so on, with the corresponding
coherence conditions.

**The site.** [Spacetime](../Wormholes/GermSpacetime.lean) uses smooth Hausdorff
second countable manifolds. The chart model in the theorem is
$\mathbb R^d$. [SourceSite](../Wormholes/SourceSite.lean) uses all smooth
local diffeomorphisms and jointly surjective covering sieves. Local
inverses give the open cover criterion, including for noninjective maps.
[`opens_iff`](../Wormholes/SourceCoherentSite.lean) tests each sieve by its
diagram of open subobjects. The topology on $\mathcal X(M)$ used in Axiom 4.4 is a separate choice.

**In Lean.** [`HigherSheaf`](../Wormholes/SourceHigherSheaf.lean) uses
topological spaces with weak homotopy equivalences to present the
values of $\mathcal X$. The [cubical description](../Wormholes/SourceCoherentDiagram.lean)
of a homotopy coherent diagram assigns a space to each manifold and, to
every nonempty string of $n$ composable arrows, an operation parametrized
by $[0,1]^{n-1}$. A face at zero composes the adjacent arrows, and a face
at one composes the two operations. Inserting an identity drops an end
coordinate or joins adjacent coordinates by maximum. These equations
apply in every dimension. The continuity test by simultaneous
reparametrizations includes the cube with its coordinate projections.

A [covering diagram](../Wormholes/SourceCoverShape.lean) is a poset of
subobjects covering the base, with common refinements covering each
overlap. Its [matching space](../Wormholes/SourceCoherentMatching.lean)
consists of homotopy coherent cones. At each chain of $n$ strict
refinements the cone includes an $n$-cube with the specified faces.
`Diagram.IsSheaf` requires the restriction map to this space to be a
weak homotopy equivalence for every covering diagram. It requires neither
hyperdescent on arbitrary hypercovers nor a chosen inverse to each
comparison. The formalization works within this model. It proves
neither a general comparison theorem between models nor a
strictification of weak group actions.

The [construction of bordisms](Bordisms.md#passage-to-fundamental-groupoids)
explains why only a consequence of this descent condition is needed
for gluing.

## Spatial manifolds and bordisms

**What does it mean to preserve $\mathcal X$?** An $\mathcal X$-preserving
local diffeomorphism $f:(M,x)\to(N,y)$ consists of a smooth local
diffeomorphism $f:M\to N$ together with a specified gauge equivalence
between $x$ and $f^*y$. At the level of the bordism 1-category we
retain its class up to higher gauge equivalence. To say that $x$ and
$f^*y$ are gauge equivalent asserts only that such a gauge equivalence
exists. For a sheaf of sets the condition is just $x=f^*y$, with a
unique gauge equivalence when it holds.

An **$\mathcal X$-isomorphism** is an $\mathcal X$-preserving
*diffeomorphism*. For fixed $f$ a diffeomorphism,
[`xIsoOver`](../Wormholes/SourceHigherSheaf.lean) gives exactly these
isomorphisms over $f$. Distinct $\mathcal X$-automorphisms may induce
the identity on points, as for the $2\pi$ rotation of spin frames.

**In Lean.** [Paths](../Wormholes/SourceHigherIdentifications.lean)
from $x$ to $f^*y$ represent gauge equivalences. Homotopies relative
to the endpoints represent higher gauge equivalences between them
(`exists_structurePath`, `xLocalDiffeomorph_eq_iff`).

**Germs of spacetime.** A [germ](../Wormholes/SourceGerm.lean) remembers
a neighborhood of the specified subset up to shrinking. Two maps of
germs agree if their representatives agree on some smaller common
neighborhood, including the class of the gauge equivalence
(`germ_eq_iff`). A [spatial slice](../Wormholes/SourceGermSlice.lean)
carries the germ of spacetime along it and an **arrow of time**, the
coorientation distinguishing future from past. Spatial
$\mathcal X$-isomorphisms preserve that arrow. We use the
[smooth half-space](../Wormholes/SourceSpatialShape.lean) as the
boundary model. In dimension zero the only hypersurface is empty.

A [compact spatial manifold](../Wormholes/SourceHypersurface.lean) has
finitely many connected components by the local half-space charts
and compactness. Hence we can [describe it](../Wormholes/SourceComponentFamily.lean)
by a finite family of connected slices, keeping the original ambient
$\mathcal X$-structure. [`xIsoEquiv`](../Wormholes/SourceComponentEquiv.lean)
identifies $\mathcal X$-isomorphisms of whole spatial manifolds with
bijections on components and $\mathcal X$-isomorphisms on the
corresponding components. This respects identities and composition.

### Hermitian structures and unitary isomorphisms

Conjugation is the [involution](../Wormholes/SourceConjugation.lean)
on $\mathcal X$-manifolds and $\mathcal X$-preserving local
diffeomorphisms over the smooth site. Duality on a spatial manifold
reverses the arrow of time. Following the convention of §3.2,
double conjugation and double duality are identities, and conjugation
commutes with duality. Lean records the corresponding equalities.

A [Hermitian structure](../Wormholes/SourceHermitianObject.lean)
$\rho_B:B\to\overline B^\vee$ as in (3.15)
fixes $B$ [pointwise](../Wormholes/SourceHermitianSlice.lean) and
interchanges the two sides of $B$ in the germ of spacetime.
An $\mathcal X$-isomorphism $u:B\to B'$ is **unitary** precisely when
$\rho_{B'}\circ u=(\overline u^\vee)^{-1}\circ\rho_B$.
See [`lift_unitary_iff`](../Wormholes/SourceHermitianDomain.lean).
[`HermitianChoice`](../Wormholes/SourceHermitianChoice.lean) specifies
the admissible pairs, stable under transport, and conjugation of
these pairs. This implements the choice of preferred Hermitian objects
in [Ferrer et al., Definition 2.1](https://arxiv.org/abs/2403.01651v3).

The functor [`reverseArrowOfTime`](../Wormholes/SpatialBoundaryComparison.lean)
sends an isomorphism $u$ to $(u^\vee)^{-1}$. It is covariant.
The dual of a bordism interchanges its source and target.

### The Pin⁺ convention

Suppressing the identifications of double duals and double conjugates,
we use

$$
 \begin{gathered}
 \rho_{\overline B^\vee}\circ\rho_B=\mathrm{id}_B,\cr
 (\rho_{\overline B}^\vee)^{-1}\circ\rho_B=\theta_B,\cr
 \theta_B^2=\mathrm{id}_B .
 \end{gathered}
$$

The first identity is the [condition on the Hermitian structures](../Wormholes/SourceHermitianChoice.lean).
The second defines the twist. The third [follows](../Wormholes/SourceHermitianIdentities.lean#L85-L100).
In v1 the first two right hand sides are exchanged. Equations
[(3.19)](https://arxiv.org/pdf/2607.01322v1#page=25) and
[(A.3)](https://arxiv.org/pdf/2607.01322v1#page=106) use the first
composite for the twist and (A.6) gives
$\rho_{\overline B}^\vee=\rho_B$.

In [`HermitianData`](../Wormholes/SpatialBoundaryComparison.lean)
the second identity is `inverseDualCompRho_eq_twist`. On passing to
a unitary bordism category the first can equivalently be written
$\overline{\rho_B}\circ\theta_{\overline B}=\rho_{\overline B}$,
the field `UnitaryBordism.hermitian`. See
[`hermitianLaws_iff_conjugatesRho`](../Wormholes/SourcePinPlusIdentities.lean)
and [`hermitianLaws_iff`](../Wormholes/SourceHermitianIdentities.lean).

To compare with v1, insert the same map
$k\colon B\to\overline{\overline B}$ wherever the identification
of $B$ with its double conjugate enters (3.19) = (A.3) and the three
chains of equations in (A.6).
[`equations_iff`](../Wormholes/SpatialHermitianEquations.lean#L45-L91)
shows that they hold precisely for $k=\theta_B$ under
$\overline{\overline B}=B$. Taking the identity for $k$ in those
equations would force $\theta_B=1$. There is no additional choice
of $k$ in the theorem.
[`equations_iff_germ`](../Wormholes/SourceHermitianSlice.lean)
identifies the induced map on the germ of spacetime. The
[stabilization](../Wormholes/PinPlusDeterminant.lean) by $3\det V$
and [calculation on the lifted germ](../Wormholes/PinPlusRhoGermIdentities.lean)
check the convention independently.

**The ket in Proposition A.5.** For $N\colon A\to B$, write
$\lvert N\rangle_{\rm Bord}\colon\varnothing\to B\sqcup\overline A$
for the [ket of (3.31)](Bordisms.md#dagger-traces-and-kets).
With the symmetry displayed, the corresponding correction to (A.32)
at $\mathcal O=N^\dagger$ is

$$
 |\overline{N^\dagger}\rangle_{\mathrm{Bord}}
  =(1_{\overline A}\sqcup\theta_B)\circ s_{B,\overline A}
       \circ|N\rangle_{\mathrm{Bord}} .
$$

[`ketBordism_exchange_twist`](../Wormholes/SourceKetExchange.lean)
keeps the identification of $\overline{\overline B}$ with $B$ explicit.
By (3.24) one can instead twist $\overline A$ before applying the
symmetry. For two odd vectors the twist cancels the Koszul sign,
as checked by [`map_twistedSwap`](../Wormholes/TwistedSymmetryAction.lean).
The symmetry itself remains graded.

### Boundary identifications and naturality of the twist

A [`Region`](../Wormholes/SourceHigherRegions.lean) represents a compact
$\mathcal X$-bordism $N:A\to B$. Its boundary identifications embed
the prescribed germs, with disjoint images of the components covering
the frontier. The arrows of time point inward at $A$ and outward
at $B$. `Region.onto` and `Region.arrow_eq` say that every bordism
has such a representative and that two representatives give the same
bordism precisely when an $\mathcal X$-isomorphism respects **all**
boundary identifications. This is the equivalence of §3.1.

This includes [every boundary identification allowed by §3.1](Bordisms.md#boundary-identifications),
even though the isomorphisms between the spatial manifolds equipped
with their Hermitian structures are unitary.

For each compact region with its boundary identifications,
[`BoundaryTwistsExtend`](../Wormholes/SourceBoundaryTwists.lean) requires
a single $\mathcal X$-automorphism of the germ of spacetime along that
region inducing the twists on **all** boundary components simultaneously.
`twistsExtend_iff_naturality` proves equivalence to (3.23)–(3.24),

$$
 \theta_B\circ N=N\circ\theta_A\qquad\text{for every }N:A\to B.
$$

This is a separate restriction on sources in §3.2.1. Naturality
with respect to unitary isomorphisms alone would not imply it.

With all boundary components regarded as outgoing,
[`UnitaryBordism.twist_invariant`](../Wormholes/UnitaryBordism.lean)
says that applying the twist on all components simultaneously leaves
the bordism unchanged. See
[`twistExtends_iff_naturality`](../Wormholes/SourceTwistNaturality.lean).

### Local time translations

**Assumption in §3.2.1.** The paper assumes an infinitesimal
time translation symmetry of the germ of spacetime. In the metric
example (3.21), $`ds^2=N_B(\vec x)^2\,d\tau^2+g^B_{ij}(\vec x)\,dx^i dx^j`$.
The lapse may depend on $\vec x$. The semigroup parameter $\beta$
measures a change in $\tau$. It agrees with proper length when the
lapse is normalized to one.

**The hypothesis in Lean.** For each admissible connected spatial
manifold $B$, we specify a germ of local time translations preserving
the $\mathcal X$-structure. A [time coordinate](../Wormholes/SourceSliceTimeCollar.lean#L35-L42)
identifies a neighborhood of $B$ homeomorphically with an open
neighborhood of $`\{0\}\times B`$ in $\mathbb R\times B$.
It sends $x\in B$ to $(0,x)$ and respects the two sides.
For each fixed $t$, [translation](../Wormholes/SourceTimeAction.lean#L47-L56) by $t$ is an
$\mathcal X$-preserving local diffeomorphism
$(\tau,x)\mapsto(\tau+t,x)$ on the overlap where both points lie
in the chart. The composition law holds wherever the three times
occur, including the identifications of $\mathcal X$-structures.
The [zero and addition laws on germs](../Wormholes/SourceGermTimeTranslations.lean)
follow. There is no integration theorem here for an arbitrary
derivation of a sheaf.

It suffices to start with $|t|\lt \epsilon$.
[`ShortTimeTranslations`](../Wormholes/SourceSmallAction.lean) restricts to
[the band](../Wormholes/SourceThinCollar.lean) $|\tau|\lt \epsilon/2$.
All other translation domains are empty there, so empty descent
gives their unique maps. `withTranslations_translateOnOverlap` compares with the original
translations. The real index on the partial maps requires no complete flow.

The [compatibility conditions](../Wormholes/SourceSliceAction.lean) are
equations of germs. Reflection by $\rho_B$ takes $t$ to $-t$, and
conjugation takes $t$ to $t$. For each condition,
[a representative on one common neighborhood](../Wormholes/SourceGermEquivariance.lean#L40-L44)
must intertwine all the translations there, including the identifications
of $\mathcal X$-structures. [Translating the time interval](../Wormholes/SourceWindowShift.lean)
preserves both endpoint identifications. No hypothesis requires
arbitrary spatial isomorphisms to preserve a time coordinate, lapse
or choice of translations.

## Continuity of descent and of time translations

[Section 3.1](https://arxiv.org/pdf/2607.01322v1#page=16) specifies a
topology on $\mathcal X$-structures, separable on compact manifolds.
It describes continuous variation of sources and is the topology used
in [Axiom 4.4](https://arxiv.org/pdf/2607.01322v1#page=31). A continuous
family need not give a gauge equivalence between its endpoints.

For example, Riemannian metrics form a sheaf of sets. The only gauge
equivalences on a fixed $M$ are identities. The natural topology for
varying the metric is the $C^\infty$ topology, in which any two
metrics on a closed manifold are joined by linear interpolation.

The proof of
[Proposition B.4](https://arxiv.org/pdf/2607.01322v1#page=112)
invokes “continuity of the gluing of $\mathcal X$-structures”.
The Lean statement makes two geometric compatibility assumptions
explicit, `topologies.descent` and `geometry.continuous`. Neither follows just from
the sheaf condition and separability. Axiom 4.4 concerns $\zeta$
on each fixed compact manifold.

**Topologies in Lean.** [`Variation.onSections`](../Wormholes/SourceHigherTopology.lean#L87-L93)
specifies the topology of §3.1 on the points of $\mathcal X(M)$.
It can differ from the topology of `X.Structures M` used to present
$\mathcal X(M)$.
[`StructurePathTopology`](../Wormholes/SourceStructurePaths.lean) gives
a topology on pairs $(f,p)$ consisting of a local diffeomorphism
and a specified gauge equivalence $p:x\simeq f^*y$. Pass to the quotient
by higher gauge equivalence at fixed $f$. For maps of germs into a fixed
ambient $\mathcal X$-manifold, take the
[final topology over all neighborhoods](../Wormholes/SourceGermTopology.lean).
`maps_ofMaps` also allows starting with a topology on the quotient
by higher gauge equivalence.

**`geometry.continuous`.** [`ContinuousGerm`](../Wormholes/SourceContinuousGerm.lean#L49-L56)
requires continuity on some two-sided neighborhood of zero.
[The condition](../Wormholes/SourceShortCylinderFamily.lean#L52-L69)
is imposed on each component. The interval may vary from one
component to another. The domain germ
along the initial slice $B$ and the ambient $\mathcal X$-manifold
are fixed. As $t$ varies, the image of $B$ and the class of the
gauge equivalence may vary. `continuousGerm_of_paths` gives a
sufficient test on a common neighborhood using representatives
before either quotient.

**`topologies.descent`.** [`ContinuousDescent`](../Wormholes/SourceContinuousDescent.lean#L110-L119)
is continuity **from local data to the global class**. More precisely,

1. Fix a compact Hausdorff space $K$ and a
   [finite compact cover](../Wormholes/SourceCompactCover.lean) by
   disjoint compact pieces and one further compact piece. Their
   intersections are unions of disjoint compact overlaps. Fix the
   incidence maps, the ambient $\mathcal X$-manifold for each piece
   and the domain germs on the overlaps.
2. Vary the embeddings of the pieces in their ambient manifolds and
   the maps from each overlap germ to the two adjacent manifolds.
   The [local data](../Wormholes/SourceGermAtlas.lean) have the topology
   induced by the product of the compact-open and germ topologies.
   Restrict to `EffectiveAtlas`, those data admitting a global
   realization by an $\mathcal X$-manifold with underlying space
   identified with $K$.
3. [`Lift.project_eq`](../Wormholes/SourceAtlasComparison.lean)
   proves that the **$\mathcal X$-isomorphism class over $K$** of
   a realization is unique. The assumption is continuity of the map
   to this class. It requires no continuous choice of representatives.
   The [topology on global classes](../Wormholes/SourceChartedStructures.lean#L82-L105)
   is final with respect to the maps from
   $\mathop{\mathrm{Homeo}}(K,M)\times\mathcal X(M)$ for each closed
   smooth $M$, with the compact-open topology on the homeomorphisms.
   Forgetting the identification with $K$ is proved continuous.

This permits the smooth charts to vary. Continuity of restriction
maps for one fixed smooth manifold by itself would not give this
direction of continuity.

The [argument](Bordisms.md#continuity-for-positive-time) for positive $\beta$
uses these assumptions to derive continuity of the class of the closed
manifold in (B.26). Only then does it use Axiom 4.4.

## Axioms for the partition function

[`X.Closed`](../Wormholes/SourceHigherTopology.lean) is the dependent sum
of compact boundaryless smooth manifolds $M$ and $\mathcal X$-structures
$x\in\mathcal X(M)$. By [`closed_surjective` and `closed_iff`](../Wormholes/SourceHigherReconstruction.lean),
these give all closed bordisms. Two give the same bordism exactly when
there is a diffeomorphism $f:M\to N$ for which $x$ and $f^*y$ are
gauge equivalent.
The [identification](../Wormholes/SourceClosedClasses.lean) respects
the empty manifold, union and conjugation.

| Paper | [Lean hypothesis](../Wormholes/SourceHigherAxioms.lean#L53-L78) |
| --- | --- |
| 4.1, finiteness and isomorphism invariance | The codomain is $\mathbb C$. The values agree on $\mathcal X$-isomorphic manifolds. |
| 4.2, reality | $\zeta(\overline M)=\overline{\zeta(M)}$. |
| 4.3, multiplicativity | $\zeta(\varnothing)=1$ and $\zeta(M\sqcup N)=\zeta(M)\zeta(N)$. |
| 4.4, continuity | On each fixed compact base, $x\mapsto\zeta(M,x)$ is continuous in the [topology of §3.1](#continuity-of-descent-and-of-time-translations). |
| 4.5, reflection positivity | For any finite list of bordisms $M_i:\varnothing\to B$ and any complex coefficients, $\sum_{ij}\overline c_i c_j\zeta(M_{ij})\geq0$ where $M_{ij}$ represents $M_i^\dagger\circ M_j$ as in (4.2)–(4.4). |

[`pairing`](../Wormholes/SourceUnitaryStructure.lean) identifies the
geometric gluing condition for $M_{ij}$ with the overlap (4.2).
Every $M_i$ is represented and these gluings exist, including for
disconnected $B$. The order on $\mathbb C$ in `positive` requires
the sum in (4.4) to be real and nonnegative. In the proof using
fundamental groupoids one can first test its real part. Reality makes the
Gram matrix Hermitian, so its quadratic form is real.
[`iff_descends`](../Wormholes/SourceHigherAxioms.lean#L122-L124) and
[`axioms_iff`](../Wormholes/SourceZetaEquiv.lean) prove both implications.
[`partition_apply`](../Wormholes/SourceHigherReconstruction.lean)
recovers $\zeta$ on every representative.

On passing to closed bordisms the topology is final from the sets of
$\mathcal X$-structures on fixed compact $M$ with the topology of §3.1.
Thus Axiom 4.4 gives continuity on the space of classes. In the
[categorical formulation](../Wormholes/BordismAxioms.lean),
`reality_of_positive` shows that even the two-by-two test in Axiom 4.5
at $B=\varnothing$ implies reality when the quadratic value itself is
required to be real and nonnegative.

## Definition 4.6

In [Definition 4.6](https://arxiv.org/pdf/2607.01322v1#page=33) a
unitary QFT is a non-degenerate, unitary, symmetric monoidal functor
from a unitary bordism category to the category of super-Hilbert
spaces.

A QFT `𝒵` in the theorem is a [`FunctorialQFT`](../Wormholes/FunctorialQFT.lean#L47-L94)
with partition function $\zeta$. Its field `𝒵.evolution` has type
[`EuclideanEvolution`](../Wormholes/EuclideanEvolution.lean#L32-L58).

| Paper | Lean |
| --- | --- |
| State spaces $\widetilde{\mathcal H}_B$ and bounded operators $\widehat N$, (4.5)–(4.6) | `𝒵.evolution.stateSpace B` and `𝒵.evolution.op N` |
| Functoriality (4.7), adjoints (4.10) and the prescribed action on closed manifolds | `𝒵.evolution.comp`, `𝒵.evolution.adjoint` and `𝒵.evolution.scalar` |
| Non-degeneracy (4.8) | `𝒵.evolution.nondegenerate B x` says $\widehat C_B(\beta)x\to x$ in norm for every $x$ as $\beta\downarrow0$. |
| Symmetric monoidality (4.9) | `𝒵.tensor A B` identifies the completed tensor product with $`\widetilde{\mathcal H}_{A\sqcup B}`$. `𝒵.evolution.emptyUnitary` identifies $`\widetilde{\mathcal H}_\varnothing`$ with $\mathbb C$. `𝒵.evolution.one` corresponds to $1$. |
| Super-Hilbert spaces and their symmetry | `𝒵.grade` gives the grading, `𝒵.swap` the Koszul sign. |

The unit, the bordism operators and the tensor identifications are
even. Both unit isomorphisms insert `𝒵.evolution.one`.
The [remaining equations](../Wormholes/FunctorialQFT.lean#L55-L94)
impose naturality and coherence. Apart from the limit in (4.8), no
continuity of the operators in the sources is assumed.
[`𝒵.Iso`](../Wormholes/QFTComparison.lean) uses
[`QFTWithBilinearTensorMap.Preserves`](../Wormholes/UnitaryComparison.lean#L34-L44)
to require compatibility with $1$, all bordism operators, the action
of unitary isomorphisms of spatial manifolds, parity and the tensor
product. `QFTWithBilinearTensorMap` writes the tensor product on pairs of vectors.
[`FunctorialQFT.unitaryTheoryEquiv`](../Wormholes/FunctorialQFTEquiv.lean)
proves equivalence with the formulation using the completed tensor product.

### Unitary isomorphisms and conjugation

**Action of isomorphisms.** For a unitary isomorphism $u:A\to B$,
Lean records `𝒵.map u` in the QFT data and proves that
`𝒵.evolution` determines it uniquely. The proof of
[`existsUnique_relabel` and `map_eq_relabel`](../Wormholes/UnitaryIsoAction.lean)
starts from the following prescription for all $N:X\to A$ and
$x\in\widetilde{\mathcal H}_X$,

$$
 \widehat N x\longmapsto\widehat{u\circ N}\thinspace x .
$$

This preserves inner products even for different $X$, since
$(u\circ N)^\dagger\circ(u\circ N')=N^\dagger\circ N'$.
Both families span dense subspaces by (4.8), using the cylinders
at $A$ and the cylinders at $B$ composed with $u^{-1}$ on the
output. [Equality of Gram matrices](../HilbertKernel/MinimalRealization.lean)
gives a unique unitary $\widehat u$. It is the strong limit of
$\widehat{u\circ C_A(\beta)}$ as $\beta\downarrow0$.
This construction respects identities and composition. It respects
the grading and tensor product when evolution does. The two chosen
families of time translations need not be intertwined by $u$.

**The antiunitary of (4.11).** [`canonical`](../Wormholes/BordismTheorem.lean#L48-L83)
constructs $`\widehat{\mathcal T}_B:\widetilde{\mathcal H}_B\to \widetilde{\mathcal H}_{\overline B}`$ from the non-degenerate
symmetric monoidal $\dagger$-functor. Using (4.9), contract
$\lvert C_B(t)\rangle$ with $x$ in the first factor. The resulting
vector [converges](../Wormholes/CylinderAntiunitary.lean#L82-L114) to $\widehat{\mathcal T}_B x$
as $t\downarrow0$. In an orthonormal basis
of energy eigenstates the thermofield double (5.13) takes the form

$$
 |C_B(\beta/2)\rangle =
 \sum_n e^{-\beta E_n/2}\thinspace |n\rangle\otimes
             \widehat{\mathcal T}_B|n\rangle .
$$

Here the ket on the left is the state in the QFT obtained by
applying the operator of $|C_B(\beta/2)\rangle_{\rm Bord}$ to $1$.
For **any one** $\beta\gt 0$ this equation with positive coefficients
determines the antiunitary uniquely. [`𝒯_matrix_coeff` and `𝒯_one`](../Wormholes/AntiunitaryAtEmpty.lean)
give the corresponding matrix coefficients and
$`\widehat{\mathcal T}_\varnothing(1)=1`$.
The proof gives naturality for all bordisms and
[unitary isomorphisms](../Wormholes/BordismAntiunitary.lean), evenness
and $`\widehat{\mathcal T}_{\overline B}\widehat{\mathcal T}_B=1`$,
including on odd states. `HEq` in `Canonical.square` just accounts
for $\overline{\overline B}=B$.

The target of $\rho_B$ is $\overline B^\vee$.
No identification of $\overline B$ with $B$ is assumed.
As in footnote 27, **if** an $\mathcal X$-isomorphism
$\mathcal R:\overline B\to B$ is given (unitary for the prescribed
Hermitian structures in `𝓡𝒯`), then
$(\widehat{\mathcal R}\widehat{\mathcal T}_B)^2 =\widehat{\mathcal R\circ\overline{\mathcal R}}$.
In [the two cases](../Wormholes/BordismAntiunitary.lean#L113-L133)
$\mathcal R\circ\overline{\mathcal R}=\theta_B$ and
$\mathcal R\circ\overline{\mathcal R}=\mathrm{id}_B$,
the square is $(-1)^{\widehat F_B}$ and $1$, respectively.
When $\mathcal R$ is the identity on points, the paper calls
$\widehat{\mathsf T}=\widehat{\mathcal R}\widehat{\mathcal T}_B$
a time-reversal symmetry.

[Spin–statistics](../Wormholes/BordismStatistics.lean) gives
$\widehat{\theta}_B=(-1)^{\widehat{F}_B}$.
On a bosonic bordism category every state is even.
[`𝒯_tensor`](../Wormholes/BordismAntiunitaryTensor.lean) proves that
under the canonical identifications in (4.9) and
$\overline{A\sqcup B}=\overline A\sqcup\overline B$, for homogeneous
$x,y$,

$$
 \widehat{\mathcal T}_{A\sqcup B}(x\otimes y)
  =(-1)^{|x||y|}\thinspace \widehat{\mathcal T}_A x\otimes
                      \widehat{\mathcal T}_B y .
$$

Equivalently, for arbitrary $x,y$ apply
$\widehat s_{\overline B,\overline A}$ to
$\widehat{\mathcal T}_B y\otimes\widehat{\mathcal T}_A x$.
The sign comes from exchanging the two middle factors in the ket
of a disjoint union. Testing against a short cylinder and using
(4.8) proves the formula on the entire state space.

The symmetry on the completed tensor product is the
[Koszul symmetry](../Wormholes/KoszulBraiding.lean).
[`koszul_square`](../Wormholes/KoszulQFT.lean) verifies the equality
on the completion from the exchange law on homogeneous vectors.

## Reading the Lean statement

The [declaration](../Wormholes/SourceTheorem.lean#L62-L67) in
`Wormholes.Source` has the following type.

```lean
theorem theorem_1_1 {d : ℕ} (X : HigherSheaf.{uManifold,0,0,uSource} (𝓡 d))
    (topologies : X.SourceTopology.{uManifold,0,0,uSource,uBoundary})
    (geometry : HigherSheaf.UnitaryGeometry (halfSpace d) topologies)
    (ζ : X.Closed → ℂ) (hζ : geometry.Axioms ζ) :
    geometry.Conclusion.{uManifold,0,0,uSource,uBoundary,uState,uOtherState,uSum,uTarget,uMorphism} hζ
```

The universes `uManifold` and `uSource` give the sizes of the manifolds and the spaces $\mathcal X(M)$.
The parameters `0,0` refer to the standard real coordinate model.
There is no bound on homotopy degree. The finite boundary index type is in
universe `uBoundary`. Existence uses Hilbert spaces in `max (uManifold+1) uSource (uBoundary+1)`.
The two Hilbert universes `uState,uOtherState` in uniqueness, the sum universe `uSum` of
the completion and the target category universes `uTarget,uMorphism` are independent.

The fields [`baby_universe` and `realization`](../Wormholes/SourceConclusion.lean#L118-L128)
record the construction through $\mathcal C_{\rm BU}$ and the restriction
of its fiber functor to bordisms. After the three assertions,
[`canonical` and `tannaka`](../Wormholes/SourceConclusion.lean#L147-L156)
give the consequences of Definition 4.6 above and the
[comparison with representations](Reconstruction.md#the-representation-category) of $G$.
The last two fields distinguish the [limits of boundary identifications
and of operators](Bordisms.md#two-limits-at-zero).

The [standalone application](../verification/README.md#standalone-application)
prints these definitions and checks the type. To follow the proof,
start with the [construction of the bordism category](Bordisms.md) from $\mathcal X$.

[← Outline](README.md) · [Contents](../README.md#mathematical-account) · [Lean index](../Wormholes/README.md#theorem-11) · [Bordisms and cylinders →](Bordisms.md)
