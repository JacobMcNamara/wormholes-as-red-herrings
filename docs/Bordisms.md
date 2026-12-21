# Bordisms and cylinders

[← Statement and hypotheses](Statement.md) · [Contents](../README.md#mathematical-account) · [Lean index](../Wormholes/README.md#bordisms-and-cylinders) · [The baby universe category →](BabyUniverse.md)

Given $\mathcal X$ with the [topologies and geometry of the theorem](Statement.md#data-and-hypotheses),
how do we obtain the unitary bordism category of §3? In Lean the
answer has three parts.

1. [Gluing](#gluing) uses descent to give a well-defined operation on
   bordisms with identified boundary. It includes self-gluing.
2. [Local time translations](#positive-cylinders) give cylinders
   $C_B(\beta)$ for all $\beta\gt 0$ and allow a short cylinder to be
   cut off a bordism.
3. [Continuity of descent and of the translations](#continuity-for-positive-time)
   gives continuity of the class of the **ordinary** trace of
   $C_B(\beta)$. This last step is independent of $\zeta$.

The [categorical theorem](#the-categorical-theorem) can also be
read on its own by taking the results of these steps as hypotheses.

## Passage to fundamental groupoids

Passing to the fundamental groupoid of each $\mathcal X(M)$ retains the
$\mathcal X$-structures on $M$ and gauge equivalences up to higher gauge
equivalence. The issue is which descent properties survive this passage.

For a cover of $M$ by two open sets, the
[sheaf condition](Statement.md#the-sheaf-of-local-source-data)
identifies $\mathcal X(M)$ with the pullback of the restriction maps
$f,g$ to the overlap. A point specifies an $\mathcal X$-structure on
each open set **and a gauge equivalence on the overlap**. The choice
of this gauge equivalence can affect the gauge equivalence class of
the glued structure.

In the groupoid of descent data the transition on the overlap is the
class of this gauge equivalence. Restriction from the fundamental
groupoid of $\mathcal X(M)$ is essentially surjective since choosing a
representative gives a point of the pullback.

Restriction is also full. For two global structures with transitions
$a,a'$, arrows $u,v$ between their restrictions are compatible precisely
when $`a' f_*(u)=g_*(v)a`$. This equality in the fundamental groupoid
of the overlap means that there exists a higher gauge equivalence
between the two composites of representatives. Choosing one gives an
equivalence in the pullback, hence a global arrow restricting to
**both** prescribed arrows.

Different choices can give distinct global arrows with the same
restrictions. Thus restriction need not be faithful, and objectwise
1-truncation need not preserve the sheaf condition. For disjoint
pieces restriction is faithful. Descent for the empty cover makes
$\mathcal X(\varnothing)$ contractible, so the pullback is a product
and fundamental groupoids preserve products.

**In Lean.**

1. [Restriction to low dimensions](../Wormholes/SourceCoherentRestriction.lean)
   takes the one-arrow maps, two-arrow paths and three-arrow squares.
   The square proves the associativity comparison in path classes.
   [SourceSpaceDiagram](../Wormholes/SourceSpaceDiagram.lean) constructs
   the pseudofunctor of fundamental groupoids with the unit and
   composition isomorphisms.
2. For a cover by two subobjects with overlap, [binary descent](../Wormholes/SourceCoherentExcision.lean)
   identifies the matching space by a homeomorphism with the actual
   homotopy pullback. The restriction of a global $\mathcal X$-structure
   uses the presheaf's composition homotopies on both sides.
3. [Path lifting](../Wormholes/SourcePathSquare.lean) and
   [excision](../Wormholes/SourceSpaceExcision.lean) prove
   [`FullDescent`](../Wormholes/SourceFullDescent.lean).
4. [`GluingDatum.path_iff`](../Wormholes/SourceRelativeDescent.lean) characterizes
   paths of triples with *both* endpoint path classes prescribed.
   A homotopy filling the square above gives a path in the homotopy
   pullback. `GluingDatum.components` gives the exact
   quotient on components. `fixed_side_iff` treats the based homotopy
   fiber with one side fixed. [`gluingClasses_mk`](../Wormholes/SourceHigherIdentifications.lean)
   computes the class of the restrictions of a global $\mathcal X$-structure.

Thus the truncated data used for gluing are derived from every `HigherSheaf`.
The argument needs neither a strict sheaf of groupoids of path classes nor
a fibration condition on restrictions. In particular, the
[model by simplicial lifts](../Wormholes/SourceHigherLifts.lean) and its
presentation hypotheses do not enter the proof.

## Boundary identifications

[`Boundary C`](../Wormholes/SpatialBoundary.lean) describes a finite
disjoint union of objects of a groupoid $C$. In the application the
objects of $C$ are connected spatial $\mathcal X$-manifolds with a
Hermitian structure, and the arrows are unitary isomorphisms.
`Boundary.ComponentwiseIso` records an isomorphism by a permutation of the
components and an isomorphism on each component. These isomorphisms
act by changing boundary identifications. This does not require
a cylinder of length zero.

To specify a bordism, first regard all its boundary components as
outgoing. Let $R:D\to\mathrm{Boundary}(C)$ assign to a region its
boundary. Write $P(B)$ for the classes of pairs $(M,\phi:B\to RM)$,
where $\phi$ is an isomorphism. The equivalence relation in
[`OutgoingIsoClass`](../Wormholes/GermOutward.lean) identifies $(M,\phi)$
and $(M',\phi')$ if there is an isomorphism $h:M\to M'$ with
$R(h)\circ\phi=\phi'$. See `present_eq`.

For $N:A\to B$ regard the incoming $A$ as outgoing with the
opposite arrow of time. Thus [`BordismIsoClass`](../Wormholes/SpatialOutwardEnds.lean)
uses $P(B\sqcup A^\vee)$. Here the equivalence relation is
$\mathcal X$-isomorphism relative to the boundary (§3.1). The
bordism class $[A]\in\Omega_{d-1}^{\mathcal X}$ in (3.34)–(3.35)
refers to an object and enters the grading [discussed in §7](BabyUniverse.md#completion-and-sectors).

Why does requiring $\phi$ to be unitary still allow **all** the
boundary identifications of §3.1? The [region](../Wormholes/SourceGermCatalogue.lean#L40-L52)
already includes the maps of the boundary germs into spacetime.
These maps use the [underlying spatial manifolds](../Wormholes/SourceUnitaryStructure.lean#L52-L74),
forgetting the Hermitian structures. At fixed $B$,
[`allBoundaryIdentifications`](../Wormholes/SourceAllBoundaryIdentifications.lean#L91-L98)
proves that forgetting those structures induces a bijection on the
classes of bordisms. One can therefore
[change the boundary identification](../Wormholes/SourceAllBoundaryIdentifications.lean#L100-L115)
by any $\mathcal X$-isomorphism. For a unitary isomorphism this agrees
with the action above.

## Gluing

**Disjoint union (3.4).** [Empty descent](../Wormholes/SourceEmpty.lean)
and [descent on disjoint open sets](../Wormholes/SourceSum.lean)
give the empty $\mathcal X$-manifold and disjoint unions. They
induce the corresponding operations on [germs](../Wormholes/SourceGermSum.lean)
and [bordisms with identified boundary](../Wormholes/SourceGermCatalogueUnion.lean).
Here uniqueness of the comparison holds. The universal properties
give the unit, associativity and symmetry isomorphisms.

**Gluing two bordisms (3.1)–(3.2).** Shrink the neighborhoods of
the compact regions so that the boundary identifications determine
the class of a gauge equivalence between the two $\mathcal X$-structures
on an open neighborhood of the common boundary.
[SourceJoinShrink](../Wormholes/SourceJoinShrink.lean) and
[SourceJoinExists](../Wormholes/SourceJoinExists.lean) ensure the
result is Hausdorff, which can fail for arbitrary gluing along
an open set. [SourceGermSpan](../Wormholes/SourceGermSpan.lean)
glues the $\mathcal X$-structures using these transition data and
[SourceWeakPushout](../Wormholes/SourceWeakPushout.lean) extends compatible pairs of maps.
[`GluedRegions.comparison`](../Wormholes/SourceJoinedComparison.lean) compares
two results. Extensions in both directions induce inverse maps of
points because the pieces cover. The
[criterion for compact germs](../Wormholes/SourceGermInjective.lean)
then makes this comparison an $\mathcal X$-isomorphism. Invertibility
can be detected on points here, even though equality of
$\mathcal X$-preserving maps generally cannot.

**Gluing two parts of the boundary of one manifold.**
[SourceSelfGluing](../Wormholes/SourceSelfGluing.lean)
cuts the region in two so the boundary components being identified
lie in separate pieces. Glue along the cut and along the proposed
identification simultaneously. The resulting map coequalizes the two
maps of germs, including the identifications of $\mathcal X$-structures.
Its point fibers are precisely those prescribed by gluing.
[`SelfGluing.comparison`](../Wormholes/SourceSelfGluingCut.lean) chooses a common cut
for two results and gives an $\mathcal X$-isomorphism relative to any
specified compact subset away from the gluing locus. In particular
it preserves all surviving boundary identifications.
[SourceSelfGluingRemainingBoundary](../Wormholes/SourceSelfGluingRemainingBoundary.lean) identifies
the remaining frontier.

**Coherence.** For [finite families](../Wormholes/SourceSelfGluingRelation.lean),
[gluing](../Wormholes/SourceGluePair.lean),
[changes of boundary identification](../Wormholes/SourceGluingChangeBoundaryIso.lean),
[iteration](../Wormholes/SourceSuccessiveGluing.lean) and
[disjoint union](../Wormholes/SourceGluingDisjointUnion.lean)
give the five [contraction laws](../Wormholes/SourceBoundaryGluing.lean).

Gluing includes two boundary components of a **single** bordism, as
in the super-trace (3.27). Composition of two bordisms in a non-unital
category does not specify this operation. In
[`GluingByPairs.actionEquiv`](../Wormholes/GluingByPairsEquiv.lean)
Lean proves that all the gluing operations can equivalently be given by
the symmetric, associative and unital product
$P(A)\times P(B)\to P(A\sqcup B)$ and contractions

$$
 P(A\sqcup(U\sqcup U^\vee))\longrightarrow P(A).
$$

The [five equations](../Wormholes/GluingByPairs.lean) are gluing along
$\varnothing$, naturality in the boundary identifications, interchange
of $U$ with $U^\vee$, successive gluing versus gluing along a disjoint
union, and compatibility with adjoining a disjoint factor. This is
how Lean implements self-gluing and the partial composition used in
Proposition A.6. [`bordismGluing`](../Wormholes/UnitaryBordism.lean) and
[`coherent`](../Wormholes/UnitaryBordismCollars.lean) derive the identities
for composition, symmetry, trace, dagger and the ket of a bordism.

[Conjugation on representatives](../Wormholes/SourceUnitary.lean)
is compatible with gluing. The resulting
[unitary structure](../Wormholes/SourceUnitaryStructure.lean) supplies
the following data.

[`UnitaryBordism`](../Wormholes/UnitaryBordism.lean) records disjoint union,
gluing and conjugation. `Union` makes disjoint union compatible with
restriction to the boundary. `RegionConjugation` is the involution on regions
inducing conjugation on the boundary, and `ConjugationDisjointUnion` identifies
the conjugate of a disjoint union with the disjoint union of the
conjugates. `covariant` requires conjugation to preserve composition.
[`BoundaryFunctor.PairGluing.unitary`](../Wormholes/GluingElementsUnitary.lean)
gives another presentation from the sets $P(B)$ with their
isomorphism actions and gluing operations.

The [proof using gluing diagrams](#gluing-diagrams) below gives
details of the equivalence between the two descriptions.

## Dagger, traces and kets

More generally
[`partialDual`](../Wormholes/GluingRigidity.lean) implements (3.10),

$$
 \mathrm{Hom}(A\sqcup B,X)\simeq
 \mathrm{Hom}(A,X\sqcup B^\vee).
$$

The maps `partial_natural` and `reverse_compose` express compatibility
with isomorphisms and gluing. Passing from this presentation of a
bordism to its ket also uses $\rho_A$, as in (3.31) below.

**Proposition A.1.** With the
[transported Hermitian structure](../Wormholes/SourceHermitianChoice.lean#L41-L57)
on $\overline B^\vee$, [the map](../Wormholes/SourceHermitianChoice.lean#L171-L175) $\rho_B$
is itself a unitary isomorphism. The dagger of $N:A\to B$ is
$N^\dagger=\rho_A^{-1}\circ\overline N^\vee\circ\rho_B$, (3.17).
[`dagger_change` and `dagger_involutive`](../Wormholes/SpatialOutwardDagger.lean)
give the action on boundary identifications and the square.
`GluingAction.reflection` and
[`dagger_tensor`](../Wormholes/SpatialOutwardDaggerTensor.lean) give reversal
of composition and compatibility with disjoint union.

**Propositions A.2–A.3 and Corollary A.4.** [The super-trace](../Wormholes/GluingCompositionTrace.lean)
glues the incoming boundary directly to the outgoing one. The
[ordinary trace](../Wormholes/SpatialOutwardGluing.lean) inserts $\theta_A$,
as in (3.27)–(3.28). For $N:A\to B$ first precompose with $\rho_A^{-1}$
and then apply partial duality. This gives
[`ketBordism`](../Wormholes/SpatialKetBordism.lean),
$|N\rangle_{\mathrm{Bord}}:\varnothing\to B\sqcup\overline A$ in (3.31).
The [ket of a disjoint union](../Wormholes/SpatialKetDisjointUnion.lean#L72-L81)
is the disjoint union of the kets with the boundary components reordered.
[`ketBordism_pairing`](../Wormholes/UnitaryBordism.lean) proves, before applying $\zeta$,

$$
 \langle N_1\mid N_2\rangle_{\mathrm{Bord}} =
 \mathop{\mathrm{tr}}\nolimits_{\mathrm{Bord}}(N_1^\dagger\circ N_2).
$$

[`tracePairing_star` and `tracePairing_dag`](../Wormholes/TracePairingData.lean)
give Hermiticity and compatibility with the dagger.
[`close_dagger`](../Wormholes/BordismContinuity.lean) proves the formula for
the trace of the adjoint by cutting off a positive cylinder.

**Proposition A.5.** The [Pin⁺ convention](Statement.md#the-pin-convention)
changes (A.32) by a twist on one of the two outputs. This is the
identity used in exchanging the factors of a ket.

**Proposition A.6.** For $N_1:B_1\to B_2$ and $N_2:B_2\to B_3$,
[`composeLeft_ketBordism` and `composeRight_ketBordism`](../Wormholes/GluingKetComposition.lean)
give (A.37),

$$
 \begin{gathered}
 |N_2\circ N_1\rangle_{\mathrm{Bord}}
  =N_2\circ_{B_2}|N_1\rangle_{\mathrm{Bord}}\cr
  =(\overline{N_1})^\dagger\circ_{\overline{B_2}}|N_2\rangle_{\mathrm{Bord}} .
 \end{gathered}
$$

[`GluingAction.ketBordism_comp`](../Wormholes/GluingNaturality.lean) gives the
corresponding formula for gluing at both outputs.

## Positive cylinders

The [local time translations](Statement.md#local-time-translations)
are defined where the chart overlaps its translate. The cylinders of
(3.22) can have arbitrary positive length in this time coordinate.

Compactness gives a uniform interval of parameters
for the [short cylinders](../Wormholes/SourceShortCylinderRegion.lean). The
[two boundary identifications](../Wormholes/SourceShortCylinder.lean)
are the initial one and its translate. Finiteness of the components
allows a common interval. [Gluing adjacent cylinders](../Wormholes/SourceShortAppend.lean)
uses the local composition law. The [adjoint](../Wormholes/SourceShortDagger.lean)
and [conjugation](../Wormholes/SourceShortConjugate.lean) identities hold
on this interval. We can [cut off short cylinders](../Wormholes/SourceShortExtraction.lean)
at every outgoing component of any $N:A\to B$ simultaneously, away
from the incoming boundary. [Gluing them back](../Wormholes/SourceReglueCylinders.lean)
recovers $N$.

[Dyadic subdivision](../Wormholes/SourceLocalProduct.lean) extends
the cylinders uniquely by repeated halving and doubling. The
[semigroup law](../Wormholes/SourcePositiveProduct.lean) holds for
all $\beta_1,\beta_2\gt 0$. [SourcePositiveTime](../Wormholes/SourcePositiveTime.lean)
proves self-adjointness,
$C_B(\beta)=C_B(\beta/2)^\dagger\circ C_B(\beta/2)$, and the
factorization $N=C_B(t)\circ N'$ for some $t\gt 0$. Compatibility
with disjoint union and conjugation extends by doubling in
[SourceCylinders](../Wormholes/SourceCylinders.lean).

For independence of representatives, [`translationGerm`](../Wormholes/SourceTranslationGerm.lean)
takes the germ at $t=0$ of the translated inclusion of $B$ into
the original ambient $\mathcal X$-manifold. Its images for
$0\le t\le\beta$ recover the short cylinder. If the translation
germs agree, `compare_shortCylinder` gives an $\mathcal X$-isomorphism
respecting both boundary identifications for sufficiently small $\beta$.
[`SameGerms.cylinders`](../Wormholes/SourceCylinderGerm.lean) proves equality
of the resulting bordisms for **all** $\beta\gt 0$.

The field [`cut`](../Wormholes/BordismCollars.lean) records the
factorization of $N$. The semigroup law then allows any shorter
cylinder, and the dagger gives the corresponding statement at the
incoming boundary. The categorical theorem requires `cut` in addition
to the semigroup law. The
[identities for gluing cylinders](../Wormholes/UnitaryBordismCollars.lean)
follow from these properties.

## Continuity for positive time

The closed $\mathcal X$-manifold in
[(B.26)](https://arxiv.org/pdf/2607.01322v1#page=115) is

$$
 S^1_\beta\times B:=\mathop{\mathrm{tr}}\nolimits_{\rm Bord}(C_B(\beta)),
 \qquad \beta>0.
$$

The ordinary trace includes the twist $\theta_B$ of (3.28), giving
the anti-periodic spin structure when appropriate. Identifying the
ends directly gives the super-trace. To prove continuity of the class
of the ordinary trace it is important to keep track of the
$\mathcal X$-structure, including the transition data on the overlaps.

**Vary a short part of the cylinder.** Locally write $\beta=a+b$ with
$a$ in an open interval of short positive parameters and $b\gt 0$ fixed.
[`ShortCylinderFamily.glues`](../Wormholes/SourceThermalOverlap.lean)
expresses the ordinary trace of $C_B(\beta)$ by gluing $C_B(a)$
to a fixed complement with parameter $b$ carrying the twist
$\theta_B$ of (3.28). On each component $B_i$ the fixed parameters
$[0,1]\times B_i$ specify the points $(sa,x)$ in the time chart.
[Both endpoint formulas](../Wormholes/SourceCylinderParametrization.lean) hold.
This is a topological parametrization only. The proof never pulls
back $\mathcal X$-structures by it. The transition data on the
overlaps come from the initial inclusion and the actual translation
by $a$, with the fixed boundary identifications on the other side.

**Use a fixed compact cover.** The
[continuity of the time translations](Statement.md#continuity-of-descent-and-of-time-translations)
gives continuity of the [outgoing identification](../Wormholes/SourceShortCylinderFamily.lean).
The domain germ and ambient manifold stay fixed, even though the
image of the slice moves.

[`fixedParameters`](../Wormholes/SourceCylinderFixedCover.lean) treats
the whole family of components.
[`GluingRepresentative.cover`](../Wormholes/SourceFixedCover.lean)
and [`continuous_of_descent`](../Wormholes/SourceContinuityOfGluing.lean)
give a common compact cover and apply `topologies.descent`.
[`continuous_thermalClass` and `thermal`](../Wormholes/SourceThermal.lean#L99-L124)
give continuity of the class of the closed $\mathcal X$-manifold
for every $\beta\gt 0$.

**Evaluate $\zeta$.** By [Axiom 4.4](Statement.md#axioms-for-the-partition-function)
the induced function on closed bordisms is continuous. Composition
gives continuity of $\beta\mapsto\zeta(S^1_\beta\times B)$ for
$\beta\gt 0$. No closed manifold at $\beta=0$ is required.

The [results for families of bordisms](BabyUniverse.md#continuity-for-families-of-bordisms)
in Propositions B.4–B.5 use a hypothesis about the overlaps of a
family. Theorem 1.1 uses the argument above for the particular
closed manifolds in (B.26). It does not assume continuity of all such
families.

## Two limits at zero

Let $u:B\to D$ be a unitary isomorphism of spatial manifolds. Use the
convention of §3.1 about composition with an isomorphism. Consider
$u\circ C_B(t)$ and $C_D(t)\circ u$ for $t\gt 0$. These bordisms may
differ since $u$ need not intertwine the chosen time translations.

1. [`BoundaryGermLimit`](../Wormholes/SourceBoundaryGermLimit.lean) is
   geometric. The two maps of germs from the zero slice into the
   fixed ambient spacetime extend to $t=0$. Precompose their values at
   zero with the initial and final chart identifications $i,o$.
   The unique map intertwining the resulting germs is $o^{-1}\circ i$.
   [This uniqueness](../Wormholes/SourceBoundaryGermLimit.lean#L83-L119)
   requires no Hausdorff assumption on the topology on germs.
   Using the translations at $B$ with $o=u^{-1}$,
   or at $D$ with $i=u$, gives $u$ in both cases. The proof works
   componentwise, including the permutation of components.
2. [`tendsto_cylinderRelabelOutgoing` and `tendsto_cylinderRelabelIncoming`](../Wormholes/SourceRelabeledCylinder.lean)
   are statements about **operators**. By non-degeneracy (4.8),
   both operators tend strongly to $\widehat u$ on every vector
   in $\widetilde{\mathcal H}_B$. For a spatial $\mathcal X$-isomorphism,
   `tendsto_xIso` uses the induced Hermitian structure on the target.
   [`tendsto_whole`](../Wormholes/SourceWholeLimit.lean) treats an
   isomorphism of whole hypersurfaces. There is no assertion of
   convergence in operator norm.

These are the last two [fields of `Conclusion`](../Wormholes/SourceConclusion.lean#L157-L167).
The geometric limit and the strong operator limit are both distinct
from the positive-time continuity of closed manifolds in (B.26).

## The categorical theorem

At this point all the inputs to the
[categorical theorem](../Wormholes/CategoricalReconstruction.lean#L64-L71)
are available.

| Input | Construction from the hypotheses of Theorem 1.1 |
| --- | --- |
| [`UnitaryBordism`](../Wormholes/UnitaryBordism.lean) | [Disjoint union, gluing and conjugation](../Wormholes/SourceUnitaryStructure.lean) with the twist natural across every bordism. |
| [`Cylinders`](../Wormholes/UnitaryBordism.lean#L129-L132) | [Self-adjoint positive-time cylinders](../Wormholes/SourceCylinders.lean) with the [semigroup and cutting laws](../Wormholes/BordismCollars.lean#L30-L42), compatible with disjoint union and conjugation. |
| Topology on closed bordisms and [`Thermal`](../Wormholes/BordismCollars.lean#L78-L80) | [Continuity of the class of the ordinary trace](../Wormholes/SourceHigherReconstruction.lean#L101-L107), proved before applying $\zeta$. |
| [`Axioms`](../Wormholes/BordismAxioms.lean#L35-L52) | [Axioms 4.1–4.5](Statement.md#axioms-for-the-partition-function) pass to classes. [`Axioms.partition`](../Wormholes/BordismAxioms.lean#L131-L140) produces a [`PartitionFunction`](../Wormholes/PartitionFunction.lean#L47). [`partition_apply`](../Wormholes/SourceHigherReconstruction.lean#L111-L120) recovers the original value on every representative. |

[`Translations.reconstruction`](../Wormholes/SourceGeometricTheorem.lean#L57-L64)
applies this theorem. It gives both a
[realization by a fiber functor](../Wormholes/BordismFiber.lean#L45-L64)
and [the three assertions](../Wormholes/BordismTheorem.lean#L89-L105).
The next chapter explains the
[construction of the category on which the fiber functor is defined](BabyUniverse.md).
The rest of this chapter can be read independently.

## Further details and variants

### Gluing diagrams

A [gluing diagram](../Wormholes/BordismGluingDiagrams.lean) specifies
which components to identify and how. Each gluing identifies two
components with opposite [arrows of time](../Wormholes/SpatialForgetArrowOfTime.lean).

* The [matching](../Wormholes/GluingMatching.lean) records a [mate](../Wormholes/GluingMatchedPairs.lean)
  and an isomorphism for each component. Its [form](../Wormholes/GluingMatchingShape.lean)
  lets us [list the unglued components and the pairs to be glued](../Wormholes/GluingDecomposition.lean).
  [Comparing the maps on components](../Wormholes/GluingBoundaryMaps.lean) determines
  [composition (3.2) and the super-trace (3.27)](../Wormholes/GluingCompositionTrace.lean).
  Maps from a test object $K$ to $B$ and to $B^\vee$
  [distinguish the two arrows of time](../Wormholes/GluingComponentTests.lean) and
  [detect the actual boundary isomorphisms](../Wormholes/GluingMatchingSeparate.lean).
* [Classification of the diagrams](../Wormholes/GluingMatchingClassification.lean) uses
  an [ordering of the pairs](../Wormholes/GluingMatchingOrder.lean) and
  [the isomorphism for each pair](../Wormholes/GluingMatchingTransport.lean).
  The [invertible diagrams](../Wormholes/GluingMatchingIso.lean) are precisely changes
  of boundary identification. [Factoring changes of ordering](../Wormholes/GluingByPairsFactor.lean)
  proves independence of choices in [gluing one pair](../Wormholes/GluingByPairs.lean).
  [Disjoint union](../Wormholes/GluingByPairsTensor.lean) gives the
  [action of a general diagram](../Wormholes/GluingByPairsAction.lean).
* [Applying the diagrams to bordisms](../Wormholes/GluingAction.lean) gives
  [associativity](../Wormholes/GluingComposition.lean), [interchange](../Wormholes/GluingInterchange.lean),
  the [super-trace identities](../Wormholes/GluingSupertrace.lean) and
  [partial duality](../Wormholes/GluingRigidity.lean) (3.10).
  The [ket and bra bordisms](../Wormholes/GluingKetBra.lean) give the
  [trace pairing](../Wormholes/GluingTracePairing.lean) (3.32). See also
  [naturality of the ket and contravariance of the adjoint](../Wormholes/GluingNaturality.lean)
  and the [comparison of two successive gluings](../Wormholes/GluingChain.lean).

For a set-valued functor of the outgoing boundary, see its
[groupoid of elements](../Wormholes/GluingElements.lean),
[conjugation](../Wormholes/GluingElementsMirror.lean), [disjoint union](../Wormholes/GluingElementsTensor.lean)
and the [equivalent descriptions of gluing](../Wormholes/GluingElementsEquiv.lean).
[Composition](../Wormholes/GluingElementsComposition.lean) glues the common boundary.
[Covariance under conjugation](../Wormholes/GluingElementsCovariant.lean) gives the
compatibility needed for a [unitary bordism category](../Wormholes/GluingElementsUnitary.lean).

### Alternative continuity hypotheses

There is another way to prove continuity of the ordinary trace.
It uses a topology on preparations as well as on closed bordisms.

The theorem [`theorem_1_1_of_gluing`](../Wormholes/CategoricalReconstruction.lean)
assumes continuity of $M\mapsto M^\dagger\circ M$ on bordisms
$\varnothing\to A$ and of $\beta\mapsto |C_B(\beta)\rangle_{\rm Bord}$
for $\beta\gt 0$. [`double_half` and `thermal_of_double`](../Wormholes/BordismContinuity.lean)
identify the trace with the double of
$|C_B(\beta/2)\rangle_{\rm Bord}$ and deduce `Thermal`.

The proof from $\mathcal X$ uses the fixed compact cover, independently
of this alternative.

### Which regularity is essential?

There is a [stronger categorical theorem](../Wormholes/CategoricalThermal.lean)
when no topology on closed bordisms is prescribed. Assume
`ScalarAxioms` (4.1–4.3 and 4.5).
The following conditions are equivalent, and each suffices for the
fiber functor and all three conclusions.

1. For every $B$, $\beta\mapsto\zeta(S^1_\beta\times B)$ is continuous for $\beta\gt 0$.
2. For each $B$ there are $0\lt a\lt b$ and $L\in\mathbb R$ with
   $\mathop{\mathrm{Re}}\zeta(S^1_\beta\times B)\le L$ for $a\lt \beta\lt b$.
3. For every $B$ and every $M:\varnothing\to B$,
   $\zeta(M^\dagger\circ C_B(\beta)\circ M)$ tends to
   $\zeta(M^\dagger\circ M)$ as $\beta\downarrow0$.

In [`ThermalBound`](../Wormholes/ThermalBound.lean) the universal kets
$|C_B(s)\rangle$ and $|C_B(t)\rangle$ have inner product $\zeta(S^1_{s+t}\times B)$.
Thus the thermal partition function is real and nonnegative. Squared distances between
kets give midpoint convexity. The Bernstein–Doetsch argument on
the [positive half-line](../EuclideanSemigroup/Midpoint.lean) for
[these functions](../EuclideanSemigroup/Hankel.lean) gives continuity
from the bound on one interval.

In [`thermalBound_of_diagonalLimit`](../Wormholes/BordismRegularity.lean)
apply (3) at $B\sqcup\overline B$ to
$M=|C_B(1/2)\rangle_{\rm Bord}$. The inserted cylinder contributes
$\beta$ at each end, giving $\zeta(S^1_{1+2\beta}\times B)$, hence (2).
Conversely, (1) gives strong convergence of the universal cylinder
operators, implying (3). The lemma `diagonalLimit_of_evolution`
already gives (3) for bounded linear evolution $T$ on normed spaces
respecting composition, a vector $\omega$ and a continuous linear
functional $\varepsilon$ at $\varnothing$, provided
$\varepsilon(T(M)\omega)=\zeta(M)$ for closed $M$ and the cylinders
converge to the identity on the vectors $T(N)\omega$.

[`compatible_topology_iff`](../Wormholes/BordismAxioms.lean) uses the
topology induced by $\zeta$ on closed bordisms. This proves existence
of a suitable topology. The theorem from $\mathcal X$ uses the
given topology on $\mathcal X$-structures throughout.

### Universes in the categorical theorem

For the categorical theorem, connected spatial
objects are in `Type u` and their isomorphisms in `Type v`. A finite
family is indexed in `Type w`. Objects of the groupoid of bordisms
before choosing boundary identifications are in `Type i`. These give
the Hilbert universe `max (w+1) u v i` in (a). The universe of direct
sums in the completion is independent. Parts (b) and (c) quantify over
arbitrary Hilbert universes. None of these choices imposes a bound on
the dimension of a Hilbert space.

[← Statement and hypotheses](Statement.md) · [Contents](../README.md#mathematical-account) · [Lean index](../Wormholes/README.md#bordisms-and-cylinders) · [The baby universe category →](BabyUniverse.md)
