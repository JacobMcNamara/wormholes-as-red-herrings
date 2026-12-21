# From the paper to Lean

[Contents](../README.md) · [Outline of the proof](../docs/README.md) · [Checking the proof](../verification/README.md)

For a particular result, look up its number in the [index](#index-by-section-of-the-paper).
To follow the proof from its first line, begin with the three occurrences
of `theorem_1_1` below. Each Lean link opens a source file. Where a link
highlights a passage, the definitions and intermediate results it uses
are often in the same file or in the files imported at the top.

[Theorem 1.1](#theorem-11) · [Bordisms and cylinders](#bordisms-and-cylinders) · [The baby universe category](#the-baby-universe-category) · [Reconstruction](#reconstruction) · [Further results and variants](#further-results-and-variants) · [Imports and files](#imports-and-files)

## Theorem 1.1

In `SourceTheorem.lean` the expression between the final `:` and `:=`
gives the conclusion, `geometry.Conclusion` applied to `hζ`. The one
line after `:=` is the proof. It invokes a second theorem of the same
name in a different namespace.

1. [`Wormholes.Source.theorem_1_1`](SourceTheorem.lean#L62-L67)
   states the result for $\mathcal X$ and $\zeta$. It calls
   `geometry.theorem_1_1`.
2. [`geometry.theorem_1_1`](SourceConclusion.lean#L169-L177) proves
   the fields of [`Conclusion`](SourceConclusion.lean#L118-L167).
   To follow the proof, open
   [`geometry.via_baby_universe`](SourceHigherReconstruction.lean#L134-L138).
   Here the hypotheses on continuity enter together with the passage of
   the axioms to classes. [`Translations.reconstruction`](SourceGeometricTheorem.lean#L55-L64)
   applies the categorical theorem to the constructed bordism category.
3. [`Wormholes.UnitaryBordism.Cylinders.theorem_1_1`](CategoricalReconstruction.lean#L57-L71)
   takes the bordism category and cylinders as given. It constructs a
   [fiber functor](BordismFiber.lean#L45-L64) and passes its restriction
   to [`ofTheory`](BordismTheorem.lean#L103-L112), which combines the
   three assertions.

| Part | Statement in Lean | Key steps in the proof |
| --- | --- | --- |
| [(a) Existence](../docs/Reconstruction.md#existence) | [`existence`](SourceConclusion.lean#L129-L135) | [QFT from the fiber functor](BordismFiber.lean#L56-L64) · [Closed values](SourceHigherReconstruction.lean#L140-L144) |
| [(b) Unitary isomorphism](../docs/Reconstruction.md#unitary-isomorphism) | [`uniqueness`](SourceConclusion.lean#L136-L143) | [Isomorphism from a character](SliceReconstruction.lean#L63-L98) · [Antiunitaries](QFTComparison.lean#L64-L67) |
| [(c) Invariant states](../docs/Reconstruction.md#invariant-states) | [`invariance`](SourceConclusion.lean#L144-L146) · [Equality of subspaces](SourceConclusion.lean#L99-L106) | [Proof for all spatial manifolds, including disconnected ones](InvariantStates.lean#L78-L101) · [Passage to preparations](SourceConclusion.lean#L108-L114) |

The [statement and hypotheses](../docs/Statement.md) explain the five
arguments and all the fields of `Conclusion`. For a use of the result
with just one import, see the [standalone application](../verification/source/check-statement.txt).

## Index by section of the paper

The first column opens the corresponding page of arXiv:2607.01322v1.
The second leads to the mathematical account. The third leads to the
formal definitions and proofs. Open the lists below the tables for
more intermediate results.

The index follows the paper, including results proved separately from
Theorem 1.1. For example, Theorem 5.3 characterizes Hilbert-space
factorization. The proof of Theorem 1.1 works whether or not (5.12)
is surjective. To follow just that proof, use the [three steps above](#theorem-11).

### Bordisms and cylinders

| Paper | Explanation | Lean |
| --- | --- | --- |
| [§3.1](https://arxiv.org/pdf/2607.01322v1#page=16) | [Sheaf of local source data](../docs/Statement.md#the-sheaf-of-local-source-data) | [Definition](SourceHigherSheaf.lean#L34-L52) · [Descent](SourceCoherentExcision.lean#L45-L58) |
| [§3.1](https://arxiv.org/pdf/2607.01322v1#page=16) | [Spatial manifolds and boundary identifications](../docs/Statement.md#spatial-manifolds-and-bordisms) | [Slices](SourceGermSlice.lean#L35-L49) · [Bordisms](SourceHigherRegions.lean#L56-L90) |
| [§3.1](https://arxiv.org/pdf/2607.01322v1#page=16) | [Gluing and self-gluing](../docs/Bordisms.md#gluing) | [Two bordisms](SourceJoinedComparison.lean) · [One bordism](SourceSelfGluing.lean#L79-L100) · [Equivalence](GluingByPairsEquiv.lean#L93-L99) |
| [(3.10)](https://arxiv.org/pdf/2607.01322v1#page=21) | [Partial duality](../docs/Bordisms.md#dagger-traces-and-kets) | [Bijection](GluingRigidity.lean#L32-L45) · [Naturality](GluingRigidity.lean#L96) |
| [(3.15)–(3.17)](https://arxiv.org/pdf/2607.01322v1#page=23) | [Hermitian structures](../docs/Statement.md#hermitian-structures-and-unitary-isomorphisms) | [Unitary isomorphism](SourceHermitianObject.lean#L62-L75) · [Geometric criterion](SourceHermitianDomain.lean#L61-L68) · [Dagger](SpatialOutwardDagger.lean) |
| [(3.19)](https://arxiv.org/pdf/2607.01322v1#page=25) and [Appendix A](https://arxiv.org/pdf/2607.01322v1#page=106) | [Pin⁺ convention](../docs/Statement.md#the-pin-convention) | [Hypothesis](SourceHermitianChoice.lean#L102-L116) · [Comparison with (A.3) and (A.6)](SpatialHermitianEquations.lean#L45-L91) |
| [(3.22)](https://arxiv.org/pdf/2607.01322v1#page=27) | [Time translations and cylinders](../docs/Bordisms.md#positive-cylinders) | [Hypotheses](SourceSliceAction.lean#L43-L52) · [Cutting](SourceShortExtraction.lean) · [Cylinders](SourceCylinders.lean#L79-L90) |
| [(3.23)–(3.24)](https://arxiv.org/pdf/2607.01322v1#page=27) | [Naturality of the twist](../docs/Statement.md#boundary-identifications-and-naturality-of-the-twist) | [Extension](SourceBoundaryTwists.lean#L48-L53) · [Equivalence](SourceBoundaryTwists.lean#L71-L76) |
| [(3.27)–(3.32)](https://arxiv.org/pdf/2607.01322v1#page=28) | [Traces and kets](../docs/Bordisms.md#dagger-traces-and-kets) | [Super-trace](GluingCompositionTrace.lean) · [Trace](SpatialOutwardGluing.lean) · [Pairing](UnitaryBordism.lean#L121-L127) |
| [(A.32)](https://arxiv.org/pdf/2607.01322v1#page=109) | [Exchanging the outputs of a ket](../docs/Statement.md#the-pin-convention) | [Corrected identity](SourceKetExchange.lean#L81-L93) · [Koszul sign](TwistedSymmetryAction.lean) |
| [Axioms 4.1–4.5](https://arxiv.org/pdf/2607.01322v1#page=30) | [Partition function](../docs/Statement.md#axioms-for-the-partition-function) | [Hypotheses](SourceHigherAxioms.lean#L53-L78) · [Passage to classes](SourceZetaEquiv.lean#L37-L46) |
| [Definition 4.6](https://arxiv.org/pdf/2607.01322v1#page=33) | [Unitary functorial QFT](../docs/Statement.md#definition-46) | [Evolution](EuclideanEvolution.lean#L32-L58) · [Definition](FunctorialQFT.lean#L47-L94) · [Uniqueness of the action](UnitaryIsoAction.lean#L127-L132) |
| [(4.11)](https://arxiv.org/pdf/2607.01322v1#page=34) and [(5.13)](https://arxiv.org/pdf/2607.01322v1#page=40) | [Canonical antiunitary](../docs/Statement.md#unitary-isomorphisms-and-conjugation) | [Construction](CylinderAntiunitary.lean#L82-L114) · [Characterization](BordismTheorem.lean#L48-L83) · [Canonical laws](BordismConsequences.lean#L115-L153) |
| [Proof of Proposition B.4](https://arxiv.org/pdf/2607.01322v1#page=112) | [Geometric continuity assumptions](../docs/Statement.md#continuity-of-descent-and-of-time-translations) | [Topologies](SourceHigherTopology.lean#L90-L95) · [Descent](SourceContinuousDescent.lean#L110-L119) · [Translations](SourceContinuousGerm.lean#L49-L56) |
| [(B.26)](https://arxiv.org/pdf/2607.01322v1#page=115) | [Continuity of the ordinary trace](../docs/Bordisms.md#continuity-for-positive-time) | [Fixed cover](SourceCylinderFixedCover.lean) · [Continuity of the class](SourceThermal.lean#L99-L124) · [Axiom 4.4](SourceHigherAxioms.lean#L66-L69) |

### The baby universe category

| Paper | Explanation | Lean |
| --- | --- | --- |
| [§5.1](https://arxiv.org/pdf/2607.01322v1#page=36) | [Universal Hilbert space](../docs/BabyUniverse.md#the-universal-construction) | [Universal construction](EuclideanEvolution.lean#L60-L71) · [Inclusion](EuclideanEvolution.lean#L93-L118) · [Prepared states](PreparedEquivalence.lean#L39-L57) |
| [(5.12)](https://arxiv.org/pdf/2607.01322v1#page=40) and [Theorem 5.3](https://arxiv.org/pdf/2607.01322v1#page=42) | [Disjoint union and factorization](../docs/BabyUniverse.md#the-overlap-formula) | [Isometry](BUDisjointTransport.lean) · [Criterion for surjectivity](BUFactorization.lean#L52-L70) |
| [Proposition B.1](https://arxiv.org/pdf/2607.01322v1#page=110) | [Trace inequality](../docs/BabyUniverse.md#the-universal-construction) | [Bound](TracePairingData.lean#L125) · [Composition](RegularAction.lean) |
| [Propositions B.4–B.5](https://arxiv.org/pdf/2607.01322v1#page=112) | [Families with continuous overlaps](../docs/BabyUniverse.md#continuity-for-families-of-bordisms) | [Kets](BordismFamilies.lean#L30-L46) · [Morphisms](BordismFamilies.lean#L51-L56) · [QFT operators](BordismFamilies.lean#L70-L84) |
| [B.6–B.8](https://arxiv.org/pdf/2607.01322v1#page=113) | [Separability and isomorphisms](../docs/BabyUniverse.md#separability-and-the-action-of-isomorphisms) | [Separability](BordismSeparability.lean) · [Strong continuity](BoundaryContinuity.lean) |
| [B.9–B.11](https://arxiv.org/pdf/2607.01322v1#page=114) | [Strong convergence at zero](../docs/BabyUniverse.md#cylinder-operators-and-the-thermal-trace) | [Positive times](Cylinders.lean#L44-L71) · [Strong limit](Cylinders.lean#L73-L91) · [Hamiltonian](UniversalHamiltonian.lean) |
| [Proposition B.12](https://arxiv.org/pdf/2607.01322v1#page=115) and [(5.16)](https://arxiv.org/pdf/2607.01322v1#page=42) | [Thermal trace](../docs/BabyUniverse.md#cylinder-operators-and-the-thermal-trace) | [Inequality and equality](BordismThermalTrace.lean#L38-L71) · [Trace in a QFT](BordismOperatorTrace.lean) |
| [§§7.2–7.3](https://arxiv.org/pdf/2607.01322v1#page=55) | [Regular representation](../docs/BabyUniverse.md#the-regular-representation-and-the-double-commutant) | [Hilbert spaces](TracePairingData.lean#L111) · [Double commutant](DoubleCommutant.lean) · [Modular conjugation](Modular.lean) |
| [(7.35)](https://arxiv.org/pdf/2607.01322v1#page=63) | [Atomicity and trace](../docs/BabyUniverse.md#atomicity) | [Minimal projectors](MinimalProjector.lean#L77-L107) · [Atomicity](Atomicity.lean#L22-L44) · [Trace bound](BUProjectorTrace.lean#L32-L41) |
| [(7.36)](https://arxiv.org/pdf/2607.01322v1#page=63) | [Hilbert–Schmidt morphisms](../docs/BabyUniverse.md#the-trace-on-the-completion) | [Identification](BURegularHS.lean) · [Norm](BURegularNormSq.lean) |
| [§7.4](https://arxiv.org/pdf/2607.01322v1#page=63) | [W*-Cauchy completion](../docs/BabyUniverse.md#completion-and-sectors) | [Completeness](BUCompletion.lean#L60-L64) · [Simple objects](BUAtomic.lean#L30-L47) |
| [(7.52)](https://arxiv.org/pdf/2607.01322v1#page=67) | [Yoneda equivalence](../docs/BabyUniverse.md#the-w-categorical-yoneda-lemma) | [Completion](BUYonedaEquivalence.lean) · [Spatial manifolds](CategoricalYoneda.lean) |
| [Definition 7.5 and (7.53)–(7.54)](https://arxiv.org/pdf/2607.01322v1#page=68) | [Simple objects and minimal projectors](../docs/BabyUniverse.md#completion-and-sectors) | [Realization on one spatial manifold](BUSectorDetection.lean#L141-L148) · [Representatives](SectorRepresentatives.lean#L61-L76) · [Classification](BUSectorIndex.lean#L28-L65) · [Resolution](BUAtomic.lean#L28-L54) |
| [(7.55)–(7.57)](https://arxiv.org/pdf/2607.01322v1#page=68), [(7.58)](https://arxiv.org/pdf/2607.01322v1#page=69) | [Sector Hilbert spaces](../docs/BabyUniverse.md#completion-and-sectors) · [Overlap](../docs/BabyUniverse.md#the-overlap-formula) | [Objects](BUResolution.lean#L32-L54) · [Morphisms](BUBlockDecomposition.lean#L60-L72) · [Overlap](BUBarOverlap.lean#L65-L89) |
| [(7.60)](https://arxiv.org/pdf/2607.01322v1#page=69) and [§3.3](https://arxiv.org/pdf/2607.01322v1#page=30) | [Bordism classes](../docs/BabyUniverse.md#the-overlap-formula) | [Sectors](BUBordismDegree.lean#L112-L134) · [Fusion](BUBordismFusion.lean) · [Thermal criterion](BUBordismThermal.lean) |
| [(7.62)](https://arxiv.org/pdf/2607.01322v1#page=70) | [Dimension](../docs/BabyUniverse.md#the-trace-on-the-completion) | [Definition](BUCategoricalDimension.lean#L29-L38) · [Trace](BUTraceRegular.lean) · [Thermal limit](BUTraceThermal.lean#L42-L57) |
| [§§8.1–8.2](https://arxiv.org/pdf/2607.01322v1#page=71) | [Tensor product and duals](../docs/BabyUniverse.md#fusion-and-rigidity) | [Fusion](BUCategoryTensor.lean#L84-L99) · [Fusion coefficients](FusionDimension.lean#L56-L76) · [Rigid generation](BURigidGeneration.lean#L55-L69) · [Pivotal structures](BUPivotalCoherence.lean#L71) |
| [§8.3](https://arxiv.org/pdf/2607.01322v1#page=74) | [Multi-boundary Hilbert spaces](../docs/BabyUniverse.md#fusion-and-rigidity) | [Disjoint union](BUFusionBoundary.lean) · [Three boundaries](BUThreeBoundary.lean#L95) |

<details>
<summary><strong>Sums, projection images and matrix entries in the W*-Cauchy completion</strong></summary>

For the W*-Cauchy completeness of the baby universe category, import
[Wormholes.BUCompletion](BUCompletion.lean) and see
`Wormholes.TracePairingData.CBU.isCauchyComplete`. For a matrix criterion, import
[Wormholes.BUMatrixCriterion](BUMatrixCriterion.lean).
The construction follows §§7.3–7.4.

| Construction | Input and result |
| --- | --- |
| [Regular action](RegularAction.lean) and [double commutant](DoubleCommutant.lean) | The trace pairing (3.32) and $\zeta$ give $\mathcal H_{B\sqcup\overline A}$. Composition on the left and on the right gives commuting actions. |
| [Formal sums](BUSums.lean) and [entries](BUEntries.lean) | `BUSum` represents $\bigoplus_i B_i$. Morphisms intertwine the diagonal right action, with a uniform norm bound as the auxiliary spatial manifold $A$ varies. Each matrix entry lies in the double commutant. |
| [Projection images](BUCauchyCompletion.lean) and [embedding](BURepresentation.lean) | An object of `CBU` is the image of a self-adjoint projection $P$ on such a sum. A morphism to the image of $Q$ satisfies $Qf=f=fP$. The identity is the projection, `splits` gives dagger splittings, and `embedding` includes the double commutant. |
| [Predual](BUPredual.lean), [composition](BUNormal.lean), [dagger](BUDaggerNormal.lean) and [endomorphisms](BUEnd.lean) | The key application step is `reconstruct_mem`. The commutation and support equations survive reconstruction from matrix coefficients. This yields `homDual`, separate normality, normal dagger and Mathlib's `WStarAlgebra (End X)`. |
| [Karoubi envelope](BUKaroubi.lean) and [Cauchy completeness](BUCompletion.lean) | `projectionEquivalence` preserves the dagger. Compressing the inclusions into a sum to diagonal support gives the required isometries. This gives orthogonal sums and splittings of projections for both presentations. |
| [Positivity](BUPositivity.lean) and [category instances](BUCStarCategory.lean) | The joint action of all auxiliary spaces detects positivity. This proves Tau Ceti's rectangular square condition. With `homDual` it gives `WStar.WStarCategory` without atomicity. |
| [Sums in the completion](BUCornerSum.lean) and [bounded matrices](BUMatrixCriterion.lean) | `matrix_criterion` characterizes a unique morphism of norm at most `M` by the same bound on every finite rectangular submatrix. [Normal composition](BUFiniteCompact.lean) makes each prescribed entry weak-star closed, as required by the [general criterion](../WStar/Matrix.lean). |
| [Atomicity](BUAtomic.lean), [geometric sums](BUOrder.lean) and [comparison](BUImageSums.lean) | Using the cylinders, `atomic` proves the decomposition into simple objects (7.54). For sums indexed in a universe large enough for the spatial manifolds and bordisms, [`completionEquivalence`](BUImageSums.lean#L52-L75) identifies sums of projection images with projection images on sums. [The unit and counit laws](../WStar/Comparison.lean) require just the supplied unitary comparisons. [Image matrices](BUImageMatrix.lean) give the supported matrix description. |

In the comparison of the two orders of completion, `imageSumFullyFaithful` follows from the definition
of the induced category. The proof that each projection on a sum is
unitarily isomorphic to a sum of projections on individual spatial manifolds
(`exists_imageSum`) uses the sector decomposition in `geometric_sum`.
See the [comparison functor and coherence](../WStar/Comparison.lean).

</details>

<details>
<summary><strong>The baby universe category and Hilbert-space factorization</strong></summary>

* The [construction of objects](BUCauchyCompletion.lean) splits projections
  on [orthogonal sums](BUSums.lean). See the [Karoubi envelope](BUKaroubi.lean),
  [sums of images](BUCornerSum.lean) and [embedding](BURepresentation.lean)
  of the double commutant. The [predual](BUPredual.lean),
  [endomorphism algebras](BUEnd.lean) and [positivity](BUPositivity.lean) give the
  [C*- and W*-category structures](BUCStarCategory.lean).
* [Atomicity](BUAtomic.lean) holds on the whole completion.
  [Normalization by the Hilbert–Schmidt norm](BUSectorEquiv.lean)
  identifies the two presentations of $\mathcal H_B^\mu$.
  The [block decomposition](BUBlockDecomposition.lean) gives all morphisms
  as uniformly bounded families of operators on multiplicity spaces.
  The [ket functor for a simple object](BUKetFunctor.lean) is fully faithful.
  [Evaluation](BUEvaluation.lean) identifies its value on each multiplicity
  space with the corresponding central summand. The
  [direct sum](BUResolution.lean) gives a unitary decomposition of each object
  and the [resolution of the identity](BUIdentity.lean) makes it natural.
* The [two orders of completion](BUImageSums.lean) agree up to unitary
  equivalence. The [bounded matrix criterion](BUImageMatrix.lean) identifies
  the morphisms between sums of images of projections.
* The [decomposition (7.58)](BUBarOverlap.lean) writes
  $\mathcal H_{B\sqcup\overline A}$ as the Hilbert direct sum
  of $\mathcal H_B^\mu\otimes\mathcal H_{\overline A}^{\overline\mu}$.
  [Conjugation](BUOverlapConjugation.lean) extends the action on bordism
  kets. The [identification of the second factor](BUSectorDaggerConjugate.lean)
  uses this extension. [Disjoint union](BUDisjointComparison.lean) gives
  the $\mu=\varnothing$ summand, for the Hartle–Hawking object
  (7.58)–(7.59). The [one-sector criterion](BUFactorization.lean)
  relates ER = EPR to the equivalence $K\mapsto K\otimes\varnothing$
  from $\mathrm{Hilb}$ to $\mathcal C_{\mathrm{BU}}$.
* [Fusion](BUMonoidal.lean) gives the symmetric monoidal structure on
  the completed category. See [separate normality](BUTensorNormal.lean),
  [distributivity over sums](BUTensorDistribute.lean) and
  [agreement with disjoint union](BUTensorEmbedding.lean) on spatial manifolds.

</details>

<details>
<summary><strong>Duals and traces</strong></summary>

* [Rigid generation](BURigidGeneration.lean) gives a decomposition into
  dualizable simple objects, with conjugation giving both duals.
  The [duality equations](BUImageConjugateEquations.lean) on projection
  images keep track of the twist under exchange.
  The [positive trace](BUPositiveTrace.lean) is faithful,
  [semifinite](BUSemifinite.lean) and [multiplicative](BUTraceTensor.lean).
* The [finite-dimensional objects](BUFiniteDecomposition.lean) are exactly
  the finite sums of simple objects. They form a
  [rigid symmetric monoidal subcategory](BUFiniteDimensional.lean).
  [Dualizability](BUDualizable.lean) is equivalent to finite categorical
  dimension and to the [identity being Hilbert–Schmidt](BUHilbertSchmidt.lean).
* [Convergence of the cylinder states](BUCylinderCriterion.lean) detects
  finite dimension for spatial manifolds and projection images.
  The [duality maps](BUCanonicalPair.lean) are independent of the sector
  decomposition. See [their construction as limits](BUCanonicalCylinder.lean)
  and [the limits for an arbitrary finite object](BUFiniteCylinder.lean).
  The [left and right duals of a morphism](BUFiniteMate.lean) use the conjugate
  of its adjoint. The [complex trace](BUFiniteTrace.lean) is cyclic and
  [multiplicative](BUFiniteTraceTensor.lean).
* On finite objects the [tensor](BUUnitaryTensorDual.lean) and
  [unit](BUUnitaryUnitDual.lean) comparisons are unitary. The
  [left and right comparisons](BUFiniteDualAgreement.lean) agree.
  The dagger and duality give the comparison in
  [reverse order](BUFiniteReversedBar.lean). Exchanging the conjugate
  factors gives the one in [the original order](BUFiniteOrderedBar.lean).
  Agreement with conjugation of spatial manifolds reduces to
  [the coevaluation of a product](BUTensorCoevGeometry.lean) on a pair
  of minimal projections. The [identity for the ket of a disjoint union](BUFoldProduct.lean)
  gives [agreement in both orders](BUGeometricConjugateTensor.lean).

</details>

<details>
<summary><strong>Pivotal structures, parity and conjugation</strong></summary>

* The [two pivotal structures](BUPivotalStructures.lean)
  $j_\dagger,j_{\mathrm{sym}}\colon X\to\overline{\overline X}$
  on $\mathcal C_{\rm BU}^{\mathrm{f.d.}}$ use
  $`\mathrm{ev}_X^\dagger`$ and $`s_{X,\overline X}\circ\mathrm{coev}_X`$,
  respectively (8.9). Both are [monoidal](BUPivotalIsos.lean) and
  $`j_{\mathrm{sym}}=j_\dagger\circ\theta_X`$.
  Their [ratio](BUFiniteTwistIso.lean) is a monoidal involution.
  See [the exchange formula for coevaluation](BUFiniteCoevTwist.lean)
  and the [super-trace](BUFiniteSupertrace.lean).
* The twist [extends uniquely](BUCompletedTwist.lean) as a
  [monoidal automorphism](BUCompletedTwistIso.lean) and
  [recovers](BUCompletedTwistBoundary.lean) $\theta_B$ even for spatial
  manifolds of infinite categorical dimension. Both pivotal comparisons
  [extend to natural isomorphisms with double conjugation](BUCompletedDoubleComparison.lean).
  They [agree on an object](BUCompareDoubleSigns.lean) precisely when
  all its simple summands are even.
* [Conjugation](BUBarEquivalence.lean) acts on sums and images of projections.
  See [exchange of ket outputs](BUKetExchangeNaturality.lean),
  [coherence](BUBarCoherence.lean) and the [two orders of the tensor factors](BUBarTensorCompare.lean).
  The [cylinder criterion](BUBarSquareTensorTest.lean) for monoidality of
  the double conjugation isomorphism follows by
  [checking pairs of simple objects](BUGeometricDoubleTensor.lean).
  On [spatial manifolds](BUPivotalHermitianStructure.lean), after identifying
  $\overline{\overline B}$ with $B$, $j_{\mathrm{sym}}$ acts by $\theta_B$
  and $j_\dagger$ by $1_B$ in the Pin⁺ convention. See also
  [the proof](BUHermitianDouble.lean) using $\rho_B$ and positive cylinders.
  [Monoidal conjugation](BUBarMonoidal.lean) has the same unit map in
  both tensor orders. The finite duality maps
  [determine the comparisons](BUBarMonoidalUnique.lean). Each comparison
  with double conjugation gives a [monoidal equivalence](BUBarMonoidalEquivalence.lean).
* [Bosonization](BUCompletedBosonization.lean) changes the symmetry
  on the [odd–odd summands](BUBosonSectors.lean). The new symmetry
  [exchanges the duality maps](BUBosonizedDuality.lean) and its
  [symmetric pivotal structure](BUBosonizedPivotal.lean) equals $j_\dagger$.
  A complex-linear additive tensor functor preserving the new symmetry
  satisfies [graded symmetry](BUDerivedGradedExchange.lean) for the original one.
* The [fiber functor](BUExtendedFunctor.lean) acts by postcomposition in
  each sector. The predual calculation gives
  [normality](BUExtendedNormal.lean). The [grading](BUExtendedGrade.lean) is
  the image of the twist. The [unitary tensorator](BUExtendedPair.lean)
  restricts to (9.11) in the sector coordinates.
  [The same family of tensorators](BUExtendedCoherence.lean) gives both
  unit laws, associativity and graded symmetry on the whole completion.

</details>

### Reconstruction

| Paper | Explanation | Lean |
| --- | --- | --- |
| [(9.4) and §9.2.1](https://arxiv.org/pdf/2607.01322v1#page=77) | [Restriction to bordisms](../docs/Reconstruction.md#restriction-to-bordisms) | [Restriction](BUFiberRestriction.lean#L62) · [Non-degeneracy](FiberStrong.lean#L60) |
| [Theorem 9.3](https://arxiv.org/pdf/2607.01322v1#page=78) | [Theorem 1.1(a)](../docs/Reconstruction.md#existence) | [Construction](BordismFiber.lean#L56-L64) · [Closed values](SourceHigherReconstruction.lean#L140-L144) |
| [(9.7)–(9.10)](https://arxiv.org/pdf/2607.01322v1#page=79) | [Dimensions and extended Hilbert spaces](../docs/Reconstruction.md#dimensions-and-tensorators) | [Integrality](SectorDimension.lean#L43-L65) · [Sector identification](BUSectorEquiv.lean#L75-L105) · [Normality](BUExtendedNormal.lean) |
| [(9.11)](https://arxiv.org/pdf/2607.01322v1#page=80) | [Coherent tensorators](../docs/Reconstruction.md#dimensions-and-tensorators) | [Moments](FiniteTensoratorCoherence.lean#L148-L163) · [Real zero](BoundedRealPoint.lean#L35-L49) · [Existence](TensoratorExistence.lean#L58-L87) |
| [Theorem 9.5](https://arxiv.org/pdf/2607.01322v1#page=80) | [Theorem 1.1(b)](../docs/Reconstruction.md#unitary-isomorphism) | [Character](SliceCharacter.lean#L95) · [Isomorphism](SliceReconstruction.lean#L63-L98) · [Antiunitaries](QFTComparison.lean#L64-L67) |
| [(9.12)](https://arxiv.org/pdf/2607.01322v1#page=81) | [Unitary comparison in sectors](../docs/Reconstruction.md#unitary-isomorphism) | [Unitaries](RecoverSectorUnitaries.lean) · [Tensor equation](TensoratorCoefficients.lean#L86) |
| [(9.13)–(9.15)](https://arxiv.org/pdf/2607.01322v1#page=81) | [Maximal unitary symmetry](../docs/Reconstruction.md#the-group-and-the-two-inclusions) | [Maximality](BordismConsequences.lean#L64-L96) · [Topology](SymmetryGroup.lean) · [Identification](TannakaSymmetry.lean) |
| [Theorem 9.6](https://arxiv.org/pdf/2607.01322v1#page=83) | [Representation category](../docs/Reconstruction.md#the-representation-category) | [Equivalence for the baby universe category](CategoricalTannaka.lean#L91-L116) · [Simple objects](TannakaSectors.lean) |
| [Theorem 9.7 and (9.19)](https://arxiv.org/pdf/2607.01322v1#page=83) | [Theorem 1.1(c)](../docs/Reconstruction.md#invariant-states) · [Disconnected spatial manifolds](../docs/Reconstruction.md#disconnected-spatial-manifolds) | [Statement](SourceConclusion.lean#L99-L106) · [Proof](InvariantStates.lean#L78-L101) · [Diagonal action](QFTComparison.lean#L34-L42) · [Representatives](BordismConsequences.lean#L174-L195) |
| [Appendix C](https://arxiv.org/pdf/2607.01322v1#page=116) | [Universal property](../docs/Reconstruction.md#the-universal-property) | [Statement](BordismBabyUniverseLaws.lean#L60-L82) · [Proof](BUBordismUniversal.lean#L75) |

<details>
<summary><strong>Unitary functorial QFTs and reconstruction</strong></summary>

* [`ReconstructionStatements`](ReconstructionStatements.lean) formulates (a), (b) and (c) for
  Hilbert spaces and operators with the stated gluing identities.
  Part (c) is equivalent to fullness on morphisms from the tensor unit.
  [`SourceReconstruction`](SourceReconstruction.lean) proves all three parts. [`FiberTheory`](FiberTheory.lean)
  constructs the QFT on the extended Hilbert spaces (9.10).
* [`QFTWithCylinderIdentities`](QFTWithCylinderIdentities.lean) tests the unit, associativity, symmetry and
  spin–statistics equations after composing unitary isomorphisms with
  positive cylinders. [`SourcePresentation`](SourcePresentation.lean) derives the required
  identities from gluing. [`SpinStatistics`](SpinStatistics.lean) proves
  $\widehat{\theta}_B=(-1)^{\widehat{F}_B}$. [`UnitaryReconstruction`](UnitaryReconstruction.lean) applies the
  reconstruction theorem with this consequence of unitarity.
* [`SliceReconstruction`](SliceReconstruction.lean) proves `AnalyticData.uniqueness` by taking a
  character of a commutative Banach algebra of operators.
  [`ParityRecovery`](ParityRecovery.lean) proves that intertwiners of all bordism operators
  preserve the grading. [`BoundaryUniqueness`](BoundaryUniqueness.lean) shows that the resulting
  unitary monoidal natural isomorphism also intertwines the action of
  the unitary isomorphisms of spatial manifolds.
* [`InvariantStates`](InvariantStates.lean) proves `AnalyticData.invariance`. Schur orthogonality
  and a spectral argument show that every $G$-invariant vector belongs to
  the closed span of prepared states. [`BoundaryInvariance`](BoundaryInvariance.lean) gives this
  equality with the full group of symmetries, using all bordisms
  $\varnothing\to B$.

</details>

<details>
<summary><strong>Simple objects and the tensorators of (9.11)</strong></summary>

* [`Atomicity`](Atomicity.lean) gives the decomposition into minimal projections.
  [`HSProjectorRank`](HSProjectorRank.lean) identifies their ranks in a given QFT.
  [`FusionDimension`](FusionDimension.lean) proves
  $d_\mu d_\nu=\sum_\rho N_{\mu\nu}^{\rho}d_\rho$ before a QFT
  is constructed. [`SectorDimension`](SectorDimension.lean) and [`FusionParity`](FusionParity.lean) give integrality,
  positivity and the parity rule.
* [`FusionMatrices`](FusionMatrices.lean) gives unitary matrices for the structural
  isomorphisms on products of simple objects. [`TensoratorEquations`](TensoratorEquations.lean)
  reduces the coherence equations to finite systems.
  [`LinearSolutions`](LinearSolutions.lean) solves both unit laws and all symmetry equations
  with the Koszul sign. [`AssociativityGap`](AssociativityGap.lean) gives an equivalent
  approximation criterion for associativity.
* [`OrderedAssociativity`](OrderedAssociativity.lean) reduces the remaining tests to triples
  of nonunit simple objects with the first minimal in a chosen order.
  [`TensorCertificates`](TensorCertificates.lean) and [`OrderedMoments`](OrderedMoments.lean) give equivalent polynomial
  and semidefinite criteria.
* [`coherentTensorators_nonempty`](TensoratorExistence.lean) proves that one
  family of matrices satisfies both unit laws, graded symmetry and
  associativity simultaneously. The next list gives the argument.

</details>

<details>
<summary><strong>Existence of a coherent family of tensorators</strong></summary>

The paper refers to categorical algebra for the existence of the
tensorators just after (9.11). The following constructions are
steps in Lean's proof of existence for $\mathcal C_{\mathrm{BU}}$.

* [`PositiveProjection`](PositiveProjection.lean) and [`WordDiagrams`](WordDiagrams.lean) use the characters of the
  permutation representations on projected tensor powers.
  [`PairedCriterion`](PairedCriterion.lean) gives a sufficient criterion
  with two operations for each tensorator entry, one for the entry
  and one for its complex conjugate.
* [`ConjugateEquations`](ConjugateEquations.lean) proves the two duality equations on the images
  of projections. [`FusionReciprocity`](FusionReciprocity.lean) gives Frobenius reciprocity and
  the multiplicity of the tensor unit. [`MixedTensorPowers`](MixedTensorPowers.lean) applies this
  comparison to mixed powers of a simple object.
* [`FoldTransfer`](FoldTransfer.lean) compares projection to the group algebra with
  passing from an endomorphism to its ket. [`DegreeZeroEntries`](DegreeZeroEntries.lean)
  recovers an entry by testing against the identity of the tensor
  unit and $1\in\mathbb C$. [`DegreeZeroTensor`](DegreeZeroTensor.lean) proves multiplicativity
  for independent actions.
* [`PowerEval`](PowerEval.lean) treats tensoring with another copy of the simple object
  and taking a partial trace. [`TrailTransfer`](TrailTransfer.lean) treats its dual.
  [`MixedPowers`](MixedPowers.lean) and [`PowerSlide`](PowerSlide.lean) compare the resulting maps on tensor
  powers and tensor powers with an additional dual factor.
  [`DualTensorMorphisms`](DualTensorMorphisms.lean) uses Frobenius reciprocity and partial
  transpose. [`FullPowers`](FullPowers.lean) makes the comparisons simultaneously,
  and [`PowerDegreeZero`](PowerDegreeZero.lean) fixes the normalization in degree zero.
* [`MixedPowerDiagrams`](MixedPowerDiagrams.lean) gives positivity for arbitrary powers of a
  simple object and its dual. [`MixedPowerKernelIndex`](MixedPowerKernelIndex.lean) verifies the
  adjoint identity on both sides of the pairing. [`StateCriterion`](StateCriterion.lean)
  reduces the moment argument to states represented by morphisms.
* [`FamilyUnion`](FamilyUnion.lean) treats a finite set of simple objects at once.
  [`TensoratorEntryAdjoints`](TensoratorEntryAdjoints.lean) constructs the adjoint pair for each
  matrix entry of $\phi_{\mu\nu}^{\mathcal Z}$.
  [`TensoratorIdentities`](TensoratorIdentities.lean) proves the two inverse identities and both
  unit laws. [`PowerExchange`](PowerExchange.lean) proves graded symmetry for repeated
  insertions of one simple object.
* [Graded exchange](FusionSwapKernel.lean) and [associativity](FusionAssocKernel.lean)
  enter the [finite moment argument](FiniteTensoratorCoherence.lean#L148-L163).
  [The polynomial criterion](TensorCertificates.lean#L35-L40) gives
  [one coherent family](TensoratorExistence.lean#L58-L87).

</details>

## Further results and variants

The proof above starts with $\mathcal X$ and the two geometric
continuity hypotheses. The following results include other starting
points, consequences and examples. The hypotheses of these individual
results need not be supplied to [Theorem 1.1](#theorem-11).

* [A single identification of the whole boundary](SourceUnsplit.lean#L66-L86)
  gives a [corollary of (c)](../docs/Reconstruction.md#disconnected-spatial-manifolds)
  for a hypersurface with any number of components.
* [The limits on whole hypersurfaces](SourceWholeLimit.lean)
  compare the operators of relabeled cylinders. See the
  [two limits at zero](../docs/Bordisms.md#two-limits-at-zero).
* [Alternative regularity conditions](CategoricalThermal.lean#L28-L51)
  suffice for categorical reconstruction even without a prescribed
  topology on closed bordisms. See [why the criteria are equivalent](../docs/Bordisms.md#which-regularity-is-essential).
* [The Pin⁺ calculation on lifted germs](PinPlusRhoGermIdentities.lean)
  and [signed intervals](IntervalNormalReconstruction.lean) illustrate
  the [conventions](../docs/Statement.md#the-pin-convention).

<details>
<summary><strong>Spatial manifolds, bordisms and the partition function</strong></summary>

* See the [hypotheses of Theorem 1.1](../docs/Statement.md#data-and-hypotheses).
  For a [groupoid-valued sheaf](SourceStack.lean)
  use [the boundary after gluing](SourceGermFrontier.lean) and
  the closed $\mathcal X$-manifold after [gluing all components](SourceGermBoundary.lean).
  [Reconstruction for this presentation](SourceGermReconstruction.lean) uses
  [the geometric gluing operations](SourceGermAssembly.lean) and
  [the axioms](SourceGermAxioms.lean) on $\zeta$.
  [Reconstruction from products with time translations](SourceReconstructionFromProducts.lean)
  constructs the cylinders and proves the cutting, adjoint, disjoint
  union and conjugation identities.
  [Reconstruction from local translations](SourceAtlasReconstruction.lean)
  starts with time charts near each slice. Both intermediate theorems
  assume continuity of the thermal class. See the hypotheses for
  [products](SourceReconstructionFromProducts.lean#L71)
  and [local translations](SourceAtlasReconstruction.lean#L70).

* [Reconstruction](SpatialClosedManifoldReconstruction.lean) from $\zeta$ on closed manifolds
  gives all three conclusions under the
  [geometric hypotheses](SpatialBordismGluing.lean#L63).
  The [scalar axioms](SpatialScalarAxioms.lean) test reflection positivity
  on Euclidean manifolds with the same identified boundary. The
  [twist in the bra bordism](SpatialBraTwist.lean#L56)
  occurs on both middle legs of the
  [cylinder contraction](SpatialCylinderMatching.lean#L48)
  and cancels there. For the presentation by
  [outgoing boundaries](SpatialOutwardReconstruction.lean), the hypotheses
  already include the positive cylinders.

* [`GeometricAmplitude`](GeometricAmplitude.lean) passes to $\mathcal X$-isomorphism classes
  with the final topology of §4.1. [`BordismReconstruction`](BordismReconstruction.lean) gives the
  three statements for the [given bordism identities](BordismSewing.lean#L58).
  [`FunctorialQFT`](FunctorialQFT.lean) uses completed Hilbert tensor products.
  [`QFTComparison`](QFTComparison.lean) proves that a unitary isomorphism of QFTs
  intertwines $\widehat{\mathcal T}$.

</details>

<details>
<summary><strong>Local actions and the smooth product</strong></summary>

The [local time translations](SourceTimeAction.lean) in §3.2.1 are
$\mathcal X$-preserving local diffeomorphisms on overlaps of a time
chart with its translates. One can also construct a product on which
all translations are defined. The [translated charts](SourceTimePatch.lean)
cover $\mathbb R\times B$. Their transition maps give a
[smooth atlas](GermCoverAtlas.lean), and their identifications of
$\mathcal X$-structures give the descent data.

An [equivariant germ](SourceGermEquivariance.lean) intertwines the local
translations, including the identifications of $\mathcal X$-structures,
on some common neighborhood of the slice. See the
[test on overlaps](SourceLocalSymmetry.lean) and
[the induced map of products](SourceLocalSymmetryMap.lean).
The [extension of a change of time charts](SourceTimeChartChange.lean)
uses the [map on the zero slice](SourceTimeChartZero.lean) and equivariance.
The [extension](SourceGermSymmetryExtend.lean) represents the original germ.
In particular, the [reflection](SourceSymmetryAtZero.lean) still fixes $B$
pointwise. A [representative with time coordinate](SourceSliceTimeCollar.lean)
gives a [product for a connected spatial manifold](SourceSliceFromCollar.lean).
For a choice of $\rho$ natural under every spatial $\mathcal X$-isomorphism,
see also [`Translations.finite`](SourceSliceTranslations.lean) below.

</details>

<details>
<summary><strong>Products for connected and disconnected spatial manifolds</strong></summary>

This construction of cylinders uses products with time translations.
The [component inclusions](SourceTimeTranslationsInclusion.lean) intertwine
translations, including the identifications of $\mathcal X$-structures.
The [finite coproduct](SourceTimeTranslationsFinite.lean) uses the empty
manifold, [binary disjoint union](SourceTimeTranslationsSum.lean) and
reindexing. Its universal properties concern the ambient
$\mathcal X$-manifolds and their germs of spacetime.
The [boundary identification](SourceCylinderModelSingle.lean) for each
component at time zero fixes the [arrow of time](SourceZeroSliceFamily.lean)
on the disjoint union.

* On the [disjoint union](SourceCylinderModelComponents.lean) verify
  [reflection and conjugation](SourceTimeTranslationsComponentsSymmetry.lean)
  before restricting to a cylinder. [`ConnectedModels.finite`](SourceCylinderModelConnected.lean)
  combines the componentwise formulas. [Equivariant identifications](SourceTimeTranslationsTransport.lean)
  and [independence of the width of a chart](SourceCylinderModelTransport.lean)
  allow different neighborhoods. [`ConnectedAtlas.finite`](SourceConnectedAtlas.lean)
  gives the same cylinder class on a single component at every $\beta\gt 0$.
* [Simultaneous reindexing at the two ends](SourceCylinderModelReindex.lean)
  gives the [product formula for the trace](SourceTraceComponents.lean).
  If multiplication on closed bordism classes is continuous,
  continuity can be checked on connected spatial manifolds. For the
  value of a multiplicative $\zeta$, continuity of the product of
  complex numbers suffices.
* The [twist in (3.28)](SourceTraceComponentsDeck.lean) matters when
  identifying the ends of the cylinder. A lift of $\theta_B$ followed
  by time translation by $\beta$ generates the
  [cyclic quotient](SourceTraceComponentsQuotient.lean). On points the
  [result](SourceMappingTorusSpace.lean) is $(\mathbb R/\beta\mathbb Z)\times B$.
  The identification of $\mathcal X$-structures can be nontrivial.
  For the proof see [descent](SourceTraceComponentsDescent.lean) of $\mathcal X$-preserving local diffeomorphisms,
  [gluing on a cover by embeddings](SourceTraceComponentsCover.lean),
  [descent to the quotient](SourceTraceComponentsOrbit.lean),
  [extension across the identified ends](SourceTraceComponentsBand.lean)
  and [integer translates](SourceTraceComponentsPeriod.lean) in the
  [periodic extension](SourceTraceComponentsExtension.lean).

**Hermitian structures in the product construction.**

There is a special case in which the Hermitian structures are
[natural](SourceSliceReflection.lean) for every spatial $\mathcal X$-isomorphism
of the [admissible spatial manifolds](SourceSliceDomain.lean). Then all these
isomorphisms are unitary. To check
$\rho_{\overline B^\vee}\circ\rho_B=1_B$, compare the
[reflection on the germ of spacetime](SourceSliceComparison.lean)
with the reflection on the product. Since translates of a neighborhood
of $B$ cover the product, [the equation on germs](SourceReflectionSquare.lean)
suffices. It can be [checked on connected components](SourceSliceConnected.lean).

The [Pin⁺ convention](SourcePinPlusIdentities.lean) gives
$(\rho_{\overline B}^\vee)^{-1}\circ\rho_B=\theta_B$ under the canonical
identifications. See the [conjugation of reflections](SourceReflectionConjugation.lean)
and the [correction to (A.32)](SourceKetExchange.lean) for ket bordisms.
For general $\rho$ and unitary isomorphisms see
[the construction used in Theorem 1.1](SourceHermitianSlice.lean).

</details>

<details>
<summary><strong>Continuity of gluing with fixed boundary identifications</strong></summary>

One auxiliary criterion assumes
[joint continuity of gluing](SourceGluingFixedBoundary.lean) on compatible pairs
of [compact regions with identified boundary](SourceRegionWithBoundary.lean).
For [empty boundary](SourceClosedRegions.lean) this gives
[continuity of disjoint union](SourceClosedUnionContinuity.lean).
[Cutting a closed manifold](SourceClosedManifoldGluing.lean) into
[two cylinders](SourceCylinderBoundaryMaps.lean) then gives
[continuity for every positive period](SourcePeriodicGluing.lean)
from continuity for short cylinders.
The [short cylinder in the original time chart](SourceShortCylinderEnds.lean)
represents the [same class relative to the boundary](SourceShortCylinderBoundaries.lean).
This transfers [continuity in that chart](SourceShortCylinderContinuity.lean)
to the [product construction](SourceCylinderModelGluing.lean).
For the independent reflection positivity test, see
[Euclidean preparations](SourceBoundaryFilling.lean) and their
[overlaps](SourceBoundaryPairing.lean) (4.1)–(4.4).

</details>

<details>
<summary><strong>Continuity in the quotient construction</strong></summary>

A second criterion uses
families of $\mathcal X$-preserving [local diffeomorphisms](SourceTraceComponentsVariation.lean).
Variation of time translations near the initial slice determines
[variation of all translations](SourceTraceComponentsAction.lean) and
[of the integer powers of the generator](SourceTraceComponentsPowers.lean).
The [criterion in charts](SourceTraceComponentsCharts.lean) applies to
[quotients by free proper actions](SourceTraceComponentsProper.lean) and
[finite disjoint unions](SourceTraceComponentsSum.lean).
The [quotient by the period](SourceTraceComponentsRegular.lean) represents
[the class of the closed manifold](SourceTracePeriodicClass.lean) (B.26).
See [continuity](SourceCylinderModelVariation.lean) for disconnected $B$.
Independently, [extension](SourceSliceTwistExtension.lean) of $\theta$
concerns the prescribed automorphism of the germ of spacetime along
the boundary of a compact $\mathcal X$-manifold.

Both criteria are auxiliary. The [source theorem](#theorem-11)
uses continuity of descent and the local time translations.

</details>

<details>
<summary><strong>Homotopies of identifications and simplicial groupoid presentations</strong></summary>

In this simplicial presentation, fix the underlying local diffeomorphism
and vary the identification of $\mathcal X$-structures. Under the
fibration hypothesis on [spaces of lifts](SourceHigherLifts.lean),
an edge on a subobject lifts to an edge on the ambient object with
prescribed initial vertex. This gives [comparisons of germs](SourceHigherGerm.lean)
on [disjoint unions](SourceHigherSum.lean) and
[finite families](SourceHigherFamily.lean). One can then
[correct](SourceHigherBoundaryIdentifications.lean) a single $\mathcal X$-isomorphism
so that it respects the boundary identifications exactly.

[Changes of trivialization](SourceEnrichedChanges.lean) change
a [cocycle on monomorphisms](SourceEnrichedCocycle.lean)
into an agreeing family. This proves [descent](SourceEnrichedDescent.lean)
using [extension of changes](SourceEnrichedFlabby.lean)
on the [smooth site](SourceEnrichedSite.lean). A [simplicial
diagram](SourceEnrichedSimplices.lean) uses [the split pullbacks](SourceEnrichedNaturality.lean)
to define [restriction maps](SourceEnrichedRestrictions.lean).
[Disjoint descent](SourceEnrichedDisjoint.lean) and the
[fibrant presentation](SourceEnrichedSmooth.lean) give
the [sum comparison](SourceEnrichedSums.lean) needed by
the homotopy results above. [Postcomposition](SourceEnrichedPost.lean)
gives a [congruence](SourceEnrichedCongruence.lean). Every
[isomorphism in the quotient lifts](SourceEnrichedQuotient.lean),
so [boundary identifications and twists](SourceBoundaryHomotopies.lean)
can be compared in the homotopy category. [Descent of diagrams](SourceEnrichedDiagramSheaf.lean)
yields the [classifying simplicial presheaf](SourceEnrichedClassifying.lean)
and its [strict sheaf and limit properties](SourceEnrichedOpenLimits.lean).
[Relative horn filling](SourceEnrichedNerveFibration.lean)
and the [fiber comparison](SourceEnrichedFiber.lean)
give [restriction fibrations](SourceEnrichedVerticalFibration.lean).
The hypotheses on the presentation apply to these auxiliary results.

</details>

<details>
<summary><strong>The antiunitary of (4.11) and the Pin⁺ convention</strong></summary>

* On the extended Hilbert spaces of (9.10),
  [the antiunitary](BUExtendedAntiunitary.lean) $\widehat{\mathcal T}$ intertwines
  [all morphisms of the double commutant](BUExtendedAntiunitaryDouble.lean).
  The [thermofield double](BUCanonicalTFD.lean) has a norm-convergent
  expansion in an energy eigenbasis for every $\beta\gt 0$.
  Equation (5.13) at one $\beta\gt 0$
  [determines](BUTFDDetermination.lean) $`\widehat{\mathcal T}_B`$.
  Its [square implements](BUExtendedAntiunitaryPivots.lean) $`j_\dagger`$.
  The [test on positive cylinder states](BUExtendedAntiunitarySquare.lean)
  and [the equation](BUGeometricAntiunitarySquare.lean) $\rho_{\overline B^\vee}\circ\rho_B=1_B$
  give $\widehat{\mathcal T}_{\overline B}\widehat{\mathcal T}_B=1$.
  It suffices to [test the twist identity on positive cylinders](BUCylinderSquare.lean).
* The [antiunitary on sums and projection images](BUCompletedAntiunitary.lean)
  is [determined by (5.13)](BUCompletedAntiunitaryUnique.lean) on spatial manifolds
  for fixed tensor product. Its [square](BUCompletedAntiunitarySquare.lean)
  implements $j_\dagger$ on every object.
* For the Pin⁺ example, use the
  [pullback of the spin action](PinPlusPullback.lean) after adding three
  determinant lines. See [the two lifts in each fiber](PinPlusDoubleCover.lean),
  [the lifted rotations on overlaps](PinPlusOverlap.lean) and
  [stabilization on a fixed cover](PinPlusAtlas.lean). The
  [principal double cover](PinPlusPrincipalCover.lean) has
  [two orientation reductions](PinPlusReduction.lean).
  [Comparison with the stabilized rotation](PinPlusCompare.lean)
  gives [the identity and the twist on lifted frames](PinPlusSpinRhoIdentities.lean).
  The [equivariant lift](PinPlusGermUnique.lean) on a product collar gives
  [the equations as germs](PinPlusRhoGermIdentities.lean).
  [The twist](PinPlusTwistTest.lean) fixes an orthonormal frame and exchanges
  its two lifts. The [conclusion for the antiunitary](PinPlusSquare.lean)
  uses explicit hypotheses on the frame action.
* For [a finite disjoint union of product collars](PinPlusBoundaryRho.lean)
  the [cylinder test](BUAntiunitarySquareTest.lean) applies to a possible
  automorphism acting trivially on [lifted frames](PinPlusKernelOnFrames.lean).
  For [an independent covering](PinPlusGaugeBoundary.lean) use the
  [canonical lift of reflection](GermGaugeReflection.lean).
  [A single positive cylinder](BUOneCylinder.lean) separates morphisms,
  so the [test](BUAntiunitaryThermalTest.lean) using $\zeta$ works at
  any one positive value of the parameter.
* [Coupled spin and gauge bundles](PinCBundle.lean)
  allow a shared central sign. [Rotation paths](PinCRotationEndpoint.lean)
  identify the action of the twist. See the
  [test](PinCRotationSquare.lean) of $`\widehat{\mathcal T}^{\,2}=1`$
  and its hypotheses. For the [open strip](GermStaticMetric.lean)
  the lapse may vary in space. See [uniqueness of the lift of reflection](PinCTimeCanonical.lean)
  preserving the determinant connection and the
  [consequence](PinCTimeSquare.lean) for $\widehat{\mathcal T}$
  under the stated gluing and compatibility hypotheses.

</details>

<details>
<summary><strong>Coverings and interval models</strong></summary>

- [Fixed-base classification](SmoothGaugeClassification.lean)
  proves that transport data detect isomorphisms of marked coverings.
  The [topology theorem](SmoothClassTopology.lean) describes
  continuous class maps in terms of local families.

- [Geometric gluing](SmoothGluing.lean)
  and [reflection positivity](SmoothReflection.lean)
  apply to marked coverings. Lean [constructs overlaps](SmoothReflectionExistence.lean)
  and proves [continuity along families](SmoothFamilyCircle.lean).

- [Component classification](SmoothClassification.lean)
  and [encoding of marked coverings](SmoothEncoding.lean)
  treat compact one-manifolds with boundary.

* For [signed intervals](IntervalReconstruction.lean), the original
  conjugation illustrates why the choice of identification with
  the double conjugate matters in (4.11). See the
  [original tests](IntervalReconstruction.lean#L40-L53).
  [Conjugation using the outward normal](IntervalNormalConjugation.lean)
  changes the identification of the conjugate boundary of the ket
  in (3.31). [`AntiunitaryKetComparison`](AntiunitaryKetComparison.lean) compares the corresponding
  antiunitaries. [`IntervalNormalReconstruction`](IntervalNormalReconstruction.lean) gives
  $\widehat{\mathcal T}_{\overline B}\widehat{\mathcal T}_B=1$.

</details>

The [Pin⁺ convention](../docs/Statement.md#the-pin-convention)
applies in [reconstruction for abstract bordisms](BordismConjugationConvention.lean).
[Formal conjugates](FormalConjugateTheory.lean) give a strict presentation.

## Imports and files

Use `import Wormholes.SourceTheorem` for
[Theorem 1.1](SourceTheorem.lean#L62-L67).
Use `import Wormholes` for the entire development, including the
further results above. [`Wormholes.lean`](../Wormholes.lean)
imports all 2,976 modules in this folder. Following imports from
`Wormholes.SourceTheorem` reaches 1,674 modules in this folder,
counting the starting module. This counts dependencies, including modules whose declarations
are not re-exported. To see which lemmas occur in a proof, follow the proof itself.

If you already know the filename, use **Go to file** on GitHub.
The alphabetical listing of this folder can be truncated.
For dependencies between files see the
[import queries](../scripts/README.md#imports).

[Contents](../README.md) · [Index by section](#index-by-section-of-the-paper) · [Checking the proof](../verification/README.md) · [Reusable libraries](../Examples/README.md)
