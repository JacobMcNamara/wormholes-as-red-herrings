# Tau Ceti

[Contents](../README.md) · [Reusable libraries](../Examples/README.md) · [Dependencies](../references/README.md#dependencies)

This note is for readers working with the Lean libraries. It identifies
results from Tau Ceti used in the proof and explains where related
results have different hypotheses. For the mathematical argument,
start with the [outline](README.md).

The [Tau Ceti revision used here](https://github.com/TauCetiProject/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f)
uses Lean 4.36.0. Its manifest agrees with the [project manifest](../lake-manifest.json)
on all nine shared dependency revisions, including Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The project pins Tau Ceti separately. The package root re-exports no mathematics,
so import the individual modules listed in the check.

## Checking the dependency

This check is independent of [checking Theorem 1.1](../verification/README.md).
After [obtaining the dependencies](../verification/README.md#dependencies-and-source-checks),
run the following commands from the project root in Bash (version 4 or later).

```bash
mapfile -t targets < <(awk '/^import TauCeti\./ {print "+" $2}' scripts/TestTauCeti.lean)
lake --wfail build "${targets[@]}"
lake env lean -DwarningAsError=true scripts/TestTauCeti.lean
```

[The check](../scripts/TestTauCeti.lean) exercises the Hilbert space instances,
shows the exact Haar and Schur hypotheses, and runs `Lean.collectAxioms` on
33 named declarations. Only `propext`, `Classical.choice` and `Quot.sound`
are allowed. The check concerns these declarations alone. The
[axiom checks](../verification/README.md#axiom-dependencies) for the formalization
follow its actual dependencies.

## Interfaces used in the libraries

- [Nuclear traces](../HilbertSum/Nuclear.lean) use the completed
  projective tensor, `nuclearOperators`, `NuclearOperator.hasSum_trace`
  and `hasMetricApproximationProperty_lp`. The
  [Hamiltonian](../EuclideanSemigroup/Hamiltonian.lean) uses
  `HilbertBasis.diagonalPMap` with its domain and adjoint.
- [Hilbert sums](../HilbertSum/Operator.lean) wrap Mathlib's `lp.mapCLM` to
  accept an existential common bound. Using the supremum of the norms gives
  a nonnegative bound even on the empty index type. Tau Ceti's `lp.norm_mapCLM`,
  `lp.mapCLM_single`, `lp.mapCLM_comp` and `lp.adjoint_mapCLM` supply the laws.
- [Bounded convergence](../WStar/WeakLimit.lean) uses
  `ContinuousLinearMap.tendsto_apply_of_dense` on evaluations on the predual.
  The [semigroup limit](../EuclideanSemigroup/ApproximateIdentity.lean) uses
  the same lemma on a dense set of vectors.
- [Positivity](../WStar/Positivity.lean) uses
  `IsSelfAdjoint.nonneg_of_star_mul_mul_eq_neg_imp_eq_zero` for jointly
  faithful families. Each representation may take the unit to a proper
  projection. No individual coordinate has to be faithful.
- [Bosonization](../Bosonization/Mathlib.lean) uses `CategoryTheory.smul_tensorHom`
  and `CategoryTheory.tensorHom_smul` to move scalars through tensor products
  on the supplied monoidal structure. These lemmas supply bilinearity.
  The parity correction and the resulting symmetry require separate proofs.

## Where the hypotheses matter

**Dagger and C*-categories.** `TauCeti.DaggerCategory` works on Mathlib
categories. Additivity and compatibility with conjugate scalar multiplication
are separate properties. For `f : X ⟶ Y`, the operator product `f†f` is
`f ≫ dagger f`. This agrees with the regular representation and the
multiplication on `CategoryTheory.End X`. In addition to the C*-norm bound,
`TauCeti.CStarCategory` requires an endomorphism `g : X ⟶ X` with
`f ≫ dagger f = g ≫ dagger g`. [Rectangular positivity](../Wormholes/BUPositivity.lean) checks
this condition in the baby universe category by representing endomorphisms
on the auxiliary Hilbert spaces. It uses the [existing C*-algebra](../Wormholes/BUEnd.lean)
on each endomorphism ring. Replacing that input by the C*-algebra derived
from the category instance would be circular. The
[concrete construction](../Wormholes/BUCStarCategory.lean) uses
`NormedAddCommGroup.ofCore` for the endomorphism metric so that both
C*-algebras agree by definitional equality. The original hom spaces
retain their subspace metrics.

Tau Ceti supplies the complex Hilbert space example, unitary natural
isomorphisms and isometry of faithful complex-linear dagger functors between
C*-categories. The project's [preduals](../Wormholes/BUPredual.lean) and
[separate normality](../Wormholes/BUNormal.lean) are additional results.

**Operator topologies.** `ContinuousLinearMapUltraweak` treats maps between
a single pair of inner product spaces. Its bounded-net theorem identifies
ultraweak and weak operator convergence under an eventual norm bound.
[The coefficient predual](../WStar/Predual.lean) works on a submodule
of uniformly bounded families with varying domain and codomain. Duality
requires proving that the reconstructed family lies back in the submodule.
[For the baby universe category](../Wormholes/BUPredual.lean), this is the
step that uses the support and commutation equations.

**Double commutants.** Tau Ceti's bicommutant and Kaplansky theorems apply
to a unital star subalgebra on one Hilbert space. They identify its strong
and weak operator closures with its double commutant and, over the complex
numbers, give strong density on the unit ball.
[Regular multipliers](../Wormholes/DoubleCommutant.lean) can be rectangular
and involve every auxiliary boundary at once. Geometric multiplication has
positive-length cylinders approximating the identity.
[Simultaneous density](../Wormholes/StrongDensity.lean) uses those cylinders
and retains an independent uniform bound on the candidate family.
An application of the one-space theorem would require a comparison of the
two commutants and topologies.

**Hilbert tensor products.** [`HilbertPair.unitaryEquiv`](../Wormholes/HilbertPair.lean)
characterizes a bilinear realization by the product inner product,
density of the span and completeness of the target. [`pure_range`](../Wormholes/HilbertPair.lean#L64-L69)
identifies the generating sets used in `HilbertTensor.pure_dense` and
`ext_on_pure` with those of Tau Ceti's `TensorProduct.dense_span_coe_tmul`
and `TensorProduct.completion_ext`.

**Positive kernels.** [HilbertKernel](../HilbertKernel/README.md) uses Tau Ceti's
finite Gram form and `linearIsometryOfInnerEq`. The [Kolmogorov equivalence](../HilbertKernel/README.md#comparison-with-the-kolmogorov-construction)
takes the features to `K.ket`, with the first variable conjugate-linear.
The geometric proofs use the finite double sum, identified with
the library form by `K.pairing_eq_finsuppForm`.

**GNS.** `PositiveLinearMap.toGNS` has dense range for a positive functional
on a possibly nonunital C*-algebra. In the unital case `gnsVector` is the
class of the identity. In §7 the trace pairing of
bordisms (3.32) gives the inner product after applying $\zeta$
and dividing by null vectors. The project
therefore proves boundedness of composition and constructs the
[regular representation](../Wormholes/RegularAction.lean) directly.

**Compact groups.** `ContRepresentation.IsUnitary` expresses preservation
of the inner product. The Haar projection theorem also takes `Continuous π`,
which uses operator-norm continuity. [The symmetry group](../Wormholes/SymmetryGroup.lean)
gives strong continuity of the operators and their inverses. Operator-norm
continuity does not follow in arbitrary dimension. Schur orthogonality
in Tau Ceti concerns Haar matrix coefficients of irreducible unitary
representations in finite dimension, with the inner product conjugate-linear
in its first variable. [Schur orthogonality for moments](../Wormholes/SchurMoment.lean) at $\varnothing$
uses preparations, sector projections and bending. Replacing it by Haar
orthogonality would require identifying that moment with Haar integration
and establishing the required representation hypotheses first.

For W*-Cauchy completion see the
[construction from orthogonal sums and projections](../WStar/README.md#cauchy-completeness).
The [proof of reconstruction](Reconstruction.md) establishes the required
conclusions of Doplicher–Roberts reconstruction for the baby universe category.

## Geometric applications

[Binary.descent](../Wormholes/SourceBinaryDescent.lean) uses a pullback of
two monomorphisms with a comparison on the intersection.
[Binary.glued_pushout](../Wormholes/SourceBinaryPushout.lean) adds a covering
sieve, a stack in groupoids and a base pushout.
[SmoothStack.glue](../Wormholes/SourceStack.lean) specializes to open covers.

[The double](../Wormholes/GermDouble.lean) identifies two spaces along an
open partial homeomorphism. Compare [JointAtlas.exists_manifold](../Wormholes/GermJointAtlas.lean)
with `TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding` after restricting the
charts to their open sources. For a quotient specified by Mathlib glue data,
Tau Ceti also supplies `TopCat.GlueData.IsCompatible.isManifold`. [shrink_graph](../Wormholes/GermGraphShrink.lean)
controls limit points near the compact subset along which we glue.
See [the boundary after gluing](../Wormholes/SourceGermFrontier.lean)
and the [reconstruction from local time translations](../Wormholes/SourceAtlasReconstruction.lean).

The [statement and hypotheses](Statement.md) specify the data for Theorem 1.1.
See [further results and variants](../Wormholes/README.md#further-results-and-variants)
for alternative constructions.

### Connected components of a boundary

[SpatialDecomposition](../Wormholes/SpatialDecomposition.lean) uses
`TauCeti.instT1SpaceConnectedComponents`. Mathlib then gives the discrete
topology when the component space is finite, with no separation hypothesis
on the original space. `Spatial.assemble` takes continuity in both directions
from `TauCeti.connectedComponentsSigmaHomeomorph`. It retains the explicit
`Equiv.sigmaFiberEquiv` so that both pointwise formulas still hold by `rfl`.
[SpatialComponentHomeomorph](../Wormholes/SpatialComponentHomeomorph.lean) uses these formulas to compute
the homeomorphism induced by a relabeling of the components.
[SpatialDecompositionManifold](../Wormholes/SpatialDecompositionManifold.lean)
obtains finiteness from compactness and locally connected charts.

[Contents](../README.md) · [Reusable libraries](../Examples/README.md) · [Checking the proof](../verification/README.md)
