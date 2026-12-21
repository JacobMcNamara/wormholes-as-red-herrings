# W*-categories, projections and operator families

[Contents](../README.md) · [All eight libraries](../Examples/README.md) · [`import WStar`](../WStar.lean) · [Example](../Examples/WStar.lean)

Two questions arise in the construction of a W*-category. How does
one exhibit a predual for the morphism spaces and prove normality?
How does one pass from generators to sums and images of projectors?
The [examples](../Examples/WStar.lean) give a predual for rectangular
intertwiners and split a projection.

* For [operator families](#the-operator-construction), start with the matrix coefficients.
* For [W*-Cauchy completion](#cauchy-completeness), see [projections](#projection-completion), [orthogonal sums](#orthogonal-sums-and-matrices) and [normal extensions](#normal-extensions).
* For [presheaves on generators](#presheaves-on-generators) or [unitary representations](#unitary-representations), the main question is how to test naturality and fullness on a generating family.

The library uses [HilbertSum](../HilbertSum/README.md) and
[SuperHilbert](../SuperHilbert/README.md).

## Which structure is supplied?

[WStar.Category](Category.lean) uses Mathlib's category,
preadditive and complex-linear structures, together with Tau Ceti's dagger
and C*-category. `WStar.WStarCategory C` asks for the existence of a Banach
predual for each hom space, in the same universe as the homs. The equivalence
is linear and preserves the given norm. A concrete category may therefore
keep its existing metric. `WStarCategory.endWStarAlgebra` gives Mathlib's
`WStarAlgebra (End X)` by composing the inverse identification with star.

This definition makes no choice of predual. When normality matters, keep
the realization and the chosen preduals visible. The operator modules
below prove continuity for that choice. They do not prove an abstract
uniqueness theorem for preduals.

[`Presentation`](Presentation.lean) specifies these preduals and
separate normality of composition. The [normality test](NormalTest.lean)
uses a jointly separating family of normal maps.

## The operator construction

Use complex inner product spaces indexed by any type. For a family of
operators `H i →L[ℂ] K i` the uniform norm is the norm in Mathlib's
dependent `lp` at infinity. The `Family` abbreviation in [`OperatorPredual`](Predual.lean)
and `WStar.OperatorFamily` denote this same space.

| Import | Result and required input |
| --- | --- |
| [WStar.Family](Family.lean) | `OperatorFamily.norm_diagonal` realizes the uniform norm on Hilbert sums. For complete fibers, `norm_adjoint_comp_self` applies Mathlib's C*-identity to this single operator. Empty families are allowed. |
| [WStar.Positivity](Positivity.lean) | `nonneg_iff_of_faithful_family` reflects positivity along jointly faithful, possibly nonunital star homomorphisms. It uses Tau Ceti's criterion for self-adjoint elements. Faithfulness of each coordinate is unnecessary. |
| [WStar.Predual](Predual.lean) | For a submodule `E`, take the norm-closed span `space E` of matrix coefficients in its strong dual. For complete target fibers, Riesz representation reconstructs an operator family. `dualEquiv` requires proof that every reconstructed family belongs to `E`. Use `reconstruct_mem_of_coefficients` or `reconstruct_intertwines` to prove this. |
| [WStar.Normal](Normal.lean) | If a bounded linear map pulls each generating coefficient into the source predual, `preadjoint` and `weakMap` give weak-star continuity. Transposes use Mathlib's `ContinuousLinearMap.precomp`, `PointwiseConvergenceCLM.precomp` and `equivWeakDual`. |
| [WStar.Transport](Transport.lean) | `continuous_evaluate_transport` applies this test through linear isometries onto concrete subspaces. |
| [WStar.Dagger](Dagger.lean) | For the coordinate adjoint the pullback conjugates coefficients and swaps the two vectors. `preDagger` is conjugate-linear. `continuous_evaluate_dagger` gives continuity on the whole dual. |
| [WStar.Grouped](Grouped.lean) | `grouped_coefficient_mem` recognizes series of coefficients on regrouped Hilbert sums, even for repeated labels. It uses the same Hölder estimate as the diagonal normality theorem. |
| [WStar.WeakLimit](WeakLimit.lean) | For eventually norm-bounded nets, convergence on coefficients implies weak-star convergence. Tau Ceti's `ContinuousLinearMap.tendsto_apply_of_dense` extends the test from the span. The bound belongs to this convergence test. |

The one-Hilbert-space ultraweak topology and bicommutant results in
[Tau Ceti](../docs/TauCeti.md) are useful comparisons. Here one needs simultaneous
relations across distinct fibers, and identities can act as proper
projections. The construction uses the dependent family throughout.

## Projection completion

[WStar.Projection](Projection.lean) needs only a dagger category
for the construction and splitting. Mathlib's `Idempotents.Karoubi` already
has the correct composition and identities. Restrict it to the full
subcategory on `dagger P.p = P.p`. The dagger on underlying arrows then
gives a dagger on the subcategory. `Projection.splits` realizes a projection
on a projection by a single projection on the original object. It produces
an inclusion whose dagger is a retraction.

For a complex-linear category, `corner P Q` is the submodule cut out by
the two equations `P.p ≫ f = f` and `f ≫ Q.p = f`. Its linear equivalence
`cornerEquiv` uses Mathlib's two support lemmas and Tau Ceti's linear
structure on the Karoubi envelope. These submodules carry the ambient
norm directly, which is why the concrete operator model uses them.

[WStar.Comparison](Comparison.lean) takes an object function
`F : A → C`. For each object `X` of `C` one chooses an object `G X`
of `A` and an isomorphism `F (G X) ≅ X`.
The resulting equivalence from the induced category uses those very
isomorphisms as its counit. Mathlib's `asEquivalence` can choose other
representatives and isomorphisms. If the specified maps are unitary,
`unit_inv` and `counit_inv` prove the dagger equations for the components.
`dagger_transport` handles arbitrary changes of endpoints by unitaries.
These facts require no preduals, linearity or decomposition into atoms.

## Orthogonal sums and matrices

1. In [WStar.OrthogonalSum](OrthogonalSum.lean),
   `IsOrthogonalSum u` records mutually orthogonal isometries into an
   object `S` which jointly determine arrows out of `S`. This avoids
   assuming an ordinary infinite categorical coproduct of bounded maps.
   Dagger and preadditivity give the finite compression formula. Additivity
   of the dagger makes each sum of finitely many range projections self-adjoint.
2. [WStar.WeakCompact](WeakCompact.lean) transports Mathlib's
   `WeakDual.isCompact_closedBall` along a specified norm-preserving linear
   equivalence to a dual. `exists_of_finite_rectangles` gives a simultaneous
   solution of weak-star closed constraints from uniformly bounded solutions
   on finite rectangles. This argument works for arbitrary index sets.
3. [WStar.Matrix](Matrix.lean) combines these facts in a Tau Ceti
   C*-category. `IsOrthogonalSum.matrix_criterion` says that a prescribed
   matrix comes from a unique arrow of norm at most `M` exactly when every
   finite rectangle extended by zero has norm at most `M`. Supply the
   predual only for the hom between the sums, and prove that fixing each
   entry is weak-star closed for that predual. Mathlib's
   `IsStarProjection.norm_le` on the endomorphism algebra controls finite
   compressions. No atomicity, choice of basis or separability is used.

These results describe arrows **between given sums**. Existence of the
sums in a specific category is a separate construction. Mathlib's finite
biproduct matrix formulas and Tau Ceti's Hilbert-space diagonal operators
alone do not characterize arbitrary bounded rectangular morphism matrices.

## Cauchy completeness

[WStar.Completion](Completion.lean) separates the object conditions
from analytic enrichment. `WStar.IsCauchyComplete.{w} C` asks for orthogonal
sums indexed by types in universe `w` and dagger splittings of self-adjoint
idempotents. The index universe matters when comparing constructions.
Mathlib's ordinary idempotent completeness allows general idempotents.
Here a splitting is an isometric inclusion whose adjoint retracts it.

`Projection.isOrthogonalSum` compresses the inclusions of an ambient sum
by the component projections. The key hypothesis for the projection
`p` on the sum is `u i ≫ p = pᵢ ≫ u i`. The two support equations then
give joint detection of arrows out of the compressed sum.
`Projection.isCauchyComplete` combines this result with the splitting theorem.
A construction of the diagonal projection is still required separately.
Tau Ceti's linear Karoubi envelope and finite additive envelope do not supply
these arbitrary orthogonal sums.

### The concrete model

Import [Wormholes.BUCompletion](../Wormholes/BUCompletion.lean) for the two
presentations. Use `open scoped Wormholes.TracePairingData.CBU` to activate the
C*- and W*-category instances.

- [CBU.projectionEquivalence](../Wormholes/BUKaroubi.lean) identifies
  supported bounded arrows with the morphisms of `WStar.Projection` on
  `BUSum`. The functors preserve dagger. `asProjection_split` and
  `asProjection_ιSum` check the concrete formulas by definitional equality.
- [CBU.sumProj](../Wormholes/BUCornerSum.lean) is the bounded diagonal.
  `CBU.isCauchyComplete` uses this construction and the explicit splittings.
  In the abstract presentation, `CBU.projection_isCauchyComplete` applies
  the general diagonal result. The stronger
  [weak-star resolution](../Wormholes/BUWeakSum.lean) follows from strong
  convergence on the regular Hilbert spaces and the coefficient preduals.
- [CBU.isClosed_weak_entry](../Wormholes/BUFiniteCompact.lean) uses separate
  normality to discharge the closedness hypothesis for
  [CBU.matrix_criterion](../Wormholes/BUMatrixCriterion.lean).
- [CBU.endAt](../Wormholes/BUPositivity.lean) evaluates an endomorphism
  on an auxiliary regular space. Its unit acts by the support projection.
  The family detects positivity, so `nonneg_dagger_square` works directly
  on rectangular arrows. This common lemma supplies the positive-square
  axiom of [Tau Ceti's C*-category](../Wormholes/BUCStarCategory.lean)
  and positivity of [trace compressions](../Wormholes/BUTraceCompression.lean).
  The concrete C*-algebra on endomorphisms is constructed first to avoid
  circular dependence.

These steps use no collar or atomicity hypothesis. The proof of the
[comparison of the two orders](../Wormholes/BUImageSums.lean) gets its
unitary comparison maps from a geometric resolution under collars. The
[one-boundary projection model](../Wormholes/ProjectorImage.lean)
records support pointwise on double-commutant families. Its
[one-term embedding](../Wormholes/BUImageEmbedding.lean) compares
these to supported operators on formal sums and preserves the entry formulas.

## Normal extensions

Let a fully faithful complex-linear dagger functor exhibit a family of
[generators](Generation.lean#L25-L36). Each object embeds isometrically
into an orthogonal sum of generators, with the adjoint as retraction.
A complex-linear dagger functor on the generators with W*-Cauchy
complete target [admits a normal extension](CauchyExtension.lean#L77-L84)
exactly when it is [normal for the preduals induced by the inclusion](NormalRestriction.lean#L24-L27).
Construct the extension by taking
[sums](SumFunctor.lean) and [splitting projections](CauchyLift.lean).
The [comparison](ExtensionComparison.lean) is the unique unitary
natural isomorphism respecting the specified restriction.
[Faithfulness](ExtensionFaithful.lean) can be tested on generators.

When the tensor products are separately normal and compatible with
the dagger, [extend a unitary tensorator](TensoratorExtension.lean)
one variable at a time. [Coherence](TensoratorCoherence.lean) can be
checked on generators. See [`universal_braided`](FullComparison.lean)
for the hypotheses and conclusion for a full monoidal subcategory and
[the finite part of the baby universe category](../Wormholes/BUBordismFinite.lean#L79-L98)
for an application.

## Presheaves on generators

Suppose a Cauchy complete W*-category has a [separately normal
Hilbert-valued pairing](HilbertRepresentation.lean#L25-L33) whose
Yoneda functor is fully faithful and represents every normal linear
dagger presheaf up to unitary natural isomorphism. Let a fully faithful
normal linear dagger functor include a family of [generators](Generation.lean#L25-L36)
as above.

* [BoundedExtension](BoundedExtension.lean) extends a uniformly
  bounded natural transformation between restrictions of two normal
  additive dagger functors. Take the diagonal on the sum and compress to the retract.
  The extension is unique and preserves the given bound.
* [BoundedPresheaf](BoundedPresheaf.lean) gives the category
  on the generators. Its morphisms have a uniform norm bound across
  objects. This matters when a presheaf has infinitely many components.
* [RestrictedYoneda](RestrictedYoneda.lean) and
  [RestrictedEquivalence](RestrictedEquivalence.lean) give
  the equivalence, with unitary unit and counit. Normality of the inverse
  on each full hom space follows from full faithfulness and normality,
  even when hom universes differ.
* [RestrictedNorm](RestrictedNorm.lean) identifies the norm with
  the supremum of component norms. [RestrictedPresentation](RestrictedPresentation.lean)
  gives the preduals and normality in both directions. A linear dagger
  functor into these presheaves is normal exactly when every evaluation is.

[Automatic boundedness](BoundedTransformation.lean) of natural transformations
between dagger functors holds when every countable family admits isometric inclusions into a common object.
See the [W*-categorical Yoneda lemma](../docs/BabyUniverse.md#the-w-categorical-yoneda-lemma)
for the application to the baby universe category.

## Unitary representations

For [strongly continuous unitary representations](../SuperHilbert/README.md#unitary-representations),
the [C*-category](UnitaryRepCStar.lean) has a
[predual given by matrix coefficients](UnitaryRepPresentation.lean).
[Fullness](HilbertFullness.lean) can be tested by compressing
intertwiners to generators. [Realizing subrepresentations](HilbertRealization.lean)
and [lifting actions from generators](HilbertSymmetryRealization.lean)
enter the [proof of Theorem 9.6](../docs/Reconstruction.md#the-representation-category).

The [transport of a symmetric monoidal structure](MonoidalTransport.lean)
along a normal complex-linear dagger equivalence preserves separate
normality of the tensor product. For a unitary dagger equivalence, the
[coherence maps and the tensorators in both directions](UnitaryTransport.lean)
are unitary. [`WStar.UnitaryTransport.Laws`](TransportLaws.lean)
collects the comparison identities used in the
[equivalence with the representation category](../Wormholes/TannakaTransport.lean).

For the preduals of the baby universe category itself, see
[`OperatorPredual`](../Wormholes/OperatorPredual.lean) and [`BUPredual`](../Wormholes/BUPredual.lean).

[Checking the proof](../verification/README.md) · [Tau Ceti](../docs/TauCeti.md) · [Permission to reuse the code](../references/README.md#permission-to-reuse-the-code)
