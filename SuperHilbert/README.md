# Parity and unitary involutions

[Contents](../README.md) · [All eight libraries](../Examples/README.md) · [`import SuperHilbert`](../SuperHilbert.lean) · [Example](../Examples/SuperHilbert.lean)

Starting from a unitary involution, one obtains the orthogonal
decomposition into even and odd subspaces. The [examples](../Examples/SuperHilbert.lean)
compute the error of approximation by an even vector and construct a
unitary exchanging the two subspaces when parity has trace zero in
finite dimension. Use `open SuperHilbert` for the declarations below.

The library also treats [unitary representations](#unitary-representations)
in arbitrary Hilbert dimension.

## Orthogonal decomposition

[Grading](Grading.lean) takes a complex inner product
space and a linear isometric equivalence `grading₁.parity` whose square is the
identity. The grading is supplied. For `grading₁.Homogeneous p x`, the convention
is `false` for even (eigenvalue +1) and `true` for odd (eigenvalue −1).
Each sector inherits the original positive inner product.

* `grading₁.subspace_eq_eigenspace` identifies the two submodules with Mathlib's
  eigenspaces. Closedness follows from `ContinuousLinearMap.isClosed_eigenspace`.
* `grading₁.component p` is a bounded endomorphism. The two values are the half-sum
  and half-difference of the identity and parity. Tau Ceti's
  `ContinuousLinearMap.equivEigenspaceProd` gives membership of each
  component in its eigenspace and reconstruction by addition. The
  endomorphism formulas retain definitional evaluation on each Boolean.
  Tau Ceti's algebraic `Module.End.eigenProjOfInvolutive` has an
  eigenspace as codomain.
* Isometry gives orthogonality of the two sectors. Mathlib's Pythagorean
  identity then gives `grading₁.norm_sq_components`. To compare two bounded
  bilinear maps it suffices to check all four pairs of sectors, by
  `grading₁.continuousBilinearMap_ext_of_homogeneous`.
* Only `grading₁.parity_adjoint` requires completeness. It uses
  `LinearIsometryEquiv.adjoint_eq_symm` and involutivity.

## Finite-dimensional conjugacy

[InvolutionConjugacy](InvolutionConjugacy.lean) proves
`unitary_involution_conjugacy` for complex-linear isometric involutions
`U` and `V` on possibly different finite-dimensional spaces. Equal ambient
dimensions and equal traces suffice for a unitary `T` with `V (T x) = T (U x)`.

Mathlib's `LinearMap.IsProj.trace` computes both sector dimensions directly
from the projections. Tau Ceti's `TauCeti.LinearMap.two_mul_finrank_ker_one_add_of_sq_eq_one`
also gives the odd dimension via a kernel. Using projections handles both
signs with one argument. Tau Ceti's
`nonempty_linearIsometryEquiv_iff_finrank_eq` supplies matching sector
isometries. `Grading.exists_unitary_intertwiner` assembles them and applies
Mathlib's `LinearIsometry.toLinearIsometryEquiv`.

## Unitary representations

[`UnitaryRep`](UnitaryRep.lean) uses strong continuity and bounded
intertwiners. For a compact Hausdorff group $G$, suppose
the matrix coefficients of a family of representations separate
points, include the constant $1$ and are closed under products and
conjugation. Their span is [uniformly dense](CoefficientSystem.lean)
in $C(G)$.
[Haar averages of rank-one operators](UnitaryAverage.lean) then give
[dense span of the images of intertwiners](CoefficientDensity.lean)
from this family into any continuous unitary representation.

One can take [intertwiners with pairwise orthogonal images](OrthogonalIntertwiners.lean).
On each such image, $Tx\mapsto\sqrt{T^\dagger T}\thinspace x$ gives the
[isometry](IntertwinerEmbedding.lean) into the corresponding summand.
This realizes the target representation as a subrepresentation of a sum.

[Schur's lemma](UnitaryRepSchur.lean) characterizes irreducibility
of a nonzero representation by the scalar endomorphism condition.
[Continuous functional calculus](SpectralScalar.lean) treats the
self-adjoint case. See also the [criterion for equivalence](UnitaryRepEquivalence.lean)
with a category of unitary representations.

## Use in the formalization

[Graded factorization](../Wormholes/GradedFactorization.lean) supplies
the evenness of $1\in\widetilde{\mathcal H}_\varnothing$, bordism operators and tensor maps.
[ExchangeChoice](../Wormholes/ExchangeChoice.lean) applies conjugacy after
establishing the dimensions and traces of the two transpositions.
[Categorical projectors](../Bosonization/ParityProjectors.lean) use the
same signs in a linear category where a Hilbert norm is unavailable.

[`Grading`](../Wormholes/Grading.lean) and [`InvolutionConjugacy`](../Wormholes/InvolutionConjugacy.lean)
export the results under `Wormholes`. In
[`BUExtendedGrade`](../Wormholes/BUExtendedGrade.lean), `gradeOfOperator`
applies to a unitary involution and `extendedGrade` uses the completed
twist. See [Theorem 9.6](../docs/Reconstruction.md#the-representation-category)
for the application of the results on representations.

[Checking the proof](../verification/README.md) · [Tau Ceti](../docs/TauCeti.md) · [Permission to reuse the code](../references/README.md#permission-to-reuse-the-code)
