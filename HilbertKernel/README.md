# Hilbert spaces from positive kernels

[Contents](../README.md) · [All eight libraries](../Examples/README.md) · [`import HilbertKernel`](../HilbertKernel.lean) · [Example](../Examples/HilbertKernel.lean)

A positive kernel on any type of labels determines a Hilbert space
spanned densely by its kets. The [examples](../Examples/HilbertKernel.lean)
identify this space unitarily with any total realization of the same
Gram matrix. They also construct a conjugation fixing a total family
with real Gram matrix. Use `open HilbertKernel` for the declarations below.

## Finite sums and completion

[PositiveKernel](PositiveKernel.lean) takes a Hermitian
complex kernel whose quadratic form on finitely supported coefficients
has nonnegative real part. The induced pairing on formal
linear combinations is conjugate-linear in its first variable.
`K.Hilbert` is the separated completion of `I →₀ ℂ` with its Gram seminorm.
The map `K.embed` annihilates precisely the vectors of squared norm zero.
The vectors `K.ket i` have inner products `K.value i j` and dense linear span.

With `open scoped ComplexOrder`, `PositiveKernel.ofPosSemidef` accepts any
`Matrix.PosSemidef k`. Conversely, `K.posSemidef` follows from Mathlib's
`Matrix.posSemidef_gram`. No finiteness assumption on the labels is needed.

## Extension and continuity

[Extension](Extension.lean) takes values on pairs of labels
in a complex Banach space. Assume that the norm of every bilinear combination
is bounded by the product of the norms of the two corresponding finite sums.
`exists_bilinear_extension` applies `LinearMap.extendOfNorm` twice to give a
continuous bilinear contraction.

[`TracePairingData.trace_bound`](../Wormholes/TracePairingData.lean)
derives the required product bound from the fold diagrams. This permits
[composition](../Wormholes/Composition.lean#L48-L76) before a C*-algebra
is available.

[Continuity](Continuity.lean) gives a filter criterion for
convergence of kets from two real overlap limits. Joint continuity of the
kernel is equivalent to norm continuity of the kets. For separable labels
this implies separability of the completion by `TopologicalSpace.IsSeparable.span`.
[Cylinders](../Wormholes/Cylinders.lean) and [Separability](../Wormholes/Separability.lean)
supply geometric hypotheses separately.

## Unitary and antiunitary identification

In [MinimalRealization](MinimalRealization.lean), the
linear extension of a Gram-preserving correspondence is Tau Ceti's
`linearIsometryOfInnerEq`. Its source family has dense span and its
target space is complete. Surjectivity follows when the source is
complete as well and the target family has dense span. The range is then
a closed subspace containing all the target generators. Uniqueness follows
from `TauCeti.eq_linearIsometryOfInnerEq`.

[`Wormholes.kernelRealizationIsometry.eq_1`](../Wormholes/MinimalRealization.lean)
uses uniqueness to give the formula for extension on finite sums.
A [unitary isomorphism of spatial manifolds](../Wormholes/UnitaryIsoAction.lean#L42-L75)
acts on the full Hilbert spaces by this argument. The dense families
used here consist of bordism operators applied to arbitrary states.
Preparations from the empty manifold alone would only determine a
unitary on their closed span.

For [reversed Gram data](Antiunitary.lean), choose Hilbert
coordinates on the target and conjugate the coefficients using
[HilbertSum](../HilbertSum/README.md). This converts the reversed Gram equality to
ordinary equality. Apply the same linear extension and return to the
original coordinates. The shared surjectivity argument also applies to
this conjugate-linear isometry. No basis or independence hypothesis is
required of the two families.

The [antiunitary on the baby universe category](../Wormholes/BUCompletedAntiunitary.lean#L58-L65)
uses the [reversed Gram identity](../Wormholes/BUIncomingAntiunitary.lean#L103-L110)
for the incoming families.

## Comparison with the Kolmogorov construction

Tau Ceti's `Analysis.PositiveDefinite.Kernel.Finsupp` proves the Gram form's symmetry,
additivity, scalar and singleton formulas. `K.pairing_eq_finsuppForm` identifies
the explicit double sum used by the project with that form.
[Mathlib](../references/README.md#dependencies)
supplies the pre-inner-product construction, completion and
`Finsupp.range_linearCombination` for the dense span.

Tau Ceti's Kolmogorov space uses Mathlib's function-valued `RKHS.OfKernel`.
The finite-sum model keeps the coefficient formulas that
[Conjugation](../Wormholes/Conjugation.lean) and
[TraceInequality](../Wormholes/TraceInequality.lean) unfold. To pass between
models, add `import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov`.
Then `K.posSemidef.kolmogorovEquiv K.ket K.inner_ket K.closure_span_ket`
is a linear isometric equivalence taking Kolmogorov features to the kets.

The declarations are available under `HilbertKernel.PositiveKernel`.
The namespace `Wormholes.PositiveKernel` also supports dot notation
for the extensions used in the proof.

[Checking the proof](../verification/README.md) · [Tau Ceti](../docs/TauCeti.md) · [Permission to reuse the code](../references/README.md#permission-to-reuse-the-code)
