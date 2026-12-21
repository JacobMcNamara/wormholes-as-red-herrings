# Hilbert sums and normal maps

[Contents](../README.md) · [All eight libraries](../Examples/README.md) · [`import HilbertSum`](../HilbertSum.lean) · [Example](../Examples/HilbertSum.lean)

The library constructs operators on Hilbert sums over arbitrary
index types, proves normality by testing matrix coefficients and
computes the nuclear trace of a product. The [examples](../Examples/HilbertSum.lean)
include a diagonal adjoint on one coordinate, dependent rows, the
empty family and orthogonal subfamilies. Use `open HilbertSum` for
the declarations below.

## Operators on Hilbert sums

For complex inner product spaces `E i` and `G i` and operators
`T i : E i →L[ℂ] G i`, give `lpMap T h` a proof
`h : ∃ M : ℝ, ∀ i, ‖T i‖ ≤ M`. The index type may be empty or uncountable.
The resulting operator between the two `lp` spaces at exponent 2 has norm
`⨆ i, ‖T i‖`. If there are no indices, the supremum is zero, even when
the witness for the bound is negative. The adjoint formula needs
completeness of the two families. The construction and norm bound do not.

- [Operator](Operator.lean) uses Mathlib's `lp.mapCLM` with the
  nonnegative supremum as bound. The single-coordinate, composition, norm and
  adjoint laws use Tau Ceti's `lp.mapCLM_single`, `lp.mapCLM_comp`,
  `lp.norm_mapCLM` and `lp.adjoint_mapCLM`. If the bound is already given
  explicitly, `lp.mapCLM` applies directly.
- [Sigma](Sigma.lean) gives `lpSigma`, the isometry from a sum
  of dependent rows to the single sum indexed by pairs `Σ i, κ i`. It uses
  Mathlib's `summable_sigma_of_nonneg`, `Summable.tsum_sigma` and
  `lp.norm_rpow_eq_tsum`. Mathlib's `LinearIsometryEquiv.piLpCurry` uses
  finite indices. Tau Ceti's `lp.piLpEquiv` interchanges a sequence space
  and a finite `PiLp`. Here both indices can be infinite and the second
  can depend on the first.
- [Antiunitary](Antiunitary.lean) gives `lpAntiunitary` for
  conjugate-linear isometric equivalences. The norm proof uses
  `Memℓp.mono'` and `lp.norm_toNorm`. The linear maps above and Tau
  Ceti's `LinearIsometryEquiv.lpCongrLeft` do not implement a conjugate-linear
  change of each fiber. Both this construction and `lpSigma` work for
  complex normed spaces.

## Normality on the whole dual

The domain comes with a specified isometric identification with the dual
of a complex Banach space. A contractive linear action on each coordinate
and weak-star continuity of each coordinate matrix coefficient imply
weak-star continuity of every coefficient on the sum. No norm restriction
is imposed on the variable in the dual.

- [WeakStarLimit](WeakStarLimit.lean) uses Mathlib's
  `LinearMap.dualEmbedding_surjective` for the canonical pairing, also the
  argument behind Tau Ceti's `WeakDual.exists_forall_apply_eq_apply`.
  Completeness and `inclusionInBicommutantDualLi` make the image norm closed.
  Hence norm-convergent sums of weak-star continuous linear functionals
  are weak-star continuous.
- [Diagonal](Diagonal.lean) applies Mathlib's
  `lp.summable_mul` to the two real families of norms. The resulting
  `summable_of_lp_bound` handles different input and output fibers and
  any complete normed additive target. Both `continuous_diagonal_coeff`
  and [grouped predual coefficients](../WStar/Grouped.lean) use it.
  Tau Ceti's `lp.continuous_mapCLM_apply` treats strong continuity
  with a single bound uniform over the parameter space.
- [OperatorFunctionals](OperatorFunctionals.lean) uses
  Mathlib's `ContinuousLinearMap.precomp` to pull back the norm-closed span
  of vector functionals. Tau Ceti's `ContinuousLinearMapUltraweak` uses
  a topology on a copy of the operator space defined by countable
  ampliations. Here `continuous_ultraweak_of_coeff` is stated directly
  for the closed span inside the norm dual. It does not assert a
  comparison of the two presentations.
- [Transport](Transport.lean) applies these tests through the
  given isometric identification. The two hypotheses recording equality
  of maps let callers keep their own definitions of the inverse and
  the action. The identification and coordinate action are inputs.
  The continuity statements are conclusions.

## The nuclear trace

In [Nuclear](Nuclear.lean), let $S\colon E\to F$ and
$T\colon E\to G$ be bounded operators between Hilbert spaces. Suppose
their columns are square summable with respect to a common Hilbert
basis $(b_i)$ of $E$. The expansion of $TS^\dagger$ as a sum of
rank-one operators gives `nuclear_comp_adjoint`. For $F=G$,
`hasSum_trace_comp_adjoint` computes its nuclear trace by
$\sum_i\langle S b_i\mid T b_i\rangle$. Tau Ceti supplies the projective
tensor product and nuclear trace. The trace is well defined because
every Hilbert space has the approximation property, by transport
along its basis representation. The result works over either $\mathbb R$
or $\mathbb C$ with no separability hypothesis.

## Antiunitary changes of coordinates

[AntiunitaryTransport](AntiunitaryTransport.lean) uses
Tau Ceti's `LinearIsometry.inner_map_map_eq_conj` to reverse the two slots
of a complex inner product. It needs no quaternionic structure.
Mathlib's `arrowCongrEquivₛₗ` transports a bounded operator across two
antiunitaries. The resulting map on operator spaces is conjugate-linear,
preserves the norm, and respects composition and adjoints. This supplies
the comparison for [conjugated arrows](../Wormholes/BUDoubleConjugation.lean).

## Orthogonal series

[Orthogonal](Orthogonal.lean) starts with pairwise orthogonal
vectors `q i` in a complex Hilbert space and a vector `z` such that
`⟪q i, z⟫ = ⟪q i, q i⟫` for every `i`. Then
`summable_of_orthogonal_components` gives convergence over finite subsets,
allowing arbitrary indices and zero terms. Identifying the sum with `z`
requires more information. [The thermofield double expansion](../Wormholes/TFDExpansion.lean)
uses the pairing against all pure tensors for that step.

Tau Ceti's `norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero` turns
the squared norm of each finite remainder into a bound on the sum of
squared norms. Its `orthogonalFamily_span_singleton_iff` lets Mathlib's
`OrthogonalFamily.summable_iff_norm_sq_summable` apply to the lines
spanned by the vectors. Given a sum, `hasSum_norm_sq_of_orthogonal` uses
Tau Ceti's `hasSum_norm_sq_of_pairwise_inner_eq_zero` directly, without
a completeness assumption.

## Use in the formalization

[Formal sums](../Wormholes/BUSums.lean#L58-L76) use the [diagonal operators](Operator.lean#L35-L53) to assemble
the right commutant action.
[Direct sums](../Wormholes/BUDirectSum.lean) flatten their labels and
[conjugation](../Wormholes/BUSumConjugation.lean) sums the supplied
antiunitaries. [The reconstructed action](../Wormholes/FiberMap.lean)
uses the same operator and adjoint formulas. For the
[extended functor](../Wormholes/BUExtendedNormal.lean), the sector
actions, bounds, predual identification and continuity of the individual
coefficients come from the particular category and its collars. The
Hilbert sum library supplies the passage to the entire sum.

[Checking the proof](../verification/README.md) · [Tau Ceti](../docs/TauCeti.md) · [Permission to reuse the code](../references/README.md#permission-to-reuse-the-code)
