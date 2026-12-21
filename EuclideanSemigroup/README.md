# Euclidean semigroups

[Contents](../README.md) · [All eight libraries](../Examples/README.md) · [`import EuclideanSemigroup`](../EuclideanSemigroup.lean) · [Example](../Examples/EuclideanSemigroup.lean)

Consider a family `T : ℝ → H →L[ℂ] H` on a complex Hilbert space.
Assume the semigroup law and self-adjointness at **strictly positive**
times. The other values are arbitrary. The [examples](../Examples/EuclideanSemigroup.lean)
deduce dense range at each positive time from norm continuity at positive
times and density of the union of the ranges. A second example gives
nonnegative energy for a nonzero joint eigenvector whose orbit converges
to it at zero, under the bound `‖T 1‖ ≤ 1`.

## Strong convergence at zero

On the universal Hilbert space, strong convergence to the identity
is a conclusion. On the full Hilbert space of a given QFT it is the
[non-degeneracy condition (4.8)](../docs/Statement.md#definition-46).
No geometric cylinder of length zero is needed.

| Module | Main result |
| --- | --- |
| [Bound](Bound.lean) | `cylinder_norm_bound_of_bounded_away` turns a bound on `[1, 2]` into one on `(0, 1]`. Doubling the time squares the norm by Mathlib's `IsSelfAdjoint.norm_mul_self`. |
| [Continuity](Continuity.lean) | With norm continuity at positive times, `cylinder_strong_tendsto_iff_dense_jointRange` characterizes strong convergence at zero by density of the union of the ranges. For `cylinder_strong_tendsto_of_collars`, each vector of a densely spanning family can lie in the range at a different positive time. |
| [Injectivity](Injectivity.lean) | `EuclideanSemigroup.injective` needs the strong limit, with no norm continuity hypothesis. Mathlib's `ContinuousLinearMap.ker_adjoint_comp_self` identifies the kernels at times `t` and `t / 2`. Iterating and passing to the limit gives trivial kernel. |
| [Spectral](Spectral.lean) | `exists_joint_hilbertBasis` diagonalizes a commuting family of self-adjoint operators with one compact injective member. The parameter type may be larger than the Hilbert space. |
| [Energy](Energy.lean) | `exists_energy_of_joint_eigenvector` gives the exponential law `T t x = exp (-t * E) • x` for a nonzero common eigenvector. Only its own orbit needs to converge to `x` at zero. |
| [ApproximateIdentity](ApproximateIdentity.lean) | `dense_positiveRanges` needs only pointwise convergence on a topological space. `tendsto_apply_of_approximateIdentity` tests a bounded operator net on those ranges in normed spaces. |

For a scalar function $F$ with $F(s+t)=\langle v_s\mid v_t\rangle$ at positive
times, the [Hankel kernel criterion](Hankel.lean)
identifies continuity with an upper bound on one nonempty open interval.
Indeed, $F$ is real and nonnegative by the diagonal formula, and
$`0\leq\|v_{s/2}-v_{t/2}\|^2`$ gives midpoint convexity. The
[one-dimensional Bernstein–Doetsch argument](Midpoint.lean)
propagates a local bound along the whole positive ray and shrinks it
by repeated bisection. The vectors can lie in any complex inner product
space. See [the application to the thermal partition function](../Wormholes/ThermalBound.lean).

Tau Ceti's `ContinuousLinearMap.tendsto_apply_of_dense` gives
the dense-set estimates in [`StrongContinuity`](../Wormholes/StrongContinuity.lean)
and [`CylinderBound`](../Wormholes/CylinderBound.lean) under an eventual
norm bound. The [Tau Ceti](../docs/TauCeti.md) structure
`StronglyContinuousSemigroup` for real-linear operators indexed by
`ℝ≥0` already assumes the identity and strong continuity at zero.

## Use in the formalization

In [Cylinders](../Wormholes/Cylinders.lean), `TracePairingData.CylinderSemigroup` supplies the
cylinder laws, continuity of the closed trace and cutting for each arrow.
The partition function and regular action give norm continuity at positive
times. [The collar criterion](Continuity.lean#L55-L64) gives
[`left_cylinder_strong`](../Wormholes/Cylinders.lean#L73-L91) and the dagger
transports it to the right. [One positive cylinder](../Wormholes/BUOneCylinder.lean)
then uses injectivity to separate multipliers. On the
[evolution side](../Wormholes/TFDCylinderInjective.lean), [`EuclideanEvolution.nondegenerate`](../Wormholes/EuclideanEvolution.lean#L53)
supplies the limit for the same injectivity proof.

## From the joint basis to energy

The [Hamiltonian](Hamiltonian.lean) is the diagonal
partial linear map with real energies, on the domain of vectors whose
energy-weighted coefficients are square summable. Tau Ceti's
`HilbertBasis.diagonalPMap` supplies its adjoint. The [heat operator](HeatOperator.lean)
determines it uniquely at time one. The lower bound is $`-\log\|T(1)\|`$
when the Hilbert space is nonzero. The quadratic-form inequality also
holds on the zero space. [UniversalHamiltonian](../Wormholes/UniversalHamiltonian.lean)
applies these results to the universal Hilbert space.

[The cylinder application](../Wormholes/TFDCylinderBasis.lean) uses the
semigroup law to prove commutation for positive times. It supplies
compactness at time one and uses injectivity from the strong limit.
The spectral theorem above then gives a single Hilbert basis for all
positive times. Compactness at **any one** positive time would suffice.

The compact member has finite-dimensional eigenspaces at nonzero eigenvalues
by Mathlib's `ContinuousLinearMap.finite_dimensional_eigenspace`, and
injectivity makes the kernel trivial. Each eigenspace is invariant under the
whole family. Mathlib's `LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute`
applies there. The compact spectral theorem makes their span dense.
Assembling the orthogonal joint eigenspaces and indexing by the resulting
set of vectors keeps the basis index in the universe of the Hilbert space.
Tau Ceti's `ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector`
handles one compact self-adjoint operator. Its
`exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute` handles a
commuting family of normal operators in finite dimension. The proof for the full family
needs both stages.

On each joint eigenvector `x`, self-adjointness and the semigroup law give
the eigenvalue `‖T (t / 2) x‖² / ‖x‖²` at time `t`. The limit at zero and
repeated doubling give strict positivity. The logarithm extends by
differences to a continuous additive map on the line, so Mathlib's
`map_real_smul` yields the exponential law. Tau Ceti's
`StronglyContinuousSemigroup.apply_eq_exp_smul_of_generator_eq_smul`
starts from an eigenvector in the domain of the generator. Here the
eigenvector is for the positive-time maps themselves. No generator
or energy sign is assumed.

[Checking the proof](../verification/README.md) · [Tau Ceti](../docs/TauCeti.md) · [Permission to reuse the code](../references/README.md#permission-to-reuse-the-code)
