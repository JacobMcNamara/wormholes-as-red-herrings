module

public import EuclideanSemigroup.Continuity
public import EuclideanSemigroup.Injectivity
public import EuclideanSemigroup.Spectral
public import EuclideanSemigroup.Energy
public import EuclideanSemigroup.Hankel
public import EuclideanSemigroup.HeatOperator

/-!
# Self-adjoint semigroups at positive times

For an overlap function satisfying `⟪v s, v t⟫ = F (s + t)` at positive
times, `EuclideanSemigroup.hankel_continuous_iff` characterizes continuity
by a bound on a single open interval. The proof uses midpoint convexity.

Use `EuclideanSemigroup.cylinder_strong_tendsto_iff_dense_jointRange` to test
strong convergence to the identity by density of the positive-time ranges.
Use `EuclideanSemigroup.cylinder_strong_tendsto_of_collars` when a densely
spanning family already comes with factorizations through positive times.
Once strong convergence holds, `EuclideanSemigroup.injective` gives
injectivity at each positive time without a norm continuity assumption.

If one positive-time operator is compact, apply
`EuclideanSemigroup.exists_joint_hilbertBasis` to the commuting family
at positive times. On each basis vector,
`EuclideanSemigroup.exists_energy_of_joint_eigenvector` gives the exponential
law for a single real energy.

Use `EuclideanSemigroup.exists_hamiltonian_of_basis` to obtain the
densely defined self-adjoint generator and recover its heat operators.
`Hamiltonian.operator_eq_of_heat_one` proves uniqueness, including the domain.
-/
