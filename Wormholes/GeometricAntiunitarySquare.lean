module

public import Wormholes.GeometricExchangeStrict
public import Wormholes.BordismReconstruction

/-!
# The square of 𝒯̂_B in a unitary QFT (Definition 4.6, footnote 27)

For an abstract category of bordisms this computation keeps the
target B̄̄ explicit. The exchange of the two components of a ket
contributes (ρ_{B̄}^∨)⁻¹ ∘ ρ_B. On 𝓧-bordisms this is θ_B.
The other factor of θ_B comes from the symmetry and the action
of fermion parity. The factors cancel since θ_B² = 1, giving
𝒯̂_B̄ 𝒯̂_B = 1 under the identification B̄̄ = B.

The calculation on vectors uses non-degeneracy (4.8) to let the
auxiliary cylinder parameter tend to zero.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.Bordisms.HermitianStructure

universe u v r i a h

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry)

private theorem through_swap (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {A C V : Obj}
    (u : boundaryOps.Iso A V)
    (x : bordisms.Hom bordisms.empty (bordisms.disj A C)) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident C) u) (boundaryOps.post (boundaryOps.swap A C) x) =
      boundaryOps.post (boundaryOps.swap V C) (boundaryOps.post (boundaryOps.pair u (boundaryOps.ident C))
        x) := by
  erw [← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.swap_natural, boundaryGeometry.action.comp]

variable (Y : Diagrams boundaryGeometry)
include Y

/-- The action of (ρ_{Ā}^∨)⁻¹ ∘ ρ_A on the outgoing boundary
is that of θ_A followed by the identification of A with Ā̄. -/
theorem post_double_twist {X A : Obj} (f : bordisms.Hom X A) :
    boundaryOps.post (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A)) f = boundaryOps.post
      (hermitianStructure.inverseDualCompRho A) f := by
  obtain ⟨s, hs, g, rfl⟩ := cylinders.cut f
  have he := Y.exchange A (cylinders.atTime A s hs)
  erw [exchange_eq_swap_twist boundaryGeometry, ← hermitianStructure.ket_exchange_inverseDualCompRho,
    through_swap boundaryGeometry, through_swap boundaryGeometry,
    ← hermitianStructure.ketBordism_post, ← hermitianStructure.ketBordism_post] at he
  have hb := (bordisms.ketBordism A (bordisms.bar (bordisms.bar A))).injective
    ((boundaryGeometry.action.post_equiv (boundaryOps.swap (bordisms.bar (bordisms.bar A))
      (bordisms.bar A))).injective he)
  erw [← boundaryGeometry.action.post_comp, ← boundaryGeometry.action.post_comp, hb]
  rfl

variable {partitionFunction : PartitionFunction bordisms.reflection}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

/-- Removing an incoming collar gives the comparison on arbitrary vectors. -/
theorem map_double_twist (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    𝒵.map (boundaryOps.double A) (𝒵.map (boundaryOps.twist A) x) = 𝒵.map (hermitianStructure.inverseDualCompRho
      A) x := by
  have h (v : boundaryOps.Iso A (bordisms.bar (bordisms.bar A))) :
      Tendsto (fun s => 𝒵.evolution.op (boundaryOps.post v (cylinders.cyl A s)) x)
        (𝓝[>] (0 : ℝ)) (𝓝 (𝒵.map v x)) := by
    apply ((𝒵.map v).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x)).congr'
    exact Eventually.of_forall fun s => (𝒵.post v (cylinders.cyl A s) x).symm
  rw [← 𝒵.comp]
  apply tendsto_nhds_unique (h (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A)))
  apply (h (hermitianStructure.inverseDualCompRho A)).congr'
  exact Eventually.of_forall fun s =>
    congrArg (fun g => 𝒵.evolution.op g x) (hermitianStructure.post_double_twist Y (cylinders.cyl A s)).symm

/-- Apply the inverse of the operator of (ρ_{Ā}^∨)⁻¹ ∘ ρ_A
to 𝒯̂_Ā 𝒯̂_A x. This gives (−1)^F̂_A x. In the Pin⁺ convention
the inverse operator is itself fermion parity. -/
theorem 𝒯_square_after_inverseDualCompRho (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    (𝒵.map (hermitianStructure.inverseDualCompRho A)).symm (Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x)) =
      (𝒵.grade A).parity x := by
  have h := hermitianStructure.map_double_twist Y 𝒵 A ((𝒵.grade A).parity x)
  rw [𝒵.spin_statistics Y.laws.toGluingIdentities boundaryGeometry.twistLaws, (𝒵.grade A).involutive] at h
  have hsq : Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x) = 𝒵.map (boundaryOps.double A) x :=
    𝒵.𝒯_square Y.laws.toGluingIdentities boundaryGeometry.twistLaws A x
  erw [hsq, h, LinearIsometryEquiv.symm_apply_apply]

theorem 𝒯_square_after_inverseDualCompRho_iff_even (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    (𝒵.map (hermitianStructure.inverseDualCompRho A)).symm (Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x)) = x ↔
      (𝒵.grade A).Homogeneous false x := by
  rw [hermitianStructure.𝒯_square_after_inverseDualCompRho Y, Grading.homogeneous_false]

end Wormholes.Bordisms.HermitianStructure
