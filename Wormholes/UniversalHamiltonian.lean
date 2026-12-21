module

public import EuclideanSemigroup.HeatOperator
public import Wormholes.CollarSeparability
public import Wormholes.TFDCylinderBasis
public import Wormholes.BordismAxioms
public import Wormholes.UnitaryBordismCollars

/-!
# The Hamiltonian on universal preparation spaces

For Corollary B.10 use compactness of left composition through the
empty boundary, before reconstructing a tensor functor. The common
energy basis yields an actual self-adjoint partial operator and its
bounded spectral exponential on every vector.
-/

@[expose] public noncomputable section

namespace Wormholes

open EuclideanSemigroup

namespace TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} (spatial :
    bordisms.SpatialData)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders₁ :
    bordisms.CylinderSemigroup)

theorem SpatialData.compact_action {A B : Obj} (f : bordisms.Hom A B) :
    IsCompactOperator (spatial.action partitionFunction traceFolds f) :=
  ((compact_preparation_action spatial partitionFunction traceFolds (bordisms.ket partitionFunction f)).comp_clm
    (spatial.preparationUnitary partitionFunction A).symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
      (spatial.preparationUnitary partitionFunction B).toContinuousLinearEquiv.toContinuousLinearMap

variable {spatial partitionFunction cylinders₁} in
/-- The same construction applies to any nondegenerate evolution with
a compact time-one operator, including the universal evolution. -/
theorem EuclideanEvolution.exists_hamiltonian (evolution : EuclideanEvolution spatial partitionFunction
    cylinders₁) (A : Obj)
    (hk : IsCompactOperator (evolution.op (cylinders₁.cyl A 1))) :
    ∃ H : Hamiltonian (evolution.stateSpace A), IsSelfAdjoint H.operator ∧
      (∀ x : H.operator.domain,
        H.lower * ‖(x : evolution.stateSpace A)‖ ^ 2 ≤ (inner ℂ (x : evolution.stateSpace A)
          (H.operator x)).re) ∧
      ∀ t (ht : 0 < t), evolution.op (cylinders₁.cyl A t) = H.heat t ht.le := by
  obtain ⟨_, b, energy, h⟩ := evolution.cylinder_energy_basis A hk
  obtain ⟨H, _, he⟩ := exists_hamiltonian_of_basis (fun t => evolution.op (cylinders₁.cyl A t)) b energy h
  exact ⟨H, H.selfAdjoint, H.boundedBelow, he⟩

theorem SpatialData.exists_hamiltonian (A : Obj) :
    ∃ H : Hamiltonian (partitionFunction.kernel A).Hilbert, IsSelfAdjoint H.operator ∧
      (∀ x : H.operator.domain, H.lower * ‖(x : (partitionFunction.kernel A).Hilbert)‖ ^ 2 ≤
        (inner ℂ (x : (partitionFunction.kernel A).Hilbert) (H.operator x)).re) ∧
      ∀ t (ht : 0 < t), spatial.action partitionFunction traceFolds (cylinders₁.cyl A t) = H.heat t ht.le :=
  (universalEvolution spatial partitionFunction cylinders₁ traceFolds).exists_hamiltonian A
    (spatial.compact_action partitionFunction traceFolds _)

end TracePairingData

namespace UnitaryBordism.Cylinders

open CategoryTheory Spatial
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} (cylinders₂ : unitaryBordisms.Cylinders)
    [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders₂.Thermal) {ζ : unitaryBordisms.Closed → ℂ} (hζ : unitaryBordisms.Axioms ζ)

local notation "partitionFunction" => hζ.partition

/-- Corollary B.10 with only the categorical inputs. -/
theorem universal_hamiltonian (A : Boundary.{w} Component) :
    ∃ H : Hamiltonian ((partitionFunction).kernel A).Hilbert, IsSelfAdjoint H.operator ∧
      (∀ x : H.operator.domain, H.lower * ‖(x : ((partitionFunction).kernel A).Hilbert)‖ ^ 2 ≤
        (inner ℂ (x : ((partitionFunction).kernel A).Hilbert) (H.operator x)).re) ∧
      ∀ t (h : 0 < t), unitaryBordisms.bordisms.spatial.action (partitionFunction)
        (cylinders₂.diagrams ht).laws.toGluingIdentities.presentation.traceFolds (cylinders₂.cyl A t) =
          H.heat t h.le :=
  unitaryBordisms.bordisms.spatial.exists_hamiltonian (partitionFunction)
    (cylinders₂.diagrams ht).laws.toGluingIdentities.presentation.traceFolds (cylinders₂.collars ht) A

end UnitaryBordism.Cylinders
end Wormholes
