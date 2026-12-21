module

public import Wormholes.OddConjugateLine

/-!
# Invariance of the prescribed square under isomorphisms of QFTs

The auxiliary condition of GeometricExchangeCriterion is invariant
under unitary monoidal natural isomorphism. By uniqueness in
Theorem 1.1(b) it therefore depends only on the bordism data and ζ.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r a i h h'
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData Filter
open scoped Topology ComplexConjugate
namespace Bordisms
variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}
  {partitionFunction : PartitionFunction bordisms.reflection}
  (hermitianStructure : HermitianStructure boundaryGeometry) (Y : Diagrams boundaryGeometry)

namespace HermitianStructure
variable {𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction} {𝒵' : FunctorialQFT.{h'} boundaryOps
  partitionFunction}

/-- Conjugate T_A by the components of the isomorphism at A and Ā.
The two theories may have Hilbert spaces in different universes. -/
theorem HasAntiunitaryWithPrescribedSquare.transport {hermitianStructure : HermitianStructure boundaryGeometry}
    (hN : hermitianStructure.HasAntiunitaryWithPrescribedSquare 𝒵)
    (e : 𝒵.Iso 𝒵') : hermitianStructure.HasAntiunitaryWithPrescribedSquare 𝒵' := by
  obtain ⟨T,hn,hs⟩ := hN
  let V : ∀ A, 𝒵'.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵'.evolution.stateSpace (bordisms.bar A) :=
    fun A => ((e.val A).symm.trans (T A)).trans (e.val (bordisms.bar A))
  have hv (A : Obj) (x : 𝒵.evolution.stateSpace A) : V A (e.val A x) = e.val (bordisms.bar A) (T A x) := by
    change e.val (bordisms.bar A) (T A ((e.val A).symm (e.val A x))) = _
    erw [LinearIsometryEquiv.symm_apply_apply]
  refine ⟨V, ?_, ?_⟩
  · intro A C f y
    obtain ⟨x,rfl⟩ := (e.val A).surjective y
    erw [hv, ← e.property.natural, ← e.property.natural, hv, hn]
    rfl
  · intro A y
    obtain ⟨x,rfl⟩ := (e.val A).surjective y
    erw [hv A, hv (bordisms.bar A), hs, e.property.boundary]
    rfl

include Y in
theorem hasAntiunitaryWithPrescribedSquare_iff_of_partition (𝒵 : FunctorialQFT.{h} boundaryOps
    partitionFunction) (𝒵' : FunctorialQFT.{h'} boundaryOps partitionFunction) :
    hermitianStructure.HasAntiunitaryWithPrescribedSquare 𝒵 ↔
      hermitianStructure.HasAntiunitaryWithPrescribedSquare 𝒵' :=
  ⟨fun h => h.transport (Y.uniqueness 𝒵 𝒵').some,
    fun h => h.transport (Y.uniqueness 𝒵' 𝒵).some⟩

end HermitianStructure

end Bordisms
end Wormholes
