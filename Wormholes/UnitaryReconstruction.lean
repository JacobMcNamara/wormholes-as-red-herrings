module

public import Wormholes.SourceReconstruction
public import Wormholes.UnitaryComparison

/-!
# Reconstruction without postulating spin–statistics
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
universe u₀ v₀ w₀ r₀ h h'
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

namespace BoundaryOps.SymmetricLaws
variable (symmetricLaws : boundaryOps.SymmetricLaws)

variable (partitionFunction : PartitionFunction reflection) (unitorLaws : boundaryOps.UnitorLaws)
  (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : boundaryOps.Pentagon) (hh : boundaryOps.Hexagon)

include symmetricLaws unitorLaws twistLaws tri hi hs hp hh

/-- Construct a non-degenerate theory with the prescribed closed amplitudes. -/
theorem unitary_existence : Nonempty (QFTWithBilinearTensorMap.{max v₀ r₀} boundaryOps partitionFunction) := by
  obtain ⟨M⟩ := symmetricLaws.existence partitionFunction unitorLaws twistLaws tri hi hs hp hh
  exact ⟨M.toQFTWithBilinearTensorMap⟩

/-- The three reconstruction conclusions. No assumption on a supplied
theory identifies the geometric twist with its parity operator. -/
theorem unitary_reconstruction :
    Nonempty (QFTWithBilinearTensorMap.{max v₀ r₀} boundaryOps partitionFunction) ∧
    (∀ (𝒵₁ : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction)
      (𝒵₂ : QFTWithBilinearTensorMap.{h'} boundaryOps partitionFunction), Nonempty (𝒵₁.Iso 𝒵₂)) ∧
    (∀ 𝒵₁ : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction,
      CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
        ∀ B, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
          𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action B)) :=
  ⟨symmetricLaws.unitary_existence partitionFunction unitorLaws twistLaws tri hi hs hp hh,
   fun 𝒵₁ 𝒵₂ => 𝒵₁.uniqueness 𝒵₂ symmetricLaws.toGluingIdentities twistLaws,
   fun 𝒵₁ => 𝒵₁.invariance symmetricLaws.toGluingIdentities twistLaws⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
