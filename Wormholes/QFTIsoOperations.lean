module

public import Wormholes.QFTComparison

/-!
# Composition and inverse of even monoidal isomorphisms of Hilbert theories
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT
universe h h' h'' i
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets}
  {𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction} {𝒵₂ : FunctorialQFT.{h'} boundaryOps
    partitionFunction} {𝒵₃ : FunctorialQFT.{h''} boundaryOps partitionFunction}

def composeIso (e : 𝒵₁.Iso 𝒵₂) (f : 𝒵₂.Iso 𝒵₃) : 𝒵₁.Iso 𝒵₃ := by
  refine ⟨fun A => (e.val A).trans (f.val A), ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (f.val spatial.empty) e.property.preservesUnit).trans f.property.preservesUnit
  · intro A B a x
    exact (congrArg (f.val B) (e.property.natural A B a x)).trans (f.property.natural A B a _)
  · intro A B u x
    exact (congrArg (f.val B) (e.property.boundary A B u x)).trans (f.property.boundary A B u _)
  · intro A x
    exact (congrArg (f.val A) (e.property.even A x)).trans (f.property.even A _)
  · intro A B x y
    exact (congrArg (f.val (disjointUnion.obj A B)) (e.property.tensor A B x y)).trans
      (f.property.tensor A B _ _)

def inverseIso (e : 𝒵₁.Iso 𝒵₂) : 𝒵₂.Iso 𝒵₁ := by
  refine ⟨fun A => (e.val A).symm, ?_, ?_, ?_, ?_, ?_⟩
  · exact (e.val spatial.empty).symm_apply_eq.mpr e.property.preservesUnit.symm
  · intro A B a x
    apply (e.val B).symm_apply_eq.mpr
    rw [e.property.natural,LinearIsometryEquiv.apply_symm_apply]
  · intro A B u x
    apply (e.val B).symm_apply_eq.mpr
    rw [e.property.boundary,LinearIsometryEquiv.apply_symm_apply]
  · intro A x
    apply (e.val A).symm_apply_eq.mpr
    rw [e.property.even,LinearIsometryEquiv.apply_symm_apply]
  · intro A B x y
    apply (e.val (disjointUnion.obj A B)).symm_apply_eq.mpr
    rw [e.property.tensor,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

end Wormholes.TracePairingData.FunctorialQFT
