module

public import Wormholes.TracedAction

/-!
# The ket of a Hilbert–Schmidt morphism and its transpose

By (3.31)–(3.32), N ↦ |N⟩_Bord induces a unitary

    𝒞_BU^HS(A → B) ≃ 𝒞_BU^HS(∅ → B ⊔ Ā).

For A = B the exchange formula in Appendix A gives a linear
transpose to endomorphisms of Ā. On a bordism N this gives
the conjugate of N†. These operations are defined before
constructing a fiber functor.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical


namespace KetBordisms
variable (kets : KetBordisms spatial disjointUnion cylinders) (partitionFunction : PartitionFunction reflection)

/-- The unitary induced by the bijection of bordism sets in (3.31). -/
def ketHomUnitary (A B : Obj) :
    bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction spatial.empty
      (disjointUnion.obj B (kets.bar A)) :=
  (bordisms.homKernel partitionFunction A B).relabelUnitary _ (kets.ketBordism A B)
    (kets.ketBordism A B).surjective
    (by intro f g; rw [bordisms.homKernel_value, bordisms.homKernel_value, kets.tracePairing_ketBordism])

@[simp] theorem ketHomUnitary_ket (f : bordisms.Hom A B) :
    kets.ketHomUnitary partitionFunction A B (bordisms.ket partitionFunction f) =
      bordisms.ket partitionFunction (kets.ketBordism A B f) :=
  (bordisms.homKernel partitionFunction A B).relabelUnitary_ket _ (kets.ketBordism A B)
    (kets.ketBordism A B).surjective
    (by intro f g; rw [bordisms.homKernel_value, bordisms.homKernel_value, kets.tracePairing_ketBordism]) f

end KetBordisms

namespace BoundaryOps.KetBoundaryIsos
variable {boundaryOps : BoundaryOps kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
  PartitionFunction reflection)

/-- Use the exchange on the boundary of |N⟩_Bord and apply the inverse of the ket identification. -/
def transposeEnd (A : Obj) :
    bordisms.HSHom partitionFunction A A ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction (kets.bar A) (kets.bar A) :=
  (kets.ketHomUnitary partitionFunction A A).trans ((ketBoundaryIsos.postUnitary partitionFunction
    spatial.empty (boundaryOps.exchange A)).trans
    (kets.ketHomUnitary partitionFunction (kets.bar A) (kets.bar A)).symm)

theorem transposeEnd_ket (gluing : boundaryOps.Gluing) (f : bordisms.Hom A A) :
    ketBoundaryIsos.transposeEnd partitionFunction A (bordisms.ket partitionFunction f) =
      bordisms.ket partitionFunction (gluing.conj (bordisms.dag f)) := by
  apply (kets.ketHomUnitary partitionFunction _ _).injective
  simp only [transposeEnd, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, kets.ketHomUnitary_ket, ketBoundaryIsos.postUnitary_ket,
      gluing.exchange]

end BoundaryOps.KetBoundaryIsos
end Wormholes.TracePairingData
