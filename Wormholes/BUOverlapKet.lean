module

public import Wormholes.KetAndTranspose
public import Wormholes.BUOverlap
public import Wormholes.BUTensorUnitComposition

/-!
# The identification 𝒞_BU^HS(A → B) ≃ ℋ_{B ⊔ Ā}

On a bordism N take the state prepared by |N⟩_Bord of (3.31).
The trace pairing (3.32) makes this identification unitary after
quotient and completion. It expresses the sum in (7.58) in the
universal Hilbert space on B ⊔ Ā.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B : Obj}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (kets : KetBordisms spatial disjointUnion cylinders)

section

variable (partitionFunction : PartitionFunction reflection)

/-- Send N ∶ A → B to the manifold state of |N⟩_Bord and extend by continuity. -/
def universalKetUnitary (A B : Obj) :
    bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] (partitionFunction.kernel (disjointUnion.obj B
      (kets.bar A))).Hilbert :=
  (kets.ketHomUnitary partitionFunction A B).trans (spatial.preparationUnitary partitionFunction _)

@[simp] theorem universalKetUnitary_ket (f : bordisms.Hom A B) :
    universalKetUnitary kets partitionFunction A B (bordisms.ket partitionFunction f) =
      (partitionFunction.kernel (disjointUnion.obj B (kets.bar A))).ket (spatial.prepare _ (kets.ketBordism
        A B f)) := by
  rw [universalKetUnitary, LinearIsometryEquiv.trans_apply, kets.ketHomUnitary_ket,
    spatial.preparationUnitary_ket]

@[simp] theorem universalKetUnitary_symm_ket (M : reflection.Filling (disjointUnion.obj B (kets.bar A))) :
    (universalKetUnitary kets partitionFunction A B).symm ((partitionFunction.kernel _).ket M) =
      bordisms.ket partitionFunction ((kets.ketBordism A B).symm ((spatial.prepare _).symm M)) := by
  apply (universalKetUnitary kets partitionFunction A B).injective
  rw [LinearIsometryEquiv.apply_symm_apply, universalKetUnitary_ket, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The formula on individual bordisms determines this unitary uniquely. -/
theorem universalKetUnitary_unique (A B : Obj)
    (V : bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] (partitionFunction.kernel (disjointUnion.obj B
      (kets.bar A))).Hilbert)
    (hV : ∀ f, V (bordisms.ket partitionFunction f) =
      (partitionFunction.kernel (disjointUnion.obj B (kets.bar A))).ket (spatial.prepare _ (kets.ketBordism
        A B f))) :
    V = universalKetUnitary kets partitionFunction A B := by
  have hu := (bordisms.homKernel partitionFunction A B).existsUnique_relabelUnitary
    (partitionFunction.kernel (disjointUnion.obj B (kets.bar A))) (fun f => spatial.prepare _
      (kets.ketBordism A B f))
    ((spatial.prepare _).surjective.comp (kets.ketBordism A B).surjective)
    (by intro f g; rw [bordisms.homKernel_value, partitionFunction.kernel_value, spatial.pairing, kets.tracePairing_ketBordism])
  exact hu.unique hV (universalKetUnitary_ket kets partitionFunction)

theorem universalKetUnitary_compose_ket (traceFolds : bordisms.TraceFolds) (f : bordisms.Hom spatial.empty B)
    (g : bordisms.Hom A spatial.empty) :
    universalKetUnitary kets partitionFunction A B (compose partitionFunction traceFolds A spatial.empty B
      (bordisms.ket partitionFunction f) (bordisms.ket partitionFunction g)) =
      (partitionFunction.kernel (disjointUnion.obj B (kets.bar A))).ket (spatial.prepare _ (kets.ketBordism A B
        (bordisms.comp f g))) := by
  rw [compose_ket, universalKetUnitary_ket]

end

open scoped Classical

/-- Equation (7.58) with target ℋ_{B ⊔ Ā}. -/
def geometricOverlap (A B : Obj) :
    overlapSum.{w} sectors cylinders A B ≃ₗᵢ[ℂ] (partitionFunction.kernel (disjointUnion.obj B
      (kets.bar A))).Hilbert :=
  (overlapEquiv.{w} sectors cylinders A B).trans (universalKetUnitary kets partitionFunction A B)

@[simp] theorem geometricOverlap_pure (A B : Obj) (i : sectors.Index)
    (x : HomFromSector.{w} sectors cylinders i B) (y : HomToSector.{w} sectors cylinders i A) :
    geometricOverlap sectors kets A B (lp.single 2 i (HilbertTensor.pure x y)) =
      universalKetUnitary kets partitionFunction A B (pairHalfERBridges sectors cylinders A B i x y) := by
  rw [geometricOverlap, LinearIsometryEquiv.trans_apply, overlapEquiv_pure]

/-- Applying the ket identification to the ∅-summand gives the ket of
the composite of the two Hilbert–Schmidt morphisms. -/
theorem universalKetUnitary_unitSectorBridge (x : bordisms.HSHom partitionFunction spatial.empty B)
    (y : bordisms.HSHom partitionFunction A spatial.empty) :
    universalKetUnitary kets partitionFunction A B (normalizedBridge sectors cylinders ((sectors.unitIso
      spatial).hom ≫ regularArrow partitionFunction traceFolds x)
      ((sectors.unitIso spatial).hom ≫ imageDagger partitionFunction traceFolds (regularArrow partitionFunction
        traceFolds y))) =
      universalKetUnitary kets partitionFunction A B (compose partitionFunction traceFolds A spatial.empty
        B x y) := by
  rw [unitSectorBridge_compose]

theorem universalKetUnitary_unitSectorBridge_ket (f : bordisms.Hom spatial.empty B)
    (g : bordisms.Hom A spatial.empty) :
    universalKetUnitary kets partitionFunction A B (normalizedBridge sectors cylinders ((sectors.unitIso
      spatial).hom ≫ regularArrow partitionFunction traceFolds (bordisms.ket partitionFunction f))
      ((sectors.unitIso spatial).hom ≫ imageDagger partitionFunction traceFolds (regularArrow partitionFunction
        traceFolds (bordisms.ket partitionFunction g)))) =
      (partitionFunction.kernel (disjointUnion.obj B (kets.bar A))).ket (spatial.prepare _ (kets.ketBordism A B
        (bordisms.comp f g))) := by
  rw [universalKetUnitary_unitSectorBridge, universalKetUnitary_compose_ket]

end Wormholes.TracePairingData.CBU
