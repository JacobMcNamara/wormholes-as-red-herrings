module

public import Wormholes.DualTensorMorphisms
public import Wormholes.MixedPowers
public import Wormholes.MorphismPairings
public import Wormholes.DualShift
public import Wormholes.TransposeVectorFactor

/-!
# Partial duality for mixed tensor powers

The input has positive degree m. The output has positive degree n + 1
and a trailing dual. After dualizing the first output the positive degrees are n and m,
and both objects carry a trailing dual.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
variable (J : MorphismDiagrams.TwinPrefix (symmetricLaws.powerPrefix sectors twistLaws i)
  (symmetricLaws.sign twistLaws sectors i))
  (h : MorphismDiagrams.CrossingLaws symmetricLaws (sectorHSProjector (cylinders := cylinders) sectors i)
    (symmetricLaws.sign twistLaws sectors i))
  (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
  (T' : ∀ n, sectors.Resolution (symmetricLaws.withDual sectors i n))

set_option maxHeartbeats 1500000

abbrev joinedPowers := J.family h (symmetricLaws.sectorHSProjector_inner sectors i)
    (symmetricLaws.integralSectorDimensions sectors) T T'

theorem leading_slice (m n : ℕ) (p)
    (hp : p ∈ (symmetricLaws.powerPrefix sectors twistLaws i).leading.hom m (n+1)) :
    (p.1.submatrix id (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))), p.2) ∈
      (symmetricLaws.powerPrefix sectors twistLaws i).slice.hom m n := by
  let c := Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))
  let d := Fin.consEquiv (n := m) (fun _ => Fin (sectors.d cylinders i))
  change (p.1.submatrix d.symm id, p.2) ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (m+1)
    (n+1) at hp
  change ((p.1.submatrix id c).submatrix d.symm c.symm, p.2) ∈
    (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (m+1) (n+1)
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.id_comp] using hp

theorem slice_leading (m n : ℕ) (p)
    (hp : p ∈ (symmetricLaws.powerPrefix sectors twistLaws i).slice.hom m n) :
    (p.1.submatrix id (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))).symm, p.2) ∈
      (symmetricLaws.powerPrefix sectors twistLaws i).leading.hom m (n+1) := hp

theorem joinedPowers_dualizeFirstOutput (n m : ℕ) :
    (symmetricLaws.joinedPowers sectors twistLaws i J h T T').PairingPreservingSurjection (.inr (n+1))
      (.inl m) (.inr n) (.inr m)
      (transposeVectorFactor (Fin (sectors.d cylinders i)) (Fin n → Fin (sectors.d cylinders i)) (Fin m →
        Fin (sectors.d cylinders i))
        (Fin (n+1) → Fin (sectors.d cylinders i)) (symmetricLaws.sign twistLaws sectors i)
        (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))))
      (symmetricLaws.shiftDual (symmetricLaws.powerHSProjector sectors i n)
        (symmetricLaws.powerHSProjector sectors i m)
        (sectorHSProjector (cylinders := cylinders) sectors i)) where
  forward := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := (J.reverse_mem h (symmetricLaws.sectorHSProjector_inner sectors i)
      (symmetricLaws.integralSectorDimensions sectors) T T' (n+1) m p).mp hp
    apply (J.partialTranspose_mem h (symmetricLaws.sectorHSProjector_inner sectors i)
      (symmetricLaws.integralSectorDimensions sectors) T T' n m _).mpr
    refine ⟨_,(symmetricLaws.powerPrefix sectors twistLaws i).slice.dagger _ (symmetricLaws.leading_slice
      sectors twistLaws i m n q hq),
      Prod.ext rfl ?_⟩
    exact (symmetricLaws.shiftDual_dualizeFirstOutput (symmetricLaws.powerHSProjector sectors i n)
      (symmetricLaws.powerHSProjector sectors i m)
      (sectorHSProjector (cylinders := cylinders) sectors i) q.2).symm
  onto := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := (J.partialTranspose_mem h (symmetricLaws.sectorHSProjector_inner sectors i)
      (symmetricLaws.integralSectorDimensions sectors) T T' n m q).mp hq
    have hp' := (symmetricLaws.powerPrefix sectors twistLaws i).slice.dagger p hp
    have hf := symmetricLaws.slice_leading sectors twistLaws i m n _ hp'
    refine ⟨_,(J.reverse_mem h (symmetricLaws.sectorHSProjector_inner sectors i)
      (symmetricLaws.integralSectorDimensions sectors) T T' (n+1) m _).mpr ⟨_,hf,rfl⟩,Prod.ext ?_ ?_⟩
    · have he := transposeVectorFactor_inverse (Fin (sectors.d cylinders i)) (Fin n →
        Fin (sectors.d cylinders i))
        (Fin m → Fin (sectors.d cylinders i)) (Fin (n+1) → Fin (sectors.d cylinders i))
          (symmetricLaws.sign twistLaws sectors i)
        (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))) p.1ᴴ
      rw [Matrix.conjTranspose_conjTranspose] at he
      exact he
    · have he := symmetricLaws.shiftDual_dualizeFirstOutput (symmetricLaws.powerHSProjector sectors i n)
        (symmetricLaws.powerHSProjector sectors i m)
        (sectorHSProjector (cylinders := cylinders) sectors i) (imageDagger partitionFunction traceFolds p.2)
      rw [imageDagger_invol] at he
      exact he
  matrix := transposeVectorFactor_pairing _ _ _ _ _ _ h.sq
  arrow := symmetricLaws.shiftDual_inner (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i m)
    (sectorHSProjector (cylinders := cylinders) sectors i)


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
