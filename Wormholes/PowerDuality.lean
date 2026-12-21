module

public import Wormholes.MixedPowerDuality
public import Wormholes.TransposeFirstFactor

/-!
# Partial duality from tensor powers to mixed tensor powers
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

set_option maxHeartbeats 1000000 in
theorem joinedPowers_first (n m : ℕ) :
    (symmetricLaws.joinedPowers sectors twistLaws i J h T T').PairingPreservingSurjection (.inl (n+1))
      (.inl m) (.inl n) (.inr m)
      (transposeFirstFactor (sectors.d cylinders i) n m)
      (symmetricLaws.dualizeFirstOutput (symmetricLaws.powerHSProjector sectors i n)
        (sectorHSProjector (cylinders := cylinders) sectors i)
        (symmetricLaws.powerHSProjector sectors i m)) where
  forward := by
    intro p hp
    unfold joinedPowers MorphismDiagrams.TwinPrefix.family at hp ⊢
    rw [MorphismDiagrams.Link.join_base_eq] at hp
    rw [MorphismDiagrams.Link.join_maps_eq]
    let c := Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))
    have hs : (p.1.submatrix c id,p.2) ∈ (symmetricLaws.powerPrefix sectors twistLaws i).leading.hom n m := by
      change ((p.1.submatrix c id).submatrix c.symm id,p.2) ∈
        (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (n+1) m
      have he : (p.1.submatrix c id).submatrix c.symm id = p.1 := by ext; simp
      rw [he]
      exact hp
    exact ⟨_,hs,rfl⟩
  onto := by
    intro p hp
    unfold joinedPowers MorphismDiagrams.TwinPrefix.family at hp ⊢
    rw [MorphismDiagrams.Link.join_maps_eq] at hp
    rw [MorphismDiagrams.Link.join_base_eq]
    obtain ⟨q,hq,rfl⟩ := hp
    let c := Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))
    change (q.1.submatrix c.symm id,q.2) ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom
      (n+1) m at hq
    refine ⟨_,hq,Prod.ext ?_ rfl⟩
    change matrixDualizeFirstOutput _ _ _ ((q.1.submatrix c.symm id).submatrix c id) =
      matrixDualizeFirstOutput _ _ _ q.1
    have he : (q.1.submatrix c.symm id).submatrix c id = q.1 := by ext; simp
    rw [he]
  matrix := transposeFirstFactor_pairing _ _ _
  arrow := symmetricLaws.dualizeFirstOutput_inner (symmetricLaws.powerHSProjector sectors i n)
    (sectorHSProjector (cylinders := cylinders) sectors i)
    (symmetricLaws.powerHSProjector sectors i m)


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
