module

public import Wormholes.TransposeFirstFactor

/-!
# Dualizing the first output of tensor powers

Removing the first output and adding a final dual input takes
the matrix image of one diagram space onto the other.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

variable (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
  (T' : ∀ n, sectors.Resolution (symmetricLaws.withDual sectors i n)) (n m : ℕ)


theorem mixedPowers_forward :
    ∀ p ∈ (symmetricLaws.mixedPowers sectors twistLaws i T T').hom (.inl (n+1)) (.inl m),
      ∃ q ∈ (symmetricLaws.mixedPowers sectors twistLaws i T T').hom (.inl n) (.inr m),
        q.1 = transposeFirstFactor (sectors.d cylinders i) n m p.1 := by
  intro p hp
  let A := (symmetricLaws.powerPrefix sectors twistLaws i).leading
  let link := A.link (symmetricLaws.sectorHSProjector_inner sectors i)
  have he := (link.matrix cylinders (symmetricLaws.integralSectorDimensions sectors) T T').base_eq
    (n+1) m
  have hp' : p ∈ ((symmetricLaws.powerFamilyDiagrams sectors twistLaws i).matrix cylinders
    (symmetricLaws.integralSectorDimensions sectors) T).hom (n+1) m :=
    he ▸ hp
  obtain ⟨q,hq,rfl⟩ := ((symmetricLaws.powerFamilyDiagrams sectors twistLaws i).matrix_mem_iff cylinders
    (symmetricLaws.integralSectorDimensions sectors) T (n+1) m p).mp hp'
  let e := Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))
  have hs : (q.1.submatrix e id, q.2) ∈ A.hom n m := by
    change ((q.1.submatrix e id).submatrix e.symm id,q.2) ∈
      (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (n+1) m
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Function.id_comp,
      Matrix.submatrix_id_id] using hq
  refine ⟨_,(link.diagrams_mem_iff cylinders (symmetricLaws.integralSectorDimensions sectors) T T'
    n m _).mpr
    ⟨_, A.link_dualizeFirstOutput (symmetricLaws.sectorHSProjector_inner sectors i) _ hs, rfl⟩,rfl⟩

theorem mixedPowers_backward :
    ∀ q ∈ (symmetricLaws.mixedPowers sectors twistLaws i T T').hom (.inl n) (.inr m),
      ∃ p ∈ (symmetricLaws.mixedPowers sectors twistLaws i T T').hom (.inl (n+1)) (.inl m),
        q.1 = transposeFirstFactor (sectors.d cylinders i) n m p.1 := by
  intro q hq
  let A := (symmetricLaws.powerPrefix sectors twistLaws i).leading
  let link := A.link (symmetricLaws.sectorHSProjector_inner sectors i)
  obtain ⟨q',hq',rfl⟩ := (link.diagrams_mem_iff cylinders (symmetricLaws.integralSectorDimensions
    sectors) T T' n m q).mp hq
  obtain ⟨b,hb,rfl⟩ := (A.link_mem_iff (symmetricLaws.sectorHSProjector_inner sectors i) n m q').mp hq'
  let e := Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))
  change (b.1.submatrix e.symm id,b.2) ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom
    (n+1) m at hb
  have hmem := ((symmetricLaws.powerFamilyDiagrams sectors twistLaws i).matrix_mem_iff cylinders
    (symmetricLaws.integralSectorDimensions sectors) T (n+1) m _).mpr ⟨_,hb,rfl⟩
  refine ⟨_,(link.matrix cylinders (symmetricLaws.integralSectorDimensions sectors) T T').base_mem
    _ hmem,?_⟩
  change matrixDualizeFirstOutput _ _ _ b.1 = matrixDualizeFirstOutput _ _ _ ((b.1.submatrix e.symm
    id).submatrix e id)
  have he : (b.1.submatrix e.symm id).submatrix e id = b.1 := by ext; simp
  rw [he]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
