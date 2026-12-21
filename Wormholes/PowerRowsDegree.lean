module

public import Wormholes.PowerRows
public import Wormholes.BlockDiagrams

/-!
# The degree constraint on the positive and dual comparisons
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


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

theorem powerRows_off (a b m l : ℕ) (h : m + a ≠ l + b) :
    (symmetricLaws.powerRows sectors unitorLaws twistLaws i).hom (a,m) (b,l) = ⊥ := by
  apply eq_bot_iff.mpr
  intro p hp
  rw [Submodule.mem_bot]
  have he := (symmetricLaws.powerRows_mem_iff sectors unitorLaws twistLaws i a b m l p).mp hp
  unfold powerFamilyDiagrams at he
  rw [MorphismDiagrams.family_offDiag _ _ _ _ _ _ _ h, Submodule.mem_bot] at he
  apply Prod.ext
  · have hm : p.1.submatrix (wordAppend (sectors.d cylinders i) a m).symm
        (wordAppend (sectors.d cylinders i) b l).symm = 0 := congrArg Prod.fst he
    ext z c
    have ht := congrFun (congrFun hm (wordAppend (sectors.d cylinders i) a m z))
      (wordAppend (sectors.d cylinders i) b l c)
    simpa using ht
  · have hf : (symmetricLaws.powerAppend sectors unitorLaws i b l).inv ≫ p.2 ≫
      (symmetricLaws.powerAppend sectors unitorLaws i a m).hom = 0 :=
      congrArg Prod.snd he
    have hg := congrArg (fun f => (symmetricLaws.powerAppend sectors unitorLaws i b l).hom ≫ f ≫
      (symmetricLaws.powerAppend sectors unitorLaws i a m).inv) hf
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id, Limits.zero_comp, Limits.comp_zero] at hg
    exact hg

theorem powerRows_mixed_off (s : ℕ → ℕ → ℂ) (a b m l : ℕ) (h : m + a ≠ l + b) :
    MorphismDiagrams.BlockRows.mixed symmetricLaws (symmetricLaws.powerHSProjector sectors i)
      (PowerBasisIndex (sectors.d cylinders i))
      (symmetricLaws.powerRows sectors unitorLaws twistLaws i) s a b m l = ⊥ := by
  unfold MorphismDiagrams.BlockRows.mixed
  rw [symmetricLaws.powerRows_off sectors unitorLaws twistLaws i a b m l h, Submodule.map_bot]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
