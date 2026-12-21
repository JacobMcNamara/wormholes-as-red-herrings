module

public import Wormholes.SlideExchange
public import Wormholes.MoveFirstFactor

/-!
# The inverse single-letter exchange on positive powers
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


variable (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)

def moveFirstFactorIso (b n : ℕ) :
    symmetricLaws.powerObj sectors i (n+b+1) ≅ symmetricLaws.powerObj sectors i (n+1+b) :=
  symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing
    (Iso.refl (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i b n).symm ≪≫
    symmetricLaws.headSwap (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i b)
      (symmetricLaws.powerHSProjector sectors i n) ≪≫
    symmetricLaws.powerAppend sectors unitorLaws i b (n+1)

theorem moveFirstFactorIso_hom (b n : ℕ) :
    (symmetricLaws.moveFirstFactorIso sectors unitorLaws i b n).hom = symmetricLaws.moveFirstFactor sectors
      unitorLaws i b n := rfl

theorem moveFirstFactorIso_inv (b n : ℕ) :
    (symmetricLaws.moveFirstFactorIso sectors unitorLaws i b n).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.moveFirstFactor sectors unitorLaws i b n) := by
  change ((symmetricLaws.powerAppend sectors unitorLaws i b (n+1)).inv ≫
    (symmetricLaws.headSwap (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i b)
      (symmetricLaws.powerHSProjector sectors i n)).inv) ≫
    symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i b n).hom = _
  change _ = imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (𝟙 (sectors.rep i))
    (symmetricLaws.powerAppend sectors unitorLaws i b n).inv ≫
    (symmetricLaws.headSwap (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i b)
      (symmetricLaws.powerHSProjector sectors i n)).hom ≫
      (symmetricLaws.powerAppend sectors unitorLaws i b (n+1)).hom)
  simp only [imageDagger_comp, symmetricLaws.powerAppend_unitary, symmetricLaws.headSwap_unitary,
    tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, imageDagger_invol]
  congr 1
  exact (imageDagger_comp partitionFunction traceFolds
    (symmetricLaws.headSwap (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i b)
      (symmetricLaws.powerHSProjector sectors i n)).hom
    (symmetricLaws.powerAppend sectors unitorLaws i b (n+1)).hom).symm

theorem append_moveFirstFactor_inv
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B)) (b n : ℕ) :
    (symmetricLaws.powerAppend sectors unitorLaws i b (n+1)).hom ≫
      (symmetricLaws.moveFirstFactorIso sectors unitorLaws i b n).inv =
      symmetricLaws.swapThenJoin (symmetricLaws.powerHSProjector sectors i n)
        (symmetricLaws.powerHSProjector sectors i b) (repHSProjector cylinders sectors i) ≫
        (symmetricLaws.powerAppend sectors unitorLaws i (b+1) n).hom := by
  let v := repHSProjector cylinders sectors i
  let w := symmetricLaws.powerHSProjector sectors i b
  let x := symmetricLaws.powerHSProjector sectors i n
  let p : symmetricLaws.prod (symmetricLaws.powerObj sectors i b) (symmetricLaws.prod (sectors.rep i)
    (symmetricLaws.powerObj sectors i n)) ≅
      symmetricLaws.powerObj sectors i (n+1+b) := symmetricLaws.powerAppend sectors unitorLaws i b (n+1)
  let f := symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i b n).hom
  rw [symmetricLaws.swapThenJoin_eq]
  change p.hom ≫ (p.inv ≫ (symmetricLaws.headSwap v w x).inv) ≫ f =
    ((symmetricLaws.headSwap w v x).hom ≫ (symmetricLaws.assocIso v w x).inv) ≫
      (symmetricLaws.assocIso v w x).hom ≫ f
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, symmetricLaws.headSwap_inv _ _ _ hi]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
