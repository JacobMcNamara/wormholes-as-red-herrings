module

public import Wormholes.SweepSplit

/-!
# Moving a block by moving its tail followed by its first letter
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
  (h : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

set_option maxRecDepth 4000 in
include h in
theorem blockSweep_step (a b m : ℕ) :
    symmetricLaws.blockSweep sectors unitorLaws i (a+1) b m =
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.blockSweep sectors unitorLaws i a b m) ≫
        symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i b
          (m+a)).inv ≫
          (symmetricLaws.headSwap (repHSProjector cylinders sectors i)
            (symmetricLaws.powerHSProjector sectors i b)
            (symmetricLaws.powerHSProjector sectors i (m+a))).hom ≫
              (symmetricLaws.powerAppend sectors unitorLaws i b (m+a+1)).hom := by
  let y := symmetricLaws.powerHSProjector sectors i (m+b)
  let j := symmetricLaws.powerHSProjector sectors i (m+a)
  let x := symmetricLaws.powerHSProjector sectors i m
  let v := repHSProjector cylinders sectors i
  let w := symmetricLaws.powerHSProjector sectors i a
  let k := symmetricLaws.powerHSProjector sectors i b
  let f := (symmetricLaws.powerAppend sectors unitorLaws i b m).inv
  let g := (symmetricLaws.powerAppend sectors unitorLaws i a m).hom
  let d := (symmetricLaws.powerAppend sectors unitorLaws i a (m+b)).inv
  let r := (symmetricLaws.powerAppend sectors unitorLaws i b (m+a+1)).hom
  change (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) d ≫ (symmetricLaws.assocIso v w y).inv) ≫
    symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod (sectors.rep i) (symmetricLaws.powerObj sectors i a))) f ≫
    (symmetricLaws.headSwap (symmetricLaws.prodHSProjector v w) k x).hom ≫
    symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i b)) ((symmetricLaws.assocIso v w x).hom ≫
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) g) ≫ r = _
  rw [Category.assoc]
  refine (congrArg (fun t => symmetricLaws.tensorMap (𝟙 (sectors.rep i)) d ≫ t)
    (symmetricLaws.sweep_split_assoc x y v w j k unitorLaws h f g r)).trans ?_
  simp only [blockSweep, symmetricLaws.leftTensor_comp, Category.assoc, symmetricLaws.leftTensor_cancel_assoc]
  rfl


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
