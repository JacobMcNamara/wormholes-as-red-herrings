module

public import Wormholes.RaisedCrossing
public import Wormholes.PowerRaise

/-!
# The mixed product of two positive insertions is a transported padding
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
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))


open MorphismDiagrams

variable {J : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector)

local notation "vj" => symmetricLaws.prodHSProjector (repHSProjector cylinders sectors i) j
local notation "vp" => symmetricLaws.powerPositive sectors i j vj (𝟙 _)
local notation "mixedPower" => symmetricLaws.mixedPower sectors i


private theorem padBetween {A B C D L N K X Y : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A ≅ B) (b : C ≅ D)
    (l : L ⟶ X) (s : X ⟶ symmetricLaws.prod K A) (f : A ⟶ C)
    (t : symmetricLaws.prod K C ⟶ Y) (r : Y ⟶ N) :
    l ≫ (s ≫ symmetricLaws.tensorMap (𝟙 K) f ≫ t) ≫ r =
      ((l ≫ s) ≫ symmetricLaws.tensorMap (𝟙 K) a.hom) ≫
        symmetricLaws.tensorMap (𝟙 K) (a.inv ≫ f ≫ b.hom) ≫
          symmetricLaws.tensorMap (𝟙 K) b.inv ≫ t ≫ r := by
  simp only [symmetricLaws.leftTensor_comp, Category.assoc, symmetricLaws.leftTensor_cancel_assoc]

include tri hi hc hp hh in
theorem positiveOfMixed_raiseBoth (a b n m : ℕ)
    (f : J ⟶ mixedPower (a,n)) (g : J ⟶ mixedPower (b,m)) :
    symmetricLaws.positiveOfMixed sectors unitorLaws i b a (n+1) (m+1)
      (imageDagger partitionFunction traceFolds (vp b m g) ≫ vp a n f) =
    (symmetricLaws.moveFirstFactorIso sectors unitorLaws i a m).inv ≫ symmetricLaws.tensorMap (𝟙 (sectors.rep i))
      (symmetricLaws.positiveOfMixed sectors unitorLaws i b a n m (imageDagger partitionFunction traceFolds g ≫
        f)) ≫
        (symmetricLaws.moveFirstFactorIso sectors unitorLaws i b n).hom := by
  obtain ⟨f,rfl⟩ := (symmetricLaws.mixedPowerMorphism sectors i j a n).surjective f
  obtain ⟨g,rfl⟩ := (symmetricLaws.mixedPowerMorphism sectors i j b m).surjective g
  unfold powerPositive
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, symmetricLaws.positiveOfMixed_product sectors unitorLaws
    i vj hc,
    symmetricLaws.positiveOfMixed_product sectors unitorLaws i j hc]
  let k := repHSProjector cylinders sectors i
  let v := symmetricLaws.powerHSProjector sectors i a
  let w := symmetricLaws.powerHSProjector sectors i b
  let x := symmetricLaws.powerHSProjector sectors i n
  let y := symmetricLaws.powerHSProjector sectors i m
  have ht := symmetricLaws.biCrossed_raiseBoth x y v w j k unitorLaws
    (symmetricLaws.headCoherence_of_hexagon unitorLaws tri hp hh) hi f g
  unfold powerFirstTo
  erw [ht]
  exact symmetricLaws.padBetween (K := sectors.rep i) (symmetricLaws.powerAppend sectors unitorLaws i a m)
    (symmetricLaws.powerAppend sectors unitorLaws i b n) (symmetricLaws.powerAppend sectors unitorLaws i a
      (m+1)).inv
    (symmetricLaws.headSwap k v y).inv (symmetricLaws.biCrossed w v j g f) (symmetricLaws.headSwap k w x).hom
    (symmetricLaws.powerAppend sectors unitorLaws i b (n+1)).hom

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
