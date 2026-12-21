module

public import Wormholes.LoweredCrossing
public import Wormholes.PowerRaise
public import Wormholes.PartialTraceSimple

/-!
# Partial trace of the mixed product of two negative insertions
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
local notation "vn" => symmetricLaws.powerNegative sectors i j vj (𝟙 _)
local notation "mixedPower" => symmetricLaws.mixedPower sectors i

private theorem traceBetween {A B C D X Y K : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) (b : B.HSProjector) (c : C.HSProjector) (d : D.HSProjector) (k : K.HSProjector)
    (l : A ⟶ B) (s : symmetricLaws.prod K B ⟶ X) (f : X ⟶ Y) (t : Y ⟶ symmetricLaws.prod K C)
    (r : C ⟶ D) (e : ℂ) (g : B ⟶ C)
    (h : symmetricLaws.leftTrace b c k (s ≫ f ≫ t) = e • g) :
    symmetricLaws.leftTrace a d k ((symmetricLaws.tensorMap (𝟙 K) l ≫ s) ≫ f ≫ t ≫ symmetricLaws.tensorMap
      (𝟙 K) r) =
      e • (l ≫ g ≫ r) := by
  have ht := symmetricLaws.leftTrace_natural b c k a d l (s ≫ f ≫ t) r
  rw [h] at ht
  simpa only [Category.assoc, Linear.smul_comp, Linear.comp_smul] using ht

include tri hi hc hp hh in
theorem positiveOfMixed_lowerBoth (twistLaws : boundaryOps.TwistLaws) (a b n m : ℕ)
    (f : symmetricLaws.prod (sectors.rep i) J ⟶ mixedPower (a,n)) (g : symmetricLaws.prod (sectors.rep i) J ⟶ mixedPower (b,m)) :
    symmetricLaws.leftTrace (symmetricLaws.powerHSProjector sectors i (m+a))
      (symmetricLaws.powerHSProjector sectors i (n+b)) (repHSProjector cylinders sectors i)
      (symmetricLaws.positiveOfMixed sectors unitorLaws i (b+1) (a+1) n m
        (imageDagger partitionFunction traceFolds (vn b m g) ≫ vn a n f)) =
      symmetricLaws.sign twistLaws sectors i • symmetricLaws.positiveOfMixed sectors unitorLaws i b a n m
        (imageDagger partitionFunction traceFolds g ≫ f) := by
  obtain ⟨f,rfl⟩ := (symmetricLaws.mixedPowerMorphism sectors i vj a n).surjective f
  obtain ⟨g,rfl⟩ := (symmetricLaws.mixedPowerMorphism sectors i vj b m).surjective g
  unfold powerNegative
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, symmetricLaws.positiveOfMixed_product sectors unitorLaws
    i j hc,
    symmetricLaws.positiveOfMixed_product sectors unitorLaws i vj hc]
  let k := repHSProjector cylinders sectors i
  let v := symmetricLaws.powerHSProjector sectors i a
  let w := symmetricLaws.powerHSProjector sectors i b
  let x := symmetricLaws.powerHSProjector sectors i n
  let y := symmetricLaws.powerHSProjector sectors i m
  have ht := symmetricLaws.biCrossed_lowerBoth x y v w j k unitorLaws
    (symmetricLaws.headCoherence_of_hexagon unitorLaws tri hp hh) hi (symmetricLaws.sign twistLaws sectors i)
      (symmetricLaws.sectorPartialTraceOfSymmetry sectors twistLaws i) f g
  exact symmetricLaws.traceBetween (symmetricLaws.powerHSProjector sectors i (m+a))
    (symmetricLaws.prodHSProjector v y)
    (symmetricLaws.prodHSProjector w x) (symmetricLaws.powerHSProjector sectors i (n+b)) k
      (symmetricLaws.powerAppend sectors unitorLaws i a m).inv
    (symmetricLaws.assocIso k v y).inv _ (symmetricLaws.assocIso k w x).hom (symmetricLaws.powerAppend sectors
      unitorLaws i b n).hom
    (symmetricLaws.sign twistLaws sectors i) _ ht

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
