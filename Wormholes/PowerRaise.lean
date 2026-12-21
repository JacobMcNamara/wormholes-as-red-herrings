module

public import Wormholes.MixedPowerTransposeSpace
public import Wormholes.FirstNaturality

/-!
# Inserting a letter into the supported amplitude with a change of reference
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


variable {J O : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (o : O.HSProjector)
  (r : symmetricLaws.prod (sectors.rep i) J ⟶ O)

def powerPositive (a n : ℕ) (f : J ⟶ symmetricLaws.mixedPower sectors i (a,n)) :
    O ⟶ symmetricLaws.mixedPower sectors i (a,n+1) :=
  symmetricLaws.mixedPowerMorphism sectors i o a (n+1)
    (symmetricLaws.powerFirstTo sectors i j a n r ((symmetricLaws.mixedPowerMorphism sectors i j a n).symm f))

def powerNegative (b m : ℕ) (g : O ⟶ symmetricLaws.mixedPower sectors i (b,m)) :
    J ⟶ symmetricLaws.mixedPower sectors i (b+1,m) :=
  symmetricLaws.mixedPowerMorphism sectors i j (b+1) m
    (symmetricLaws.powerSecondTo sectors i j b m r ((symmetricLaws.mixedPowerMorphism sectors i o b m).symm g))

theorem powerRaise_eval_insertDual (T : ∀ p, sectors.Resolution (symmetricLaws.mixedPower sectors i p))
    (a b n m : ℕ)
    (f : J ⟶ symmetricLaws.mixedPower sectors i (a,n)) (g : O ⟶ symmetricLaws.mixedPower sectors i (b,m)) :
    mixedPowerTranspose (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) a b n m
      ((symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).eval cylinders
        (symmetricLaws.integralSectorDimensions sectors) T (a,n+1) (b,m)
        (imageDagger partitionFunction traceFolds g ≫ symmetricLaws.powerPositive sectors i j o r a n f)) =
      (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).eval cylinders
        (symmetricLaws.integralSectorDimensions sectors) T (a,n) (b+1,m)
        (imageDagger partitionFunction traceFolds (symmetricLaws.powerNegative sectors i j o r b m g) ≫ f) := by
  rw [symmetricLaws.dualizeTensorFactor_eval sectors unitorLaws twistLaws i tri hi hc hp hh T a b n m]
  apply congrArg
  obtain ⟨f,rfl⟩ := (symmetricLaws.mixedPowerMorphism sectors i j a n).surjective f
  obtain ⟨g,rfl⟩ := (symmetricLaws.mixedPowerMorphism sectors i o b m).surjective g
  unfold powerPositive powerNegative
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact symmetricLaws.dualizeTensorFactor_productTo sectors unitorLaws i j o
    (symmetricLaws.headCoherence_of_hexagon unitorLaws tri hp hh) hi hc a b n m r f g


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
