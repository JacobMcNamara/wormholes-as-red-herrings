module

public import Wormholes.RaisedBraid

/-!
# The amplitude of two insertions and the exchange of their reference factors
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
local notation "k₀" => repHSProjector cylinders sectors i
local notation "kj" => symmetricLaws.prodHSProjector k₀ j
local notation "kkj" => symmetricLaws.prodHSProjector k₀ kj
local notation "mixedPower" => symmetricLaws.mixedPower sectors i


def doublePositive (a n : ℕ) (f : J ⟶ mixedPower (a,n)) :
    symmetricLaws.prod (sectors.rep i) (symmetricLaws.prod (sectors.rep i) J) ⟶ mixedPower (a,n+2) :=
  symmetricLaws.powerPositive sectors i kj kkj (𝟙 _) a (n+1) (symmetricLaws.powerPositive sectors i j kj
    (𝟙 _) a n f)

def positiveSwap (a n : ℕ) : mixedPower (a,n+2) ⟶ mixedPower (a,n+2) :=
  symmetricLaws.tensorMap (symmetricLaws.headSwap k₀ k₀ (symmetricLaws.powerHSProjector sectors i n)).hom
    (𝟙 (symmetricLaws.dualObj (symmetricLaws.powerHSProjector sectors i a)))

set_option maxHeartbeats 1200000 in
include unitorLaws tri hi hp hh in
theorem doublePositive_exchange (a n : ℕ) (f : J ⟶ mixedPower (a,n)) :
    imageDagger partitionFunction traceFolds (symmetricLaws.headSwap k₀ k₀ j).hom ≫
      symmetricLaws.doublePositive sectors i j a n f =
      symmetricLaws.doublePositive sectors i j a n f ≫ symmetricLaws.positiveSwap sectors i a n := by
  rw [symmetricLaws.headSwap_self_dagger _ _ hi]
  obtain ⟨f,rfl⟩ := (symmetricLaws.mixedPowerMorphism sectors i j a n).surjective f
  unfold doublePositive powerPositive
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact symmetricLaws.ket_raiseTwice_swap (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i a)
    j k₀ unitorLaws (symmetricLaws.headCoherence_of_hexagon unitorLaws tri hp hh) hi f

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
