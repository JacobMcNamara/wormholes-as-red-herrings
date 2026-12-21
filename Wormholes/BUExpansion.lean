module

public import Wormholes.BUIdentity

/-!
# The action on the direct sum is characterized by its components

A map is the direct sum of the bra-ket actions if and only if it
intertwines the inclusions with those actions. In particular evaluation
cannot introduce a further choice in the action of the sum functor.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

set_option maxHeartbeats 1200000

theorem partInclusion_ext {f g : (expansionFunctor.{t} sectors cylinders).obj X ⟶ Y}
    (h : ∀ i, (partInclusion.{t} sectors cylinders i).app X ≫ f =
      (partInclusion.{t} sectors cylinders i).app X ≫ g) :
    f = g := by
  apply expansion_ext.{t} sectors cylinders X
  intro i
  have e := h i
  rw [partInclusion_app.{t}] at e
  exact e

theorem expansionMap_iff (f : X ⟶ Y)
    (g : (expansionFunctor.{t} sectors cylinders).obj X ⟶ (expansionFunctor.{t} sectors cylinders).obj Y) :
    g = (expansionFunctor.{t} sectors cylinders).map f ↔
      ∀ i, (partInclusion.{t} sectors cylinders i).app X ≫ g =
        (partFunctor.{t} sectors cylinders i).map f ≫ (partInclusion.{t} sectors cylinders i).app Y := by
  constructor
  · rintro rfl i
    exact ((partInclusion.{t} sectors cylinders i).naturality f).symm
  · intro h
    exact partInclusion_ext.{t} sectors cylinders fun i =>
      (h i).trans ((partInclusion.{t} sectors cylinders i).naturality f)

end Wormholes.TracePairingData.CBU
