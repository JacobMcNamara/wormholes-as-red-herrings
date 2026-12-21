module

public import Wormholes.BUExtendedSpace
public import Wormholes.BUCornerGeneration

/-!
# Totality of the original labels in the extended Hilbert space

Each coordinate of a vector is a morphism from a sector. Its composites
with the projections to the ambient labels determine all matrix entries
of that morphism, including for an arbitrary projection image.
-/

@[expose] public section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- The extended label maps have jointly total image. -/
theorem extendedManifold_total (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (cylinders : bordisms.CylinderSemigroup) (X : CBU.{w} bordisms partitionFunction traceFolds)
    (x : extendedSpace sectors cylinders X) (h : ∀ i, extendedMap sectors cylinders (dagger
      (X.summandToImage i)) x = 0) :
    x = 0 := by
  apply lp.ext
  funext d
  refine summandToImage_ext (f := x d) (g := (0 : sector sectors d.1 ⟶ X)) ?_
  intro i j
  have hj : (x d : sector sectors d.1 ⟶ X) ≫ dagger (X.summandToImage j) = 0 := by
    exact congrArg (fun y : extendedSpace sectors cylinders (embedding.{w}.obj (X.ambient.summandObject j)) =>
      y d) (h j)
  rw [hj, Limits.zero_comp]

end Wormholes.TracePairingData.CBU
