module

public import Wormholes.GluingByPairsBlocks

/-!
# Factoring a change of decomposition

Any change of the ordering and choice of endpoint of each edge is a
simultaneous reindexing, reversal of one subfamily, and a simultaneous
reindexing. The equality holds for the entire boundary isomorphism,
before applying the functor on boundaries.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram.Change

variable (d : Change hermitianData A U V)

/-- First join the two lists without changing their directions. -/
def original : BoundaryBeforeGluing hermitianData (BoundaryBeforeGluing hermitianData A d.straight) d.flipped ⟶
    BoundaryBeforeGluing hermitianData A U :=
  merge hermitianData A d.straight d.flipped ≫ blocks hermitianData (𝟙 A) d.before

/-- Reverse only the second list before joining. -/
def revised : BoundaryBeforeGluing hermitianData (BoundaryBeforeGluing hermitianData A d.straight) d.flipped ⟶
    BoundaryBeforeGluing hermitianData A V :=
  flipBlock hermitianData (BoundaryBeforeGluing hermitianData A d.straight) d.flipped ≫
    merge hermitianData A d.straight (hermitianData.dual d.flipped) ≫ blocks hermitianData (𝟙 A) d.after

theorem factor : d.original ≫ d.map = d.revised := by
  apply boundaryBeforeGluing_ext
  intro p a y
  obtain ⟨x,hx⟩ := d.testMaps p a y
  rw [pull_comp, hx, original, revised, pull_comp, pull_blocks, pull_id, d.pull_before,
    pull_merge, pull_comp, pull_comp, pull_blocks, pull_id, d.pull_after p hx, pull_merge,
    pull_flipBlock]

end GluingDiagram.Change

end Wormholes.Spatial.Germ.Outward
