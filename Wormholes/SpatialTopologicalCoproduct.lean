module

public import Wormholes.SpatialGluingAndUnion
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Constructions.SumProd

/-!
# The coproduct of two topological spaces

A continuous map from the disjoint union is determined by its
restrictions to the two summands, and any two restrictions suffice.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe k

def topSum (X Y : TopCat.{k}) : UnionCone X Y where
  apex := TopCat.of (Sum X Y)
  leftMap := TopCat.ofHom ⟨Sum.inl, continuous_inl⟩
  rightMap := TopCat.ofHom ⟨Sum.inr, continuous_inr⟩
  universal := by
    intro T f g
    let h : TopCat.of (Sum X Y) ⟶ T := TopCat.ofHom
      ⟨Sum.elim f g, f.hom.continuous.sumElim g.hom.continuous⟩
    refine ⟨h,⟨rfl,rfl⟩,?_⟩
    rintro m ⟨ml,mr⟩
    apply TopCat.ext
    rintro (x | y)
    · exact congrArg (fun p : X ⟶ T => p x) ml
    · exact congrArg (fun q : Y ⟶ T => q y) mr

theorem topSum_left (X Y : TopCat.{k}) (x : X) :
    (topSum X Y).leftMap x = Sum.inl (β := Y) x := rfl

theorem topSum_right (X Y : TopCat.{k}) (y : Y) :
    (topSum X Y).rightMap y = Sum.inr (α := X) y := rfl

end Wormholes.Spatial.Germ.Outward
