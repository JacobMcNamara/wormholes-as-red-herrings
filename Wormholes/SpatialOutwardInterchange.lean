module

public import Wormholes.SpatialOutwardGeometry

/-!
# The middle permutation on four marked interiors

The decomposition used for outward charts gives a decomposition of the
actual change of both boundary labels. Reassociate, exchange the two
middle factors and restore the original parentheses. Only symmetry and
associativity of disjoint union are used.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Union

open CategoryTheory
open Boundary (assoc reassoc paired swap)

universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {A B X Y U V T Z : Boundary.{w} Component}

private theorem retain_piece (P : Boundary.{w} Component) (k : P.Index) :
    (⟨k,P.piece k,Iso.refl _ ≪≫ Iso.refl _⟩ : P.ComponentIso) = ⟨k,P.piece k,Iso.refl _⟩ := by simp

private theorem assoc_reassoc (A X U : Boundary.{w} Component) :
    (show (A.sum X).sum U ⟶ A.sum (X.sum U) from assoc A X U) ≫ reassoc A X U =
      𝟙 ((A.sum X).sum U) := by
  apply Boundary.determined_by_origins
  intro k
  rw [Boundary.carry_origin, Boundary.carry_origin]
  rcases k with ((k | k) | k)
  · exact retain_piece ((A.sum X).sum U) (.inl (.inl k))
  · exact retain_piece ((A.sum X).sum U) (.inl (.inr k))
  · exact retain_piece ((A.sum X).sum U) (.inr k)

private theorem expand_middle (A X U T : Boundary.{w} Component) :
    swapMiddle A X U T =
      ((((show (A.sum X).sum (U.sum T) ⟶ A.sum (X.sum (U.sum T)) from assoc A X (U.sum T)) ≫
        paired (𝟙 A) (reassoc X U T)) ≫
        paired (𝟙 A) (paired (swap X U) (𝟙 T))) ≫
        paired (𝟙 A) (assoc U X T)) ≫ reassoc A U (X.sum T) := rfl

variable (unionData : Union boundaryFunctor) (hermitianData : Boundary.HermitianData Component)

theorem tensor_reassoc (ha : unionData.Associative) (a : BordismIsoClass boundaryFunctor hermitianData A B)
    (b : BordismIsoClass boundaryFunctor hermitianData X Y)
    (c : BordismIsoClass boundaryFunctor hermitianData U V) :
    change hermitianData (reassoc A X U) (reassoc B Y V) (unionData.tensor hermitianData a (unionData.tensor
      hermitianData b c)) =
      unionData.tensor hermitianData (unionData.tensor hermitianData a b) c := by
  rw [← unionData.tensor_assoc hermitianData ha a b c, change_comp, assoc_reassoc, assoc_reassoc, change_id]

theorem tensor_middle (hs : unionData.Symmetric) (ha : unionData.Associative)
    (a : BordismIsoClass boundaryFunctor hermitianData A B) (b : BordismIsoClass boundaryFunctor hermitianData
      X Y) (c : BordismIsoClass boundaryFunctor hermitianData U V) (d : BordismIsoClass boundaryFunctor
      hermitianData T Z) :
    change hermitianData (swapMiddle A X U T) (swapMiddle B Y V Z)
      (unionData.tensor hermitianData (unionData.tensor hermitianData a b)
        (unionData.tensor hermitianData c d)) =
        unionData.tensor hermitianData (unionData.tensor hermitianData a c)
          (unionData.tensor hermitianData b d) := by
  rw [expand_middle, expand_middle, ← change_comp, ← change_comp, ← change_comp, ← change_comp]
  rw [unionData.tensor_assoc hermitianData ha, ← unionData.tensor_change hermitianData, change_id,
    unionData.tensor_reassoc hermitianData ha,
    ← unionData.tensor_change hermitianData, change_id, ← unionData.tensor_change hermitianData,
      change_id, ← unionData.tensor_change hermitianData,
    change_id, unionData.tensor_swap hermitianData hs, unionData.tensor_assoc hermitianData ha c b d,
      unionData.tensor_reassoc hermitianData ha]

end Wormholes.Spatial.Germ.Outward.Union
