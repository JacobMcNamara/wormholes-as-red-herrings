module

public import Wormholes.SpatialOutwardUnion
public import Wormholes.SpatialOutwardEnds

/-!
# Disjoint union of bordisms in the description (3.10)

For f : A ⟶ B and g : X ⟶ Y, reorder the boundary of the disjoint
union from (B ⊔ A^∨) ⊔ (Y ⊔ X^∨) to (B ⊔ Y) ⊔ (A ⊔ X)^∨.
This uses the symmetry and compatibility of duality with ⊔.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired pair_comp ident assoc reassoc swap comp)

universe w u v r z

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type r} [Groupoid.{z} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {A B X Y A' B' X' Y' : Boundary.{w} Component}

/-- The bracketed middle exchange used by the permutation for a disjoint union of ket bordisms. -/
def swapMiddle (A B X Y : Boundary.{w} Component) :
    (A.sum B).sum (X.sum Y) ⟶ (A.sum X).sum (B.sum Y) :=
  comp (reassoc A X (B.sum Y))
    (comp (Boundary.pair (ident A) (assoc X B Y))
      (comp (Boundary.pair (ident A) (Boundary.pair (swap B X) (ident Y)))
        (comp (Boundary.pair (ident A) (reassoc B X Y)) (assoc A B (X.sum Y)))))

/-- Every one of the five structural arrows carries a component by the identity. -/
private def throughFive (P : Component) : P ≅ P :=
  (((Iso.refl P ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P) ≪≫ Iso.refl P

private theorem retain (E : Boundary.{w} Component) (k : E.Index) (P : Component) (f : P ≅ E.piece k) :
    (⟨k, P, f ≪≫ throughFive _⟩ : E.ComponentIso) = ⟨k, P, throughFive _ ≪≫ f⟩ := by
  simp [throughFive]

theorem swapMiddle_natural (u : A ⟶ A') (v : B ⟶ B') (i : X ⟶ X') (j : Y ⟶ Y') :
    paired (paired u v) (paired i j) ≫ swapMiddle A' B' X' Y' =
      swapMiddle A B X Y ≫ paired (paired u i) (paired v j) := by
  change comp (swapMiddle A' B' X' Y') (paired (paired u v) (paired i j)) =
    comp (paired (paired u i) (paired v j)) (swapMiddle A B X Y)
  apply Boundary.determined_by_origins
  intro k
  rw [Boundary.carry_origin, Boundary.carry_origin]
  rcases k with ((k | k) | (k | k))
  · exact retain ((A'.sum X').sum (B'.sum Y')) (.inl (.inl (u.indexEquiv k))) _ (u.onPiece k)
  · exact retain ((A'.sum X').sum (B'.sum Y')) (.inr (.inl (v.indexEquiv k))) _ (v.onPiece k)
  · exact retain ((A'.sum X').sum (B'.sum Y')) (.inl (.inr (i.indexEquiv k))) _ (i.onPiece k)
  · exact retain ((A'.sum X').sum (B'.sum Y')) (.inr (.inr (j.indexEquiv k))) _ (j.onPiece k)

variable (hermitianData : Boundary.HermitianData Component)

def shuffle (A B X Y : Boundary.{w} Component) :
    (B.sum (hermitianData.dual A)).sum (Y.sum (hermitianData.dual X)) ⟶ (B.sum Y).sum (hermitianData.dual
      (A.sum X)) :=
  swapMiddle B (hermitianData.dual A) Y (hermitianData.dual X) ≫
    paired (𝟙 (B.sum Y)) (eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A X).symm)

theorem dual_pair (u : A ⟶ A') (i : X ⟶ X') :
    paired (hermitianData.inverseDualIso u) (hermitianData.inverseDualIso i) ≫
      eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A' X').symm =
      eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A X).symm ≫ hermitianData.inverseDualIso
        (paired u i) := by
  apply (cancel_epi (eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A X))).mp
  erw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have h := Boundary.map_pair hermitianData.reverseArrowOfTime u i
  change hermitianData.inverseDualIso (paired u i) ≫ eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime
    A' X') =
    eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime A X) ≫ paired (hermitianData.inverseDualIso u)
      (hermitianData.inverseDualIso i) at h
  erw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem shuffle_natural (u : A ⟶ A') (v : B ⟶ B') (i : X ⟶ X') (j : Y ⟶ Y') :
    paired (paired v (hermitianData.inverseDualIso u)) (paired j (hermitianData.inverseDualIso i)) ≫
      shuffle hermitianData A' B' X' Y' =
      shuffle hermitianData A B X Y ≫ paired (paired v j) (hermitianData.inverseDualIso (paired u i)) := by
  rw [shuffle, shuffle, ← Category.assoc, swapMiddle_natural, Category.assoc, Category.assoc,
    pair_comp, pair_comp, Category.comp_id, Category.id_comp]
  erw [dual_pair]
  rfl

namespace Union

variable (unionData : Union boundaryFunctor) (hermitianData : Boundary.HermitianData Component)

def tensor (x : BordismIsoClass boundaryFunctor hermitianData A B) (y : BordismIsoClass boundaryFunctor
    hermitianData X Y) : BordismIsoClass boundaryFunctor hermitianData (A.sum X) (B.sum Y) :=
  relabelBoundary (shuffle hermitianData A B X Y) (unionData.pair x y)

theorem tensor_present (P Q : RegionIndex) (f : B.sum (hermitianData.dual A) ⟶ boundaryFunctor.obj P)
    (g : Y.sum (hermitianData.dual X) ⟶ boundaryFunctor.obj Q) :
    unionData.tensor hermitianData (A := A) (X := X) (present P f) (present Q g) =
      present (unionData.join P Q) (inv (shuffle hermitianData A B X Y) ≫ paired f g ≫
        unionData.compare P Q) := rfl

theorem tensor_change (u : A ⟶ A') (v : B ⟶ B') (i : X ⟶ X') (j : Y ⟶ Y')
    (x : BordismIsoClass boundaryFunctor hermitianData A B) (y : BordismIsoClass boundaryFunctor hermitianData
      X Y) :
    unionData.tensor hermitianData (change hermitianData u v x) (change hermitianData i j y) =
      change hermitianData (paired u i) (paired v j) (unionData.tensor hermitianData x y) := by
  rw [tensor, tensor, change, change, change, pair_relabelBoundary, relabelBoundary_comp, relabelBoundary_comp]
  exact congrArg (fun f => relabelBoundary f (unionData.pair x y)) (shuffle_natural hermitianData u v i j)

theorem tensor_outgoing (v : B ⟶ B') (j : Y ⟶ Y') (x : BordismIsoClass boundaryFunctor hermitianData A B)
    (y : BordismIsoClass boundaryFunctor hermitianData X Y) :
    unionData.tensor hermitianData (relabelOutgoing hermitianData v x) (relabelOutgoing hermitianData j y) =
      relabelOutgoing hermitianData (paired v j) (unionData.tensor hermitianData x y) := by
  rw [outgoing_as_change, outgoing_as_change, outgoing_as_change, tensor_change, paired, Boundary.pair_id]

theorem tensor_incoming (u : A ⟶ A') (i : X ⟶ X') (x : BordismIsoClass boundaryFunctor hermitianData A B)
    (y : BordismIsoClass boundaryFunctor hermitianData X Y) :
    unionData.tensor hermitianData (relabelIncoming hermitianData u x) (relabelIncoming hermitianData i y) =
      relabelIncoming hermitianData (paired u i) (unionData.tensor hermitianData x y) := by
  rw [incoming_as_change, incoming_as_change, incoming_as_change, tensor_change, paired, paired,
    Boundary.pair_id]

end Union

end Wormholes.Spatial.Germ.Outward
