module

public import Wormholes.SpatialOutwardFunctor

/-!
# Reassociating mapped disjoint unions

The comparisons from the sums of mapped pieces to the mapped sums
commute with reassociation. The index equivalence is unchanged, and
each piece uses the image of its identity isomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component]

private theorem assoc_transport {A B X Y : Boundary.{w} Component} (hA : A = X) (hB : B = Y)
    (f : ComponentwiseIso A B) (g : ComponentwiseIso X Y) (he : HEq f.indexEquiv g.indexEquiv)
    (hp : ∀ i j, HEq i j → HEq (f.onPiece i) (g.onPiece j)) :
    eqToHom hA ≫ g = f ≫ eqToHom hB := by
  subst X Y
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  obtain ⟨e, a⟩ := f
  obtain ⟨e', b⟩ := g
  have h : e = e' := eq_of_heq he
  subst e'
  exact (ComponentwiseIso.ext_onPiece fun i => eq_of_heq (hp i i (HEq.refl i))).symm

variable (F : Component ⥤ Component)

local notation "mapBoundary" => Functor.obj (map F)

theorem map_assoc (A X U : Boundary.{w} Component) :
    paired (eqToHom (map_sum F A X).symm) (𝟙 (mapBoundary U)) ≫
      eqToHom (map_sum F (A.sum X) U).symm ≫ (map F).map (assoc A X U) =
    (show ((mapBoundary A).sum (mapBoundary X)).sum (mapBoundary U) ⟶ (mapBoundary A).sum ((mapBoundary X).sum (mapBoundary U)) from
      assoc (mapBoundary A) (mapBoundary X) (mapBoundary U)) ≫
      paired (𝟙 (mapBoundary A)) (eqToHom (map_sum F X U).symm) ≫
        eqToHom (map_sum F A (X.sum U)).symm := by
  unfold paired
  rw [← Category.assoc, ← eqToHom_refl (mapBoundary U) rfl, ← eqToHom_refl (mapBoundary A) rfl,
    pair_eqToHom, pair_eqToHom, eqToHom_trans, eqToHom_trans]
  refine assoc_transport _ _ _ _ HEq.rfl ?_
  intro i j hij
  have h : i = j := eq_of_heq hij
  subst j
  rcases i with (i | i) | i
  · exact heq_of_eq (F.mapIso_refl (A.piece i)).symm
  · exact heq_of_eq (F.mapIso_refl (X.piece i)).symm
  · exact heq_of_eq (F.mapIso_refl (U.piece i)).symm

end Wormholes.Spatial.Boundary
