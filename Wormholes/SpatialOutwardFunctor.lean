module

public import Wormholes.SpatialBoundaryOutward
public import Wormholes.SpatialBoundaryMap

/-!
# Mapping swaps and doubled disjoint unions

Functorial action preserves the spatial swap with the two canonical
sum comparisons. If the functor is involutive, transporting the two
summands after the second application agrees with transporting the sum.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component]

theorem pair_eqToHom {A D X Y : Boundary.{w} Component} (h : A = X) (k : D = Y) :
    pair (eqToHom h) (eqToHom k) = eqToHom (congrArg₂ sum h k) := by
  subst X Y
  exact pair_id A D

private theorem change_coordinates {A D X Y : Boundary.{w} Component} (h : A = X) (k : D = Y)
    (f : ComponentwiseIso A D) (g : ComponentwiseIso X Y) (he : HEq f.indexEquiv g.indexEquiv)
    (hp : ∀ i j, HEq i j → HEq (f.onPiece i) (g.onPiece j)) :
    f ≫ eqToHom k = eqToHom h ≫ g := by
  subst X Y
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  obtain ⟨e, a⟩ := f
  obtain ⟨e', b⟩ := g
  have h' : e = e' := eq_of_heq he
  subst e'
  exact ComponentwiseIso.ext_onPiece fun i => eq_of_heq (hp i i (HEq.refl i))

variable (F : Component ⥤ Component)

theorem map_swap (A D : Boundary.{w} Component) :
    (map F).map (swap A D) ≫ eqToHom (map_sum F D A) =
      eqToHom (map_sum F A D) ≫ swap ((map F).obj A) ((map F).obj D) := by
  refine change_coordinates (map_sum F A D) (map_sum F D A) _ _ HEq.rfl ?_
  intro i j hij
  have h : i = j := eq_of_heq hij
  subst j
  rcases i with i | i
  · exact heq_of_eq (F.mapIso_refl (A.piece i))
  · exact heq_of_eq (F.mapIso_refl (D.piece i))

theorem map_sum_double (h : F ⋙ F = 𝟭 Component) (A D : Boundary.{w} Component) :
    (map F).map (eqToHom (map_sum F A D)) ≫
      eqToHom (map_sum F ((map F).obj A) ((map F).obj D)) ≫
      pair (eqToHom (map_involutive_obj F h A)) (eqToHom (map_involutive_obj F h D)) =
        eqToHom (map_involutive_obj F h (A.sum D)) := by
  rw [pair_eqToHom, eqToHom_map, eqToHom_trans, eqToHom_trans]

end Wormholes.Spatial.Boundary
