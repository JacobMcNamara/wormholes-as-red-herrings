module

public import Wormholes.SpatialBoundaryMap
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Detecting isomorphisms of a disjoint union by their action on components

The represented relabeling determines its permutation. Once these
permutations agree, faithfulness of the component functor recovers
the isomorphism on each piece.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)

theorem mapRelabel_injective [F.Faithful] {A B : Boundary.{w} C} :
    Function.Injective (mapComponentwiseIso F (A := A) (B := B)) := by
  rintro ⟨e,f⟩ ⟨e',g⟩ h
  have he : e = e' := congrArg ComponentwiseIso.indexEquiv h
  subst e'
  have hp : (fun i => F.mapIso (f i)) = (fun i => F.mapIso (g i)) :=
    eq_of_heq (ComponentwiseIso.mk.inj h).2
  exact ComponentwiseIso.ext_onPiece fun i => F.mapIso_injective (congrFun hp i)

instance map_faithful [F.Faithful] : (map.{w} F).Faithful where
  map_injective {A B} := mapRelabel_injective F (A := A) (B := B)

end Wormholes.Spatial.Boundary
