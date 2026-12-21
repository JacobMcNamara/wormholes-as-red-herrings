module

public import Wormholes.SpatialOutwardUnion
public import Wormholes.GermOutwardConjugation
public import Wormholes.SpatialBoundaryMap

/-!
# Conjugation and disjoint union of regions

To show that conjugation preserves disjoint unions on bordism
classes, it suffices to have an isomorphism of the regions which
induces the prescribed isomorphism on the boundary.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired map_sum)

universe w u v r z

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type r} [Groupoid.{z} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} (F : Component ⥤ Component) (regionConjugation :
    RegionConjugation boundaryFunctor (Boundary.map F)) (unionData : Union boundaryFunctor)

local notation "boundaryMapFunctor" => Boundary.map F

/-- Each conjugated union admits an isomorphism to the union of the
conjugated bodies inducing the prescribed comparison on the boundary. -/
def ConjugationDisjointUnion : Prop :=
  ∀ P Q, ∃ α : regionConjugation.functor.obj (unionData.join P Q) ⟶ unionData.join
    (regionConjugation.functor.obj P) (regionConjugation.functor.obj Q),
    (boundaryMapFunctor).map (unionData.compare P Q) ≫ regionConjugation.boundaryComparison.hom.app (unionData.join P Q) ≫
      boundaryFunctor.map α =
      eqToHom (map_sum F (boundaryFunctor.obj P) (boundaryFunctor.obj Q)) ≫
        paired (regionConjugation.boundaryComparison.hom.app P) (regionConjugation.boundaryComparison.hom.app
        Q) ≫
        unionData.compare (regionConjugation.functor.obj P) (regionConjugation.functor.obj Q)

theorem conj_pair (h : ConjugationDisjointUnion F regionConjugation unionData) {A B : Boundary.{w} Component}
    (x : OutgoingIsoClass boundaryFunctor A) (y : OutgoingIsoClass boundaryFunctor B) :
    relabelBoundary (eqToHom (map_sum F A B)) (regionConjugation.conj (unionData.pair x y)) =
      unionData.pair (regionConjugation.conj x) (regionConjugation.conj y) := by
  obtain ⟨P, i, rfl⟩ := presentation x
  obtain ⟨Q, j, rfl⟩ := presentation y
  obtain ⟨α, hα⟩ := h P Q
  have hp : (boundaryMapFunctor).map (paired i j) ≫ eqToHom (map_sum F (boundaryFunctor.obj P) (boundaryFunctor.obj Q)) =
      eqToHom (map_sum F A B) ≫ paired ((boundaryMapFunctor).map i) ((boundaryMapFunctor).map j) :=
    Boundary.map_pair F i j
  rw [unionData.pair_present, regionConjugation.conj_present, relabelBoundary_present,
    regionConjugation.conj_present, regionConjugation.conj_present,
    unionData.pair_present, present_eq]
  refine ⟨α, ?_⟩
  rw [inv_eqToHom, (boundaryMapFunctor).map_comp]
  simp only [Category.assoc]
  rw [hα, ← Category.assoc ((boundaryMapFunctor).map (paired i j)), hp, Category.assoc,
    ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
    ← Category.assoc, Boundary.pair_trans]

end Wormholes.Spatial.Germ.Outward
