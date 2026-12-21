module

public import Wormholes.SpatialOutgoingBoundaryIdentifications
public import Wormholes.SpatialGluingConjugation

/-!
# Conjugation of all outgoing boundary identifications
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.OutgoingRegions

open CategoryTheory ComponentMaps

universe w u v e h l

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {componentFunctor : Component ⥤ E} {I : Type l} (P : OutgoingRegions.{w} componentFunctor I)

private theorem post_cancel_transport {A : Boundary.{w} Component} {M N : E} (t : M = N)
    {x y : ComponentMaps componentFunctor A M} (h : post componentFunctor x (eqToHom t) =
      post componentFunctor y (eqToHom t)) : x = y := by
  subst N
  simpa only [eqToHom_refl, post_id] using h

theorem maps_ext {x y : P.Item} {f g : x ⟶ y} (ht : P.regionFunctor.map f = P.regionFunctor.map g)
    (hb : P.restriction.map f = P.restriction.map g) : f = g :=
  Hom.ext (Iso.ext ht) hb

theorem projections_ext {U V : P.Item ⥤ P.Item}
    (ho : ∀ x, U.obj x = V.obj x) (ht : U ⋙ P.regionFunctor = V ⋙ P.regionFunctor)
    (hb : U ⋙ P.restriction = V ⋙ P.restriction) : U = V := by
  refine CategoryTheory.Functor.ext ho ?_
  intro x y f
  apply P.maps_ext
  · rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom ht f
  · rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom hb f

section
variable (b : Component ⥤ Component) (K : E ≌ E) (δ : b ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor)
  (j : I → I)
  (jb : ∀ x, P.boundary (j x) = (Boundary.map b).obj (P.boundary x))
  (jt : ∀ x, P.region (j x) = K.functor.obj (P.region x))
  (je : ∀ x, post componentFunctor (P.boundaryMaps (j x)) (eqToHom (jt x)) =
    pull componentFunctor (eqToHom (jb x)) (ComponentMaps.conjugate K b componentFunctor δ (P.boundaryMaps x)))

include je in
theorem conjugateRegion_compatible {x y : P.Item} (f : x ⟶ y) :
    post componentFunctor (P.boundaryMaps (j x.index))
        (eqToHom (jt x.index) ≫ K.functor.map f.iso.hom ≫ eqToHom (jt y.index).symm) =
      pull componentFunctor (eqToHom (jb x.index) ≫ (Boundary.map b).map f.boundaryIso ≫
        eqToHom (jb y.index).symm)
        (P.boundaryMaps (j y.index)) := by
  apply post_cancel_transport (jt y.index)
  rw [← post_comp, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    post_comp, je, post_pull, post_conjugate, f.compatible, ← conjugate_pull, post_pull, je,
    ← pull_comp, ← pull_comp, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

def conjugateRegion : P.Item ⥤ P.Item where
  obj x := P.item (j x.index)
  map {x y} f := {
    iso := eqToIso (jt x.index) ≪≫ K.functor.mapIso f.iso ≪≫ eqToIso (jt y.index).symm
    boundaryIso := eqToHom (jb x.index) ≫ (Boundary.map b).map f.boundaryIso ≫ eqToHom (jb y.index).symm
    compatible := P.conjugateRegion_compatible b K δ j jb jt je f }
  map_id x := by
    apply P.maps_ext
    · change eqToHom (jt x.index) ≫ K.functor.map (𝟙 _) ≫ eqToHom (jt x.index).symm = 𝟙 _
      rw [K.functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · change eqToHom (jb x.index) ≫ (Boundary.map b).map (𝟙 _) ≫ eqToHom (jb x.index).symm = 𝟙 _
      rw [(Boundary.map b).map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {x y z} f g := by
    apply P.maps_ext
    · change eqToHom (jt x.index) ≫ K.functor.map (f.iso.hom ≫ g.iso.hom) ≫
        eqToHom (jt z.index).symm = (eqToHom (jt x.index) ≫ K.functor.map f.iso.hom ≫
          eqToHom (jt y.index).symm) ≫ eqToHom (jt y.index) ≫ K.functor.map g.iso.hom ≫
            eqToHom (jt z.index).symm
      simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · change eqToHom (jb x.index) ≫ (Boundary.map b).map (f.boundaryIso ≫ g.boundaryIso) ≫
        eqToHom (jb z.index).symm = (eqToHom (jb x.index) ≫ (Boundary.map b).map f.boundaryIso ≫
          eqToHom (jb y.index).symm) ≫ eqToHom (jb y.index) ≫ (Boundary.map b).map g.boundaryIso ≫
            eqToHom (jb z.index).symm
      simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

local notation "conjugateRegion" => P.conjugateRegion b K δ j jb jt je

theorem conjugateRegion_regionFunctor : conjugateRegion ⋙ P.regionFunctor = P.regionFunctor ⋙ K.functor :=
  CategoryTheory.Functor.ext (fun x => jt x.index) (fun _ _ _ => rfl)

theorem conjugateRegion_restriction : conjugateRegion ⋙ P.restriction = P.restriction ⋙ Boundary.map b :=
  CategoryTheory.Functor.ext (fun x => jb x.index) (fun _ _ _ => rfl)

variable (hj : ∀ x, j (j x) = x) (hb : b ⋙ b = 𝟭 Component) (hk : K.functor ⋙ K.functor = 𝟭 E)

include hj hb hk in
theorem conjugateRegion_square : conjugateRegion ⋙ conjugateRegion = 𝟭 P.Item := by
  refine P.projections_ext (fun x => congrArg P.item (hj x.index)) ?_ ?_
  · have ht := P.conjugateRegion_regionFunctor b K δ j jb jt je
    rw [Functor.assoc, ht, ← Functor.assoc, ht, Functor.assoc, hk, Functor.comp_id, Functor.id_comp]
  · have hr := P.conjugateRegion_restriction b K δ j jb jt je
    rw [Functor.assoc, hr, ← Functor.assoc, hr, Functor.assoc, Boundary.map_involutive b hb,
      Functor.comp_id, Functor.id_comp]

def regionConjugation : RegionConjugation P.restriction (Boundary.map b) where
  functor := conjugateRegion
  j2 := P.conjugateRegion_square b K δ j jb jt je hj hb hk
  hb := Boundary.map_involutive b hb
  boundaryComparison := eqToIso (P.conjugateRegion_restriction b K δ j jb jt je).symm
  coherence x := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]

theorem conjugateRegion_boundaryIso (x : P.Item) :
    (P.regionConjugation b K δ j jb jt je hj hb hk).boundaryComparison.hom.app x = eqToHom (jb x.index).symm :=
  eqToHom_app (P.conjugateRegion_restriction b K δ j jb jt je).symm x

end

theorem respectsConjugation (hermitianData : Boundary.HermitianData Component) (K : E ≌ E)
    (δ : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor) (j : I → I)
    (jb : ∀ x, P.boundary (j x) = (Boundary.map hermitianData.bar).obj (P.boundary x))
    (jt : ∀ x, P.region (j x) = K.functor.obj (P.region x))
    (je : ∀ x, post componentFunctor (P.boundaryMaps (j x)) (eqToHom (jt x)) =
      pull componentFunctor (eqToHom (jb x)) (ComponentMaps.conjugate K hermitianData.bar componentFunctor δ
        (P.boundaryMaps x)))
    (hj : ∀ x, j (j x) = x) (hb : hermitianData.bar ⋙ hermitianData.bar = 𝟭 Component)
    (hk : K.functor ⋙ K.functor = 𝟭 E) :
    P.realization.RespectsConjugation (hermitianData := hermitianData)
      (P.regionConjugation hermitianData.bar K δ j jb jt je hj hb hk) K δ := by
  intro x
  refine ⟨eqToIso (jt x.index),?_⟩
  rw [conjugateRegion_boundaryIso]
  change post componentFunctor (pull componentFunctor (eqToHom (jb x.index).symm) (P.boundaryMaps (j x.index)))
    (eqToHom (jt x.index)) =
    ComponentMaps.conjugate K hermitianData.bar componentFunctor δ (P.boundaryMaps x.index)
  rw [post_pull, je, ← pull_comp, eqToHom_trans, eqToHom_refl, pull_id]

end Wormholes.Spatial.Germ.Outward.OutgoingRegions
