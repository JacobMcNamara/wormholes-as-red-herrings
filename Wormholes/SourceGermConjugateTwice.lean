module

public import Wormholes.SpatialConjugateBoundaryMaps

/-!
# Double conjugation of boundary identifications

Conjugating twice gives the original identification on each
connected component. By naturality the same holds for any finite
disjoint union.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.Outward.ComponentMaps

open CategoryTheory

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  (K : E ≌ E) (b : Component ⥤ Component) (componentFunctor : Component ⥤ E)
    (δ : b ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor)
  (hk : K.functor ⋙ K.functor = 𝟭 E) (hb : b ⋙ b = 𝟭 Component)

def DoubleBar : Prop :=
  ∀ i : Component, δ.hom.app (b.obj i) ≫ K.functor.map (δ.hom.app i) ≫
    eqToHom (Functor.congr_obj hk (componentFunctor.obj i)) = componentFunctor.map (eqToHom
      (Functor.congr_obj hb i))

theorem conjugate_twice (h : DoubleBar K b componentFunctor δ hk hb) {B : Boundary.{w} Component} {M : E}
    (a : ComponentMaps componentFunctor B M) :
    post componentFunctor (conjugate K b componentFunctor δ (conjugate K b componentFunctor δ a))
      (eqToHom (Functor.congr_obj hk M)) =
      pull componentFunctor (eqToHom (Functor.congr_obj (Boundary.map_involutive b hb) B)) a := by
  let U := (Boundary.map b).obj ((Boundary.map b).obj B)
  have hi : ∀ i : U.Index, U.piece i = B.piece i :=
    fun i => Functor.congr_obj hb (B.piece i)
  have he : (show U ⟶ B from Boundary.pointwise U.piece B.piece (fun i => eqToHom (hi i))) =
      eqToHom (Functor.congr_obj (Boundary.map_involutive b hb) B) :=
    Boundary.pointwise_eqToHom U.piece B.piece hi
  erw [← he]
  funext i
  have hn : K.functor.map (K.functor.map (a i)) ≫ eqToHom (Functor.congr_obj hk M) =
      eqToHom (Functor.congr_obj hk (componentFunctor.obj (B.piece i))) ≫ a i := by
    simpa only [eqToHom_app, Functor.comp_map, Functor.id_map] using
      (eqToHom hk).naturality (a i)
  change (δ.hom.app (b.obj (B.piece i)) ≫
    K.functor.map (δ.hom.app (B.piece i) ≫ K.functor.map (a i))) ≫
    eqToHom (Functor.congr_obj hk M) = componentFunctor.map (eqToHom (Functor.congr_obj hb (B.piece i))) ≫ a i
  rw [K.functor.map_comp, ← h (B.piece i)]
  simp only [Category.assoc, hn]

end Wormholes.Spatial.Germ.Outward.ComponentMaps
