module

public import Wormholes.SpatialBoundaryComparison

/-!
# The unit and disjoint union for the finite boundary comparisons

Both structure maps use disjoint union in its given order. The two
functors supply the comparisons with the empty family and with the sum
of their images. On a disjoint union, θ acts on each component.
Here `twistAt` writes θ_A with target Ā̄.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component]

private theorem relabel_target {A D D' : Boundary.{w} Component} (h : D = D')
    (f : ComponentwiseIso A D) (g : ComponentwiseIso A D') (he : HEq f.indexEquiv g.indexEquiv)
    (hp : ∀ i, HEq (f.onPiece i) (g.onPiece i)) :
    (show A ⟶ D from f) ≫ eqToHom h = g := by
  subst D'
  rw [eqToHom_refl, Category.comp_id]
  obtain ⟨e,k⟩ := f
  obtain ⟨e',k'⟩ := g
  have h' : e = e' := eq_of_heq he
  subst e'
  exact ComponentwiseIso.ext_onPiece fun i => eq_of_heq (hp i)

variable (B T : Component ⥤ Component) (ρ : 𝟭 Component ≅ B ⋙ T)

theorem rhoFamily_empty :
    rhoFamily B T ρ (empty.{w} Component) ≫ (map T).map (eqToHom (map_empty B)) ≫
      eqToHom (map_empty T) = 𝟙 (empty Component) := by
  rw [eqToHom_map, eqToHom_trans]
  exact relabel_target _ _ _ HEq.rfl fun i => PEmpty.elim i

theorem rhoFamily_pair (A D : Boundary.{w} Component) :
    rhoFamily B T ρ (A.sum D) ≫ (map T).map (eqToHom (map_sum B A D)) ≫
      eqToHom (map_sum T ((map B).obj A) ((map B).obj D)) =
        pair (rhoFamily B T ρ A) (rhoFamily B T ρ D) := by
  rw [eqToHom_map, eqToHom_trans]
  refine relabel_target _ _ _ ?_ ?_
  · apply heq_of_eq
    ext i : 1
    rcases i with i | i <;> rfl
  · rintro (i | i) <;> rfl

namespace HermitianData

variable (hermitianData : HermitianData Component)

local notation "b₀" => map hermitianData.bar

theorem twistAt_empty :
    hermitianData.twistAt rfl (empty.{w} Component) ≫ (b₀).map (eqToHom (map_empty hermitianData.bar)) ≫
      eqToHom (map_empty hermitianData.bar) = 𝟙 (empty Component) := by
  rw [hermitianData.twistAt_eq, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans]
  rw [eqToHom_refl, Category.comp_id]
  exact twist_empty hermitianData.twistIso

private theorem pair_transport (θ : 𝟭 Component ≅ 𝟭 Component) {A D A' D' : Boundary.{w} Component}
    (ha : A = A') (hd : D = D') (hs : A.sum D = A'.sum D') :
    twist θ (A.sum D) ≫ eqToHom hs =
      pair (twist θ A ≫ eqToHom ha) (twist θ D ≫ eqToHom hd) := by
  subst A' D'
  simp only [eqToHom_refl, Category.comp_id]
  exact twist_pair θ A D

theorem twistAt_pair (A D : Boundary.{w} Component) :
    hermitianData.twistAt rfl (A.sum D) ≫ (b₀).map (eqToHom (map_sum hermitianData.bar A D)) ≫
      eqToHom (map_sum hermitianData.bar ((b₀).obj A) ((b₀).obj D)) =
        pair (hermitianData.twistAt rfl A) (hermitianData.twistAt rfl D) := by
  rw [hermitianData.twistAt_eq, hermitianData.twistAt_eq, hermitianData.twistAt_eq, eqToHom_map, Category.assoc,
    eqToHom_trans, eqToHom_trans]
  exact pair_transport hermitianData.twistIso (hermitianData.bar_sq_at rfl A) (hermitianData.bar_sq_at rfl D) _

theorem twistAt_natural {A D : Boundary.{w} Component} (f : A ⟶ D) :
    f ≫ hermitianData.twistAt rfl D = hermitianData.twistAt rfl A ≫ (b₀).map ((b₀).map f) := by
  rw [hermitianData.twistAt_eq, hermitianData.twistAt_eq, map_involutive_arrow hermitianData.bar
    hermitianData.bar_sq, Category.assoc,
    ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (fun p : A ⟶ D => p ≫ eqToHom (hermitianData.bar_sq_at rfl D))
    (twist_natural hermitianData.twistIso f)

end HermitianData

end Wormholes.Spatial.Boundary
