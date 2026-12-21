module

public import Wormholes.SpatialShortCylinderContraction

/-!
# Relabeling the three outputs of the local cylinder test

The two outside pieces exchange places without changing their
isomorphisms. On the middle piece the naturality of the twist
commutes the relabeling past the twist.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BordismGluing

open CategoryTheory
open Boundary (paired)

universe w u v

variable {Component : Type u} [Groupoid.{v} Component]

private def componentAut (t : 𝟭 Component ≅ 𝟭 Component) (P : Component) : P ≅ P :=
  (Iso.refl P ≪≫ (t.app P ≪≫ Iso.refl P)) ≪≫ Iso.refl P

private theorem componentAut_natural (t : 𝟭 Component ≅ 𝟭 Component) (D : Boundary.{w} Component) (i : D.Index)
    (P : Component) (f : P ≅ D.piece i) :
    (⟨i,P,f ≪≫ componentAut t _⟩ : D.ComponentIso) = ⟨i,P,componentAut t _ ≪≫ f⟩ := by
  refine congrArg (fun g : P ≅ D.piece i => (⟨i,P,g⟩ : D.ComponentIso)) (Iso.ext ?_)
  simpa [componentAut] using t.hom.naturality f.hom

private def straight (P : Component) : P ≅ P := (Iso.refl P ≪≫ Iso.refl P) ≪≫ Iso.refl P

private theorem straight_natural (D : Boundary.{w} Component) (i : D.Index)
    (P : Component) (f : P ≅ D.piece i) :
    (⟨i,P,f ≪≫ straight _⟩ : D.ComponentIso) = ⟨i,P,straight _ ≪≫ f⟩ := by simp [straight]

theorem reverseThree_natural (hermitianData : Boundary.HermitianData Component) {A B : Boundary.{w} Component}
    (u : A ⟶ B) :
    paired (paired u ((Boundary.map hermitianData.bar).map u)) u ≫ reverseThree hermitianData B =
      reverseThree hermitianData A ≫ paired (paired u ((Boundary.map hermitianData.bar).map u)) u := by
  apply Boundary.determined_by_origins
  intro i
  rw [Boundary.carry_origin, Boundary.carry_origin]
  let D := (B.sum ((Boundary.map hermitianData.bar).obj B)).sum B
  let v := (Boundary.map hermitianData.bar).map u
  rcases i with ((i | i) | i)
  · exact componentAut_natural (Iso.refl (𝟭 Component)) D (.inr (u.indexEquiv i)) _ (u.onPiece i)
  · exact componentAut_natural hermitianData.twistIso D (.inl (.inr (v.indexEquiv i))) _ (v.onPiece i)
  · exact straight_natural D (.inl (.inl (u.indexEquiv i))) _ (u.onPiece i)

end Wormholes.Spatial.Germ.Outward.BordismGluing
