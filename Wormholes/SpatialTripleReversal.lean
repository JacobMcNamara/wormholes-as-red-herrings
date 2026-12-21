module

public import Wormholes.SpatialShortCylinderContraction
public import Wormholes.SpatialComponentMaps

/-!
# Pullback along the triple reversal

The two outer restrictions are exchanged. The middle restriction
is pulled back along the twist of its own component.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.ComponentMaps

open CategoryTheory

universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  (componentFunctor : Component ⥤ E) (hermitianData : Boundary.HermitianData Component)
    {A : Boundary.{w} Component} {T : E}

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

theorem pull_reverseThree (x : ComponentMaps componentFunctor A T) (y : ComponentMaps componentFunctor
    (conjugateBoundary A) T) (z : ComponentMaps componentFunctor A T) :
    pull componentFunctor (BordismGluing.reverseThree hermitianData A) (join componentFunctor
      (join componentFunctor x y) z) =
      join componentFunctor (join componentFunctor z (pull componentFunctor (Boundary.twist
        hermitianData.twistIso (conjugateBoundary A)) y)) x := by
  funext i
  rcases i with ((i | i) | i)
  · change componentFunctor.map ((𝟙 (A.piece i) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _) ≫ z i = z i
    simp
  · let f := hermitianData.twistIso.hom.app ((conjugateBoundary A).piece i)
    change componentFunctor.map ((𝟙 _ ≫ (f ≫ 𝟙 _)) ≫ 𝟙 _) ≫ y i = componentFunctor.map f ≫ y i
    simp
  · change componentFunctor.map ((𝟙 (A.piece i) ≫ 𝟙 _) ≫ 𝟙 _) ≫ x i = x i
    simp

end Wormholes.Spatial.Germ.Outward.ComponentMaps
