module

public import Wormholes.SpatialComponentMaps
public import Wormholes.SpatialOutwardTensor

/-!
# Restrictions under the structural boundary maps

Each component is retained with its own identity map. The middle
exchange composes five such maps while exchanging the two inner
blocks of restrictions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.ComponentMaps

open CategoryTheory

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T : E} (componentFunctor : Component ⥤ E)

private theorem retain {P : Component} (f : componentFunctor.obj P ⟶ T) : componentFunctor.map (𝟙 P) ≫ f =
    f := by
  rw [componentFunctor.map_id, Category.id_comp]

theorem pull_unitL (A : Boundary.{w} Component) (x : ComponentMaps componentFunctor A T) :
    pull componentFunctor (Boundary.unitL A) (join componentFunctor (nil componentFunctor T) x) = x := by
  funext i
  exact retain componentFunctor (x i)

theorem pull_unitR (A : Boundary.{w} Component) (x : ComponentMaps componentFunctor A T) :
    pull componentFunctor (Boundary.unitR A) (join componentFunctor x (nil componentFunctor T)) = x := by
  funext i
  exact retain componentFunctor (x i)

theorem pull_append {V : Boundary.{w} Component} (e : V = Boundary.empty Component)
    (x : ComponentMaps componentFunctor A T) (y : ComponentMaps componentFunctor V T) :
    pull componentFunctor (Boundary.appendEmpty e A) (join componentFunctor x y) = x := by
  subst V
  funext i
  exact retain componentFunctor (x i)

theorem pull_swap (x : ComponentMaps componentFunctor A T) (y : ComponentMaps componentFunctor B T) :
    pull componentFunctor (Boundary.swap A B) (join componentFunctor y x) = join componentFunctor x y := by
  funext i
  rcases i with i | i
  · exact retain componentFunctor (x i)
  · exact retain componentFunctor (y i)

private theorem retain_middle {P : Component} (f : componentFunctor.obj P ⟶ T) :
    componentFunctor.map (((((𝟙 P) ≫ 𝟙 P) ≫ 𝟙 P) ≫ 𝟙 P) ≫ 𝟙 P) ≫ f = f := by
  simp

theorem pull_middle (a : ComponentMaps componentFunctor A T) (b : ComponentMaps componentFunctor B T)
    (x : ComponentMaps componentFunctor X T) (y : ComponentMaps componentFunctor Y T) :
    pull componentFunctor (swapMiddle A B X Y) (join componentFunctor (join componentFunctor a x)
      (join componentFunctor b y)) =
      join componentFunctor (join componentFunctor a b) (join componentFunctor x y) := by
  funext i
  rcases i with ((i | i) | (i | i))
  · exact retain_middle componentFunctor (a i)
  · exact retain_middle componentFunctor (b i)
  · exact retain_middle componentFunctor (x i)
  · exact retain_middle componentFunctor (y i)

end Wormholes.Spatial.Germ.Outward.ComponentMaps
