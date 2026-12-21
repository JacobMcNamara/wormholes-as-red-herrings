module

public import Mathlib.Topology.Neighborhoods
public import Mathlib.Algebra.Group.Basic

/-!
# Local frames of a principal bundle with discrete structure group

Choose a point in each fiber, without asking these choices to be
continuous. The local section through that point in the fiber at x
has coordinate chart x y at y. Only its germ at x is specified by
local triviality. Changes of bundle include the action on fibers.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open Set
universe u v w a b
variable {G : Type w} [Group G] {X : Type u} {Y : Type v} {Z : Type a}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure LocalSystem (G : Type w) [Group G] (X : Type u) [TopologicalSpace X] where
  chart : X → X → G
  self : ∀ x, chart x x = 1
  local_comp : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, chart y z * chart x y = chart x z

namespace LocalSystem

def Intertwines (P : LocalSystem G X) (Q : LocalSystem G Y) (f : X → Y) (a : X → G) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, Q.chart (f x) (f y) * a x = a y * P.chart x y

def trivial (G : Type w) [Group G] (X : Type u) [TopologicalSpace X] : LocalSystem G X where
  chart _ _ := 1
  self _ := rfl
  local_comp _ := Eventually.of_forall fun _ => Eventually.of_forall fun _ => one_mul _

end LocalSystem

end Wormholes.Spatial.Germ
