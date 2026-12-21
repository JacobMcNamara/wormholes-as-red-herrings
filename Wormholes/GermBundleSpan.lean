module

public import Wormholes.GermBundlePushout
public import Wormholes.GermLocalDescent

/-!
# Gluing bundles over a pushout of compact regions

The glued principal bundle is defined on the union of the two
regions. The chosen boundary identifications determine the maps
of bundles in the pushout square.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter
open scoped Topology

open Set CategoryTheory
universe u v w t
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {G : Type t} [Group G]

variable {A B D : RegionWithBundle action G} {Q : StructuredRegion action} {i : A.base ⟶ Q} {j : B.base ⟶ Q}

structure Span (f : D ⟶ A) (g : D ⟶ B) (i : A.base ⟶ Q) (j : B.base ⟶ Q) where
  bundle : LocalSystem G Q.region.carrier
  left : A.support → G
  right : B.support → G
  hl : A.bundle.Intertwines bundle (Region.point i.val) left
  hr : B.bundle.Intertwines bundle (Region.point j.val) right
  match_ends : ∀ d, left (Region.point f.down.val d) * f.gauge d =
    right (Region.point g.down.val d) * g.gauge d
  base_square : IsPushout f.down g.down i j
  pair : ClosedPair (Region.point f.down.val) (Region.point g.down.val)
    (Region.point i.val) (Region.point j.val)

def span (f : D ⟶ A) (g : D ⟶ B) (h : IsPushout f.down g.down i j)
    (k : ClosedPair (Region.point f.down.val) (Region.point g.down.val)
      (Region.point i.val) (Region.point j.val)) : Span f g i j := by
  let u := k.descent f.valid g.valid
  let v := u.choose_spec
  let w := v.choose_spec
  exact ⟨u.choose,v.choose,w.choose,w.choose_spec.1,w.choose_spec.2.1,w.choose_spec.2.2,h,k⟩

namespace Span

variable {f : D ⟶ A} {g : D ⟶ B} (s : Span f g i j)

def apex : RegionWithBundle action G := ⟨Q,s.bundle⟩

def leftMap : A ⟶ s.apex := ⟨i,s.left,s.hl⟩
def rightMap : B ⟶ s.apex := ⟨j,s.right,s.hr⟩

theorem pushout : IsPushout f g s.leftMap s.rightMap :=
  lift_pushout s.base_square s.pair (hom_ext s.base_square.w s.match_ends)

end Span

end Wormholes.Spatial.Germ.RegionWithBundle
