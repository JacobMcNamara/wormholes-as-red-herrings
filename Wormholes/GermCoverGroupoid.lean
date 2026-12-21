module

public import Wormholes.GermDoubleCover
public import Wormholes.GermLiftDescent
public import Mathlib.CategoryTheory.NatIso

/-!
# The groupoid of changes of covering germs

Forgetting the base germ is faithful. If the base germ is retained,
restriction of the total map to the slice already suffices.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.DoubleCover

open Filter
open scoped Topology

open CategoryTheory

universe u v
variable {X Y Z : DoubleCover.{u,v}}

theorem Change.ext {f g : Change X Y} (h : f.top = g.top) : f = g := by
  have hk : f.down = g.down :=
    f.lifts.base_unique (h.symm ▸ g.lifts) X.openMap X.surj
  cases f
  cases g
  congr

theorem Change.eq_iff {f g : Change X Y} :
    f = g ↔ f.down = g.down ∧ f.top.onSlice = g.top.onSlice := by
  refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Change.ext ?_⟩
  have hg : g.top.Lifts X.proj Y.proj f.down := by rw [h.1]; exact g.lifts
  exact (f.lifts.eq_iff_onSlice hg Y.loc).mpr h.2

instance coverGroupoid : Groupoid (DoubleCover.{u,v}) where
  Hom := Change
  id := Change.refl
  comp := Change.trans
  inv := Change.symm
  id_comp f := Change.ext (Arrow.refl_trans f.top)
  comp_id f := Change.ext (Arrow.trans_refl f.top)
  assoc f g h := Change.ext (Arrow.assoc f.top g.top h.top)
  comp_inv f := Change.ext (Arrow.self_trans_symm f.top)
  inv_comp f := Change.ext (Arrow.symm_trans_self f.top)

def toTotal : DoubleCover.{u,v} ⥤ Slice.{u} where
  obj := total
  map f := f.top
  map_id _ := rfl
  map_comp _ _ := rfl

instance toTotalFaithful : (toTotal.{u,v}).Faithful where
  map_injective := fun h => Change.ext h

def toBase : DoubleCover.{u,v} ⥤ Slice.{v} where
  obj := base
  map f := f.down
  map_id _ := rfl
  map_comp _ _ := rfl

theorem interchange_square (X : DoubleCover.{u,v}) :
    X.interchange ≫ X.interchange = 𝟙 X :=
  Change.ext X.deck_square

def deckIso : 𝟭 (DoubleCover.{u,v}) ≅ 𝟭 (DoubleCover.{u,v}) :=
  NatIso.ofComponents (fun X =>
    ⟨X.interchange, X.interchange, X.interchange_square, X.interchange_square⟩)
    (fun f => Change.ext f.deck_natural.symm)

end Wormholes.Spatial.Germ.DoubleCover
