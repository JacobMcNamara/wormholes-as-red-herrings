module

public import Wormholes.GermCoverGroupoid

/-!
# A double cover with an orientation and a normal on the slice

In the Pin⁺ examples the double cover is that of the frame bundle.
On its restriction to the slice, `oriented` specifies a choice of
orientation and `normal` gives the normal in frame coordinates.
Both are invariant under the deck transformation. At this level the
definition just needs a double cover, a subset and a function to V.
An isomorphism preserves this data and remembers the germs of the
maps on both the cover and the base.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

universe u v
open CategoryTheory

structure OrientedCoverWithNormal (V : Type*) where
  cover : DoubleCover.{u,v}
  oriented : Set cover.total.slice
  normal : cover.total.slice → V
  deck_orientation : ∀ x, cover.deck.onSlice x ∈ oriented ↔ x ∈ oriented
  deck_normal : ∀ x, normal (cover.deck.onSlice x) = normal x

namespace OrientedCoverWithNormal

variable {V : Type*} {X Y Z : OrientedCoverWithNormal.{u,v} V}

structure Change (X Y : OrientedCoverWithNormal.{u,v} V) where
  germ : DoubleCover.Change X.cover Y.cover
  orientation : ∀ x, germ.top.onSlice x ∈ Y.oriented ↔ x ∈ X.oriented
  normal : ∀ x, Y.normal (germ.top.onSlice x) = X.normal x

namespace Change

theorem ext {f g : Change X Y} (h : f.germ.top = g.germ.top) : f = g := by
  have he := DoubleCover.Change.ext h
  cases f
  cases g
  congr

theorem eq_iff {f g : Change X Y} :
    f = g ↔ f.germ.down = g.germ.down ∧ f.germ.top.onSlice = g.germ.top.onSlice := by
  rw [← DoubleCover.Change.eq_iff]
  exact ⟨congrArg germ, fun h => ext (congrArg DoubleCover.Change.top h)⟩

def refl (X : OrientedCoverWithNormal.{u,v} V) : Change X X where
  germ := .refl X.cover
  orientation x := by change (Arrow.refl _).onSlice x ∈ _ ↔ _; rw [Arrow.onSlice_refl]; rfl
  normal x := by change X.normal ((Arrow.refl _).onSlice x) = _; rw [Arrow.onSlice_refl]; rfl

def trans (f : Change X Y) (g : Change Y Z) : Change X Z where
  germ := f.germ.trans g.germ
  orientation x := by
    change (f.germ.top.trans g.germ.top).onSlice x ∈ _ ↔ _
    rw [Arrow.onSlice_trans, Homeomorph.trans_apply, g.orientation, f.orientation]
  normal x := by
    change Z.normal ((f.germ.top.trans g.germ.top).onSlice x) = _
    rw [Arrow.onSlice_trans, Homeomorph.trans_apply, g.normal, f.normal]

def symm (f : Change X Y) : Change Y X where
  germ := f.germ.symm
  orientation y := by
    change f.germ.top.symm.onSlice y ∈ _ ↔ _
    rw [Arrow.onSlice_symm, ← f.orientation, Homeomorph.apply_symm_apply]
  normal y := by
    change X.normal (f.germ.top.symm.onSlice y) = _
    rw [Arrow.onSlice_symm, ← f.normal, Homeomorph.apply_symm_apply]

end Change

instance orientedCoverGroupoid : Groupoid (OrientedCoverWithNormal.{u,v} V) where
  Hom := Change
  id := Change.refl
  comp := Change.trans
  inv := Change.symm
  id_comp f := Change.ext (Arrow.refl_trans f.germ.top)
  comp_id f := Change.ext (Arrow.trans_refl f.germ.top)
  assoc f g h := Change.ext (Arrow.assoc f.germ.top g.germ.top h.germ.top)
  comp_inv f := Change.ext (Arrow.self_trans_symm f.germ.top)
  inv_comp f := Change.ext (Arrow.symm_trans_self f.germ.top)

def toCover (V : Type*) : OrientedCoverWithNormal.{u,v} V ⥤ DoubleCover.{u,v} where
  obj := cover
  map f := f.germ
  map_id _ := rfl
  map_comp _ _ := rfl

instance toCoverFaithful : (toCover.{u,v} V).Faithful where
  map_injective := fun h => Change.ext (congrArg DoubleCover.Change.top h)

def interchange (X : OrientedCoverWithNormal.{u,v} V) : X ⟶ X :=
  ⟨X.cover.interchange, X.deck_orientation, X.deck_normal⟩

theorem interchange_square (X : OrientedCoverWithNormal.{u,v} V) :
    X.interchange ≫ X.interchange = 𝟙 X := Change.ext X.cover.deck_square

def deckIso (V : Type*) : 𝟭 (OrientedCoverWithNormal.{u,v} V) ≅ 𝟭 (OrientedCoverWithNormal.{u,v} V) :=
  NatIso.ofComponents (fun X =>
    ⟨X.interchange, X.interchange, X.interchange_square, X.interchange_square⟩)
    (fun f => Change.ext f.germ.deck_natural.symm)

end OrientedCoverWithNormal

end Wormholes.Spatial.Germ
