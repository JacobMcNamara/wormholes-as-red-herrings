module

public import Wormholes.GermLiftComposite

/-!
# A two-sheeted projection along a distinguished subset

This records the germ of a covering projection on the total space
and its base, allowing arbitrary changes of both coordinates.
Naturality and involutivity of the deck interchange follow from
the fiber property on the slice and uniqueness of lifts.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

universe u v

structure DoubleCover where
  total : Slice.{u}
  base : Slice.{v}
  proj : Projection total.slice base.slice
  openMap : IsOpenMap proj.proj
  surj : ∀ x ∈ base.slice, ∃ y ∈ total.slice, proj.proj y = x
  loc : IsLocallyInjective proj.proj
  deck : Arrow total.slice total.slice
  overId : deck.Lifts proj proj (Arrow.refl base.slice)
  free : ∀ x, deck.onSlice x ≠ x
  two : ∀ p q : total.slice,
    proj.proj q.val = proj.proj p.val ↔ q = p ∨ q = deck.onSlice p

namespace DoubleCover

variable (X : DoubleCover.{u,v})

theorem deck_proj (x : X.total.slice) :
    X.proj.proj (X.deck.onSlice x).val = X.proj.proj x.val :=
  (X.two x _).mpr (.inr rfl)

theorem deck_onSlice_square (x : X.total.slice) : X.deck.onSlice (X.deck.onSlice x) = x := by
  have h := (X.two x (X.deck.onSlice (X.deck.onSlice x))).mp
    ((X.deck_proj _).trans (X.deck_proj _))
  exact h.resolve_right (X.free _)

theorem deck_square : X.deck.trans X.deck = Arrow.refl X.total.slice :=
  (X.overId.trans_eq_refl_iff X.overId X.loc (Arrow.refl_trans _)).mpr X.deck_onSlice_square

theorem deck_ne_refl [Nonempty X.total.slice] : X.deck ≠ Arrow.refl X.total.slice := by
  intro h
  let x := Classical.choice ‹Nonempty X.total.slice›
  exact X.free x (by rw [h, Arrow.onSlice_refl]; rfl)

structure Change (X Y : DoubleCover.{u,v}) where
  top : Arrow X.total.slice Y.total.slice
  down : Arrow X.base.slice Y.base.slice
  lifts : top.Lifts X.proj Y.proj down

namespace Change

variable {X} {Y Z : DoubleCover.{u,v}} (f : Change X Y)

theorem onSlice_proj (x : X.total.slice) :
    Y.proj.proj (f.top.onSlice x).val =
      (f.down.onSlice ⟨X.proj.proj x.val, X.proj.maps x.property⟩).val := by
  obtain ⟨F, K, hF, hK, h⟩ := f.lifts
  rw [← hF, ← hK]
  exact (h _ x.property).eq_of_nhds

theorem deck_onSlice (x : X.total.slice) :
    f.top.onSlice (X.deck.onSlice x) = Y.deck.onSlice (f.top.onSlice x) := by
  apply Or.resolve_left ((Y.two _ _).mp ?_) (fun he => X.free x (f.top.onSlice.injective he))
  rw [f.onSlice_proj, f.onSlice_proj]
  have he : (⟨X.proj.proj (X.deck.onSlice x).val, X.proj.maps (X.deck.onSlice x).property⟩ : X.base.slice)
      = ⟨X.proj.proj x.val, X.proj.maps x.property⟩ := Subtype.ext (X.deck_proj x)
  rw [he]

theorem deck_natural : X.deck.trans f.top = f.top.trans Y.deck := by
  have h := X.overId.trans f.lifts
  have k := f.lifts.trans Y.overId
  rw [Arrow.refl_trans] at h
  rw [Arrow.trans_refl] at k
  apply (h.eq_iff_onSlice k Y.loc).mpr
  rw [Arrow.onSlice_trans, Arrow.onSlice_trans]
  exact Homeomorph.ext fun x => f.deck_onSlice x

def refl (X : DoubleCover.{u,v}) : Change X X :=
  ⟨Arrow.refl _, Arrow.refl _, Arrow.lifts_refl _⟩

def trans (g : Change Y Z) : Change X Z :=
  ⟨f.top.trans g.top, f.down.trans g.down, f.lifts.trans g.lifts⟩

def symm : Change Y X := ⟨f.top.symm, f.down.symm, f.lifts.symm⟩

end Change

def interchange : Change X X := ⟨X.deck, Arrow.refl _, X.overId⟩

end DoubleCover

end Wormholes.Spatial.Germ
