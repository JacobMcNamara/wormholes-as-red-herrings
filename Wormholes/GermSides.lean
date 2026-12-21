module

public import Wormholes.GermArrow

/-!
# Coorientations and the two sides of a spatial slice
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter CategoryTheory
open scoped Topology

universe u v w r i

variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type r}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {S : Set X} {T : Set Y} {U : Set Z} {V : Set W}

/-- An ordered pair of opposite sides in the ambient neighborhood.
Both sides approach each point of the slice, and exhaust its complement
locally. No behavior away from the slice is specified. -/
structure Sides (S : Set X) where
  future : Set X
  past : Set X
  open_future : IsOpen future
  open_past : IsOpen past
  accum_future : S ⊆ closure future
  accum_past : S ⊆ closure past
  local_sides : ∀ x ∈ S, ∀ᶠ y in 𝓝 x,
    (y ∈ S ↔ y ∉ future ∧ y ∉ past) ∧ ¬(y ∈ future ∧ y ∈ past)

namespace Sides

def reverse (s : Sides S) : Sides S where
  future := s.past
  past := s.future
  open_future := s.open_past
  open_past := s.open_future
  accum_future := s.accum_past
  accum_past := s.accum_future
  local_sides x hx := by
    filter_upwards [s.local_sides x hx] with y hy
    exact ⟨hy.1.trans and_comm,fun ⟨ha,hb⟩ => hy.2 ⟨hb,ha⟩⟩

@[simp] theorem reverse_reverse (s : Sides S) : s.reverse.reverse = s := rfl

end Sides

/-- Side preservation is a germ condition. It allows maps which only
preserve the prescribed sides on sufficiently small neighborhoods. -/
def Map.Carries (f : Map S T) (s : Sides S) (t : Sides T) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, (y ∈ s.future ↔ f.partialHomeomorph y ∈ t.future) ∧ (y ∈ s.past ↔
    f.partialHomeomorph y ∈ t.past)

namespace Map

variable {s : Sides S} {t : Sides T} {u : Sides U} {f f' : Map S T} {g : Map T U}

theorem Carries.congr (h : f.Carries s t) (he : f.EquivOn f') : f'.Carries s t := by
  intro x hx
  filter_upwards [h x hx, he x hx] with y hy hfy
  rwa [← hfy]

theorem Carries.reverse (h : f.Carries s t) : f.Carries s.reverse t.reverse :=
  fun x hx => (h x hx).mono (fun _ h' => And.symm h')

theorem carries_refl (s : Sides S) : (refl S).Carries s s :=
  fun _ _ => Eventually.of_forall fun _ => ⟨Iff.rfl,Iff.rfl⟩

theorem Carries.symm (h : f.Carries s t) : f.symm.Carries t s := by
  intro y hy
  filter_upwards [(f.partialHomeomorph.continuousAt_symm (f.target hy)).tendsto.eventually (h _ (f.back hy)),
    f.partialHomeomorph.eventually_right_inverse (f.target hy)] with z hz he
  rw [he] at hz
  exact ⟨hz.1.symm,hz.2.symm⟩

theorem Carries.trans (hf : f.Carries s t) (hg : g.Carries t u) : (f.trans g).Carries s u := by
  intro x hx
  filter_upwards [hf x hx,
    (f.partialHomeomorph.continuousAt (f.source hx)).tendsto.eventually (hg _ (f.maps hx))] with y h k
  exact ⟨h.1.trans k.1,h.2.trans k.2⟩

end Map

end Wormholes.Spatial.Germ
