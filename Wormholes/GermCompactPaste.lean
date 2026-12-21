module

public import Wormholes.GermPaste

/-!
# Pasting rows of local data near compact supports

A pointwise reflexive relation suffices for a piecewise choice. Applying
this to equality of germs at the row index retains the neighborhood
quantifier in each row independently.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Set Filter
open scoped Topology

variable {X Value : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X}

theorem paste_rel (ha : IsCompact A) (hb : IsCompact B)
    (R : X → Value → Value → Prop) (refl : ∀ x v, R x v v) (a b : X → Value)
    (e : ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 x, R y (a y) (b y)) :
    ∃ c : X → Value, (∀ x ∈ A, ∀ᶠ y in 𝓝 x, R y (c y) (a y)) ∧
      (∀ x ∈ B, ∀ᶠ y in 𝓝 x, R y (c y) (b y)) := by
  classical
  have h : {y | R y (a y) (b y)} ∈ 𝓝ˢ (A ∩ B) := mem_nhdsSet_iff_forall.mpr e
  rw [ha.nhdsSet_inter_eq hb] at h
  obtain ⟨U,hu,V,hv,hUV⟩ := mem_inf_iff_superset.mp h
  refine ⟨U.piecewise a b, ?_, ?_⟩
  · intro x hx
    filter_upwards [mem_nhdsSet_iff_forall.mp hu x hx] with y hy
    rw [piecewise_eq_of_mem U a b hy]
    exact refl y _
  · intro x hx
    filter_upwards [mem_nhdsSet_iff_forall.mp hv x hx] with y hy
    by_cases h : y ∈ U
    · rw [piecewise_eq_of_mem U a b h]
      exact hUV ⟨h,hy⟩
    · rw [piecewise_eq_of_notMem U a b h]
      exact refl y _

theorem paste_equal (ha : IsCompact A) (hb : IsCompact B) (a b : X → Value)
    (e : ∀ x ∈ A ∩ B, a =ᶠ[𝓝 x] b) :
    ∃ c : X → Value, (∀ x ∈ A, c =ᶠ[𝓝 x] a) ∧ (∀ x ∈ B, c =ᶠ[𝓝 x] b) :=
  paste ha hb a b e

theorem paste_rows (ha : IsCompact A) (hb : IsCompact B) (c d : X → X → Value)
    (e : ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 x, c y =ᶠ[𝓝 y] d y) :
    ∃ r : X → X → Value, (∀ x ∈ A, ∀ᶠ y in 𝓝 x, r y =ᶠ[𝓝 y] c y) ∧
      (∀ x ∈ B, ∀ᶠ y in 𝓝 x, r y =ᶠ[𝓝 y] d y) :=
  paste_rel ha hb (fun y f g => f =ᶠ[𝓝 y] g) (fun _ _ => EventuallyEq.rfl) c d e

end Wormholes.Spatial.Germ
