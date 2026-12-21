module

public import Wormholes.GermCylinderEnd

/-!
# The sign of the time coordinate in a germ of spacetime

Restriction to the spatial slice recovers the spatial map.
Every ambient neighborhood of a point on the slice contains
points of positive relative time. Hence the germ also detects
the sign of the time coordinate if the slice is nonempty.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem vertical_ne_reflected (e f : X ≃ₜ Y) [Nonempty X] : vertical e ≠ reflected f := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : ((0 : ℝ),x) ∈ zero X := rfl
  have he := Arrow.mk_eq.mp h (0,x) hx
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_nhds.mp (zero_subset_closure_future X hx)
    {p | (verticalMap e).partialHomeomorph p = (reflectedMap f).partialHomeomorph p} he
  have heq : p.1 = -p.1 := congrArg Prod.fst
    (show (verticalMap e).partialHomeomorph p = (reflectedMap f).partialHomeomorph p from hp)
  exact (ne_of_gt (show 0 < p.1 from ht)) (neg_eq_self.mp heq.symm)

theorem translationProd_ne_reflectionProd (s t : ℝ) (e f : X ≃ₜ Y) [Nonempty X] :
    translationProd s t e ≠ reflectionProd s t f := by
  intro h
  have he := congrArg (fun k : Arrow (level s X) (level t Y) =>
    ((translationProd 0 s (Homeomorph.refl X)).trans k).trans (translationProd t 0 (Homeomorph.refl Y))) h
  rw [translationProd_trans_translationProd, translationProd_trans_translationProd,
    translationProd_trans_reflectionProd, reflectionProd_trans_translationProd,
    translationProd_zero, reflectionProd_zero] at he
  exact vertical_ne_reflected _ _ he

/-- An arbitrary choice of spatial identifications and signs at two levels. -/
theorem signed_end_eq_iff (s t : ℝ) (a b : Bool) (e f : X ≃ₜ Y) :
    (if a then reflectionProd s t e else translationProd s t e) =
      (if b then reflectionProd s t f else translationProd s t f) ↔ e = f ∧ (a = b ∨ IsEmpty X) := by
  constructor
  · intro h
    have he : e = f := by
      apply Homeomorph.ext
      intro x
      have hx := congrArg (fun q : Arrow (level s X) (level t Y) =>
        (q.onSlice (levelHomeomorph s X x)).val.2) h
      cases a <;> cases b <;> exact hx
    refine ⟨he, ?_⟩
    rcases isEmpty_or_nonempty X with hX | hX
    · exact Or.inr hX
    · left
      cases a <;> cases b
      · rfl
      · exact (translationProd_ne_reflectionProd s t e f h).elim
      · exact (translationProd_ne_reflectionProd s t f e h.symm).elim
      · rfl
  · rintro ⟨rfl,rfl | hX⟩
    · rfl
    · cases a <;> cases b <;> exact Arrow.mk_eq.mpr fun p _ => isEmptyElim p.2

theorem signed_eq_iff (a b : Bool) (e f : X ≃ₜ Y) :
    (if a then reflected e else vertical e) =
      (if b then reflected f else vertical f) ↔ e = f ∧ (a = b ∨ IsEmpty X) := by
  have he := signed_end_eq_iff 0 0 a b e f
  rw [translationProd_zero, translationProd_zero, reflectionProd_zero, reflectionProd_zero] at he
  exact he

end Wormholes.Spatial.Germ.Cylinder
