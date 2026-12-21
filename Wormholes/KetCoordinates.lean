module
public import Wormholes.Composition

/-!
# Equality of separately linear maps from their ket coordinates

A map on a finite product of completed kernel spaces is determined by its
values on tuples of kets when each coordinate is continuous and linear.
-/

@[expose] public noncomputable section
namespace Wormholes

/-- Separately continuous linear maps on a finite product of a kernel Hilbert
space agree if they agree on all tuples of the generating kets. -/
theorem PositiveKernel.eq_of_ket_coordinates {I : Type*} (K : PositiveKernel I)
    {J : Type*} [DecidableEq J] [Fintype J]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (F H : (J → K.Hilbert) → G)
    (hf : ∀ (x : J → K.Hilbert) (j : J),
      ∃ L : K.Hilbert →L[ℂ] G, ∀ z, F (Function.update x j z) = L z)
    (hh : ∀ (x : J → K.Hilbert) (j : J),
      ∃ L : K.Hilbert →L[ℂ] G, ∀ z, H (Function.update x j z) = L z)
    (he : ∀ f : J → I,
      F (fun j => K.ket (f j)) = H (fun j => K.ket (f j)))
    (x : J → K.Hilbert) : F x = H x := by
  classical
  have hfinite : ∀ s : Finset J, ∀ x : J → K.Hilbert,
      (∀ j, j ∉ s → ∃ i, x j = K.ket i) → F x = H x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro x hx
        choose f hfx using fun j => hx j (by simp)
        have hxf : x = fun j => K.ket (f j) := funext hfx
        simpa only [hxf] using he f
    | @insert j s hj ih =>
        intro x hx
        obtain ⟨L, hL⟩ := hf x j
        obtain ⟨M, hM⟩ := hh x j
        have hLM : ∀ z, L z = M z := by
          intro z
          refine K.induction_ket (p := fun z => L z = M z) ?_ ?_ ?_ ?_ ?_ z
          · exact isClosed_eq L.continuous M.continuous
          · simp
          · intro u v hu hv
            simp only [map_add, hu, hv]
          · intro a u hu
            simp only [map_smul, hu]
          · intro i
            rw [← hL, ← hM]
            apply ih
            intro k hk
            by_cases hkj : k = j
            · subst k
              exact ⟨i, by simp⟩
            · obtain ⟨l, hl⟩ := hx k (by simp [hk, hkj])
              exact ⟨l, by simpa [Function.update_of_ne hkj] using hl⟩
        have hupdate : F (Function.update x j (x j)) =
            H (Function.update x j (x j)) :=
          (hL _).trans ((hLM _).trans (hM _).symm)
        simpa using hupdate
  exact hfinite Finset.univ x (by simp)

end Wormholes
