module

public import Wormholes.BordismCollars

/-!
# Continuity of the trace of a cylinder (§3.2.1, Appendix B)

For t > 0 let M = |C_A(t/2)⟩_Bord, the ket bordism of (3.31).
Then tr_Bord C_A(t) = M† ∘ M by (3.32). Thus continuity of the
closed 𝓧-manifold tr_Bord C_A(t) up to 𝓧-isomorphism follows from
continuity of this gluing and of the family of ket bordisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.Cylinders

universe u v r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  {bordisms : Bordisms.{u,v,r} Closed Obj} (cylinders : bordisms.Cylinders)

include cylinders in
/-- Conjugating the trace of a bordism gives the trace of its adjoint. -/
theorem close_dagger {A : Obj} (f : bordisms.Hom A A) :
    star (bordisms.bordismTrace f) = bordisms.bordismTrace (bordisms.dag f) := by
  obtain ⟨s,hs,g,rfl⟩ := cylinders.cut f
  have h := bordisms.tracePairingData.tracePairing_star (cylinders.atTime A s hs) g
  change star (bordisms.bordismTrace (bordisms.comp (bordisms.dag (cylinders.atTime A s hs)) g)) =
    bordisms.bordismTrace (bordisms.comp (bordisms.dag g) (cylinders.atTime A s hs)) at h
  rw [cylinders.reflect] at h
  rwa [bordisms.reverse, cylinders.reflect]

/-- Equality of closed bordisms before applying any partition function. -/
theorem double_half (A : Obj) (t : ℝ) (ht : 0 < t) :
    let f := bordisms.ketBordism A A (cylinders.cyl A (t / 2))
    bordisms.closed (bordisms.comp (bordisms.dag f) f) = bordisms.bordismTrace (cylinders.cyl A t) := by
  dsimp only
  rw [bordisms.ketBordism_pairing, cylinders.cyl_pos A _ (half_pos ht), cylinders.reflect, ← cylinders.append,
    ← cylinders.cyl_pos A _ (add_pos (half_pos ht) (half_pos ht)), add_halves]

variable [TopologicalSpace Closed]

theorem thermal_of_double [∀ A, TopologicalSpace (bordisms.Hom bordisms.empty A)]
    (glue : ∀ A, Continuous (fun x : bordisms.Hom bordisms.empty A => bordisms.closed (bordisms.comp
      (bordisms.dag x) x)))
    (length : ∀ A, ContinuousOn (fun t => bordisms.ketBordism A A (cylinders.cyl A t)) (Set.Ioi (0 : ℝ))) :
    cylinders.Thermal := by
  intro A
  have hh : ContinuousOn (fun t : ℝ => t / 2) (Set.Ioi 0) :=
    (continuous_id.div_const _).continuousOn
  have h := (glue _).comp_continuousOn ((length A).comp hh (fun _ h => half_pos h))
  exact h.congr fun t ht => (cylinders.double_half A t ht).symm

/-- An auxiliary criterion for continuity of β ↦ tr_Bord C_A(β) for β > 0.
Assume continuity of the cylinders, the ket bordism map (3.31) and
gluing two bordisms from ∅ to the same boundary after taking the adjoint
of the first. The argument applies (3.32) to C_A(β/2). -/
theorem thermal_of_gluing [∀ A X, TopologicalSpace (bordisms.Hom A X)]
    (glue : ∀ A, Continuous (fun p : bordisms.Hom bordisms.empty A × bordisms.Hom bordisms.empty A =>
      bordisms.closed (bordisms.comp (bordisms.dag p.1) p.2)))
    (ketContinuous : ∀ A, Continuous (bordisms.ketBordism A A))
    (length : ∀ A, ContinuousOn (cylinders.cyl A) (Set.Ioi (0 : ℝ))) :
    cylinders.Thermal :=
  cylinders.thermal_of_double (fun A => (glue A).comp (continuous_id.prodMk continuous_id))
    (fun A => (ketContinuous A).comp_continuousOn (length A))

end Wormholes.Bordisms.Cylinders
