module

public import Wormholes.GeometricExchangeStrict

/-!
# The outgoing boundary identification in the exchange formula

For f ∶ A → A compare the ket bordisms of f and of its conjugate
adjoint as in Appendix A. Under A ≅ Ā̄, the two maps to test on
the outgoing boundary of f are θ_A and (ρ_{Ā}^∨)⁻¹ ∘ ρ_A.
Factoring off a short outgoing cylinder extends the test to all
bordisms C → A.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

universe u v r i a

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry)

include hermitianStructure in
private theorem exchange_output {A : Obj} (w : boundaryOps.Iso A (bordisms.bar (bordisms.bar A)))
    (f : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident (bordisms.bar A)) w)
      (boundaryOps.post (boundaryOps.swap A (bordisms.bar A)) (bordisms.ketBordism A A f)) =
      boundaryOps.post (boundaryOps.swap (bordisms.bar (bordisms.bar A)) (bordisms.bar A))
        (bordisms.ketBordism A (bordisms.bar (bordisms.bar A)) (boundaryOps.post w f)) := by
  erw [← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.swap_natural,
    boundaryGeometry.action.comp, ← hermitianStructure.ketBordism_post]

/-- The exchange formula on one endomorphism exactly tests the two
outgoing relabelings on that endomorphism. -/
theorem exchange_iff_post_twisted_double_at (A : Obj) (f : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f)) ↔
    boundaryOps.post (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A)) f = boundaryOps.post
      (hermitianStructure.inverseDualCompRho A) f := by
  erw [exchange_eq_swap_twist boundaryGeometry, ← hermitianStructure.ket_exchange_inverseDualCompRho,
    hermitianStructure.exchange_output, hermitianStructure.exchange_output]
  exact (boundaryGeometry.action.post_equiv (boundaryOps.swap (bordisms.bar (bordisms.bar A))
    (bordisms.bar A))).injective.eq_iff.trans
    (bordisms.ketBordism A (bordisms.bar (bordisms.bar A))).injective.eq_iff

/-- Each positive output collar is an endomorphism. Its exchange law
suffices to identify the two outgoing relabelings on every bordism. -/
theorem exchange_cylinders_iff_post_twisted_double :
    (∀ A (s : ℝ) (hs : 0 < s),
      boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A (cylinders.atTime A s hs)) =
        bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag
          (cylinders.atTime A s hs)))) ↔
    ∀ {A C : Obj} (f : bordisms.Hom C A),
      boundaryOps.post (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A)) f = boundaryOps.post
        (hermitianStructure.inverseDualCompRho A) f := by
  constructor
  · intro he A C f
    obtain ⟨s, hs, g, rfl⟩ := cylinders.cut f
    have hp := (hermitianStructure.exchange_iff_post_twisted_double_at A _).mp (he A s hs)
    erw [← boundaryGeometry.action.post_comp, ← boundaryGeometry.action.post_comp, hp]
    rfl
  · exact fun hp A s hs =>
      (hermitianStructure.exchange_iff_post_twisted_double_at A (cylinders.atTime A s hs)).mpr (hp _)

/-- The exchange identity for the kets of every f ∶ A → A is equivalent
to agreement of the two outgoing boundary actions on every f ∶ C → A. -/
theorem exchange_iff_post_twisted_double :
    (∀ A (f : bordisms.Hom A A), boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f))) ↔
    ∀ {A C : Obj} (f : bordisms.Hom C A),
      boundaryOps.post (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A)) f = boundaryOps.post
        (hermitianStructure.inverseDualCompRho A) f :=
  ⟨fun he => hermitianStructure.exchange_cylinders_iff_post_twisted_double.mp
    (fun A s hs => he A (cylinders.atTime A s hs)),
    fun hp A f => (hermitianStructure.exchange_iff_post_twisted_double_at A f).mpr (hp f)⟩

include hermitianStructure in
/-- The full exchange law can be checked on cylinders C_A(β) with β > 0. -/
theorem exchange_iff_cylinders :
    (∀ A (f : bordisms.Hom A A), boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f))) ↔
    ∀ A (s : ℝ) (hs : 0 < s),
      boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A (cylinders.atTime A s hs)) =
        bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag
          (cylinders.atTime A s hs))) :=
  hermitianStructure.exchange_iff_post_twisted_double.trans
    hermitianStructure.exchange_cylinders_iff_post_twisted_double.symm

end Wormholes.Bordisms.HermitianStructure
