module

public import Wormholes.GeometricExchange
public import Wormholes.ConjugateKetBoundary

/-!
# When would exchange hold without the twist?

Suppose (ρ_{Ā}^∨)⁻¹ ∘ ρ_A were the identity after identifying Ā̄
with A. Then the exchange equation used in the cylinder calculation
would force the twist to act trivially on the outgoing boundary
of every bordism. Naturality (3.24) only says that twisting the
outgoing boundary has the same effect as twisting the incoming one.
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
/-- Forming |N⟩_Bord commutes with changing the outgoing boundary
identification of N, with the identity on the new factor Ā. -/
theorem ketBordism_post {A C Y : Obj} (v : boundaryOps.Iso C Y) (f : bordisms.Hom A C) :
    bordisms.ketBordism A Y (boundaryOps.post v f) = boundaryOps.post (boundaryOps.pair v (boundaryOps.ident
      (bordisms.bar A))) (bordisms.ketBordism A C f) := by
  erw [hermitianStructure.ket, ← boundaryGeometry.action.post_pre, hermitianStructure.dualizeInput_post,
    hermitianStructure.ket, ← boundaryGeometry.action.comp,
    ← boundaryGeometry.carrier.pair_comp, boundaryGeometry.carrier.ident_comp,
      boundaryGeometry.carrier.comp_ident,
    ← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp, boundaryGeometry.carrier.comp_ident,
      boundaryGeometry.carrier.ident_comp]

/-- Pass from the twist of one output of |N⟩_Bord to θ_A ∘ N. -/
theorem exchange_iff_post (A : Obj) (hd : boundaryOps.double A = hermitianStructure.inverseDualCompRho A)
    (f : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f)) ↔
    boundaryOps.post (boundaryOps.twist A) f = f := by
  erw [hermitianStructure.exchange_iff_of_double_eq_inverseDualCompRho A hd,
    twist_transfer boundaryGeometry, ← hermitianStructure.ketBordism_post]
  exact (bordisms.ketBordism A A).injective.eq_iff

/-- Testing the exchange on kets of self-bordisms suffices. Any
bordism into A admits a positive cylinder at the outgoing boundary. -/
theorem exchange_iff_trivial (hd : ∀ A, boundaryOps.double A = hermitianStructure.inverseDualCompRho A) :
    (∀ A (f : bordisms.Hom A A), boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f))) ↔
    ∀ {X A} (f : bordisms.Hom X A), boundaryOps.post (boundaryOps.twist A) f = f := by
  constructor
  · intro h X A f
    obtain ⟨r, hr, g, rfl⟩ := cylinders.cut f
    have he := (hermitianStructure.exchange_iff_post A (hd A) (cylinders.atTime A r hr)).mp (h A _)
    erw [← boundaryGeometry.action.post_comp, he]
    rfl
  · exact fun h A f => (hermitianStructure.exchange_iff_post A (hd A) f).mpr (h f)

/-- Inserting the twist in the double identification preserves its
covariance as a simultaneous change of both boundary identifications. -/
theorem double_covariance (hd : ∀ A, boundaryOps.double A = boundaryOps.comp
    (hermitianStructure.inverseDualCompRho A) (boundaryOps.twist A))
    {A C : Obj} (f : bordisms.Hom A C) :
    boundaryOps.post (boundaryOps.double C) (boundaryOps.pre (boundaryOps.double A) f) = boundaryOps.post
      (hermitianStructure.inverseDualCompRho C) (boundaryOps.pre (hermitianStructure.inverseDualCompRho A)
      f) := by
  erw [hd, hd, boundaryGeometry.action.simultaneous_comp, boundaryGeometry.twist f]
  rfl

end Wormholes.Bordisms.HermitianStructure
