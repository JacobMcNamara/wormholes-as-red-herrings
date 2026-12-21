module

public import Wormholes.BordismHermitianStructure

/-!
# The twist in the exchange of ket outputs (Proposition A.5)

For N : A ⟶ A take 𝒪 = N† in the Pin⁺ correction to (A.32),

    |(N†)̄⟩_Bord = (1 ⊔ θ_A) ∘ s_{A,Ā} ∘ |N⟩_Bord.

Naturality (3.24) lets the twist act on A after the symmetry or on
Ā before it. The calculation below first keeps (ρ_{Ā}^∨)⁻¹ ∘ ρ_A
explicit. The Pin⁺ formula identifies this composite with θ_A
after identifying Ā̄ with A.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

universe u v r i a

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

/-- The two twists act identically when applied separately on the two
legs of any preparation. This follows from simultaneous twist naturality. -/
theorem twist_transfer (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {A C : Obj}
    (w : bordisms.Hom bordisms.empty (bordisms.disj A C)) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twist C)) w =
      boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident C)) w := by
  have h := boundaryGeometry.twist (A := bordisms.empty) (B := bordisms.tensor.obj A C) w
  erw [boundaryGeometry.twistLaws.empty, boundaryGeometry.action.pre_ident, boundaryGeometry.twist_pair] at h
  have he := congrArg (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twist C))) h
  erw [← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp,
    boundaryGeometry.carrier.ident_comp, boundaryGeometry.twist_invol] at he
  exact he.symm

/-- Move the twist through the transposition to the second output. -/
theorem twisted_swap (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {A C : Obj}
    (w : bordisms.Hom bordisms.empty (bordisms.disj A C)) :
    boundaryOps.post (boundaryOps.twistedSwap A C) w =
      boundaryOps.post (boundaryOps.pair (boundaryOps.ident C) (boundaryOps.twist A))
        (boundaryOps.post (boundaryOps.swap A C) w) := by
  erw [BoundaryOps.twistedSwap, boundaryGeometry.action.comp, twist_transfer boundaryGeometry,
    ← boundaryGeometry.action.comp, boundaryGeometry.carrier.swap_natural, boundaryGeometry.action.comp]

variable (hermitianStructure : HermitianStructure boundaryGeometry)

/-- Exchange the two outputs of |f⟩_Bord and act by θ_A on A.
The target in the abstract category is Ā ⊔ Ā̄, so the last map
also identifies A with Ā̄. -/
theorem exchange_eq_swap_twist (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) (A : Obj)
    (f : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      boundaryOps.post (boundaryOps.pair (boundaryOps.ident (bordisms.bar A))
        (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A)))
        (boundaryOps.post (boundaryOps.swap A (bordisms.bar A)) (bordisms.ketBordism A A f)) := by
  erw [BoundaryOps.exchange, boundaryGeometry.action.comp, twisted_swap boundaryGeometry,
    ← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp, boundaryGeometry.carrier.ident_comp]
  rfl

/-- Exchange the outputs of the ket of N : A ⟶ A. The hypothesis
writes (ρ_{Ā}^∨)⁻¹ ∘ ρ_A followed by θ_A as the identification
of A with Ā̄. -/
theorem exchange (hd : ∀ A, boundaryOps.double A = boundaryOps.comp (hermitianStructure.inverseDualCompRho A)
    (boundaryOps.twist A))
    (A : Obj) (f : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f)) := by
  erw [exchange_eq_swap_twist boundaryGeometry, hd, boundaryGeometry.carrier.comp_assoc,
    boundaryGeometry.twist_invol, boundaryGeometry.carrier.comp_ident]
  exact hermitianStructure.ket_exchange_inverseDualCompRho f

/-- If (ρ_{Ā}^∨)⁻¹ ∘ ρ_A itself identifies A with Ā̄, the
exchange formula holds precisely on kets fixed by a twist of
one component. -/
theorem exchange_iff_of_double_eq_inverseDualCompRho (A : Obj) (hd : boundaryOps.double A =
    hermitianStructure.inverseDualCompRho A) (f : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f)) ↔
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twist (bordisms.bar A)))
      (bordisms.ketBordism A A f) = bordisms.ketBordism A A f := by
  erw [BoundaryOps.exchange, boundaryGeometry.action.comp, hd, BoundaryOps.twistedSwap,
    boundaryGeometry.action.comp,
    ← hermitianStructure.ket_exchange_inverseDualCompRho f]
  exact ((boundaryGeometry.action.post_equiv (boundaryOps.pair (boundaryOps.ident (bordisms.bar A))
    (hermitianStructure.inverseDualCompRho A))).injective.eq_iff).trans
    (boundaryGeometry.action.post_equiv (boundaryOps.swap A (bordisms.bar A))).injective.eq_iff

/-- The composite ρ_{Ā^∨} ∘ ρ_A, using commutation of conjugation
with duality and the identification with the double dual. It gives
the identity in the Pin⁺ convention. -/
def doubleRho (commute : ∀ A, boundaryOps.Iso (bordisms.bar (hermitianStructure.dual A))
    (hermitianStructure.dual (bordisms.bar A))) (A : Obj) :
    boundaryOps.Iso A (bordisms.bar (bordisms.bar A)) :=
  boundaryOps.comp (boundaryGeometry.action.inv (hermitianStructure.eta (bordisms.bar (bordisms.bar A))))
    (boundaryOps.comp (hermitianStructure.inverseDualIso (commute (bordisms.bar A)))
      (boundaryOps.comp (hermitianStructure.rho (hermitianStructure.dual (bordisms.bar A)))
        (hermitianStructure.rho A)))

/-- Substituting ρ_{Ā^∨} ∘ ρ_A into the twist equation gives
the exchange of the two outputs of a ket. -/
theorem exchange_of_doubleRho
    (commute : ∀ A, boundaryOps.Iso (bordisms.bar (hermitianStructure.dual A)) (hermitianStructure.dual
      (bordisms.bar A)))
    (theta : ∀ A, hermitianStructure.doubleRho commute A = boundaryOps.comp
      (hermitianStructure.inverseDualCompRho A) (boundaryOps.twist A))
    (hd : ∀ A, boundaryOps.double A = hermitianStructure.doubleRho commute A)
    (A : Obj) (f : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A f) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar A) (conjugation.conj (bordisms.dag f)) :=
  hermitianStructure.exchange (fun C => (hd C).trans (theta C)) A f

end Wormholes.Bordisms.HermitianStructure
