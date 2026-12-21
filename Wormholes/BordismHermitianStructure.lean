module

public import Wormholes.BordismSewing

/-!
# Duality, Hermitian structures and the ket (§3.2 and Appendix A)

For N : A ⟶ B, partial duality (3.10) gives a bordism
∅ ⟶ B ⊔ A^∨. The Hermitian structure ρ_A : A ⟶ Ā^∨ gives the ket
|N⟩_Bord : ∅ ⟶ B ⊔ Ā of (3.31). It also gives the dagger (3.17).
`BordismDuality` and `HermitianStructure` record these operations on
an abstract category of bordisms. They are constructed on 𝓧-bordisms
in `SpatialBordismHermitianStructure`.

For 𝓧-bordisms the equation `rho_dual` is (ρ_{Ā}^∨)⁻¹ ∘ ρ_A = θ_A
with the identifications of double duals and double conjugates made
explicit. Thus in the ket of the conjugate of N† we exchange the
outputs of |N⟩_Bord and apply θ_B to B. See Proposition A.5 and the
Pin⁺ correction to (A.32).
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}

/-- Duality reverses the arrow of time. On isomorphisms the covariant
action is u ↦ (u^∨)⁻¹. The field `dualizeInput_dual` expresses the
effect of N ↦ N^∨ on the two outgoing components. -/
structure BordismDuality (boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)) where
  dual : Obj → Obj
  eta : ∀ A, boundaryOps.Iso A (dual (dual A))
  /-- The covariant action of duality on isomorphisms, u ↦ (u^∨)⁻¹. -/
  inverseDualIso : ∀ {A C}, boundaryOps.Iso A C → boundaryOps.Iso (dual A) (dual C)
  dualHom : ∀ {A C}, bordisms.Hom A C → bordisms.Hom (dual C) (dual A)
  dualizeInput : ∀ A C, bordisms.Hom A C ≃ bordisms.Hom bordisms.empty (bordisms.disj C (dual A))
  dualizeInput_post : ∀ {A C E} (v : boundaryOps.Iso C E) (f : bordisms.Hom A C),
    dualizeInput A E (boundaryOps.post v f) = boundaryOps.post (boundaryOps.pair v (boundaryOps.ident
      (dual A))) (dualizeInput A C f)
  dualizeInput_pre : ∀ {A C E} (u : boundaryOps.Iso A E) (f : bordisms.Hom A C),
    dualizeInput E C (boundaryOps.pre u f) = boundaryOps.post (boundaryOps.pair (boundaryOps.ident C)
      (inverseDualIso u)) (dualizeInput A C f)
  dualizeInput_dual : ∀ {A C} (f : bordisms.Hom A C),
    dualizeInput (dual C) (dual A) (dualHom f) =
      boundaryOps.post (boundaryOps.pair (boundaryOps.ident (dual A)) (eta C))
        (boundaryOps.post (boundaryOps.swap C (dual A)) (dualizeInput A C f))

/-- A Hermitian structure on every object, with (3.17) and (3.31).
In this general lemma the target of (ρ_{Ā}^∨)⁻¹ ∘ ρ_A is written
(Ā̄)^∨∨. Removing the double dual via `eta` determines the field
`inverseDualCompRho`. The 𝓧-bordism construction supplies θ_A with target Ā̄.
The more general formulation also lets us check other conventions. -/
structure HermitianStructure (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) extends BordismDuality
    boundaryOps where
  inverseDualCompRho : ∀ A, boundaryOps.Iso A (bordisms.bar (bordisms.bar A))
  rho : ∀ A, boundaryOps.Iso A (dual (bordisms.bar A))
  rho_dual : ∀ A, boundaryOps.comp (inverseDualIso (rho (bordisms.bar A))) (rho A) =
    boundaryOps.comp (eta (bordisms.bar (bordisms.bar A))) (inverseDualCompRho A)
  dagger : ∀ {A C} (f : bordisms.Hom A C), bordisms.dag f =
    boundaryOps.post (boundaryGeometry.action.inv (rho A)) (boundaryOps.pre (boundaryGeometry.action.inv
      (rho C)) (dualHom (conjugation.conj f)))
  ket : ∀ {A C} (f : bordisms.Hom A C), bordisms.ketBordism A C f =
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident C) (boundaryGeometry.action.inv (eta
      (bordisms.bar A))))
      (dualizeInput (dual (bordisms.bar A)) C (boundaryOps.pre (rho A) f))

namespace HermitianStructure

variable {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
  HermitianStructure boundaryGeometry) {A C : Obj}

/-- The two changes of incoming boundary identification in
(3.17) and (3.31) cancel. -/
theorem ket_dagger (f : bordisms.Hom A C) :
    bordisms.ketBordism C A (bordisms.dag f) =
      boundaryOps.post (boundaryOps.pair (boundaryGeometry.action.inv (hermitianStructure.rho A))
        (boundaryOps.ident (bordisms.bar C)))
        (boundaryOps.post (boundaryOps.swap (bordisms.bar C) (hermitianStructure.dual (bordisms.bar A)))
          (hermitianStructure.dualizeInput (bordisms.bar A) (bordisms.bar C) (conjugation.conj f))) := by
  erw [hermitianStructure.ket, hermitianStructure.dagger, ← boundaryGeometry.action.post_pre, ← boundaryGeometry.action.pre_comp, boundaryGeometry.action.comp_inv,
    boundaryGeometry.action.pre_ident, hermitianStructure.dualizeInput_post,
      hermitianStructure.dualizeInput_dual]
  erw [← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp,
    boundaryGeometry.carrier.ident_comp, boundaryGeometry.carrier.comp_ident,
    ← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp, boundaryGeometry.carrier.comp_ident,
      boundaryGeometry.action.inv_comp]

/-- Forming the ket at a conjugate input introduces the factor
(ρ_{Ā}^∨)⁻¹ ∘ ρ_A, which is θ_A in the Pin⁺ convention. -/
theorem ket_conjugate (f : bordisms.Hom A C) :
    bordisms.ketBordism (bordisms.bar A) (bordisms.bar C) (conjugation.conj f) =
      boundaryOps.post (boundaryOps.pair (boundaryOps.ident (bordisms.bar C))
        (boundaryOps.comp (hermitianStructure.inverseDualCompRho A) (boundaryGeometry.action.inv
        (hermitianStructure.rho A))))
        (hermitianStructure.dualizeInput (bordisms.bar A) (bordisms.bar C) (conjugation.conj f)) := by
  have h : boundaryOps.comp (boundaryGeometry.action.inv (hermitianStructure.eta (bordisms.bar
    (bordisms.bar A)))) (hermitianStructure.inverseDualIso (hermitianStructure.rho (bordisms.bar A))) =
      boundaryOps.comp (hermitianStructure.inverseDualCompRho A) (boundaryGeometry.action.inv
        (hermitianStructure.rho A)) := by
    have he := congrArg (fun u => boundaryOps.comp
      (boundaryOps.comp (boundaryGeometry.action.inv (hermitianStructure.eta (bordisms.bar (bordisms.bar
        A)))) u) (boundaryGeometry.action.inv (hermitianStructure.rho A)))
      (hermitianStructure.rho_dual A)
    rw [boundaryGeometry.carrier.comp_assoc, boundaryGeometry.carrier.comp_assoc,
      boundaryGeometry.action.comp_inv, boundaryGeometry.carrier.comp_ident,
      ← boundaryGeometry.carrier.comp_assoc _ (hermitianStructure.eta _), boundaryGeometry.action.inv_comp,
        boundaryGeometry.carrier.ident_comp] at he
    exact he
  erw [hermitianStructure.ket, hermitianStructure.dualizeInput_pre, ← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp, boundaryGeometry.carrier.ident_comp, h]

/-- Compute the ket of the conjugate bordism using the symmetry,
the ket of the adjoint and (ρ_{Ā}^∨)⁻¹ ∘ ρ_A. -/
theorem dagger_conjugate (f : bordisms.Hom A C) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident (bordisms.bar C))
      (hermitianStructure.inverseDualCompRho A))
        (boundaryOps.post (boundaryOps.swap A (bordisms.bar C)) (bordisms.ketBordism C A (bordisms.dag f))) =
      bordisms.ketBordism (bordisms.bar A) (bordisms.bar C) (conjugation.conj f) := by
  rw [hermitianStructure.ket_dagger, hermitianStructure.ket_conjugate]
  erw [← boundaryGeometry.action.comp (boundaryOps.swap _ _), boundaryGeometry.carrier.swap_natural,
    boundaryGeometry.action.comp,
    ← boundaryGeometry.action.comp (boundaryOps.swap _ _), boundaryGeometry.carrier.swap_invol,
      boundaryGeometry.action.ident,
    ← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp, boundaryGeometry.carrier.ident_comp]

/-- Exchange the outputs of |N⟩_Bord for any N : A ⟶ C. In the
Pin⁺ convention the factor (ρ_{C̄}^∨)⁻¹ ∘ ρ_C after the symmetry
is precisely the twist θ_C in the correction to (A.32). -/
theorem ket_exchange_inverseDualCompRho (f : bordisms.Hom A C) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident (bordisms.bar A))
      (hermitianStructure.inverseDualCompRho C))
        (boundaryOps.post (boundaryOps.swap C (bordisms.bar A)) (bordisms.ketBordism A C f)) =
      bordisms.ketBordism (bordisms.bar C) (bordisms.bar A) (conjugation.conj (bordisms.dag f)) := by
  have h := hermitianStructure.dagger_conjugate (bordisms.dag f)
  rw [bordisms.invol] at h
  exact h

end HermitianStructure
end Wormholes.Bordisms
