module

public import Wormholes.PinCCollarAntiunitarySquare
public import Wormholes.PinCCylinderTwist

/-!
# The twist at the outgoing boundary of a Pinᶜ cylinder

In the outgoing chart, identify B̄̄ with B. The composite
(ρ_{B̄}^∨)⁻¹ ∘ ρ_B is represented by the central element [−1,1].
The twist on B cancels it in the square of 𝒯̂.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

open Filter
open scoped Topology

open TracePairingData TracePairingData.CBU

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)


variable (h : A = bordisms.bar (bordisms.bar A))

open CategoryTheory PinPlus Spatial.Germ Spatial.Germ.OrientedCoverWithNormal

open PinC.Collar

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] {w : ℝ}
  (X : PinC.Collar V L w) (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
  (F : Obj → OrientedCoverWithNormal V) (m : ∀ {R S}, boundaryOps.Iso R S → (F R ⟶ F S))
  (hc : ∀ {R S U}, ∀ (u : boundaryOps.Iso S U) (v : boundaryOps.Iso R S), m (boundaryOps.comp u v) = m v ≫ m u)
  (e₀ : F A ⟶ coverWithNormal unitVector X)
  (e₁ : F (hermitianStructure.dual (bordisms.bar A)) ⟶ (coverWithNormal unitVector X).conjugate.reversed)
  (e₃ : F (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar (bordisms.bar A)))) ⟶
    (coverWithNormal unitVector X).conjugate.conjugate.reversed.reversed)
  (hf : m (hermitianStructure.rho A) ≫ e₁ = e₀ ≫ PinC.Collar.rho unitVector he hL X)
  (hg : m (hermitianStructure.inverseDualIso (hermitianStructure.rho (bordisms.bar A))) ≫ e₃ =
    e₁ ≫ (OrientedCoverWithNormal.reverseArrowOfTime V).map (rhoOnConjugate unitVector he hL X))
  (hη : m (identityAlong boundaryOps h) ≫ m (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) ≫ e₃ ≫
    eqToHom (coverWithNormal unitVector X).conjugate.conjugate.reversed_twice = e₀ ≫
      (coverWithNormal unitVector X).doubleConjugation)
  (hz : m (boundaryOps.twist A) ≫ e₀ = e₀ ≫ inducedCoverMap unitVector (twist X))

include hc hf hg hη hz

open Cylinder BordismRep

/-- Using B̄̄ = B, the composite (ρ_{B̄}^∨)⁻¹ ∘ ρ_B induces the
twist θ_B in the outgoing chart. -/
theorem collar_inverseDualCompRho_chart :
    m (boundaryOps.comp (boundaryGeometry.action.inv (identityAlong boundaryOps h))
      (hermitianStructure.inverseDualCompRho A)) ≫ e₀ =
      e₀ ≫ inducedCoverMap unitVector (twist X) := by
  have h₁ := hermitianStructure.collar_𝒯SquareIso_map A h X unitVector he hL F m hc e₀ e₁ e₃ hf hg hη hz
  have hr : boundaryOps.comp (hermitianStructure.𝒯SquareIso A h) (boundaryOps.twist A) =
      boundaryOps.comp (boundaryGeometry.action.inv (identityAlong boundaryOps h))
        (hermitianStructure.inverseDualCompRho A) := by
    rw [𝒯SquareIso, boundaryGeometry.carrier.comp_assoc, boundaryGeometry.carrier.comp_assoc,
      boundaryGeometry.twist_invol,
      boundaryGeometry.carrier.comp_ident]
  rw [← hr, hc, h₁, Category.comp_id, hz]

theorem collar_inverseDualCompRho_unique (p : X ⟶ X) :
    m (boundaryOps.comp (boundaryGeometry.action.inv (identityAlong boundaryOps h))
      (hermitianStructure.inverseDualCompRho A)) ≫ e₀ =
      e₀ ≫ inducedCoverMap unitVector p ↔ p = twist X := by
  rw [hermitianStructure.collar_inverseDualCompRho_chart A h X unitVector he hL F m hc e₀ e₁ e₃ hf hg hη hz,
    cancel_epi, (inducedCoverMap_injective unitVector).eq_iff, eq_comm]

/-- The original outgoing end germ and the representative with both
changes made are identical, before any use of the partition function. -/
theorem collar_outgoing_chart (p q : X ⟶ X)
    (hp : m (boundaryOps.comp (boundaryGeometry.action.inv (identityAlong boundaryOps h))
      (hermitianStructure.inverseDualCompRho A)) ≫ e₀ = e₀ ≫ inducedCoverMap unitVector p)
    (hq : m (boundaryOps.twist A) ≫ e₀ = e₀ ≫ inducedCoverMap unitVector q)
    (c : BoundaryIdentifications X X) (s : ℝ) :
    (zeroSliceGerm p).symm.trans ((zeroSliceGerm q).symm.trans (endChart c.outgoingIso s)) =
      endChart c.outgoingIso s := by
  have hq' : q = twist X := inducedCoverMap_injective unitVector ((cancel_epi e₀).mp (hq.symm.trans hz))
  rw [hq']
  exact endChart_twist_twice unitVector he hL p ((inverseDualCompRho_eq_comp_doubleRho_iff unitVector he hL
    X p).mpr
    ((hermitianStructure.collar_inverseDualCompRho_unique A h X unitVector he hL F m hc e₀ e₁ e₃ hf hg hη
      hz p).mp hp)) c s

theorem collar_cylinder_action (c : ProductCylinder X X) :
    ∃! pq : (X ⟶ X) × (X ⟶ X),
      m (boundaryOps.comp (boundaryGeometry.action.inv (identityAlong boundaryOps h))
        (hermitianStructure.inverseDualCompRho A)) ≫ e₀ = e₀ ≫ inducedCoverMap unitVector pq.1 ∧
      m (boundaryOps.twist A) ≫ e₀ = e₀ ≫ inducedCoverMap unitVector pq.2 ∧ (c.relabel pq.2).relabel pq.1 =
        c := by
  refine ⟨(twist X,twist X), ⟨hermitianStructure.collar_inverseDualCompRho_chart A h X unitVector he hL F m
    hc e₀ e₁ e₃
    hf hg hη hz,hz,cylinder_relabel_twice unitVector he hL _ ((inverseDualCompRho_eq_comp_doubleRho_iff
      unitVector he hL X _).mpr rfl) c⟩, ?_⟩
  rintro ⟨p,q⟩ ⟨hp,hq,_⟩
  exact Prod.ext ((hermitianStructure.collar_inverseDualCompRho_unique A h X unitVector he hL F m hc e₀ e₁
    e₃ hf hg hη hz p).mp hp)
    (inducedCoverMap_injective unitVector ((cancel_epi e₀).mp (hq.symm.trans hz)))

end Wormholes.Bordisms.HermitianStructure
