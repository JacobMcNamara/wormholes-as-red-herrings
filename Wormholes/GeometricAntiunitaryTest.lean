module

public import Wormholes.BUGeometricAntiunitarySquare

/-!
# Which boundary isomorphism induces the square of 𝒯̂?

For a general Hermitian structure on a bordism category, compose the
twist θ_A with (ρ_{Ā}^∨)⁻¹ ∘ ρ_A and use the given equality A = Ā̄
to view this composite as an automorphism of A. The lemma
`post_𝒯SquareIso` calculates its action on outgoing boundaries.
Cutting off a short cylinder shows why it suffices to test this
action on positive cylinders.

For the spatial manifolds of Theorem 1.1 the composite is θ_A²,
hence the identity. No boundary automorphism is chosen here.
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

/-- The boundary automorphism inducing 𝒯̂_Ā 𝒯̂_A, after identifying
Ā̄ with A by `h`. See `𝒯_square_eq_map_𝒯SquareIso`. -/
def 𝒯SquareIso : boundaryOps.Iso A A :=
  boundaryOps.comp (boundaryGeometry.action.inv (identityAlong boundaryOps h))
    (boundaryOps.comp (hermitianStructure.inverseDualCompRho A) (boundaryOps.twist A))

theorem transport_𝒯SquareIso :
    boundaryOps.comp (identityAlong boundaryOps h) (hermitianStructure.𝒯SquareIso A h) = boundaryOps.comp
      (hermitianStructure.inverseDualCompRho A) (boundaryOps.twist A) := by
  rw [𝒯SquareIso, ← boundaryGeometry.carrier.comp_assoc, boundaryGeometry.action.comp_inv,
    boundaryGeometry.carrier.ident_comp]

theorem 𝒯SquareIso_eq_ident_iff :
    hermitianStructure.𝒯SquareIso A h = boundaryOps.ident A ↔ hermitianStructure.inverseDualCompRho A =
      boundaryOps.comp (identityAlong boundaryOps h) (boundaryOps.twist A) := by
  constructor
  · intro hr
    have hs := hermitianStructure.transport_𝒯SquareIso A h
    rw [hr, boundaryGeometry.carrier.comp_ident] at hs
    rw [hs, boundaryGeometry.carrier.comp_assoc, boundaryGeometry.twist_invol,
      boundaryGeometry.carrier.comp_ident]
  · intro hk
    rw [𝒯SquareIso, hk, boundaryGeometry.carrier.comp_assoc, boundaryGeometry.twist_invol,
      boundaryGeometry.carrier.comp_ident, boundaryGeometry.action.inv_comp]

open CategoryTheory in
theorem map_𝒯SquareIso_eq_ident_iff {C : Type*} [Groupoid C] (F : Obj → C)
    (m : ∀ {R S}, boundaryOps.Iso R S → (F R ⟶ F S))
    (hc : ∀ {R S U} (u : boundaryOps.Iso S U) (v : boundaryOps.Iso R S), m (boundaryOps.comp u v) = m v ≫ m u) :
    m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) ↔
      m (hermitianStructure.inverseDualCompRho A) = m (boundaryOps.comp (identityAlong boundaryOps h)
        (boundaryOps.twist A)) := by
  have hι : m (boundaryOps.ident A) = 𝟙 (F A) := by
    apply (cancel_mono (m (boundaryOps.ident A))).mp
    rw [← hc, boundaryGeometry.carrier.ident_comp, Category.id_comp]
  constructor
  · intro hr
    have hs := congrArg m (hermitianStructure.transport_𝒯SquareIso A h)
    rw [hc, hr, Category.id_comp] at hs
    rw [hc, hs, ← hc, boundaryGeometry.carrier.comp_assoc, boundaryGeometry.twist_invol,
      boundaryGeometry.carrier.comp_ident]
  · intro hk
    rw [𝒯SquareIso, hc, hc, hk, ← hc, boundaryGeometry.carrier.comp_assoc,
      boundaryGeometry.twist_invol, boundaryGeometry.carrier.comp_ident, ← hc,
        boundaryGeometry.action.inv_comp, hι]

variable (Y : Diagrams boundaryGeometry)

include Y

theorem post_𝒯SquareIso {X : Obj} (v : bordisms.Hom X A) :
    boundaryOps.post (boundaryOps.double A) v = boundaryOps.post (identityAlong boundaryOps h)
      (boundaryOps.post (hermitianStructure.𝒯SquareIso A h) v) := by
  erw [← boundaryGeometry.action.comp, hermitianStructure.transport_𝒯SquareIso,
    boundaryGeometry.action.comp, ← hermitianStructure.post_double_twist Y,
    ← boundaryGeometry.action.comp, boundaryGeometry.carrier.comp_assoc, boundaryGeometry.twist_invol,
      boundaryGeometry.carrier.comp_ident]

theorem post_eq_id_iff_𝒯SquareIso :
    (∀ {X : Obj} (v : bordisms.Hom X A), boundaryOps.post (boundaryOps.double A) v = boundaryOps.post
      (identityAlong boundaryOps h) v) ↔
      ∀ s, 0 < s → boundaryOps.post (hermitianStructure.𝒯SquareIso A h) (cylinders.cyl A s) =
        cylinders.cyl A s := by
  constructor
  · intro hv s _
    apply (boundaryGeometry.action.post_equiv (identityAlong boundaryOps h)).injective
    erw [← hermitianStructure.post_𝒯SquareIso A h Y, hv]
  · intro hv X v
    obtain ⟨s, hs, f, rfl⟩ := cylinders.cut v
    have hs' := hv s hs
    rw [cylinders.cyl_pos A s hs] at hs'
    erw [hermitianStructure.post_𝒯SquareIso A h Y, ← boundaryGeometry.action.post_comp, hs']
    rfl

end Wormholes.Bordisms.HermitianStructure
