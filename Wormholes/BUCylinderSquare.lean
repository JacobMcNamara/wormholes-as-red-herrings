module

public import Wormholes.GeometricAntiunitarySquare
public import Wormholes.BUExtendedAntiunitarySquare

/-!
# Testing 𝒯̂_Ā 𝒯̂_A = 1 on positive cylinders

Consider the QFT obtained from the fiber functor. Test whether
(ρ_{Ā}^∨)⁻¹ ∘ ρ_A and θ_A have the same action on the outgoing
boundary of each C_A(β). Here Ā̄ is identified with A by equality.
Cutting off a cylinder extends the equality to all bordisms into A.
This suffices for the square in Definition 4.6, footnote 27.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

open TracePairingData
open TracePairingData.CBU

universe w u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (Y : Diagrams boundaryGeometry)

include Y

/-- The twist equation after changing the outgoing boundary of every
bordism is equivalent to triviality of double conjugation on those bordisms. -/
theorem post_double_identity_iff_twist (A : Obj) (h : A = bordisms.bar (bordisms.bar A)) :
    (∀ {X : Obj} (f : bordisms.Hom X A), boundaryOps.post (boundaryOps.double A) f = boundaryOps.post
      (identityAlong boundaryOps h) f) ↔
    ∀ t, 0 < t → boundaryOps.post (hermitianStructure.inverseDualCompRho A) (cylinders.cyl A t) =
      boundaryOps.post (boundaryOps.comp (identityAlong boundaryOps h) (boundaryOps.twist A))
        (cylinders.cyl A t) := by
  constructor
  · intro he t _
    erw [← hermitianStructure.post_double_twist Y, boundaryGeometry.action.comp, boundaryGeometry.action.comp]
    exact he _
  · intro hpost X f
    obtain ⟨g, rfl⟩ := (boundaryGeometry.action.post_equiv (boundaryOps.twist A)).surjective f
    erw [← boundaryGeometry.action.comp, ← boundaryGeometry.action.comp, hermitianStructure.post_double_twist Y]
    obtain ⟨s, hs, b, rfl⟩ := cylinders.cut g
    have hc := hpost s hs
    rw [cylinders.cyl_pos A s hs] at hc
    erw [← boundaryGeometry.action.post_comp, ← boundaryGeometry.action.post_comp, hc]

variable (symmetricLaws : boundaryOps.SymmetricLaws) {partitionFunction : PartitionFunction bordisms.reflection}
  {traceFolds : bordisms.tracePairingData.TraceFolds} (sectors :
    SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (tensorators : symmetricLaws.TensoratorMatrices sectors)
    (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯

local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT

/-- In the extended Hilbert space of A, the cylinder equality
implies 𝒯̂_Ā 𝒯̂_A x = x for every vector x. -/
theorem extended𝒯_square_eq_id_of_post_twist (A : Obj) (h : A = bordisms.bar (bordisms.bar A))
    (hpost : ∀ t, 0 < t → boundaryOps.post (hermitianStructure.inverseDualCompRho A) (cylinders.cyl A t) =
      boundaryOps.post (boundaryOps.comp (identityAlong boundaryOps h) (boundaryOps.twist A))
        (cylinders.cyl A t)) :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{w}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (bordisms.bar A)
        (𝒯̂ A x)) x := by
  refine (extended𝒯_square_eq_id_iff.{w} symmetricLaws boundaryGeometry sectors tensorators hT A h).2 ?_
  intro t _
  exact congrArg (bordisms.tracePairingData.ket partitionFunction)
    ((hermitianStructure.post_double_identity_iff_twist Y A h).2 hpost (cylinders.cyl A t))

end Wormholes.Bordisms.HermitianStructure
