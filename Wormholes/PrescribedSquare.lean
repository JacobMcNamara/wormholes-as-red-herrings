module

public import Wormholes.BordismIdentities
public import Wormholes.AntiunitaryComparison

/-!
# An auxiliary condition on the square of a natural antiunitary

Suppose one asks for a family T_A : ℋ̃_A → ℋ̃_{Ā} natural for
all bordisms such that T_{Ā} T_A acts by (ρ_{Ā}^∨)⁻¹ ∘ ρ_A.
This condition depends on the specified Hermitian structures. For
𝓧-bordisms with the Pin⁺ convention the prescribed operator is
(−1)^F̂_A. Definition 4.6 asks for 𝒯̂_{Ā} 𝒯̂_A = 1.

Here we work with abstract bordism identities. First construct a QFT
from ζ. Then test the auxiliary condition on this QFT. Uniqueness
implies that the answer is the same for every realization of ζ.
-/

@[expose] public noncomputable section

namespace Wormholes

universe h h' u v r a i
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData
namespace Bordisms
variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}
  (L : BordismIdentities boundaryGeometry) (partitionFunction : PartitionFunction bordisms.reflection)

namespace BordismIdentities

/-- Require existence of T. A choice of T is no part of the data,
so the isomorphisms of QFTs are still those of §9. -/
abbrev QFTAdmittingPrescribedSquare := {𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction //
    L.hermitianStructure.HasAntiunitaryWithPrescribedSquare 𝒵}

/-- One realization of ζ, obtained before imposing the auxiliary condition. -/
def reconstructedQFT : FunctorialQFT.{max v r} boundaryOps partitionFunction :=
    (L.diagrams.existence partitionFunction).some

/-- By uniqueness it suffices to solve the equations for T_A = 𝒯̂_A ∘ u_A
on the reconstructed QFT (`HasParityCorrection`). -/
theorem prescribed_square_iff : Nonempty (QFTAdmittingPrescribedSquare.{max v r} L partitionFunction) ↔
    L.diagrams.HasParityCorrection (L.reconstructedQFT partitionFunction) := by
  rw [← L.hermitianStructure.hasAntiunitaryWithPrescribedSquare_iff L.diagrams (L.reconstructedQFT
    partitionFunction)]
  constructor
  · rintro ⟨⟨N,hN⟩⟩
    exact (L.hermitianStructure.hasAntiunitaryWithPrescribedSquare_iff_of_partition L.diagrams N _).mp hN
  · intro h
    exact ⟨⟨_,h⟩⟩

/-- Two QFTs satisfying this extra condition are unitarily isomorphic. -/
theorem uniqueness (N : QFTAdmittingPrescribedSquare.{h} L partitionFunction)
    (N' : QFTAdmittingPrescribedSquare.{h'} L partitionFunction) :
    Nonempty (N.val.Iso N'.val) :=
  L.diagrams.uniqueness N.val N'.val

/-- The full unitary symmetry group and its invariant vectors in the
given state space, with no restriction on the number of components. -/
theorem invariance (N : QFTAdmittingPrescribedSquare.{h} L partitionFunction) :
    CompactSpace N.val.Aut ∧ T2Space N.val.Aut ∧ IsTopologicalGroup N.val.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom bordisms.empty A =>
        N.val.evolution.op f N.val.evolution.one))).topologicalClosure = fixedSubspace (N.val.action A) :=
  L.diagrams.invariance N.val

theorem prepared_iff_forall_iso (N : QFTAdmittingPrescribedSquare.{h} L partitionFunction) (A : Obj)
    (x : N.val.evolution.stateSpace A) :
    x ∈ (Submodule.span ℂ (Set.range (fun f : bordisms.Hom bordisms.empty A =>
      N.val.evolution.op f N.val.evolution.one))).topologicalClosure ↔
      ∀ e : N.val.Iso N.val, e.val A x = x :=
  L.diagrams.prepared_iff_forall_iso N.val A x

/-- When θ_A = 1 the canonical family already has the prescribed square.
In `HasParityCorrection` take u_A = 1. -/
theorem bosonic_existence (hb : ∀ A, boundaryOps.twist A = boundaryOps.ident A) :
    Nonempty (QFTAdmittingPrescribedSquare.{max v r} L partitionFunction) := by
  apply (L.prescribed_square_iff partitionFunction).mpr
  let N := L.reconstructedQFT partitionFunction
  refine ⟨fun A => LinearIsometryEquiv.refl ℂ (N.evolution.stateSpace A), fun _ _ => rfl, ?_⟩
  intro A x
  have he : (N.grade A).parity x = x := by
    rw [← N.spin_statistics L.diagrams.laws.toGluingIdentities boundaryGeometry.twistLaws, hb, N.ident]
  erw [he]
  rfl

end BordismIdentities
end Bordisms
end Wormholes
