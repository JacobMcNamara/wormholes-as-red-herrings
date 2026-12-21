module

public import Wormholes.GeometricExchangeCriterion

/-!
# An odd line obstructs the prescribed square

Assume A ≃ Ā and ℋ̃_A is an odd complex line. An auxiliary
antiunitary T natural for bordisms can be written T_A = 𝒯̂_A ∘ u_A.
By (4.8), u is natural also for unitary isomorphisms. Thus u_A and
u_{Ā} act by the same phase. The two phases cancel in T_{Ā} T_A.
We cannot multiply the square of 𝒯̂ by fermion parity, which is −1
on this line. This is the obstruction to `HasAntiunitaryWithPrescribedSquare`
of GeometricExchangeCriterion.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r a i h h'
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData Filter
open scoped Topology ComplexConjugate
namespace Bordisms
variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}
  {partitionFunction : PartitionFunction bordisms.reflection}
  (hermitianStructure : HermitianStructure boundaryGeometry) (Y : Diagrams boundaryGeometry)
    (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

namespace Diagrams

/-- Naturality on all bordisms implies naturality for every unitary
isomorphism of spatial manifolds. No value at ∅ need be specified. -/
theorem correction_natural (u : ∀ A, 𝒵.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵.evolution.stateSpace A)
    (hu : ∀ {A C} (f : bordisms.Hom A C) (x : 𝒵.evolution.stateSpace A),
      𝒵.evolution.op f (u A x) = u C (𝒵.evolution.op f x))
    {A C : Obj} (e : boundaryOps.Iso A C) (x : 𝒵.evolution.stateSpace A) :
    𝒵.map e (u A x) = u C (𝒵.map e x) := by
  apply tendsto_nhds_unique
    ((𝒵.map e).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A (u A x)))
  apply ((u C).continuous.continuousAt.tendsto.comp
    ((𝒵.map e).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x))).congr'
  refine Eventually.of_forall fun r => ?_
  exact (congrArg (u C) (𝒵.post e (cylinders.cyl A r) x).symm).trans
    ((hu (boundaryOps.post e (cylinders.cyl A r)) x).symm.trans (𝒵.post e (cylinders.cyl A r) (u A x)))

/-- A unitary acting on a single complex line cannot correct a minus
sign when its conjugate boundary is isomorphic to the original one. -/
theorem no_correction_on_odd_line {A : Obj} (e : boundaryOps.Iso A (bordisms.bar A))
    (x : 𝒵.evolution.stateSpace A) (hx : ‖x‖ = 1) (hspan : ∀ y : 𝒵.evolution.stateSpace A, ∃ c : ℂ, y = c • x)
    (hodd : (𝒵.grade A).parity x = -x) : ¬ Y.HasParityCorrection 𝒵 := by
  rintro ⟨u,hu,hc⟩
  obtain ⟨c,he⟩ := hspan (u A x)
  have hnorm := (u A).norm_map x
  rw [he, norm_smul, hx, mul_one] at hnorm
  have hscalar (y : 𝒵.evolution.stateSpace A) : u A y = c • y := by
    obtain ⟨d,rfl⟩ := hspan y
    rw [map_smul, he, smul_comm]
  have hbar (y : 𝒵.evolution.stateSpace (bordisms.bar A)) : u (bordisms.bar A) y = c • y := by
    obtain ⟨z,rfl⟩ := (𝒵.map e).surjective y
    rw [← correction_natural 𝒵 u hu e, hscalar, map_smul]
  have h := hc A x
  rw [hbar, he, map_smulₛₗ, smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm,
    one_pow, Complex.ofReal_one, one_smul, hodd] at h
  have hx' : (2 : ℂ) • x = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact (Y.𝒯 𝒵 A).injective h
  have hz : x = 0 := (smul_eq_zero.mp hx').resolve_left (by norm_num)
  rw [hz, norm_zero] at hx
  exact zero_ne_one hx

end Diagrams

/-- Under the given assumptions no such T has T_{Ā} T_A equal to
the operator of (ρ_{Ā}^∨)⁻¹ ∘ ρ_A. -/
theorem HermitianStructure.no_prescribed_square_on_odd_line (Y : Diagrams boundaryGeometry) {A : Obj}
    (e : boundaryOps.Iso A (bordisms.bar A)) (x : 𝒵.evolution.stateSpace A) (hx : ‖x‖ = 1)
    (hspan : ∀ y : 𝒵.evolution.stateSpace A, ∃ c : ℂ, y = c • x)
    (hodd : (𝒵.grade A).parity x = -x) : ¬ hermitianStructure.HasAntiunitaryWithPrescribedSquare 𝒵 :=
  fun h => Y.no_correction_on_odd_line 𝒵 e x hx hspan hodd
    ((hermitianStructure.hasAntiunitaryWithPrescribedSquare_iff Y 𝒵).mp h)

end Bordisms
end Wormholes
