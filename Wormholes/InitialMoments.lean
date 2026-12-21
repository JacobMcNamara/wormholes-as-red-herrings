module

public import Wormholes.TensorCertificates
public import Wormholes.FourFamilies

/-!
# The unshifted moment problem is feasible

A positive linear functional annihilates every generator and every
multiple of any relation already valid on all linear solutions.
For general generators no assertion about arbitrary multiples is made.
-/

@[expose] public noncomputable section

namespace Wormholes.ComplexCoordinates

theorem components_mean_zero {E : Type*} (v : Fin 4 → E × Bool → ℝ) (s : Set (Expr E))
    (h : ∀ q ∈ s, (∑ l, read (v l) q) = 0) :
    ∀ p ∈ components s, averageEval v p = 0 := by
  rintro _ (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
  · apply averageEval_zero
    have he := congrArg Complex.re (h q hq)
    rw [Complex.re_sum] at he
    exact he
  · apply averageEval_zero
    have he := congrArg Complex.im (h q hq)
    rw [Complex.im_sum] at he
    exact he

end Wormholes.ComplexCoordinates

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

open ComplexCoordinates

def coordinates (tensorators : symmetricLaws.TensoratorMatrices sectors) : symmetricLaws.TensoratorEntryIndex
    sectors × Bool → ℝ :=
  flatten (fun entryIndex : symmetricLaws.TensoratorEntryIndex sectors => entryIndex.eval tensorators)

theorem read_coherence_value (tensorators : symmetricLaws.TensoratorMatrices sectors)
    (q : symmetricLaws.TensoratorEquation sectors) :
    read (symmetricLaws.coordinates sectors tensorators) (symmetricLaws.coherenceResidual sectors q) =
      q.value tensorators - q.target := by
  simp only [coherenceResidual, map_sub, map_add, map_sum, read_times, read_scalar,
    read_variable, coordinates, coord_flatten, SectorRepresentatives.MatrixEquation.value, Finsupp.sum]

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (h : ∀ A, boundaryOps.comp (boundaryOps.swap spatial.empty A) (boundaryOps.unitL A) = boundaryOps.unitR A)

include tri inv h in
theorem unshifted_moments :
    ∃ L : ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors) →ₗ[ℝ] ℝ,
      L 1 = 1 ∧ (∀ p, 0 ≤ L (p * p)) ∧ (∀ q ∈ symmetricLaws.generators sectors unitorLaws twistLaws, L q = 0) ∧
      ∀ q, (∀ T ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws, MvPolynomial.eval
        (symmetricLaws.coordinates sectors T) q = 0) →
        ∀ p, L (p * q) = 0 := by
  obtain ⟨T,hT⟩ := symmetricLaws.linearSolutions_nonempty sectors unitorLaws twistLaws inv h
  obtain ⟨V,hv,hs⟩ := symmetricLaws.average_residual sectors unitorLaws twistLaws tri T hT
  let v := fun l => symmetricLaws.coordinates sectors (V l)
  refine ⟨averageEval v, averageEval_one v, averageEval_square v, ?_, ?_⟩
  · apply components_mean_zero
    rintro _ (⟨b,c,d,rfl⟩ | ⟨q,rfl⟩)
    · apply Finset.sum_eq_zero
      intro l _
      exact (symmetricLaws.gram_read sectors (v l) b c d).mpr (symmetricLaws.gram_eval sectors (V l) b c d)
    · simp only [v, symmetricLaws.read_coherence_value]
      exact hs q
  · intro q hq p
    apply averageEval_zero
    apply Finset.sum_eq_zero
    intro l _
    rw [map_mul, show MvPolynomial.eval (v l) q = 0 from hq (V l) (hv l), mul_zero]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
