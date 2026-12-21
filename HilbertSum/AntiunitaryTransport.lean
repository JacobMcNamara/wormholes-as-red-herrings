module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure

/-!
# Transport of bounded operators by antiunitaries

Conjugating both endpoints of a complex linear operator preserves its
operator norm. The induced equivalence of operator spaces is conjugate
linear and preserves identity, composition and the Hilbert adjoint.
-/

@[expose] public noncomputable section

namespace HilbertSum

variable {E E' D D' F F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℂ D']
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
  (e : E ≃ₗᵢ⋆[ℂ] E') (d : D ≃ₗᵢ⋆[ℂ] D')

/-- The inner product of two antiunitary images has its arguments reversed. -/
theorem antiunitary_inner_map (x y : E) : inner ℂ (e x) (e y) = inner ℂ y x :=
  (e.toLinearIsometry.inner_map_map_eq_conj x y).trans (inner_conj_symm y x)

/-- The isometric form of semilinear transport on bounded operators. -/
def antiTransport : (E →L[ℂ] D) ≃ₗᵢ⋆[ℂ] (E' →L[ℂ] D') where
  toLinearEquiv := e.toContinuousLinearEquiv.arrowCongrEquivₛₗ
    (σ₁₃ := starRingEnd ℂ) (σ₂₄ := starRingEnd ℂ) d.toContinuousLinearEquiv
  norm_map' t := by
    change ‖(d : D →L⋆[ℂ] D').comp (t.comp (e.symm : E' →L⋆[ℂ] E))‖ = ‖t‖
    rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

theorem antiTransport_apply (t : E →L[ℂ] D) (x : E') :
    antiTransport e d t x = d (t (e.symm x)) := rfl

@[simp] theorem antiTransport_map (t : E →L[ℂ] D) (x : E) :
    antiTransport e d t (e x) = d (t x) := by
  rw [antiTransport_apply, LinearIsometryEquiv.symm_apply_apply]

theorem antiTransport_symm :
    (antiTransport e d).symm = antiTransport e.symm d.symm := rfl

@[simp] theorem antiTransport_id :
    antiTransport e e (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℂ E' := by
  ext x
  exact e.apply_symm_apply x

theorem antiTransport_comp (k : F ≃ₗᵢ⋆[ℂ] F') (t : E →L[ℂ] D) (s : D →L[ℂ] F) :
    antiTransport e k (s.comp t) = (antiTransport d k s).comp (antiTransport e d t) := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [ContinuousLinearMap.comp_apply, antiTransport_map, antiTransport_map, antiTransport_map]
  rfl

theorem antiTransport_adjoint [CompleteSpace E] [CompleteSpace D]
    [CompleteSpace E'] [CompleteSpace D'] (t : E →L[ℂ] D) :
    antiTransport d e t.adjoint = (antiTransport e d t).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  obtain ⟨a, rfl⟩ := d.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [antiTransport_map, antiTransport_map, antiunitary_inner_map, antiunitary_inner_map,
    ContinuousLinearMap.adjoint_inner_right]

end HilbertSum
