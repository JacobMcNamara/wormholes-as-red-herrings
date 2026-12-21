module
public import Wormholes.SpatialAction
public import Wormholes.DoubleCommutant

/-!
# Morphisms from ∅ in the baby universe category

At the von Neumann completion of §7.3, application to |∅⟩
identifies Hom(∅,B) with ℋ_B. We work first in the regular
representation. Equation (8.16) expresses this identification
in 𝒞_BU after splitting projectors and taking direct sums.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData.SpatialData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {B : Obj}
  (spatial : bordisms.SpatialData) (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds)

/-- The ket |∅⟩ of the empty manifold, the Hartle–Hawking
no-boundary wavefunction of §5.2, here in Hom^HS(∅,∅). -/
def emptyKet : bordisms.HSHom partitionFunction spatial.empty spatial.empty := bordisms.ket partitionFunction
    (spatial.closed.symm 1)

theorem emptyKet_norm : ‖spatial.emptyKet partitionFunction‖ = 1 := by
  have he : inner ℂ (spatial.emptyKet partitionFunction) (spatial.emptyKet partitionFunction) = 1 := by
    rw [emptyKet, bordisms.overlap, spatial.closed_gram]
    simp [map_star]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), he]
  simp

/-- Every closed bordism state is a scalar multiple of the empty ket. -/
theorem ket_closed_eq (f : bordisms.Hom spatial.empty spatial.empty) :
    bordisms.ket partitionFunction f = partitionFunction.ζ (spatial.closed f) • spatial.emptyKet
      partitionFunction := by
  apply (bordisms.homKernel partitionFunction spatial.empty spatial.empty).ext_of_inner_ket
  intro g
  change inner ℂ (bordisms.ket partitionFunction g) (bordisms.ket partitionFunction f) =
    inner ℂ (bordisms.ket partitionFunction g) (partitionFunction.ζ (spatial.closed f) • bordisms.ket
      partitionFunction (spatial.closed.symm 1))
  rw [inner_smul_right, bordisms.overlap, bordisms.overlap, spatial.closed_gram, spatial.closed_gram]
  simp [mul_comm]

theorem emptyKet_spans (x : bordisms.HSHom partitionFunction spatial.empty spatial.empty) :
    x = inner ℂ (spatial.emptyKet partitionFunction) x • spatial.emptyKet partitionFunction := by
  induction x using (bordisms.homKernel partitionFunction spatial.empty spatial.empty).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy =>
    rw [inner_add_right, add_smul, ← hx, ← hy]
  | hsmul a x hx =>
    rw [inner_smul_right, mul_smul, ← hx]
  | hket i =>
    change bordisms.ket partitionFunction i = inner ℂ (spatial.emptyKet partitionFunction)
      (bordisms.ket partitionFunction i) • spatial.emptyKet partitionFunction
    rw [spatial.ket_closed_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, spatial.emptyKet_norm]
    simp

/-- The family T ∶ ∅ → B in (7.23) is left multiplication by
the single state T_∅ |∅⟩, for every auxiliary spatial manifold A. -/
theorem from_unit_eq_regular {leftFamily : bordisms.LeftFamily partitionFunction spatial.empty B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) :
    leftFamily = regularL partitionFunction traceFolds (leftFamily spatial.empty (spatial.emptyKet
      partitionFunction)) := by
  funext A
  ext x
  have he := rightLinear_of_inBicommutant partitionFunction traceFolds hT x (spatial.emptyKet partitionFunction)
  change leftFamily A (compose partitionFunction traceFolds A spatial.empty spatial.empty (spatial.emptyKet
    partitionFunction) x) =
    compose partitionFunction traceFolds A spatial.empty B (leftFamily spatial.empty (spatial.emptyKet
      partitionFunction)) x at he
  rw [emptyKet, spatial.unit_left] at he
  exact he

/-- Arrow recovery is a bijection. The inverse sends a vector to left
multiplication by that vector. -/
def fromUnitEquiv (B : Obj) :
    {leftFamily : bordisms.LeftFamily partitionFunction spatial.empty B // InBicommutant partitionFunction
      traceFolds leftFamily} ≃ bordisms.HSHom partitionFunction spatial.empty B where
  toFun leftFamily := leftFamily.val spatial.empty (spatial.emptyKet partitionFunction)
  invFun x := ⟨regularL partitionFunction traceFolds x, regularL_inBicommutant partitionFunction traceFolds x⟩
  left_inv leftFamily := Subtype.ext (spatial.from_unit_eq_regular partitionFunction traceFolds
    leftFamily.property).symm
  right_inv x := spatial.unit_right partitionFunction traceFolds x

/-- The corresponding identification with the original filling completion. -/
def fromUnitStates (B : Obj) :
    {leftFamily : bordisms.LeftFamily partitionFunction spatial.empty B // InBicommutant partitionFunction
      traceFolds leftFamily} ≃ (partitionFunction.kernel B).Hilbert :=
  (spatial.fromUnitEquiv partitionFunction traceFolds B).trans (spatial.preparationUnitary partitionFunction
    B).toEquiv

@[simp] theorem fromUnitStates_regular (f : bordisms.Hom spatial.empty B) :
    spatial.fromUnitStates partitionFunction traceFolds B ⟨regularL partitionFunction traceFolds
      (bordisms.ket partitionFunction f), regularL_inBicommutant partitionFunction traceFolds _⟩ =
      (partitionFunction.kernel B).ket (spatial.prepare B f) := by
  change spatial.preparationUnitary partitionFunction B
    (compose partitionFunction traceFolds spatial.empty spatial.empty B (bordisms.ket partitionFunction f)
      (bordisms.ket partitionFunction (spatial.closed.symm 1))) = _
  rw [spatial.unit_right, spatial.preparationUnitary_ket]

/-- The operator norm of a morphism out of ∅ is attained on |∅⟩.
This avoids making a choice of norm on a dependent product. -/
theorem from_unit_bound_iff {leftFamily : bordisms.LeftFamily partitionFunction spatial.empty B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily)
    (m : ℝ) :
    (∀ A, ‖leftFamily A‖ ≤ m) ↔ ‖leftFamily spatial.empty (spatial.emptyKet partitionFunction)‖ ≤ m := by
  constructor
  · intro h
    have hi := (leftFamily spatial.empty).le_opNorm (spatial.emptyKet partitionFunction)
    rw [spatial.emptyKet_norm, mul_one] at hi
    exact hi.trans (h spatial.empty)
  · intro h A
    rw [spatial.from_unit_eq_regular partitionFunction traceFolds hT]
    exact (left_norm_le partitionFunction traceFolds A _).trans h

/-- Simplicity of the empty object at the double commutant stage. -/
theorem unit_endomorphism_scalar {leftFamily : bordisms.LeftFamily partitionFunction spatial.empty spatial.empty}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) :
    ∃! z : ℂ, ∀ A, leftFamily A = z • ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction A
      spatial.empty) := by
  let z := inner ℂ (spatial.emptyKet partitionFunction) (leftFamily spatial.empty (spatial.emptyKet
    partitionFunction))
  have he : ∀ A, leftFamily A = z • ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction A
    spatial.empty) := by
    intro A
    ext x
    rw [spatial.from_unit_eq_regular partitionFunction traceFolds hT]
    change compose partitionFunction traceFolds A spatial.empty spatial.empty (leftFamily spatial.empty
      (spatial.emptyKet partitionFunction)) x = z • x
    rw [spatial.emptyKet_spans partitionFunction (leftFamily spatial.empty (spatial.emptyKet
      partitionFunction)), map_smul, smul_apply]
    exact congrArg (z • ·) (spatial.unit_left partitionFunction traceFolds x)
  refine ⟨z, he, ?_⟩
  intro w hw
  have hv : spatial.emptyKet partitionFunction ≠ 0 := norm_ne_zero_iff.mp (by rw [spatial.emptyKet_norm]; norm_num)
  apply smul_left_injective ℂ hv
  exact congrArg (fun F : bordisms.HSHom partitionFunction spatial.empty spatial.empty →L[ℂ] bordisms.HSHom
    partitionFunction spatial.empty spatial.empty =>
    F (spatial.emptyKet partitionFunction)) ((hw spatial.empty).symm.trans (he spatial.empty))

end Wormholes.TracePairingData.SpatialData
