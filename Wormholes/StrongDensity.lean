module

public import Wormholes.DoubleCommutant

/-!
# Strong density of finite linear combinations of bordisms

For a morphism T ∶ B → C in (7.23), test strong convergence on
each f ∈ 𝒞_BU^HS(A → B), for every auxiliary manifold A. In this
topology the operators given by finite linear combinations of
bordisms are dense in the double commutant. The converse uses
a uniform bound on ‖T_A‖ over A. Membership in the closure in
the product topology alone gives no such bound in the proof.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C E : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- Coordinates for the simultaneous strong operator topology: one output
vector for each vector in each incoming-boundary Hilbert space. -/
abbrev LeftStrongCoordinates (bordisms : TracePairingData reflection) (partitionFunction :
    PartitionFunction reflection) (B C : Obj) :=
  ∀ a : Σ A : Obj, bordisms.HSHom partitionFunction A B, bordisms.HSHom partitionFunction a.1 C

/-- Evaluation of a left family in all strong coordinates simultaneously. -/
def leftStrongCoordinates (leftFamily : bordisms.LeftFamily partitionFunction B C) :
    bordisms.LeftStrongCoordinates partitionFunction B C :=
  fun a => leftFamily a.1 a.2

/-- The simultaneous strong coordinates distinguish left families. -/
theorem leftStrongCoordinates_injective :
    Function.Injective (leftStrongCoordinates (bordisms := bordisms) (B := B) (C := C) partitionFunction) := by
  intro T U h
  funext A
  ext x
  exact congrFun h ⟨A, x⟩

/-- Strong coordinates of regular left multiplication depend continuously
on the completed arrow used as multiplier. -/
theorem continuous_leftStrongCoordinates_regularL :
    Continuous (fun x : bordisms.HSHom partitionFunction B C => leftStrongCoordinates partitionFunction
      (regularL partitionFunction traceFolds x)) := by
  apply continuous_pi
  intro a
  exact ((compose partitionFunction traceFolds a.1 B C).flip a.2).continuous

/-- The action by left composition of finite linear combinations of
bordisms, evaluated on all vectors. -/
def finiteRegularLCoordinates : Set (bordisms.LeftStrongCoordinates partitionFunction B C) :=
  Set.range (fun c : bordisms.Hom B C →₀ ℂ =>
    leftStrongCoordinates partitionFunction (regularL partitionFunction traceFolds ((bordisms.homKernel
      partitionFunction B C).embed c)))

/-- Every completed-arrow multiplier is a simultaneous strong limit of
finite-superposition multipliers. -/
theorem regularL_mem_closure_finiteCoordinates (x : bordisms.HSHom partitionFunction B C) :
    leftStrongCoordinates partitionFunction (regularL partitionFunction traceFolds x) ∈
      closure (finiteRegularLCoordinates (B := B) (C := C) partitionFunction traceFolds) := by
  have hdense : DenseRange (bordisms.homKernel partitionFunction B C).embed := by
    change Dense (↑(LinearMap.range (bordisms.homKernel partitionFunction B C).embed) :
      Set (bordisms.HSHom partitionFunction B C))
    rw [(bordisms.homKernel partitionFunction B C).range_embed]
    exact (bordisms.homKernel partitionFunction B C).dense_span_ket
  apply (continuous_leftStrongCoordinates_regularL partitionFunction
    traceFolds).continuousAt.continuousWithinAt.mem_closure
    (hdense x)
  rintro y ⟨c, rfl⟩
  exact ⟨c, rfl⟩

variable (cylinders : bordisms.CylinderSemigroup)

/-- For T commuting with right multiplication, left multiplication
by T_B |C_B(t)⟩ tends strongly to T as t ↓ 0, for all A simultaneously. -/
theorem tendsto_leftStrongCoordinates_regularL {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hT : RightLinear partitionFunction traceFolds leftFamily) :
    Tendsto (fun t => leftStrongCoordinates partitionFunction
      (regularL partitionFunction traceFolds (leftFamily B (bordisms.ket partitionFunction (cylinders.cyl B
        t)))))
      (𝓝[>] 0) (𝓝 (leftStrongCoordinates partitionFunction leftFamily)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  exact regularL_approx partitionFunction traceFolds cylinders hT a.1 a.2

include cylinders in
/-- The double commutant is in the simultaneous strong closure of finite
superpositions. This is closure in the full product of vector coordinates,
not just separate approximation assertions with different multipliers. -/
theorem inBicommutant_mem_closure_finiteCoordinates {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) :
    leftStrongCoordinates partitionFunction leftFamily ∈
      closure (finiteRegularLCoordinates (B := B) (C := C) partitionFunction traceFolds) := by
  apply isClosed_closure.mem_of_tendsto
    (tendsto_leftStrongCoordinates_regularL partitionFunction traceFolds cylinders
      (rightLinear_of_inBicommutant partitionFunction traceFolds hT))
  exact Eventually.of_forall fun t =>
    regularL_mem_closure_finiteCoordinates partitionFunction traceFolds (leftFamily B (bordisms.ket
      partitionFunction (cylinders.cyl B t)))

/-- The simultaneous strong closure satisfies every commutation equation
with a right family in the prime commutant. Uniform boundedness of the
candidate, stated separately, then gives membership in the double commutant. -/
theorem inBicommutant_of_mem_closure_finiteCoordinates {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hbound : ∃ M : ℝ, ∀ A, ‖leftFamily A‖ ≤ M)
    (hclosure : leftStrongCoordinates partitionFunction leftFamily ∈
      closure (finiteRegularLCoordinates (B := B) (C := C) partitionFunction traceFolds)) :
    InBicommutant partitionFunction traceFolds leftFamily := by
  refine ⟨hbound, ?_⟩
  intro A E U hU x
  have hclosed : IsClosed
      {q : bordisms.LeftStrongCoordinates partitionFunction B C |
        q ⟨A, U B x⟩ = U C (q ⟨E, x⟩)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hsubset : finiteRegularLCoordinates (B := B) (C := C) partitionFunction traceFolds ⊆
      {q : bordisms.LeftStrongCoordinates partitionFunction B C |
        q ⟨A, U B x⟩ = U C (q ⟨E, x⟩)} := by
    rintro q ⟨c, rfl⟩
    exact (regularL_inBicommutant partitionFunction traceFolds ((bordisms.homKernel partitionFunction B
      C).embed c)).2 U hU x
  exact (closure_minimal hsubset hclosed) hclosure

include cylinders in
/-- A family belongs to the double commutant precisely when it lies
in this strong closure and is bounded uniformly in A. -/
theorem inBicommutant_iff_bounded_mem_closure_finiteCoordinates
    {leftFamily : bordisms.LeftFamily partitionFunction B C} :
    InBicommutant partitionFunction traceFolds leftFamily ↔
      (∃ M : ℝ, ∀ A, ‖leftFamily A‖ ≤ M) ∧
      leftStrongCoordinates partitionFunction leftFamily ∈
        closure (finiteRegularLCoordinates (B := B) (C := C) partitionFunction traceFolds) := by
  refine ⟨fun hT => ⟨hT.1, inBicommutant_mem_closure_finiteCoordinates partitionFunction traceFolds cylinders
    hT⟩, ?_⟩
  rintro ⟨hbound, hclosure⟩
  exact inBicommutant_of_mem_closure_finiteCoordinates partitionFunction traceFolds hbound hclosure

end Wormholes.TracePairingData
