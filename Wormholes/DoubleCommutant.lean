module
public import Wormholes.Cylinders

/-!
# The von Neumann completion 𝒞_BU^vN (§7.3)

For fixed B,C an operator in the left regular representation is a
family ℋ_{B ⊔ Ā} → ℋ_{C ⊔ Ā} indexed by A. The bound is uniform
in A as in (7.11). The right regular representation fixes the other
boundary. `InCommutant` tests commutation with left composition by
every bordism. `InBicommutant` tests commutation with the resulting
right families. Both tests include the uniform bound.

`inBicommutant_iff` proves that a uniformly bounded family belongs
to the double commutant precisely when it commutes with all right
Hilbert–Schmidt compositions. The approximation uses positive
cylinders, so no identity bordism at a nonempty object is needed.
-/
@[expose] public noncomputable section
open Filter Set
open scoped Topology
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C E : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- A candidate left multiplier, indexed by the incoming boundary. -/
abbrev LeftFamily (bordisms : TracePairingData reflection) (partitionFunction : PartitionFunction reflection)
    (B C : Obj) :=
  ∀ A, bordisms.HSHom partitionFunction A B →L[ℂ] bordisms.HSHom partitionFunction A C

/-- A candidate right multiplier, indexed by the outgoing boundary. -/
abbrev RightFamily (bordisms : TracePairingData reflection) (partitionFunction : PartitionFunction reflection)
    (A B : Obj) :=
  ∀ C, bordisms.HSHom partitionFunction B C →L[ℂ] bordisms.HSHom partitionFunction A C

variable {partitionFunction} in
def Commutes (leftFamily : bordisms.LeftFamily partitionFunction C E) (rightFamily :
    bordisms.RightFamily partitionFunction A B) : Prop :=
  ∀ x, leftFamily A (rightFamily C x) = rightFamily E (leftFamily B x)

def regularL (x : bordisms.HSHom partitionFunction B C) : bordisms.LeftFamily partitionFunction B C :=
  fun A => compose partitionFunction traceFolds A B C x

def regularR (x : bordisms.HSHom partitionFunction A B) : bordisms.RightFamily partitionFunction A B :=
  fun C => (compose partitionFunction traceFolds A B C).flip x

/-- The commutant of the left actions of bordisms. By linearity,
commuting with each bordism suffices for all finite linear combinations. -/
def InCommutant (rightFamily : bordisms.RightFamily partitionFunction A B) : Prop :=
  (∃ M : ℝ, ∀ C, ‖rightFamily C‖ ≤ M) ∧
  ∀ ⦃C E⦄ (f : bordisms.Hom C E), Commutes (regularL partitionFunction traceFolds (bordisms.ket
    partitionFunction f)) rightFamily

def InBicommutant (leftFamily : bordisms.LeftFamily partitionFunction C E) : Prop :=
  (∃ M : ℝ, ∀ A, ‖leftFamily A‖ ≤ M) ∧
  ∀ ⦃A B⦄ (rightFamily : bordisms.RightFamily partitionFunction A B), InCommutant partitionFunction traceFolds
    rightFamily → Commutes leftFamily rightFamily

def RightLinear (leftFamily : bordisms.LeftFamily partitionFunction C E) : Prop :=
  ∀ ⦃A B⦄ (f : bordisms.HSHom partitionFunction A B), Commutes leftFamily (regularR partitionFunction
    traceFolds f)

theorem regularR_inCommutant (f : bordisms.HSHom partitionFunction A B) : InCommutant partitionFunction
    traceFolds (regularR partitionFunction traceFolds f) := by
  refine ⟨⟨‖f‖, fun C => right_norm_le partitionFunction traceFolds C f⟩, ?_⟩
  intro C E g x
  exact (compose_assoc partitionFunction traceFolds (bordisms.ket partitionFunction g) x f).symm

theorem regularL_inBicommutant (g : bordisms.HSHom partitionFunction C E) : InBicommutant partitionFunction
    traceFolds (regularL partitionFunction traceFolds g) := by
  refine ⟨⟨‖g‖, fun A => left_norm_le partitionFunction traceFolds A g⟩, ?_⟩
  intro A B U hU x
  change compose partitionFunction traceFolds A C E g (U C x) = U E (compose partitionFunction traceFolds B
    C E g x)
  induction g using (bordisms.homKernel partitionFunction C E).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, smul_apply, hx]
  | hket g => exact hU.2 g x

theorem rightLinear_of_inBicommutant {leftFamily : bordisms.LeftFamily partitionFunction C E}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) :
    RightLinear partitionFunction traceFolds leftFamily :=
  fun _ _ f => hT.2 _ (regularR_inCommutant partitionFunction traceFolds f)

variable (cylinders : bordisms.CylinderSemigroup)

/-- Convergence in every coordinate of the simultaneous strong operator topology. -/
theorem regularL_approx {leftFamily : bordisms.LeftFamily partitionFunction C E}
    (hT : RightLinear partitionFunction traceFolds leftFamily)
    (A : Obj) (x : bordisms.HSHom partitionFunction A C) :
    Tendsto (fun t => regularL partitionFunction traceFolds (leftFamily C (bordisms.ket partitionFunction
      (cylinders.cyl C t))) A x)
      (𝓝[>] 0) (𝓝 (leftFamily A x)) := by
  apply ((leftFamily A).continuous.continuousAt.tendsto.comp
    (left_cylinder_strong partitionFunction traceFolds cylinders A C x)).congr'
  exact Eventually.of_forall fun t => hT x (bordisms.ket partitionFunction (cylinders.cyl C t))

include cylinders in
/-- A direct double commutant characterization in the regular representation. -/
theorem inBicommutant_iff {leftFamily : bordisms.LeftFamily partitionFunction C E} :
    InBicommutant partitionFunction traceFolds leftFamily ↔ (∃ M : ℝ, ∀ A, ‖leftFamily A‖ ≤ M) ∧
      RightLinear partitionFunction traceFolds leftFamily := by
  refine ⟨fun h => ⟨h.1, rightLinear_of_inBicommutant partitionFunction traceFolds h⟩, ?_⟩
  rintro ⟨hbound, hT⟩
  refine ⟨hbound, ?_⟩
  intro A B U hU x
  apply tendsto_nhds_unique (regularL_approx partitionFunction traceFolds cylinders hT A (U C x))
  apply ((U E).continuous.continuousAt.tendsto.comp
    (regularL_approx partitionFunction traceFolds cylinders hT B x)).congr'
  exact Eventually.of_forall fun t =>
    ((regularL_inBicommutant partitionFunction traceFolds (leftFamily C (bordisms.ket partitionFunction
      (cylinders.cyl C t)))).2 U hU x).symm

include cylinders in
/-- There is no further null ideal after passing to separated hom spaces. -/
theorem regularL_injective :
    Function.Injective (regularL (bordisms := bordisms) (B := B) (C := C) partitionFunction traceFolds) := by
  intro x y h
  exact left_faithful partitionFunction traceFolds cylinders (congrFun h B)

include cylinders in
theorem regularL_null_iff (c : bordisms.Hom B C →₀ ℂ) :
    (∀ A, regularL partitionFunction traceFolds ((bordisms.homKernel partitionFunction B C).embed c) A = 0) ↔
    (bordisms.homKernel partitionFunction B C).pairing c c = 0 := by
  rw [← PositiveKernel.embed_eq_zero_iff]
  constructor
  · intro h
    apply regularL_injective partitionFunction traceFolds cylinders
    funext A
    rw [h]
    simp [regularL]
  · intro h A
    simp [h, regularL]

end Wormholes.TracePairingData
