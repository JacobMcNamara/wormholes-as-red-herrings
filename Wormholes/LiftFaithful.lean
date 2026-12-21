module

public import Wormholes.MultiplierLift
public import Wormholes.ActionFaithful
public import Wormholes.UnitArrows

/-!
# Faithfulness of the action of 𝒞_BU^vN on the QFT Hilbert spaces

On the closed span of manifold states, identified with ℋ_B, the
action of T ∶ B → C agrees with T_∅ in (7.23). Applying morphisms
∅ → B to 1 ∈ ℋ̃_∅ gives exactly this subspace. Identifying it
with all the G-invariant states is the further assertion of
Theorem 1.1(c).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution spatial partitionFunction cylinders} {A B C : Obj}
  {traceFolds : bordisms.TraceFolds} (K : ∀ A B, evolution.HomKetData A B)

/-- Equality on ℋ̃_B detects equality of the entire families in (7.23). -/
theorem lift_eq_iff {leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hU : InBicommutant partitionFunction
      traceFolds leftFamily₂) :
    lift K hT = lift K hU ↔ leftFamily₁ = leftFamily₂ := by
  constructor
  · intro h
    funext A
    apply ContinuousLinearMap.ext
    intro t
    apply (K A C).action_injective
    apply ContinuousLinearMap.ext
    intro x
    rw [← lift_action K hT, ← lift_action K hU, h]
  · rintro rfl
    rfl

/-- The lift is injective on the subtype of double-commutant arrows. -/
theorem lift_injective : Function.Injective
    (fun T : {T : bordisms.LeftFamily partitionFunction B C // InBicommutant partitionFunction traceFolds T} =>
      lift K T.property) := by
  intro T U h
  exact Subtype.ext ((lift_eq_iff K T.property U.property).mp h)

/-- For t ∈ Hom^HS(∅, B), the vector t̂(1) is the image of the
corresponding state under the canonical isometry ℋ_B → ℋ̃_B. -/
theorem action_one (t : bordisms.HSHom partitionFunction spatial.empty B) :
    (K spatial.empty B).action t evolution.one =
      evolution.inclusion B (spatial.preparationUnitary partitionFunction B t) := by
  induction t using (bordisms.homKernel partitionFunction spatial.empty B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, smul_apply, hx]
  | hket f => simp [prepare]

/-- The inclusions of ℋ_B and ℋ_C intertwine T_∅ with T̂. -/
theorem lift_inclusion {leftFamily₁ : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁)
    (x : (partitionFunction.kernel B).Hilbert) :
    lift K hT (evolution.inclusion B x) = evolution.inclusion C
      (spatial.preparationUnitary partitionFunction C (leftFamily₁ spatial.empty ((spatial.preparationUnitary
        partitionFunction B).symm x))) := by
  have hx := action_one K ((spatial.preparationUnitary partitionFunction B).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at hx
  rw [← hx, lift_action, action_one]

/-- Evaluate the operator for T : ∅ ⟶ B at 1 ∈ ℂ by including
T|∅⟩ ∈ ℋ_B in ℋ̃_B. -/
theorem lift_one {leftFamily₁ : bordisms.LeftFamily partitionFunction spatial.empty B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) :
    lift K hT evolution.one =
      evolution.inclusion B (spatial.preparationUnitary partitionFunction B (leftFamily₁ spatial.empty
        (spatial.emptyKet partitionFunction))) := by
  have hv : (K spatial.empty spatial.empty).action (spatial.emptyKet partitionFunction) evolution.one =
    evolution.one := by
    simp [SpatialData.emptyKet, evolution.scalar]
  rw [← hv, lift_action, action_one]

/-- The closed span of prepared states consists precisely of the
vectors T̂(1) for morphisms T : ∅ ⟶ B in the von Neumann category. -/
theorem range_lift_one_eq_preparedSubspace :
    Set.range (fun T : {T : bordisms.LeftFamily partitionFunction spatial.empty B // InBicommutant
      partitionFunction traceFolds T} =>
      lift K T.property evolution.one) = (preparedSubspace (evolution.prepare B) :
        Set (evolution.stateSpace B)) := by
  rw [← evolution.inclusion_range]
  ext x
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨spatial.preparationUnitary partitionFunction B (T.val spatial.empty (spatial.emptyKet
      partitionFunction)),
      (lift_one K T.property).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨T, hT⟩ := (spatial.fromUnitStates partitionFunction traceFolds B).surjective y
    refine ⟨T, ?_⟩
    change lift K T.property evolution.one = evolution.inclusion B y
    rw [lift_one]
    exact congrArg (evolution.inclusion B) hT

end Wormholes.TracePairingData.EuclideanEvolution
