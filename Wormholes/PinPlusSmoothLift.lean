module

public import Wormholes.PinPlusSmooth
public import Wormholes.PinPlusRetraction
public import Wormholes.PinPlusTransitions
public import Wormholes.PinPlusFinite

/-!
# Smoothness of the Pin⁺ lift and its inverse on the pullback

The inverse is the restriction of a linear map between the ambient
Clifford algebras. Smoothness of recovered transition functions
therefore follows from the stabilized spin transitions alone.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L

variable (unitVector : L) (hd : ‖unitVector‖ = 1)

theorem stabilize_smooth_iff (u : M → C[V]) :
    ScalarSmoothOn smoothModel (fun x => stabilize V unitVector hd (u x)) s ↔ ScalarSmoothOn smoothModel u
      s := by
  constructor
  · intro hu
    refine (hu.linear (unstabilize V unitVector hd)).congr ?_
    exact fun x _ => (unstabilize_stabilize V unitVector hd (u x)).symm
  · exact fun hu => hu.linear (stabilize V unitVector hd).toLinearMap

theorem pinToSpin_smooth_iff (u : M → pinPlus V) :
    ScalarSmoothOn smoothModel (fun x => (pinToSpin V unitVector hd (u x)).val) s ↔
      ScalarSmoothOn smoothModel (fun x => (u x).val) s :=
  stabilize_smooth_iff unitVector hd (fun x => (u x).val)

theorem recoverPin_smooth_on {u : M → pinPlus V} {v : M → spinGroup (form StabilizedSpace)}
    (he : ∀ x ∈ s, pinToSpin V unitVector hd (u x) = v x)
    (hv : ScalarSmoothOn smoothModel (fun x => (v x).val) s) :
    ScalarSmoothOn smoothModel (fun x => (u x).val) s :=
  (pinToSpin_smooth_iff unitVector hd u).mp (hv.congr fun x hx => congrArg Subtype.val (he x hx))

theorem clifford_mul_smooth [FiniteDimensional ℝ V] {u v : M → C[V]}
    (hu : ScalarSmoothOn smoothModel u s) (hv : ScalarSmoothOn smoothModel v s) :
    ScalarSmoothOn smoothModel (fun x => u x * v x) s := by
  have := clifford_finite V
  exact hu.bilinear hv (LinearMap.mul ℝ C[V])

theorem pin_mul_smooth [FiniteDimensional ℝ V] {u v : M → pinPlus V}
    (hu : ScalarSmoothOn smoothModel (fun x => (u x).val) s)
    (hv : ScalarSmoothOn smoothModel (fun x => (v x).val) s) :
    ScalarSmoothOn smoothModel (fun x => (u x * v x).val) s := clifford_mul_smooth hu hv

theorem pin_inv_smooth {u : M → pinPlus V} (hu : ScalarSmoothOn smoothModel (fun x => (u x).val) s) :
    ScalarSmoothOn smoothModel (fun x => ((u x)⁻¹).val) s :=
  hu.linear reverse

end Wormholes.PinPlus
