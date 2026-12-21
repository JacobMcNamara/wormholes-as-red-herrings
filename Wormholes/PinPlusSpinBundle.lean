module

public import Wormholes.PinPlusFrameBundle
public import Wormholes.PinPlusBundleMap

/-!
# The spin bundle of a stabilized atlas

The topology on the spin group is induced by the real linear coordinates
of the Clifford algebra. In these coordinates the stabilized homomorphism
is the restriction of a linear map. Smooth transitions therefore give a
topological bundle with its principal right action.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra
open scoped Manifold ContDiff

local notation "C[" Y "]" => CliffordAlgebra (form Y)

scoped instance spinTopology (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : TopologicalSpace (spinGroup (form V)) :=
  TopologicalSpace.induced
    (fun (x : spinGroup (form V)) (ℓ : C[V] →ₗ[ℝ] ℝ) => ℓ x.val) inferInstance

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L]

theorem spin_continuous_iff {X : Type*} [TopologicalSpace X] (f : X → spinGroup (form V)) :
    Continuous f ↔ ∀ ℓ : C[V] →ₗ[ℝ] ℝ, Continuous (fun x => ℓ (f x).val) :=
  continuous_induced_rng.trans continuous_pi_iff

scoped instance spinT2 : T2Space (spinGroup (form V)) := by
  apply T2Space.of_injective_continuous
    (f := fun (x : spinGroup (form V)) (ℓ : C[V] →ₗ[ℝ] ℝ) => ℓ x.val)
  · intro x y h
    have := clifford_finite V
    apply Subtype.ext
    apply (Module.finBasis ℝ C[V]).eval_injective
    exact LinearMap.ext (fun ℓ => congrFun h ℓ)
  · exact continuous_induced_dom

scoped instance spinTopologicalGroup : IsTopologicalGroup (spinGroup (form V)) where
  continuous_mul := by
    have := clifford_finite V
    apply (spin_continuous_iff _).mpr
    exact scalarContinuous_bilinear
      (u := fun x : spinGroup (form V) × spinGroup (form V) => x.1.val)
      (v := fun x => x.2.val) ((spin_continuous_iff _).mp continuous_fst)
      ((spin_continuous_iff _).mp continuous_snd) (LinearMap.mul ℝ C[V])
  continuous_inv := by
    apply (spin_continuous_iff _).mpr
    exact fun ℓ => (spin_continuous_iff (id : spinGroup (form V) → spinGroup (form V))).mp
      continuous_id (ℓ.comp (reverse.comp involute.toLinearMap))

theorem pinToSpin_continuous (unitVector : L) (hd : ‖unitVector‖ = 1) :
    Continuous (pinToSpin V unitVector hd) := by
  apply (spin_continuous_iff _).mpr
  exact fun ℓ => (pinPlus_continuous_iff (id : pinPlus V → pinPlus V)).mp
    continuous_id (ℓ.comp (stabilize V unitVector hd).toLinearMap)

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

theorem spin_continuousOn {u : M → spinGroup (form V)}
    (hu : ScalarSmoothOn smoothModel (fun x => (u x).val) s) : ContinuousOn u s := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (spin_continuous_iff _).mpr
  exact fun ℓ => continuousOn_iff_continuous_domRestrict.mp (hu ℓ).continuousOn

namespace SpinAtlas

variable {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (spinAtlas : SpinAtlas smoothModel cocycle L)

theorem continuous (i j : ChartIndex) : ContinuousOn (spinAtlas.lifts.transition i j) (cover i ∩ cover j) :=
  spin_continuousOn (spinAtlas.smooth i j)

abbrev spinCore (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x)) :
    FiberBundleCore ChartIndex M (spinGroup (form (Stabilized V L))) :=
  spinAtlas.lifts.core ho base hb spinAtlas.continuous

end SpinAtlas

end Wormholes.PinPlus
