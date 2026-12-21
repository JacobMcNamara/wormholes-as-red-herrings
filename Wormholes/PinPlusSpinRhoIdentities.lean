module

public import Wormholes.PinPlusSpinBundleRho

/-!
# The identity and the twist on frames of the stabilized spin bundle

The composition reversing the determinant axis alone on the second pass
is the central action of minus one. Reversing both axes was computed
in `SpinAtlas.bundleRho_both_eq_id`.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


namespace SpinAtlas

variable [FiniteDimensional ℝ DetLine]
  (spinAtlas : SpinAtlas smoothModel cocycle DetLine) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex)
    (hb : ∀ x, x ∈ cover (base x))
  (unitNormal : UnitNormal smoothModel cocycle) (unitDet : UnitDetSection smoothModel cocycle DetLine)

local notation "spinCore" => spinAtlas.spinCore ho base hb
local notation "spinAction" => spinAtlas.lifts.act ho base hb spinAtlas.continuous
local notation "bundleRho" => spinAtlas.bundleRho unitNormal unitDet ho base hb

theorem bundleRho_both : spinAtlas.bundleRho unitNormal.opposite unitDet.opposite ho base hb = bundleRho := by
  funext q
  have h := spinAtlas.bundleRho_both_eq_id unitNormal unitDet ho base hb (bundleRho q)
  rwa [bundleRho_square] at h

theorem bundleRho_one : spinAtlas.bundleRho unitNormal.opposite unitDet ho base hb =
    spinAtlas.bundleRho unitNormal unitDet.opposite ho base hb := by
  have h := spinAtlas.bundleRho_both ho base hb unitNormal unitDet.opposite
  rwa [UnitDetSection.opposite_twice] at h

variable [Nontrivial V] (unitVector : DetLine) (hd : ‖unitVector‖ = 1)
local notation "z" => pinToSpin V unitVector hd (pinDeck V)

theorem bundleRho_orientation (q : (spinCore).TotalSpace) :
    spinAtlas.bundleRho unitNormal unitDet.opposite ho base hb q = spinAction (bundleRho q) (z) := by
  obtain ⟨x, g⟩ := q
  change spinGroup (form (Stabilized V DetLine)) at g
  let i := base x
  refine congrArg (fun w : spinGroup (form (Stabilized V DetLine)) => (⟨x, w⟩ : (spinCore).TotalSpace))
    (show localRho unitNormal unitDet.opposite i x * g = localRho unitNormal unitDet i x * g * (z) from ?_)
  apply Subtype.ext
  change (localRho unitNormal unitDet.opposite i x).val * g.val =
    (localRho unitNormal unitDet i x).val * g.val * (z).val
  rw [localRho_val _ _ i x (hb x), localRho_val _ _ i x (hb x),
    pinToSpin_deck, mul_neg_one]
  change rho _ (-unitDet.coord i x) * g.val = _
  rw [rho_neg_det, neg_mul]

theorem bundleRho_conjugate_eq_deck (q : (spinCore).TotalSpace) :
    spinAtlas.bundleRho unitNormal unitDet.opposite ho base hb (bundleRho q) = spinAction q (z) := by
  rw [spinAtlas.bundleRho_orientation ho base hb unitNormal unitDet unitVector hd, bundleRho_square]

theorem bundleRho_normal_eq_deck (q : (spinCore).TotalSpace) :
    spinAtlas.bundleRho unitNormal.opposite unitDet ho base hb (bundleRho q) = spinAction q (z) := by
  rw [bundleRho_one, spinAtlas.bundleRho_conjugate_eq_deck ho base hb unitNormal unitDet unitVector hd]

include hd in
theorem bundleRho_conjugate_ne_id (q : (spinCore).TotalSpace) :
    spinAtlas.bundleRho unitNormal unitDet.opposite ho base hb (bundleRho q) ≠ q := by
  rw [spinAtlas.bundleRho_conjugate_eq_deck ho base hb unitNormal unitDet unitVector hd]
  intro he
  have hz : (z) = 1 := (spinAtlas.lifts.existsUnique_act ho base hb spinAtlas.continuous q q rfl).unique he
    (spinAtlas.lifts.act_one ho base hb spinAtlas.continuous q)
  exact pinDeck_ne_one (pinToSpin_injective unitVector hd (hz.trans (map_one _).symm))

end SpinAtlas

end Wormholes.PinPlus
