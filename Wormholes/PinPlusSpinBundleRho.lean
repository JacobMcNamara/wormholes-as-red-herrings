module

public import Wormholes.PinPlusSmoothRho
public import Wormholes.PinPlusSpinBundle
public import Wormholes.PinPlusNormal
public import Wormholes.PinPlusGauge

/-!
# The rotation on the stabilized spin bundle of the slice

In rank one, a unit section of the real orientation line specifies the orientation. The local
Clifford products define a continuous equivariant involution on the
stabilized spin bundle and are smooth in all local coordinates.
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
local notation "StabilizedSpace" => Stabilized V DetLine

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


/-- Local coordinates of a smooth unit section with transition det(gᵢⱼ).
We allow a real inner product space L for the coordinates. When
dim ℝ L = 1, this is a unit section of the real orientation line. -/
structure UnitDetSection (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (cocycle :
    Cocycle cover (V ≃ₗᵢ[ℝ] V))
    (DetLine : Type*) [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine] where
  coord : ChartIndex → M → DetLine
  unit : ∀ i x, x ∈ cover i → ‖coord i x‖ = 1
  smooth : ∀ i, ContMDiffOn smoothModel 𝓘(ℝ, DetLine) ∞ (coord i) (cover i)
  change : ∀ i j x, x ∈ cover i ∩ cover j →
    LinearMap.det (cocycle.transition i j x).toLinearMap • coord i x = coord j x

def UnitDetSection.opposite (unitDet : UnitDetSection smoothModel cocycle DetLine) :
    UnitDetSection smoothModel cocycle DetLine where
  coord i x := -unitDet.coord i x
  unit i x hx := (norm_neg _).trans (unitDet.unit i x hx)
  smooth i := contDiff_neg.contMDiff.comp_contMDiffOn (unitDet.smooth i)
  change i j x hx := by rw [smul_neg, unitDet.change i j x hx]

omit [FiniteDimensional ℝ V] in
theorem UnitDetSection.opposite_twice (unitDet : UnitDetSection smoothModel cocycle DetLine) :
    unitDet.opposite.opposite = unitDet := by
  simp [UnitDetSection.opposite]

variable [FiniteDimensional ℝ DetLine] (unitNormal : UnitNormal smoothModel cocycle) (unitDet :
  UnitDetSection smoothModel cocycle DetLine)

open scoped Classical

def localRho (i : ChartIndex) (x : M) : spinGroup (form StabilizedSpace) :=
  if h : x ∈ cover i then (stabilizedFrame (unitNormal.coord i x) (unitDet.coord i x)
    (unitNormal.unit i x h) (unitDet.unit i x h)).lift else 1

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ DetLine] in
theorem localRho_val (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    (localRho unitNormal unitDet i x).val = rho (unitNormal.coord i x) (unitDet.coord i x) := by
  rw [localRho, dite_eq_left hx]
  rfl

theorem localRho_smooth (i : ChartIndex) :
    ScalarSmoothOn smoothModel (fun x => (localRho unitNormal unitDet i x).val) (cover i) :=
  (rho_smooth (unitNormal.smooth i) (unitDet.smooth i)).congr fun x hx => localRho_val unitNormal unitDet i x hx

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ DetLine] in
theorem localRho_square (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    localRho unitNormal unitDet i x * localRho unitNormal unitDet i x = 1 := by
  rw [localRho, dite_eq_left hx]
  exact Frame.lift_mul_self _

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ DetLine] in
theorem localRho_both (i : ChartIndex) (x : M) (hx : x ∈ cover i) :
    localRho unitNormal.opposite unitDet.opposite i x = localRho unitNormal unitDet i x := by
  apply Subtype.ext
  rw [localRho_val _ _ i x hx, localRho_val _ _ i x hx]
  exact rho_neg_both _ _

namespace SpinAtlas

variable (spinAtlas : SpinAtlas smoothModel cocycle DetLine)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ DetLine] in
include spinAtlas in
theorem localRho_overlap (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    spinAtlas.lifts.transition i j x * localRho unitNormal unitDet i x =
      localRho unitNormal unitDet j x * spinAtlas.lifts.transition i j x := by
  have h : coversBlock (cocycle.transition i j x) (spinAtlas.lifts.transition i j x) := by
    rw [Cocycle.transition_eq cocycle i j x hx, Cocycle.transition_eq spinAtlas.lifts i j x hx]
    exact spinAtlas.projects i j x hx
  apply Subtype.ext
  change (spinAtlas.lifts.transition i j x).val * (localRho unitNormal unitDet i x).val =
    (localRho unitNormal unitDet j x).val * (spinAtlas.lifts.transition i j x).val
  rw [localRho_val _ _ i x hx.1, localRho_val _ _ j x hx.2]
  exact h.rho_overlap (unitNormal.change i j x hx) (unitDet.change i j x hx)

variable (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "spinCore" => spinAtlas.spinCore ho base hb
local notation "spinAction" => spinAtlas.lifts.act ho base hb spinAtlas.continuous

def bundleRho : (spinCore).TotalSpace → (spinCore).TotalSpace :=
  spinAtlas.lifts.gauge ho base hb spinAtlas.continuous (localRho unitNormal unitDet)

local notation "bundleRho" => spinAtlas.bundleRho unitNormal unitDet ho base hb

theorem bundleRho_act (q : (spinCore).TotalSpace) (k : spinGroup (form StabilizedSpace)) :
    bundleRho (spinAction q k) = spinAction (bundleRho q) k :=
  spinAtlas.lifts.gauge_act ho base hb spinAtlas.continuous _ q k

theorem bundleRho_continuous : Continuous (bundleRho) :=
  spinAtlas.lifts.continuous_gauge ho base hb spinAtlas.continuous _
    (fun i => spin_continuousOn (localRho_smooth unitNormal unitDet i))
      (spinAtlas.localRho_overlap unitNormal unitDet)

theorem bundleRho_local (i : ChartIndex) (q : (spinCore).TotalSpace) (h : q.proj ∈ cover i) :
    (spinCore).localTriv i (bundleRho q) = (q.proj, localRho unitNormal unitDet i q.proj * ((spinCore).localTriv i q).2) :=
  spinAtlas.lifts.localTriv_gauge ho base hb spinAtlas.continuous _ (spinAtlas.localRho_overlap unitNormal
    unitDet) i q h

theorem bundleRho_square (q : (spinCore).TotalSpace) : bundleRho (bundleRho q) = q :=
  spinAtlas.lifts.gauge_twice ho base hb spinAtlas.continuous _ _ (localRho_square unitNormal unitDet) q

theorem bundleRho_both_eq_id (q : (spinCore).TotalSpace) : spinAtlas.bundleRho unitNormal.opposite unitDet.opposite
    ho base hb (bundleRho q) = q := by
  refine spinAtlas.lifts.gauge_twice ho base hb spinAtlas.continuous (localRho unitNormal unitDet)
    (localRho unitNormal.opposite unitDet.opposite) ?_ q
  intro i x hx
  rw [localRho_both _ _ i x hx, localRho_square unitNormal unitDet i x hx]

end SpinAtlas

end Wormholes.PinPlus
