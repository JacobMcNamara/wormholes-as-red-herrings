module

public import Wormholes.PinCRotationEndpoint
public import Wormholes.PinCHermitianStructure
public import Wormholes.PinPlusGermUnique

/-!
# Identifying the twist by rotations of the frame and the complex determinant line

The projected germ is the identity. Its lift is detected on the
central slice by path endpoints. No plane field on the base is used.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle₁ : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


variable [Nontrivial V] (cocycle₂ : Cocycle cover (pinC V))
variable (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle₂.transition i j) (cover i ∩ cover j))

variable (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (cocycle₂.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (cocycle₂.map (frame V)))

local notation "bundleCore" => cocycle₂.core ho base hb hc
local notation "bundleAction" => cocycle₂.act ho base hb hc
local notation "π" => bundleProject cocycle₂ ho base hb hc


open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

local notation "δ" => deckGerm cocycle₂ ho base hb hc

open CategoryTheory

local notation "X" => orientedCover cocycle₂ ho base hb hc unitVector unitDet unitNormal
local notation "R" => Cocycle.act (cocycle₂.map (project V)) ho base hb (project_transition_continuous
  cocycle₂ hc)

theorem eq_interchange_iff_actionOnZeroSlice (g : (X) ⟶ (X)) :
    g = OrientedCoverWithNormal.interchange (X) ↔ g.germ.down = Arrow.refl _ ∧
      ∀ p : (bundleCore).TotalSpace, actionOnZeroSlice g.germ.top p = bundleAction p (deck V) := by
  refine (OrientedCoverWithNormal.Change.eq_iff (f := g) (g := OrientedCoverWithNormal.interchange (X))).trans ?_
  refine and_congr Iff.rfl ?_
  change g.germ.top.onSlice = (δ).onSlice ↔ _
  constructor
  · intro h p
    apply (zeroHomeomorph _).injective
    exact (actionOnZeroSlice_apply g.germ.top p).trans
      ((DFunLike.congr_fun h (zeroHomeomorph _ p)).trans (deckGerm_onSlice cocycle₂ ho base hb hc p))
  · intro h
    apply Homeomorph.ext
    intro x
    obtain ⟨p, rfl⟩ := (zeroHomeomorph (bundleCore).TotalSpace).surjective x
    exact (actionOnZeroSlice_apply g.germ.top p).symm.trans
      ((congrArg (zeroHomeomorph _) (h p)).trans (deckGerm_onSlice cocycle₂ ho base hb hc p).symm)


def IsFrameRotation (g : (X) ⟶ (X)) : Prop :=
  g.germ.down = Arrow.refl _ ∧
  ∀ p : (bundleCore).TotalSpace, ∃ v w : V, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ v w = 0 ∧
    RotationEndpoint (π) p (fun t => R (π p) (planeRotation v w t, 1))
      (actionOnZeroSlice g.germ.top p)

def IsDetLineRotation (g : (X) ⟶ (X)) : Prop :=
  g.germ.down = Arrow.refl _ ∧
  ∀ p : (bundleCore).TotalSpace, RotationEndpoint (π) p (fun t => R (π p) (1, Circle.exp t))
    (actionOnZeroSlice g.germ.top p)

theorem interchange_of_frameRotation (g : (X) ⟶ (X)) (hg : IsFrameRotation cocycle₂ ho base hb hc unitVector
    unitDet unitNormal g) :
    g = OrientedCoverWithNormal.interchange (X) := by
  refine (eq_interchange_iff_actionOnZeroSlice cocycle₂ ho base hb hc unitVector unitDet unitNormal g).mpr
    ⟨hg.1, fun p => ?_⟩
  obtain ⟨v, w, hv, hw, hvw, hp⟩ := hg.2 p
  exact (frame_endpoint cocycle₂ ho base hb hc v w hv hw hvw p _).mp hp

theorem frameRotation_iff (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    (g : (X) ⟶ (X)) :
    IsFrameRotation cocycle₂ ho base hb hc unitVector unitDet unitNormal g ↔ g =
      OrientedCoverWithNormal.interchange (X) := by
  refine ⟨interchange_of_frameRotation cocycle₂ ho base hb hc unitVector unitDet unitNormal g, fun he => ?_⟩
  obtain ⟨h₁, h₂⟩ := (eq_interchange_iff_actionOnZeroSlice cocycle₂ ho base hb hc unitVector unitDet unitNormal
    g).mp he
  exact ⟨h₁, fun p => ⟨v, w, hv, hw, hvw,
    (frame_endpoint cocycle₂ ho base hb hc v w hv hw hvw p _).mpr (h₂ p)⟩⟩

theorem detLineRotation_iff (g : (X) ⟶ (X)) :
    IsDetLineRotation cocycle₂ ho base hb hc unitVector unitDet unitNormal g ↔ g =
      OrientedCoverWithNormal.interchange (X) := by
  rw [eq_interchange_iff_actionOnZeroSlice]
  exact and_congr Iff.rfl (forall_congr' fun p => phase_endpoint cocycle₂ ho base hb hc p _)

theorem simultaneous_rotation_iff (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) (g : (X) ⟶ (X)) :
    g = 𝟙 (X) ↔ g.germ.down = Arrow.refl _ ∧
      ∀ p : (bundleCore).TotalSpace, RotationEndpoint (π) p
        (fun t => R (π p) (planeRotation v w t, Circle.exp t))
        (actionOnZeroSlice g.germ.top p) := by
  refine (OrientedCoverWithNormal.Change.eq_iff (f := g) (g := 𝟙 (X))).trans ?_
  refine and_congr Iff.rfl ?_
  change g.germ.top.onSlice = (Arrow.refl (zero (bundleCore).TotalSpace)).onSlice ↔ _
  rw [Arrow.onSlice_refl]
  constructor
  · intro h p
    apply (simultaneous_endpoint cocycle₂ ho base hb hc v w hv hw hvw p _).mpr
    exact (zeroHomeomorph _).injective ((actionOnZeroSlice_apply g.germ.top p).trans
      (DFunLike.congr_fun h (zeroHomeomorph _ p)))
  · intro h
    apply Homeomorph.ext
    intro x
    obtain ⟨p, rfl⟩ := (zeroHomeomorph (bundleCore).TotalSpace).surjective x
    exact (actionOnZeroSlice_apply g.germ.top p).symm.trans (congrArg (zeroHomeomorph _)
      ((simultaneous_endpoint cocycle₂ ho base hb hc v w hv hw hvw p _).mp (h p)))

end Wormholes.PinPlus.PinC
