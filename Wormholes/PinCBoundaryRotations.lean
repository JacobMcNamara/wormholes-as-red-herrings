module

public import Wormholes.PinCTwist
public import Wormholes.PinCBoundary

/-!
# Testing a boundary automorphism by rotation paths

The geometric test specifies the projected paths on the frame bundle and
the complex determinant line bundle. Their lifts and their endpoints are determined by the
covering. At no point are transition functions split into two lifts.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinCCollar

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ
open OrientedCoverWithNormal

universe w

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]
  {I : Type w} [Finite I] (c : I → PinCCollar V)

local notation "X" => (fun i => orientedCover (c i))

def FrameRotations (f : boundary c ⟶ boundary c) : Prop :=
  ∃ g : ∀ i, (c i).orientedCover ⟶ (c i).orientedCover,
    f = Boundary.pointwise (X) (X) g ∧
    ∀ i, PinC.IsFrameRotation (c i).atlas (c i).ho (c i).base (c i).hb (c i).hc
      (c i).unitVector (c i).unitDet (c i).unitNormal (g i)

def DetLineRotations (f : boundary c ⟶ boundary c) : Prop :=
  ∃ g : ∀ i, (c i).orientedCover ⟶ (c i).orientedCover,
    f = Boundary.pointwise (X) (X) g ∧
    ∀ i, PinC.IsDetLineRotation (c i).atlas (c i).ho (c i).base (c i).hb (c i).hc
      (c i).unitVector (c i).unitDet (c i).unitNormal (g i)

local notation "θ" => Boundary.twist (deckIso V) (boundary c)

theorem frameRotations_twist {f : boundary c ⟶ boundary c} (h : FrameRotations c f) : f = θ := by
  obtain ⟨g, rfl, hg⟩ := h
  refine Eq.trans ?_ (Boundary.pointwise_twist (X) (deckIso V))
  exact (Boundary.pointwise_eq_iff _ _ _ _).mpr fun i =>
    PinC.interchange_of_frameRotation _ _ _ _ _ _ _ _ _ (hg i)

theorem detLineRotations_iff (f : boundary c ⟶ boundary c) : DetLineRotations c f ↔ f = θ := by
  constructor
  · rintro ⟨g, rfl, hg⟩
    refine Eq.trans ?_ (Boundary.pointwise_twist (X) (deckIso V))
    exact (Boundary.pointwise_eq_iff _ _ _ _).mpr fun i =>
      (PinC.detLineRotation_iff _ _ _ _ _ _ _ _ _).mp (hg i)
  · rintro rfl
    exact ⟨_, (Boundary.pointwise_twist (X) (deckIso V)).symm,
      fun _ => (PinC.detLineRotation_iff _ _ _ _ _ _ _ _ _).mpr rfl⟩

theorem frameRotations_iff (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    (f : boundary c ⟶ boundary c) : FrameRotations c f ↔ f = θ := by
  refine ⟨frameRotations_twist c, ?_⟩
  rintro rfl
  exact ⟨_, (Boundary.pointwise_twist (X) (deckIso V)).symm,
    fun _ => (PinC.frameRotation_iff _ _ _ _ _ _ _ _ v w hv hw hvw _).mpr rfl⟩

theorem rotationEndpoint_comparison {f : boundary c ⟶ boundary c} (hf : FrameRotations c f) :
    inverseDualCompRho c = f ≫ doubleRho c := by
  rw [frameRotations_twist c hf, doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist]

theorem rotationEndpoint_ne_doubleRho {f : boundary c ⟶ boundary c} (hf : FrameRotations c f)
    (hne : ∃ i, Nonempty (c i).Base) : doubleRho c ≠ f ≫ boundaryDoubleConjugation (boundary c) := by
  rw [frameRotations_twist c hf, ← inverseDualCompRho_eq_twist]
  exact comparisons_ne c hne

end Wormholes.PinPlus.PinCCollar
