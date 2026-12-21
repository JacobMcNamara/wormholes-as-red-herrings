module

public import Wormholes.PinCCoframeHorizontal
public import Wormholes.PinCCoframeNormal
public import Wormholes.PinCTimeIsometry

/-!
# Reflection t ↦ −t in time-dependent coframes

The physical condition on a map is that the coordinates of (r,v)
at its source equal the coordinates of (-r,v) at its target.
Normalization converts this to the hyperplane reflection in the
unit time normal. Reversing the time normal preserves this condition.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

variable (coframes : TimeDependentCoframes V VectorSpace cover b)

local notation "z₀" => zeroTime coframes.width

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => coframes.core base hb
local notation "fixedCore" => coframes.fixed.core base hb
local notation "normalization" => coframes.normalize base hb

local notation "coordinates" => coframes.coordinates base hb

open Submodule Tube
open scoped Manifold

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))


/-- The geometric normal acts on the tangent coordinates by changing the sign of the time component. -/
def TimeNormal : Prop :=
  ∀ i x, x ∈ cover i → ∀ r v,
    (ℝ ∙ unitNormal.coord i x)ᗮ.reflection (coframes.coframeAt i (z₀,x) (r,v)) = coframes.coframeAt i (z₀,x) (-r,v)

theorem timeNormal_slice
    (hs : ∀ i, ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ (fun x => coframes.coframeAt i (z₀,x) (1,0)) (cover i)) :
    coframes.TimeNormal (coframes.sliceNormal coframes.fixed.slice coframes.fixed_slice hs) := by
  intro i x hx r v
  exact (coframes.metric i).frame_reflection hx (z₀).property
    (coframes.coframeAt i (z₀,x)).toLinearEquiv (coframes.isometry i (z₀,x) hx) r v

theorem timeNormal_opposite (hn : coframes.TimeNormal unitNormal) : coframes.TimeNormal unitNormal.opposite := by
  intro i x hx r v
  have he : (ℝ ∙ unitNormal.opposite.coord i x)ᗮ.reflection = (ℝ ∙ unitNormal.coord i x)ᗮ.reflection := by
    apply congrArg (fun K : Submodule ℝ V => Kᗮ.reflection)
    change ℝ ∙ (-unitNormal.coord i x) = ℝ ∙ unitNormal.coord i x
    rw [← neg_one_smul ℝ, span_singleton_smul_eq (isUnit_neg_one)]
  rw [he]
  exact hn i x hx r v

theorem coordinates_surjective (i : ChartIndex) (p : (collarCore).TotalSpace) :
    Function.Surjective (coordinates i p) :=
  (frame V (((collarCore).localTriv i p).2)).symm.surjective.comp (coframes.coframeAt i p.proj).surjective

theorem tangent_iff (hn : coframes.TimeNormal unitNormal) (i : ChartIndex) (p q : (collarCore).TotalSpace)
    (hp : p.proj.2 ∈ cover i) (he : q.proj.2 = p.proj.2) :
    (∀ r v, coordinates i q (-r,v) = coordinates i p (r,v)) ↔
      (frame V (((fixedCore).localTriv i (normalization q)).2)) =
        (ℝ ∙ unitNormal.coord i p.proj.2)ᗮ.reflection * (frame V (((fixedCore).localTriv i (normalization
        p)).2)) := by
  have hq : q.proj.2 ∈ cover i := he.symm ▸ hp
  have hu (r : ℝ) (v : VectorSpace) :
      (frame V (((fixedCore).localTriv i (normalization q)).2)) (coordinates i q (-r,v)) =
        ((ℝ ∙ unitNormal.coord i p.proj.2)ᗮ.reflection * (frame V (((fixedCore).localTriv i (normalization
          p)).2))) (coordinates i p (r,v)) := by
    rw [comp_frame, normalize_frame coframes base hb i p hp, normalize_frame coframes base hb i q hq,
      he, hn i _ hp r v]
  constructor
  · intro h
    apply LinearIsometryEquiv.ext
    intro w
    obtain ⟨⟨r,v⟩,rfl⟩ := coframes.coordinates_surjective base hb i p w
    exact (congrArg ((frame V (((fixedCore).localTriv i (normalization q)).2))) (h r v).symm).trans (hu r v)
  · intro h r v
    apply ((frame V (((fixedCore).localTriv i (normalization q)).2))).injective
    exact (hu r v).trans (congrArg (fun f : V ≃ₗᵢ[ℝ] V => f (coordinates i p (r,v))) h.symm)

end Wormholes.PinPlus.PinC.TimeDependentCoframes
