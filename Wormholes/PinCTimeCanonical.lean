module

public import Wormholes.PinCTimeInitial

/-!
# Uniqueness on the whole time strip

Integral curves of the reflected time vector through the zero slice
are lifted by the prescribed frame action and the horizontal equation.
Path uniqueness determines a putative lift everywhere.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Tube

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

variable (c : Tube V VectorSpace cover b)

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => c.core base hb
local notation "productCoordinates" => c.toProduct base hb

local notation "basePath" => c.basePath base hb
local notation "horizontalLift" => c.horizontal base hb

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (c.slice.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (c.slice.map (frame V)))

local notation "reflectionMap" => c.reflect base hb unitVector hd hL unitDet unitNormal

open Submodule
local notation "m" => c.parallelTransportTo base hb
local notation "z₀" => zeroTime c.width
local notation "τ" => realTime c.width

theorem reversed_path (h : c.Symmetric) (i : ChartIndex) (p : (collarCore).TotalSpace)
    (hp : p.proj.2 ∈ cover i) {s : ℝ} (hs : s ∈ Ioo (-b) b) :
    DifferentiableAt ℝ (basePath i (fun r => m p (negateTime b (τ r)))) s ∧
      horizontalLift i (fun r => m p (negateTime b (τ r))) s := by
  have hd : DifferentiableAt ℝ (fun r => (negateTime b (τ r)).val) s :=
    (realTime_deriv c.width hs).differentiableAt.neg
  have hk : DifferentiableAt ℝ (basePath i (fun _ => p)) s := differentiableAt_const _
  have h₀ : horizontalLift i (fun _ => p) s := by
    unfold horizontal HorizontalAt
    change HasDerivAt (fun _ => (determinantCharacter V (((collarCore).localTriv i p).2) : ℂ))
      (-(c.connectionForm i _ (deriv (fun _ : ℝ => inChart (c.chart i) p.proj) s) : ℂ) * _ * _) s
    rw [deriv_const, map_zero, Complex.ofReal_zero, neg_zero, zero_mul, zero_mul]
    exact hasDerivAt_const _ _
  exact ⟨hd.prodMk (f₂ := fun _ : ℝ => c.chart i p.proj.2) (differentiableAt_const _),
    (c.parallelTransportTo_horizontal base hb h i (fun _ => p) (fun r => negateTime b (τ r)) hk
      (Eventually.of_forall fun _ => hp) hd).mpr h₀⟩

theorem reflected_path_unique (h : c.Symmetric) {F : (collarCore).TotalSpace → (collarCore).TotalSpace}
    (hf : c.IsReflection base hb unitVector unitDet unitNormal F) (p : (collarCore).TotalSpace) :
    (fun t => F (m p (negateTime b t))) = m (F (m p z₀)) := by
  let f := fun t => F (m p (negateTime b t))
  let i := base p.proj.2
  have hi : p.proj.2 ∈ cover i := hb _
  have hc : Continuous f := hf.continuous.comp ((c.continuous_parallelTransportTo base hb).comp
    (continuous_const.prodMk (negateTime b).continuous))
  have hp (t : Times b) : (f t).proj = (t,p.proj.2) := by
    unfold f
    rw [hf.proj, parallelTransportTo_proj]
    exact Prod.ext (negateTime_square t) rfl
  have hs : (f z₀).proj.2 = p.proj.2 := by
    have he := congrArg Prod.snd (hp z₀)
    exact he
  have hq (t : Times b) : (f t).proj = (t,(f z₀).proj.2) := by rw [hs]; exact hp t
  have hz : f z₀ = F (m p z₀) := by simp only [f, negateTime_zero]
  change f = _
  rw [← hz]
  refine c.path_horizontal_unique base hb i f hc hq (hs.symm ▸ hi) ?_ ?_
  · intro t
    unfold f
    rw [hf.on_frame i (m p (negateTime b t)) hi, hf.on_frame i (m p (negateTime b z₀)) hi,
      c.parallelTransportTo_frame base hb i p _ hi,
      c.parallelTransportTo_frame base hb i p _ hi]
    rfl
  · intro s ht
    obtain ⟨hd,hh⟩ := c.reversed_path base hb h i p hi ht
    exact hf.parallel i (fun r => m p (negateTime b (τ r))) s hi continuousAt_const hd hh

theorem reflect_unique (h : c.Symmetric) {F : (collarCore).TotalSpace → (collarCore).TotalSpace}
    (hf : c.IsReflection base hb unitVector unitDet unitNormal F) : F = ⇑(reflectionMap) := by
  funext p
  have he := congrFun (c.reflected_path_unique base hb unitVector unitDet unitNormal h hf p)
    (negateTime b p.proj.1)
  have h₀ : F (m p z₀) = reflectionMap (m p z₀) :=
    c.equal_on_center base hb unitVector hd hL unitDet unitNormal hf (productCoordinates p).2
  change F (m p (negateTime b (negateTime b p.proj.1))) =
    m (F (m p z₀)) (negateTime b p.proj.1) at he
  rw [negateTime_square, parallelTransportTo_self, h₀, reflect_parallelTransportTo,
    parallelTransportTo_trans] at he
  exact he.trans (c.parallelTransportTo_self base hb (reflectionMap p))

include hd hL in
theorem existsUnique_reflection (h : c.Symmetric) :
    ∃! F, c.IsReflection base hb unitVector unitDet unitNormal F :=
  ⟨reflectionMap, c.reflect_isReflection base hb unitVector hd hL unitDet unitNormal h,
    fun _ hf => c.reflect_unique base hb unitVector hd hL unitDet unitNormal h hf⟩

end Wormholes.PinPlus.PinC.Tube
