module

public import Wormholes.PinCBundleRho

/-!
# The lift of ρ projected to the joint frame and line bundle

The normal alone determines the projected transformation. It reflects each
orthogonal frame in the hyperplane perpendicular to the normal and fixes
the line coordinate. The stabilized lift of ρ lies over this transformation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Submodule

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  [FiniteDimensional ℝ V] [Nontrivial V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} (cocycle : Cocycle cover (pinC V))
  (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (cover i ∩ cover j))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (cocycle.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (cocycle.map (frame V)))

local notation "bundleCore" => cocycle.core ho base hb hc
local notation "projectedCore" => projectCore cocycle ho base hb hc
local notation "π" => bundleProject cocycle ho base hb hc
local notation "bundleMap" => cocycle.map (project V)
local notation "hF" => project_transition_continuous cocycle hc
local notation "bundleReflection" => bundleRho cocycle ho base hb hc unitVector hd hL unitDet unitNormal

def frameMultiplier (i : ChartIndex) (x : M) : (V ≃ₗᵢ[ℝ] V) × Circle :=
  ((ℝ ∙ unitNormal.coord i x)ᗮ.reflection, 1)

local notation "R" => frameMultiplier cocycle unitNormal

theorem frameMultiplier_overlap (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    (bundleMap).transition i j x * R i x = R j x * (bundleMap).transition i j x := by
  rw [Cocycle.transition_map]
  have he := unitNormal.change i j x hx
  rw [Cocycle.transition_map] at he
  let f := frame V (cocycle.transition i j x)
  refine Prod.ext ?_ ((mul_one _).trans (one_mul _).symm)
  apply LinearIsometryEquiv.ext
  intro v
  change f ((ℝ ∙ unitNormal.coord i x)ᗮ.reflection v) = (ℝ ∙ unitNormal.coord j x)ᗮ.reflection (f v)
  rw [hyperplane_apply _ (unitNormal.unit i x hx.1), hyperplane_apply _ (unitNormal.unit j x hx.2),
    map_sub, map_smul, ← he, f.inner_map_map]

theorem frameMultiplier_continuous (i : ChartIndex) : ContinuousOn (R i) (cover i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let s : cover i → {v : V // ‖v‖ = 1} := fun x => ⟨unitNormal.coord i x, unitNormal.unit i x x.property⟩
  have hs : Continuous s :=
    (continuousOn_iff_continuous_domRestrict.mp (unitNormal.smooth i).continuousOn).subtype_mk _
  exact (continuous_project.comp (continuous_lift.comp hs)).congr
    fun x => project_lift (unitNormal.coord i x) (unitNormal.unit i x x.property)

theorem frameMultiplier_square (i : ChartIndex) (x : M) (_ : x ∈ cover i) :
    R i x * R i x = 1 :=
  Prod.ext (reflection_mul_reflection _) (one_mul _)

def frameReflection : (projectedCore).TotalSpace ≃ₜ (projectedCore).TotalSpace where
  toFun := (bundleMap).gauge ho base hb (hF) (R)
  invFun := (bundleMap).gauge ho base hb (hF) (R)
  left_inv := (bundleMap).gauge_twice ho base hb (hF) _ _ (frameMultiplier_square cocycle unitNormal)
  right_inv := (bundleMap).gauge_twice ho base hb (hF) _ _ (frameMultiplier_square cocycle unitNormal)
  continuous_toFun := (bundleMap).continuous_gauge ho base hb (hF) _ (frameMultiplier_continuous cocycle unitNormal)
    (frameMultiplier_overlap cocycle unitNormal)
  continuous_invFun := (bundleMap).continuous_gauge ho base hb (hF) _ (frameMultiplier_continuous cocycle unitNormal)
    (frameMultiplier_overlap cocycle unitNormal)

local notation "T" => frameReflection cocycle ho base hb hc unitNormal

theorem frameReflection_proj (q : (projectedCore).TotalSpace) : (T q).proj = q.proj := rfl

theorem frameReflection_square (q : (projectedCore).TotalSpace) : T (T q) = q := (T).symm_apply_apply q

theorem frameReflection_local (i : ChartIndex) (q : (projectedCore).TotalSpace) (hi : q.proj ∈ cover i) :
    (projectedCore).localTriv i (T q) =
      (q.proj, ((ℝ ∙ unitNormal.coord i q.proj)ᗮ.reflection, 1) * ((projectedCore).localTriv i q).2) :=
  (bundleMap).localTriv_gauge ho base hb (hF) _ (frameMultiplier_overlap cocycle unitNormal) i q hi

theorem frameReflection_opposite : frameReflection cocycle ho base hb hc unitNormal.opposite = T := by
  have e : frameMultiplier cocycle unitNormal.opposite = R := by
    funext i x
    have he : ℝ ∙ (-unitNormal.coord i x) = ℝ ∙ unitNormal.coord i x := by
      simpa only [neg_one_smul] using
        span_singleton_smul_eq (show IsUnit (-1 : ℝ) by simp) (unitNormal.coord i x)
    exact congrArg (fun W : Submodule ℝ V => (Wᗮ.reflection, (1 : Circle))) he
  apply Homeomorph.ext
  intro q
  change (bundleMap).gauge ho base hb (hF) (frameMultiplier cocycle unitNormal.opposite) q =
    (bundleMap).gauge ho base hb (hF) (R) q
  rw [e]

theorem bundleRho_projects (p : (bundleCore).TotalSpace) : π (bundleReflection p) = T (π p) := by
  obtain ⟨x, g⟩ := p
  apply congrArg (fun w : (V ≃ₗᵢ[ℝ] V) × Circle => (⟨x, w⟩ : (projectedCore).TotalSpace))
  change project V (localReflection cocycle unitVector hd hL unitDet unitNormal (base x) x *
    (show pinC V from g)) =
    R (base x) x * project V (show pinC V from g)
  rw [map_mul, localReflection_project cocycle unitVector hd hL unitDet unitNormal _ _ (hb x)]
  rfl

end Wormholes.PinPlus.PinC
