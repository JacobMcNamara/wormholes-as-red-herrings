module

public import Wormholes.PinCStripGerm
public import Wormholes.PinCCover

/-!
# A change of double covers from a strip map

The projection of the mixed transitions gives the map of the joint
frame and line bundles on the central slice. The square of maps
commutes before passing to germs and hence determines a change of
the two collar covers.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Wormholes.Spatial.Germ Wormholes.Spatial.Germ.Cylinder

universe u

variable {M M' : Type u} {V VectorSpace ChartIndex E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b b' : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b'}
    {h : b ≤ b'} {f : M → M'}
  (d : StripMap coframes coframes' h f)
  (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (base' : M' → J') (hb' : ∀ y, y ∈ U' (base' y)) (hf : IsHomeomorph f)

def projectedAtZero : Cocycle.AtlasMap (coframes.fixed.slice.map (project V))
    (coframes'.fixed.slice.map (project V)) f where
  change i k x := project V (d.atZero.change i k x)
  compat i j k l x hi hj hk hl := by
    rw [Cocycle.transition_map, Cocycle.transition_map, ← map_mul, ← map_mul,
      d.atZero.compat i j k l x hi hj hk hl]

theorem continuous_projectedAtZero (i : ChartIndex) (k : J') :
    ContinuousOn (d.projectedAtZero.change i k) (cover i ∩ f ⁻¹' U' k) :=
  continuous_project.comp_continuousOn (d.continuous_atZero i k)

local notation "projectedCore" => projectCore coframes.fixed.slice coframes.isOpen base hb
  coframes.fixed.sliceContinuous
local notation "O'" => projectCore coframes'.fixed.slice coframes'.isOpen base' hb'
  coframes'.fixed.sliceContinuous

local instance projectedInv : ContinuousInv ((V ≃ₗᵢ[ℝ] V) × Circle) where
  continuous_inv := by
    have hp := continuous_project (V := V)
    rw [(hp.isClosedMap.isQuotientMap hp project_surjective).continuous_iff]
    simpa only [Function.comp_def, map_inv] using hp.comp (continuous_inv (G := pinC V))

def projectedSliceEquiv (hf : IsHomeomorph f) : (projectedCore).TotalSpace ≃ₜ (O').TotalSpace :=
  d.projectedAtZero.bundleEquiv coframes.isOpen base hb
    (project_transition_continuous _ coframes.fixed.sliceContinuous) coframes'.isOpen base' hb'
    (project_transition_continuous _ coframes'.fixed.sliceContinuous) hf d.continuous_projectedAtZero

local notation "sliceEquiv" => d.sliceEquiv base hb base' hb' hf
local notation "projectedSliceEquiv" => d.projectedSliceEquiv base hb base' hb' hf
local notation "π" => bundleProject coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous
local notation "π'" => bundleProject coframes'.fixed.slice coframes'.isOpen base' hb'
  coframes'.fixed.sliceContinuous

theorem sliceEquiv_project (p : (coframes.fixed.sliceCore base hb).TotalSpace) :
    π' (sliceEquiv p) = projectedSliceEquiv (π p) :=
  congrArg (fun g : (V ≃ₗᵢ[ℝ] V) × Circle => (⟨f p.proj, g⟩ : (O').TotalSpace))
    (map_mul (project V) (d.atZero.change (base p.proj) (base' (f p.proj)) p.proj)
      (show pinC V from p.snd))

local notation "X" => collarCover coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous
local notation "Y" => collarCover coframes'.fixed.slice coframes'.isOpen base' hb'
  coframes'.fixed.sliceContinuous

def coverChange (hf : IsHomeomorph f) : DoubleCover.Change (X) (Y) where
  top := Cylinder.vertical (d.sliceEquiv base hb base' hb' hf)
  down := Cylinder.vertical (d.projectedSliceEquiv base hb base' hb' hf)
  lifts := vertical_lifts (π) (bundleProject_continuous _ coframes.isOpen base hb coframes.fixed.sliceContinuous)
    (π') (bundleProject_continuous _ coframes'.isOpen base' hb' coframes'.fixed.sliceContinuous)
    _ _ (d.sliceEquiv_project base hb base' hb' hf)

theorem coverChange_top :
    (d.coverChange base hb base' hb' hf).top = Cylinder.vertical (sliceEquiv) := rfl

theorem coverChange_down :
    (d.coverChange base hb base' hb' hf).down = Cylinder.vertical (projectedSliceEquiv) := rfl

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
