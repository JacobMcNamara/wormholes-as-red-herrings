module

public import Wormholes.PinPlusRhoGermIdentities

/-!
# The geometric characterization of the lifted reflection germ

On the zero slice, equivariance uniquely extends the prescribed normal
map on the oriented reduction. Local injectivity of the projection to
the frame bundle then determines the whole germ over the frame reflection.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

variable {X : Type*} [TopologicalSpace X]

/-- Restrict a cylinder germ to its slice, in the coordinates of the zero slice. -/
def actionOnZeroSlice (f : Arrow (zero X) (zero X)) : X ≃ₜ X :=
  ((zeroHomeomorph X).trans f.onSlice).trans (zeroHomeomorph X).symm

theorem actionOnZeroSlice_apply (f : Arrow (zero X) (zero X)) (x : X) :
    zeroHomeomorph X (actionOnZeroSlice f x) = f.onSlice (zeroHomeomorph X x) :=
  (zeroHomeomorph X).apply_symm_apply _

end Wormholes.Spatial.Germ.Cylinder

namespace Wormholes.PinPlus.PinAtlas

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine] [FiniteDimensional ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)
    [Nontrivial V]

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous
local notation "orientedFrame" => pinAtlas.oriented ho base hb unitVector
local notation "normalMap" => pinAtlas.normalMap ho base hb unitNormal
local notation "rhoExtension" => pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal
local notation "frameProjection" => pinAtlas.frameProjection ho base hb
local notation "frameGerm" => pinAtlas.frameGerm ho base hb unitNormal
local notation "rhoGerm" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal

theorem rhoGerm_actionOnZeroSlice (p : (pinCore).TotalSpace) : actionOnZeroSlice (rhoGerm) p = rhoExtension p :=
  (zeroHomeomorph _).injective ((actionOnZeroSlice_apply (rhoGerm) p).trans
    (pinAtlas.rhoGerm_onSlice ho base hb unitVector hd hL unitDet unitNormal p))

theorem rhoGerm_equivariant (p : (pinCore).TotalSpace) (k : pinPlus V) :
    actionOnZeroSlice (rhoGerm) (atlasAction p k) = atlasAction (actionOnZeroSlice (rhoGerm) p) k := by
  rw [rhoGerm_actionOnZeroSlice, rhoGerm_actionOnZeroSlice, extendRho_equivariant]

theorem rhoGerm_on (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet) : actionOnZeroSlice
    (rhoGerm) p = normalMap p :=
  (pinAtlas.rhoGerm_actionOnZeroSlice ho base hb unitVector hd hL unitDet unitNormal p).trans
    (pinAtlas.extendRho_on ho base hb unitVector hd hL unitDet unitNormal p hp)

theorem rhoGerm_unique_of_equivariant {f : Arrow (zero (pinCore).TotalSpace) (zero (pinCore).TotalSpace)}
    (hf : f.Lifts (frameProjection) (frameProjection) (frameGerm))
    (he : ∀ p k, actionOnZeroSlice f (atlasAction p k) = atlasAction (actionOnZeroSlice f p) k)
    (hr : ∀ p ∈ orientedFrame unitDet, actionOnZeroSlice f p = normalMap p) : f = rhoGerm := by
  apply pinAtlas.rhoGerm_unique ho base hb unitVector hd hL unitDet unitNormal hf
  intro p
  have hw := pinAtlas.extendRho_unique ho base hb unitVector hd hL unitDet unitNormal (actionOnZeroSlice f) he hr
  exact (actionOnZeroSlice_apply f p).symm.trans (congrArg (zeroHomeomorph _) (congrFun hw p))

theorem rhoGerm_iff (f : Arrow (zero (pinCore).TotalSpace) (zero (pinCore).TotalSpace)) :
    f = rhoGerm ↔ f.Lifts (frameProjection) (frameProjection) (frameGerm) ∧
      (∀ p k, actionOnZeroSlice f (atlasAction p k) = atlasAction (actionOnZeroSlice f p) k) ∧
      (∀ p ∈ orientedFrame unitDet, actionOnZeroSlice f p = normalMap p) := by
  constructor
  · rintro rfl
    exact ⟨pinAtlas.rhoGerm_lifts ho base hb unitVector hd hL unitDet unitNormal,
      pinAtlas.rhoGerm_equivariant ho base hb unitVector hd hL unitDet unitNormal,
        pinAtlas.rhoGerm_on ho base hb unitVector hd hL unitDet unitNormal⟩
  · rintro ⟨hf, he, hr⟩
    exact pinAtlas.rhoGerm_unique_of_equivariant ho base hb unitVector hd hL unitDet unitNormal hf he hr

end Wormholes.PinPlus.PinAtlas
