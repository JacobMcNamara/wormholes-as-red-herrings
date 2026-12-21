module

public import Wormholes.PinPlusRhoExtension

/-!
# Naturality of the lift of ρ

An equivariant map of Pin bundles which carries oriented frames to
oriented frames and preserves the normal in those frames intertwines
ρ on both orientation reductions. The argument does not require a common
choice of charts or auxiliary line.
-/

public section

namespace Wormholes.PinPlus.PinAtlas

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine] [FiniteDimensional ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {smoothModel' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℝ L'] [FiniteDimensional ℝ L']
  {J' : Type*} {U' : J' → Set M'} {cocycle' : Cocycle U' (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas' : PinAtlas smoothModel' cocycle') (ho' : ∀ i, IsOpen (U' i)) (base' : M' → J')
  (hb' : ∀ x, x ∈ U' (base' x))
  (d' : L') (hd' : ‖d'‖ = 1) (hL' : Module.finrank ℝ L' = 1)
  (unitDet' : UnitDetSection smoothModel' cocycle' L') (unitNormal' : UnitNormal smoothModel' cocycle')

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous
local notation "orientedFrame" => pinAtlas.oriented ho base hb unitVector
local notation "frameNormal" => pinAtlas.frameNormal ho base hb unitNormal
local notation "rhoExtension" => pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal

local notation "P'" => pinAtlas'.pinCore ho' base' hb'
local notation "D'" => pinAtlas'.lifts.act ho' base' hb' pinAtlas'.continuous
local notation "Y'" => pinAtlas'.oriented ho' base' hb' d'
local notation "N'" => pinAtlas'.frameNormal ho' base' hb' unitNormal'
local notation "W'" => pinAtlas'.extendRho ho' base' hb' d' hd' hL' unitDet' unitNormal'

theorem extendRho_natural (f : (pinCore).TotalSpace → (P').TotalSpace)
    (he : ∀ p k, f (atlasAction p k) = D' (f p) k)
    (ho₂ : ∀ p ∈ orientedFrame unitDet, f p ∈ Y' unitDet') (hn : ∀ p ∈ orientedFrame unitDet, N' (f p) =
      frameNormal p)
    (x : (pinCore).TotalSpace) : f (rhoExtension x) = W' (f x) := by
  obtain ⟨u, hu, hx⟩ := pinAtlas.oriented_surjective ho base hb unitVector unitDet hd hL unitNormal x.proj
  obtain ⟨k, hk, _⟩ := pinAtlas.lifts.existsUnique_act ho base hb pinAtlas.continuous u x hx
  have hr : f (rhoExtension u) = W' (f u) := by
    rw [pinAtlas.extendRho_on ho base hb unitVector hd hL unitDet unitNormal u hu,
      pinAtlas'.extendRho_on ho' base' hb' d' hd' hL' unitDet' unitNormal' (f u) (ho₂ u hu),
      normalMap, normalMap, he]
    exact congrArg (D' (f u)) (Subtype.ext (congrArg (ι (form V)) (hn u hu).symm))
  rw [← hk, extendRho_equivariant, he, he, extendRho_equivariant, hr]

end Wormholes.PinPlus.PinAtlas
