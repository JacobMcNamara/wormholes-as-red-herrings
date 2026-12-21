module

public import Wormholes.PinPlusRhoNaturality
public import Wormholes.PinPlusCollarRhoIdentities

/-!
# Naturality of ρ under product changes of collar

On a product collar the spatial map preserves the two data on the slice by
the definition of an isomorphism of oriented covers with normal. Right equivariance then determines
how the Pin⁺ lift of ρ transforms. Since the spatial map is constant
in the time coordinate, this proves the equality throughout the germ.
-/

public section

namespace Wormholes.Spatial.Germ.Cylinder

theorem reflected_natural_vertical {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (r : X ≃ₜ X) (s : Y ≃ₜ Y) (h : ∀ p, e (r p) = s (e p)) :
    (reflected r).trans (vertical e) = (vertical e).trans (reflected s) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Filter.Eventually.of_forall fun y => Prod.ext rfl (h y.2)

end Wormholes.Spatial.Germ.Cylinder

namespace Wormholes.PinPlus.PinAtlas

open CategoryTheory
open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

universe u

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {VectorSpace ModelSpace : Type*} {M : Type u} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine] [FiniteDimensional ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)

variable {E' H' : Type*} {M' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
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

local notation "P'" => pinAtlas'.pinCore ho' base' hb'
local notation "D'" => pinAtlas'.lifts.act ho' base' hb' pinAtlas'.continuous
local notation "Y'" => pinAtlas'.oriented ho' base' hb' d'
local notation "N'" => pinAtlas'.frameNormal ho' base' hb' unitNormal'

variable [Nontrivial V]

local notation "orientedCover" => pinAtlas.orientedCover ho base hb unitVector unitDet unitNormal
local notation "L₀'" => pinAtlas'.orientedCover ho' base' hb' d' unitDet' unitNormal'
local notation "ρ₀" => pinAtlas.rhoOnCover ho base hb unitVector hd hL unitDet unitNormal
local notation "ρ₀'" => pinAtlas'.rhoOnCover ho' base' hb' d' hd' hL' unitDet' unitNormal'
local notation "reflectionEquiv" => pinAtlas.rhoEquiv ho base hb unitVector hd hL unitDet unitNormal
local notation "K'" => pinAtlas'.rhoEquiv ho' base' hb' d' hd' hL' unitDet' unitNormal'

theorem typed_product_natural (f : (orientedCover) ⟶ (L₀'))
    (e : (pinCore).TotalSpace ≃ₜ (P').TotalSpace) (htop : f.germ.top = vertical e)
    (he : ∀ p g, e (atlasAction p g) = D' (e p) g) :
    (ρ₀) ≫ (OrientedCoverWithNormal.reverseArrowOfTime V).map ((OrientedCoverWithNormal.bar V).map f) = f ≫
      (ρ₀') := by
  have hslice (p : (pinCore).TotalSpace) :
      f.germ.top.onSlice (zeroHomeomorph _ p) = zeroHomeomorph _ (e p) := by
    rw [htop]
    exact vertical_onSlice e p
  have ho₂ (p : (pinCore).TotalSpace) (hp : p ∈ orientedFrame unitDet) : e p ∈ Y' unitDet' := by
    have h := (f.orientation (zeroHomeomorph _ p)).mpr hp
    rw [hslice] at h
    exact h
  have hn (p : (pinCore).TotalSpace) : N' (e p) = frameNormal p := by
    have h := f.normal (zeroHomeomorph _ p)
    rw [hslice] at h
    exact h
  apply OrientedCoverWithNormal.Change.ext
  change (reflected (reflectionEquiv)).trans f.germ.top = f.germ.top.trans (reflected (K'))
  rw [htop]
  exact reflected_natural_vertical e (reflectionEquiv) (K')
    (pinAtlas.extendRho_natural ho base hb unitVector hd hL unitDet unitNormal pinAtlas' ho' base' hb' d'
      hd' hL' unitDet' unitNormal'
      e he ho₂ (fun p _ => hn p))

end Wormholes.PinPlus.PinAtlas
