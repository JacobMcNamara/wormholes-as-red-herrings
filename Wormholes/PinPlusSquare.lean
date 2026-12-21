module

public import Wormholes.PinPlusAntiunitaryOnCompletion
public import Wormholes.PinPlusTwistTest
public import Wormholes.BUGeometricAntiunitarySquare

/-!
# 𝒯̂² for a given QFT and for the reconstructed QFT

Use the same carrier hypotheses in the geometric comparison and the
contraction calculation. No exchange equation or double identification
is changed. The Hermitian structure and the gluing diagrams remain inputs.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

universe w u v r i a

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)


open PinPlus Spatial.Germ Spatial.Germ.Cylinder

variable {V DetLine X H₀ E₀ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  [FiniteDimensional ℝ DetLine] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] {smoothModel : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace X] [ChartedSpace H₀ X]
  {Ix : Type*} {U : Ix → Set X} {cocycle : Cocycle U (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ j, IsOpen (U j)) (base : X → Ix) (hb : ∀ x, x ∈ U (base x))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)


variable (e₀ : boundaryGeometry.carrier.carrier A → zero (pinAtlas.pinCore ho base hb).TotalSpace)
  (e₁ : boundaryGeometry.carrier.carrier (hermitianStructure.dual (bordisms.bar A)) →
    zero (pinAtlas.pinCore ho base hb).TotalSpace)
  (e₂ : boundaryGeometry.carrier.carrier (bordisms.bar (bordisms.bar A)) → zero (pinAtlas.pinCore ho base
    hb).TotalSpace)
  (e₃ : boundaryGeometry.carrier.carrier (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar
    (bordisms.bar A)))) → zero (pinAtlas.pinCore ho base hb).TotalSpace)
  (hi : Function.Injective e₂)
  (he : ∀ x, e₃ (boundaryGeometry.carrier.map (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) x) = e₂ x)
  (hf : ∀ x, e₁ (boundaryGeometry.carrier.map (hermitianStructure.rho A) x) =
    (pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal).onSlice (e₀ x))
  (hg : ∀ x, e₃ (boundaryGeometry.carrier.map (hermitianStructure.inverseDualIso (hermitianStructure.rho
    (bordisms.bar A))) x) =
    (pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal).onSlice (e₁ x))
variable
  (commute : ∀ X, boundaryOps.Iso (bordisms.bar (hermitianStructure.dual X)) (hermitianStructure.dual
    (bordisms.bar X)))
  (hk : ∀ x, e₃ (boundaryGeometry.carrier.map (hermitianStructure.inverseDualIso (commute (bordisms.bar A)))
    (boundaryGeometry.carrier.map (hermitianStructure.rho (hermitianStructure.dual (bordisms.bar A))) x)) =
      (pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite).onSlice (e₁ x))

open TracePairingData.CBU

universe h'

variable (Y : Diagrams boundaryGeometry) (e : A = bordisms.bar (bordisms.bar A))
  (hi₀ : ∀ x, e₂ (boundaryGeometry.carrier.map (identityAlong boundaryOps e) x) = e₀ x)
  (hz : ∀ x, e₀ (boundaryGeometry.carrier.map (boundaryOps.twist A) x) = (pinAtlas.deckGerm ho base hb).onSlice
    (e₀ x))
  {partitionFunction : PartitionFunction bordisms.reflection} (𝒵 : FunctorialQFT.{h'} boundaryOps
    partitionFunction)

include Y hi he hf hk hi₀

include hg hz in
theorem pin_𝒯_square_eq_id (x : 𝒵.evolution.stateSpace A) :
    HEq (Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x)) x := by
  have hθ := hermitianStructure.pin_twist A pinAtlas ho base hb unitVector hd hL unitDet unitNormal e₀ e₁
    e₂ e₃ hi he hf hg hz
    (identityAlong boundaryOps e) hi₀ commute hk
  have hr := hermitianStructure.pin_doubleRho A pinAtlas ho base hb unitVector hd hL unitDet unitNormal e₀
    e₁ e₂ e₃ hi he hf
    (identityAlong boundaryOps e) hi₀ commute hk
  exact hermitianStructure.𝒯_square_eq_id_of_doubleRho A Y commute hθ 𝒵 e hr x

variable (hθ : hermitianStructure.doubleRho commute A = boundaryOps.comp (hermitianStructure.inverseDualCompRho
  A) (boundaryOps.twist A))

include hθ in
theorem pin_𝒯_of_twist_equation (x : 𝒵.evolution.stateSpace A) :
    HEq (Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x)) x := by
  refine hermitianStructure.𝒯_square_eq_id_of_doubleRho A Y commute hθ 𝒵 e ?_ x
  exact hermitianStructure.pin_doubleRho A pinAtlas ho base hb unitVector hd hL unitDet unitNormal e₀ e₁ e₂
    e₃ hi he hf
    (identityAlong boundaryOps e) hi₀ commute hk

variable {traceFolds : bordisms.tracePairingData.TraceFolds} (sectors :
  SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

include hθ in
theorem pin_extended𝒯_of_twist_equation :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{w}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (bordisms.bar A)
        (𝒯̂ A x)) x := by
  refine hermitianStructure.extended𝒯_square_eq_id_of_doubleRho A Y commute hθ sectors T hT e ?_
  exact hermitianStructure.pin_doubleRho A pinAtlas ho base hb unitVector hd hL unitDet unitNormal e₀ e₁ e₂
    e₃ hi he hf
    (identityAlong boundaryOps e) hi₀ commute hk

end Wormholes.Bordisms.HermitianStructure
