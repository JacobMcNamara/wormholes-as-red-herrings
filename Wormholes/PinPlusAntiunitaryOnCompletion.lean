module

public import Wormholes.PinPlusRhoAction
public import Wormholes.BUCylinderSquare

/-!
# The square of 𝒯̂ on the completion, tested on Pin⁺ frames

The antiunitary is determined by the thermofield double at any β > 0.
Here the Hermitian structure and the gluing identities are hypotheses.
The hypotheses on frames specify how the individual isomorphisms act.
The proof identifies the induced action of 𝒯̂².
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
  (hz : ∀ x, e₀ (boundaryGeometry.carrier.map (boundaryOps.twist A) x) = (pinAtlas.deckGerm ho base hb).onSlice
    (e₀ x))

open TracePairingData.CBU

variable (h : A = bordisms.bar (bordisms.bar A))
  (hu : ∀ x, e₂ (boundaryGeometry.carrier.map (identityAlong boundaryOps h) x) = e₀ x)
  (Y : Diagrams boundaryGeometry)

include hi he hf hg hz hu Y

theorem pin_post_double_identity {C₀ : Obj} (v : bordisms.Hom C₀ A) :
    boundaryOps.post (boundaryOps.double A) v = boundaryOps.post (identityAlong boundaryOps h) v := by
  have hInverseDual := hermitianStructure.pin_inverseDualCompRho A pinAtlas ho base hb unitVector hd hL
    unitDet unitNormal e₀ e₁ e₂ e₃ hi he hf hg hz
    (identityAlong boundaryOps h) hu
  exact (hermitianStructure.post_double_identity_iff_twist Y A h).2 (fun _ _ => by rw [hInverseDual]) v

variable {partitionFunction : PartitionFunction bordisms.reflection} {traceFolds :
  bordisms.tracePairingData.TraceFolds}
  (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯

local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem pin_extended𝒯_square_eq_id :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{w}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (bordisms.bar A)
        (𝒯̂ A x)) x := by
  refine hermitianStructure.extended𝒯_square_eq_id_of_post_twist.{w} Y Y.laws sectors T hT A h ?_
  intro s _
  rw [hermitianStructure.pin_inverseDualCompRho A pinAtlas ho base hb unitVector hd hL unitDet unitNormal
    e₀ e₁ e₂ e₃ hi he hf hg hz
    (identityAlong boundaryOps h) hu]

end Wormholes.Bordisms.HermitianStructure
