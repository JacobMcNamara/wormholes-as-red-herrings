module

public import Wormholes.PinPlusRotationEndpoint
public import Wormholes.PinPlusHermitianStructure

/-!
# The deck change characterized by lifting a 2π rotation of a frame

A change covering the identity frame germ is determined by its action
at time zero. The deck action is precisely the endpoint of a lifted full
plane rotation. The plane may be chosen separately at each starting frame.
-/

public section

namespace Wormholes.PinPlus.PinAtlas

open CategoryTheory
open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (d : DetLine) (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal :
    UnitNormal smoothModel cocycle)

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous
local notation "π" => pinAtlas.project ho base hb
local notation "δ" => pinAtlas.deckGerm ho base hb
local notation "orientedCover" => pinAtlas.orientedCover ho base hb d unitDet unitNormal

theorem eq_interchange_iff_actionOnZeroSlice (g : (orientedCover) ⟶ (orientedCover)) :
    g = OrientedCoverWithNormal.interchange (orientedCover) ↔ g.germ.down = Arrow.refl _ ∧
      ∀ p : (pinCore).TotalSpace, actionOnZeroSlice g.germ.top p = atlasAction p (pinDeck V) := by
  refine (OrientedCoverWithNormal.Change.eq_iff (f := g) (g := OrientedCoverWithNormal.interchange (orientedCover))).trans ?_
  refine and_congr Iff.rfl ?_
  change g.germ.top.onSlice = (δ).onSlice ↔ _
  constructor
  · intro h p
    apply (zeroHomeomorph _).injective
    exact (actionOnZeroSlice_apply g.germ.top p).trans
      ((DFunLike.congr_fun h (zeroHomeomorph _ p)).trans (pinAtlas.deckGerm_onSlice ho base hb p))
  · intro h
    apply Homeomorph.ext
    intro x
    obtain ⟨p, rfl⟩ := (zeroHomeomorph (pinCore).TotalSpace).surjective x
    exact (actionOnZeroSlice_apply g.germ.top p).symm.trans
      ((congrArg (zeroHomeomorph _) (h p)).trans (pinAtlas.deckGerm_onSlice ho base hb p).symm)

/-- Independent choices of a plane at each frame require no global plane field. -/
theorem eq_interchange_iff_rotationEndpoints (v w : (pinCore).TotalSpace → V)
    (hv : ∀ p, ‖v p‖ = 1) (hw : ∀ p, ‖w p‖ = 1) (hvw : ∀ p, inner ℝ (v p) (w p) = 0)
    (g : (orientedCover) ⟶ (orientedCover)) :
    g = OrientedCoverWithNormal.interchange (orientedCover) ↔ g.germ.down = Arrow.refl _ ∧
      ∀ p : (pinCore).TotalSpace, RotationEndpoint (π) p
        (fun t => cocycle.act ho base hb pinAtlas.frame_continuous (π p) (planeRotation (v p) (w p) t))
        (actionOnZeroSlice g.germ.top p) := by
  refine (pinAtlas.eq_interchange_iff_actionOnZeroSlice ho base hb d unitDet unitNormal g).trans ?_
  exact and_congr Iff.rfl (forall_congr' fun p =>
    (pinAtlas.rotation_endpoint ho base hb (v p) (w p) (hv p) (hw p) (hvw p) p _).symm)

/-- A fixed ordered orthonormal pair gives the same test for the entire germ. -/
theorem eq_interchange_iff_rotationEndpoint (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) (g : (orientedCover) ⟶ (orientedCover)) :
    g = OrientedCoverWithNormal.interchange (orientedCover) ↔ g.germ.down = Arrow.refl _ ∧
      ∀ p : (pinCore).TotalSpace, RotationEndpoint (π) p
        (fun t => cocycle.act ho base hb pinAtlas.frame_continuous (π p) (planeRotation v w t))
        (actionOnZeroSlice g.germ.top p) :=
  pinAtlas.eq_interchange_iff_rotationEndpoints ho base hb d unitDet unitNormal (fun _ => v) (fun _ => w)
    (fun _ => hv) (fun _ => hw) (fun _ => hvw) g

end Wormholes.PinPlus.PinAtlas
