module

public import Wormholes.PinCCollarHermitianStructure
public import Wormholes.PinCStripDeck
public import Wormholes.SpatialBoundaryFaithful

/-!
# The twist θ on Pinᶜ collars

The shared central element acts on the original bundle and preserves
the given fields. Its image on the double cover is the nontrivial
deck transformation. Faithfulness identifies the induced isomorphism
of the collar from the lift of a 2π rotation of a frame. The test
also applies to disjoint unions of collars.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open TimeDependentCoframes

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y Z W : Collar.{r,l,u,v,m,j,a} V L b}


def twist (X : Collar V L b) : X ⟶ X :=
  TimePreservingIso.ofStrip (StripMap.deckMap X.tube) IsHomeomorph.id
    (StripMap.deckMap_orientation X.tube X.unitDet) (StripMap.deckMap_normal X.tube X.unitNormal)

theorem twist_apply (x : X.Total) : (twist X).map x = X.tube.act X.base X.hb x (deck V) :=
  StripMap.deckMap_onStrip X.tube X.base X.hb x

theorem twist_zero (x : X.SliceSpace) :
    onZero (twist X) x = X.tube.fixed.sliceAct X.base X.hb x (deck V) := by
  rw [onZero_eq (twist X) (StripMap.deckMap X.tube) rfl]
  exact StripMap.deckMap_onSlice X.tube X.base X.hb x

theorem twist_natural (p : X ⟶ Y) : p ≫ twist Y = twist X ≫ p := by
  apply TimePreservingIso.ext
  intro x
  change (twist Y).map (p.map x) = p.map ((twist X).map x)
  obtain ⟨f,d,_,_,_,hd⟩ := p.valid
  rw [twist_apply, twist_apply, ← hd, StripMap.onStrip_act]

theorem twist_square (X : Collar V L b) : twist X ≫ twist X = 𝟙 X := by
  apply TimePreservingIso.ext
  intro x
  change (twist X).map ((twist X).map x) = x
  rw [twist_apply, twist_apply]
  let k := (show pinC V from x.snd)
  change (⟨x.proj,k * deck V * deck V⟩ : X.Total) = x
  rw [mul_assoc, deck_square, mul_one]

def twistIso : 𝟭 (Collar.{r,l,u,v,m,j,a} V L b) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => ⟨twist X,twist X,twist_square X,twist_square X⟩)
    (fun p => twist_natural p)

variable (e : L)

theorem inducedCoverMap_twist (X : Collar V L b) :
    inducedCoverMap e (twist X) = (coverWithNormal e X).interchange := by
  apply OrientedCoverWithNormal.Change.ext
  rw [inducedCoverMap_top]
  exact congrArg Cylinder.vertical (Homeomorph.ext (fun x => twist_zero x))

theorem twist_iff_line (p : X ⟶ X) :
    IsDetLineRotation X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
      e X.unitDet X.unitNormal (inducedCoverMap e p) ↔ p = twist X := by
  refine (detLineRotation_iff X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    e X.unitDet X.unitNormal (inducedCoverMap e p)).trans ?_
  change inducedCoverMap e p = (coverWithNormal e X).interchange ↔ _
  rw [← inducedCoverMap_twist, (inducedCoverMap_injective e).eq_iff]

theorem twist_iff_frame (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)
    (p : X ⟶ X) :
    IsFrameRotation X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
      e X.unitDet X.unitNormal (inducedCoverMap e p) ↔ p = twist X := by
  refine (frameRotation_iff X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    e X.unitDet X.unitNormal v w hv hw hvw (inducedCoverMap e p)).trans ?_
  change inducedCoverMap e p = (coverWithNormal e X).interchange ↔ _
  rw [← inducedCoverMap_twist, (inducedCoverMap_injective e).eq_iff]

universe w

def boundaryMap :
    Spatial.Boundary.{w} (Collar.{r,l,u,v,m,j,a} V L b) ⥤ Spatial.Boundary.{w} (OrientedCoverWithNormal V) :=
  Spatial.Boundary.map (toOrientedCover e)

instance boundaryMap_faithful :
    (boundaryMap.{r,l,u,v,m,j,a,w} (V := V) (b := b) e).Faithful := by
  unfold boundaryMap
  infer_instance

end Wormholes.PinPlus.PinC.Collar
