module

public import Wormholes.PinCCollarGroupoid

/-!
# Faithfulness of the functor from Pinᶜ collars to covers

Each arrow on the original strip induces its actual change on the two
covering germs. The top germ has a unique description by the map on the
central slice. This makes the construction independent of chart witnesses.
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


def restriction (p : X ⟶ Y) : X.SliceSpace ≃ₜ Y.SliceSpace where
  toFun := onZero p
  invFun := onZero (Groupoid.inv p)
  left_inv x := by rw [← onZero_comp, Groupoid.comp_inv, onZero_id]
  right_inv y := by rw [← onZero_comp, Groupoid.inv_comp, onZero_id]
  continuous_toFun := by
    obtain ⟨f,d,_,_,_,hd⟩ := p.valid
    rw [onZero_eq p d hd]
    exact d.continuous_onSlice X.base X.hb Y.base Y.hb
  continuous_invFun := by
    obtain ⟨f,d,_,_,_,hd⟩ := (Groupoid.inv p).valid
    rw [onZero_eq (Groupoid.inv p) d hd]
    exact d.continuous_onSlice Y.base Y.hb X.base X.hb

theorem restriction_eq (p : X ⟶ Y) {f : X.Base → Y.Base} (d : StripMap X.tube Y.tube le_rfl f)
    (hf : IsHomeomorph f) (hd : d.onStrip X.base X.hb Y.base Y.hb = ⇑p.map) :
    restriction p = d.sliceEquiv X.base X.hb Y.base Y.hb hf :=
  Homeomorph.ext (congrFun (onZero_eq p d hd))

variable (e : L)

/-- The oriented double cover with its choice of unit normal, in the coordinate e. -/
def coverWithNormal (X : Collar V L b) : OrientedCoverWithNormal V :=
  orientedCover X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous e X.unitDet
    X.unitNormal

theorem existsUnique_inducedCoverMap (p : X ⟶ Y) :
    ∃! u : coverWithNormal e X ⟶ coverWithNormal e Y, u.germ.top = Cylinder.vertical (restriction p) := by
  obtain ⟨f,d,hf,ho,hn,hd⟩ := p.valid
  refine ⟨d.inducedCoverMap X.base X.hb Y.base Y.hb e X.unitDet X.unitNormal Y.unitDet Y.unitNormal hf ho hn,
    ?_, ?_⟩
  · rw [restriction_eq p d hf hd]
    rfl
  · intro q hq
    apply OrientedCoverWithNormal.Change.ext
    rw [hq, restriction_eq p d hf hd]
    rfl

def inducedCoverMap (p : X ⟶ Y) : coverWithNormal e X ⟶ coverWithNormal e Y :=
  (existsUnique_inducedCoverMap e p).choose

theorem inducedCoverMap_top (p : X ⟶ Y) :
    (inducedCoverMap e p).germ.top = Cylinder.vertical (restriction p) :=
  (existsUnique_inducedCoverMap e p).choose_spec.1

theorem inducedCoverMap_eq (p : X ⟶ Y) {f : X.Base → Y.Base} (d : StripMap X.tube Y.tube le_rfl f)
    (hf : IsHomeomorph f) (ho : d.PreservesOrientation X.unitDet Y.unitDet)
    (hn : d.PreservesNormal X.unitNormal Y.unitNormal) (hd : d.onStrip X.base X.hb Y.base Y.hb = ⇑p.map) :
    inducedCoverMap e p = d.inducedCoverMap X.base X.hb Y.base Y.hb e X.unitDet X.unitNormal Y.unitDet
      Y.unitNormal hf ho hn := by
  apply OrientedCoverWithNormal.Change.ext
  rw [inducedCoverMap_top, restriction_eq p d hf hd]
  rfl

def toOrientedCover : Collar.{r,l,u,v,m,j,a} V L b ⥤ OrientedCoverWithNormal V where
  obj := coverWithNormal e
  map := inducedCoverMap e
  map_id X := by
    apply OrientedCoverWithNormal.Change.ext
    rw [inducedCoverMap_top]
    change Cylinder.vertical (restriction (𝟙 X)) = Arrow.refl _
    rw [show restriction (𝟙 X) = Homeomorph.refl _ from Homeomorph.ext (fun x => onZero_id x),
      Cylinder.vertical_refl]
  map_comp p q := by
    apply OrientedCoverWithNormal.Change.ext
    change (inducedCoverMap e (p ≫ q)).germ.top = (inducedCoverMap e p).germ.top.trans (inducedCoverMap e
      q).germ.top
    rw [inducedCoverMap_top, inducedCoverMap_top, inducedCoverMap_top]
    apply Arrow.mk_eq.mpr
    intro _ _
    exact Eventually.of_forall fun x => Prod.ext rfl (onZero_comp p q x.2)

theorem inducedCoverMap_injective : Function.Injective (inducedCoverMap e (X := X) (Y := Y)) := by
  intro p q h
  apply onZero_ext
  intro x
  have ht := congrArg (fun u : coverWithNormal e X ⟶ coverWithNormal e Y => u.germ.top) h
  rw [inducedCoverMap_top, inducedCoverMap_top] at ht
  have hw := congrArg (fun u => Arrow.onSlice u (Cylinder.zeroHomeomorph _ x)) ht
  exact (Cylinder.zeroHomeomorph _).injective hw

instance toOrientedCover_faithful :
    (toOrientedCover.{r,l,u,v,m,j,a} (V := V) (b := b) e).Faithful where
  map_injective {X Y p q} hpq := inducedCoverMap_injective e (X := X) (Y := Y) (a₁ := p) (a₂ := q) hpq

end Wormholes.PinPlus.PinC.Collar
