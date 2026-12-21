module

public import Wormholes.PinCCollarCoverFunctor
public import Wormholes.PinCCoframeComparison

/-!
# The Hermitian structure on the cover of a Pinᶜ collar

The isomorphisms considered here preserve the time coordinate.
The map ρ_B : B ⟶ B̄^∨ sends t to −t. We check naturality on maps
of bundles before passing to germs.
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

variable (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

local notation "conjugateBoundary" => OrientedCoverWithNormal.bar V
local notation "reverseArrowOfTime" => OrientedCoverWithNormal.reverseArrowOfTime V

def reflect (X : Collar V L b) : X.Total ≃ₜ X.Total :=
  X.tube.reflect X.base X.hb unitVector he hL X.unitDet X.unitNormal

theorem reflect_natural (p : X ⟶ Y) (x : X.Total) :
    p.map (reflect unitVector he hL X x) = reflect unitVector he hL Y (p.map x) := by
  obtain ⟨f,d,_,ho,hn,hd⟩ := p.valid
  rw [← hd]
  exact d.onStrip_reflect X.base X.hb Y.base Y.hb unitVector he hL X.unitDet X.unitNormal Y.unitDet
    Y.unitNormal ho hn x

def rho (X : Collar V L b) : OrientedCoverWithNormal.Hermitian (coverWithNormal unitVector X) :=
  rhoOnCover X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    unitVector he hL X.unitDet X.unitNormal

theorem rho_natural (p : X ⟶ Y) :
    inducedCoverMap unitVector p ≫ rho unitVector he hL Y =
      rho unitVector he hL X ≫ (reverseArrowOfTime).map ((conjugateBoundary).map (inducedCoverMap unitVector p)) := by
  obtain ⟨f,d,hf,ho,hn,hd⟩ := p.valid
  rw [inducedCoverMap_eq unitVector p d hf ho hn hd]
  exact d.inducedCoverMap_natural X.base X.hb Y.base Y.hb unitVector he hL X.unitDet X.unitNormal Y.unitDet
    Y.unitNormal hf ho hn

def hermitian (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1) :
    toOrientedCover.{r,l,u,v,m,j,a} (V := V) (b := b) unitVector ⟶
      toOrientedCover (V := V) (b := b) unitVector ⋙ conjugateBoundary ⋙ reverseArrowOfTime where
  app X := rho unitVector he hL X
  naturality _ _ p := rho_natural unitVector he hL p

theorem rho_lift (X : Collar V L b) :
    X.tube.HasReflectionLift X.base X.hb unitVector X.unitDet X.unitNormal (rho unitVector he hL X).germ.top :=
  (X.tube.hasReflectionLift_iff X.base X.hb unitVector he hL X.unitDet X.unitNormal X.symmetry X.timeNormal
    _).mpr rfl

theorem rho_unique (X : Collar V L b) (u : OrientedCoverWithNormal.Hermitian (coverWithNormal unitVector X))
    (hu : X.tube.HasReflectionLift X.base X.hb unitVector X.unitDet X.unitNormal u.germ.top) :
    u = rho unitVector he hL X :=
  OrientedCoverWithNormal.Change.ext
    ((X.tube.hasReflectionLift_iff X.base X.hb unitVector he hL X.unitDet X.unitNormal X.symmetry X.timeNormal
      _).mp hu)

theorem hermitian_unique (η :
    toOrientedCover.{r,l,u,v,m,j,a} (V := V) (b := b) unitVector ⟶
      toOrientedCover (V := V) (b := b) unitVector ⋙ conjugateBoundary ⋙ reverseArrowOfTime)
    (hη : ∀ X : Collar.{r,l,u,v,m,j,a} V L b, X.tube.HasReflectionLift X.base X.hb unitVector X.unitDet
      X.unitNormal (η.app X).germ.top) :
    η = hermitian (V := V) (b := b) unitVector he hL :=
  NatTrans.ext (funext fun X => rho_unique unitVector he hL X _ (hη X))

end Wormholes.PinPlus.PinC.Collar
