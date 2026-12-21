module

public import Wormholes.GermFrameAndGaugeCovers
public import Wormholes.GermCoverHermitianStructure

/-!
# Conjugation and reversal of the arrow of time with a gauge bundle

Both operations act on the oriented frame cover with its choice of
normal. The base space, the independent gauge bundle, the underlying
germs of spacetime and the two projections stay fixed.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.FrameAndGaugeCovers

open CategoryTheory

universe u v b g

variable {V : Type*} {X Y : FrameAndGaugeCovers.{u,v,b,g} V}

private theorem ext_projections {f h : X ⟶ Y}
    (hm : (toFrameCover V ⋙ OrientedCoverWithNormal.toCover V).map f =
      (toFrameCover V ⋙ OrientedCoverWithNormal.toCover V).map h)
    (hs : (toSpace V).map f = (toSpace V).map h)
    (hg : (toGauge V).map f = (toGauge V).map h) : f = h :=
  Change.ext ((OrientedCoverWithNormal.toCover V).map_injective hm) hs hg

def conjugate (X : FrameAndGaugeCovers.{u,v,b,g} V) : FrameAndGaugeCovers.{u,v,b,g} V :=
  { X with frame := X.frame.conjugate }

theorem conjugate_twice (X : FrameAndGaugeCovers.{u,v,b,g} V) : X.conjugate.conjugate = X := by
  rcases X with ⟨⟨c, o, n, hd, hn⟩, s, t, p, q⟩
  unfold conjugate OrientedCoverWithNormal.conjugate
  congr 2
  exact compl_compl _

def bar (V : Type*) : FrameAndGaugeCovers.{u,v,b,g} V ⥤ FrameAndGaugeCovers.{u,v,b,g} V where
  obj := conjugate
  map f := ⟨(OrientedCoverWithNormal.bar V).map f.frame, f.space, f.gauge, f.frameLift, f.gaugeLift⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem bar_involutive (V : Type*) : bar.{u,v,b,g} V ⋙ bar V = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (F := bar V ⋙ bar V) (G := 𝟭 _) (fun X => X.conjugate_twice) ?_
  intro X Y f
  apply ext_projections
  · erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change f.frame.germ = (𝟙 X.frame.cover) ≫ f.frame.germ ≫ 𝟙 Y.frame.cover
    rw [Category.id_comp, Category.comp_id]
  · erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change f.space = (Arrow.refl _).trans (f.space.trans (Arrow.refl _))
    rw [Arrow.refl_trans, Arrow.trans_refl]
  · erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change f.gauge = (Arrow.refl _).trans (f.gauge.trans (Arrow.refl _))
    rw [Arrow.refl_trans, Arrow.trans_refl]

theorem bar_interchange (X : FrameAndGaugeCovers.{u,v,b,g} V) :
    (bar V).map X.interchange = X.conjugate.interchange := rfl

theorem bar_toFrameCover (V : Type*) :
    bar.{u,v,b,g} V ⋙ toFrameCover V = toFrameCover V ⋙ OrientedCoverWithNormal.bar V := rfl

theorem bar_toSpace (V : Type*) : bar.{u,v,b,g} V ⋙ toSpace V = toSpace V := rfl

theorem bar_toGauge (V : Type*) : bar.{u,v,b,g} V ⋙ toGauge V = toGauge V := rfl

def doubleConjugation (X : FrameAndGaugeCovers.{u,v,b,g} V) : X ⟶ X.conjugate.conjugate :=
  eqToHom X.conjugate_twice.symm

theorem doubleConjugation_frame (X : FrameAndGaugeCovers.{u,v,b,g} V) : X.doubleConjugation.frame = X.frame.doubleConjugation := by
  change (toFrameCover V).map X.doubleConjugation = _
  rw [doubleConjugation, eqToHom_map]
  rfl

theorem doubleConjugation_space (X : FrameAndGaugeCovers.{u,v,b,g} V) :
    X.doubleConjugation.space = Arrow.refl X.space.slice := by
  change (toSpace V).map X.doubleConjugation = _
  rw [doubleConjugation, eqToHom_map]
  rfl

theorem doubleConjugation_gauge (X : FrameAndGaugeCovers.{u,v,b,g} V) :
    X.doubleConjugation.gauge = Arrow.refl X.gauge.slice := by
  change (toGauge V).map X.doubleConjugation = _
  rw [doubleConjugation, eqToHom_map]
  rfl

theorem doubleConjugation_ne_deck [Nonempty X.frame.cover.total.slice] :
    X.doubleConjugation ≠ X.interchange ≫ X.doubleConjugation := by
  intro h
  have he := congrArg (fun f : X ⟶ X.conjugate.conjugate => f.frame) h
  change X.doubleConjugation.frame = X.frame.interchange ≫ X.doubleConjugation.frame at he
  erw [doubleConjugation_frame] at he
  exact OrientedCoverWithNormal.doubleConjugation_ne_deck he

variable [AddCommGroup V]

def reversed (X : FrameAndGaugeCovers.{u,v,b,g} V) : FrameAndGaugeCovers.{u,v,b,g} V :=
  { X with frame := X.frame.reversed }

theorem reversed_twice (X : FrameAndGaugeCovers.{u,v,b,g} V) : X.reversed.reversed = X := by
  rcases X with ⟨⟨c, o, n, hd, hn⟩, s, t, p, q⟩
  unfold reversed OrientedCoverWithNormal.reversed
  congr 2
  funext x
  exact neg_neg _

def reverseArrowOfTime (V : Type*) [AddCommGroup V] :
    FrameAndGaugeCovers.{u,v,b,g} V ⥤ FrameAndGaugeCovers.{u,v,b,g} V where
  obj := reversed
  map f := ⟨(OrientedCoverWithNormal.reverseArrowOfTime V).map f.frame, f.space, f.gauge, f.frameLift, f.gaugeLift⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem reverseArrowOfTime_involutive (V : Type*) [AddCommGroup V] :
    reverseArrowOfTime.{u,v,b,g} V ⋙ reverseArrowOfTime V = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (F := reverseArrowOfTime V ⋙ reverseArrowOfTime V) (G := 𝟭 _) (fun X => X.reversed_twice) ?_
  intro X Y f
  apply ext_projections
  · erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change f.frame.germ = (𝟙 X.frame.cover) ≫ f.frame.germ ≫ 𝟙 Y.frame.cover
    rw [Category.id_comp, Category.comp_id]
  · erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change f.space = (Arrow.refl _).trans (f.space.trans (Arrow.refl _))
    rw [Arrow.refl_trans, Arrow.trans_refl]
  · erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    change f.gauge = (Arrow.refl _).trans (f.gauge.trans (Arrow.refl _))
    rw [Arrow.refl_trans, Arrow.trans_refl]

theorem reverseArrowOfTime_interchange (X : FrameAndGaugeCovers.{u,v,b,g} V) :
    (reverseArrowOfTime V).map X.interchange = X.reversed.interchange := rfl

theorem bar_reverseArrowOfTime (V : Type*) [AddCommGroup V] :
    bar.{u,v,b,g} V ⋙ reverseArrowOfTime V = reverseArrowOfTime V ⋙ bar V := rfl

theorem reverseArrowOfTime_toFrameCover (V : Type*) [AddCommGroup V] :
    reverseArrowOfTime.{u,v,b,g} V ⋙ toFrameCover V = toFrameCover V ⋙ OrientedCoverWithNormal.reverseArrowOfTime V := rfl

theorem reverseArrowOfTime_toSpace (V : Type*) [AddCommGroup V] :
    reverseArrowOfTime.{u,v,b,g} V ⋙ toSpace V = toSpace V := rfl

theorem reverseArrowOfTime_toGauge (V : Type*) [AddCommGroup V] :
    reverseArrowOfTime.{u,v,b,g} V ⋙ toGauge V = toGauge V := rfl

abbrev Hermitian (X : FrameAndGaugeCovers.{u,v,b,g} V) := X ⟶ X.conjugate.reversed

def reindex (h : X = Y) (f : Hermitian Y) : Hermitian X :=
  eqToHom h ≫ f ≫ eqToHom (congrArg (fun Z => Z.conjugate.reversed) h.symm)

theorem reindex_frame (h : X = Y) (f : Hermitian Y) :
    (reindex h f).frame = OrientedCoverWithNormal.reindex (congrArg frame h) f.frame := by
  cases h
  rfl

theorem reindex_space (h : X = Y) (f : Hermitian Y) :
    (toSpace V).map (reindex h f) =
      eqToHom (congrArg space h) ≫ (toSpace V).map f ≫ eqToHom (congrArg (fun Z => Z.conjugate.reversed.space) h.symm) := by
  cases h
  rfl

theorem reindex_gauge (h : X = Y) (f : Hermitian Y) :
    (toGauge V).map (reindex h f) =
      eqToHom (congrArg gauge h) ≫ (toGauge V).map f ≫ eqToHom (congrArg (fun Z => Z.conjugate.reversed.gauge) h.symm) := by
  cases h
  rfl

def comparison (f : Hermitian X)
    (g : X.conjugate.reversed ⟶ X.conjugate.conjugate.reversed.reversed) :
    X ⟶ X.conjugate.conjugate :=
  f ≫ g ≫ eqToHom X.conjugate.conjugate.reversed_twice

theorem comparison_frame (f : Hermitian X)
    (g : X.conjugate.reversed ⟶ X.conjugate.conjugate.reversed.reversed) :
    (comparison f g).frame = OrientedCoverWithNormal.comparison f.frame g.frame := by
  change (toFrameCover V).map (comparison f g) = _
  unfold comparison
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map]
  rfl

theorem comparison_space (f : Hermitian X)
    (g : X.conjugate.reversed ⟶ X.conjugate.conjugate.reversed.reversed) :
    (comparison f g).space = f.space.trans g.space := by
  change (toSpace V).map (comparison f g) = _
  unfold comparison
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map]
  change f.space.trans (g.space.trans (Arrow.refl _)) = _
  rw [Arrow.trans_refl]

theorem comparison_gauge (f : Hermitian X)
    (g : X.conjugate.reversed ⟶ X.conjugate.conjugate.reversed.reversed) :
    (comparison f g).gauge = f.gauge.trans g.gauge := by
  change (toGauge V).map (comparison f g) = _
  unfold comparison
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map]
  change f.gauge.trans (g.gauge.trans (Arrow.refl _)) = _
  rw [Arrow.trans_refl]

end Wormholes.Spatial.Germ.FrameAndGaugeCovers
