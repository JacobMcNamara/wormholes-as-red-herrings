module

public import Wormholes.SourceEmpty
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Disjoint unions on the smooth site

The two open summands jointly cover the sum and meet in the empty
manifold. Their inclusion square over the empty manifold is also a
pushout. The Boolean family records the two covering arrows together
for use in descent.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory CategoryTheory.Limits Filter Set
open scoped Manifold ContDiff Topology

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
    (X Y : Spacetime.{u} smoothModel)

def inl : X ⟶ sum X Y where
  toFun := Sum.inl
  etale x := by
    let A := Region.piece (rule smoothModel) (i := X) {x} isCompact_singleton
    have h := exists_image_iso (A := A) (Y := sum X Y) Sum.inl ContMDiff.inl isOpen_range_inl
      (fun z => ⟨Sum.elim id (fun _ => z),fun _ => rfl,contMDiff_id.sumElim contMDiff_const⟩)
    exact (h.choose x (mem_singleton _)).self_of_nhds

def inr : Y ⟶ sum X Y where
  toFun := Sum.inr
  etale y := by
    let B := Region.piece (rule smoothModel) (i := Y) {y} isCompact_singleton
    have h := exists_image_iso (A := B) (Y := sum X Y) Sum.inr ContMDiff.inr isOpen_range_inr
      (fun z => ⟨Sum.elim (fun _ => z) id,fun _ => rfl,contMDiff_const.sumElim contMDiff_id⟩)
    exact (h.choose y (mem_singleton _)).self_of_nhds

@[simp] theorem inl_apply (x : X.space) : inl X Y x = Sum.inl x := rfl
@[simp] theorem inr_apply (y : Y.space) : inr X Y y = Sum.inr y := rfl

instance inl_mono : Mono (inl X Y) where
  right_cancellation {Z} _ _ e :=
    hom_ext fun z => Sum.inl.inj (congrArg (fun f : Z ⟶ sum X Y => f z) e)

instance inr_mono : Mono (inr X Y) where
  right_cancellation {Z} _ _ e :=
    hom_ext fun z => Sum.inr.inj (congrArg (fun f : Z ⟶ sum X Y => f z) e)

def sumFamily (i : Bool) : Spacetime.{u} smoothModel := Bool.rec X Y i

def sumIncl : ∀ i, sumFamily X Y i ⟶ sum X Y
  | false => inl X Y
  | true => inr X Y

instance sumIncl_mono (i : Bool) : Mono (sumIncl X Y i) := by
  cases i
  · exact inl_mono X Y
  · exact inr_mono X Y

theorem sum_cover : Sieve.ofArrows (sumFamily X Y) (sumIncl X Y) ∈ site smoothModel (sum X Y) := by
  apply (mem_site_iff _).mpr
  rintro (x | y)
  · exact ⟨X,inl X Y,Sieve.ofArrows_mk (sumFamily X Y) (sumIncl X Y) false,x,rfl⟩
  · exact ⟨Y,inr X Y,Sieve.ofArrows_mk (sumFamily X Y) (sumIncl X Y) true,y,rfl⟩

local notation "𝟘ₛ" => Wormholes.Source.emptyInitial smoothModel
local notation "ι₁" => sumIncl X Y false
local notation "ι₂" => sumIncl X Y true

theorem sum_square : 𝟘ₛ.to X ≫ ι₁ = 𝟘ₛ.to Y ≫ ι₂ := 𝟘ₛ.hom_ext _ _

theorem sum_pullback : IsPullback (𝟘ₛ.to X) (𝟘ₛ.to Y) ι₁ ι₂ := by
  have absurdPt (s : PullbackCone ι₁ ι₂) (x : s.pt.space) : False := by
    have e := congrArg (fun f : s.pt ⟶ sum X Y => f x) s.condition
    change Sum.inl (s.fst x) = Sum.inr (s.snd x) at e
    cases e
  let lift (s : PullbackCone ι₁ ι₂) : s.pt ⟶ empty smoothModel :=
    ⟨fun x => (absurdPt s x).elim,fun x => (absurdPt s x).elim⟩
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk (sum_square X Y) lift
    (fun s => hom_ext fun x => (absurdPt s x).elim)
    (fun s => hom_ext fun x => (absurdPt s x).elim)
    (fun s _ _ _ => hom_ext fun x => (absurdPt s x).elim))

private theorem etale_at_image {A B C : Spacetime.{u} smoothModel} (k : B.space → C.space)
    (i : A ⟶ B) (f : A ⟶ C) (h : ∀ x, k (i x) = f x) (x : A.space) :
    IsLocalDiffeomorphAt smoothModel smoothModel ∞ k (i x) := by
  let a := i.etale x
  apply Rule.etale_congr (a.localInverse_isLocalDiffeomorphAt.comp smoothModel _ (f.etale _))
  filter_upwards [a.localInverse_eventuallyEq_right] with y hy
  exact (h (a.localInverse y)).symm.trans (congrArg k hy)

def sumDesc {Z : Spacetime.{u} smoothModel} (f : X ⟶ Z) (g : Y ⟶ Z) : sum X Y ⟶ Z where
  toFun := Sum.elim f.toFun g.toFun
  etale := by
    rintro (x | y)
    · exact etale_at_image (Sum.elim f.toFun g.toFun) (inl X Y) f (fun _ => rfl) x
    · exact etale_at_image (Sum.elim f.toFun g.toFun) (inr X Y) g (fun _ => rfl) y

theorem sum_pushout : IsPushout (𝟘ₛ.to X) (𝟘ₛ.to Y) ι₁ ι₂ := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (sum_square X Y)
    (fun s => sumDesc X Y s.inl s.inr) (fun _ => rfl) (fun _ => rfl) ?_)
  intro s m l r
  apply hom_ext
  rintro (x | y)
  · exact congrArg (fun f : X ⟶ s.pt => f x) l
  · exact congrArg (fun f : Y ⟶ s.pt => f y) r

end Wormholes.Spatial.Germ.Spacetime
