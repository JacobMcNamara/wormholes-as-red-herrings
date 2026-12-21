module

public import Wormholes.SourceEnrichedPost
public import Mathlib.CategoryTheory.Quotient

/-!
# Homotopy congruence of germs of spacetime

Represent a postcomposition on a neighborhood in the target.
Cartesian lifting transfers both representatives of the original
homotopy to that neighborhood after a common shrinking. The resulting
quotient category therefore identifies exactly the homotopic 𝓧-preserving
germs. This quotient is taken after forming the original germ category.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothPresentation

open CategoryTheory SmoothStack.GermRep

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  (A : SmoothPresentation.{u,v,h,v',u'} smoothModel)
  {X Y Z : A.stack.GermRep}

local notation "germFunctor" => germs A.stack
local notation "germOf" => Functor.obj (germs A.stack)

private theorem factor_related {W : A.stack.GermRep}
    {p q : X ⟶ Y} (h : A.liftSpaces.Related p.arrow q.arrow) (s : W ⟶ Y)
    (i : X ⟶ W) (hi : p = i ≫ s) :
    ∃ j : X ⟶ W, q = j ≫ s ∧ A.liftSpaces.Related i.arrow j.arrow := by
  subst p
  have e : i.arrow.base ≫ s.arrow.base = q.arrow.base := h.base
  obtain ⟨a,⟨ha,he⟩,_⟩ := factor_base q.arrow s.arrow i.arrow.base e
  let j : X ⟶ W := ⟨a,fun x hx => by rw [ha]; exact i.valid hx⟩
  have hj : q = j ≫ s := hom_ext he.symm
  rw [hj,comp_arrow,comp_arrow] at h
  exact ⟨j,hj,(A.related_post_iff s.arrow (p := i.arrow) (q := j.arrow) ha.symm).mp h⟩

/-- Postcomposition by an arbitrary germ preserves homotopy of the 𝓧-identification. -/
theorem homotopic_post {f g : germOf X ⟶ germOf Y}
    (h : Homotopic A.liftSpaces f g) (m : germOf Y ⟶ germOf Z) :
    Homotopic A.liftSpaces (f ≫ m) (g ≫ m) := by
  obtain ⟨T,t,ht,p,q,hp,hq,e⟩ := h
  obtain ⟨U,s,hs,r,hr⟩ := representative m
  obtain ⟨V,v,hv,i,hi⟩ := pull_shrink p s hs
  obtain ⟨j,hj,d⟩ := A.factor_related (p := v ≫ p) (q := v ≫ q) (e.pre v.arrow) s i hi
  refine ⟨V,v ≫ t,(shrink A.stack).comp_mem _ _ hv ht,i ≫ r,j ≫ r,?_,?_,?_⟩
  · rw [Functor.map_comp,Category.assoc,← Category.assoc ((germFunctor).map t),hp,
      ← Category.assoc,← Functor.map_comp,hi,Functor.map_comp,Category.assoc,hr,
      Functor.map_comp]
  · rw [Functor.map_comp,Category.assoc,← Category.assoc ((germFunctor).map t),hq,
      ← Category.assoc,← Functor.map_comp,hj,Functor.map_comp,Category.assoc,hr,
      Functor.map_comp]
  · exact (A.related_post_iff r.arrow (p := i.arrow) (q := j.arrow) d.base).mpr d

theorem homotopic_comp {f g : germOf X ⟶ germOf Y} {m k : germOf Y ⟶ germOf Z}
    (h : Homotopic A.liftSpaces f g) (d : Homotopic A.liftSpaces m k) :
    Homotopic A.liftSpaces (f ≫ m) (g ≫ k) :=
  (A.homotopic_post h m).trans (d.pre g)

/-- The relation on all arrows of the localization. -/
def germRelation : HomRel (shrink A.stack).Localization :=
  fun X Y f g => Homotopic A.liftSpaces
    (X := (Localization.Construction.objEquiv (shrink A.stack)).symm X)
    (Y := (Localization.Construction.objEquiv (shrink A.stack)).symm Y) f g

instance germCongruence : Congruence A.germRelation where
  comp_left := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ ⟨⟨Z⟩⟩ f g k h
    exact Homotopic.pre (lifts := A.liftSpaces) (W := X) (X := Y) (Y := Z) h f
  comp_right := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ ⟨⟨Z⟩⟩ f g k h
    exact A.homotopic_post (X := X) (Y := Y) (Z := Z) h k
  equivalence := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩
    change _root_.Equivalence (Homotopic (X := X) (Y := Y) A.liftSpaces)
    exact ⟨Homotopic.refl,fun h => h.symm,fun h k => h.trans k⟩

/-- Projecting to the quotient does not add identifications beyond
homotopy over a fixed smooth germ. -/
theorem map_eq_iff_homotopic (f g : germOf X ⟶ germOf Y) :
    (Quotient.functor A.germRelation).map f = (Quotient.functor A.germRelation).map g ↔
      Homotopic A.liftSpaces f g :=
  Quotient.functor_map_eq_iff A.germRelation f g

end Wormholes.Source.SmoothPresentation
