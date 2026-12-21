module

public import Wormholes.SourceGermSum
public import Wormholes.SpatialGluingAlongUnion

/-!
# Maps out of a disjoint union before passing to germs

Two 𝓧-preserving local diffeomorphisms into the same 𝓧-manifold,
each mapping its subset into the subset of the target, define such a
map on the disjoint union. Its restrictions determine it uniquely.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {X Y X' Y' T : sources.GermRep}

local notation "sumCone" => Source.sumCone X.ambient Y.ambient

def pair (f : X ⟶ T) (g : Y ⟶ T) : sum X Y ⟶ T where
  arrow := (sumCone).desc f.arrow g.arrow
  valid := by
    rintro _ (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
    · change ((sumCone).leftMap ≫ (sumCone).desc f.arrow g.arrow).base x ∈ T.carrier
      rw [(sumCone).desc_left]
      exact f.valid hx
    · change ((sumCone).rightMap ≫ (sumCone).desc f.arrow g.arrow).base y ∈ T.carrier
      rw [(sumCone).desc_right]
      exact g.valid hy

@[reassoc (attr := simp)] theorem pair_left (f : X ⟶ T) (g : Y ⟶ T) :
    sumLeft X Y ≫ pair f g = f := by
  apply hom_ext
  rw [comp_arrow, sumLeft_arrow]
  exact (sumCone).desc_left _ _

@[reassoc (attr := simp)] theorem pair_right (f : X ⟶ T) (g : Y ⟶ T) :
    sumRight X Y ≫ pair f g = g := by
  apply hom_ext
  rw [comp_arrow, sumRight_arrow]
  exact (sumCone).desc_right _ _

theorem sum_ext {f g : sum X Y ⟶ T} (hl : sumLeft X Y ≫ f = sumLeft X Y ≫ g)
    (hr : sumRight X Y ≫ f = sumRight X Y ≫ g) : f = g := by
  have el := congrArg Hom.arrow hl
  have er := congrArg Hom.arrow hr
  rw [comp_arrow, comp_arrow, sumLeft_arrow] at el
  rw [comp_arrow, comp_arrow, sumRight_arrow] at er
  exact hom_ext ((sumCone).ext el er)

theorem pair_base (f : X ⟶ T) (g : Y ⟶ T) :
    (pair f g).arrow.base.toFun = Sum.elim f.arrow.base.toFun g.arrow.base.toFun := by
  funext z
  change X.ambient.base.space ⊕ Y.ambient.base.space at z
  cases z with
  | inl x => exact congrArg (fun k : X ⟶ T => k.arrow.base x) (pair_left f g)
  | inr y => exact congrArg (fun k : Y ⟶ T => k.arrow.base y) (pair_right f g)

def sumMap (f : X ⟶ X') (g : Y ⟶ Y') : sum X Y ⟶ sum X' Y' :=
  pair (f ≫ sumLeft X' Y') (g ≫ sumRight X' Y')

@[reassoc (attr := simp)] theorem sumMap_left (f : X ⟶ X') (g : Y ⟶ Y') :
    sumLeft X Y ≫ sumMap f g = f ≫ sumLeft X' Y' :=
  pair_left _ _

@[reassoc (attr := simp)] theorem sumMap_right (f : X ⟶ X') (g : Y ⟶ Y') :
    sumRight X Y ≫ sumMap f g = g ≫ sumRight X' Y' :=
  pair_right _ _

theorem sumMap_base (f : X ⟶ X') (g : Y ⟶ Y') :
    (sumMap f g).arrow.base.toFun = Sum.map f.arrow.base.toFun g.arrow.base.toFun := by
  funext z
  change X.ambient.base.space ⊕ Y.ambient.base.space at z
  cases z with
  | inl x => exact congrArg (fun k : X ⟶ sum X' Y' => k.arrow.base x) (sumMap_left f g)
  | inr y => exact congrArg (fun k : Y ⟶ sum X' Y' => k.arrow.base y) (sumMap_right f g)

theorem sumMap_shrink {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : shrink sources f) (hg : shrink sources g) :
    shrink sources (sumMap f g) := by
  change Function.Injective (sumMap f g).arrow.base.toFun ∧
    Set.SurjOn (sumMap f g).arrow.base.toFun (sum X Y).carrier (sum X' Y').carrier
  rw [sumMap_base]
  refine ⟨hf.1.sumMap hg.1,?_⟩
  rintro _ (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
  · obtain ⟨z,hz,rfl⟩ := hf.2 hx
    exact ⟨Sum.inl z,Or.inl ⟨z,hz,rfl⟩,rfl⟩
  · obtain ⟨z,hz,rfl⟩ := hg.2 hy
    exact ⟨Sum.inr z,Or.inr ⟨z,hz,rfl⟩,rfl⟩

end Wormholes.Source.SmoothStack.GermRep
