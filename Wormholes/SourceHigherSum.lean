module

public import Wormholes.SourceHigherGerm
public import Wormholes.SourceGermIntersectionSum
public import TauCeti.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Homotopies over two disjoint components

Restriction from a disjoint union compares its space of identifications
with a product. Only injectivity on connected components enters here.
A homotopy left inverse to the comparison suffices, as in descent for
disjoint opens. No analogous injectivity is required on overlapping opens.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite SSet Wormholes.Spatial.Germ

namespace SimplicialLifts
universe u v w z
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  {P : C ⥤ D} (S : SimplicialLifts P) {W X Y Z : C}

/-- The comparison to the product of the two spaces of restrictions. -/
def compare (Y : C) (f : P.obj X ⟶ P.obj Y) (i : W ⟶ X) (j : Z ⟶ X) :=
  CartesianMonoidalCategory.lift
    ((S.space Y).map (CostructuredArrow.homMk' (CostructuredArrow.mk (S := P) f) i).op)
    ((S.space Y).map (CostructuredArrow.homMk' (CostructuredArrow.mk (S := P) f) j).op)

theorem related_iff {p q : X ⟶ Y} {f : P.obj X ⟶ P.obj Y}
    (hp : P.map p = f) (hq : P.map q = f) :
    S.Related p q ↔
      π₀.mk (S.vertex Y (.mk f) ⟨p,hp⟩) = π₀.mk (S.vertex Y (.mk f) ⟨q,hq⟩) := by
  refine ⟨?_,fun e => ⟨f,hp,hq,e⟩⟩
  subst f
  rintro ⟨_,rfl,_,he⟩
  exact he

private theorem restriction_eq {p q : X ⟶ Y} {f : P.obj X ⟶ P.obj Y}
    (hp : P.map p = f) (hq : P.map q = f) (i : W ⟶ X)
    (h : S.Related (i ≫ p) (i ≫ q)) :
    let r := (S.space Y).map (CostructuredArrow.homMk' (CostructuredArrow.mk (S := P) f) i).op
    π₀.mk (r.app _ (S.vertex Y (.mk f) ⟨p,hp⟩)) =
      π₀.mk (r.app _ (S.vertex Y (.mk f) ⟨q,hq⟩)) := by
  dsimp only
  rw [S.natural, S.natural]
  exact (S.related_iff (p := i ≫ p) (q := i ≫ q) (f := P.map i ≫ f) (by rw [P.map_comp, hp])
    (by rw [P.map_comp, hq])).mp h

theorem related_of_compare {p q : X ⟶ Y} (e : P.map p = P.map q)
    (i : W ⟶ X) (j : Z ⟶ X)
    (hc : Function.Injective (mapπ₀ (S.compare Y (P.map q) i j)))
    (hl : S.Related (i ≫ p) (i ≫ q)) (hr : S.Related (j ≫ p) (j ≫ q)) :
    S.Related p q := by
  apply (S.related_iff e rfl).mpr
  apply hc
  apply (π₀ProdEquiv _ _).injective
  rw [mapπ₀_mk, mapπ₀_mk, π₀ProdEquiv_mk, π₀ProdEquiv_mk]
  exact Prod.ext (S.restriction_eq e rfl i hl) (S.restriction_eq e rfl j hr)

end SimplicialLifts

namespace SmoothStack
universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {lifts : sources.LiftSpaces}

/-- Restrict the identification to each open summand. -/
def sumComparison (lifts : sources.LiftSpaces) (X Y T : sources.XManifold)
    (f : (sumCone X Y).apex.base ⟶ T.base) :=
  lifts.compare (X := (sumCone X Y).apex) T f (sumCone X Y).leftMap (sumCone X Y).rightMap

/-- The component of an identification on a disjoint union is determined
by its two restrictions. -/
def SeparatedOnSums (lifts : sources.LiftSpaces) : Prop :=
  ∀ (X Y T : sources.XManifold) (f : (sumCone X Y).apex.base ⟶ T.base),
    Function.Injective (mapπ₀ (sumComparison lifts X Y T f))

/-- Disjoint descent up to simplicial homotopy implies the separation
condition. Only the left inverse of the restriction map is needed. -/
theorem SeparatedOnSums.of_homotopy_retraction (h : ∀ (X Y T : sources.XManifold)
    (f : (sumCone X Y).apex.base ⟶ T.base),
    ∃ r, Nonempty (SSet.Homotopy (sumComparison lifts X Y T f ≫ r) (𝟙 _))) :
    SeparatedOnSums lifts := by
  intro X Y T f
  obtain ⟨r,⟨hr⟩⟩ := h X Y T f
  have k : Function.LeftInverse (mapπ₀ r) (mapπ₀ (sumComparison lifts X Y T f)) := by
    intro x
    rw [← mapπ₀_comp_apply,hr.mapπ₀_eq,mapπ₀_id_apply]
  exact k.injective

/-- In particular, a strict product comparison suffices. -/
theorem SeparatedOnSums.of_iso (h : ∀ (X Y T : sources.XManifold)
    (f : (sumCone X Y).apex.base ⟶ T.base), IsIso (sumComparison lifts X Y T f)) :
    SeparatedOnSums lifts := by
  intro X Y T f
  let _ := h X Y T f
  exact ((isIso_iff_bijective _).mp (π₀Functor.map_isIso (sumComparison lifts X Y T f))).injective

namespace GermRep
variable {X Y T : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

theorem related_pair (hs : SeparatedOnSums lifts)
    {p q : X ⟶ T} {r l : Y ⟶ T} (h : lifts.Related p.arrow q.arrow)
    (d : lifts.Related r.arrow l.arrow) : lifts.Related (pair p r).arrow (pair q l).arrow := by
  have he : (pair p r).arrow.base = (pair q l).arrow.base := by
    have hp : p.arrow.base = q.arrow.base := h.base
    have hr : r.arrow.base = l.arrow.base := d.base
    apply Spacetime.Hom.ext
    rw [pair_base,pair_base,hp,hr]
    exact fun _ => rfl
  let c := sumCone X.ambient Y.ambient
  apply lifts.related_of_compare he c.leftMap c.rightMap (hs X.ambient Y.ambient T.ambient _)
  · change lifts.Related (c.leftMap ≫ c.desc p.arrow r.arrow) (c.leftMap ≫ c.desc q.arrow l.arrow)
    rwa [c.desc_left,c.desc_left]
  · change lifts.Related (c.rightMap ≫ c.desc p.arrow r.arrow) (c.rightMap ≫ c.desc q.arrow l.arrow)
    rwa [c.desc_right,c.desc_right]

theorem Homotopic.sum_desc (hs : SeparatedOnSums lifts)
    {a b : germOf X ⟶ germOf T} {c d : germOf Y ⟶ germOf T}
    (h : Homotopic lifts a b) (k : Homotopic lifts c d)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier) :
    Homotopic lifts (X := sum X Y) ((germSumCone hx hy).desc a c) ((germSumCone hx hy).desc b d) := by
  obtain ⟨U,u,hu,p,q,ha,hb,e⟩ := h
  obtain ⟨V,v,hv,r,l,hc,hd,m⟩ := k
  exact ⟨sum U V,sumMap u v,sumMap_shrink hu hv,pair p r,pair q l,
    sum_desc_rep hx hy hu hv ha hc, sum_desc_rep hx hy hu hv hb hd,related_pair hs e m⟩

end GermRep
end SmoothStack
end Wormholes.Source
