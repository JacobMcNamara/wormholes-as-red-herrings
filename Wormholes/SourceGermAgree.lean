module

public import Wormholes.SourceGermChart

/-!
# Checking equality of germ representatives on a common open set

The open domains of two representatives may differ. Agreement is an
equality of 𝓧-preserving local diffeomorphisms after restriction to some common open
neighborhood of the subset.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {M : sources.XManifold} {K L N : Set M.base.space}
  {U V W : Opens M.base.space}

theorem refineOpen_same (h : U ≤ V) :
    refineOpen M (Set.Subset.refl K) h ≫ (onSet M K).incl V = (onSet M K).incl U :=
  hom_ext (withinOpen_enter h)

namespace Chart

variable (p q : Chart M K Y)

theorem app_germ (h : U ≤ p.dom) :
    (germs sources).map ((onSet M K).incl U) ≫ p.germ =
      (germs sources).map (refineOpen M (Set.Subset.refl K) h ≫ p.leg) := by
  rw [← refineOpen_same h, Functor.map_comp, Category.assoc, p.incl_germ, Functor.map_comp]

theorem equal_of_agree (hu : K ⊆ U) (a : U ≤ p.dom) (b : U ≤ q.dom)
    (e : withinOpen M a ≫ p.app = withinOpen M b ≫ q.app) : p.germ = q.germ := by
  let _ := shrink_iso _ ((onSet M K).incl_shrink U hu)
  apply (cancel_epi ((germs sources).map ((onSet M K).incl U))).mp
  rw [p.app_germ a, q.app_germ b]
  exact congrArg (germs sources).map (hom_ext e)

private theorem equality_on_refinement
    (a : U ≤ p.dom) (b : U ≤ q.dom) (hu : K ⊆ U) (e : p.germ = q.germ) :
    ∃ (V : Opens M.base.space) (_ : K ⊆ V) (c : V ≤ U),
      withinOpen M (c.trans a) ≫ p.app = withinOpen M (c.trans b) ≫ q.app := by
  have hh := (p.app_germ a).symm.trans ((congrArg
    (fun f => (germs sources).map ((onSet M K).incl U) ≫ f) e).trans (q.app_germ b))
  obtain ⟨T,s,hs,hg⟩ := (map_eq_iff _ _).mp hh
  have ht := (shrink sources).comp_mem _ _ hs ((onSet M K).incl_shrink U hu)
  obtain ⟨V,hv,k,hk⟩ := shrink_refine _ ht
  have c : V ≤ U := by
    intro x hx
    let y : V := ⟨x,hx⟩
    have hy := (s.arrow.base (k.arrow.base y)).property
    have he : (s.arrow.base (k.arrow.base y)).val = x :=
      congrArg (fun t : (onSet M K).patch V ⟶ onSet M K => t.arrow.base y) hk
    exact he ▸ hy
  have he : k ≫ s = refineOpen M (Set.Subset.refl K) c := by
    apply (cancel_mono ((onSet M K).incl U)).mp
    rw [Category.assoc, hk, refineOpen_same]
  have het := congrArg (fun z => k ≫ z) hg
  rw [← Category.assoc k s, he, ← Category.assoc k s, he] at het
  have he' : withinOpen M c ≫ withinOpen M a ≫ p.app =
      withinOpen M c ≫ withinOpen M b ≫ q.app := congrArg Hom.arrow het
  exact ⟨V,hv,c, by simpa only [withinOpen_comp_assoc] using he'⟩

theorem germ_eq_iff :
    p.germ = q.germ ↔ ∃ (W : Opens M.base.space) (_ : K ⊆ W)
      (a : W ≤ p.dom) (b : W ≤ q.dom),
      withinOpen M a ≫ p.app = withinOpen M b ≫ q.app := by
  constructor
  · intro e
    obtain ⟨W,hw,c,h⟩ := p.equality_on_refinement q inf_le_left inf_le_right
      (fun _ hx => ⟨p.covers hx, q.covers hx⟩) e
    exact ⟨W,hw,_,_,h⟩
  · rintro ⟨W,hw,a,b,e⟩
    exact p.equal_of_agree q hw a b e

end Chart

end Wormholes.Source.SmoothStack.GermRep
