module

public import Wormholes.SourceGermRep

/-!
# A germ of spacetime along a subset (§3.1)

For B ⊆ N, invert the inclusions of smaller neighborhoods of B
(`shrink`). The resulting localization remembers just the germ
of spacetime along B. By `open_representative` a map of germs is
represented by an 𝓧-preserving local diffeomorphism defined on a
neighborhood of B. By `map_eq_iff_open` two representatives give
the same map precisely when they agree on a common neighborhood,
including the identification of the 𝓧-structures.

A map from the germ along B to the germ along D need only send B
into D. For compact B, `isIso_iff_bijective` in `SourceGermInjective`
characterizes 𝓧-isomorphisms of germs by bijectivity from B to D.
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

theorem pull_shrink (f : X ⟶ Z) (s : Y ⟶ Z) (hs : shrink sources s) :
    ∃ (T : sources.GermRep) (t : T ⟶ X) (_ : shrink sources t) (g : T ⟶ Y), t ≫ f = g ≫ s := by
  let U : Opens X.ambient.base.space :=
    ⟨f.arrow.base.toFun ⁻¹' Set.range s.arrow.base.toFun,
      (Spacetime.open_range _).preimage f.arrow.base.continuous⟩
  have h : X.carrier ⊆ U := by
    intro x hx
    obtain ⟨y,_,he⟩ := hs.2 (f.valid hx)
    exact ⟨y,he⟩
  obtain ⟨g,hg,_⟩ := factor (X.incl U ≫ f) s hs (fun x => x.property)
  exact ⟨_,X.incl U, X.incl_shrink U h,g,hg.symm⟩

instance calculus (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) :
    (shrink sources).HasRightCalculusOfFractions where
  id_mem _ := ⟨fun _ _ e => e,fun x hx => ⟨x,hx,rfl⟩⟩
  comp_mem _ _ hf hg := ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩
  exists_rightFraction _ _ φ := by
    obtain ⟨_,t,ht,g,hg⟩ := pull_shrink φ.f φ.s φ.hs
    exact ⟨⟨t,ht,g⟩,hg⟩
  ext _ _ _ f g s hs e := by
    let _ := mono_of_injective s hs.1
    exact ⟨_, 𝟙 _, ⟨fun _ _ h => h, fun x hx => ⟨x,hx,rfl⟩⟩,
      congrArg (fun l => 𝟙 _ ≫ l) ((cancel_mono s).mp e)⟩

/-- Pass from an ambient 𝓧-manifold with distinguished subset
to its germ of spacetime along that subset. -/
abbrev germs (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) := (shrink sources).Q

theorem shrink_iso (s : X ⟶ Y) (hs : shrink sources s) : IsIso ((germs sources).map s) :=
  Localization.inverts (germs sources) (shrink sources) _ hs

theorem representative (f : (germs sources).obj X ⟶ (germs sources).obj Y) :
    ∃ (T : sources.GermRep) (s : T ⟶ X) (_ : shrink sources s) (g : T ⟶ Y),
      (germs sources).map s ≫ f = (germs sources).map g := by
  obtain ⟨φ,rfl⟩ := Localization.exists_rightFraction (germs sources) (shrink sources) f
  exact ⟨_,φ.s,φ.hs,φ.f,φ.map_s_comp_map _ _⟩

theorem map_eq_iff (f g : X ⟶ Y) :
    (germs sources).map f = (germs sources).map g ↔
      ∃ (T : sources.GermRep) (s : T ⟶ X) (_ : shrink sources s), s ≫ f = s ≫ g :=
  MorphismProperty.map_eq_iff_precomp (germs sources) (shrink sources) f g

/-- Replace an arbitrary neighborhood embedding by the canonical restriction
to its open image. -/
theorem shrink_refine (s : X ⟶ Y) (hs : shrink sources s) :
    ∃ (U : Opens Y.ambient.base.space) (_ : Y.carrier ⊆ U)
      (k : Y.patch U ⟶ X), k ≫ s = Y.incl U := by
  let U : Opens Y.ambient.base.space :=
    ⟨Set.range s.arrow.base.toFun, Spacetime.open_range _⟩
  have h : Y.carrier ⊆ U := by
    intro y hy
    obtain ⟨x,_,he⟩ := hs.2 hy
    exact ⟨x,he⟩
  obtain ⟨k,hk,_⟩ := factor (Y.incl U) s hs fun x => x.property
  exact ⟨U,h,k,hk⟩

theorem open_representative (f : (germs sources).obj X ⟶ (germs sources).obj Y) :
    ∃ (U : Opens X.ambient.base.space) (_ : X.carrier ⊆ U) (g : X.patch U ⟶ Y),
      (germs sources).map (X.incl U) ≫ f = (germs sources).map g := by
  obtain ⟨_,s,hs,g,hg⟩ := representative f
  obtain ⟨U,h,k,hk⟩ := shrink_refine s hs
  exact ⟨U,h,k ≫ g, by rw [← hk, Functor.map_comp, Category.assoc, hg, Functor.map_comp]⟩

theorem map_eq_iff_open (f g : X ⟶ Y) :
    (germs sources).map f = (germs sources).map g ↔
      ∃ (U : Opens X.ambient.base.space) (_ : X.carrier ⊆ U),
        X.incl U ≫ f = X.incl U ≫ g := by
  rw [map_eq_iff]
  constructor
  · rintro ⟨_,s,hs,e⟩
    obtain ⟨U,h,k,hk⟩ := shrink_refine s hs
    exact ⟨U,h,by rw [← hk, Category.assoc, e, Category.assoc]⟩
  · rintro ⟨U,h,e⟩
    exact ⟨_,_,X.incl_shrink U h,e⟩

end Wormholes.Source.SmoothStack.GermRep
