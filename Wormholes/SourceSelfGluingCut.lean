module

public import Wormholes.SourceJoinedComparison
public import Wormholes.SourceGermCutRestrict

/-!
# Cutting a self-gluing along a second hypersurface

Cut the original subset into pieces X and Y, one end in each.
The two images in any gluing then form a gluing diagram over
the sum of the old intersection and the new boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W D B : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

open Set

namespace SelfGluing

theorem two_pieces {C : sources.GermRep} {a : germOf C ⟶ germOf X} {b : germOf C ⟶ germOf Y}
    {i : germOf X ⟶ germOf B} {j : germOf Y ⟶ germOf B} {s : germOf D ⟶ germOf X} {t : germOf D ⟶ germOf Y}
    {f g : germOf D ⟶ germOf B} {m : germOf B ⟶ germOf T} (h : SelfGluing f g m)
    (hc : IsCompact C.carrier) (hd : IsCompact D.carrier)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (k : GluedRegions a b i j) (hs : s ≫ i = f) (ht : t ≫ j = g)
    (ha : Function.Injective (point a)) (hf : Function.Injective (point f))
    (hl : Disjoint (range (point a)) (range (point s)))
    (left : ∀ x z, point i x ≠ point g z) (right : ∀ y z, point j y ≠ point f z) :
    GluedRegions (S := sum C D) ((germSumCone hc hd).desc a s)
      ((germSumCone hc hd).desc b t) (i ≫ m) (j ≫ m) := by
  let u := germSumCone hc hd
  refine GluedRegions.of_points ?_ (sum_compact hc hd) hx hy
    (sum_desc_injective hc hd a s ha (injective_factor hs hf) hl) ?_ ?_ ?_ ?_
  · apply u.ext
    · erw [← Category.assoc u.leftMap,← Category.assoc u.leftMap,u.desc_left,u.desc_left,← Category.assoc,
        ← Category.assoc,k.gluingSquare.commutes]
    · erw [← Category.assoc u.rightMap,← Category.assoc u.rightMap,u.desc_right,u.desc_right,← Category.assoc,
        ← Category.assoc,hs,ht,h.agree]
  · intro x y e
    rw [point_comp,point_comp] at e
    rcases h.fibers _ _ e with d|⟨z,_,hz⟩|⟨z,_,hz⟩
    · exact k.left d
    · exact (left y z hz.symm).elim
    · exact (left x z hz.symm).elim
  · intro x y e
    rw [point_comp,point_comp] at e
    rcases h.fibers _ _ e with d|⟨z,hz,_⟩|⟨z,hz,_⟩
    · exact k.right d
    · exact (right x z hz.symm).elim
    · exact (right y z hz.symm).elim
  · intro z
    obtain ⟨w,rfl⟩ := h.onto z
    rcases k.cover w with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact Or.inl ⟨x,point_comp _ _ _⟩
    · exact Or.inr ⟨y,point_comp _ _ _⟩
  · intro x y e
    rw [point_comp,point_comp] at e
    rcases h.fibers _ _ e with d|⟨z,hz,hz'⟩|⟨z,hz,_⟩
    · obtain ⟨z,hz,hz'⟩ := k.meet _ _ d
      refine ⟨point (Y := sum C D) u.leftMap z,?_,?_⟩
      · erw [← point_comp,u.desc_left,hz]
      · erw [← point_comp,u.desc_left,hz']
    · refine ⟨point (Y := sum C D) u.rightMap z,?_,?_⟩
      · apply k.left
        erw [← point_comp (Y := sum C D) u.rightMap,u.desc_right,← point_comp,hs,hz]
      · apply k.right
        erw [← point_comp (Y := sum C D) u.rightMap,u.desc_right,← point_comp,ht,hz']
    · exact (right y z hz.symm).elim

theorem split_off {M : sources.XManifold} {K R : Set M.base.space}
    (hd : IsCompact D.carrier) (hk : IsCompact K) (hr : IsCompact R)
    (f g : germOf D ⟶ germOf (onSet M K)) (e : Disjoint (range (point f)) (range (point g)))
    (hg : Disjoint R (spatialImage g)) :
    ∃ U V : Set M.base.space, IsCompact U ∧ IsCompact V ∧ K = U ∪ V ∧
      U ⊆ (spatialImage g)ᶜ ∧ V ⊆ (spatialImage f)ᶜ ∧ Disjoint R V := by
  have hc : K ⊆ (spatialImage g)ᶜ ∪ (spatialImage f ∪ R)ᶜ := by
    intro x _
    by_cases hx : x ∈ spatialImage g
    · refine Or.inr ?_
      rintro (hf|hr')
      · obtain ⟨y,rfl⟩ := hx
        obtain ⟨z,hz⟩ := hf
        exact disjoint_left.mp e ⟨z,Subtype.ext hz⟩ ⟨y,rfl⟩
      · exact disjoint_left.mp hg hr' hx
    · exact Or.inl hx
  obtain ⟨U,V,hu,hv,h₁,h₂,he⟩ := hk.binary_compact_cover
    (spatialImage_compact hd g).isClosed.isOpen_compl
    ((spatialImage_compact hd f).union hr).isClosed.isOpen_compl hc
  exact ⟨U,V,hu,hv,he,h₁,fun _ hx hf => h₂ hx (Or.inl hf),
    disjoint_left.mpr fun _ h hx => h₂ hx (Or.inr h)⟩

theorem gluedRegions_cut {M : sources.XManifold} {U V : Set M.base.space}
    {f g : germOf D ⟶ germOf (onSet M (U ∪ V))} {m : germOf (onSet M (U ∪ V)) ⟶ germOf T} (h : SelfGluing f g m)
    (hu : IsCompact U) (hv : IsCompact V) (hd : IsCompact D.carrier)
    (hf : Function.Injective (point f)) (du : U ⊆ (spatialImage g)ᶜ) (dv : V ⊆ (spatialImage f)ᶜ)
    {s : germOf D ⟶ germOf (onSet M U)} {t : germOf D ⟶ germOf (onSet M V)}
    (hs : s ≫ sub M (subset_union_left : U ⊆ U ∪ V) = f)
    (ht : t ≫ sub M (subset_union_right : V ⊆ U ∪ V) = g) :
    GluedRegions (S := sum (onSet M (U ∩ V)) D)
      ((germSumCone (hu.inter hv) hd).desc (sub M inter_subset_left) s)
      ((germSumCone (hu.inter hv) hd).desc (sub M inter_subset_right) t)
      (sub M subset_union_left ≫ m) (sub M subset_union_right ≫ m) := by
  refine h.two_pieces (hu.inter hv) hd hu hv (gluedRegions_union M hu hv) hs ht (sub_injective _) hf
    (disjoint_sub_of_factor _ hs dv _ inter_subset_right) ?_ ?_
  · intro x z e
    exact du x.property ⟨z,congrArg Subtype.val e.symm⟩
  · intro y z e
    exact dv y.property ⟨z,congrArg Subtype.val e.symm⟩

theorem factors {M : sources.XManifold} {U V : Set M.base.space}
    {f g : germOf D ⟶ germOf (onSet M (U ∪ V))}
    (du : U ⊆ (spatialImage g)ᶜ) (dv : V ⊆ (spatialImage f)ᶜ) :
    ∃ (s : germOf D ⟶ germOf (onSet M U)) (t : germOf D ⟶ germOf (onSet M V)),
      s ≫ sub M (subset_union_left : U ⊆ U ∪ V) = f ∧
      t ≫ sub M (subset_union_right : V ⊆ U ∪ V) = g := by
  have fu : spatialImage f ⊆ U := by
    rintro _ ⟨z,rfl⟩
    exact (show (point f z).val ∈ U ∪ V from (point f z).property).resolve_right
      (fun h => dv h ⟨z,rfl⟩)
  have gv : spatialImage g ⊆ V := by
    rintro _ ⟨z,rfl⟩
    exact (show (point g z).val ∈ U ∪ V from (point g z).property).resolve_left
      (fun h => du h ⟨z,rfl⟩)
  obtain ⟨s,hs,-⟩ := restrict_target f (subset_union_left : U ⊆ U ∪ V) fu
  obtain ⟨t,ht,-⟩ := restrict_target g (subset_union_right : V ⊆ U ∪ V) gv
  exact ⟨s,t,hs,ht⟩

/-- Compare two gluings relative to a compact set disjoint from
the new common boundary. Preserve the identifications of the
𝓧-structures on the remaining boundary simultaneously. -/
theorem comparison {f g : germOf D ⟶ germOf B} {m : germOf B ⟶ germOf T} {n : germOf B ⟶ germOf W}
    (h : SelfGluing f g m) (k : SelfGluing f g n)
    (hd : IsCompact D.carrier) (hb : IsCompact B.carrier) (ht : IsCompact T.carrier)
    (hf : Function.Injective (point f)) (e : Disjoint (range (point f)) (range (point g)))
    {R : Set B.ambient.base.space} (hr : IsCompact R) (hg : Disjoint R (spatialImage g)) :
    ∃ φ : germOf T ≅ germOf W, ∀ {Z : sources.GermRep} (a : germOf Z ⟶ germOf B),
      spatialImage a ⊆ R → (a ≫ m) ≫ φ.hom = a ≫ n := by
  obtain ⟨M,K⟩ := B
  obtain ⟨U,V,hu,hv,rfl,du,dv,dr⟩ := split_off (M := M) (K := K) hd hb hr f g e hg
  obtain ⟨s,t,hs,ht'⟩ := factors du dv
  have a₁ := h.gluedRegions_cut hu hv hd hf du dv hs ht'
  have a₂ := k.gluedRegions_cut hu hv hd hf du dv hs ht'
  obtain ⟨φ,hφ,-⟩ := a₁.comparison a₂ ht
  refine ⟨φ,?_⟩
  intro Z a ha
  have au : spatialImage a ⊆ U := by
    rintro _ ⟨z,rfl⟩
    exact (show (point a z).val ∈ U ∪ V from (point a z).property).resolve_right
      (disjoint_left.mp dr (ha ⟨z,rfl⟩))
  obtain ⟨b,hb',-⟩ := restrict_target a (subset_union_left : U ⊆ U ∪ V) au
  rw [Category.assoc] at hφ
  erw [← hb',Category.assoc,Category.assoc,hφ,Category.assoc]

end SelfGluing
end Wormholes.Source.SmoothStack.GermRep
