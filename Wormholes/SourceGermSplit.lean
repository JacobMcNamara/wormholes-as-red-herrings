module

public import Wormholes.SourceGermJoin
public import Wormholes.SourceGermIntersectionRestriction

/-!
# Separating two disjoint boundaries

Restrict a gluing along B ⊔ D to B and D. Each restriction retains
the map of germs of spacetime and hence the identification of the
𝓧-structures. We can also combine the two restrictions into one
map on the disjoint union.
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
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)
open Set

@[simp] theorem point_sub {M : sources.XManifold} {K L : Set M.base.space} (h : K ⊆ L)
    (x : (onSet M K).carrier) :
    (point (sub M h) x).val = x.val :=
  point_map_val (enlarge M h) x

theorem sub_injective {M : sources.XManifold} {K L : Set M.base.space} (h : K ⊆ L) :
    Function.Injective (point (sub M h)) := by
  intro x y e
  apply Subtype.ext
  rw [← point_sub (M := M) h x, ← point_sub (M := M) h y, e]

theorem gluedRegions_union (M : sources.XManifold) {U V : Set M.base.space}
    (hu : IsCompact U) (hv : IsCompact V) :
    GluedRegions (sub M (inter_subset_left : U ∩ V ⊆ U)) (sub M (inter_subset_right : U ∩ V ⊆ V))
      (sub M (subset_union_left : U ⊆ U ∪ V)) (sub M (subset_union_right : V ⊆ U ∪ V)) := by
  refine ⟨union_square hu hv, sub_injective _, sub_injective _, ?_, ?_⟩
  · intro z
    rcases z.property with hz|hz
    · exact Or.inl ⟨⟨z.val,hz⟩,Subtype.ext (point_sub _ _)⟩
    · exact Or.inr ⟨⟨z.val,hz⟩,Subtype.ext (point_sub _ _)⟩
  · intro x y e
    have h := congrArg Subtype.val e
    rw [point_sub,point_sub] at h
    exact ⟨⟨x.val,x.property,h.symm ▸ y.property⟩,Subtype.ext (point_sub _ _),
      Subtype.ext (by rw [point_sub]; exact h)⟩

/-- Take the image in the ambient manifold so we can compare
images for different specified subsets of that manifold. -/
def spatialImage (f : germOf S ⟶ germOf X) : Set X.ambient.base.space :=
  Set.range fun z => (point f z).val

theorem spatialImage_compact (h : IsCompact S.carrier) (f : germOf S ⟶ germOf X) :
    IsCompact (spatialImage f) := by
  let _ := isCompact_iff_compactSpace.mp h
  exact isCompact_range (continuous_subtype_val.comp (point_continuous f))

theorem split_subset {M : sources.XManifold} {K : Set M.base.space}
    (hS : IsCompact S.carrier) (hK : IsCompact K)
    (f g : germOf S ⟶ germOf (onSet M K)) (hd : Disjoint (Set.range (point f)) (Set.range (point g))) :
    ∃ U V : Set M.base.space, IsCompact U ∧ IsCompact V ∧ K = U ∪ V ∧
      U ⊆ (spatialImage g)ᶜ ∧ V ⊆ (spatialImage f)ᶜ := by
  have hc : K ⊆ (spatialImage g)ᶜ ∪ (spatialImage f)ᶜ := by
    intro x _
    by_cases hx : x ∈ spatialImage g
    · refine Or.inr ?_
      obtain ⟨y,rfl⟩ := hx
      rintro ⟨z,hz⟩
      exact disjoint_left.mp hd ⟨z,Subtype.ext hz⟩ ⟨y,rfl⟩
    · exact Or.inl hx
  obtain ⟨U,V,hu,hv,h1,h2,e⟩ := hK.binary_compact_cover
    (spatialImage_compact hS g).isClosed.isOpen_compl
    (spatialImage_compact hS f).isClosed.isOpen_compl hc
  exact ⟨U,V,hu,hv,e,h1,h2⟩

theorem disjoint_sub_of_factor {M : sources.XManifold} {B U V : Set M.base.space}
    {s : germOf S ⟶ germOf (onSet M U)} {f : germOf S ⟶ germOf (onSet M B)}
    (k : U ⊆ B) (hs : s ≫ sub M k = f) (hd : V ⊆ (spatialImage f)ᶜ)
    {W : Set M.base.space} (w : W ⊆ U) (v : W ⊆ V) :
    Disjoint (Set.range (point (sub M w))) (Set.range (point s)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  apply hd (v x.property)
  refine ⟨y,?_⟩
  change (point f y).val = x.val
  rw [← hs,point_comp,point_sub,he,point_sub]

theorem injective_factor {s : germOf S ⟶ germOf X} {i : germOf X ⟶ germOf Y} {f : germOf S ⟶ germOf Y}
    (h : s ≫ i = f) (hf : Function.Injective (point f)) : Function.Injective (point s) := by
  intro x y e
  apply hf
  rw [← h,point_comp,point_comp,e]

end Wormholes.Source.SmoothStack.GermRep
