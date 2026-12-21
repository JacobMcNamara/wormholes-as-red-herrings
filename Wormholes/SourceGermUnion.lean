module

public import Wormholes.SourceGermGlue
public import Wormholes.SourceGermUnionExt
public import Wormholes.SourceDescentSquare

/-!
# Gluing two compact regions inside an 𝓧-manifold

Compatible maps of germs along K and L extend to a map of germs
along K ∪ L (`union_square`). For an ordinary stack, the result
is a pushout (`union_pushout`). For a higher sheaf, passage to
homotopy classes gives a weak pushout. If K ∩ L = ∅, the pushout
property holds in either case (`disjoint_union_pushout`).
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}

open CategoryTheory.Limits
variable {M : sources.XManifold} {K L : Set M.base.space}

theorem glue_unique (hK : IsCompact K) (hL : IsCompact L)
    (f : (germs sources).obj (onSet M K) ⟶ (germs sources).obj Y)
    (g : (germs sources).obj (onSet M L) ⟶ (germs sources).obj Y)
    (e : sub M (Set.inter_subset_left : K ∩ L ⊆ K) ≫ f =
      sub M (Set.inter_subset_right : K ∩ L ⊆ L) ≫ g) :
    ∃! c : (germs sources).obj (onSet M (K ∪ L)) ⟶ (germs sources).obj Y,
      sub M Set.subset_union_left ≫ c = f ∧ sub M Set.subset_union_right ≫ c = g := by
  obtain ⟨p,rfl⟩ := Chart.exists_rep f
  obtain ⟨q,rfl⟩ := Chart.exists_rep g
  obtain ⟨r,hr,hs⟩ := p.glue q hK hL e
  exact ⟨r.germ,⟨hr,hs⟩,fun _ h =>
    union_ext (h.1.trans hr.symm) (h.2.trans hs.symm)⟩

theorem union_pushout (hK : IsCompact K) (hL : IsCompact L) :
    IsPushout (sub M (Set.inter_subset_left : K ∩ L ⊆ K))
      (sub M (Set.inter_subset_right : K ∩ L ⊆ L))
      (sub M (Set.subset_union_left : K ⊆ K ∪ L))
      (sub M (Set.subset_union_right : L ⊆ K ∪ L)) := by
  let r := Localization.Construction.objEquiv (shrink sources)
  let d (s : PushoutCocone (sub M (Set.inter_subset_left : K ∩ L ⊆ K))
      (sub M (Set.inter_subset_right : K ∩ L ⊆ L))) :=
    glue_unique (Y := r.symm s.pt) (M := M) hK hL s.inl s.inr s.condition
  have comm : sub M (Set.inter_subset_left : K ∩ L ⊆ K) ≫
      sub M (Set.subset_union_left : K ⊆ K ∪ L) =
      sub M (Set.inter_subset_right : K ∩ L ⊆ L) ≫
      sub M (Set.subset_union_right : L ⊆ K ∪ L) := by
    rw [sub_comp, sub_comp]
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk comm
    (fun s => (d s).choose) (fun s => (d s).choose_spec.1.1)
    (fun s => (d s).choose_spec.1.2) (fun s k h k' => (d s).choose_spec.2 k ⟨h,k'⟩))

section

variable {descentLevel : DescentLevel} {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {M : sources.XManifold} {K L : Set M.base.space}

theorem glue_exists {Y : sources.GermRep} (hK : IsCompact K) (hL : IsCompact L)
    (f : (germs sources).obj (onSet M K) ⟶ (germs sources).obj Y)
    (g : (germs sources).obj (onSet M L) ⟶ (germs sources).obj Y)
    (e : sub M (Set.inter_subset_left : K ∩ L ⊆ K) ≫ f =
      sub M (Set.inter_subset_right : K ∩ L ⊆ L) ≫ g) :
    ∃ c : (germs sources).obj (onSet M (K ∪ L)) ⟶ (germs sources).obj Y,
      sub M Set.subset_union_left ≫ c = f ∧ sub M Set.subset_union_right ≫ c = g := by
  obtain ⟨p,rfl⟩ := Chart.exists_rep f
  obtain ⟨q,rfl⟩ := Chart.exists_rep g
  obtain ⟨r,hr,hs⟩ := p.glue q hK hL e
  exact ⟨r.germ,hr,hs⟩

theorem union_square (hK : IsCompact K) (hL : IsCompact L) :
    descentLevel.Square (sub M (Set.inter_subset_left : K ∩ L ⊆ K))
      (sub M (Set.inter_subset_right : K ∩ L ⊆ L))
      (sub M (Set.subset_union_left : K ⊆ K ∪ L))
      (sub M (Set.subset_union_right : L ⊆ K ∪ L)) := by
  cases descentLevel
  · exact union_pushout hK hL
  refine ⟨by rw [sub_comp,sub_comp],?_⟩
  let r := Localization.Construction.objEquiv (shrink sources)
  intro T l m e
  exact glue_exists (Y := r.symm T) hK hL l m e

theorem disjoint_union_pushout (hK : IsCompact K) (hL : IsCompact L) (hd : K ∩ L = ∅) :
    IsPushout (sub M (Set.inter_subset_left : K ∩ L ⊆ K))
      (sub M (Set.inter_subset_right : K ∩ L ⊆ L))
      (sub M (Set.subset_union_left : K ⊆ K ∪ L))
      (sub M (Set.subset_union_right : L ⊆ K ∪ L)) := by
  let r := Localization.Construction.objEquiv (shrink sources)
  let d (s : PushoutCocone (sub M (Set.inter_subset_left : K ∩ L ⊆ K))
      (sub M (Set.inter_subset_right : K ∩ L ⊆ L))) :=
    glue_exists (Y := r.symm s.pt) (M := M) hK hL s.inl s.inr s.condition
  have comm := (union_square (M := M) hK hL).commutes
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk comm
    (fun s => (d s).choose) (fun s => (d s).choose_spec.1)
    (fun s => (d s).choose_spec.2) ?_)
  intro s m hl hr
  exact disjoint_union_ext (Y := r.symm s.pt) (M := M) hK hL hd
    (hl.trans (d s).choose_spec.1.symm) (hr.trans (d s).choose_spec.2.symm)

end

end Wormholes.Source.SmoothStack.GermRep
