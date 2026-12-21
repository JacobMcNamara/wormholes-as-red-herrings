module

public import Wormholes.SourceGermAgree
public import Wormholes.SourcePatchPushout
public import Wormholes.SourceShrinkPair

/-!
# Gluing 𝓧-preserving local diffeomorphisms near two compact sets

The representatives agree on a neighborhood of the intersection.
Shrink both neighborhoods until their entire overlap lies in that
neighborhood. Descent then glues the smooth maps together with the
identifications of 𝓧-structures.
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

namespace Chart

variable (p : Chart M K Y) (q : Chart M L Y)

private theorem component_valid {c : part M V ⟶ Y.ambient}
    (a : U ≤ p.dom) (b : U ≤ V) (ku : K ⊆ U)
    (e : withinOpen M b ≫ c = withinOpen M a ≫ p.app)
    (x : V) (hx : x.val ∈ K) : c.base x ∈ Y.carrier := by
  let y : U := ⟨x.val,ku hx⟩
  have h : c.base ((withinOpen M b).base y) =
      p.app.base ((withinOpen M a).base y) :=
    congrArg (fun t : part M U ⟶ Y.ambient => t.base y) e
  rw [withinOpen_base, withinOpen_base] at h
  change c.base x = p.app.base ⟨x.val,a (ku hx)⟩ at h
  rw [h]
  exact p.valid _ hx


theorem glue_of_agree (ku : K ⊆ U) (lv : L ⊆ V) (a : U ≤ p.dom) (b : V ≤ q.dom)
    (e : withinOpen M (inf_le_left.trans a : U ⊓ V ≤ p.dom) ≫ p.app =
      withinOpen M (inf_le_right.trans b : U ⊓ V ≤ q.dom) ≫ q.app) :
    ∃ r : Chart M (K ∪ L) Y, sub M (Set.subset_union_left : K ⊆ K ∪ L) ≫ r.germ = p.germ ∧
      sub M (Set.subset_union_right : L ⊆ K ∪ L) ≫ r.germ = q.germ := by
  have h := part_weak M U V
  obtain ⟨c,hc,hd⟩ := h.exists_desc (withinOpen M a ≫ p.app) (withinOpen M b ≫ q.app)
    (by simpa only [withinOpen_comp_assoc] using e)
  have cover : K ∪ L ⊆ (U ⊔ V : Opens M.base.space) := by
    rintro x (hx|hx)
    · exact Or.inl (ku hx)
    · exact Or.inr (lv hx)
  let r : Chart M (K ∪ L) Y := ⟨U ⊔ V,cover,c,by
    rintro x (hx|hx)
    · exact p.component_valid a le_sup_left ku hc x hx
    · exact q.component_valid b le_sup_right lv hd x hx⟩
  refine ⟨r,?_,?_⟩
  · rw [← r.restrict_germ]
    exact (r.restrict (Set.subset_union_left : K ⊆ K ∪ L)).equal_of_agree p ku (le_sup_left : U ≤ U ⊔ V) a hc
  · rw [← r.restrict_germ]
    exact (r.restrict (Set.subset_union_right : L ⊆ K ∪ L)).equal_of_agree q lv (le_sup_right : V ≤ U ⊔ V) b hd

theorem glue (hK : IsCompact K) (hL : IsCompact L)
    (e : sub M (Set.inter_subset_left : K ∩ L ⊆ K) ≫ p.germ = sub M (Set.inter_subset_right : K ∩ L ⊆ L) ≫
      q.germ) :
    ∃ r : Chart M (K ∪ L) Y, sub M (Set.subset_union_left : K ⊆ K ∪ L) ≫ r.germ = p.germ ∧
      sub M (Set.subset_union_right : L ⊆ K ∪ L) ≫ r.germ = q.germ := by
  rw [← p.restrict_germ, ← q.restrict_germ] at e
  obtain ⟨W,hw,a,b,he⟩ := ((p.restrict (Set.inter_subset_left : K ∩ L ⊆ K)).germ_eq_iff (q.restrict
    (Set.inter_subset_right : K ∩ L ⊆ L))).mp e
  obtain ⟨U,V,ku,lv,hu,hv,hw'⟩ :=
    shrink_pair hK hL p.dom q.dom W p.covers q.covers hw
  apply p.glue_of_agree q ku lv hu hv
  have eq := congrArg (fun z => withinOpen M hw' ≫ z) he
  simp only [withinOpen_comp_assoc] at eq
  exact eq

end Chart

end Wormholes.Source.SmoothStack.GermRep
