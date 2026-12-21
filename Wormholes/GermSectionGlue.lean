module

public import Wormholes.GermSectionBinary
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Gluing section germs on two compact subsets

In a Hausdorff space a neighborhood of the intersection of two compact
sets contains the overlap of suitable neighborhoods of the two sets.
Shrink both representatives there and use the sheaf condition on their
open domains. Uniqueness works for any two subsets of any space.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.SectionGerm

open TopologicalSpace Set Filter
open scoped Topology

universe u v

variable {X : TopCat.{u}} {F : TopCat.Sheaf (Type v) X} {S T : Set X}

theorem ext_union {f g : SectionGerm F (S ∪ T)}
    (hs : f.restrict subset_union_left = g.restrict subset_union_left)
    (ht : f.restrict subset_union_right = g.restrict subset_union_right) : f = g := by
  obtain ⟨x,rfl⟩ := f.exists_rep
  obtain ⟨y,rfl⟩ := g.exists_rep
  obtain ⟨U,hU,i,j,h⟩ := mk_eq.mp hs
  obtain ⟨V,hV,k,l,h'⟩ := mk_eq.mp ht
  have hu : S ∪ T ⊆ ↑(U ⊔ V) := union_subset_union hU hV
  refine mk_eq.mpr ⟨U ⊔ V,hu,sup_le i k,sup_le j l,?_⟩
  apply eq_on_union
  · rw [res_res,res_res]
    exact h
  · rw [res_res,res_res]
    exact h'

variable [T2Space X] (hs : IsCompact S) (ht : IsCompact T)

include hs ht in
theorem shrink_overlap {W : Opens X} (hW : S ∩ T ⊆ W) :
    ∃ P Q : Opens X, S ⊆ P ∧ T ⊆ Q ∧ P ⊓ Q ≤ W := by
  have h : (W : Set X) ∈ 𝓝ˢ (S ∩ T) := W.isOpen.mem_nhdsSet.mpr hW
  rw [hs.nhdsSet_inter_eq ht] at h
  obtain ⟨D,hD,E,hE,hDE⟩ := mem_inf_iff_superset.mp h
  obtain ⟨P,hP,hSP,hPD⟩ := mem_nhdsSet_iff_exists.mp hD
  obtain ⟨Q,hQ,hTQ,hQE⟩ := mem_nhdsSet_iff_exists.mp hE
  exact ⟨⟨P,hP⟩,⟨Q,hQ⟩,hSP,hTQ,fun _ hx => hDE ⟨hPD hx.1,hQE hx.2⟩⟩

include hs ht in
theorem existsUnique_gluing (f : SectionGerm F S) (g : SectionGerm F T)
    (h : f.restrict inter_subset_left = g.restrict inter_subset_right) :
    ∃! z : SectionGerm F (S ∪ T), z.restrict subset_union_left = f ∧
      z.restrict subset_union_right = g := by
  obtain ⟨x,rfl⟩ := f.exists_rep
  obtain ⟨y,rfl⟩ := g.exists_rep
  obtain ⟨W,hW,i,j,he⟩ := mk_eq.mp h
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := shrink_overlap hs ht hW
  let U := P ⊓ x.domain
  let V := Q ⊓ y.domain
  have hU : S ⊆ U := fun _ hx => ⟨hP hx,x.contains hx⟩
  have hV : T ⊆ V := fun _ hy => ⟨hQ hy,y.contains hy⟩
  have hu : U ≤ x.domain := inf_le_right
  have hv : V ≤ y.domain := inf_le_right
  have hw : U ⊓ V ≤ W := (inf_le_inf inf_le_left inf_le_left).trans hPQ
  have hae : res F inf_le_left (res F hu x.value) =
      res F inf_le_right (res F hv y.value) := by
    rw [res_res,res_res]
    exact Rep.agree_smaller he hw
  obtain ⟨z,hz,_⟩ := binary_gluing _ _ hae
  let z' : Rep F (S ∪ T) := ⟨U ⊔ V,union_subset_union hU hV,z⟩
  have h₁ : (mk z').restrict subset_union_left = mk x :=
    mk_eq.mpr ⟨U,hU,le_sup_left,hu,hz.1⟩
  have h₂ : (mk z').restrict subset_union_right = mk y :=
    mk_eq.mpr ⟨V,hV,le_sup_right,hv,hz.2⟩
  exact ⟨mk z',⟨h₁,h₂⟩,fun _ h' => ext_union (h'.1.trans h₁.symm) (h'.2.trans h₂.symm)⟩

variable (f : SectionGerm F S) (g : SectionGerm F T)
  (h : f.restrict inter_subset_left = g.restrict inter_subset_right)

def glue (hs : IsCompact S) (ht : IsCompact T)
    (h : f.restrict inter_subset_left = g.restrict inter_subset_right) :
    SectionGerm F (S ∪ T) :=
  (existsUnique_gluing hs ht f g h).exists.choose

theorem glue_left : (glue f g hs ht h).restrict subset_union_left = f :=
  (existsUnique_gluing hs ht f g h).exists.choose_spec.1

theorem glue_right : (glue f g hs ht h).restrict subset_union_right = g :=
  (existsUnique_gluing hs ht f g h).exists.choose_spec.2

end Wormholes.Spatial.Germ.SectionGerm
