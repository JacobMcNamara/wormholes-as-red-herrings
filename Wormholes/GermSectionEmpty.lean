module

public import Wormholes.GermSectionGlue

/-!
# The empty germ and gluing on disjoint compact subsets

The empty cover has exactly one compatible family and a unique
gluing. Restricting any representative to the union of this cover
proves uniqueness of the germ along the empty set. This supplies the
agreement condition on the overlap of two disjoint compact subsets.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.SectionGerm

open TopologicalSpace Set

universe u v

variable {X : TopCat.{u}} {F : TopCat.Sheaf (Type v) X} {S T : Set X}

@[instance_reducible] def emptyUnique (F : TopCat.Sheaf (Type v) X) :
    Unique (SectionGerm F ∅) := by
  let U : Empty → Opens X := Empty.elim
  let x : ∀ i, Sections F (U i) := fun i => i.elim
  have h : TopCat.Presheaf.IsCompatible F.1 U x := fun i => i.elim
  have e := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types F.property x h
  let z : Rep F ∅ := ⟨iSup U, empty_subset _, e.exists.choose⟩
  refine ⟨⟨mk z⟩, fun f => ?_⟩
  obtain ⟨y,rfl⟩ := f.exists_rep
  have i : iSup U ≤ y.domain := iSup_le fun j => j.elim
  exact mk_eq.mpr ⟨iSup U,empty_subset _,i,le_rfl,e.unique (fun j => j.elim) (fun j => j.elim)⟩

theorem subsingleton_of_empty (h : S = ∅) : Subsingleton (SectionGerm F S) := by
  subst S
  let := emptyUnique F
  infer_instance

theorem agree_disjoint (hd : Disjoint S T) (s : SectionGerm F S) (t : SectionGerm F T) :
    s.restrict inter_subset_left = t.restrict inter_subset_right :=
  (subsingleton_of_empty (F := F) (disjoint_iff_inter_eq_empty.mp hd)).elim _ _

variable [T2Space X]

def glueDisjoint (hs : IsCompact S) (ht : IsCompact T) (hd : Disjoint S T)
    (s : SectionGerm F S) (t : SectionGerm F T) : SectionGerm F (S ∪ T) :=
  glue s t hs ht (agree_disjoint hd s t)

theorem glueDisjoint_left (hs : IsCompact S) (ht : IsCompact T) (hd : Disjoint S T)
    (s : SectionGerm F S) (t : SectionGerm F T) :
    (glueDisjoint hs ht hd s t).restrict subset_union_left = s :=
  glue_left hs ht s t (agree_disjoint hd s t)

theorem glueDisjoint_right (hs : IsCompact S) (ht : IsCompact T) (hd : Disjoint S T)
    (s : SectionGerm F S) (t : SectionGerm F T) :
    (glueDisjoint hs ht hd s t).restrict subset_union_right = t :=
  glue_right hs ht s t (agree_disjoint hd s t)

end Wormholes.Spatial.Germ.SectionGerm
