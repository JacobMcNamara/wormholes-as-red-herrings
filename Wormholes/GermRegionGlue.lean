module

public import Wormholes.GermRegionInclusion
public import Wormholes.GermPaste

/-!
# Gluing along the germ of an intersection

When two restrictions agree near the entire intersection of compact
pieces, their representatives agree on the overlap of suitably
shrunk neighborhoods. All local conditions on the maps persist
on those neighborhoods.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}
  {i : I} {s t u v : Set (X i)} {hs : IsCompact s} {ht : IsCompact t}
  {hu : IsCompact u} {hv : IsCompact v}

variable [T2Space (X i)]

theorem glue (l : s ⊆ u) (r : t ⊆ u) (e : s ∪ t = u)
    (f : piece admissibility s hs ⟶ A) (g : piece admissibility t ht ⟶ A)
    (he : incl (hs := hs.inter ht) inter_subset_left ≫ f =
      incl inter_subset_right ≫ g) :
    ∃! k : piece admissibility u hu ⟶ A, incl l ≫ k = f ∧ incl r ≫ k = g := by
  obtain ⟨p,rfl⟩ := presentation f
  obtain ⟨q,rfl⟩ := presentation g
  obtain ⟨k,hk,hk'⟩ := paste hs ht p.run q.run ((incl_mk_iff _ _ p q).mp he)
  let z : Rep (piece admissibility u hu) A := {
    run := k
    localMap := by
      intro x hx
      rcases (show x ∈ s ∪ t from e.symm ▸ (show x ∈ u from hx)) with ha|hb
      · obtain ⟨f,he',hf,hf'⟩ := p.localMap x ha
        exact ⟨f,(hk _ ha).trans he',hf,hf'⟩
      · obtain ⟨g,he',hg,hg'⟩ := q.localMap x hb
        exact ⟨g,(hk' _ hb).trans he',hg,hg'⟩ }
  have hl := (restrict_iff l z p).mpr hk
  have hr := (restrict_iff r z q).mpr hk'
  exact ⟨mk z,⟨hl,hr⟩,fun _ hw =>
    joint l r e (hw.1.trans hl.symm) (hw.2.trans hr.symm)⟩

theorem glue_along (l : s ⊆ u) (r : t ⊆ u) (e : s ∪ t = u)
    (a : v ⊆ s) (b : v ⊆ t) (d : s ∩ t = v)
    (f : piece admissibility s hs ⟶ A) (g : piece admissibility t ht ⟶ A)
    (he : incl (hs := hv) a ≫ f = incl b ≫ g) :
    ∃! k : piece admissibility u hu ⟶ A, incl l ≫ k = f ∧ incl r ≫ k = g := by
  subst v
  exact glue l r e f g he

end Wormholes.Spatial.Germ.Region
