module

public import Wormholes.GermSection
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Binary gluing for sections over open sets

Apply the sheaf condition to the two-element cover and express the
result on the binary supremum of the opens. The space and the types
of sections can live in independent universes.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.SectionGerm

open TopologicalSpace CategoryTheory Opposite

universe u v

variable {X : TopCat.{u}} {F : TopCat.Sheaf (Type v) X} {U V : Opens X}

theorem binary_gluing (x : Sections F U) (y : Sections F V)
    (h : res F (inf_le_left (b := V)) x = res F inf_le_right y) :
    ∃! z : Sections F (U ⊔ V), res F le_sup_left z = x ∧ res F le_sup_right z = y := by
  let cover : Bool → Opens X := fun i => if i then V else U
  let family : ∀ i, Sections F (cover i)
    | false => x
    | true => y
  have hc : TopCat.Presheaf.IsCompatible F.1 cover family := by
    rintro (_ | _) (_ | _)
    · rfl
    · exact h
    · exact Rep.agree_smaller h.symm (le_of_eq (inf_comm V U))
    · rfl
  have he : U ⊔ V ≤ iSup cover :=
    sup_le (le_iSup cover false) (le_iSup cover true)
  have he' : iSup cover ≤ U ⊔ V := by
    refine iSup_le fun i => ?_
    cases i
    · exact le_sup_left
    · exact le_sup_right
  obtain ⟨s,hs,hu⟩ :=
    TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types F.property family hc
  refine ⟨res F he s, ⟨?_,?_⟩, ?_⟩
  · rw [res_res]
    exact hs false
  · rw [res_res]
    exact hs true
  · intro t ht
    have ht' : res F he' t = s := by
      apply hu
      intro i
      change res F (le_iSup cover i) (res F he' t) = family i
      rw [res_res]
      cases i
      · exact ht.1
      · exact ht.2
    rw [← ht', res_res]
    exact (res_self t).symm

theorem eq_on_union {x y : Sections F (U ⊔ V)}
    (hu : res F (le_sup_left (a := U) (b := V)) x = res F le_sup_left y)
    (hv : res F (le_sup_right (a := U) (b := V)) x = res F le_sup_right y) : x = y := by
  have h : res F (inf_le_left (b := V)) (res F (le_sup_left (a := U) (b := V)) x) =
      res F inf_le_right (res F le_sup_right x) := by rw [res_res, res_res]
  exact (binary_gluing _ _ h).unique ⟨rfl,rfl⟩ ⟨hu.symm,hv.symm⟩

end Wormholes.Spatial.Germ.SectionGerm
