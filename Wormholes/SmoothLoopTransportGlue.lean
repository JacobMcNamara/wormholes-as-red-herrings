module

public import Mathlib

/-!
# Gluing continuous maps on two closed sets

Maps agreeing on the intersection descend to a continuous map on the
union. No separation property of the source or target is required.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

/-- Two continuous maps on closed subsets glue if they agree at every
point of the intersection. The conclusion gives both restriction formulas. -/
theorem exists_closed_union_lift {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    {S T : Set M} (hS : IsClosed S) (hT : IsClosed T)
    (f : C(↥S, E)) (g : C(↥T, E))
    (hfg : ∀ (x : M) (hx : x ∈ S) (hy : x ∈ T), f ⟨x, hx⟩ = g ⟨x, hy⟩) :
    ∃ F : C(↥(S ∪ T), E),
      (∀ (x : M) (hx : x ∈ S), F ⟨x, Or.inl hx⟩ = f ⟨x, hx⟩) ∧
      (∀ (x : M) (hy : x ∈ T), F ⟨x, Or.inr hy⟩ = g ⟨x, hy⟩) := by
  classical
  let F : ↥(S ∪ T) → E := fun x =>
    if hx : x.val ∈ S then f ⟨x.val, hx⟩ else g ⟨x.val, x.property.resolve_left hx⟩
  have hleft (x : M) (hx : x ∈ S) : F ⟨x, Or.inl hx⟩ = f ⟨x, hx⟩ := by
    simp only [F, dite_eq_left hx]
  have hright (x : M) (hy : x ∈ T) : F ⟨x, Or.inr hy⟩ = g ⟨x, hy⟩ := by
    dsimp only [F]
    split_ifs with hx
    · exact hfg x hx hy
    · rfl
  let S' : Set ↥(S ∪ T) := Subtype.val ⁻¹' S
  let T' : Set ↥(S ∪ T) := Subtype.val ⁻¹' T
  have hS' : IsClosed S' := hS.preimage continuous_subtype_val
  have hT' : IsClosed T' := hT.preimage continuous_subtype_val
  have hfs : ContinuousOn F S' := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hs : Continuous (fun x : S' => (⟨x.val.val, x.property⟩ : S)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    refine (f.continuous.comp hs).congr ?_
    intro x
    exact (hleft x.val.val x.property).symm
  have hgt : ContinuousOn F T' := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have ht : Continuous (fun x : T' => (⟨x.val.val, x.property⟩ : T)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    refine (g.continuous.comp ht).congr ?_
    intro x
    exact (hright x.val.val x.property).symm
  have hcover : S' ∪ T' = Set.univ := by
    ext x
    exact iff_of_true x.property (Set.mem_univ x)
  have hcont : Continuous F := by
    rw [← continuousOn_univ]
    simpa only [hcover] using hfs.union_of_isClosed hgt hS' hT'
  exact ⟨⟨F, hcont⟩, hleft, hright⟩

end Wormholes.SmoothOne
