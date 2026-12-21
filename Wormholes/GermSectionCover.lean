module

public import Wormholes.GermSection
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Extending sections from an open cover

An open cover of an open subset gives a unique extension of every
compatible family of sections. The ambient space, the set of indices
and the section types have independent universes. In particular the
cover of the whole space can be indexed by real translations.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.SectionGerm

open TopologicalSpace

universe u v w

variable {X : Type u} [TopologicalSpace X] {ι : Type v}
  (S : TopCat.Sheaf (Type w) (TopCat.of X)) (U : ι → Opens X)

theorem cover_gluing (V : Opens X) (le : ∀ i, U i ≤ V)
    (h : ∀ x ∈ V, ∃ i, x ∈ U i)
    (f : ∀ i, Sections S (U i))
    (hc : ∀ i j, res S (inf_le_left (b := U j)) (f i) = res S inf_le_right (f j)) :
    ∃! z : Sections S V, ∀ i, res S (le i) z = f i := by
  have hv : V ≤ iSup U := fun _ hx => Opens.mem_iSup.mpr (h _ hx)
  have hu : iSup U ≤ V := iSup_le le
  have hf : TopCat.Presheaf.IsCompatible S.1 U f := hc
  obtain ⟨z,hz,uniq⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types S.property f hf
  refine ⟨res S hv z, ?_, ?_⟩
  · intro i
    rw [res_res]
    exact hz i
  · intro y hy
    have he : res S hu y = z := by
      apply uniq
      intro i
      change res S (le_iSup U i) (res S hu y) = f i
      rw [res_res]
      exact hy i
    rw [← he, res_res]
    exact (res_self y).symm

theorem global_gluing (h : ∀ x, ∃ i, x ∈ U i)
    (f : ∀ i, Sections S (U i))
    (hc : ∀ i j, res S (inf_le_left (b := U j)) (f i) = res S inf_le_right (f j)) :
    ∃! z : Sections S ⊤, ∀ i, res S (show U i ≤ ⊤ from le_top) z = f i :=
  cover_gluing S U ⊤ (fun _ => le_top) (fun x _ => h x) f hc

theorem eq_on_cover (V : Opens X) (le : ∀ i, U i ≤ V)
    (h : ∀ x ∈ V, ∃ i, x ∈ U i) {z y : Sections S V}
    (he : ∀ i, res S (le i) z = res S (le i) y) : z = y := by
  have hc := cover_gluing S U V le h (fun i => res S (le i) y)
    (by intro i j; rw [res_res, res_res])
  exact hc.unique he (fun _ => rfl)

theorem eq_on_global_cover (h : ∀ x, ∃ i, x ∈ U i) {z y : Sections S ⊤}
    (he : ∀ i, res S (show U i ≤ ⊤ from le_top) z = res S le_top y) : z = y :=
  eq_on_cover S U ⊤ (fun _ => le_top) (fun x _ => h x) he

end Wormholes.Spatial.Germ.SectionGerm
