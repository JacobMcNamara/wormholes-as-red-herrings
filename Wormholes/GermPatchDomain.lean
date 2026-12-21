module

public import Wormholes.GermPatch

/-!
# Choosing a neighborhood for a representative

The target neighborhood may be prescribed in advance. Continuity
allows shrinking the source so the whole patch maps into it.
This also works for partial maps with empty source support.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}

open TopologicalSpace
universe w
variable {sheaves : StructureSheaves X} {i j k : I}
  {U U' : Opens (X i)} {V V' : Opens (X j)} {W : Opens (X k)}
  {f : X i → Option (X j)} {g : X j → Option (X k)}

theorem Region.Rep.exists_patch (p : Region.Rep A B) (V : Opens (X B.index))
    (hV : B.carrier ⊆ V) :
    ∃ U : Opens (X A.index), A.carrier ⊆ U ∧ Patch admissibility U V p.run := by
  let s := {x | ∃ a : X A.index → X B.index, p.run =ᶠ[𝓝 x] (some ∘ a) ∧ a x ∈ V ∧ admissibility.adm a x}
  refine ⟨⟨interior s,isOpen_interior⟩,?_,fun _ hx => interior_subset hx⟩
  intro x hx
  obtain ⟨a,ea,ha,pa⟩ := p.localMap x hx
  apply mem_interior_iff_mem_nhds.mpr
  have hm := (admissibility.continuous pa.self_of_nhds).tendsto.eventually (V.isOpen.eventually_mem (hV ha))
  filter_upwards [ea.eventually_nhds,hm,pa] with z he hz h
  exact ⟨a,he,hz,h⟩

namespace Pullbacks

variable (pullbacks : Pullbacks admissibility sheaves)

theorem shrink (p : Patch admissibility U V f) (h : U' ≤ U) (x : SectionGerm.Sections (sheaves j) V) :
    SectionGerm.res (sheaves i) h (pullbacks.pull p x) = pullbacks.pull (p.shrink h) x := by
  rw [← pullbacks.restrict, ← pullbacks.comp]

theorem enlarge (p : Patch admissibility U V f) (h : V ≤ V') (x : SectionGerm.Sections (sheaves j) V') :
    pullbacks.pull (p.enlarge h) x = pullbacks.pull p (SectionGerm.res (sheaves j) h x) := by
  rw [← pullbacks.restrict, ← pullbacks.comp]
  apply pullbacks.congr
  intro z _
  change f z = (f z).bind some
  cases f z <;> rfl

end Pullbacks

end Wormholes.Spatial.Germ
