module

public import Wormholes.GermPatchIso
public import Wormholes.GermCollarCoordinates
public import Wormholes.GermXStructureCollar
public import Wormholes.GermCylinderBoundaryMaps

/-!
# A neighborhood of the outgoing boundary

In collar coordinates, the 𝓧-structure agrees with the one on ℝ × B
and the bordism lies on the side τ ≤ 0 near {0} × B. We can remove
C_B(β) for all sufficiently small β > 0 while retaining any prescribed
closed subset disjoint from the outgoing boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.TranslationInvariantStructure

open Filter
open scoped Topology

open CategoryTheory Set Cylinder SectionGerm
open scoped Manifold ContDiff

universe v u w b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {pullbacks : Pullbacks admissibility sheaves}
    {i : D}
  {B : Type b} [TopologicalSpace B]
  {C : TimeCoordinates admissibility i B}
  {j : D} {K L : Set (Y j)} {hK : IsCompact K} {x : SectionGerm.Rep (sheaves j) K}
  {e : OpenPartialHomeomorph (ℝ × B) (Y j)} {T : TranslationInvariantStructure pullbacks C}

/-- The collar identifies the germs of spacetime at the outgoing boundary,
with τ increasing towards the exterior. -/
structure Collar (T : TranslationInvariantStructure pullbacks C) (x : SectionGerm.Rep (sheaves j) K)
    (e : OpenPartialHomeomorph (ℝ × B) (Y j)) where
  patch : PatchIso pullbacks (C.collar e) x T.value
  zero : C.slice 0 ⊆ patch.domain
  side : ∀ b, ∀ᶠ y in 𝓝 ((0 : ℝ),b), e y ∈ K ↔ y.1 ≤ 0

namespace Collar
variable (p : T.Collar x e)

include p in
theorem source (b : B) : (0,b) ∈ e.source := by
  have h : C.chart.symm (0,b) ∈ C.slice 0 := by
    rw [TimeCoordinates.slice, mem_preimage, Homeomorph.apply_symm_apply]
    exact (mem_sectionAt B 0 (0,b)).mpr rfl
  have he : C.chart (C.chart.symm (0,b)) ∈ e.source := (p.patch.sub (p.zero h)).2
  rwa [Homeomorph.apply_symm_apply] at he

include p in
theorem end_sub : collarCutSlice e 0 ⊆ K := by
  rintro _ ⟨⟨s,b⟩,hs,rfl⟩
  have hh : s = 0 := (show s = -(0 : ℝ) from hs.1).trans neg_zero
  subst s
  exact (p.side b).self_of_nhds.mpr le_rfl

theorem collar_zero (e : OpenPartialHomeomorph (ℝ × B) (Y j)) :
    C.collar e '' C.slice 0 = collarCutSlice e 0 := by
  simpa only [neg_zero] using C.collar_slice e 0

include p in
theorem compact_end [CompactSpace B] : IsCompact (collarCutSlice e 0) := by
  rw [← collar_zero (C := C) e]
  exact (C.compact_slice 0).image_of_continuousOn
    ((C.collar e).continuousOn.mono (p.zero.trans p.patch.sub))

/-- The outgoing boundary identification before removing the cylinder. -/
def terminal [CompactSpace B] (hK : IsCompact K) :
    T.zeroSlice ⟶ StructuredRegion.piece pullbacks.action hK (SectionGerm.mk x) :=
  (p.patch.iso (C.compact_slice 0) p.compact_end p.zero p.end_sub (collar_zero (C := C) e)).hom ≫
    StructuredRegion.incl p.end_sub rfl

/-- The whole closed band fits inside the domain of agreement. -/
structure Short (p : T.Collar x e) (hK : IsCompact K) (a r : ℝ) where
  cut : StructuredRegion.Cut pullbacks.action hK (SectionGerm.mk x) e a r
  inside : C.strip (-r) 0 ⊆ p.patch.domain

theorem exists_short [CompactSpace B] (hK : IsCompact K)
    (hL : IsClosed L) (hd : Disjoint L (e '' ({(0 : ℝ)} ×ˢ univ))) (hLK : L ⊆ K) :
    ∃ a d : ℝ, 0 < d ∧ ∀ r, 0 < r → r < d →
      Nonempty (p.Short hK a r) ∧ L ⊆ collarCut K e a r := by
  obtain ⟨a,ha,cut⟩ := StructuredRegion.exists_cut pullbacks.action hK (SectionGerm.mk x)
    p.source p.side hL hd hLK
  obtain ⟨b,hb,inside⟩ := C.exists_strip_subset p.zero
  refine ⟨a,min a b,lt_min ha hb,?_⟩
  intro r hr hd
  obtain ⟨⟨c⟩,hl⟩ := cut r hr (lt_min_iff.mp hd).1
  exact ⟨⟨⟨c,inside r hr (lt_min_iff.mp hd).2⟩⟩,hl⟩

end Collar

end Wormholes.Spatial.Germ.TranslationInvariantStructure
