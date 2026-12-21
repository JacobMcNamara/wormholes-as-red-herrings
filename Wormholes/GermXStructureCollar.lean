module

public import Wormholes.GermXStructurePiece
public import Wormholes.GermCollarWidth

/-!
# A collar decomposition with the original 𝓧-structure

The core, band and common slice all carry restrictions of a single
section germ. Restriction in stages identifies the 𝓧-structure on the slice
from either side. The inclusion square is a pushout of regions with 𝓧-structure.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion

open Filter Set CategoryTheory CategoryTheory.Limits
open scoped Topology

universe v u w

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {i : I} {K L : Set (X i)}
  {B : Type*} [TopologicalSpace B]

/-- A positive cut inside a collar of width a, along a compact piece with its 𝓧-structure. -/
structure Cut (action : Action admissibility sheaves) (hK : IsCompact K) (z : SectionGerm (sheaves i) K)
    (e : OpenPartialHomeomorph (ℝ × B) (X i)) (a r : ℝ) where
  hr : 0 < r
  hra : r < a
  source : Ioo (-a) a ×ˢ univ ⊆ e.source
  sides : ∀ s ∈ Ioo (-a) a, ∀ b : B, e (s,b) ∈ K ↔ s ≤ 0
  compact_core : IsCompact (collarCut K e a r)
  compact_band : IsCompact (collarBand e r)
  compact_cutSlice : IsCompact (collarCutSlice e r)

variable {e : OpenPartialHomeomorph (ℝ × B) (X i)}

namespace Cut

variable {action : Action admissibility sheaves} {hK : IsCompact K} {z : SectionGerm (sheaves i) K}
  {a r : ℝ} (c : Cut action hK z e a r)

include c in
theorem cover : collarCut K e a r ∪ collarBand e r = K :=
  collarCut_union_band c.sides c.hr c.hra

include c in
theorem overlap : collarCut K e a r ∩ collarBand e r = collarCutSlice e r :=
  collarCut_inter_band c.sides c.source c.hr c.hra

include c in
theorem core_sub : collarCut K e a r ⊆ K := union_subset_iff.mp c.cover.le |>.1

include c in
theorem band_sub : collarBand e r ⊆ K := union_subset_iff.mp c.cover.le |>.2

include c in
theorem cutSlice_core : collarCutSlice e r ⊆ collarCut K e a r :=
  c.overlap.ge.trans inter_subset_left

include c in
theorem cutSlice_band : collarCutSlice e r ⊆ collarBand e r :=
  c.overlap.ge.trans inter_subset_right

include c in
theorem cutSlice_sub : collarCutSlice e r ⊆ K := c.cutSlice_core.trans c.core_sub

def core : StructuredRegion action := piece action c.compact_core (z.restrict c.core_sub)

def band : StructuredRegion action := piece action c.compact_band (z.restrict c.band_sub)

def cutSlice : StructuredRegion action := piece action c.compact_cutSlice (z.restrict c.cutSlice_sub)

def left : c.core ⟶ piece action hK z :=
  incl (y := z) c.core_sub rfl

def right : c.band ⟶ piece action hK z :=
  incl (y := z) c.band_sub rfl

def first : c.cutSlice ⟶ c.core :=
  incl c.cutSlice_core (z.restrict_restrict c.core_sub c.cutSlice_core)

def second : c.cutSlice ⟶ c.band :=
  incl c.cutSlice_band (z.restrict_restrict c.band_sub c.cutSlice_band)

theorem pushout [T2Space (X i)] : IsPushout c.first c.second c.left c.right :=
  StructuredRegion.pushout (action := action) (z := z) (hs := c.compact_core) (ht := c.compact_band)
    (hu := hK) (hv := c.compact_cutSlice) c.core_sub c.band_sub c.cover
    c.cutSlice_core c.cutSlice_band c.overlap rfl rfl
    (z.restrict_restrict c.core_sub c.cutSlice_core) (z.restrict_restrict c.band_sub c.cutSlice_band)

end Cut

/-- A common width works for every shorter positive cut, preserving L in the core. -/
theorem exists_cut [CompactSpace B] (action : Action admissibility sheaves) (hK : IsCompact K)
    (z : SectionGerm (sheaves i) K) (he : ∀ b, (0,b) ∈ e.source)
    (hk : ∀ b, ∀ᶠ y in 𝓝 ((0 : ℝ),b), e y ∈ K ↔ y.1 ≤ 0)
    (hL : IsClosed L) (hd : Disjoint L (e '' ({(0 : ℝ)} ×ˢ univ))) (hLK : L ⊆ K) :
    ∃ a : ℝ, 0 < a ∧ ∀ r, 0 < r → r < a →
      Nonempty (Cut action hK z e a r) ∧ L ⊆ collarCut K e a r := by
  obtain ⟨a, ha, hs, hside, hdis⟩ := exists_collarWidth he hk hL hd
  refine ⟨a, ha, fun r hr hra => ⟨⟨?_⟩, subset_collarCut_of_disjoint hside hr hra hLK
    (hdis r hr hra)⟩⟩
  exact ⟨hr, hra, hs, hside, isCompact_collarCut hK hs hra,
    isCompact_collarBand hs hr hra, isCompact_collarCutSlice hs hr hra⟩

end Wormholes.Spatial.Germ.StructuredRegion
