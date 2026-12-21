module

public import Wormholes.GermCylinderBoundaryMaps
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Gluing C_B(s) and C_B(t) along the germ of spacetime at time s

Time translation identifies the second cylinder with [s,s+t] × B and
its incoming boundary with {s} × B. This gives a pushout in the
category of compact regions with germs of 𝓧-structures.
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
  (T : TranslationInvariantStructure pullbacks C) [CompactSpace B]
  {s t : ℝ}


theorem pushout [T2Space (Y i)] (hs : 0 < s) (ht : 0 < t) :
    IsPushout (T.finish hs) (T.start ht) (T.left hs ht) (T.right hs ht) := by
  have h := pullbacks.block_pushout T.value (C.compact_strip 0 s) (C.compact_strip s (s+t))
    (C.compact_strip 0 (s+t)) (C.compact_slice s)
    (C.strip_left hs ht) (C.strip_right hs ht) (C.strip_union hs ht)
    (C.slice_right hs.le) (C.slice_left (le_add_of_nonneg_right ht.le)) (C.strip_inter hs ht)
  let f : T.zeroSlice ≅ T.piece (C.compact_slice s) := T.translationIso s (C.translation_slice s)
  let g : T.cylinderRegion t ≅ T.piece (C.compact_strip s (s+t)) := T.translationIso s (C.translation_strip s t)
  refine h.of_iso f.symm (Iso.refl _) g.symm (Iso.refl _) ?_ ?_ ?_ ?_
  · apply StructuredRegion.hom_ext
    apply Region.mk_eq.mpr
    intro x _
    refine Eventually.of_forall fun (y : Y i) => congrArg some ?_
    change y = C.translation s (C.translation (-s) y)
    rw [C.translation_translation, add_neg_cancel, C.translation_zero]
  · apply StructuredRegion.hom_ext
    apply Region.mk_eq.mpr
    intro x _
    exact EventuallyEq.rfl
  · apply StructuredRegion.hom_ext
    apply Region.mk_eq.mpr
    intro x _
    exact EventuallyEq.rfl
  · apply StructuredRegion.hom_ext
    apply Region.mk_eq.mpr
    intro x _
    refine Eventually.of_forall fun (y : Y i) => congrArg some ?_
    change y = C.translation s (C.translation (-s) y)
    rw [C.translation_translation, add_neg_cancel, C.translation_zero]

end Wormholes.Spatial.Germ.TranslationInvariantStructure
