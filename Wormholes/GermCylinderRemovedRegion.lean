module

public import Wormholes.GermOutgoingCollar

/-!
# Identifying the part removed from M with C_B(β)

Translate by −β before applying the collar chart. This identifies the
incoming boundary of C_B(β) with the slice at τ = −β and its outgoing
boundary with the original boundary at τ = 0, as germs of spacetime.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.TranslationInvariantStructure.Collar.Short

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
  {e : OpenPartialHomeomorph (ℝ × B) (Y j)} {T : TranslationInvariantStructure pullbacks C} [CompactSpace B]
  {p : T.Collar x e} {a r : ℝ} (q : p.Short hK a r)


omit [CompactSpace B] in
include q in
theorem slice_inside : C.slice (-r) ⊆ p.patch.domain :=
  (C.slice_left (neg_nonpos.mpr q.cut.hr.le)).trans q.inside

def cutSliceIso : T.zeroSlice ≅ q.cut.cutSlice :=
  T.translationIso (-r) (C.translation_slice (-r)) ≪≫
    p.patch.iso (C.compact_slice (-r)) q.cut.compact_cutSlice q.slice_inside
      q.cut.cutSlice_sub (C.collar_slice e r)

def bandIso : T.cylinderRegion r ≅ q.cut.band :=
  T.translationIso (-r) (C.back_strip r) ≪≫
    p.patch.iso (C.compact_strip (-r) 0) q.cut.compact_band q.inside
      q.cut.band_sub (C.collar_strip e r)

def intoCore : T.zeroSlice ⟶ q.cut.core := q.cutSliceIso.hom ≫ q.cut.first

def intoBody : T.cylinderRegion r ⟶ StructuredRegion.piece pullbacks.action hK (SectionGerm.mk x) :=
  q.bandIso.hom ≫ q.cut.right

theorem start_bandIso : T.start q.cut.hr ≫ q.bandIso.hom = q.cutSliceIso.hom ≫ q.cut.second := by
  apply StructuredRegion.hom_ext
  apply Region.mk_eq.mpr
  intro x _
  exact EventuallyEq.rfl

theorem finish_intoBody : T.finish q.cut.hr ≫ q.intoBody = p.terminal hK := by
  apply StructuredRegion.hom_ext
  apply Region.mk_eq.mpr
  intro x _
  refine Eventually.of_forall fun (y : Y i) => congrArg some ?_
  change C.collar e (C.translation (-r) (C.translation r y)) = C.collar e y
  rw [C.translation_translation, neg_add_cancel, C.translation_zero]

end Wormholes.Spatial.Germ.TranslationInvariantStructure.Collar.Short
