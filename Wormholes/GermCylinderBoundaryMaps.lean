module

public import Wormholes.GermTranslationInvariantStructure
public import Wormholes.GermTimeSegments

/-!
# The incoming and outgoing boundary identifications of C_B(β)

Time translation by β identifies the germ of spacetime at time zero
with the germ at β. For consecutive cylinders C_B(s) and C_B(t) the
two identifications at time s agree as maps of germs.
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


def zeroSlice : StructuredRegion pullbacks.action := T.piece (C.compact_slice 0)

/-- The compact region [0,t] × B in time coordinates, with the
𝓧-structure restricted from the ambient spacetime. -/
def cylinderRegion (t : ℝ) : StructuredRegion pullbacks.action := T.piece (C.compact_strip 0 t)

def start (ht : 0 < t) : T.zeroSlice ⟶ T.cylinderRegion t :=
  pullbacks.inclusion T.value (C.slice_left ht.le)

def finish (ht : 0 < t) : T.zeroSlice ⟶ T.cylinderRegion t :=
  T.translate t (fun x hx => (C.translation_slice t).subset.trans (C.slice_right ht.le) ⟨x,hx,rfl⟩)

def left (hs : 0 < s) (ht : 0 < t) : T.cylinderRegion s ⟶ T.cylinderRegion (s+t) :=
  pullbacks.inclusion T.value (C.strip_left hs ht)

def right (hs : 0 < s) (ht : 0 < t) : T.cylinderRegion t ⟶ T.cylinderRegion (s+t) :=
  T.translate s (fun x hx => (C.translation_strip s t).subset.trans (C.strip_right hs ht) ⟨x,hx,rfl⟩)

theorem start_left (hs : 0 < s) (ht : 0 < t) :
    T.start hs ≫ T.left hs ht = T.start (add_pos hs ht) := by
  apply StructuredRegion.hom_ext
  apply Region.mk_eq.mpr
  intro x _
  exact EventuallyEq.rfl

theorem finish_right (hs : 0 < s) (ht : 0 < t) :
    T.finish ht ≫ T.right hs ht = T.finish (add_pos hs ht) := by
  apply StructuredRegion.hom_ext
  apply Region.mk_eq.mpr
  intro x _
  exact Eventually.of_forall fun (y : Y i) => congrArg some (C.translation_translation s t y)

theorem finish_left_eq_start_right (hs : 0 < s) (ht : 0 < t) :
    T.finish hs ≫ T.left hs ht = T.start ht ≫ T.right hs ht := by
  apply StructuredRegion.hom_ext
  apply Region.mk_eq.mpr
  intro x _
  exact EventuallyEq.rfl

end Wormholes.Spatial.Germ.TranslationInvariantStructure
