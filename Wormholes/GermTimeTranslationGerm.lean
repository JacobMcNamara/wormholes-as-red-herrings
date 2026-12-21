module

public import Wormholes.GermSmallTranslations
public import Wormholes.GermTimeTranslationExtension

/-!
# Extending a germ with time translation symmetry

For a compact B and fixed product coordinates, assume that on a
neighborhood of {0} × B the 𝓧-structure is preserved by sufficiently
small time translations wherever both sides are defined (`Local`).
In this set-valued case we prove existence and uniqueness of the
translation-invariant extension to ℝ × B. The extension is determined
by the germ at {0} × B.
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


def germ (T : TranslationInvariantStructure pullbacks C) : SectionGerm (sheaves i) (C.slice 0) :=
  Pullbacks.along T.value _

theorem zero_support : C.chart ⁻¹' zero B = C.slice 0 := by
  ext x
  exact (mem_sectionAt B 0 (C.chart x)).symm

theorem germ_injective : Function.Injective (germ (pullbacks := pullbacks) (C := C)) := by
  intro T T' e
  unfold germ Pullbacks.along at e
  obtain ⟨U,hU,_,_,he⟩ := SectionGerm.mk_eq.mp e
  refine TranslationInvariantStructure.eq_of_restrict (pullbacks := pullbacks) (C := C) (U := U) T T' ?_ he
  rw [zero_support]
  exact hU

/-- In the chosen coordinates some representative of the germ is invariant
under all sufficiently small time translations on the overlaps. -/
def Local (pullbacks : Pullbacks admissibility sheaves) (C : TimeCoordinates admissibility i B)
    (z : SectionGerm (sheaves i) (C.slice 0)) : Prop :=
  ∃ p : SectionGerm.Rep (sheaves i) (C.slice 0), SectionGerm.mk p = z ∧
    TimeCoordinates.SmallTranslations pullbacks C p.value

theorem local_germ (T : TranslationInvariantStructure pullbacks C) : Local pullbacks C T.germ := by
  refine ⟨⟨⊤,subset_univ _,T.value⟩,rfl,1,one_pos,?_⟩
  intro W h a _ ha
  change pullbacks.pull _ T.value = res (sheaves i) h T.value
  exact (pullbacks.shrink (Patch.global (C.translation_adm a)) h T.value).symm.trans
    (congrArg (res (sheaves i) h) (T.invariant a))

theorem Local.extension [CompactSpace B] {z : SectionGerm (sheaves i) (C.slice 0)}
    (h : Local pullbacks C z) : ∃! T : TranslationInvariantStructure pullbacks C, T.germ = z := by
  obtain ⟨p,rfl,hx⟩ := h
  obtain ⟨V,hV,k,hk⟩ := TimeCoordinates.shrink_translations pullbacks C p.contains p.value hx
  have hv : C.chart ⁻¹' zero B ⊆ V := by rwa [zero_support]
  obtain ⟨T,he,_⟩ := TimeCoordinates.existsUnique_translationInvariantExtension pullbacks C hv _ hk
  have ht : T.germ = SectionGerm.mk p := SectionGerm.mk_eq.mpr ⟨V,hV,le_top,k,he⟩
  exact ⟨T,ht,fun S hs => germ_injective (hs.trans ht.symm)⟩

def equivalence [CompactSpace B] (pullbacks : Pullbacks admissibility sheaves)
    (C : TimeCoordinates admissibility i B) :
    TranslationInvariantStructure pullbacks C ≃ {z : SectionGerm (sheaves i)
      (C.slice 0) // Local pullbacks C z} where
  toFun T := ⟨T.germ,T.local_germ⟩
  invFun z := z.property.extension.exists.choose
  left_inv T := germ_injective T.local_germ.extension.exists.choose_spec
  right_inv z := Subtype.ext z.property.extension.exists.choose_spec

end Wormholes.Spatial.Germ.TranslationInvariantStructure
