module

public import Wormholes.GermLocalTimeTranslations
public import Wormholes.GermSectionCover

/-!
# Extending an 𝓧-structure with time translation symmetry

Suppose U contains the entire time-zero slice. Its time translates
cover ℝ × B. If a section on U is invariant under time translations
on overlaps, its translates agree on overlaps and hence glue uniquely.
This gives the unique extension invariant under all time translations.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Set TopologicalSpace Cylinder SectionGerm

universe v u w b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {pullbacks : Pullbacks admissibility sheaves}
    {i : D}
  {B : Type b} [TopologicalSpace B]
  {C : TimeCoordinates admissibility i B} {U : Opens (Y i)}

theorem TranslationInvariantStructure.eq_of_restrict (T T' : TranslationInvariantStructure pullbacks C)
    (hU : C.chart ⁻¹' zero B ⊆ U)
    (h : res (sheaves i) (show U ≤ ⊤ from le_top) T.value = res (sheaves i) le_top T'.value) :
    T = T' := by
  suffices he : T.value = T'.value by
    cases T
    cases T'
    congr
  apply eq_on_global_cover (sheaves i) (C.translated U) (C.translated_cover hU)
  intro a
  rw [T.restrict_translation a (C.mapsTo_of_translated U a),
    T'.restrict_translation a (C.mapsTo_of_translated U a), h]

namespace TimeCoordinates

variable (pullbacks : Pullbacks admissibility sheaves) (C : TimeCoordinates admissibility i B)

/-- After gluing, the formula for the extended section holds on every
open set that can be translated into the domain. -/
theorem exists_translated_section (hU : C.chart ⁻¹' zero B ⊆ U) (x : Sections (sheaves i) U)
    (hx : InvariantOn pullbacks C x) :
    ∃ z : Sections (sheaves i) ⊤, ∀ (W : Opens (Y i)) (a : ℝ) (ha : MapsTo (C.translation a) W U),
      res (sheaves i) (show W ≤ ⊤ from le_top) z = pullbacks.pull (C.translationPatch a ha) x := by
  let f (a : ℝ) := pullbacks.pull (C.translationPatch a (C.mapsTo_of_translated U a)) x
  have hc : ∀ a b, res (sheaves i) (inf_le_left (b := C.translated U b)) (f a) =
      res (sheaves i) inf_le_right (f b) := by
    intro a b
    unfold f
    rw [pullbacks.shrink, pullbacks.shrink]
    exact C.pull_compare pullbacks (W := C.translated U a ⊓ C.translated U b) a b
      (fun _ hy => hy.1) (fun _ hy => hy.2) x hx
  obtain ⟨z,hz,_⟩ := global_gluing (sheaves i) (C.translated U) (C.translated_cover hU) f hc
  refine ⟨z, ?_⟩
  intro W a ha
  have k : W ≤ C.translated U a := ha
  rw [← res_res k le_top z, hz]
  exact pullbacks.shrink (C.translationPatch a (C.mapsTo_of_translated U a)) k x

/-- Existence and uniqueness of the translation-invariant extension from U. -/
theorem existsUnique_translationInvariantExtension (hU : C.chart ⁻¹' zero B ⊆ U) (x : Sections (sheaves i) U)
    (hx : InvariantOn pullbacks C x) :
    ∃! T : TranslationInvariantStructure pullbacks C, res (sheaves i) (show U ≤ ⊤ from le_top) T.value = x := by
  obtain ⟨z,hz⟩ := C.exists_translated_section pullbacks hU x hx
  have he : res (sheaves i) (show U ≤ ⊤ from le_top) z = x := by
    have h0 : MapsTo (C.translation 0) U U := by
      intro y hy
      rwa [C.translation_zero]
    rw [hz U 0 h0, hx le_rfl 0 h0, res_self]
  have hi : ∀ a, pullbacks.pull (Patch.global (C.translation_adm a)) z = z := by
    intro a
    apply eq_on_global_cover (sheaves i) (C.translated U) (C.translated_cover hU)
    intro b
    have ha : MapsTo (C.translation a) (C.translated U b) (C.translated U (b-a)) := by
      intro y hy
      change C.translation (b-a) (C.translation a y) ∈ U
      rw [C.translation_translation, sub_add_cancel]
      exact hy
    rw [C.pull_translation_global pullbacks a ha, hz _ (b-a) (C.mapsTo_of_translated U (b-a)),
      hz _ b (C.mapsTo_of_translated U b)]
    exact C.pull_translation_sub pullbacks a b ha (C.mapsTo_of_translated U (b-a))
      (C.mapsTo_of_translated U b) x
  exact ⟨⟨z,hi⟩, he, fun T h => T.eq_of_restrict ⟨z,hi⟩ hU (h.trans he.symm)⟩

end TimeCoordinates

end Wormholes.Spatial.Germ
