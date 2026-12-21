module

public import Wormholes.GermCylinderGluingCut
public import Wormholes.GermCylindersFromGerms
public import Wormholes.GermGluingCollar

/-!
# Recovering the bordism M from M_cut and C_B(β)

The incoming boundary identification of M_cut is inherited from M.
Gluing the cylinder to M_cut restores the outgoing boundary
identification of M. This gives the bordism identity used in (B.24).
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
  {p : T.Collar x e} {a r : ℝ} (q : p.Short hK a r) [T2Space (Y j)]
open Outward Outward.ComponentMaps
universe z
variable {N M : Type*} [Groupoid N] [Groupoid M]
  {U : M ⥤ Boundary.{z} N} {Φ : N ⥤ StructuredRegion pullbacks.action} {hermitianData : Boundary.HermitianData N}
  {regionData : Realization U Φ} {forgetArrow : ForgetArrowOfTime hermitianData Φ} {A X : Boundary.{z} N}
  {s : ComponentMaps Φ A T.zeroSlice} {f g : BordismIsoClass U hermitianData X A}


theorem compose_cylinder (d : T.HasCylinders regionData forgetArrow s)
    (h : regionData.ClosedUnderGluing forgetArrow)
    (ho : admissibility.LocallyOpen) (hs : StructuredRegion.Covers s)
    {b : ComponentMaps Φ X q.cut.core}
    (hg : regionData.Represents forgetArrow g b (post Φ s q.intoCore))
    (hf : regionData.Represents forgetArrow f (post Φ b q.cut.left) (post Φ s (p.terminal hK))) :
    h.compose (d.cylinder r q.cut.hr) g = f := by
  apply h.compose_of_pushout q.pushout s (fun z => hs.detects ho z) hg (d.represents_cylinder r q.cut.hr)
  rw [← post_comp, q.finish_intoBody]
  exact hf

theorem compose_cylinder_of_inclusion (d : T.HasCylinders regionData forgetArrow s)
    (h : regionData.ClosedUnderGluing forgetArrow)
    (ho : admissibility.LocallyOpen) (hs : StructuredRegion.Covers s)
    (hL : IsCompact L) (hl : L ⊆ collarCut K e a r)
    {b : ComponentMaps Φ X (StructuredRegion.piece pullbacks.action hL
      ((SectionGerm.mk x).restrict (hl.trans q.cut.core_sub)))}
    (hg : regionData.Represents forgetArrow g (post Φ b (q.cut.coreIncl hL hl)) (post Φ s q.intoCore))
    (hf : regionData.Represents forgetArrow f
      (post Φ b (StructuredRegion.incl (ht := hK) (y := SectionGerm.mk x) (hl.trans q.cut.core_sub) rfl))
      (post Φ s (p.terminal hK))) :
    h.compose (d.cylinder r q.cut.hr) g = f := by
  apply q.compose_cylinder d h ho hs hg
  rw [← post_comp, StructuredRegion.Cut.coreIncl_left]
  exact hf

end Wormholes.Spatial.Germ.TranslationInvariantStructure.Collar.Short
