module

public import Wormholes.GermRemoveCylinder

/-!
# Factoring off a short cylinder as in (B.24)

Assume that the pieces M_cut with the induced boundary identifications
are allowed bordisms. We prove that for all sufficiently small β > 0
there is a factorization M = C_B(β) ∘ M_cut.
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


theorem factorization (p : T.Collar x e) (hK : IsCompact K)
    (d : T.HasCylinders regionData forgetArrow s) (h : regionData.ClosedUnderGluing forgetArrow)
    (ho : admissibility.LocallyOpen) (hs : StructuredRegion.Covers s)
    (hL : IsCompact L) (hLK : L ⊆ K) (hd : Disjoint L (e '' ({(0 : ℝ)} ×ˢ univ)))
    {b : ComponentMaps Φ X (StructuredRegion.piece pullbacks.action hL ((SectionGerm.mk x).restrict hLK))}
    (hf : regionData.Represents forgetArrow f
      (post Φ b (StructuredRegion.incl (ht := hK) (y := SectionGerm.mk x) hLK rfl))
      (post Φ s (p.terminal hK)))
    (cores : ∀ {a r : ℝ} (q : p.Short hK a r) (hl : L ⊆ collarCut K e a r),
      ∃ g : BordismIsoClass U hermitianData X A,
        regionData.Represents forgetArrow g (post Φ b (q.cut.coreIncl hL hl)) (post Φ s q.intoCore)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (hr : 0 < r), r < δ →
      ∃ g : BordismIsoClass U hermitianData X A, h.compose (d.cylinder r hr) g = f := by
  obtain ⟨a,δ,hδ,hq⟩ := p.exists_short hK hL.isClosed hd hLK
  refine ⟨δ,hδ,?_⟩
  intro r hr hrd
  obtain ⟨⟨q⟩,hl⟩ := hq r hr hrd
  obtain ⟨g,hg⟩ := cores q hl
  exact ⟨g,q.compose_cylinder_of_inclusion d h ho hs hL hl hg hf⟩

end Wormholes.Spatial.Germ.TranslationInvariantStructure.Collar.Short
