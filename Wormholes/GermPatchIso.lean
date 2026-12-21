module

public import Wormholes.GermAmbientStructure

/-!
# Compact regions with 𝓧-structure in an open subset

A partial homeomorphism carrying an 𝓧-structure on its domain to the specified
𝓧-structure on the model patch restricts to an isomorphism on any compact
subset and its image. The underlying region maps use the given functions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology

universe v u w
variable {I : Type v} {Y : I → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {i j : I}
  {K : Set (Y i)}

theorem Patch.ofMap {U : Opens (Y j)} {V : Opens (Y i)}
    (f : Y j → Y i) (hf : MapsTo f U V) (a : ∀ z ∈ U, admissibility.adm f z) :
    Patch admissibility U V (some ∘ f) :=
  fun z hz => ⟨f,EventuallyEq.rfl,hf hz,a z hz⟩

/-- An admissible change from an open part of the model to an 𝓧-structure chart. -/
structure PatchIso (pullbacks : Pullbacks admissibility sheaves) (e : OpenPartialHomeomorph (Y j) (Y i))
    (x : SectionGerm.Rep (sheaves i) K) (y : SectionGerm.Sections (sheaves j) ⊤) where
  domain : Opens (Y j)
  sub : (domain : Set (Y j)) ⊆ e.source
  adm : ∀ z ∈ domain, admissibility.adm e z
  invAdm : ∀ z ∈ domain, admissibility.adm e.symm (e z)
  maps : MapsTo e domain x.domain
  preserves : pullbacks.pull (Patch.ofMap e maps adm) x.value =
    SectionGerm.res (sheaves j) (show domain ≤ ⊤ from le_top) y

namespace PatchIso

variable {pullbacks : Pullbacks admissibility sheaves} {e : OpenPartialHomeomorph (Y j) (Y i)}
  {x : SectionGerm.Rep (sheaves i) K} {y : SectionGerm.Sections (sheaves j) ⊤}
  (p : PatchIso pullbacks e x y) {s : Set (Y j)} {t : Set (Y i)}

theorem forward_adm (h : s ⊆ p.domain) (z : Y j) (hz : z ∈ s) :
    ∀ᶠ w in 𝓝 z, admissibility.adm e w :=
  (p.domain.isOpen.eventually_mem (h hz)).mono p.adm

theorem inverse_adm (h : s ⊆ p.domain) (eq : e '' s = t) (z : Y i) (hz : z ∈ t) :
    ∀ᶠ w in 𝓝 z, admissibility.adm e.symm w := by
  obtain ⟨a,ha,rfl⟩ := show z ∈ e '' s from eq.symm ▸ hz
  have hs := p.sub (h ha)
  filter_upwards [(e.tendsto_symm hs).eventually (p.domain.isOpen.eventually_mem (h ha)),
    e.eventually_right_inverse' hs] with w hw he
  exact he ▸ p.invAdm _ hw

theorem inverse_maps (h : s ⊆ p.domain) (eq : e '' s = t) : MapsTo e.symm t s := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := show z ∈ e '' s from eq.symm ▸ hz
  rwa [e.left_inv (p.sub (h ha))]

def regionIso (hs : IsCompact s) (ht : IsCompact t) (h : s ⊆ p.domain) (eq : e '' s = t) :
    Region.piece admissibility s hs ≅ Region.piece admissibility t ht where
  hom := Region.mk (Region.Rep.ofMap e (mapsTo_iff_image_subset.mpr eq.le) (p.forward_adm h))
  inv := Region.mk (Region.Rep.ofMap e.symm (p.inverse_maps h eq) (p.inverse_adm h eq))
  hom_inv_id := by
    rw [Region.mk_comp, ← Region.mk_ident, Region.mk_eq]
    intro z hz
    filter_upwards [e.eventually_left_inverse (p.sub (h hz))] with w hw
    exact congrArg some hw
  inv_hom_id := by
    rw [Region.mk_comp, ← Region.mk_ident, Region.mk_eq]
    intro z hz
    obtain ⟨a,ha,rfl⟩ := show z ∈ e '' s from eq.symm ▸ hz
    filter_upwards [e.eventually_right_inverse' (p.sub (h ha))] with w hw
    exact congrArg some hw

theorem preserves_at (hs : IsCompact s) (ht : IsCompact t) (h : s ⊆ p.domain)
    (k : t ⊆ K) (eq : e '' s = t) :
    pullbacks.action.pull (p.regionIso hs ht h eq).hom ((SectionGerm.mk x).restrict k) =
      Pullbacks.along y s := by
  let q : Region.Rep (Region.piece admissibility s hs) (Region.piece admissibility t ht) :=
    Region.Rep.ofMap e (mapsTo_iff_image_subset.mpr eq.le) (p.forward_adm h)
  refine (pullbacks.onGerm_at q (x.restrict k) h (Patch.ofMap e p.maps p.adm)).trans ?_
  refine SectionGerm.mk_eq.mpr ⟨p.domain,h,le_rfl,le_top,?_⟩
  exact (SectionGerm.res_self (pullbacks.pull (Patch.ofMap e p.maps p.adm) x.value)).trans p.preserves

def iso (hs : IsCompact s) (ht : IsCompact t) (h : s ⊆ p.domain)
    (k : t ⊆ K) (eq : e '' s = t) :
    pullbacks.block y hs ≅ StructuredRegion.piece pullbacks.action ht ((SectionGerm.mk x).restrict k) :=
  StructuredRegion.iso (p.regionIso hs ht h eq) (p.preserves_at hs ht h k eq)

theorem iso_hom_val (hs : IsCompact s) (ht : IsCompact t) (h : s ⊆ p.domain)
    (k : t ⊆ K) (eq : e '' s = t) :
    (p.iso hs ht h k eq).hom.val =
      Region.mk (Region.Rep.ofMap e (mapsTo_iff_image_subset.mpr eq.le) (p.forward_adm h)) := rfl

theorem iso_inv_val (hs : IsCompact s) (ht : IsCompact t) (h : s ⊆ p.domain)
    (k : t ⊆ K) (eq : e '' s = t) :
    (p.iso hs ht h k eq).inv.val =
      Region.mk (Region.Rep.ofMap e.symm (p.inverse_maps h eq) (p.inverse_adm h eq)) := rfl

end PatchIso

end Wormholes.Spatial.Germ
