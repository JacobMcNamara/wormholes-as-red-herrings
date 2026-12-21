module

public import Wormholes.GermBundleRegion

/-!
# Isomorphisms of regions with bundles

An invertible base map has an inverse on each fiber, given by the
inverse gauge evaluated over the inverse base map. Pullback along a
base isomorphism thus gives a covered isomorphism with identity gauge.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter CategoryTheory
open scoped Topology

universe v u w t
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {G : Type t} [Group G]

theorem isIso_of_down {A B : RegionWithBundle action G} (f : A ⟶ B) [IsIso f.down] : IsIso f := by
  let i := inv f.down
  let b := fun y : B.support => (f.gauge (Region.point i.val y))⁻¹
  have li (x : A.support) : Region.point i.val (Region.point f.down.val x) = x := by
    rw [← Region.point_comp, ← StructuredRegion.comp_val, show f.down ≫ i = 𝟙 _ from IsIso.hom_inv_id _,
      StructuredRegion.id_val, Region.point_id]
  have ri (y : B.support) : Region.point f.down.val (Region.point i.val y) = y := by
    rw [← Region.point_comp, ← StructuredRegion.comp_val, show i ≫ f.down = 𝟙 _ from IsIso.inv_hom_id _,
      StructuredRegion.id_val, Region.point_id]
  have hb (x : A.support) : b (Region.point f.down.val x) * f.gauge x = 1 := by
    unfold b
    rw [li, inv_mul_cancel]
  have hi : B.bundle.Intertwines A.bundle (Region.point i.val) b := by
    intro y
    have h := f.valid.descend A.bundle.identity li hb (Region.point i.val y)
    filter_upwards [(Region.point_continuous i.val).tendsto y |>.eventually h] with z hz
    rwa [ri, ri] at hz
  let g : B ⟶ A := ⟨i, b, hi⟩
  refine ⟨g, hom_ext (IsIso.hom_inv_id f.down) hb, hom_ext (IsIso.inv_hom_id f.down) ?_⟩
  exact fun y => mul_inv_cancel (f.gauge (Region.point i.val y))

theorem exists_iso (Y : RegionWithBundle action G) {A : StructuredRegion action} (i : A ≅ Y.base) :
    ∃ (P : LocalSystem G A.region.carrier) (e : (⟨A, P⟩ : RegionWithBundle action G) ≅ Y),
      e.hom.down = i.hom := by
  let Q := Y.bundle.pull (Region.point i.hom.val) (Region.point_continuous _)
  let f : (⟨A, Q⟩ : RegionWithBundle action G) ⟶ Y :=
    ⟨i.hom, fun _ => 1, Y.bundle.pull_map _ (Region.point_continuous _)⟩
  let : IsIso f.down := i.isIso_hom
  let : IsIso f := isIso_of_down f
  exact ⟨Q, asIso f, rfl⟩

end Wormholes.Spatial.Germ.RegionWithBundle
