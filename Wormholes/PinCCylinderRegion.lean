module

public import Wormholes.PinCCylinderBoundaryMaps
public import Wormholes.GermCylinderRegion

/-!
# The two boundary charts in the original bundle coordinates

The chart for a level s adds s to the original strip time and applies
the central restriction to the transported bundle coordinate. It is
defined on the entire strip. The side of the slice lying in a finite
cylinder is determined by the sign of the original time near each end.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open Filter Set CategoryTheory Wormholes.Spatial.Germ
open scoped Topology
open Cylinder

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y : Collar.{r,l,u,v,m,j,a} V L b} (p : X ⟶ Y) (s : ℝ)

def endMap : Map X.zeroSlice (level s Y.SliceSpace) :=
  ((X.tube.normalizeMap X.base X.hb).trans (X.tube.fixed.germMap X.base X.hb)).trans
    (translationProdMap 0 s (restriction p))

theorem endChart_eq : endChart p s = Arrow.mk (endMap p s) := rfl

theorem endMap_apply (x : X.Total) :
    (endMap p s).partialHomeomorph x = (s + x.proj.1.val, restriction p (X.product x).2) :=
  Prod.ext (congrArg (s + ·) (sub_zero x.proj.1.val)) rfl

theorem endMap_act (x : X.Total) (g : pinC V) :
    (endMap p s).partialHomeomorph (X.tube.act X.base X.hb x g) =
      (((endMap p s).partialHomeomorph x).1, Y.tube.fixed.sliceAct Y.base Y.hb ((endMap p s).partialHomeomorph
        x).2 g) := by
  rw [endMap_apply, endMap_apply, product, X.tube.product_act, restriction_act]
  rfl

theorem endMap_source : (endMap p s).partialHomeomorph.source = univ :=
  eq_univ_of_forall fun _ => ⟨⟨mem_univ _,mem_univ _⟩,mem_univ _⟩

theorem endMap_target : (endMap p s).partialHomeomorph.target = Ioo (s - b) (s + b) ×ˢ univ := by
  ext y
  have he : y ∈ (endMap p s).partialHomeomorph.target ↔ 0 + (y.1 - s) ∈ Ioo (-b) b :=
    ⟨fun hy => hy.2.1.1, fun hy => ⟨mem_univ _,⟨hy,mem_univ _⟩,mem_univ _⟩⟩
  rw [he, zero_add, mem_prod, and_iff_left (mem_univ y.2), mem_Ioo, mem_Ioo,
    lt_sub_iff_add_lt, sub_lt_iff_lt_add, add_comm (-b), ← sub_eq_add_neg, add_comm b]

theorem endMap_time (x : X.Total) : ((endMap p s).partialHomeomorph x).1 ∈ Ioo (s - b) (s + b) := by
  have h := (endMap p s).partialHomeomorph.map_source ((endMap_source p s).symm ▸ mem_univ x)
  rw [endMap_target] at h
  exact h.1

theorem endMap_incoming (hs : 0 < s) :
    ∀ᶠ x in 𝓝ˢ X.zeroSlice,
      ((endMap p 0).partialHomeomorph x ∈ region s Y.SliceSpace ↔ 0 ≤ x.proj.1.val) ∧
      ((endMap p 0).partialHomeomorph x ∈ interior (region s Y.SliceSpace) ↔ 0 < x.proj.1.val) := by
  rw [interior_region]
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have ht : x.proj.1.val < s := (show x.proj.1.val = 0 from hx).trans_lt hs
  have hc : Continuous (fun y : X.Total => y.proj.1.val) :=
    continuous_subtype_val.comp X.product.continuous.fst
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)] with y hy
  have h : y.proj.1.val < s := hy
  simp [endMap_apply, region, h, h.le]

theorem endMap_outgoing (hs : 0 < s) :
    ∀ᶠ x in 𝓝ˢ X.zeroSlice,
      ((endMap p s).partialHomeomorph x ∈ region s Y.SliceSpace ↔ x.proj.1.val ≤ 0) ∧
      ((endMap p s).partialHomeomorph x ∈ interior (region s Y.SliceSpace) ↔ x.proj.1.val < 0) := by
  rw [interior_region]
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have ht : 0 < s + x.proj.1.val := by rw [show x.proj.1.val = 0 from hx, add_zero]; exact hs
  have hc : Continuous (fun y : X.Total => s + y.proj.1.val) :=
    continuous_const.add (continuous_subtype_val.comp X.product.continuous.fst)
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht)] with y hy
  have h : 0 < s + y.proj.1.val := hy
  simp [endMap_apply, region, h, h.le]

end Wormholes.PinPlus.PinC.Collar
