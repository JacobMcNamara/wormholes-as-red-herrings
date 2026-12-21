module

public import Wormholes.GermDoubleLift
public import Wormholes.GermGluingChart

/-!
# The two embeddings into the quotient neighborhood

The attaching map on the overlap is restricted from the specified
germ of the gluing map. This makes the two resulting embeddings agree on a
neighborhood of the gluing locus.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Double

open Filter
open scoped Topology

open Set Topology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph X Y) {U : Set X} {V : Set Y}
  {W : Set (Double e)} [Nonempty X] [Nonempty Y] [Nonempty W] (hW : IsOpen W)
  {K S : Set X} {L T : Set Y} (p : Map S T)
  (hS : S ⊆ K) (hT : T ⊆ L)
  (hK : K ⊆ left e ⁻¹' W) (hL : L ⊆ right e ⁻¹' W)
  (hs : S ⊆ e.source) (eq : EqOn e p.partialHomeomorph e.source)
  (hm : ∀ x ∈ e.source, x ∈ K → e x ∈ L → x ∈ S)


include hS hT hK hL hs eq in
theorem agree : ∀ᶠ x in 𝓝ˢ S, leftLift e hW x = rightLift e hW (p.partialHomeomorph x) := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have hl : x ∈ (leftLift e hW).source := by rw [leftLift_source]; exact hK (hS hx)
  have hr : p.partialHomeomorph x ∈ (rightLift e hW).source := by rw [rightLift_source]; exact hL (hT (p.maps hx))
  filter_upwards [(leftLift e hW).open_source.mem_nhds hl,
    (p.partialHomeomorph.continuousAt (p.source hx)).preimage_mem_nhds ((rightLift e hW).open_source.mem_nhds
      hr),
    e.open_source.mem_nhds (hs hx)] with y hy hy' h
  exact (charts_eq e hW hy hy').mpr ⟨h,eq h⟩

def gluingChart : GluingChart p K L W where
  left := leftLift e hW
  right := rightLift e hW
  first := by rw [leftLift_source]; exact hK
  second := by rw [rightLift_source]; exact hL
  cover := charts_cover e hW
  overlap x hx y hy := by
    have hx' : x ∈ (leftLift e hW).source := by rw [leftLift_source]; exact hK hx
    have hy' : y ∈ (rightLift e hW).source := by rw [rightLift_source]; exact hL hy
    rw [charts_eq e hW hx' hy']
    exact ⟨fun h => ⟨hm x h.1 hx (h.2.symm ▸ hy), (eq h.1).symm.trans h.2⟩,
      fun h => ⟨hs h.1,(eq (hs h.1)).trans h.2⟩⟩
  agree := agree e hW p hS hT hK hL hs eq

end Wormholes.Spatial.Germ.Double
