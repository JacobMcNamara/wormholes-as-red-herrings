module

public import Wormholes.SmoothGlueBase

/-!
# Transport across a glued pair of endpoints
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open SignModel PinPoint.Stable PinPair PinPair.Stable

variable {N E H : Type*} [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace H]
    [MulAction FrameLifts E] [MulAction FrameLifts H] {π : E → M} {ρ : H → N}
    (hp : IsQuotientCoveringMap π FrameLifts) (hq : IsQuotientCoveringMap ρ FrameLifts)
    {B : Set M} {C : Set N} {h : Classified B} {k : Classified C}
    {frameAxes : FrameAxes E} {frameAxes' : FrameAxes H} {u : Reference h} {v : Reference k}
    {m : Ends B} {n : Ends C} {a b : B} {c : ℤˣ}
    {gluing : Glue B C a b} {l : BoundaryLifts π frameAxes u m} {t : BoundaryLifts ρ frameAxes' v n}

/-- Data of a gluing of marked coverings. The map of total spaces is
equivariant and covers the point identification. Its two lifts at the
identified point differ by the specified central deck transformation. -/
structure LiftGlue (gluing : Glue B C a b) (l : BoundaryLifts π frameAxes u m)
    (t : BoundaryLifts ρ frameAxes' v n) (c : ℤˣ) where
  liftMap : E → H
  cont : Continuous liftMap
  equiv : ∀ (q : FrameLifts) z, liftMap (q • z) = q • liftMap z
  base : ∀ z, ρ (liftMap z) = gluing.quotientMap (π z)
  seam : liftMap (l.lift a).val = central c • liftMap (l.lift b).val
  lift : ∀ x, liftMap (l.lift (gluing.boundaryEmbedding x)).val = (t.lift x).val
  port : m.pointData a = m.pointData b
  out : m.input a = false
  incoming : m.input b = true
  pointData : ∀ x, n.pointData x = m.pointData (gluing.boundaryEmbedding x)
  input : ∀ x, n.input x = m.input (gluing.boundaryEmbedding x)

namespace LiftGlue
variable (L : LiftGlue gluing l t c)

theorem seam_rev : L.liftMap (l.lift b).val = central c • L.liftMap (l.lift a).val := by
  rw [L.seam,← mul_smul,← central_mul,Int.units_mul_self,central_one,one_smul]

include L in
theorem same_path (x : C) (hm : gluing.boundaryEmbedding (k.mate x) = h.mate (gluing.boundaryEmbedding x)) :
    k.qAt hq t.lift x = h.qAt hp l.lift (gluing.boundaryEmbedding x) := by
  let γ := h.travel (gluing.boundaryEmbedding x)
  let δ : Path x.val (k.mate x).val := (γ.map gluing.cont).cast (gluing.boundary _).symm
    ((gluing.boundary _).symm.trans (congrArg (fun y : B => gluing.quotientMap y.val) hm))
  rw [k.qAt_eq hq _ _ δ]
  apply frameTransport_natural hp hq gluing.quotientMap L.liftMap L.cont L.equiv L.base γ δ rfl
  · exact L.lift x
  · rw [← hm]
    exact L.lift _

include L in
theorem partialTranspose (x : C) (j : B)
    (hh : gluing.quotientMap (h.mate (gluing.boundaryEmbedding x)).val = gluing.quotientMap j.val)
    (ht : L.liftMap (l.lift (h.mate (gluing.boundaryEmbedding x))).val = central c • L.liftMap (l.lift j).val)
    (hm : gluing.boundaryEmbedding (k.mate x) = h.mate j) :
    k.qAt hq t.lift x = h.qAt hp l.lift j * central c * h.qAt hp l.lift (gluing.boundaryEmbedding x) := by
  let mid := gluing.quotientMap j.val
  let z : ρ ⁻¹' {mid} := ⟨L.liftMap (l.lift j).val,(L.base _).trans (congrArg gluing.quotientMap
    (l.lift j).property)⟩
  let γ := h.travel (gluing.boundaryEmbedding x)
  let δ := h.travel j
  let p : Path x.val mid := (γ.map gluing.cont).cast (gluing.boundary _).symm hh.symm
  let q : Path mid (k.mate x).val := (δ.map gluing.cont).cast rfl
    ((gluing.boundary _).symm.trans (congrArg (fun y : B => gluing.quotientMap y.val) hm))
  have h₁ : frameTransport hq p (t.lift x) z = central c * h.qAt hp l.lift (gluing.boundaryEmbedding x) := by
    have hz : z.val = central c • L.liftMap (l.lift (h.mate (gluing.boundaryEmbedding x))).val := by
      rw [ht,← mul_smul,← central_mul,Int.units_mul_self,central_one,one_smul]
    have hx : (t.lift x).val = (1 : FrameLifts) • L.liftMap (l.lift (gluing.boundaryEmbedding
      x)).val := by rw [L.lift,one_smul]
    exact (frameTransport_natural_relabel hp hq gluing.quotientMap L.liftMap L.cont L.equiv L.base
      γ p rfl (l.lift (gluing.boundaryEmbedding x)) _ _ _ _ _ hx hz).trans (by rw [inv_one,mul_one]; rfl)
  have h₂ : frameTransport hq q z (t.lift (k.mate x)) = h.qAt hp l.lift j := by
    apply frameTransport_natural hp hq gluing.quotientMap L.liftMap L.cont L.equiv L.base δ q rfl
    · rfl
    · rw [← hm]
      exact L.lift _
  rw [k.qAt_eq hq _ _ (p.trans q),frameTransport_trans hq p q _ z _,h₁,h₂,mul_assoc]

end LiftGlue

end Wormholes.SmoothOne
