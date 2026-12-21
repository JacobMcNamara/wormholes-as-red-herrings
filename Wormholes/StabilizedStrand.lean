module

public import Wormholes.StabilizedFrame
public import Wormholes.StabilizedEdge

/-!
# Two-axis frame transports for all four kinds of interval ends
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint PinPoint.Stable
open scoped Classical

variable (A B : Point) (e f : Bool) (s : ℤˣ)

def edgeIndex : ZMod 4 :=
  (exists_unique_lift (edgeLabel_fourth A B e f s)).exists.choose

@[simp] theorem lift_edgeIndex : lift (edgeIndex A B e f s) = edgeLabel A B e f s :=
  (exists_unique_lift (edgeLabel_fourth A B e f s)).exists.choose_spec

def strand : FrameLifts := frameElement A B (edgeIndex A B e f s)

def directions : Bool × Bool := (!((A.negativeNormal ^^ e) ^^ (B.negativeNormal ^^ f)),A.negativeGauge ^^
    B.negativeGauge)

theorem normal_bit : sign (A.negativeNormal ^^ e) = edgeNormal A e := by
  cases e <;> simp [edgeNormal,normal]

theorem project_strand : project (strand A B e f s) = directions A B e f := by
  rw [strand,project_frameElement,directions]
  congr 1
  apply sign_injective
  rw [← lift_sq,lift_edgeIndex,edgeLabel_sq,sign_not,sign_xor,normal_bit,normal_bit]

theorem strand_neg :
    strand A B e f (-s) = strand A B e f s * deck := by
  rw [strand,strand,← frameElement_add_deck]
  apply congrArg (frameElement A B)
  apply lift_injective
  rw [lift_edgeIndex,lift_add,lift_two,lift_edgeIndex,edgeLabel_neg,mul_neg_one]

theorem strand_inv :
    strand B A f e (-s) = (strand A B e f s)⁻¹ := by
  rw [strand,strand,← frameElement_inv]
  apply congrArg (frameElement B A)
  apply lift_injective
  rw [lift_edgeIndex,lift_neg,lift_edgeIndex,edgeLabel_reverse_conj]

theorem strand_injective : Function.Injective (strand A B e f) := by
  intro u v h
  have he := congrArg lift (frameElement_injective A B h)
  rw [lift_edgeIndex,lift_edgeIndex] at he
  exact edgeLabel_injective A B e f he

theorem strand_iff (q : FrameLifts) :
    (∃! u, strand A B e f u = q) ↔ project q = directions A B e f := by
  constructor
  · rintro ⟨u,rfl,_⟩
    exact project_strand _ _ _ _ _
  · intro h
    have hex : ∃ u, strand A B e f u = q := by
      rw [← project_strand A B e f 1] at h
      rcases (project_fiber q _).mp h with he|he
      · exact ⟨1,he.symm⟩
      · exact ⟨-1,(strand_neg A B e f 1).trans he.symm⟩
    obtain ⟨u,hu⟩ := hex
    exact ⟨u,hu,fun v hv => strand_injective _ _ _ _ (hv.trans hu.symm)⟩

def strandEquiv : ℤˣ ≃ {q : FrameLifts // project q = directions A B e f} :=
  Equiv.ofBijective (fun u => ⟨strand A B e f u,project_strand _ _ _ _ _⟩)
    ⟨fun _ _ h => strand_injective _ _ _ _ (congrArg Subtype.val h),by
      rintro ⟨q,hq⟩
      obtain ⟨u,hu,_⟩ := (strand_iff A B e f q).mpr hq
      exact ⟨u,Subtype.ext hu⟩⟩

end Wormholes.PinPair.Stable
