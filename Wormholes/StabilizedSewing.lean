module

public import Wormholes.StabilizedMatching
public import Wormholes.IntervalEmbedding

/-!
# Recognizing a signed sewing from its stabilized transports

The three local mate and quaternion equations determine all surviving
edge signs. A separate equality records the closed components, including
a circle that may have been created by the seam.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical

namespace IntervalGluingData

variable {α β : Type*}

theorem pad_sew_eq_of_cases (p : IntervalGluingData α) (q : IntervalGluingData β) (e : β ↪ α) (a b : α) (c : ℤˣ)
    (hrange : ∀ z, z ∈ Set.range e ↔ z ≠ a ∧ z ≠ b)
    (hm : ∀ x, e (q.mate x) =
      if p.mate (e x) = a then p.mate b else if p.mate (e x) = b then p.mate a else p.mate (e x))
    (hw : ∀ x, q.weight x =
      if p.mate (e x) = a then p.weight (e x) * c * p.weight b else
      if p.mate (e x) = b then p.weight (e x) * (-c) * p.weight a else p.weight (e x))
    (hc : q.closed = p.closed * p.extra ⟨a,b,c⟩) : q.pad e = p.sew ⟨a,b,c⟩ := by
  apply IntervalGluingData.ext
  · funext z
    by_cases hz : z ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hz
      have ha : (⟨a,b,c⟩ : SignedEndpointPair α).Away (e x) := (hrange (e x)).mp ⟨x,rfl⟩
      rw [pad_mate]
      simpa only [sew, ite_eq_left ha] using hm x
    · have ha : ¬(⟨a,b,c⟩ : SignedEndpointPair α).Away z := fun ha => hz ((hrange z).mpr ha)
      rw [pad_mate_out q e hz]
      simp only [sew, ite_eq_right ha]
  · funext z
    by_cases hz : z ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hz
      have ha : (⟨a,b,c⟩ : SignedEndpointPair α).Away (e x) := (hrange (e x)).mp ⟨x,rfl⟩
      rw [pad_weight]
      simpa only [sew, ite_eq_left ha] using hw x
    · have ha : ¬(⟨a,b,c⟩ : SignedEndpointPair α).Away z := fun ha => hz ((hrange z).mpr ha)
      rw [pad_weight_out q e hz]
      simp only [sew, ite_eq_right ha]
  · exact hc

end IntervalGluingData

namespace Stable

open PinPoint PinPoint.Stable

theorem strand_sew_opposite (A B C : Point) (e g : Bool) (s t c : ℤˣ) :
    strand B C false g t * central c * strand A B e true s =
      strand A C e g (s * (-c) * t) := by
  rw [mul_assoc, central_comm c, ← mul_assoc, strand_glue_opposite, ← strand_twist]
  congr 1
  simp only [neg_mul, mul_neg]
  ac_rfl

variable {α β : Type*}

theorem sew_eq_of_labels (m : Ends α) (n : Ends β) (p : IntervalDiagram α) (q : IntervalDiagram β)
    (e : β ↪ α) (a b : α) (c : ℤˣ)
    (hrange : ∀ z, z ∈ Set.range e ↔ z ≠ a ∧ z ≠ b)
    (hab : m.pointData a = m.pointData b) (ha : m.input a = false) (hb : m.input b = true)
    (hmark : ∀ x, n.pointData x = m.pointData (e x)) (hinput : ∀ x, n.input x = m.input (e x))
    (hleft : ∀ x, p.gluingData.mate (e x) = a →
      e (q.gluingData.mate x) = p.gluingData.mate b ∧
        (ofDiagram n q).label x =
          (ofDiagram m p).label b * central c * (ofDiagram m p).label (e x))
    (hright : ∀ x, p.gluingData.mate (e x) = b →
      e (q.gluingData.mate x) = p.gluingData.mate a ∧
        (ofDiagram n q).label x =
          (ofDiagram m p).label a * central c * (ofDiagram m p).label (e x))
    (haway : ∀ x, p.gluingData.mate (e x) ≠ a → p.gluingData.mate (e x) ≠ b →
      e (q.gluingData.mate x) = p.gluingData.mate (e x) ∧
        (ofDiagram n q).label x = (ofDiagram m p).label (e x))
    (hclosed : q.gluingData.closed = p.gluingData.closed * p.gluingData.extra ⟨a,b,c⟩) :
    q.gluingData.pad e = p.gluingData.sew ⟨a,b,c⟩ := by
  have hleft_sign (x : β) (hx : p.gluingData.mate (e x) = a) :
      q.gluingData.weight x = p.gluingData.weight (e x) * c * p.gluingData.weight b := by
    obtain ⟨hm, hl⟩ := hleft x hx
    change strand (n.pointData x) (n.pointData (q.gluingData.mate x)) (n.input x)
      (n.input (q.gluingData.mate x)) (q.gluingData.weight x) =
      strand (m.pointData b) (m.pointData (p.gluingData.mate b)) (m.input b) (m.input (p.gluingData.mate b))
        (p.gluingData.weight b) * central c *
      strand (m.pointData (e x)) (m.pointData (p.gluingData.mate (e x))) (m.input (e x))
        (m.input (p.gluingData.mate (e x))) (p.gluingData.weight (e x)) at hl
    rw [hmark x, hmark (q.gluingData.mate x), hinput x, hinput (q.gluingData.mate x), hm, hx, ha, hb, ← hab,
      strand_sew] at hl
    exact strand_injective _ _ _ _ hl
  have hright_sign (x : β) (hx : p.gluingData.mate (e x) = b) :
      q.gluingData.weight x = p.gluingData.weight (e x) * (-c) * p.gluingData.weight a := by
    obtain ⟨hm, hl⟩ := hright x hx
    change strand (n.pointData x) (n.pointData (q.gluingData.mate x)) (n.input x)
      (n.input (q.gluingData.mate x)) (q.gluingData.weight x) =
      strand (m.pointData a) (m.pointData (p.gluingData.mate a)) (m.input a) (m.input (p.gluingData.mate a))
        (p.gluingData.weight a) * central c *
      strand (m.pointData (e x)) (m.pointData (p.gluingData.mate (e x))) (m.input (e x))
        (m.input (p.gluingData.mate (e x))) (p.gluingData.weight (e x)) at hl
    rw [hmark x, hmark (q.gluingData.mate x), hinput x, hinput (q.gluingData.mate x), hm, hx, ha, hb, hab,
      strand_sew_opposite] at hl
    exact strand_injective _ _ _ _ hl
  have haway_sign (x : β) (hl : p.gluingData.mate (e x) ≠ a) (hr : p.gluingData.mate (e x) ≠ b) :
      q.gluingData.weight x = p.gluingData.weight (e x) := by
    obtain ⟨hm, he⟩ := haway x hl hr
    change strand (n.pointData x) (n.pointData (q.gluingData.mate x)) (n.input x)
      (n.input (q.gluingData.mate x)) (q.gluingData.weight x) =
      strand (m.pointData (e x)) (m.pointData (p.gluingData.mate (e x))) (m.input (e x))
        (m.input (p.gluingData.mate (e x))) (p.gluingData.weight (e x)) at he
    rw [hmark x, hmark (q.gluingData.mate x), hinput x, hinput (q.gluingData.mate x), hm] at he
    exact strand_injective _ _ _ _ he
  apply IntervalGluingData.pad_sew_eq_of_cases p.gluingData q.gluingData e a b c hrange _ _ hclosed
  · intro x
    split_ifs with hl hr
    · exact (hleft x hl).1
    · exact (hright x hr).1
    · exact (haway x hl hr).1
  · intro x
    split_ifs with hl hr
    · exact hleft_sign x hl
    · exact hright_sign x hr
    · exact haway_sign x hl hr

end Stable
end Wormholes.PinPair
