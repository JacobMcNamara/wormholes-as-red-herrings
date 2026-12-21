module

public import Wormholes.IntervalEndpointGluingValid
public import Wormholes.IntervalConfluence
public import Wormholes.IntervalTransport
public import Wormholes.IntervalUnion
public import Wormholes.IntervalDiagram
public import Wormholes.IntervalEmbedding

/-!
# Reflection of signed interval diagrams

Reflection negates active edge weights and seam weights. Inactive points
retain weight one, and closed components are unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open SignModel
open scoped Classical

variable {α β : Type*}

namespace SignedEndpointPair

def reflect (s : SignedEndpointPair α) : SignedEndpointPair α := ⟨s.leftEndpoint, s.rightEndpoint, -s.gluingSign⟩

@[simp] theorem reflect_leftEndpoint (s : SignedEndpointPair α) : s.reflect.leftEndpoint = s.leftEndpoint := rfl
@[simp] theorem reflect_rightEndpoint (s : SignedEndpointPair α) : s.reflect.rightEndpoint = s.rightEndpoint := rfl
@[simp] theorem reflect_gluingSign (s : SignedEndpointPair α) : s.reflect.gluingSign = -s.gluingSign := rfl

@[simp] theorem reflect_reflect (s : SignedEndpointPair α) : s.reflect.reflect = s := by
  simp [reflect]

@[simp] theorem reflect_away (s : SignedEndpointPair α) (x : α) :
    s.reflect.Away x ↔ s.Away x := Iff.rfl

@[simp] theorem reflect_sep (s t : SignedEndpointPair α) :
    s.reflect.Sep t.reflect ↔ s.Sep t := Iff.rfl

theorem reflect_injective : Function.Injective (reflect : SignedEndpointPair α → SignedEndpointPair α) :=
  Function.LeftInverse.injective reflect_reflect

theorem reflect_transport (s : SignedEndpointPair α) (f : Signed α β) :
    (s.transport f).reflect = s.reflect.transport f := by
  ext <;> simp [reflect, transport]

@[simp] theorem reflect_flip (s : SignedEndpointPair α) : s.flip.reflect = s.reflect.flip := rfl

@[simp] theorem reflect_inl (s : SignedEndpointPair α) :
    (s.inl β).reflect = s.reflect.inl β := rfl

@[simp] theorem reflect_inr (s : SignedEndpointPair β) :
    (s.inr α).reflect = s.reflect.inr α := rfl

end SignedEndpointPair

namespace IntervalGluingData

def reflect (p : IntervalGluingData α) : IntervalGluingData α where
  mate := p.mate
  weight x := if p.mate x = x then 1 else -p.weight x
  closed := p.closed

@[simp] theorem reflect_mate (p : IntervalGluingData α) (x : α) : p.reflect.mate x = p.mate x := rfl

theorem reflect_weight (p : IntervalGluingData α) (x : α) :
    p.reflect.weight x = if p.mate x = x then 1 else -p.weight x := rfl

theorem reflect_weight_active (p : IntervalGluingData α) (x : α) (hx : p.mate x ≠ x) :
    p.reflect.weight x = -p.weight x := ite_eq_right hx

@[simp] theorem reflect_closed (p : IntervalGluingData α) : p.reflect.closed = p.closed := rfl

theorem Valid.reflect {p : IntervalGluingData α} (h : p.Valid) : p.reflect.Valid where
  inv := h.inv
  fixed := by
    intro x hx
    exact ite_eq_left hx
  rev := by
    intro x hx
    have hn : p.mate (p.mate x) ≠ p.mate x := by
      rw [h.inv x]
      exact hx.symm
    change p.reflect.weight (p.mate x) = -p.reflect.weight x
    rw [reflect_weight_active p x hx, reflect_weight_active p _ hn]
    exact congrArg Neg.neg (h.rev x hx)

@[simp] theorem reflect_reflect (p : IntervalGluingData α) (h : p.Valid) : p.reflect.reflect = p := by
  apply IntervalGluingData.ext
  · rfl
  · funext x
    by_cases hx : p.mate x = x
    · simp [reflect_weight, hx, h.fixed x hx]
    · simp [reflect_weight, hx]
  · rfl

@[simp] theorem reflect_can (p : IntervalGluingData α) (s : SignedEndpointPair α) :
    p.reflect.CanGlue s.reflect ↔ p.CanGlue s := Iff.rfl

theorem reflect_extra (p : IntervalGluingData α) (s : SignedEndpointPair α) (hs : p.CanGlue s) :
    p.reflect.extra s.reflect = p.extra s := by
  simp [extra, reflect_weight, hs.2.2]

theorem reflect_sew (p : IntervalGluingData α) (s : SignedEndpointPair α) (h : p.Valid) (hs : p.CanGlue s) :
    (p.sew s).reflect = p.reflect.sew s.reflect := by
  apply IntervalGluingData.ext
  · rfl
  · funext x
    by_cases ha : s.Away x
    · by_cases hx : p.mate x = x
      · have hl : p.mate x ≠ s.leftEndpoint := by simpa only [hx] using ha.1
        have hr : p.mate x ≠ s.rightEndpoint := by simpa only [hx] using ha.2
        have hnew : (p.sew s).mate x = x := by
          simp only [sew, ite_eq_left ha, ite_eq_right hl, ite_eq_right hr]
          exact hx
        rw [reflect_weight, ite_eq_left hnew]
        simp only [sew, SignedEndpointPair.reflect_away, reflect_mate, SignedEndpointPair.reflect_leftEndpoint,
          SignedEndpointPair.reflect_rightEndpoint,
          ite_eq_left ha, ite_eq_right hl, ite_eq_right hr, reflect_weight, ite_eq_left hx]
      · have hnew := (sew_active h hs x).mpr ⟨ha, hx⟩
        rw [reflect_weight, ite_eq_right hnew]
        simp only [sew, SignedEndpointPair.reflect_away, reflect_mate, SignedEndpointPair.reflect_leftEndpoint,
          SignedEndpointPair.reflect_rightEndpoint,
          SignedEndpointPair.reflect_gluingSign, ite_eq_left ha]
        by_cases hl : p.mate x = s.leftEndpoint
        · simp only [ite_eq_left hl, reflect_weight_active p x hx,
            reflect_weight_active p s.rightEndpoint hs.2.2, neg_mul, mul_neg, neg_neg]
        · by_cases hr : p.mate x = s.rightEndpoint
          · simp only [ite_eq_right hl, ite_eq_left hr, reflect_weight_active p x hx,
              reflect_weight_active p s.leftEndpoint hs.2.1, neg_mul, mul_neg, neg_neg]
          · simp only [ite_eq_right hl, ite_eq_right hr, reflect_weight_active p x hx]
    · have hnew : (p.sew s).mate x = x := by simp [sew, ha]
      rw [reflect_weight, ite_eq_left hnew]
      simp only [sew, SignedEndpointPair.reflect_away, ite_eq_right ha]
  · change p.closed * p.extra s = p.closed * p.reflect.extra s.reflect
    rw [reflect_extra p s hs]

theorem reflect_transport (p : IntervalGluingData α) (f : Signed α β) :
    (p.transport f).reflect = p.reflect.transport f := by
  apply IntervalGluingData.ext
  · rfl
  · funext y
    obtain ⟨x, rfl⟩ := f.pointEquiv.surjective y
    rw [reflect_weight, transport_mate, transport_weight, transport_weight]
    by_cases hx : p.mate x = x
    · simp [reflect_weight, hx, Int.units_mul_self]
    · simp [reflect_weight, hx]
  · rfl

theorem reflect_sum (p : IntervalGluingData α) (q : IntervalGluingData β) :
    (p.sum q).reflect = p.reflect.sum q.reflect := by
  apply IntervalGluingData.ext
  · rfl
  · funext x
    cases x <;> simp [reflect_weight]
  · rfl

theorem reflect_pad (p : IntervalGluingData α) (e : α ↪ β) :
    (p.pad e).reflect = p.reflect.pad e := by
  apply IntervalGluingData.ext
  · rfl
  · funext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      rw [reflect_weight, pad_mate, pad_weight, pad_weight, reflect_weight]
      simp only [e.injective.eq_iff]
    · rw [reflect_weight, pad_mate_out p e hx, ite_eq_left rfl, pad_weight_out p.reflect e hx]
  · rfl

variable {p : IntervalGluingData α} {L : List (SignedEndpointPair α)} {S : Finset (SignedEndpointPair α)}

theorem Batch.reflect (h : p.Batch L) : p.reflect.Batch (L.map SignedEndpointPair.reflect) where
  valid := h.valid.reflect
  active := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (p.reflect_can s).mpr (h.active s hs)
  separated := by
    rw [List.pairwise_map]
    exact h.separated.imp (fun {s t} hs => (s.reflect_sep t).mpr hs)

theorem reflect_run (p : IntervalGluingData α) (L : List (SignedEndpointPair α)) (h : p.Batch L) :
    (p.run L).reflect = p.reflect.run (L.map SignedEndpointPair.reflect) := by
  induction L generalizing p with
  | nil => rfl
  | cons s L ih =>
    rw [run_cons, List.map_cons, run_cons, ih _ h.after, p.reflect_sew s h.valid h.can]

private theorem reflect_image_mem_map (S : Finset (SignedEndpointPair α)) (t : SignedEndpointPair α) :
    t ∈ S.image SignedEndpointPair.reflect ↔ t ∈ S.toList.map SignedEndpointPair.reflect := by
  simp only [Finset.mem_image, List.mem_map, Finset.mem_toList]

theorem Ready.reflect (h : p.Ready S) : p.reflect.Ready (S.image SignedEndpointPair.reflect) :=
  ready_of_batch (Batch.reflect h) (reflect_image_mem_map S)

theorem reflect_glue (p : IntervalGluingData α) (S : Finset (SignedEndpointPair α)) (h : p.Ready S) :
    (p.glue S).reflect = p.reflect.glue (S.image SignedEndpointPair.reflect) := by
  change (p.run S.toList).reflect = _
  rw [reflect_run p S.toList h]
  exact (glue_eq_run (Batch.reflect h) (reflect_image_mem_map S)).symm

end IntervalGluingData

namespace IntervalDiagram

def reflect (p : IntervalDiagram α) : IntervalDiagram α where
  gluingData := p.gluingData.reflect
  valid := p.valid.reflect
  full := p.full

@[simp] theorem reflect_gluingData (p : IntervalDiagram α) : p.reflect.gluingData = p.gluingData.reflect := rfl

@[simp] theorem reflect_reflect (p : IntervalDiagram α) : p.reflect.reflect = p :=
  IntervalDiagram.ext (p.gluingData.reflect_reflect p.valid)

theorem reflect_transport (p : IntervalDiagram α) (f : Signed α β) :
    (p.transport f).reflect = p.reflect.transport f :=
  IntervalDiagram.ext (p.gluingData.reflect_transport f)

theorem reflect_sum (p : IntervalDiagram α) (q : IntervalDiagram β) :
    (p.sum q).reflect = p.reflect.sum q.reflect :=
  IntervalDiagram.ext (p.gluingData.reflect_sum q.gluingData)

end IntervalDiagram

end Wormholes.PinPair
