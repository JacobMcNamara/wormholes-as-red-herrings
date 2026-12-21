module

public import Wormholes.IntervalGluingData
public import Wormholes.SignCarrier

/-!
# Signed relabeling of intervals and seams

Each endpoint contributes one sign. Signs at glued points cancel in
pairs, both when two paths are spliced and when a circle is closed.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open SignModel
open scoped Classical

variable {α β γ : Type*}

namespace SignedEndpointPair

variable (s t : SignedEndpointPair α) (f : Signed α β)

def transport : SignedEndpointPair β :=
  ⟨f.pointEquiv s.leftEndpoint, f.pointEquiv s.rightEndpoint, f.weight s.leftEndpoint * f.weight
    s.rightEndpoint * s.gluingSign⟩

@[simp] theorem transport_leftEndpoint : (s.transport f).leftEndpoint = f.pointEquiv s.leftEndpoint := rfl
@[simp] theorem transport_rightEndpoint : (s.transport f).rightEndpoint = f.pointEquiv s.rightEndpoint := rfl
@[simp] theorem transport_gluingSign : (s.transport f).gluingSign = f.weight s.leftEndpoint * f.weight s.rightEndpoint * s.gluingSign := rfl

@[simp] theorem transport_ident : s.transport (Signed.ident α) = s := by
  ext <;> simp

theorem transport_comp (g : Signed β γ) (f : Signed α β) :
    s.transport (Signed.comp g f) = (s.transport f).transport g := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · simp only [transport_gluingSign, transport_leftEndpoint, transport_rightEndpoint, Signed.comp_weight]
    ac_rfl

@[simp] theorem transport_flip : s.flip.transport f = (s.transport f).flip := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · change f.weight s.rightEndpoint * f.weight s.leftEndpoint * -s.gluingSign =
      -(f.weight s.leftEndpoint * f.weight s.rightEndpoint * s.gluingSign)
    rw [mul_neg, mul_comm (f.weight s.rightEndpoint)]

@[simp] theorem transport_away (x : α) : (s.transport f).Away (f.pointEquiv x) ↔ s.Away x := by
  simp [Away]

@[simp] theorem transport_sep :
    (s.transport f).Sep (t.transport f) ↔ s.Sep t := by
  simp [Sep]

end SignedEndpointPair

namespace IntervalGluingData

variable (p : IntervalGluingData α) (s : SignedEndpointPair α) (f : Signed α β)

def transport : IntervalGluingData β where
  mate y := f.pointEquiv (p.mate (f.pointEquiv.symm y))
  weight y := f.weight (f.pointEquiv.symm y) * f.weight (p.mate (f.pointEquiv.symm y)) * p.weight
    (f.pointEquiv.symm y)
  closed := p.closed

@[simp] theorem transport_mate (x : α) :
    (p.transport f).mate (f.pointEquiv x) = f.pointEquiv (p.mate x) := by simp [transport]

@[simp] theorem transport_weight (x : α) :
    (p.transport f).weight (f.pointEquiv x) = f.weight x * f.weight (p.mate x) * p.weight
      x := by simp [transport]

@[simp] theorem transport_closed : (p.transport f).closed = p.closed := rfl

@[simp] theorem transport_ident : p.transport (Signed.ident α) = p := by
  apply IntervalGluingData.ext
  · rfl
  · funext x
    simp [transport, Signed.ident]
  · rfl

theorem transport_comp (g : Signed β γ) (f : Signed α β) :
    p.transport (Signed.comp g f) = (p.transport f).transport g := by
  apply IntervalGluingData.ext
  · funext y
    obtain ⟨x, rfl⟩ := (Signed.comp g f).pointEquiv.surjective y
    rw [transport_mate, Signed.comp_pointEquiv_apply g f x, transport_mate, transport_mate]
    rfl
  · funext y
    obtain ⟨x, rfl⟩ := (Signed.comp g f).pointEquiv.surjective y
    rw [transport_weight, Signed.comp_pointEquiv_apply, transport_weight, transport_mate, transport_weight,
      Signed.comp_weight, Signed.comp_weight]
    ac_rfl
  · rfl

@[simp] theorem transport_inv :
    (p.transport f).transport (Signed.inv f) = p := by
  rw [← transport_comp, Signed.inv_comp, transport_ident]

theorem Valid.transport {p : IntervalGluingData α} (h : p.Valid) (f : Signed α β) :
    (p.transport f).Valid where
  inv := by
    intro y
    obtain ⟨x, rfl⟩ := f.pointEquiv.surjective y
    rw [transport_mate, transport_mate, h.inv]
  fixed := by
    intro y hy
    obtain ⟨x, rfl⟩ := f.pointEquiv.surjective y
    rw [transport_mate, Equiv.apply_eq_iff_eq] at hy
    rw [transport_weight, hy, h.fixed x hy, Int.units_mul_self, one_mul]
  rev := by
    intro y hy
    obtain ⟨x, rfl⟩ := f.pointEquiv.surjective y
    rw [transport_mate, Ne, Equiv.apply_eq_iff_eq] at hy
    rw [transport_mate, transport_weight, h.inv, h.rev x hy, transport_weight,
      mul_neg, mul_comm (f.weight (p.mate x))]

@[simp] theorem transport_valid : (p.transport f).Valid ↔ p.Valid := by
  constructor
  · intro h
    exact (p.transport_inv f) ▸ h.transport (Signed.inv f)
  · exact fun h => h.transport f

@[simp] theorem transport_can :
    (p.transport f).CanGlue (s.transport f) ↔ p.CanGlue s := by
  simp [CanGlue]

theorem transport_extra (hp : p.Valid) :
    (p.transport f).extra (s.transport f) = p.extra s := by
  simp only [extra, SignedEndpointPair.transport_leftEndpoint, transport_mate, SignedEndpointPair.transport_rightEndpoint,
    Equiv.apply_eq_iff_eq, SignedEndpointPair.transport_gluingSign, transport_weight]
  split
  · next h =>
      rw [hp.symm h, mul_comm (f.weight s.rightEndpoint) (f.weight s.leftEndpoint), mul_mul_mul_comm,
        Int.units_mul_self, one_mul]
  · rfl

theorem transport_sew_mate (x : α) :
    ((p.sew s).transport f).mate (f.pointEquiv x) =
      ((p.transport f).sew (s.transport f)).mate (f.pointEquiv x) := by
  simp only [transport_mate, sew, SignedEndpointPair.transport_away, SignedEndpointPair.transport_leftEndpoint,
    SignedEndpointPair.transport_rightEndpoint,
    Equiv.apply_eq_iff_eq]
  split_ifs <;> rfl

private theorem splice_sign (x y u v a b c : ℤˣ) :
    x * y * (a * b * c) = x * u * a * (u * v * b) * (v * y * c) := by
  calc
    _ = (u * u) * (v * v) * (x * y * (a * b * c)) := by
      rw [Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]
    _ = _ := by ac_rfl

theorem transport_sew_weight (x : α) :
    ((p.sew s).transport f).weight (f.pointEquiv x) =
      ((p.transport f).sew (s.transport f)).weight (f.pointEquiv x) := by
  simp only [transport_weight, sew, SignedEndpointPair.transport_away, transport_mate, SignedEndpointPair.transport_leftEndpoint,
    SignedEndpointPair.transport_rightEndpoint, Equiv.apply_eq_iff_eq, SignedEndpointPair.transport_gluingSign]
  split_ifs with _ hl hr
  · rw [hl]
    exact splice_sign _ _ _ _ _ _ _
  · rw [hr, ← mul_neg, mul_comm (f.weight s.leftEndpoint) (f.weight s.rightEndpoint)]
    exact splice_sign _ _ _ _ _ _ _
  · rfl
  · rw [Int.units_mul_self, one_mul]

/-- Relabeling commutes with one gluing. Validity is used only when a
circle is created, to recover the partner of the second endpoint. -/
theorem transport_sew (hp : p.Valid) :
    (p.sew s).transport f = (p.transport f).sew (s.transport f) := by
  apply IntervalGluingData.ext
  · funext y
    obtain ⟨x, rfl⟩ := f.pointEquiv.surjective y
    exact p.transport_sew_mate s f x
  · funext y
    obtain ⟨x, rfl⟩ := f.pointEquiv.surjective y
    exact p.transport_sew_weight s f x
  · change p.closed * p.extra s = p.closed * (p.transport f).extra (s.transport f)
    rw [p.transport_extra s f hp]

end IntervalGluingData
end Wormholes.PinPair
