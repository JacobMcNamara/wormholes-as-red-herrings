module

public import Wormholes.StabilizedCliffordCover
public import Wormholes.StabilizedMatching

/-!
# Interval and circle transports in the real pin group

Each oriented strand has an actual pin lift with the prescribed action
on the two chosen axes. Reversing a strand inverts its lift. Closed
components carry their holonomies with multiplicity, independently of
orientation and of a choice of frame.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint PinPoint.Stable

/-- Restrict the embedding to the entire fiber over a pair of axis directions. -/
def pinFiberEquiv (b : Bool × Bool) :
    {q : FrameLifts // project q = b} ≃ {p : pinGroup plane // Carries p b} :=
  Equiv.ofBijective (fun q => ⟨pin q.val, by simpa only [q.property] using pin_carries q.val⟩) (by
    constructor
    · intro q r h
      exact Subtype.ext (pin_injective (congrArg Subtype.val h))
    · rintro ⟨p, hp⟩
      obtain ⟨q, ⟨he, hq⟩, _⟩ := (carries_iff _ _).mp hp
      exact ⟨⟨q, hq⟩, Subtype.ext he⟩)

@[simp] theorem pinFiberEquiv_val (b : Bool × Bool) (q : {q : FrameLifts // project q = b}) :
    (pinFiberEquiv b q).val = pin q.val := rfl

@[simp] theorem pin_pinFiberEquiv_symm (b : Bool × Bool)
    (p : {p : pinGroup plane // Carries p b}) :
    pin ((pinFiberEquiv b).symm p).val = p.val :=
  congrArg Subtype.val ((pinFiberEquiv b).apply_symm_apply p)

section Strand

variable (A B : Point) (e f : Bool)

theorem strand_pin_iff (p : pinGroup plane) :
    (∃! s, pin (strand A B e f s) = p) ↔ Carries p (directions A B e f) := by
  constructor
  · rintro ⟨s, rfl, _⟩
    exact project_strand A B e f s ▸ pin_carries (strand A B e f s)
  · intro hp
    obtain ⟨q, ⟨rfl, hq⟩, _⟩ := (carries_iff _ _).mp hp
    obtain ⟨s, hs, hu⟩ := (strand_iff A B e f q).mpr hq
    exact ⟨s, congrArg pin hs, fun t ht => hu _ (pin_injective ht)⟩

theorem strand_pin_inv (s : ℤˣ) :
    pin (strand B A f e (-s)) = (pin (strand A B e f s))⁻¹ := by
  rw [strand_inv, map_inv]

def pinStrandEquiv : ℤˣ ≃ {p : pinGroup plane // Carries p (directions A B e f)} :=
  (strandEquiv A B e f).trans (pinFiberEquiv _)

@[simp] theorem pinStrandEquiv_val (s : ℤˣ) :
    (pinStrandEquiv A B e f s).val = pin (strand A B e f s) := rfl

end Strand

/-- Holonomy acting trivially on both axes. -/
abbrev PinHolonomy := {p : pinGroup plane // Carries p (false, false)}

def pinHolonomy : Holonomy ≃ PinHolonomy := pinFiberEquiv (false, false)

@[simp] theorem pinHolonomy_val (q : Holonomy) : (pinHolonomy q).val = pin q.val := rfl

/-- Closing a strand records exactly its transport as the circle holonomy. -/
theorem strand_pin_circle (A : Point) (s : ℤˣ) :
    pin (strand A A true false s) = (pinHolonomy (holonomy s)).val := by
  rw [strand_circle]
  rfl

/-- Joining two oriented strands multiplies their actual pin transports,
including an arbitrary central seam sign. -/
theorem strand_pin_sew (A B C : Point) (e g : Bool) (s t c : ℤˣ) :
    pin (strand B C true g t) * (pinHolonomy (holonomy c)).val * pin (strand A B e false s) =
      pin (strand A C e g (s * c * t)) := by
  rw [← strand_sew A B C e g s t c, map_mul, map_mul]
  rfl

theorem pinHolonomy_inverse (p : PinHolonomy) : p.val⁻¹ = p.val := by
  obtain ⟨q, rfl⟩ := pinHolonomy.surjective p
  rw [pinHolonomy_val, ← map_inv, holonomy_inverse]

/-- Frame independence holds even for pin changes of frame outside the diagonal subgroup. -/
theorem pinHolonomy_conjugate (p : PinHolonomy) (g : pinGroup plane) :
    g * p.val * g⁻¹ = p.val := by
  have he : p.val = 1 ∨ p.val = pin deck :=
    pin_kernel p.val ((carries_iff_intertwines _ _).mp p.property)
  suffices h : g * p.val = p.val * g by rw [h, mul_inv_cancel_right]
  rcases he with h | h
  · rw [h, one_mul, mul_one]
  · rw [h]
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, pin_val, clifford_deck, mul_neg_one, neg_one_mul]

def pinHolonomyMultiset : Multiset Holonomy ≃ Multiset PinHolonomy where
  toFun c := c.map pinHolonomy
  invFun c := c.map pinHolonomy.symm
  left_inv c := by simp [Multiset.map_map]
  right_inv c := by simp [Multiset.map_map]

def pinCircleEquiv : Circles ≃ Multiset PinHolonomy := circleEquiv.trans pinHolonomyMultiset

@[simp] theorem pinCircle_one : pinCircleEquiv 1 = 0 := rfl

@[simp] theorem pinCircle_mul (c d : Circles) :
    pinCircleEquiv (c * d) = pinCircleEquiv c + pinCircleEquiv d := by
  change (circleEquiv (c * d)).map pinHolonomy = _
  rw [circle_mul, Multiset.map_add]
  rfl

@[simp] theorem pinCircle_single (s : ℤˣ) :
    pinCircleEquiv (Circles.single s) = {pinHolonomy (holonomy s)} := rfl

variable {α : Type*}

/-- Pin-labeled matchings with inverse transports on reversed edges. -/
@[ext] structure PinMatching (m : Ends α) where
  mate : α → α
  label : α → pinGroup plane
  circles : Multiset PinHolonomy
  twice : Function.Involutive mate
  active : ∀ x, mate x ≠ x
  proj : ∀ x, Carries (label x) (m.dirs x (mate x))
  reverse : ∀ x, label (mate x) = (label x)⁻¹

variable {m : Ends α}

def Matching.toPin (p : Matching m) : PinMatching m where
  mate := p.mate
  label x := pin (p.label x)
  circles := pinHolonomyMultiset p.circles
  twice := p.twice
  active := p.active
  proj x := p.proj x ▸ pin_carries (p.label x)
  reverse x := by rw [p.reverse, map_inv]

namespace PinMatching

variable (p : PinMatching m)

def liftAt (x : α) : FrameLifts :=
  ((pinFiberEquiv (m.dirs x (p.mate x))).symm ⟨p.label x, p.proj x⟩).val

@[simp] theorem pin_liftAt (x : α) : pin (p.liftAt x) = p.label x :=
  pin_pinFiberEquiv_symm _ ⟨p.label x, p.proj x⟩

def toMatching : Matching m where
  mate := p.mate
  label := p.liftAt
  circles := pinHolonomyMultiset.symm p.circles
  twice := p.twice
  active := p.active
  proj x := ((pinFiberEquiv _).symm ⟨p.label x, p.proj x⟩).property
  reverse x := by
    apply pin_injective
    rw [map_inv, pin_liftAt, pin_liftAt, p.reverse]

end PinMatching

variable (m)

def framePinEquiv : Matching m ≃ PinMatching m where
  toFun := Matching.toPin
  invFun := PinMatching.toMatching
  left_inv p := by
    apply Matching.ext
    · rfl
    · funext x
      exact pin_injective (p.toPin.pin_liftAt x)
    · exact pinHolonomyMultiset.symm_apply_apply _
  right_inv p := by
    apply PinMatching.ext
    · rfl
    · exact funext p.pin_liftAt
    · exact pinHolonomyMultiset.apply_symm_apply _

/-- Sign diagrams and actual pin-labeled matchings encode precisely the same data. -/
def pinMatchingEquiv : IntervalDiagram α ≃ PinMatching m := (matchingEquiv m).trans (framePinEquiv m)

@[simp] theorem pinMatchingEquiv_mate (f : IntervalDiagram α) :
    (pinMatchingEquiv m f).mate = f.gluingData.mate := rfl

@[simp] theorem pinMatchingEquiv_label (f : IntervalDiagram α) (x : α) :
    (pinMatchingEquiv m f).label x =
      pin (strand (m.pointData x) (m.pointData (f.gluingData.mate x)) (m.input x) (m.input (f.gluingData.mate x))
        (f.gluingData.weight x)) := rfl

@[simp] theorem pinMatchingEquiv_circles (f : IntervalDiagram α) :
    (pinMatchingEquiv m f).circles = pinCircleEquiv f.gluingData.closed := rfl

end Wormholes.PinPair.Stable
