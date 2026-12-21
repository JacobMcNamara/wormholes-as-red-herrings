module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Bases

/-!
# Gluing two ambient spaces along an open partial homeomorphism

The relation on the disjoint union is equality on either summand
and the graph of the chart change between them. Each summand is an
open subspace of the quotient. This construction requires no separation
hypothesis on the gluing or on the ambient spaces.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ

open Set Topology TopologicalSpace

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph X Y)

namespace Double

def related : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl x' => x = x'
  | .inl x, .inr y => x ∈ e.source ∧ e x = y
  | .inr y, .inl x => x ∈ e.source ∧ e x = y
  | .inr y, .inr y' => y = y'

theorem related_equivalence : Equivalence (related e) where
  refl a := by cases a <;> rfl
  symm := by
    rintro (x | y) (z | w) h
    · exact Eq.symm h
    · exact h
    · exact h
    · exact Eq.symm h
  trans := by
    rintro (x | y) (z | w) (a | b) h k <;> simp only [related] at h k ⊢
    · exact h.trans k
    · exact h.symm ▸ k
    · exact e.injOn h.1 k.1 (h.2.trans k.2.symm)
    · exact ⟨h.1, h.2.trans k⟩
    · exact k ▸ h
    · exact h.2.symm.trans k.2
    · exact ⟨k.1, k.2.trans h.symm⟩
    · exact h.trans k

def setoid : Setoid (X ⊕ Y) := ⟨related e, related_equivalence e⟩

end Double

def Double := Quotient (Double.setoid e)

namespace Double

instance : TopologicalSpace (Double e) := inferInstanceAs (TopologicalSpace (Quotient (setoid e)))

def projection : X ⊕ Y → Double e := Quotient.mk (setoid e)

def left (x : X) : Double e := projection e (.inl x)

def right (y : Y) : Double e := projection e (.inr y)

theorem cover (z : Double e) : (∃ x, left e x = z) ∨ (∃ y, right e y = z) := by
  obtain ⟨x | y, rfl⟩ := Quotient.exists_rep (s := setoid e) z
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

theorem left_eq_right {x : X} {y : Y} :
    left e x = right e y ↔ x ∈ e.source ∧ e x = y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem left_injective : Function.Injective (left e) := fun _ _ h => Quotient.exact h

theorem right_injective : Function.Injective (right e) := fun _ _ h => Quotient.exact h

theorem isOpen_iff {U : Set (Double e)} :
    IsOpen U ↔ IsOpen (left e ⁻¹' U) ∧ IsOpen (right e ⁻¹' U) := Iff.rfl

theorem right_preimage_left (U : Set X) :
    right e ⁻¹' (left e '' U) = e '' (e.source ∩ U) := by
  ext y
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x, ⟨((left_eq_right e).mp he).1, hx⟩, ((left_eq_right e).mp he).2⟩
  · rintro ⟨x, ⟨h, hx⟩, he⟩
    exact ⟨x, hx, (left_eq_right e).mpr ⟨h, he⟩⟩

theorem left_preimage_right (V : Set Y) :
    left e ⁻¹' (right e '' V) = e.source ∩ e ⁻¹' V := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨hx, rfl⟩ := (left_eq_right e).mp he.symm
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨e x, hy, ((left_eq_right e).mpr ⟨hx, rfl⟩).symm⟩

theorem left_open : IsOpenEmbedding (left e) := by
  refine .of_continuous_injective_isOpenMap ⟨fun _ h => ((isOpen_iff e).mp h).1⟩
    (left_injective e) ?_
  intro U hU
  rw [isOpen_iff, preimage_image_eq U (left_injective e), right_preimage_left]
  exact ⟨hU, e.isOpen_image_source_inter hU⟩

theorem right_open : IsOpenEmbedding (right e) := by
  refine .of_continuous_injective_isOpenMap ⟨fun _ h => ((isOpen_iff e).mp h).2⟩
    (right_injective e) ?_
  intro V hV
  rw [isOpen_iff, preimage_image_eq V (right_injective e), left_preimage_right]
  exact ⟨e.isOpen_inter_preimage hV, hV⟩

theorem projection_open : IsOpenQuotientMap (projection e) := by
  refine IsOpenQuotientMap.of_isOpenMap_isQuotientMap ?_ isQuotientMap_quotient_mk'
  intro U hU
  have he : projection e '' U =
      left e '' (Sum.inl ⁻¹' U) ∪ right e '' (Sum.inr ⁻¹' U) := by
    ext z
    constructor
    · rintro ⟨x | y, h, rfl⟩
      · exact Or.inl ⟨x, h, rfl⟩
      · exact Or.inr ⟨y, h, rfl⟩
    · rintro (⟨x, h, rfl⟩ | ⟨y, h, rfl⟩)
      · exact ⟨.inl x, h, rfl⟩
      · exact ⟨.inr y, h, rfl⟩
  rw [he]
  exact ((left_open e).isOpenMap _ (isOpen_sum_iff.mp hU).1).union
    ((right_open e).isOpenMap _ (isOpen_sum_iff.mp hU).2)

instance [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology (Double e) :=
  (projection_open e).secondCountableTopology

end Double

end Wormholes.Spatial.Germ
