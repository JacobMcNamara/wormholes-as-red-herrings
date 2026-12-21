module

public import Wormholes.GermCylinderBoundaryIdentifications
public import Wormholes.GermCylinder

/-!
# Product cylinders with parameter β > 0

Gluing adds the parameters as in (3.22). The lapse need not be 1,
so β need not be proper distance. Exchanging the incoming and outgoing
boundary identifications is defined here at the level of the product.
Its realization by reflection is a separate geometric assertion.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter
open scoped Topology

open CategoryTheory BordismRep

universe u v

variable {Component : Type u} [Groupoid.{v} Component] {A B D E : Component}

/-- The positive parameter β and the class of the boundary identifications. -/
structure ProductCylinder (A B : Component) where
  β : ℝ
  positive : 0 < β
  boundary : BoundaryIdentificationClass A B

namespace ProductCylinder

theorem ext {p q : ProductCylinder A B} (ht : p.β = q.β)
    (hm : compareEnds A B p.boundary = compareEnds A B q.boundary) : p = q := by
  have he := (compareEnds A B).injective hm
  cases p
  cases q
  congr

def follow (p : ProductCylinder A B) (q : ProductCylinder B D) : ProductCylinder A D :=
  ⟨p.β + q.β, add_pos p.positive q.positive, glue p.boundary q.boundary⟩

def reversed (p : ProductCylinder A B) : ProductCylinder B A := ⟨p.β, p.positive, exchangeEnds p.boundary⟩

def relabel (v : B ⟶ D) (p : ProductCylinder A B) : ProductCylinder A D :=
  ⟨p.β, p.positive, post v p.boundary⟩

def straight (A : Component) (s : ℝ) (hs : 0 < s) : ProductCylinder A A :=
  ⟨s,hs,present (basic (𝟙 A))⟩

theorem straight_compare (A : Component) (s : ℝ) (hs : 0 < s) :
    compareEnds A A (straight A s hs).boundary = 𝟙 A := boundaryIso_basic _

theorem follow_assoc (p : ProductCylinder A B) (q : ProductCylinder B D) (r : ProductCylinder D E) :
    (p.follow q).follow r = p.follow (q.follow r) := by
  exact ext (add_assoc _ _ _) (by simp only [follow, compare_glue, Category.assoc])

theorem reversed_twice (p : ProductCylinder A B) : p.reversed.reversed = p :=
  ext rfl (by simp [reversed, compare_exchangeEnds])

theorem reversed_follow (p : ProductCylinder A B) (q : ProductCylinder B D) :
    (p.follow q).reversed = q.reversed.follow p.reversed :=
  ext (add_comm _ _) (by simp [reversed, follow, compare_glue, compare_exchangeEnds])

theorem relabel_id (p : ProductCylinder A B) : p.relabel (𝟙 B) = p :=
  ext rfl (congrArg (compareEnds _ _) (post_id _))

theorem relabel_comp (p : ProductCylinder A B) (v : B ⟶ D) (w : D ⟶ E) :
    (p.relabel v).relabel w = p.relabel (v ≫ w) :=
  ext rfl (congrArg (compareEnds _ _) (post_comp _ _ _))

theorem relabel_follow (p : ProductCylinder A B) (q : ProductCylinder B D) (w : D ⟶ E) :
    (p.follow q).relabel w = p.follow (q.relabel w) :=
  ext rfl (by simp [relabel, follow, compare_glue, compare_post])

theorem straight_append (A : Component) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    straight A (s+t) (add_pos hs ht) = (straight A t ht).follow (straight A s hs) :=
  ext (add_comm _ _) (by simp [follow, compare_glue, straight_compare])

theorem straight_reversed (A : Component) (s : ℝ) (hs : 0 < s) :
    (straight A s hs).reversed = straight A s hs :=
  ext rfl (by simp [reversed, compare_exchangeEnds, straight_compare])

theorem split (p : ProductCylinder A B) (s : ℝ) (hs : 0 < s) (h : s < p.β) :
    ∃ q : ProductCylinder A B, q.follow (straight B s hs) = p := by
  refine ⟨⟨p.β - s,sub_pos.mpr h,p.boundary⟩,ext (sub_add_cancel _ _) ?_⟩
  simp [follow, compare_glue, straight_compare]

theorem cut (p : ProductCylinder A B) :
    ∃ s, ∃ hs : 0 < s, ∃ q : ProductCylinder A B, q.follow (straight B s hs) = p :=
  ⟨_,half_pos p.positive,p.split _ _ (half_lt_self p.positive)⟩

theorem shorten (p : ProductCylinder A B) (q : ProductCylinder B D) : p.β < (p.follow q).β :=
  lt_add_of_pos_right _ q.positive

theorem relabel_source (v : A ⟶ B) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ((straight A t ht).relabel v).follow ((straight A s hs).relabel v).reversed =
      straight A (s+t) (add_pos hs ht) :=
  ext (add_comm _ _) (by
    simp [relabel, follow, reversed, compare_glue, compare_exchangeEnds, compare_post, straight_compare])

theorem relabel_target (v : A ⟶ B) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ((straight A t ht).relabel v).reversed.follow ((straight A s hs).relabel v) =
      straight B (s+t) (add_pos hs ht) :=
  ext (add_comm _ _) (by
    simp [relabel, follow, reversed, compare_glue, compare_exchangeEnds, compare_post, straight_compare])

theorem relabel_add (v : A ⟶ B) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (straight A (s+t) (add_pos hs ht)).relabel v =
      (straight A t ht).follow ((straight A s hs).relabel v) := by
  rw [straight_append, relabel_follow]

end ProductCylinder

end Wormholes.Spatial.Germ.Cylinder
