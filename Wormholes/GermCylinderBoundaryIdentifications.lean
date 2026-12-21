module

public import Wormholes.GermBordismRep

/-!
# Boundary identifications on a product cylinder

At fixed β in (3.22), let X be the spatial manifold in the product
[0, β] × X. Use a ∶ A → X and b ∶ B → X to identify the incoming and
outgoing boundaries. A single change of product coordinates X ≅ Y
acts on both identifications. Modulo these changes the pair is determined
by b⁻¹ ∘ a ∶ A → B. The argument uses only the groupoid of spatial
manifolds. It needs no classification of isomorphisms of the interior.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter
open scoped Topology

open CategoryTheory BordismRep

universe u v

variable {Component : Type u} [Groupoid.{v} Component] {A B D E : Component}

/-- A choice of X with a ∶ A → X and b ∶ B → X. -/
abbrev BoundaryIdentifications (A B : Component) := BordismRep (𝟭 Component) (𝟭 Component) A B
/-- Pairs (a, b) up to a simultaneous change of product coordinates. -/
abbrev BoundaryIdentificationClass (A B : Component) := BordismRep.Class (𝟭 Component) (𝟭 Component) A B

/-- The composite b⁻¹ ∘ a. -/
def boundaryIso (p : BoundaryIdentifications A B) : A ⟶ B := p.incomingIso ≫ inv p.outgoingIso

theorem matches_iff_boundaryIso (p q : BoundaryIdentifications A B) :
    p.Matches q ↔ boundaryIso p = boundaryIso q := by
  change (∃ f : p.representative ⟶ q.representative, p.incomingIso ≫ f = q.incomingIso ∧ p.outgoingIso ≫ f =
    q.outgoingIso) ↔ _
  constructor
  · rintro ⟨f,hi,ho⟩
    unfold boundaryIso
    simp [← hi, ← ho]
  · intro h
    refine ⟨inv p.outgoingIso ≫ q.outgoingIso, ?_, by simp⟩
    change p.incomingIso ≫ inv p.outgoingIso = q.incomingIso ≫ inv q.outgoingIso at h
    rw [← Category.assoc, h]
    simp

def basic (u : A ⟶ B) : BoundaryIdentifications A B := ⟨A, 𝟙 A, inv u⟩

theorem boundaryIso_basic (u : A ⟶ B) : boundaryIso (basic u) = u := by simp [boundaryIso, basic]

def compareEnds (A B : Component) : BoundaryIdentificationClass A B ≃ (A ⟶ B) where
  toFun := Quotient.lift boundaryIso (fun p q => (matches_iff_boundaryIso p q).mp)
  invFun u := present (basic u)
  left_inv x := by
    obtain ⟨p,rfl⟩ := presentation x
    exact present_eq.mpr ((matches_iff_boundaryIso _ _).mpr (boundaryIso_basic (boundaryIso p)))
  right_inv := boundaryIso_basic

theorem compare_present (p : BoundaryIdentifications A B) : compareEnds A B (present p) = boundaryIso p := rfl

theorem compare_post (v : B ⟶ D) (x : BoundaryIdentificationClass A B) :
    compareEnds A D (post v x) = compareEnds A B x ≫ v := by
  obtain ⟨p,rfl⟩ := presentation x
  rw [post_present, compare_present, compare_present]
  simp [boundaryIso]

theorem post_injective (x : BoundaryIdentificationClass A B) : Function.Injective (fun v : B ⟶ D =>
    post v x) := by
  intro v w hv
  apply (cancel_epi (compareEnds A B x)).mp
  rw [← compare_post, ← compare_post]
  exact congrArg (compareEnds A D) hv

/-- The identification X ≅ Y at B for gluing cylinders A → B and B → D. -/
def gluingIso (p : BoundaryIdentifications A B) (q : BoundaryIdentifications B D) : p.representative ⟶
    q.representative := inv p.outgoingIso ≫ q.incomingIso

/-- Keep the first product coordinates and use the inverse gluing isomorphism at D. -/
def join (p : BoundaryIdentifications A B) (q : BoundaryIdentifications B D) : BoundaryIdentifications A D :=
  ⟨p.representative, p.incomingIso, q.outgoingIso ≫ inv (gluingIso p q)⟩

theorem gluingIso_eq (p : BoundaryIdentifications A B) (q : BoundaryIdentifications B D) : p.outgoingIso ≫
    gluingIso p q = q.incomingIso := by
  simp [gluingIso]

theorem gluingIso_unique (p : BoundaryIdentifications A B) (q : BoundaryIdentifications B D)
    (f : p.representative ⟶ q.representative)
    (hf : p.outgoingIso ≫ f = q.incomingIso) : f = gluingIso p q := by
  rw [← cancel_epi p.outgoingIso, hf, gluingIso_eq]

theorem boundaryIso_join (p : BoundaryIdentifications A B) (q : BoundaryIdentifications B D) :
    boundaryIso (join p q) = boundaryIso p ≫ boundaryIso q := by
  simp [boundaryIso, join, gluingIso]

def glue : BoundaryIdentificationClass A B → BoundaryIdentificationClass B D → BoundaryIdentificationClass A D :=
  Quotient.lift₂ (fun p q => present (join p q)) (by
    intro p q p' q' hp hq
    exact present_eq.mpr ((matches_iff_boundaryIso _ _).mpr (by
      rw [boundaryIso_join, boundaryIso_join, (matches_iff_boundaryIso _ _).mp hp,
        (matches_iff_boundaryIso _ _).mp hq])))

theorem glue_present (p : BoundaryIdentifications A B) (q : BoundaryIdentifications B D) :
    glue (present p) (present q) = present (join p q) := rfl

theorem compare_glue (x : BoundaryIdentificationClass A B) (y : BoundaryIdentificationClass B D) :
    compareEnds A D (glue x y) = compareEnds A B x ≫ compareEnds B D y := by
  obtain ⟨p,rfl⟩ := presentation x
  obtain ⟨q,rfl⟩ := presentation y
  exact boundaryIso_join p q

def exchangeBoundaryIdentifications (p : BoundaryIdentifications A B) : BoundaryIdentifications B A :=
    ⟨p.representative, p.outgoingIso, p.incomingIso⟩

def exchangeEnds : BoundaryIdentificationClass A B → BoundaryIdentificationClass B A :=
  Quotient.map exchangeBoundaryIdentifications (by
    rintro p q ⟨f,hi,ho⟩
    exact ⟨f,ho,hi⟩)

theorem exchangeEnds_present (p : BoundaryIdentifications A B) : exchangeEnds (present p) =
    present (exchangeBoundaryIdentifications p) := rfl

theorem compare_exchangeEnds (x : BoundaryIdentificationClass A B) :
    compareEnds B A (exchangeEnds x) = inv (compareEnds A B x) := by
  obtain ⟨p,rfl⟩ := presentation x
  rw [exchangeEnds_present, compare_present, compare_present]
  simp [boundaryIso, exchangeBoundaryIdentifications]

end Wormholes.Spatial.Germ.Cylinder
