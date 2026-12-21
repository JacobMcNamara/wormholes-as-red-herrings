module

public import Wormholes.GermArrow

/-!
# Bordisms with separate incoming and outgoing identifications

Let I and O send a region M to its incoming and outgoing boundaries.
A representative of A ⟶ B specifies M and two isomorphisms
A ≅ I(M) and B ≅ O(M). Take isomorphism classes relative to these
identifications. For u : A′ ⟶ A and v : B ⟶ B′ the induced class
is v ∘ M ∘ u.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open CategoryTheory

universe u v w z

variable {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{z} D]

structure BordismRep (I O : D ⥤ C) (A B : C) where
  representative : D
  incomingIso : A ⟶ I.obj representative
  outgoingIso : B ⟶ O.obj representative

namespace BordismRep

variable {I O : D ⥤ C} {A B A' B' A'' B'' : C}

def Matches (p q : BordismRep I O A B) : Prop :=
  ∃ f : p.representative ⟶ q.representative, p.incomingIso ≫ I.map f = q.incomingIso ∧ p.outgoingIso ≫ O.map f = q.outgoingIso

theorem matches_iff (p q : BordismRep I O A B) :
    p.Matches q ↔ ∃ f : p.representative ⟶ q.representative,
      p.incomingIso ≫ I.map f ≫ inv q.incomingIso = 𝟙 A ∧ p.outgoingIso ≫ O.map f ≫ inv q.outgoingIso = 𝟙 B := by
  refine exists_congr fun f => and_congr ?_ ?_
  · conv_rhs => rw [← cancel_mono q.incomingIso]
    simp
  · conv_rhs => rw [← cancel_mono q.outgoingIso]
    simp

theorem matches_refl (p : BordismRep I O A B) : p.Matches p :=
  ⟨𝟙 p.representative, by simp, by simp⟩

theorem matches_symm {p q : BordismRep I O A B} (h : p.Matches q) : q.Matches p := by
  obtain ⟨f,hi,ho⟩ := h
  exact ⟨inv f, by rw [← hi, Category.assoc, ← I.map_comp]; simp,
    by rw [← ho, Category.assoc, ← O.map_comp]; simp⟩

theorem matches_trans {p q r : BordismRep I O A B} (h : p.Matches q)
    (k : q.Matches r) : p.Matches r := by
  obtain ⟨f,hi,ho⟩ := h
  obtain ⟨g,ki,ko⟩ := k
  exact ⟨f ≫ g, by rw [I.map_comp, ← Category.assoc, hi, ki],
    by rw [O.map_comp, ← Category.assoc, ho, ko]⟩

def relation (I O : D ⥤ C) (A B : C) : Setoid (BordismRep I O A B) :=
  ⟨Matches, matches_refl, matches_symm, matches_trans⟩

def Class (I O : D ⥤ C) (A B : C) := Quotient (relation I O A B)

def present (p : BordismRep I O A B) : Class I O A B := Quotient.mk _ p

theorem present_eq {p q : BordismRep I O A B} :
    present p = present q ↔ p.Matches q :=
  ⟨Quotient.exact, @Quotient.sound _ (relation I O A B) p q⟩

theorem presentation (x : Class I O A B) : ∃ p, present p = x := Quotient.exists_rep x

def change (u : A' ⟶ A) (v : B ⟶ B') (p : BordismRep I O A B) : BordismRep I O A' B' :=
  ⟨p.representative, u ≫ p.incomingIso, inv v ≫ p.outgoingIso⟩

theorem change_matches (u : A' ⟶ A) (v : B ⟶ B') {p q : BordismRep I O A B}
    (h : p.Matches q) : (change u v p).Matches (change u v q) := by
  obtain ⟨f,hi,ho⟩ := h
  exact ⟨f, by change (u ≫ p.incomingIso) ≫ I.map f = _; rw [Category.assoc, hi]; rfl,
    by change (inv v ≫ p.outgoingIso) ≫ O.map f = _; rw [Category.assoc, ho]; rfl⟩

def relabelBoundaries (u : A' ⟶ A) (v : B ⟶ B') : Class I O A B → Class I O A' B' :=
  Quotient.map (change u v) (fun _ _ => change_matches u v)

theorem relabelBoundaries_present (u : A' ⟶ A) (v : B ⟶ B') (p : BordismRep I O A B) :
    relabelBoundaries u v (present p) = present (change u v p) := rfl

theorem relabelBoundaries_id (x : Class I O A B) : relabelBoundaries (𝟙 A) (𝟙 B) x = x := by
  obtain ⟨p,rfl⟩ := presentation x
  simp [relabelBoundaries_present, change]

theorem relabelBoundaries_comp (u : A' ⟶ A) (u' : A'' ⟶ A') (v : B ⟶ B') (v' : B' ⟶ B'')
    (x : Class I O A B) : relabelBoundaries u' v' (relabelBoundaries u v x) = relabelBoundaries (u' ≫ u) (v ≫ v') x := by
  obtain ⟨p,rfl⟩ := presentation x
  simp [relabelBoundaries_present, change]

def post (v : B ⟶ B') : Class I O A B → Class I O A B' := relabelBoundaries (𝟙 A) v

theorem post_present (v : B ⟶ B') (p : BordismRep I O A B) :
    post v (present p) = present ⟨p.representative, p.incomingIso, inv v ≫ p.outgoingIso⟩ := by
  simp [post, relabelBoundaries_present, change]

theorem post_id (x : Class I O A B) : post (𝟙 B) x = x := relabelBoundaries_id x

theorem post_comp (v : B ⟶ B') (w : B' ⟶ B'') (x : Class I O A B) :
    post w (post v x) = post (v ≫ w) x := by
  rw [post, post, relabelBoundaries_comp, Category.id_comp]
  rfl

/-- Changing the outgoing identification by v fixes the bordism
if and only if v extends to an automorphism of the representative
that restricts to the identity at the incoming boundary. -/
theorem post_fixed_iff (p : BordismRep I O A B) (v : B ⟶ B) :
    post v (present p) = present p ↔ ∃ f : p.representative ⟶ p.representative,
      I.map f = 𝟙 _ ∧ p.outgoingIso ≫ O.map f ≫ inv p.outgoingIso = v := by
  rw [post_present, present_eq]
  refine exists_congr fun f => ?_
  change (p.incomingIso ≫ I.map f = p.incomingIso ∧ (inv v ≫ p.outgoingIso) ≫ O.map f = p.outgoingIso) ↔ _
  refine and_congr ?_ ?_
  · conv_rhs => rw [← cancel_epi p.incomingIso, Category.comp_id]
  · conv_rhs => rw [← cancel_mono p.outgoingIso]
    conv_lhs => rw [← cancel_epi v]
    simp

end BordismRep

end Wormholes.Spatial.Germ
