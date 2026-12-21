module

public import Wormholes.GermCylinderBoundaryIdentifications
public import Wormholes.SpatialComponentIsoGroupoid

/-!
# Disjoint union of product cylinders with the same parameter β

Take disjoint unions of the incoming boundary identifications and
of the outgoing ones. This operation commutes with gluing, exchanging
the ends and changing the outgoing boundary identification.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component]
  {A B D E A' D' : Boundary.{w} Component}

namespace Boundary

abbrev paired (f : A ⟶ B) (g : D ⟶ E) : A.sum D ⟶ B.sum E := pair f g

theorem pair_id (A D : Boundary.{w} Component) : pair (𝟙 A) (𝟙 D) = 𝟙 (A.sum D) := by
  apply carry_injective
  ext z : 1
  obtain ⟨z,rfl⟩ := (split A D).symm.surjective z
  change carry (pair (ident A) (ident D)) _ = carry (ident _) _
  rw [carry_pair, carry_ident]
  cases z <;> simp only [Sum.map_inl, Sum.map_inr, carry_ident]

theorem pair_comp (f : A ⟶ B) (g : D ⟶ E) (f' : B ⟶ A') (g' : E ⟶ D') :
    paired f g ≫ paired f' g' =
      pair (f ≫ f') (g ≫ g') := by
  apply carry_injective
  ext z : 1
  obtain ⟨z,rfl⟩ := (split A D).symm.surjective z
  change carry (comp (pair f' g') (pair f g)) _ =
    carry (pair (comp f' f) (comp g' g)) _
  rw [carry_comp, carry_pair, carry_pair, carry_pair]
  cases z <;> simp only [Sum.map_inl, Sum.map_inr, carry_comp]

theorem pair_inv (f : A ⟶ B) (g : D ⟶ E) :
    inv (paired f g) = paired (inv f) (inv g) := by
  rw [← cancel_epi (paired f g), pair_comp]
  simp [pair_id]

end Boundary

namespace Germ.Cylinder

open BordismRep

/-- The paired representative retains the actual two regions as separate
summands and the chosen relabeling on every component. -/
def pairBoundaryIdentifications (p : BoundaryIdentifications A B) (q : BoundaryIdentifications D E) :
    BoundaryIdentifications (A.sum D) (B.sum E) :=
  ⟨p.representative.sum q.representative, Boundary.pair p.incomingIso q.incomingIso,
    Boundary.pair p.outgoingIso q.outgoingIso⟩

theorem pair_matches {p p' : BoundaryIdentifications A B} {q q' : BoundaryIdentifications D E}
    (hp : p.Matches p') (hq : q.Matches q') :
    (pairBoundaryIdentifications p q).Matches (pairBoundaryIdentifications p' q') := by
  obtain ⟨f,hf,hf'⟩ := hp
  obtain ⟨g,hg,hg'⟩ := hq
  refine ⟨Boundary.pair f g, ?_, ?_⟩
  · exact (Boundary.pair_comp p.incomingIso q.incomingIso f g).trans (congrArg₂ Boundary.pair hf hg)
  · exact (Boundary.pair_comp p.outgoingIso q.outgoingIso f g).trans (congrArg₂ Boundary.pair hf' hg')

theorem boundaryIso_pair (p : BoundaryIdentifications A B) (q : BoundaryIdentifications D E) :
    boundaryIso (pairBoundaryIdentifications p q) = Boundary.pair (boundaryIso p) (boundaryIso q) := by
  simp only [boundaryIso, pairBoundaryIdentifications, Boundary.pair_inv, Boundary.pair_comp]

theorem gluingIso_pair (p : BoundaryIdentifications A B) (q : BoundaryIdentifications D E)
    (p' : BoundaryIdentifications B A') (q' : BoundaryIdentifications E D') :
    gluingIso (pairBoundaryIdentifications p q) (pairBoundaryIdentifications p' q') =
      Boundary.pair (gluingIso p p') (gluingIso q q') := by
  simp only [gluingIso, pairBoundaryIdentifications, Boundary.pair_inv, Boundary.pair_comp]

theorem join_pair (p : BoundaryIdentifications A B) (q : BoundaryIdentifications D E)
    (p' : BoundaryIdentifications B A') (q' : BoundaryIdentifications E D') :
    join (pairBoundaryIdentifications p q) (pairBoundaryIdentifications p' q') = pairBoundaryIdentifications
      (join p p') (join q q') := by
  unfold join
  simp only [gluingIso_pair]
  simp only [pairBoundaryIdentifications, Boundary.pair_inv, Boundary.pair_comp]

def pair : BoundaryIdentificationClass A B → BoundaryIdentificationClass D E → BoundaryIdentificationClass
    (A.sum D) (B.sum E) :=
  Quotient.map₂ pairBoundaryIdentifications (fun _ _ hp _ _ hq => pair_matches hp hq)

theorem pair_present (p : BoundaryIdentifications A B) (q : BoundaryIdentifications D E) :
    pair (present p) (present q) = present (pairBoundaryIdentifications p q) := rfl

theorem compare_pair (x : BoundaryIdentificationClass A B) (y : BoundaryIdentificationClass D E) :
    compareEnds (A.sum D) (B.sum E) (pair x y) =
      Boundary.pair (compareEnds A B x) (compareEnds D E y) := by
  obtain ⟨p,rfl⟩ := presentation x
  obtain ⟨q,rfl⟩ := presentation y
  exact boundaryIso_pair p q

theorem glue_pair (x : BoundaryIdentificationClass A B) (y : BoundaryIdentificationClass D E)
    (x' : BoundaryIdentificationClass B A')
    (y' : BoundaryIdentificationClass E D') :
    glue (pair x y) (pair x' y') = pair (glue x x') (glue y y') := by
  obtain ⟨p,rfl⟩ := presentation x
  obtain ⟨q,rfl⟩ := presentation y
  obtain ⟨p',rfl⟩ := presentation x'
  obtain ⟨q',rfl⟩ := presentation y'
  exact congrArg present (join_pair p q p' q')

theorem exchangeEnds_pair (x : BoundaryIdentificationClass A B) (y : BoundaryIdentificationClass D E) :
    exchangeEnds (pair x y) = pair (exchangeEnds x) (exchangeEnds y) := by
  obtain ⟨p,rfl⟩ := presentation x
  obtain ⟨q,rfl⟩ := presentation y
  rfl

theorem post_pair (v : B ⟶ A') (w : E ⟶ D') (x : BoundaryIdentificationClass A B)
    (y : BoundaryIdentificationClass D E) :
    post (Boundary.pair v w) (pair x y) = pair (post v x) (post w y) := by
  apply (compareEnds _ _).injective
  rw [compare_post, compare_pair, compare_pair, compare_post, compare_post, Boundary.pair_comp]

theorem pair_basic (f : A ⟶ B) (g : D ⟶ E) :
    pair (present (basic f)) (present (basic g)) = present (basic (Boundary.pair f g)) := by
  apply (compareEnds _ _).injective
  rw [compare_pair, compare_present, compare_present, compare_present,
    boundaryIso_basic, boundaryIso_basic, boundaryIso_basic]

theorem pair_plain (A D : Boundary.{w} Component) :
    pair (present (basic (𝟙 A))) (present (basic (𝟙 D))) =
      present (basic (𝟙 (A.sum D))) := by
  rw [pair_basic, Boundary.pair_id]

end Germ.Cylinder

end Wormholes.Spatial
