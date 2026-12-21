module

public import Wormholes.SpatialRegionsWithBoundary
public import Wormholes.SpatialOutwardTwist

/-!
# Boundary identifications and extension of the twist

Quotient representatives by isomorphisms that preserve the
boundary maps. An automorphism of the boundary fixes a class if and
only if it extends to the region. This applies in particular to the
simultaneous twist on the boundary components of any bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.OutgoingRegions

open CategoryTheory ComponentMaps

universe w u v e h l

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {componentFunctor : Component ⥤ E} {I : Type l} (P : OutgoingRegions.{w} componentFunctor I)
    {A : Boundary.{w} Component}

/-- The object in the groupoid of regions given by index i. -/
abbrev item (i : I) : P.Item := ⟨i⟩

theorem present_eq_iff {i j : I} (p : A ⟶ P.boundary i) (q : A ⟶ P.boundary j) :
    present (R := P.restriction) (P.item i) p = present (P.item j) q ↔
      ∃ e : P.region i ≅ P.region j,
        post componentFunctor (pull componentFunctor p (P.boundaryMaps i)) e.hom = pull componentFunctor q
          (P.boundaryMaps j) := by
  refine (present_eq (R := P.restriction) (region := P.item i) (region' := P.item j)
    (boundaryIso := p) (boundaryIso' := q)).trans ?_
  constructor
  · rintro ⟨f, hf⟩
    have h : post componentFunctor (P.boundaryMaps i) f.iso.hom = pull componentFunctor f.boundaryIso
      (P.boundaryMaps j) := f.compatible
    change p ≫ f.boundaryIso = q at hf
    refine ⟨f.iso, ?_⟩
    rw [post_pull, h, ← pull_comp, hf]
  · rintro ⟨e, he⟩
    have h : post componentFunctor (P.boundaryMaps i) e.hom = pull componentFunctor (inv p ≫ q)
      (P.boundaryMaps j) := by
      apply pull_injective componentFunctor p
      rw [← post_pull, he, ← pull_comp, IsIso.hom_inv_id_assoc]
    exact ⟨⟨e, inv p ≫ q, h⟩, IsIso.hom_inv_id_assoc p q⟩

/-- A region indexed by i with an identification A ≅ ∂Mᵢ. -/
structure BoundaryIdentification (A : Boundary.{w} Component) where
  index : I
  boundaryIso : A ⟶ P.boundary index

/-- An isomorphism of regions commuting with the boundary maps. -/
def boundaryIdentificationSetoid (A : Boundary.{w} Component) : Setoid (P.BoundaryIdentification A) where
  r p q := ∃ e : P.region p.index ≅ P.region q.index,
    post componentFunctor (pull componentFunctor p.boundaryIso (P.boundaryMaps p.index)) e.hom =
      pull componentFunctor q.boundaryIso (P.boundaryMaps q.index)
  iseqv := by
    constructor
    · intro p
      exact (P.present_eq_iff p.boundaryIso p.boundaryIso).mp rfl
    · intro p q h
      exact (P.present_eq_iff q.boundaryIso p.boundaryIso).mp ((P.present_eq_iff p.boundaryIso
        q.boundaryIso).mpr h).symm
    · intro p q r h k
      exact (P.present_eq_iff p.boundaryIso r.boundaryIso).mp
        (((P.present_eq_iff p.boundaryIso q.boundaryIso).mpr h).trans ((P.present_eq_iff q.boundaryIso
          r.boundaryIso).mpr k))

/-- Identify the quotient of these representatives with the outgoing bordisms. -/
def boundaryIdentificationEquiv (A : Boundary.{w} Component) :
    OutgoingIsoClass P.restriction A ≃ Quotient (P.boundaryIdentificationSetoid A) where
  toFun := Quotient.map (fun p => ⟨p.region.index, p.boundaryIso⟩) (by
    intro p q h
    exact (P.present_eq_iff p.boundaryIso q.boundaryIso).mp (Quotient.sound h))
  invFun := Quotient.lift (fun p => present (R := P.restriction) (P.item p.index) p.boundaryIso)
    (fun p q h => (P.present_eq_iff p.boundaryIso q.boundaryIso).mpr h)
  left_inv := by
    intro x
    obtain ⟨i, p, rfl⟩ := presentation x
    rfl
  right_inv := by
    intro x
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    rfl

theorem boundaryIdentificationEquiv_present (i : I) (p : A ⟶ P.boundary i) :
    P.boundaryIdentificationEquiv A (present (P.item i) p) = Quotient.mk (P.boundaryIdentificationSetoid A) ⟨i,
      p⟩ := rfl

variable (hermitianData : Boundary.HermitianData Component)

/-- The extension is required to exist for each region separately. -/
theorem extends_iff :
    TwistExtends P.restriction hermitianData ↔ ∀ i, ∃ e : P.region i ≅ P.region i,
      post componentFunctor (P.boundaryMaps i) e.hom = pull componentFunctor (Boundary.twist
        hermitianData.twistIso (P.boundary i)) (P.boundaryMaps i) := by
  constructor
  · intro h i
    obtain ⟨f, hf⟩ := h (P.item i)
    change f.boundaryIso = Boundary.twist hermitianData.twistIso (P.boundary i) at hf
    refine ⟨f.iso, ?_⟩
    rw [← hf]
    exact f.compatible
  · intro h x
    obtain ⟨e, he⟩ := h x.index
    exact ⟨⟨e, Boundary.twist hermitianData.twistIso (P.boundary x.index), he⟩, rfl⟩

/-- A natural automorphism of the identity on the ambient category
restricting to the twist supplies the required extensions. -/
theorem extends_of_twist (θ : 𝟭 E ≅ 𝟭 E)
    (h : ∀ X, componentFunctor.map (hermitianData.twistIso.hom.app X) = θ.hom.app (componentFunctor.obj X)) :
    TwistExtends P.restriction hermitianData := by
  apply (P.extends_iff hermitianData).mpr
  intro i
  refine ⟨θ.app (P.region i), ?_⟩
  funext j
  change P.boundaryMaps i j ≫ θ.hom.app (P.region i) =
    componentFunctor.map (hermitianData.twistIso.hom.app ((P.boundary i).piece j)) ≫ P.boundaryMaps i j
  rw [h]
  exact θ.hom.naturality (P.boundaryMaps i j)

end Wormholes.Spatial.Germ.Outward.OutgoingRegions
